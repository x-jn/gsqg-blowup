module

public import Gsqg.SourceTailStrip
public import Gsqg.SourceCoupling
public import Gsqg.WavePhysical

@[expose] public section

/-!
# The pure wave in the mixed nonlinear potential

For a diagonal graph supported on integer frequencies, every off-grid
tuple has a zero slot. Restrict the product measure to the grid before
regrouping the absolutely summable tuples by arity or by total frequency.
The zero-output coefficient stays in the potential until the final
horizontal projection.
-/
noncomputable section
namespace Gsqg.SourceTailSynthesis
open Filter Set MeasureTheory
open scoped Gsqg.GraphFront
open Weighted (Front both)
open VerticalJet (coord coordCLM component)
open Mixed (mixed assemble integers)
open Multilinear (phase mode spectral frequencies)
open WavePhysical (grid)
open SourceTail (J Index Operators total nonlinear)
open GraphLinear (Data)
open GraphLinearJet (space)
open StarProduct (synth)

set_option maxHeartbeats 800000
set_option maxRecDepth 8000

variable {F : Front} {n : ℕ}

theorem restrict_grid : mixed.restrict (range integers) = grid := by
  rw [mixed,Measure.restrict_add,Measure.restrict_eq_zero.mpr
    ((countable_range integers).measure_zero volume),zero_add]
  exact Measure.restrict_eq_self_of_ae_mem
    (Mixed.ae_atoms_iff.mpr fun j => ⟨j,rfl⟩)

theorem restrict_product {g : (Fin n → ℝ) → ℂ}
    (hg : ∀ k, ∀ i, k i ∉ range integers → g k = 0) :
    (∫ k, g k ∂frequencies (Fin n) mixed) = ∫ k, g k ∂frequencies (Fin n) grid := by
  have h (k : Fin n → ℝ) (hk : k ∉ Set.univ.pi (fun _ => range integers)) : g k = 0 := by
    by_contra hne
    exact hk fun i _ => by_contra fun hi => hne (hg k i hi)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h,frequencies,
    Measure.restrict_pi_pi]
  simp only [restrict_grid,frequencies]

variable (P : Data (both F)) (u : ℤ → J F 1)

def term (x : ℝ) (y : both F) (q : ℕ) (k : Fin (q+2) → ℝ) :=
  spectral (CauchyKernel.coefficient (q+1) P.α P.c P.χ (fun a => (P.p a : ℂ)) y)
    P.L y (fun _ j => WaveKernel.value F 1 (assemble 0 u j)) x k

theorem off_grid (x : ℝ) (y : both F) (q : ℕ) (k : Fin (q+2) → ℝ)
    (i : Fin (q+2)) (hi : k i ∉ range integers) : term P u x y q k = 0 := by
  unfold term spectral mode
  refine mul_eq_zero_of_right _ (integral_eq_zero_of_ae (ae_of_all _ fun z => ?_))
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
  simp [assemble,hi,WaveKernel.value,VerticalJet.rep_zero]

theorem integral {v : space mixed P.L (both F)} (hv : v.val =ᵐ[mixed] assemble 0 u)
    (x : ℝ) (y : both F) (q : ℕ) :
    GraphDirectional.diagonal P v x y q =
      ∫ k, term P u x y q k ∂frequencies (Fin (q+2)) grid := by
  have hq : ∀ᵐ k ∂frequencies (Fin (q+2)) mixed, ∀ i, v.val (k i) = assemble 0 u (k i) :=
    ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin (q+2) => mixed) i).ae hv
  rw [GraphDirectional.diagonal,GraphLinearJet.form_eq,← restrict_product (off_grid P u x y q)]
  simp only [ModeIntegral.Family.form,ModeIntegral.Family.term,Pi.zero_apply,iteratedDeriv_zero,
    GraphLinearJet.family,Fintype.card_fin,VerticalJet.component_eq _ _ (Nat.zero_le 1)]
  refine integral_congr_ae ?_
  filter_upwards [hq] with k hk
  simp only [term,spectral,mode,hk,WaveKernel.value]
  rfl

def atoms (he : F.ε ≤ 1/10) : Operators (J F 1) :=
  SourceTuple.atom F he P.small P.upper P.L P.scale P.χ P.cutoff P.bounded

variable (he : F.ε ≤ 1/10)

def wave (x : ℝ) (y : both F) (i : Index) :=
  phase ((total i:ℝ)*x) * coordCLM (both F) 1 0 y (SourceTail.symbol (atoms P he) u i)

theorem lattice_eq (hp : P.p = Weighted.p F) (hc : P.c = HeatKernel.coefficient P.α)
    (x : ℝ) (y : both F) (q : ℕ) (k : Fin (q+2) → ℤ) :
    term P u x y q (WavePhysical.lattice (q+2) k) = wave P u he x y ⟨q,k⟩ := by
  change _ = phase ((∑ i, k i : ℤ) * x) *
    coord (both F) 1 0 (SourceTuple.atom F he P.small P.upper P.L P.scale P.χ P.cutoff
      P.bounded (q+2) k (fun i => u (k i))) y
  rw [SourceTuple.atom_apply F he P.small P.upper P.L P.scale P.χ P.cutoff P.bounded
    (show 2 ≤ q+2 by omega),term,spectral,mode,hp,hc]
  simp only [WavePhysical.lattice,Int.cast_sum,Mixed.assemble_int]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have ht := SourceTuple.kernel_eq F P.χ P.α (q+2) y z
  unfold GraphFront.signed at ht
  dsimp only
  rw [← show q+2-1 = q+1 by omega,ht,mul_assoc]
  rfl

variable {u}

theorem push_summable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {z : Index → E} (hs : Summable fun i => ‖z i‖) :
    Summable fun k => ‖SourceTail.push z k‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    (hs.hasSum.tsum_fiberwise total).summable
  intro k
  exact norm_tsum_le_tsum_norm (hs.subtype _)

theorem synth_atoms {u : ℤ → J F 1} (hu : Summable fun k => ‖u k‖)
    (x : ℝ) (y : both F) :
    coordCLM (both F) 1 0 y (synth mixed (assemble 0 u) x) =
      ∑' k : ℤ, phase (k*x) * coordCLM (both F) 1 0 y (u k) := by
  let A (k : ℤ) := phase (k*x) • u k
  have hA : Summable fun k => ‖A k‖ := by
    refine hu.congr fun k => ?_
    dsimp only [A]
    rw [norm_smul,Multilinear.norm_phase,one_mul]
  have heq : (fun k : ℝ => Complex.exp (↑(k*x)*Complex.I) • assemble 0 u k) =
      assemble 0 A := by
    funext k
    by_cases hk : k ∈ range integers
    · obtain ⟨i,rfl⟩ := hk
      simp only [Mixed.integers_apply,Mixed.assemble_int,A,phase,mul_comm _ Complex.I]
    simp [assemble,hk]
  rw [synth,heq,Mixed.integral_assemble (integrable_zero ..) hA]
  simp only [Pi.zero_apply,integral_zero,zero_add,(coordCLM (both F) 1 0 y).map_tsum
    hA.of_norm,A,map_smul,smul_eq_mul]

theorem summable_wave (hs : Summable fun i => ‖SourceTail.symbol (atoms P he) u i‖)
    (x : ℝ) (y : both F) : Summable fun i => ‖wave P u he x y i‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hs
  intro i
  rw [wave,norm_mul,Multilinear.norm_phase,one_mul]
  exact VerticalJet.norm_coordCLM_le _ _ _ _ _

theorem synthesis (hp : P.p = Weighted.p F) (hc : P.c = HeatKernel.coefficient P.α)
    {v : space mixed P.L (both F)} (hv : v.val =ᵐ[mixed] assemble 0 u)
    (hs : Summable fun i => ‖SourceTail.symbol (atoms P he) u i‖) (x : ℝ) (y : both F) :
    coordCLM (both F) 1 0 y (synth mixed (assemble 0 (nonlinear (atoms P he) u)) x) =
      SourceCoupling.Q P v x y := by
  have hw := summable_wave P he hs x y
  rw [synth_atoms (u := nonlinear (atoms P he) u) (push_summable hs)]
  trans ∑' i, wave P u he x y i
  · apply HasSum.tsum_eq
    apply (hw.of_norm.hasSum.tsum_fiberwise total).congr_fun
    intro k
    have hk : Summable (fun i : total ⁻¹' ({k} : Set ℤ) => SourceTail.symbol (atoms P he) u i) :=
      hs.of_norm.subtype _
    rw [nonlinear,SourceTail.push,(coordCLM (both F) 1 0 y).map_tsum hk,← tsum_mul_left]
    refine tsum_congr fun i => ?_
    change phase (k*x)*_ = phase ((total i.val:ℝ)*x)*_
    rw [show total i.val = k from i.property]
  rw [hw.of_norm.tsum_sigma,SourceCoupling.Q]
  refine tsum_congr fun q => ?_
  rw [integral P u hv x y q,WavePhysical.product_integral]
  · exact tsum_congr fun k => (lattice_eq P u he hp hc x y q k).symm
  simp_rw [lattice_eq P u he hp hc]
  exact hw.sigma_factor q

section Finite

open StripWave (mu)
open StripWaveTail (coeff)
open WaveAssembly (seed)
open SourceTail (travel)

variable {α l d f N a L K G : ℝ} {ha : 0 < α} {h1 : α < 1} {he : F.ε ≤ 1/10}
  {hl : 0 ≤ f}
  {g : WaveCone.Frozen F ha h1 f (mu L) K G (WaveAssembly.pair F ha h1 f)}
  {p : WaveHigh.Series F he ha h1 f (mu L) hl (seed g 0)}
  {κ : ℝ → ℝ} {z : ℝ → J F 1}

theorem atom_congr (ha : 0 < α) (h1 : α < 1) (he : F.ε ≤ 1/10)
    (hl : 0 ≤ l) {χ ψ : ℝ → ℝ}
    (hχ : Measurable χ) (hb : ∀ r, |χ r| ≤ 1)
    (hψ : Measurable ψ) (hb' : ∀ r, |ψ r| ≤ 1) (h : χ = ψ) :
    SourceTuple.atom F he ha h1 l hl χ hχ hb =
      SourceTuple.atom F he ha h1 l hl ψ hψ hb' := by
  subst ψ
  rfl

theorem finite_eq (ha : 0 < α) (h1 : α < 1) (he : F.ε ≤ 1/10)
    (hα : P.α = α) (hL : P.L = l) (hχ : P.χ = fun r => GevreyBump.ρ (r/d)) :
    SourceTail.finite ha h1 F he d l = atoms P he := by
  subst α l
  rw [SourceTail.finite,dite_eq_left P.scale]
  exact atom_congr P.small P.upper he P.scale _ _ _ _ hχ.symm

def Represents (v : space mixed P.L (both F)) (b : ℝ → J F 1) : Prop :=
  Integrable b mixed ∧ ∀ x y, coordCLM (both F) 1 0 y (synth mixed b x) = SourceCoupling.Q P v x y

theorem represents {v : space mixed P.L (both F)}
    (hp : P.p = Weighted.p F) (hc : P.c = HeatKernel.coefficient P.α)
    (hv : v.val =ᵐ[mixed] assemble 0 u)
    (hs : Summable fun i => ‖SourceTail.symbol (atoms P he) u i‖) :
    Represents P v (assemble 0 (nonlinear (atoms P he) u)) :=
  ⟨Mixed.integrable_assemble_iff.mpr ⟨integrable_zero .., push_summable hs⟩,
   synthesis P he hp hc hv hs⟩

/-- The moving potential in r₅ is precisely the potential subtracted
in r₄. The other term is the nonlinear part of the frozen equation.
Only their difference has the zero frequency removed. -/
theorem fifth (hp : P.p = Weighted.p F) (hc : P.c = HeatKernel.coefficient P.α)
    (h : StripWaveAssembly.Frozen p N)
    (hr : SourceTailWindows.Regular ha h1 F he d κ L f (coeff p) (seed g 2) z (Icc a 0))
    {s : ℝ} (hs : s ∈ Icc a 0)
    (hα : P.α = α) (hL : P.L = κ s) (hχ : P.χ = fun r => GevreyBump.ρ (r/d))
    {v : space mixed P.L (both F)}
    (hv : ∀ᵐ k ∂mixed, v.val k = WaveVarying.modes z s k + StripWaveAssembly.mode L f (coeff p) s k) :
    let r := SourceTail.fifth ha h1 F he d κ L f (coeff p) (seed g 2) z
    let b := assemble 0 (StripWaveEquation.nonlinear p s)
    Integrable b mixed ∧ ∃ c, Represents P v c ∧
      (fun k => SourceTailWindows.mixed r k s) = Mixed.nonzero (c - (f/κ s) • b) := by
  intro r b
  have hb : Integrable b mixed := by
    refine Mixed.integrable_assemble_iff.mpr ⟨integrable_zero ..,?_⟩
    simp_rw [← SourceTailWindows.frozen_nonlinear h s _ (hr.inf _ hs)]
    exact push_summable (hr.inf _ hs)
  have ht : v.val =ᵐ[mixed] assemble 0 (travel z L f (coeff p) s) := by
    filter_upwards [hv] with k hk
    exact hk.trans (SourceTailWindows.actual_input p z s k).symm
  have hfin := hr.fin s hs
  have heq := finite_eq P ha h1 he hα hL hχ
  rw [heq] at hfin
  refine ⟨hb,_,represents P hp hc ht hfin,?_⟩
  funext k
  rw [SourceTailRegular.mixed_fifth h hr hs k,heq]
  have hu (j : ℤ) : travel z L f (coeff p) s j =
      WaveVarying.modes z s j + StripWaveAssembly.mode L f (coeff p) s j := by
    simpa only [Mixed.assemble_int] using SourceTailWindows.actual_input p z s j
  rw [show travel z L f (coeff p) s = _ from funext hu]
  by_cases hk : k = 0
  · rw [ite_eq_left hk,hk,Mixed.nonzero_zero]
  rw [ite_eq_right hk,Mixed.nonzero_apply _ hk]
  rfl


theorem synth_nonzero (b : ℝ → J F 1) (hb : Integrable b mixed) (x : ℝ) :
    synth mixed (Mixed.nonzero b) x = synth mixed b x - b 0 := by
  have h : Mixed.nonzero b = b - Mixed.spike (b 0) := by
    funext k
    by_cases hk : k = 0
    · simp [hk]
    rw [Mixed.nonzero_apply _ hk,Pi.sub_apply,Mixed.spike_ne _ hk,sub_zero]
  rw [h,BackgroundRemainder.synth_sub hb (Mixed.integrable_spike Mixed.mixed_zero _)]
  congr 1
  refine (integral_congr_ae ?_).trans (Mixed.integral_spike Mixed.mixed_zero _)
  filter_upwards with k
  by_cases hk : k = 0
  · simp [hk]
  simp [Mixed.spike_ne _ hk]

theorem synth_real (b : ℝ → J F 1) (r x : ℝ) :
    synth mixed (r • b) x = r • synth mixed b x := by
  unfold synth
  simp only [Pi.smul_apply,smul_comm _ r]
  exact integral_smul _ _

def increment (b : ℝ → J F 1) (x : ℝ) (y : both F) :=
  coordCLM (both F) 1 0 y (synth mixed b x) - coordCLM (both F) 1 0 y (synth mixed b 0)

theorem projected {v : space mixed P.L (both F)} {b c : ℝ → J F 1}
    (hb : Integrable b mixed) (hc : Represents P v c)
    (r x : ℝ) (y : both F) :
    increment (Mixed.nonzero (c - r • b)) x y =
      SourceCoupling.Q P v x y - SourceCoupling.Q P v 0 y - r • increment b x y := by
  have hi : Integrable (r • b) mixed := hb.smul r
  have h := hc.1.sub hi
  rw [increment,synth_nonzero _ h,synth_nonzero _ h,
    BackgroundRemainder.synth_sub hc.1 hi,BackgroundRemainder.synth_sub hc.1 hi,
    synth_real,synth_real]
  simp only [map_sub,ContinuousLinearMap.map_smul_of_tower,hc.2,increment,smul_sub]
  abel

theorem fifth_increment (hp : P.p = Weighted.p F) (hc : P.c = HeatKernel.coefficient P.α)
    (h : StripWaveAssembly.Frozen p N)
    (hr : SourceTailWindows.Regular ha h1 F he d κ L f (coeff p) (seed g 2) z (Icc a 0))
    {s : ℝ} (hs : s ∈ Icc a 0)
    (hα : P.α = α) (hL : P.L = κ s) (hχ : P.χ = fun r => GevreyBump.ρ (r/d))
    {v : space mixed P.L (both F)}
    (hv : ∀ᵐ k ∂mixed, v.val k = WaveVarying.modes z s k + StripWaveAssembly.mode L f (coeff p) s k) :
    let r := SourceTail.fifth ha h1 F he d κ L f (coeff p) (seed g 2) z
    let b := assemble 0 (StripWaveEquation.nonlinear p s)
    ∀ x y, increment (fun k => SourceTailWindows.mixed r k s) x y =
      SourceCoupling.Q P v x y - SourceCoupling.Q P v 0 y - (f/κ s) • increment b x y := by
  intro r b x y
  obtain ⟨hb,c,hr',heq⟩ := fifth P hp hc h hr hs hα hL hχ hv
  rw [heq]
  exact projected P hb hr' _ _ _

end Finite

end Gsqg.SourceTailSynthesis

module

public import Gsqg.LateTailPiece
public import Gsqg.SourceTailInitial
public import Gsqg.SlowProjection
public import Gsqg.LateLinearPotential
public import Gsqg.LateExteriorBounds

@[expose] public section

/-!
# Frozen potential on the late physical interval

The two frozen terms have one common ratio of scales. Recover them
before projecting the source at zero horizontal frequency. The linear
mask |k| ≥ 1 is exact on the zero-mean integer spectrum of the tail.
-/

noncomputable section
namespace Gsqg.LateFrozenPotential
open Set MeasureTheory Filter
open scoped Gsqg.GraphFront
open Weighted (Front both)
open WaveAssembly (seed)
open StripWave (mu)
open StripWaveTail (coeff)
open StripWaveAssembly (mode)
open TimeChange (clock physical)
open LateSpace (Params J)
open LateSymbolLimit (Space Scale Symbol waveFinite waveFrozen waveCut)
open LateExteriorBounds (sample)
open SourceTailPotential (Absolute field)
open StarProduct (synth)
open Mixed (mixed assemble)
open VerticalJet (coordCLM)

set_option maxHeartbeats 720000
set_option maxRecDepth 7200

variable {F : Front} {P : Params} {α d L f N K G s t T lo : ℝ}
  {ha : 0 < α} {h1 : α < 1} {he : F.ε ≤ 1/10} {hl : 0 ≤ f}
  {g : WaveCone.Frozen F ha h1 f (mu L) K G (WaveAssembly.pair F ha h1 f)}
  {p : WaveHigh.Series F he ha h1 f (mu L) hl (seed g 0)}
  {κ ν phys : ℝ → ℝ}

theorem support (h : StripWaveAssembly.Frozen p N) (s k : ℝ) (hk : ¬ 1 ≤ |k|) :
    mode L f (coeff p) s k = 0 := by
  by_cases hm : k ∈ range Mixed.integers
  · obtain ⟨j,rfl⟩ := hm
    have hj : j = 0 := by
      by_contra hn
      exact hk (SourceTail.nonzero_mode hn)
    rw [hj,Mixed.integers_apply,Int.cast_zero,mode,h.tail.major.zero,map_zero]
  simp [mode,StripWave.waveMode,assemble,hm]

theorem frozen_coeff (p : WaveHigh.Series F he ha h1 f (mu L) hl (seed g 0)) (s k : ℝ) :
    assemble 0 (SourceTailPotential.linear ha h1 F f (StripWaveEquation.trace p s)) k =
      SourceCutoff.full ha h1 F (f*k) (mode L f (coeff p) s k) := by
  by_cases hk : k ∈ range Mixed.integers
  · obtain ⟨j,rfl⟩ := hk
    simp only [Mixed.integers_apply,mode,StripWave.waveMode,Mixed.assemble_int]
    rfl
  simp [mode,StripWave.waveMode,assemble,hk]

theorem samples (h : StripWaveAssembly.Frozen p N)
    (A : Symbol lo (J F) (J F)) (hw : A.mask = LateSymbolLimit.wave)
    (a : Scale P.I lo) (Y : Space P.I (J F)) (s : ℝ) (heq : a.val (P.clamp s) = κ s)
    (hY : ∀ᵐ k ∂mixed, Y k (P.clamp s) = mode L f (coeff p) s k) :
    (fun k => sample P (A.act a Y) k s) =ᵐ[mixed]
      fun k => A.op (κ s) k (mode L f (coeff p) s k) := by
  filter_upwards [A.act_ae a Y,hY] with k hv hu
  simp only [sample,hv]
  by_cases hk : 1 ≤ |k|
  · rw [A.path_eq a (show k ∈ A.mask by rw [hw]; exact hk),heq,hu]
  have hn : k ∉ A.mask := by rw [hw]; exact hk
  rw [A.path_out a hn,support h s k hk,map_zero]
  rfl

open SourceTailInitial (output frozen moving)

theorem parts (h : StripWaveAssembly.Frozen p N)
    (hL : 1 ≤ L) (hf : 0 < f) (hs : s ≤ 0) (habs : Absolute p s)
    (x : ℝ) (y : both F) :
    field p s x y = output (frozen p s) x y +
      output (assemble 0 (StripWaveEquation.nonlinear p s)) x y := by
  have hsum {u : ℤ → J F} (hu : Summable fun k => ‖u k‖) :
      Summable fun k : ℤ => Multilinear.phase (k*x) * coordCLM (both F) 1 0 y (u k) := by
    refine Summable.of_norm_bounded hu fun k => ?_
    rw [norm_mul,Multilinear.norm_phase,one_mul]
    exact VerticalJet.norm_coordCLM_le ..
  have hl' := SourceTailPotential.linear_summable h hL hf hs
  have hn := SourceTailPotential.nonlinear_summable h habs
  unfold output frozen
  rw [← SourceTailPotential.synth_symbol h hL hf hs habs x y,
    SourceTailSynthesis.synth_atoms (SourceTailPotential.symbol_summable h hL hf hs habs),
    SourceTailSynthesis.synth_atoms hl',SourceTailSynthesis.synth_atoms hn,
    ← (hsum hl').tsum_add (hsum hn)]
  refine tsum_congr fun k => ?_
  rw [SourceTailPotential.symbol,Pi.add_apply,map_add,mul_add]

theorem potential_re (h : StripWaveAssembly.Frozen p N)
    (hL : 1 ≤ L) (hf : 0 < f) (hs : s ≤ 0) (habs : Absolute p s)
    (hc : clock T ν t = s) (hκ : phys t = κ s) (x : ℝ) (y : both F) :
    LateTailPiece.potential p T ν phys ((t,x),y) =
      ((f/κ s) • output (frozen p s) x y +
       (f/κ s) • output (assemble 0 (StripWaveEquation.nonlinear p s)) x y).re := by
  change f / phys t * (field p (clock T ν t) x y).re = _
  rw [hκ,hc,parts h hL hf hs habs,← smul_add,Complex.real_smul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem potential (h : StripWaveAssembly.Frozen p N)
    (hL : 1 ≤ L) (hf : 0 < f) (hs : s ≤ 0) (habs : Absolute p s)
    (hr : ∀ x y, y ∈ both F → ((field p s x y).re : ℂ) = field p s x y)
    (hc : clock T ν t = s) (hκ : phys t = κ s) (x : ℝ) (y : both F) :
    (LateTailPiece.potential p T ν phys ((t,x),y) : ℂ) =
      (f/κ s) • output (frozen p s) x y +
      (f/κ s) • output (assemble 0 (StripWaveEquation.nonlinear p s)) x y := by
  change ((f / phys t * (field p (clock T ν t) x y).re : ℝ) : ℂ) = _
  rw [hκ,hc,Complex.ofReal_mul,hr x y y.property,parts h hL hf hs habs,
    ← smul_add,Complex.real_smul]

/-- The symbol in the moving part of r₃ is the finite-cutoff first
variation with the signed physical frequency κ(s)k. -/
theorem moving_linear (h : StripWaveAssembly.Frozen p N)
    (hL : 1 ≤ L) (hd : 8 ≤ d) (hs : s ≤ 0) (hκ : 0 < κ s) (x : ℝ) (y : both F) :
    let U := fun k => Multilinear.phase (k*x) * KernelAssembly.finiteSymbol GevreyBump.ρ d α
      (KernelInfinity.coeff α) (GraphFront.signed F) (VerticalJet.domain F.ε) (κ s*k) y
      (GraphIncrement.profile (SlowProjection.front F 1 (mode L f (coeff p) s k)))
    Integrable U mixed ∧ output (moving ha h1 hd κ L f (coeff p) s) x y =
        ∫ k, U k ∂mixed := by
  intro U
  let u := moving ha h1 hd κ L f (coeff p) s
  have hu := SourceTailInitial.integrable_moving h hL hd hs hκ
  have hi := Push.integrable_phase (S := fun k => k) hu measurable_id x
  have heq : U = fun k => coordCLM (both F) 1 0 y
      (Complex.exp (↑(k*x)*Complex.I) • u k) := by
    funext k
    rw [map_smul,smul_eq_mul,VerticalJet.coordCLM_apply]
    unfold u moving
    rw [SlowProjection.symbol_formula F 1 he ha h1 hd]
    simp only [U,Multilinear.phase,mul_comm Complex.I]
  rw [heq]
  exact ⟨(coordCLM _ _ 0 y).integrable_comp hi,
    ((coordCLM _ _ 0 y).integral_comp_comm hi).symm⟩

/-- The frozen linear term uses the uncut multiplier at f, with
no division by k at the zero atom. -/
theorem frozen_linear (h : StripWaveAssembly.Frozen p N)
    (hL : 1 ≤ L) (hf : 0 < f) (hs : s ≤ 0) (x : ℝ) (y : both F) :
    let U := fun k => Multilinear.phase (k*x) *
      StripWave.linearSymbol F α |f*k| 0 (mode L f (coeff p) s k) y
    Integrable U mixed ∧ output (frozen p s) x y = ∫ k, U k ∂mixed := by
  intro U
  have hu := SourceTailInitial.integrable_frozen h hL hf hs
  have hi := Push.integrable_phase (S := fun k => k) hu measurable_id x
  have heq : U = fun k => coordCLM (both F) 1 0 y
      (Complex.exp (↑(k*x)*Complex.I) • frozen p s k) := by
    funext k
    rw [map_smul,smul_eq_mul,VerticalJet.coordCLM_apply,frozen,frozen_coeff]
    simp only [U,Multilinear.phase,mul_comm Complex.I,
      ← SourceTailPotential.full_eval ha h1 _ _ y.property,WaveKernel.value,
      Compactness.rep_of_mem _ y.property]
  rw [heq]
  exact ⟨(coordCLM _ _ 0 y).integrable_comp hi,
    ((coordCLM _ _ 0 y).integral_comp_comm hi).symm⟩

section Linear

open LateLinearPotential (Follows)

def Matches (P : Params) (Y : Space P.I (J F))
    (p : WaveHigh.Series F he ha h1 f (mu L) hl (seed g 0)) : Prop :=
  ∀ t : Icc P.a 0, ∀ᵐ k ∂mixed, Y k (P.clamp t) = mode L f (coeff p) t k

private theorem output_eq {u v : ℝ → J F} (h : u =ᵐ[mixed] v) (x : ℝ) (y : both F) :
    output u x y = output v x y := by
  unfold output synth
  apply congrArg
  exact integral_congr_ae (h.mono fun k hk => by simp only [hk])

theorem finite_field (h : StripWaveAssembly.Frozen p N) (hd : 8 ≤ d) (hlo : 0 < lo)
    (a : Scale P.I lo) (Y : Space P.I (J F)) (haeq : Follows P a κ) (hY : Matches P Y p)
    (t : Icc P.a 0) (x : ℝ) (y : both F) :
    LateLinearPotential.field P ((waveFinite ha h1 hd F hlo).act a Y) t x y =
      output (moving ha h1 hd κ L f (coeff p) t) x y :=
  output_eq (samples h (waveFinite ha h1 hd F hlo) rfl a Y t (haeq t) (hY t)) x y

theorem frozen_field (h : StripWaveAssembly.Frozen p N) (hd : 8 ≤ d)
    (hlo : 0 < lo) (hf : lo ≤ f) (a : Scale P.I lo) (Y : Space P.I (J F))
    (haeq : Follows P a κ) (hY : Matches P Y p) (t : Icc P.a 0) (x : ℝ) (y : both F) :
    LateLinearPotential.field P ((waveFrozen ha h1 hd F hlo hf).act a Y) t x y =
      (f/κ t) • output (frozen p t) x y := by
  have ha' : (fun k => sample P ((waveFrozen ha h1 hd F hlo hf).act a Y) k t) =ᵐ[mixed]
      (f/κ t) • frozen p t := by
    filter_upwards [samples h (waveFrozen ha h1 hd F hlo hf) rfl a Y t (haeq t) (hY t)]
      with k hk
    rw [hk,Pi.smul_apply,frozen,frozen_coeff]
    rfl
  refine (output_eq ha' x y).trans ?_
  rw [output,SourceTailSynthesis.synth_real,ContinuousLinearMap.map_smul_of_tower,output]

theorem third (h : StripWaveAssembly.Frozen p N) (hd : 8 ≤ d)
    (hlo : 0 < lo) (hf : lo ≤ f) (a : Scale P.I lo) (Y : Space P.I (J F))
    (haeq : Follows P a κ) (hY : Matches P Y p) :
    LateLinearPotential.field P ((waveFinite ha h1 hd F hlo).act a Y) -
      LateLinearPotential.field P ((waveFrozen ha h1 hd F hlo hf).act a Y) =
        SourceTailInitial.third hd κ p P := by
  funext t x y
  simp only [Pi.sub_apply,finite_field h hd hlo a Y haeq hY,
    frozen_field h hd hlo hf a Y haeq hY,SourceTailInitial.third]

theorem linear (h : StripWaveAssembly.Frozen p N) (hd : 8 ≤ d)
    (hlo : 0 < lo) (hf : lo ≤ f) (a : Scale P.I lo) (X Y : Space P.I (J F))
    (haeq : Follows P a κ) (hY : Matches P Y p) :
    LateLinearPotential.field P (LateLinearPotential.linear ha h1 hd hlo hf a X Y) =
      LateLinearPotential.field P ((waveCut ha h1 hd F hlo).act a X) +
        SourceTailInitial.third hd κ p P := by
  rw [LateLinearPotential.field_linear,← third h hd hlo hf a Y haeq hY,add_sub_assoc]

end Linear

section Nonlinear

open VerticalJet (Jet domain)
open SourceTailSynthesis (atoms wave summable_wave lattice_eq term)
open SlowProjection (front)
open SourceTail (total)
open Multilinear (frequencies)
open WavePhysical (grid)

private def data (F : Front) (he : F.ε ≤ 1/10) (ha : 0 < α) (h1 : α < 1)
    (hl : 0 ≤ f) : GraphLinear.Data (both F) where
  α := α
  c := HeatKernel.coefficient α
  ε := F.ε
  L := f
  χ := fun _ => 1
  p := Weighted.p F
  small := ha
  upper := h1
  positive := (HeatKernel.coefficient_pos ha h1).le
  scale := hl
  cutoff := measurable_const
  bounded := fun _ => by simp
  signed := KernelProfile.Signed.front F he
  shape := KernelProfile.both_eq F

private theorem tuples (n : ℕ) {q : ℝ → Prop} (h : ∀ᵐ k ∂mixed, q k) :
    ∀ᵐ k ∂frequencies (Fin n) mixed, ∀ i, q (k i) :=
  ae_all_iff.mpr fun i =>
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => mixed) i).ae h

private theorem form_grid (he : F.ε ≤ 1/10) (ha : 0 < α) (h1 : α < 1)
    (hl : 0 ≤ f) (u : ℤ → J F) {V : ℝ → Jet (domain F.ε) 1}
    (hv : ∀ᵐ k ∂mixed, V k = front F 1 (assemble 0 u k))
    (x : ℝ) (y : both F) (j : ℕ) :
    KernelExpansion.form mixed α (HeatKernel.coefficient α) (fun _ => 1)
      (GraphFront.signed F) f x y V j =
    ∫ k, term (data F he ha h1 hl) u x y j k ∂frequencies (Fin (j+2)) grid := by
  have hq := tuples (j+2) hv
  rw [KernelExpansion.form,← SourceTailSynthesis.restrict_product
    (SourceTailSynthesis.off_grid (data F he ha h1 hl) u x y j)]
  refine integral_congr_ae ?_
  filter_upwards [hq] with k hk
  simp only [KernelTaylor.modeTerm,term,Multilinear.spectral,Multilinear.mode,hk,
    GraphIncrement.profile,front,SlowProjection.reindex_rep,WaveKernel.value]
  rfl

private theorem lattice_sum (he : F.ε ≤ 1/10) (ha : 0 < α) (h1 : α < 1)
    (hl : 0 ≤ f) (u : ℤ → J F) {V : ℝ → Jet (domain F.ε) 1}
    (hv : ∀ᵐ k ∂mixed, V k = front F 1 (assemble 0 u k))
    (hs : Summable fun i => ‖SourceTail.symbol (atoms (data F he ha h1 hl) he) u i‖)
    (x : ℝ) (y : both F) :
    output (assemble 0 (SourceTail.nonlinear (atoms (data F he ha h1 hl) he) u)) x y =
      ∑' j, KernelExpansion.form mixed α (HeatKernel.coefficient α) (fun _ => 1)
        (GraphFront.signed F) f x y V j := by
  let A := data F he ha h1 hl
  have hw := summable_wave A he hs x y
  rw [output,SourceTailSynthesis.synth_atoms (u := SourceTail.nonlinear (atoms A he) u)
    (SourceTailSynthesis.push_summable hs)]
  trans ∑' i, wave A u he x y i
  · apply HasSum.tsum_eq
    apply (hw.of_norm.hasSum.tsum_fiberwise total).congr_fun
    intro k
    have hk : Summable (fun i : total ⁻¹' ({k} : Set ℤ) => SourceTail.symbol (atoms A he) u i) :=
      hs.of_norm.subtype _
    rw [SourceTail.nonlinear,SourceTail.push,(coordCLM (both F) 1 0 y).map_tsum hk,
      ← tsum_mul_left]
    refine tsum_congr fun i => ?_
    change Multilinear.phase (k*x)*_ = Multilinear.phase ((total i.val:ℝ)*x)*_
    rw [show total i.val = k from i.property]
  rw [hw.of_norm.tsum_sigma]
  refine tsum_congr fun j => ?_
  rw [form_grid he ha h1 hl u hv,WavePhysical.product_integral]
  · exact tsum_congr fun k => (lattice_eq A u he rfl rfl x y j k).symm
  exact (hw.sigma_factor j).congr fun k =>
    congrArg (fun z : ℂ => ‖z‖) (lattice_eq A u he rfl rfl x y j k).symm

/-- The complete nonlinear part is evaluated at the frozen first
harmonic plus the same tail, including the zero output atom. -/
theorem nonlinear (h : StripWaveAssembly.Frozen p N) (habs : Absolute p s)
    {V : ℝ → Jet (domain F.ε) 1}
    (hv : ∀ᵐ k ∂mixed, V k = front F 1 (assemble 0 (StripWaveEquation.input p s) k))
    (x : ℝ) (y : both F) :
    output (assemble 0 (StripWaveEquation.nonlinear p s)) x y =
      ∑' j, KernelExpansion.form mixed α (HeatKernel.coefficient α) (fun _ => 1)
        (GraphFront.signed F) f x y V j := by
  have hU : SourceTail.uncut ha h1 F he f = atoms (data F he ha h1 hl) he := by
    rw [SourceTail.uncut,dite_eq_left hl]
    rfl
  have hN := funext fun k => (SourceTailWindows.frozen_nonlinear h s k habs).symm
  rw [SourceTailWindows.frozen_input h,hU] at hN
  rw [hN]
  refine lattice_sum he ha h1 hl (StripWaveEquation.input p s) hv ?_ x y
  rw [Absolute,SourceTailWindows.unscaled,SourceTailWindows.frozen_input h,hU] at habs
  exact habs

end Nonlinear

end Gsqg.LateFrozenPotential

module

public import Gsqg.FirstGraphSolve
public import Gsqg.FirstNonlinearOperator
public import Gsqg.FirstResidualIdentity
public import Gsqg.WavePhysical

@[expose] public section

/-!
# Full-kernel wave source on the first strip

The product measure on the fractional grid restricts to the product of
integer counting measures. Each homogeneous wave term vanishes off that
product, since even one missing input kills the multilinear integrand.
After summing over arities we recover every coefficient, including the
zeroth coefficient, by uniqueness of the synthesized vertical jet.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Gsqg.GraphFront ENNReal

namespace Gsqg.FirstWaveSource

open Weighted (Front both)
open VerticalJet (domain component coordCLM)
open Mixed (first firstGrid integers)
open Multilinear (frequencies spectral mode phase)
open FirstWaveGrid (extend)
open FirstRemainder (Scale J)
open FirstGraphSolve (Prescribed wave waveSource a nonlin)
open FirstLinear (freq)
open FirstNonlinear (Vector Curve Represents)
open FirstSourceControl (Times)
open GraphLinear (Data)
open GraphRemainder (residualTerm)
open KernelCutoff (fullData)
open WaveSummation (series joint weight_one)
open WaveBootstrap (weight)
open WavePhysical (grid tail out)
open WaveCoefficients (Coeff)

set_option maxHeartbeats 700000
set_option maxRecDepth 3000

variable {N : ℕ} {F : Front} {α l : ℝ} {P : Data (both F)}

/-- Restriction to integer atoms carries no factor from the period. -/
theorem restrict_integers (hN : 0 < N) : (first N hN).restrict (range integers) = grid := by
  ext s hs
  rw [Measure.restrict_apply hs,first,grid,Mixed.atoms,Mixed.atoms,
    Measure.sum_apply_of_countable,Measure.sum_apply_of_countable]
  rw [FirstWaveGrid.tsum_grid hN (f := fun k => Measure.dirac k (s ∩ range integers))]
  · exact tsum_congr fun i => by
      have hi : (i:ℝ) ∈ range integers := ⟨i,rfl⟩
      by_cases h : (i:ℝ) ∈ s
      · rw [Mixed.integers_apply,Measure.dirac_apply,Measure.dirac_apply,
          indicator_of_mem (show (i:ℝ) ∈ s ∩ range integers from ⟨h,hi⟩),indicator_of_mem h]
      · rw [Mixed.integers_apply,Measure.dirac_apply,Measure.dirac_apply,
          indicator_of_notMem (show (i:ℝ) ∉ s ∩ range integers from fun hs => h hs.1),
          indicator_of_notMem h]
  · intro k hk
    simp [Measure.dirac_apply,hk]

theorem restrict_product (hN : 0 < N) {n : ℕ} {g : (Fin n → ℝ) → ℂ}
    (hg : ∀ k, ∀ i, k i ∉ range integers → g k = 0) :
    (∫ k, g k ∂frequencies (Fin n) (first N hN)) = ∫ k, g k ∂frequencies (Fin n) grid := by
  have h (k : Fin n → ℝ) (hk : k ∉ Set.univ.pi (fun _ => range integers)) : g k = 0 := by
    by_contra hne
    exact hk fun i _ => by_contra fun hi => hne (hg k i hi)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h,frequencies,
    Measure.restrict_pi_pi]
  simp only [restrict_integers hN,frequencies]

theorem atom_eq (u : ℤ → J F) (k y : ℝ) :
    WaveKernel.value F 1 (extend u k) y = GraphIncrement.profile (WaveAtomGraph.atom F u k) y := by
  by_cases hk : k ∈ range integers
  · obtain ⟨j,rfl⟩ := hk
    rw [Mixed.integers_apply,FirstWaveGrid.extend_int,WaveAtomGraph.profile_atom]
  rw [FirstWaveGrid.extend_out _ hk]
  have hz : WaveAtomGraph.atom F u k = 0 := FirstWaveGrid.extend_out _ hk
  simp [hz,WaveKernel.value,GraphIncrement.profile,VerticalJet.rep_zero]

theorem off_grid (u : ℤ → J F) (l α x y : ℝ) (q : ℕ) (k : Fin (q+2) → ℝ)
    (i : Fin (q+2)) (hi : k i ∉ range integers) :
    KernelTaylor.modeTerm α (HeatKernel.coefficient α) (fun _ => 1) (GraphFront.signed F)
      l x y (WaveAtomGraph.atom F u) q k = 0 := by
  have hz : WaveAtomGraph.atom F u (k i) = 0 := FirstWaveGrid.extend_out _ hi
  rw [KernelTaylor.modeTerm,spectral,mode]
  apply mul_eq_zero_of_right
  apply integral_eq_zero_of_ae
  refine ae_of_all _ fun z => ?_
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
  simp [hz,GraphIncrement.profile,VerticalJet.rep_zero]

/-- Transfer one term at a time. Only equality on the fractional atoms
is required of the input representative. -/
theorem homogeneous {hN : 0 < N} {u : ℤ → J F}
    {v : FirstNonlinear.Coeff hN P}
    (hp : P.p = Weighted.p F) (hc : P.c = HeatKernel.coefficient α)
    (hα : P.α = α) (hl : P.L = l)
    (hv : ∀ j, v.val (freq N j) = extend u (freq N j))
    (x : ℝ) (y : both F) (q : ℕ) :
    residualTerm (fullData P) 0 v 0 q x y =
      KernelExpansion.form grid α (HeatKernel.coefficient α) (fun _ => 1)
        (GraphFront.signed F) l x y (WaveAtomGraph.atom F u) q := by
  have he : v.val =ᵐ[first N hN] extend u := Mixed.ae_atoms_iff.mpr hv
  have hq : ∀ᵐ k ∂frequencies (Fin (q+2)) (first N hN), ∀ i, v.val (k i) = extend u (k i) :=
    ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin (q+2) => first N hN) i).ae he
  erw [FirstResidualIdentity.origin (fullData P) v x y q,GraphDirectional.diagonal,GraphLinearJet.form_eq,
    KernelExpansion.form,← restrict_product hN (off_grid u l α x y q)]
  simp only [ModeIntegral.Family.form,ModeIntegral.Family.term,Pi.zero_apply,iteratedDeriv_zero,
    GraphLinearJet.family,fullData,Fintype.card_fin]
  change (∫ k, spectral (CauchyKernel.coefficient (q+1) P.α P.c (fun _ => 1)
    (fun z => (P.p z : ℂ)) y) P.L y (fun _ z => WaveKernel.value F 1 (v.val z))
    x k ∂frequencies (Fin (q+2)) (first N hN)) = _
  rw [hp,hc,hα,hl]
  refine integral_congr_ae ?_
  filter_upwards [hq] with k hk
  simp only [KernelTaylor.modeTerm,spectral,mode,hk,atom_eq]
  rfl

variable {s : Scale} {he : F.ε ≤ 1/10} {ha : 0 < α} {h1 : α < 1}
    {A : Coeff (J F)} {R : ℝ} (p : Prescribed s he ha h1 R A)

include p in
theorem budget {t} (ht : t ∈ s.I) :
    Summable (fun k => weight s.l k * ‖series A (a s t) k‖) ∧
    Summable (fun q : ℤ × ℕ => weight s.l q.1 *
      ‖out he ha h1 s.weight.le (series A (a s t)) q.1 q.2‖) := by
  have ht' : 0 ≤ a s t := (StripWave.amplitude_pos s.pos _ _).le
  have hu : a s t ≤ s.r := StripWave.amplitude_le s.pos s.weight ht.2
  have hx : a s t ∈ Icc 0 R := ⟨ht',by linarith [p.margin]⟩
  obtain ⟨hs,hb⟩ := p.solves.weight_sum _ hx
  have hn := FirstGraphSolve.radial_norm p (ht := ht)
  constructor
  · apply Summable.of_nonneg_of_le
      (fun k => mul_nonneg (WaveBootstrap.weight_nonneg s.weight.le k) (norm_nonneg _)) _
      hs.prod_symm.prod
    intro k
    refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hn k))
      (WaveBootstrap.weight_nonneg s.weight.le k)).trans_eq ?_
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [FirstGraphSolve.radial,norm_smul,Real.norm_of_nonneg (pow_nonneg ht' _),
      joint,mul_left_comm]
    rfl
  have hw := weight_one s.weight.le
  have hm := WaveTame.atoms F he ha h1 s.l s.weight.le
  have hc := WaveTame.constant_nonneg F α
  have htop := WaveOutput.major_sum hw (WaveOutput.every_output hw hm hc ht' hs hb)
  exact Summable.of_nonneg_of_le
    (fun q => mul_nonneg (WaveBootstrap.weight_nonneg s.weight.le q.1) (norm_nonneg _))
    (WaveOutput.dominate hw (WaveKernel.multilinear F he ha h1 s.l s.weight.le)
      (WaveSummation.absolute hw hm hc ht' hs hb) ⟨ht',le_rfl⟩
      (fun k => (hn k).of_norm)) htop

theorem synth {u : ℤ → J F} (hN : 0 < N) (hu : Summable (fun k => ‖u k‖))
    (x : ℝ) (y : both F) :
    component (both F) 1 0 (StarProduct.synth (first N hN) (extend u) x) y =
      WavePhysical.synth u x ⟨y,(WavePhysical.faces (F := F)).le y.property⟩ := by
  let f (k : ℤ) := Complex.exp (↑((k:ℝ)*x) * Complex.I) • u k
  have hs : Summable f := Summable.of_norm_bounded hu fun k => by
    rw [show f k = phase (k*x) • u k by unfold f phase; rw [mul_comm _ Complex.I]]
    rw [norm_smul,Multilinear.norm_phase,one_mul]
  rw [FirstWaveGrid.synthesis hN hu]
  change coordCLM (both F) 1 0 y (∑' k, f k) = _
  rw [(coordCLM (both F) 1 0 y).map_tsum hs,WavePhysical.synth]
  apply tsum_congr
  intro k
  unfold f
  rw [map_smul,smul_eq_mul,phase,mul_comm _ Complex.I]
  rfl

/-- Absolute convergence in arity and output yields the actual
representative directly for the prescribed wave. -/
theorem represented {w : Curve s.grid P s.L}
    (p : Prescribed s he ha h1 R A)
    (hp : P.p = Weighted.p F) (hc : P.c = HeatKernel.coefficient α)
    (hα : P.α = α) (hl : P.L = s.l)
    (hw : ∀ t j, (w t).val (freq s.m j) = wave s A j t) :
    Represents s.grid (fullData P) 0 w 0
      (fun t => extend (nonlin s he ha h1 A t)) := by
  constructor
  · intro u
    exact (FirstWaveGrid.integrable_iff s.grid _).mpr
      (WaveAtomGraph.unweighted F _ s.weight.le (WavePhysical.tail_weight
        (budget p u.property).2))
  intro u x y
  obtain ⟨hu,hr⟩ := budget p u.property
  have hq := homogeneous (hN := s.grid) (v := w u) (u := series A (a s u))
    hp hc hα hl (hw u) x y
  have ht := WaveAtomGraph.unweighted F _ s.weight.le (WavePhysical.tail_weight hr)
  let z : domain F.ε := ⟨y,(WavePhysical.faces (F := F)).le y.property⟩
  let B := fun (k : ℤ) i => phase (k*x) * WavePhysical.eval z
    (out he ha h1 s.weight.le (series A (a s u)) k i)
  have hs : Summable (Function.uncurry B) := by
    apply Summable.of_norm_bounded (WavePhysical.output_norm hr)
    intro d
    change ‖B d.1 d.2‖ ≤ _
    unfold B
    rw [norm_mul,Multilinear.norm_phase,one_mul]
    exact WavePhysical.eval_le z _
  have hf := WaveAtomGraph.profile_atom F (series A (a s u))
  simp only [Pi.zero_apply,hq]
  erw [synth s.grid ht x y]
  have hsum := (summable_nat_add_iff 2).mpr hs.prod_symm.prod
  refine (Summable.hasSum_iff ?_).mpr ?_
  · exact hsum.congr fun q => (WavePhysical.form_eq (he := he) (ha := ha) (h1 := h1)
      (hl := s.weight.le) hf hu x z q).symm
  exact WavePhysical.nonlinear_eq hf hu hr x z

/-- The first grid contains the full integer-wave output, with the
remaining modes identically zero. No derivative or projection is needed
for this identification. -/
theorem identify {W : Vector s.L F} {w : Curve s.grid P s.L}
    (p : Prescribed s he ha h1 R A)
    (hp : P.p = Weighted.p F) (hc : P.c = HeatKernel.coefficient α)
    (hα : P.α = α) (hl : P.L = s.l)
    (hw : ∀ t j, (w t).val (freq s.m j) = wave s A j t)
    (hW : Represents s.grid (fullData P) 0 w 0 W)
    (t : Times s.L) (j : ℤ) :
    W t (freq s.m j) = waveSource s he ha h1 A j t :=
  hW.grid (represented p hp hc hα hl hw) t j

end Gsqg.FirstWaveSource

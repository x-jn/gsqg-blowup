module

public import Gsqg.FirstVerticalBudget
public import Gsqg.OuterInputs

@[expose] public section

/-!
# First-strip dynamics for the assigned data

From the corrected graph equation and the level-set velocity identity,
construct the physical solution before passing to the Fourier multiplier.
The polynomial lower bound for the width absorbs the exponentially small
exterior source even after rescaling. All constants in the matrix estimates
are chosen before the exterior-size parameter and the scale threshold.
-/

noncomputable section
namespace Gsqg.FirstStageSolution

open MeasureTheory Real Filter Set FirstStretch FirstScale
open FirstTransport (first)
open FirstMatrix (delta width scalar Graph Evolution)
open HeatVelocity (kernel)
open GevreyBump (ρ)
open LevelVelocity (Kd Gd)
open MatrixContinuity (rotatedGradient)
open StripSpace (Parameters)
open StripSource (Family Admissible firstRegion)
open Outer (firstMatrix)
open scoped Topology ContDiff GraphFront

set_option maxRecDepth 10000

variable {α γ T f L δ c lo hi B : ℝ} {P : Weighted.Front} {b : Parameters}

/-- A uniform estimate for a bounded cell source. No smoothness near
the truncation interface is required. -/
def mass (α : ℝ) := ∫ y in cell, ‖kernel α y‖

theorem velocity_bound (hα : 0 < α) (h1 : α < 1)
    {q : Field} (hb : ∀ z, |q z| ≤ B) (z : Point) :
    ‖TorusKernel.velocity (kernel α) q z‖ ≤ mass α * B := by
  let k := fun z : Point => ‖kernel α z‖
  have hp : Periodic k := fun y j => congrArg (‖·‖) (HeatVelocity.kernel_periodic α y j)
  have hi : IntegrableOn k cell := (HeatVelocity.kernel_integrable hα h1).norm
  have hj := TorusConvolution.integrable_sub_right hp hi z
  unfold TorusKernel.velocity
  refine (norm_integral_le_of_norm_le (hj.mul_const B) (ae_of_all _ fun y => ?_)).trans_eq ?_
  · change ‖q y • kernel α (z-y)‖ ≤ ‖kernel α (y-z)‖*B
    rw [norm_smul,Real.norm_eq_abs,← neg_sub y z,HeatVelocity.kernel_odd,norm_neg,mul_comm]
    exact mul_le_mul_of_nonneg_left (hb y) (norm_nonneg _)
  · rw [integral_mul_const,TorusConvolution.integral_sub_right hp hi]
    rfl

/-- Uniform exponential absorption after dividing by the physical
width. This is where the lower bound for the terminal frequency is used. -/
theorem absorb (hα : 0 < α) (h1 : α < 1) (hc : 0 < c) (hlo : 0 < lo) :
    ∀ᶠ L : ℝ in atTop, ∀ f : ℝ, lo ≤ f →
      mass α * exp (-c * L) ≤ delta α L f * freq L := by
  let D := countExponent α
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (D+(78:ℕ)) c hc).const_mul
    (mass α)
  rw [mul_zero] at h
  filter_upwards [eventually_ge_atTop 2,h.eventually (ge_mem_nhds hlo)] with L hL he
  intro f hf
  have hl : 0 < L := by linarith
  obtain ⟨_,hN,hN'⟩ := waveCount_bounds hα h1 hL
  have hd : lo / L^D ≤ delta α L f := div_le_div₀ (hlo.le.trans hf) hf (hl.trans_le hN) hN'
  have hD := Real.rpow_pos_of_pos hl D
  have h' := (div_le_iff₀ hD).mp hd
  change mass α * (L^(D+(78:ℕ)) * exp (-c * L)) ≤ lo at he
  rw [Real.rpow_add hl,Real.rpow_natCast] at he
  rw [freq,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hD
  linarith only [he,h']

variable {v : Family b (time L)} {x : b.space} {Ψ : Path}
  {Z : LevelGraph.Point → ℝ}

/-- Matching at the transition bands only. The sharp vertical cutoff
in the physical exterior source is allowed elsewhere. -/
def Match (v : Family b (time L)) (x : b.space) (γ : ℝ) (P : Weighted.Front)
    (f : ℝ) (Z : LevelGraph.Point → ℝ) (Ψ : Path) :=
  ∀ t : Icc (0:ℝ) (time L), ∀ z : Point, 3/4 < |z.2| → |z.2| < 5/4 →
    b.δ⁻¹ • (b.amplitude x 0 • TorusKernel.velocity (kernel b.α)
      (first P f b.δ Z t) (b.δ • z) + FirstPlateau.external v x γ t (b.δ • z)) =
    Kd ρ b.α (width b.δ) (scalar P f Z t) z + rotatedGradient (Ψ t) z

/-- Data from the graph and kernel constructions. Regularity
of the initial profile alone enters the spatial smoothness argument. -/
structure Sheet (v : Family b (time L)) (x : b.space) (γ : ℝ)
    (P : Weighted.Front) (f : ℝ) (Z : LevelGraph.Point → ℝ) (Ψ : Path) : Prop where
  period : FirstVerticalBudget.PeriodicGraph P L f b.δ Z
  diff : ∀ t ∈ full L, ∀ X Y : ℝ, 3/4 < |Y| → |Y| < 5/4 → DifferentiableAt ℝ (Ψ t) (X,Y)
  equation : ∀ t ∈ full L, ∀ x, ∀ y ∈ LevelGraph.bands P.ε,
    HasDerivWithinAt (fun s => Z ((s,x),y))
      (f * deriv (LevelGraph.bracket (Gd ρ b.α (width b.δ)) (Weighted.p P)
        (fun _ => f) Z 1 0 (Ψ t) t y) x) (full L) t
  matching : Match v x γ P f Z Ψ
  initial : ContDiff ℝ ∞ (first P f b.δ Z 0)

theorem Sheet.evolution (s : Sheet v x γ P f Z Ψ) (ha : 0 < b.α) (hu : b.α < 1)
    (hd : 0 < b.δ) (hv : Admissible (volume.restrict cell)
      (firstRegion γ b.δ) B (v.firstSource γ))
    (hB : mass b.α * B ≤ b.δ * freq L) :
    Evolution P b.α L f b.δ Z Ψ := by
  refine ⟨s.period,s.diff,s.equation,?_⟩
  intro t ht
  refine FirstMatrix.exterior_bound hd (s.matching ⟨t,ht⟩) (fun z _ => ?_)
  exact (velocity_bound ha hu (hv.bound _) _).trans hB

theorem Sheet.solution (s : Sheet v x γ P f Z Ψ) (ha : 0 < b.α) (hu : b.α < 1)
    (hd : 0 < b.δ) (hd' : b.δ ≤ 1) (hγ : γ ≤ 1/16) (hL : 0 < L)
    (hf : 0 < f) (hv : Admissible (volume.restrict cell)
      (firstRegion γ b.δ) B (v.firstSource γ))
    {w : WaveResolvent.Space P 0} (hG : Graph P w L f Z)
    (hB : FirstVerticalBudget.Budget b.δ (time L) γ
      (FirstVerticalBudget.vel b.α b.δ (first P f b.δ Z))) :
    FirstPlateau.FirstSolution v x γ (first P f b.δ Z) := by
  have ht : 0 < time L := by unfold time; positivity
  have hw := FirstTransport.shape hG.levels (FirstMatrix.unique hL) hG.odd s.period hd hd'
  have he := FirstSmoothInput.level_transport v x ha hu hd hd' ht hf
    (FirstVelocityError.d_pos hd) hG.levels hG.odd s.diff s.equation s.matching
  exact FirstSmoothInput.solution v x ha hu hd hd' hγ ht hv hw s.initial he
    (hB.input rfl (fun _ _ => rfl) x)

/-- Uniform pointwise construction for a single parameter of the assigned
family. The matrix is evaluated on the very same physical solution. -/
theorem uniform (hα : 0 < α) (h1 : α < 1) :
    ∃ εmax : ℝ, 0 < εmax ∧ ∀ P : Weighted.Front, P.ε ≤ 1/10 → P.ε ≤ εmax →
    ∀ lo hi : ℝ, 0 < lo → lo ≤ hi →
    ∃ cA CA : ℝ, 0 < cA ∧ cA ≤ CA ∧ ∀ {c γ : ℝ}, 0 < c → 0 < γ → γ ≤ 1/16 →
    ∀ᶠ L : ℝ in atTop, ∀ (b : Parameters), b.α = α →
    ∀ (ha : 0 < b.α) (hu : b.α < 1) {f u R G z} (g : WaveCone.Frozen P ha hu f u R G z),
    f ∈ Icc lo hi → WeightedBlock.m P (Dispersion.input ha hu le_rfl f) < 0 →
    b.δ = delta b.α L f → ∀ (v : Family b (time L)),
    Admissible (volume.restrict cell) (firstRegion γ b.δ)
      (exp (-c*L)) (v.firstSource γ) →
    ∀ (x : b.space) {Z : LevelGraph.Point → ℝ} {Ψ : Path},
    Graph P (WaveAssembly.seed g 0) L f Z → Sheet v x γ P f Z Ψ →
    FirstPlateau.FirstSolution v x γ (first P f b.δ Z) ∧
    ∀ W : b.space → Path, (∀ t ∈ full L, W x t = first P f b.δ Z t) →
      FirstMatrix.Result cA CA L f (firstMatrix v W x) := by
  obtain ⟨εmax,hεmax,hmat⟩ := FirstMatrix.uniform hα h1
  refine ⟨εmax,hεmax,?_⟩
  intro P he hε lo hi hlo hlh
  obtain ⟨cA,CA,hcA,hCA,hM⟩ := hmat P he hε lo hi hlo hlh
  refine ⟨cA,CA,hcA,hCA,?_⟩
  intro c γ hc hγ hγ'
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop hi,hM,
    FirstVerticalBudget.oriented hα h1 P he hi hγ,absorb hα h1 hc hlo]
    with L hL hL' hm hv' hb
  intro b ha' ha hu f u R G z g hf hm' hδ v hv x Z Ψ hG s
  subst α
  have hf' := hlo.trans_le hf.1
  have hpos : 0 < L := by linarith
  have hd : 0 < b.δ := hδ.symm ▸ (first_amplitude_pos ha hu hL hf').2.1
  have hd' : b.δ ≤ 1 := hδ.symm ▸ (FirstVerticalBudget.scale ha hu hL hf' hf.2 hL').2.1
  have hp := s.period
  rw [hδ] at hp
  have hV := (hv' g hf' hf.2 hG hp).1
  rw [← hδ] at hV
  have hsol := s.solution ha hu hd hd' hγ' hpos hf' hv hG hV
  refine ⟨hsol,?_⟩
  intro W hW
  have hE := s.evolution ha hu hd hv (by rw [hδ]; exact hb f hf.1)
  have hs (t) (ht : t ∈ full L) : ContDiff ℝ ∞ (first P f b.δ Z t) := (hsol.smooth t ht).1
  rw [hδ] at hE hs hW
  exact hm g hf hm' hG hE hs (FirstMatrix.actual_outer hδ hW)

end Gsqg.FirstStageSolution

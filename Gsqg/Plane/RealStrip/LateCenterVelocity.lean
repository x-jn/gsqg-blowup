module

public import Gsqg.EarlyLate
public import Gsqg.StripVelocityCore
public import Gsqg.Plane.RealStrip.Graph

@[expose] public section

/-!
# Velocity comparison at a common horizontal scale

The inverse labels on each closed band have a common contraction
constant. Hence the scalar difference has a bound on the whole plane.
Both scalars have bounded vertical support, so the cost of convolving
their difference is uniform in the physical cutoff radius.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.LateCenter

open Set MeasureTheory
open LevelGraph (Admissible W bands)
open LevelVelocity (Kd slice)
open GevreyBump (ρ)
open Weighted (Front)
open scoped ContDiff NNReal

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

variable {F : Front} {I : Set ℝ} {lam : ℝ → ℝ} {Z : Triple → ℝ}
    {t α d : ℝ}

/-- Only the comparison graph needs simultaneous reflection symmetry. -/
theorem velocity_zero (A : Admissible F.ε I (Weighted.p F) Z)
    (hi : UniqueDiffOn ℝ I) (ht : t ∈ I)
    (hz : ∀ x, ∀ y ∈ bands F.ε, Z ((t,-x),-y) = -Z ((t,x),y)) :
    Kd ρ α d (slice (W (Weighted.p F) lam Z) t) 0 = 0 := by
  let U := slice (W (Weighted.p F) lam Z) t
  have hU (x : Point) : U (-x) = U x := A.W_even hi ht x.1 x.2 hz
  have h := Gsqg.EarlyFinal.mirror_conv
    (Kernel.velocity_odd α (HeatKernel.coefficient α) GevreyBump.even d⁻¹) U 0
  rw [funext hU,neg_zero] at h
  exact Prod.ext (eq_zero_of_neg_eq (congrArg Prod.fst h.symm))
    (eq_zero_of_neg_eq (congrArg Prod.snd h.symm))

private theorem slice_data (A : Admissible F.ε I (Weighted.p F) Z)
    (hi : UniqueDiffOn ℝ I) (ht : t ∈ I) (hl : ContDiffOn ℝ 1 lam I) :
    let U := slice (W (Weighted.p F) lam Z) t
    Continuous U ∧ (∀ z, |U z| ≤ 1) ∧ (∀ z : Point, 5/4 < |z.2| → U z = 0) := by
  have hc := A.W_smooth hi 0 (lam := lam) (by simpa using hl)
    (LevelVelocity.smooth_p F) (by simpa using A.smooth)
  have H (z : Point) := RealStrip.front_bounds (lam := lam) A hi ht z.1 z.2
  exact ⟨(LevelVelocity.slice_smooth (by simpa using hc) ht).continuous,
    fun z => (abs_of_nonneg (H z).1.1).trans_le (H z).1.2,
    fun z hz => (H z).2.2 (by linarith)⟩

/-- The integral subtraction is justified even though neither scalar
needs to be integrable in the horizontal variable. -/
private theorem subtract {U V : Field} (ha : α < 1) (hd : 0 < d)
    (hu : Continuous U) (hv : Continuous V) (hU : ∀ z, |U z| ≤ 1)
    (hV : ∀ z, |V z| ≤ 1) (x : Point) :
    Kd ρ α d (U-V) x = Kd ρ α d U x - Kd ρ α d V x := by
  have hi := LevelVelocity.Kd_integrable GevreyBump.cutoff ha hd
  simp_rw [LevelVelocity.Kd_eq,Kernel.convolve,Pi.sub_apply,sub_smul]
  exact integral_sub (StripVelocityCore.measurable_pairing hi hu.aestronglyMeasurable hU x)
    (StripVelocityCore.measurable_pairing hi hv.aestronglyMeasurable hV x)

/-- The same front and frequency appear in both level integrals. -/
theorem velocity_difference (F : Front) (hα : 0 < α) (ha : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {I : Set ℝ} {lam : ℝ → ℝ} {Z Z' : Triple → ℝ} {t d δ : ℝ},
      Admissible F.ε I (Weighted.p F) Z → Admissible F.ε I (Weighted.p F) Z' →
      UniqueDiffOn ℝ I → t ∈ I → ContDiffOn ℝ 1 lam I → 0 < d → 0 ≤ δ →
      (∀ x, ∀ y ∈ bands F.ε, dist (Z ((t,x),y)) (Z' ((t,x),y)) ≤ δ) →
      ∀ z, ‖Kd ρ α d (slice (W (Weighted.p F) lam Z) t) z -
        Kd ρ α d (slice (W (Weighted.p F) lam Z') t) z‖ ≤ C*δ := by
  obtain ⟨P,hP⟩ := LevelVelocity.front_bound F
  obtain ⟨D,hD,hK⟩ := EarlyVelocity.strip_gsqg (ρ := ρ) hα ha
    (by norm_num : (0:ℝ) < 5/4) (HeatKernel.coefficient α)
    (GevreyBump.cutoff.smooth.of_le (by simp)) (fun r hr => GevreyBump.cutoff.support r hr.le)
  refine ⟨D*(4*(P:ℝ)),by positivity,?_⟩
  intro I lam Z Z' t d δ A A' hi ht hl hd hδ h z
  obtain ⟨hu,hU,hs⟩ := slice_data A hi ht hl
  obtain ⟨hv,hV,hs'⟩ := slice_data A' hi ht hl
  rw [← subtract ha hd hu hv hU hV, mul_assoc D]
  refine hK d⁻¹ (inv_pos.mpr hd).le _ _ (by positivity) ?_ ?_ z
  · intro x
    exact (Real.dist_eq _ _).symm.trans_le
      (Gsqg.EarlyLate.W_distance (X := x.1) (X' := x.1) (Y := x.2)
        A A' hi hi hl hl ht ht hP hδ (h _))
  · intro x hx
    rw [Pi.sub_apply,hs x hx,hs' x hx,sub_self]

end Gsqg.Plane.RealStrip.LateCenter

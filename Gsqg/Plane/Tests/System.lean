module

public import Gsqg.Plane.Statement
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Finite systems of continuous test functions

Uniform convergence on a fixed disk preserves the invertibility of the matrix of
pairings against a dual family of annular functions. The resulting correction is
linear and continuous on the whole Schwartz space. Only its cancellation property
requires the input to be supported in the disk.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Metric
open scoped Topology

namespace Gsqg.Plane.Tests

private abbrev disk : Set E := closedBall 0 8

private theorem disk_compact : IsCompact disk := isCompact_closedBall _ _

private theorem row_integrable {w : E → ℝ} (hw : ContinuousOn w disk) (u : Data) :
    IntegrableOn (fun x => w x * u x) disk :=
  (hw.mul u.continuous.continuousOn).integrableOn_compact disk_compact

/-- The weight need only be continuous on the integration region. -/
private def row (w : E → ℝ) (hw : ContinuousOn w disk) : Data →L[ℝ] ℝ :=
  SchwartzMap.mkCLMtoNormedSpace (fun u : Data => ∫ x in disk, w x * u x) (by
    intro u v
    simp only [add_apply, mul_add]
    exact integral_add (row_integrable hw u) (row_integrable hw v)) (by
    intro a u
    simp only [smul_apply, RingHom.id_apply, smul_eq_mul]
    simp_rw [mul_left_comm (w _) a, integral_const_mul]) (by
    refine ⟨{(0, 0)}, ∫ x in disk, ‖w x‖, integral_nonneg (fun _ => norm_nonneg _), ?_⟩
    intro u
    rw [Finset.sup_singleton]
    change ‖∫ x in disk, w x * u x‖ ≤ (∫ x in disk, ‖w x‖) * SchwartzMap.seminorm ℝ 0 0 u
    rw [← integral_mul_const]
    have hi : IntegrableOn (fun x => ‖w x‖) disk :=
      hw.norm.integrableOn_compact disk_compact
    refine norm_integral_le_of_norm_le (hi.mul_const _) (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ u x) (norm_nonneg _))

private theorem row_bound {w : E → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ x ∈ disk, ‖w x‖ ≤ B) (u : Data) :
    ‖∫ x in disk, w x * u x‖ ≤ B * (∫ x, ‖u x‖) := by
  have hu : Integrable (fun x => ‖u x‖) := u.integrable.norm
  calc
    _ ≤ ∫ x in disk, B * ‖u x‖ := by
      refine norm_integral_le_of_norm_le (hu.restrict.const_mul _) ?_
      refine ae_restrict_of_forall_mem measurableSet_closedBall fun x hx => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hw x hx) (norm_nonneg _)
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hu (Eventually.of_forall fun _ => norm_nonneg _)) hB

private theorem row_tendsto {p : E → ℝ} {w : ℝ → E → ℝ}
    (hp : Continuous p) (hw : ∀ᶠ t in 𝓝[>] (0 : ℝ), ContinuousOn (w t) disk)
    (hl : TendstoUniformlyOn w p (𝓝[>] (0 : ℝ)) disk) (q : Data) :
    Tendsto (fun t => ∫ x in disk, w t x * q x) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x in disk, p x * q x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let m := ∫ x, ‖q x‖
  have hm : 0 ≤ m := integral_nonneg fun _ => norm_nonneg _
  let δ := ε / (m + 1)
  have hd : 0 < δ := div_pos hε (by positivity)
  filter_upwards [hw, Metric.tendstoUniformlyOn_iff.mp hl δ hd] with t ht h
  rw [dist_eq_norm, ← integral_sub (row_integrable ht q) (row_integrable hp.continuousOn q)]
  simp_rw [← sub_mul]
  refine (row_bound (w := fun x => w t x - p x) hd.le ?_ q).trans_lt ?_
  · intro x hx
    rw [← dist_eq_norm, dist_comm]
    exact (h x hx).le
  · calc
      δ * m < δ * (m + 1) := mul_lt_mul_of_pos_left (by linarith) hd
      _ = ε := div_mul_cancel₀ _ (by positivity : m + 1 ≠ 0)

variable {ι : Type} [Fintype ι]

private theorem rows_bounded (P : ι → E → ℝ) (W : ℝ → ι → E → ℝ)
    (hc : ∀ i, Continuous (P i))
    (hl : ∀ i, TendstoUniformlyOn (fun t => W t i) (P i) (𝓝[>] (0 : ℝ)) disk) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i x, x ∈ disk → ‖W t i x‖ ≤ B := by
  choose M hM using fun i => disk_compact.exists_bound_of_continuousOn (hc i).continuousOn
  have hm : 0 ≤ ∑ i, |M i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨(∑ i, |M i|) + 1, by positivity, Filter.eventually_all.mpr fun i => ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hl i) 1 zero_lt_one] with t ht
  intro x hx
  have hi : M i ≤ ∑ j, |M j| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |M j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  apply (norm_le_norm_add_const_of_dist_le (le_of_lt ((dist_comm _ _).trans_lt (ht x hx)))).trans
  exact add_le_add_left ((hM i x hx).trans hi) _

variable [DecidableEq ι]

private theorem invertible_near_one {A : ℝ → Matrix ι ι ℝ}
    (hA : Tendsto A (𝓝[>] (0 : ℝ)) (𝓝 1)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), IsUnit (A t).det ∧ ∀ i j, ‖(A t)⁻¹ i j‖ ≤ 2 := by
  have hd : Tendsto (fun t => (A t).det) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa only [Function.comp_def, id_eq, Matrix.det_one] using
      (continuous_id.matrix_det.tendsto (1 : Matrix ι ι ℝ)).comp hA
  have hi : ContinuousAt Inv.inv (1 : Matrix ι ι ℝ) := by
    apply continuousAt_matrix_inv
    rw [Matrix.det_one, Ring.inverse_eq_inv']
    exact continuousAt_inv₀ one_ne_zero
  have hinv : Tendsto (fun t => (A t)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa only [Function.comp_def, inv_one] using hi.tendsto.comp hA
  refine Eventually.and ?_ (Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr
    fun j => ?_)
  · filter_upwards [hd.eventually (lt_mem_nhds zero_lt_one)] with t ht
    exact isUnit_iff_ne_zero.mpr ht.ne'
  · have he : Tendsto (fun t => ‖(A t)⁻¹ i j‖) (𝓝[>] (0 : ℝ))
        (𝓝 ‖(1 : Matrix ι ι ℝ) i j‖) :=
      (((continuous_id.matrix_elem i j).tendsto (1 : Matrix ι ι ℝ)).comp hinv).norm
    have h : ‖(1 : Matrix ι ι ℝ) i j‖ < 2 := by
      rw [Matrix.one_apply]
      split <;> norm_num
    filter_upwards [he.eventually (gt_mem_nhds h)] with t ht
    exact ht.le

omit [DecidableEq ι] in
private theorem coeff_bound (A : Matrix ι ι ℝ)
    (ha : ∀ i j, ‖A i j‖ ≤ 2) {B m : ℝ} (hm : 0 ≤ m) (b : ι → ℝ)
    (hb : ∀ i, ‖b i‖ ≤ B * m) (i : ι) :
    |(-A.mulVec b) i| ≤ (Fintype.card ι * (2 * B) + 1) * m := by
  rw [Pi.neg_apply, abs_neg, ← Real.norm_eq_abs, Matrix.mulVec_apply_eq_sum]
  calc
    _ ≤ ∑ _j : ι, 2 * (B * m) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul]
      exact mul_le_mul (ha i j) (hb j) (norm_nonneg _) (by norm_num)
    _ = Fintype.card ι * (2 * B) * m := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hm

/-- Solving the finite test system requires only local control of the rows,
even if the tests grow arbitrarily fast at infinity. -/
theorem solve_rows_integrable (P : ι → E → ℝ) (W : ℝ → ι → E → ℝ) (q : ι → Data)
    (hc : ∀ i, Continuous (P i))
    (hw : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, ContinuousOn (W t i) (Metric.closedBall 0 8))
    (hl : ∀ i, TendstoUniformlyOn (fun t => W t i) (P i) (𝓝[>] (0 : ℝ))
      (Metric.closedBall 0 8))
    (hq : ∀ i x, q i x ≠ 0 → 7 < ‖x‖ ∧ ‖x‖ < 8)
    (hd : ∀ i j, (∫ x, P i x * q j x) = if i = j then 1 else 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ a : Data →L[ℝ] (ι → ℝ),
      (∀ u i, |a u i| ≤ C * (∫ x, ‖u x‖)) ∧
      ∀ (u : Data), (∀ x : E, 8 < ‖x‖ → u x = 0) → ∀ i,
        Integrable (fun x => W t i x * (u x + ∑ j, a u j * q j x)) ∧
        (∫ x, W t i x * (u x + ∑ j, a u j * q j x)) = 0 := by
  have hz (x : E) (hx : x ∉ disk) (j : ι) : q j x = 0 := by
    by_contra h
    exact hx (mem_closedBall_zero_iff.mpr (hq j x h).2.le)
  let A : ℝ → Matrix ι ι ℝ := fun t =>
    Matrix.of fun i j => ∫ x in disk, W t i x * q j x
  have hA : Tendsto A (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    have he : (∫ x in disk, P i x * q j x) = (1 : Matrix ι ι ℝ) i j := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => by rw [hz x hx j, mul_zero]), hd, Matrix.one_apply]
    rw [← he]
    exact row_tendsto (hc i) (hw.mono fun _ ht => ht i) (hl i) (q j)
  obtain ⟨B, hB, hBW⟩ := rows_bounded P W hc hl
  refine ⟨Fintype.card ι * (2 * B) + 1, by positivity, ?_⟩
  filter_upwards [hw, hBW, invertible_near_one hA] with t ht hwt hAt
  let b : Data →L[ℝ] (ι → ℝ) := ContinuousLinearMap.pi fun i => row (W t i) (ht i)
  let a : Data →L[ℝ] (ι → ℝ) :=
    -((LinearMap.toContinuousLinearMap ((A t)⁻¹).mulVecLin).comp b)
  have ha (u : Data) : a u = -((A t)⁻¹).mulVec (b u) := rfl
  refine ⟨a, ?_, ?_⟩
  · intro u i
    rw [ha]
    exact coeff_bound _ hAt.2 (integral_nonneg fun _ => norm_nonneg _) (b u)
      (fun j => row_bound hB.le (hwt j) u) i
  · intro u hu i
    have he : (A t).mulVec (a u) = -b u := by
      rw [ha, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hAt.1, Matrix.one_mulVec]
    have hei : (∑ j, (A t) i j * a u j) = -b u i := congrFun he i
    have hzero (x : E) (hx : x ∉ disk) :
        W t i x * (u x + ∑ j, a u j * q j x) = 0 := by
      have hxu : 8 < ‖x‖ := lt_of_not_ge fun h => hx (mem_closedBall_zero_iff.mpr h)
      simp [hu x hxu, hz x hx]
    let v : Data := u + ∑ j, a u j • q j
    have hv (x : E) : v x = u x + ∑ j, a u j * q j x := by
      simp only [v, add_apply, sum_apply, smul_apply, smul_eq_mul]
    refine ⟨IntegrableOn.integrable_of_forall_notMem_eq_zero ?_ hzero, ?_⟩
    · simp_rw [← hv]
      exact row_integrable (ht i) v
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    simp_rw [← hv]
    change row (W t i) (ht i) (u + ∑ j, a u j • q j) = 0
    rw [map_add, map_sum]
    simp_rw [map_smul, smul_eq_mul, mul_comm (a u _)]
    change b u i + ∑ j, (A t) i j * a u j = 0
    rw [hei, add_neg_cancel]

/-- The cancellation statement for finite families of test functions. -/
theorem solve_rows (P : ι → E → ℝ) (W : ℝ → ι → E → ℝ) (q : ι → Data)
    (hc : ∀ i, Continuous (P i))
    (hw : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, ContinuousOn (W t i) (Metric.closedBall 0 8))
    (hl : ∀ i, TendstoUniformlyOn (fun t => W t i) (P i) (𝓝[>] (0 : ℝ))
      (Metric.closedBall 0 8))
    (hq : ∀ i x, q i x ≠ 0 → 7 < ‖x‖ ∧ ‖x‖ < 8)
    (hd : ∀ i j, (∫ x, P i x * q j x) = if i = j then 1 else 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ a : Data →L[ℝ] (ι → ℝ),
      (∀ u i, |a u i| ≤ C * (∫ x, ‖u x‖)) ∧
      ∀ (u : Data), (∀ x : E, 8 < ‖x‖ → u x = 0) → ∀ i,
        (∫ x, W t i x * (u x + ∑ j, a u j * q j x)) = 0 := by
  obtain ⟨C, hC, h⟩ := solve_rows_integrable P W q hc hw hl hq hd
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with t ht
  obtain ⟨a, ha, hcanc⟩ := ht
  exact ⟨a, ha, fun u hu i => (hcanc u hu i).2⟩

end Gsqg.Plane.Tests

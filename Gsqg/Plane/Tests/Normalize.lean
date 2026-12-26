module

public import Gsqg.Plane.Tests.Columns
public import Gsqg.Plane.Tests.Rows
public import Gsqg.Plane.Tests.System
public import Gsqg.Plane.Tests.Dual

/-!
# A uniformly bounded correction at the reference radius

Zero pairings with the normalized rows imply zero pairings with every
input test. This implication also establishes absolute integrability for
functions specified only near the insertion point.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Metric
open scoped Topology

namespace Gsqg.Plane.Tests

variable {ι J : Type} [Fintype J]

theorem scaled_of_rows {φ : ι → E → ℝ} {W : J → E → ℝ} {t : ℝ}
    (h : ∀ i, ∃ c : J → ℝ, ∀ x ∈ closedBall (0:E) 8,
      φ i (t • x) = ∑ j, c j * W j x)
    {u : Data} (hu : ∀ x : E, 8 < ‖x‖ → u x = 0)
    (hz : Vanishes W u) : Scaled φ t u := by
  intro i
  obtain ⟨c,hc⟩ := h i
  let F := fun j x => c j * (W j x * u x)
  have he : (fun x => φ i (t • x) * u x) = fun x => ∑ j, F j x := by
    funext x
    rcases le_or_gt ‖x‖ 8 with hx | hx
    · rw [hc x (mem_closedBall_zero_iff.mpr hx), Finset.sum_mul]
      simp only [F,mul_assoc]
    · simp only [F,hu x hx,mul_zero,Finset.sum_const_zero]
  have hi (j : J) : Integrable (F j) := (hz j).1.const_mul _
  change Integrable (fun x => φ i (t • x) * u x) ∧ (∫ x, φ i (t • x) * u x) = 0
  rw [he]
  refine ⟨integrable_finsetSum _ (fun j _ => hi j),?_⟩
  rw [integral_finsetSum _ (fun j _ => hi j)]
  refine Finset.sum_eq_zero fun j _ => ?_
  unfold F
  rw [integral_const_mul, (hz j).2, mul_zero]

def synth (q : J → Data) : (J → ℝ) →L[ℝ] Data :=
  ∑ j, (ContinuousLinearMap.proj j : (J → ℝ) →L[ℝ] ℝ).smulRight (q j)

theorem synth_apply (q : J → Data) (c : J → ℝ) (x : E) :
    synth q c x = ∑ j, c j * q j x := by
  simp only [synth,sum_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply,smul_apply,smul_eq_mul]

theorem synth_support {q : J → Data} (hq : ∀ j x, q j x ≠ 0 → 7 < ‖x‖ ∧ ‖x‖ < 8)
    (b : J → ℝ) (x : E) (hx : synth q b x ≠ 0) : 7 < ‖x‖ ∧ ‖x‖ < 8 := by
  by_contra hn
  apply hx
  rw [synth_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hz : q j x = 0 := Classical.byContradiction fun hj => hn (hq j x hj)
  rw [hz,mul_zero]

/-- The *closed* support of every correcting profile misses both boundaries. -/
def Columns.Annular (Q : Columns) : Prop :=
  ∀ c x, x ∈ tsupport (Q.col c : E → ℝ) → 7 < ‖x‖ ∧ ‖x‖ < 8

private theorem synth_tsupport {q : J → Data}
    (hq : ∀ j x, x ∈ tsupport (q j : E → ℝ) → 7 < ‖x‖ ∧ ‖x‖ < 8)
    (b : J → ℝ) (x : E) (hx : x ∈ tsupport (synth q b : E → ℝ)) :
    7 < ‖x‖ ∧ ‖x‖ < 8 := by
  have hsub : Function.support (synth q b : E → ℝ) ⊆ ⋃ j, tsupport (q j : E → ℝ) := by
    intro y hy
    by_contra hn
    apply hy
    rw [synth_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hz : q j y = 0 := image_eq_zero_of_notMem_tsupport
      fun hh => hn (mem_iUnion.mpr ⟨j,hh⟩)
    rw [hz,mul_zero]
  obtain ⟨j,hj⟩ := mem_iUnion.mp (closure_minimal hsub
    (isClosed_iUnion_of_finite fun j => isClosed_tsupport _) hx)
  exact hq j x hj

theorem Columns.Annular.paired {Q : Columns} (h : Q.Annular) : Q.paired.Annular := by
  intro b x hx
  let u : E → ℝ := Q.col b.1
  let v : E → ℝ := Q.col b.2
  have h' := tsupport_smul_subset_right (fun _ => (1/2:ℝ)) (fun y => u y + v (-y)) hx
  rcases tsupport_add u (fun y => v (-y)) h' with hu | hv
  · exact h b.1 x hu
  · have hv' : -x ∈ tsupport v := tsupport_comp_subset_preimage v continuous_neg hv
    simpa only [norm_neg] using h b.2 (-x) hv'

theorem Rows.columns {φ : ι → E → ℝ} (r : Rows φ J) :
    ∃ Q : Columns, Q.Annular ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ a : Data →L[ℝ] Q.X, Q.Valid φ t a := by
  classical
  obtain ⟨q,hσ,hdual⟩ := exists_dual_tsupport r.P r.cont r.indep
  have hq (i : J) (x : E) (hx : q i x ≠ 0) := hσ i x (subset_tsupport _ hx)
  obtain ⟨C,hC,hv⟩ := solve_rows_integrable r.P r.W q r.cont r.regular r.limit hq hdual
  let Q : Columns := { X := J → ℝ, col := synth q, support := synth_support hq, B := C, pos := hC }
  refine ⟨Q,synth_tsupport hσ,?_⟩
  filter_upwards [hv,r.spans] with t ht hspan
  obtain ⟨a,ha,hz⟩ := ht
  refine ⟨a,?_,?_⟩
  · intro u
    have hm : 0 ≤ ∫ x, ‖u x‖ := integral_nonneg fun x => norm_nonneg _
    exact (pi_norm_le_iff_of_nonneg (mul_nonneg hC.le hm)).mpr
      (fun j => by simpa only [Real.norm_eq_abs] using ha u j)
  · intro u hu
    refine scaled_of_rows hspan ?_ ?_
    · intro x hx
      have he : synth q (a u) x = 0 := by
        by_contra hn
        exact (not_lt.mpr hx.le) (synth_support hq (a u) x hn).2
      change u x + synth q (a u) x = 0
      rw [he,hu x hx,zero_add]
    · intro j
      change Integrable (fun x => r.W t j x * (u x + synth q (a u) x)) ∧
        (∫ x, r.W t j x * (u x + synth q (a u) x)) = 0
      simp only [synth_apply]
      exact hz u hu j

theorem exists_columns [Fintype ι] (φ : ι → E → ℝ) (hφ : ∀ i, AnalyticAt ℝ (φ i) 0) :
    ∃ Q : Columns, Q.Annular ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ a : Data →L[ℝ] Q.X,
      Q.Valid φ t a ∧ ∀ u : Data, Central u → Central (Q.col (a u)) := by
  obtain ⟨J,hJ,⟨r⟩⟩ := exists_rows (doubled φ) (doubled_analytic hφ)
  let _ := hJ
  obtain ⟨Q,hσ,hQ⟩ := r.columns
  refine ⟨Q.paired,hσ.paired,?_⟩
  filter_upwards [hQ] with t ht
  obtain ⟨a,ha⟩ := ht
  exact Columns.symmetrize ha

end Gsqg.Plane.Tests

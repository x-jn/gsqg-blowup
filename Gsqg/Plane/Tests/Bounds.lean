module

public import Gsqg.Plane.Tests.Columns
public import Gsqg.Plane.Tests.Dilation

/-!
# Choosing the outer radius

The order of the choices is important. A small ball in the coefficient
space controls the jets. A single dilation puts every admissible input
in this ball, by the inverse-square scaling of the mass. After dilation
the corrected pieces belong to a fixed compact set in Schwartz space.
-/

@[expose] public section
noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology

namespace Gsqg.Plane.Tests

variable {ι : Type} {φ : ι → E → ℝ} {R ε B t M : ℝ}

theorem mass_bound {u : Data} (hs : ∀ x : E, 10 * R < ‖x‖ → u x = 0)
    (hu : SchwartzMap.seminorm ℝ 0 0 u < B) :
    (∫ x, ‖u x‖) ≤ B * volume.real (closedBall (0:E) (10 * R)) := by
  have he : ∀ x ∉ closedBall (0:E) (10*R), ‖u x‖ = 0 := by
    intro x hx
    rw [mem_closedBall,dist_zero_right,not_le] at hx
    rw [hs x hx,norm_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero he]
  refine (Real.le_norm_self _).trans (norm_setIntegral_le_of_norm_le_const
    (isCompact_closedBall _ _).measure_lt_top ?_)
  intro x _
  rw [norm_norm]
  exact (SchwartzMap.norm_le_seminorm ℝ u x).trans hu.le

theorem central_zoom (hM : 0 < M) {u : Data} (hu : Central u) : Central (zoom hM u) := by
  intro x
  rw [zoom_apply,zoom_apply,smul_neg,hu]

theorem zoom_in_support (hM : 0 < M) (hMR : 10 * R ≤ M)
    {u : Data} (hs : ∀ x : E, 10 * R < ‖x‖ → u x = 0) :
    ∀ x : E, 8 < ‖x‖ → zoom (inv_pos.mpr hM) u x = 0 := by
  intro x hx
  rw [zoom_apply,inv_inv]
  apply hs
  rw [norm_smul,Real.norm_of_nonneg hM.le]
  exact hMR.trans_lt (lt_mul_of_one_lt_right hM (by linarith))

namespace Columns

theorem outer (Q : Columns) (hM : 0 < M) (c : Q.X) (x : E)
    (hx : zoom hM (Q.col c) x ≠ 0) : 7*M < ‖x‖ ∧ ‖x‖ < 8*M := by
  rw [zoom_apply] at hx
  have he := Q.support c _ hx
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hM).le,
    lt_inv_mul_iff₀ hM, inv_mul_lt_iff₀ hM] at he
  constructor <;> linarith [he.1,he.2]

theorem support_sum (Q : Columns) (hM : 0 < M) (hMR : 10 * R ≤ M)
    {u : Data} (hs : ∀ x : E, 10 * R < ‖x‖ → u x = 0) (c : Q.X) :
    Compact (u + zoom hM (Q.col c)) ∧
    tsupport ((u + zoom hM (Q.col c) : Data) : E → ℝ) ⊆ ball 0 (8*M+1) := by
  have hs' : Function.support ((u + zoom hM (Q.col c) : Data) : E → ℝ) ⊆
      closedBall (0:E) (8*M) := by
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    by_contra! hn
    have hz : zoom hM (Q.col c) x = 0 := by
      by_contra hh
      exact (not_lt.mpr hn.le) (Q.outer hM c x hh).2
    exact hx (by rw [add_apply,hs x (by linarith),hz,zero_add])
  have ht := closure_minimal hs' isClosed_closedBall
  exact ⟨(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure ht,
    ht.trans (closedBall_subset_ball (lt_add_one _))⟩

/-- Control finitely many derivatives at a time through the continuity
of the synthesis map. -/
theorem small_parameter (Q : Columns) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ (∀ c ∈ closedBall (0:Q.X) r, ‖hsMap 2 (Q.col c)‖ < ε) ∧
      ∀ c ∈ closedBall (0:Q.X) r, ∀ i : ℕ, i ≤ 1 →
      SchwartzMap.seminorm ℝ 0 i (Q.col c) ≤ ε := by
  have he (i : ℕ) : ∀ᶠ c in 𝓝 (0:Q.X), SchwartzMap.seminorm ℝ 0 i (Q.col c) < ε := by
    have hc := (SchwartzMap.continuous_seminorm (𝕜 := ℝ) 0 i).comp Q.col.continuous
    exact (hc.tendsto (0:Q.X)).eventually (gt_mem_nhds (by simpa using hε))
  have hh : ∀ᶠ c in 𝓝 (0:Q.X), ‖hsMap 2 (Q.col c)‖ < ε := by
    have hc := ((hsMap 2).continuous.comp Q.col.continuous).norm
    exact (hc.tendsto (0:Q.X)).eventually (gt_mem_nhds (by simpa using hε))
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff_ball.mp (hh.and ((he 0).and (he 1)))
  have h' (c) (hc : c ∈ closedBall (0:Q.X) (r/2)) :=
    h c (closedBall_subset_ball (half_lt_self hr) hc)
  refine ⟨r/2,half_pos hr,fun c hc => (h' c hc).1,fun c hc i hi => ?_⟩
  obtain ⟨h₀,h₁⟩ := (h' c hc).2
  interval_cases i
  · exact h₀.le
  · exact h₁.le

theorem large_radius (Q : Columns) (R B : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ M : ℝ, 1 ≤ M ∧ 10*R ≤ M ∧
      Q.B * ((M⁻¹)^2 * (B * volume.real (closedBall (0:E) (10*R)))) ≤ r/M := by
  let D := B * volume.real (closedBall (0:E) (10*R))
  have h : Tendsto (fun M : ℝ => Q.B * (M⁻¹ * D)) atTop (𝓝 0) := by
    simpa only [zero_mul,mul_zero] using
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const D).const_mul Q.B
  obtain ⟨M,hM,hR,hB⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((eventually_ge_atTop (10*R)).and (h.eventually (gt_mem_nhds hr)))).exists
  have hp := zero_lt_one.trans_le hM
  refine ⟨M,hM,hR,(le_div_iff₀ hp).mpr ?_⟩
  change Q.B * ((M⁻¹)^2 * D) * M ≤ r
  refine le_trans (le_of_eq ?_) hB.le
  field_simp

theorem Valid.small {Q : Columns} {a : Data →L[ℝ] Q.X} {r : ℝ}
    (h : Q.Valid φ t a) (hM : 0 < M)
    (hr : Q.B * ((M⁻¹)^2 * (B * volume.real (closedBall (0:E) (10*R)))) ≤ r)
    {u : Data} (hs : ∀ x : E, 10 * R < ‖x‖ → u x = 0)
    (hu : SchwartzMap.seminorm ℝ 0 0 u < B) :
    a (zoom (inv_pos.mpr hM) u) ∈ closedBall (0:Q.X) r := by
  rw [mem_closedBall,dist_zero_right]
  refine (h.1 _).trans ?_
  rw [zoom_integral hM]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mass_bound hs hu) (sq_nonneg _)) Q.pos.le).trans hr

def operator (Q : Columns) (hM : 0 < M) (a : Data →L[ℝ] Q.X) : Data →L[ℝ] Data :=
  ContinuousLinearMap.id ℝ Data +
    (zoom hM).comp (Q.col.comp (a.comp (zoom (inv_pos.mpr hM))))

theorem operator_apply (Q : Columns) (hM : 0 < M) (a : Data →L[ℝ] Q.X) (u : Data) :
    Q.operator hM a u = u + zoom hM (Q.col (a (zoom (inv_pos.mpr hM) u))) := rfl

theorem Valid.scaled {Q : Columns} {a : Data →L[ℝ] Q.X} {δ : ℝ}
    (h : Q.Valid φ (δ*M) a) (hM : 0 < M) (hMR : 10*R ≤ M)
    {u : Data} (hu : ∀ x : E, 10*R < ‖x‖ → u x = 0) :
    Scaled φ δ (Q.operator hM a u) := by
  let v := zoom (inv_pos.mpr hM) u
  have hh := h.2 v (zoom_in_support hM hMR hu)
  have he : Q.operator hM a u = zoom hM (v + Q.col (a v)) := by
    rw [operator_apply, map_add, show zoom hM v = u from zoom_shrink hM u]
  refine hh.dilate hM (A := 1) ?_
  intro x
  rw [he,zoom_apply,one_mul]

theorem rescale_near (hM : 0 < M) :
    Tendsto (fun δ : ℝ => δ*M) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa only [zero_mul,id_eq] using
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ))
        (tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0))).mul_const M
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact mul_pos hδ hM

end Columns
end Gsqg.Plane.Tests

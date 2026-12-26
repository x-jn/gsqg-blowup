module

public import Gsqg.Plane.Tests.Bounds
public import Gsqg.Plane.Tests.Normalize

/-!
# Quantitative annular correction

Here the radius R is free. A single smallness threshold for the product
of length and radius gives exact pairings with all the prescribed tests
and the sharp scaling of every spatial derivative of the correction.
-/

@[expose] public section
noncomputable section

open Set Metric Filter MeasureTheory
open scoped Topology

namespace Gsqg.Plane.Tests

variable {ι : Type} {R : ℝ}

private theorem zoom_derivative (hr : 0 < R) (q : Data) (j : ℕ) (z : E) :
    ‖iteratedFDeriv ℝ j (zoom hr q : E → ℝ) z‖ ≤
      (R⁻¹)^j * SchwartzMap.seminorm ℝ 0 j q := by
  have he (x : E) : zoom hr q x = ((1:ℝ) * (R⁻¹)^(0:ℝ))⁻¹ • q (R⁻¹ • x) := by
    rw [zoom_apply,Real.rpow_zero,mul_one,inv_one,one_smul]
  rw [Spatial.normalized_jet (α := 0) zero_lt_one (inv_pos.mpr hr) j
    (q.smooth j) he, sub_zero, Real.rpow_natCast, div_one,
    norm_smul,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ q j _) (by positivity)

namespace Columns

/-- The constants depend on the fixed annular synthesis operator alone. -/
private theorem bounded_jets (Q : Columns) (j : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ c, SchwartzMap.seminorm ℝ 0 j (Q.col c) ≤ K * ‖c‖ := by
  have hc := (SchwartzMap.continuous_seminorm (𝕜 := ℝ) 0 j).comp Q.col.continuous
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0:Q.X) 1).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|K|+1,by positivity,fun c => ?_⟩
  rcases eq_or_ne c 0 with rfl | hn
  · simp
  have hp := norm_pos_iff.mpr hn
  have hi := hK (‖c‖⁻¹ • c) (by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne'])
  have hb := (Real.le_norm_self _).trans hi
  change SchwartzMap.seminorm ℝ 0 j (Q.col (‖c‖⁻¹ • c)) ≤ K at hb
  rw [map_smul,map_smul_eq_mul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hp] at hb
  rw [mul_comm]
  exact hb.trans (mul_le_mul_of_nonneg_left ((le_abs_self K).trans (le_add_of_nonneg_right
    zero_le_one)) hp.le)

private theorem annular_dilation {Q : Columns} (h : Q.Annular) (hr : 0 < R) (c : Q.X)
    (x : E) (hx : x ∈ tsupport (zoom hr (Q.col c) : E → ℝ)) :
    7*R < ‖x‖ ∧ ‖x‖ < 8*R := by
  have hc : Continuous (fun x : E => R⁻¹ • x) := by fun_prop
  have hs : R⁻¹ • x ∈ tsupport (Q.col c : E → ℝ) :=
    tsupport_comp_subset_preimage (Q.col c : E → ℝ) hc hx
  have he := h c _ hs
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,
    lt_inv_mul_iff₀ hr,inv_mul_lt_iff₀ hr] at he
  constructor <;> linarith only [he.1,he.2]

end Columns

/-- Exact analytic tests for compact inputs in the ball of radius `6 * R`.
The same annular correction operator satisfies every derivative estimate.
Neither the constants nor the upper threshold for δR depend on the radius. -/
theorem annular [Fintype ι] (φ : ι → E → ℝ) (hφ : ∀ i, AnalyticAt ℝ (φ i) 0) :
    ∃ t : ℝ, 0 < t ∧ ∃ C : ℕ → ℝ, (∀ j, 0 < C j) ∧
      ∀ R : ℝ, 0 < R → ∀ δ : ℝ, 0 < δ → δ * R ≤ t →
      ∃ L : Data →L[ℝ] Data, ∀ u : Data,
        (∀ x ∈ tsupport (L u : E → ℝ), 7*R < ‖x‖ ∧ ‖x‖ < 8*R) ∧
        (Central u → Central (L u)) ∧
        (∀ j : ℕ, ∀ z : E, ‖iteratedFDeriv ℝ j (L u : E → ℝ) z‖ ≤
          C j * (R⁻¹)^(2+j) * ∫ x, ‖u x‖) ∧
        ((∀ x : E, 6*R < ‖x‖ → u x = 0) → Scaled φ δ (u + L u)) := by
  obtain ⟨Q,hσ,hQ⟩ := exists_columns φ hφ
  choose K hK hb using Q.bounded_jets
  obtain ⟨t,ht,ht'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hQ
  refine ⟨t,ht,fun j => K j * Q.B,fun j => mul_pos (hK j) Q.pos,?_⟩
  intro R hr δ hd htδ
  obtain ⟨a,ha,hc⟩ := ht' ⟨mul_pos hd hr,htδ⟩
  let L := (zoom hr).comp (Q.col.comp (a.comp (zoom (inv_pos.mpr hr))))
  refine ⟨L,fun u => ?_⟩
  let v := zoom (inv_pos.mpr hr) u
  let c := a v
  have he : L u = zoom hr (Q.col c) := rfl
  rw [he]
  refine ⟨Columns.annular_dilation hσ hr c,?_,?_,?_⟩
  · exact fun hu => central_zoom hr (hc v (central_zoom _ hu))
  · intro j z
    have hmass := ha.1 v
    unfold v at hmass
    rw [zoom_integral hr] at hmass
    refine (zoom_derivative hr (Q.col c) j z).trans ?_
    refine (mul_le_mul_of_nonneg_left ((hb j c).trans
      (mul_le_mul_of_nonneg_left hmass (hK j).le)) (by positivity)).trans_eq ?_
    rw [pow_add]
    ring
  · intro hu
    have hv : ∀ x : E, 8 < ‖x‖ → v x = 0 := by
      intro x hx
      unfold v
      rw [zoom_apply,inv_inv]
      apply hu
      rw [norm_smul,Real.norm_of_nonneg hr.le,mul_comm (6:ℝ) R]
      exact mul_lt_mul_of_pos_left (lt_trans (by norm_num : (6:ℝ) < 8) hx) hr
    refine (ha.2 v hv).dilate hr (A := 1) ?_
    intro x
    have hh : u + zoom hr (Q.col c) = zoom hr (v + Q.col c) := by
      rw [map_add,show zoom hr v = u from zoom_shrink hr u]
    rw [hh,zoom_apply,one_mul]

end Gsqg.Plane.Tests

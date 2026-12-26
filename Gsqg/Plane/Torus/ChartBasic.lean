module

public import Gsqg.Plane.Exterior.InteriorContinuity
public import Gsqg.StripMap
public import Gsqg.TorusKernel
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A common torus chart for compact planar profiles

The physical profile is supported inside the unit disk of the central cell.
The same chart works on an open neighborhood of each point, uniformly in
the parameter, including at boundary points of the closed cell.
-/

@[expose] public section
noncomputable section

open Set Filter Metric
open scoped Topology ContDiff Real

namespace Gsqg.Plane.Torus

open Local

/-- Periodic extension after dilation by the physical length. -/
def lift (δ : ℝ) (q : Data) : Field :=
  StripMap.periodize (fun x : Point => q (δ⁻¹ • L x))

theorem lift_apply (δ : ℝ) (q : Data) (x : Point) :
    lift δ q x = q (δ⁻¹ • L (x - lattice (StripMap.shift x))) := rfl

/-- Every point of the inner lift is evaluated at a translate of the
original profile by an exact period of the enlarged torus. -/
theorem lift_inner_repr {δ : ℝ} (hd : 0 < δ) (q : Data) (x : E) :
    ∃ i : Mode, lift δ q (δ • L.symm x) = q (x - L (δ⁻¹ • lattice i)) := by
  refine ⟨StripMap.shift (δ • L.symm x), ?_⟩
  rw [lift_apply, map_sub, map_smul L, L.apply_symm_apply, smul_sub, inv_smul_smul₀ hd.ne',
    map_smul L]

private theorem one_lt_pi : (1 : ℝ) < π := by linarith [Real.pi_gt_three]

section Single

variable {S δ : ℝ} {q : Data} (hS : 0 < S) (hd : 0 < δ) (hb : δ * S < 1)
  (hq : ∀ y : E, S < ‖y‖ → q y = 0)

include hS hd hb hq

theorem lift_support (x : Point) (hx : q (δ⁻¹ • L x) ≠ 0) : ‖x‖ ≤ 1 := by
  have hr : δ * S ∈ Ioo (0:ℝ) 1 := ⟨mul_pos hd hS, hb⟩
  have he : ‖δ⁻¹ • L x‖ ≤ S := le_of_not_gt fun h => hx (hq _ h)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le),
    inv_mul_le_iff₀ hd] at he
  exact (Exterior.norm_L_lower x).trans (he.trans hr.2.le)

theorem lift_smooth : SmoothPeriodic (lift δ q) := by
  have hs : ContDiff ℝ ∞ (fun x : Point => q (δ⁻¹ • L x)) :=
    (q.smooth _).comp (L.contDiff.const_smul δ⁻¹)
  exact ⟨StripMap.periodize_smooth one_lt_pi (lift_support hS hd hb hq) hs,
    StripMap.periodize_periodic one_lt_pi (lift_support hS hd hb hq)⟩

theorem lift_cell (x : Point) (hx : x ∈ cell) :
    lift δ q x = q (δ⁻¹ • L x) :=
  StripMap.periodize_cell one_lt_pi (lift_support hS hd hb hq) hx

theorem lift_inner_ball (x : E) (hx : δ * ‖x‖ ≤ 1) :
    lift δ q (δ • L.symm x) = q x := by
  have hm : δ • L.symm x ∈ cell := by
    rw [TorusKernel.cell_eq, mem_closedBall_zero_iff, norm_smul,
      Real.norm_of_nonneg hd.le]
    exact (mul_le_mul_of_nonneg_left (Exterior.norm_L_symm x) hd.le).trans
      (hx.trans one_lt_pi.le)
  rw [lift_cell hS hd hb hq _ hm, map_smul L, L.apply_symm_apply, inv_smul_smul₀ hd.ne']

theorem lift_even (he : Central q) (x : Point) :
    lift δ q (-x) = lift δ q x := by
  refine StripMap.periodize_even one_lt_pi (lift_support hS hd hb hq) ?_ x
  intro y
  rw [map_neg, smul_neg, he]

theorem lift_local {x : Point} {k : Mode} (hx : x - lattice k ∈ cell) :
    lift δ q =ᶠ[𝓝 x] (fun z => q (δ⁻¹ • L (z - lattice k))) :=
  StripMap.periodize_local one_lt_pi (lift_support hS hd hb hq) hx

theorem lift_support_cell {r : ℝ} (hr : δ*S < r)
    (x : Point) (hx : x ∈ cell) (hm : r ≤ ‖x‖) : lift δ q x = 0 := by
  rw [lift_cell hS hd hb hq x hx]
  apply hq
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), lt_inv_mul_iff₀ hd]
  exact hr.trans_le (hm.trans (Exterior.norm_L_lower x))

/-- In the inner variables the same first derivative bound holds in
Euclidean norm. Locally both dilations cancel before taking a derivative. -/
theorem lift_inner_lip {l : ℝ} (hl : ∀ y : E, ‖fderiv ℝ (q : E → ℝ) y‖ ≤ l) (x y : E) :
    ‖lift δ q (δ • L.symm x) - lift δ q (δ • L.symm y)‖ ≤ l * ‖x-y‖ := by
  let d := fun z : E => δ • L.symm z
  have hc : Continuous d := by unfold d; fun_prop
  have hs (z : E) : DifferentiableAt ℝ (lift δ q ∘ d) z ∧
      ‖fderiv ℝ (lift δ q ∘ d) z‖ ≤ l := by
    let k := StripMap.shift (d z)
    let a := δ⁻¹ • L (lattice k)
    have he : lift δ q ∘ d =ᶠ[𝓝 z] (fun w : E => q (w - a)) := by
      have he' := (lift_local hS hd hb hq (StripMap.shift_mem (d z))).comp_tendsto
        (hc.tendsto z)
      refine he'.trans ?_
      exact Eventually.of_forall fun w => by
        simp only [Function.comp_apply, d, a, k, map_sub, map_smul L, L.apply_symm_apply,
          smul_sub, inv_smul_smul₀ hd.ne']
    have hdq : DifferentiableAt ℝ (fun w => q (w - a)) z :=
      (differentiableAt_comp_sub a).mpr (q.differentiable (z-a))
    refine ⟨hdq.congr_of_eventuallyEq he, ?_⟩
    rw [he.fderiv_eq, fderiv_comp_sub]
    exact hl (z-a)
  exact (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
    (f := lift δ q ∘ d) (fun p _ => (hs p).1) (fun p _ => (hs p).2)
    (mem_univ y) (mem_univ x)

end Single

/-- The spatial chart is fixed near the given point for all parameters.
Continuity does not require a continuous choice of representatives. -/
theorem lift_joint {X : Type} [TopologicalSpace X] {Q : X → Data} {S δ : ℝ}
    (hS : 0 < S) (hd : 0 < δ) (hb : δ * S < 1)
    (hq : ∀ x, ∀ y : E, S < ‖y‖ → Q x y = 0) (hc : Continuous Q) :
    Continuous fun p : X × Point => lift δ (Q p.1) p.2 := by
  rw [continuous_iff_continuousAt]
  intro p
  let k := StripMap.shift p.2
  have hmem : p.2 - lattice k ∈ cell := StripMap.shift_mem _
  have hnorm : ‖p.2 - lattice k‖ ≤ π := by
    rwa [TorusKernel.cell_eq, mem_closedBall_zero_iff] at hmem
  have hlt : ‖p.2 - lattice k‖ < 2 * π - 1 := by linarith [one_lt_pi]
  have hh : Continuous fun z : X × Point => ‖z.2 - lattice k‖ :=
    (continuous_snd.sub continuous_const).norm
  have hchart : Continuous fun z : X × Point => δ⁻¹ • L (z.2 - lattice k) :=
    by fun_prop
  apply (Exterior.continuous_eval_data.comp
    ((hc.comp continuous_fst).prodMk hchart)).continuousAt.congr
  filter_upwards [(hh.tendsto p).eventually (gt_mem_nhds hlt)] with z hz
  exact (StripMap.periodize_chart (x := z.2) (k := k) one_lt_pi
    (lift_support hS hd hb (hq z.1)) hz).symm

end Gsqg.Plane.Torus

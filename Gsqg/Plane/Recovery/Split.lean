module

public import Gsqg.Plane.Recovery.Field
public import Gsqg.Plane.Recovery.Kernel
public import Gsqg.Plane.Recovery.Spread
public import Gsqg.Plane.Core.Stage

/-! # The physical law in strip coordinates

The prefix contains the external velocity. The two normalized densities
are compactly supported on the whole plane after transport. In particular
their contributions vanish at the center by evenness.
-/

@[expose] public section
noncomputable section
open Set
namespace Gsqg.Plane.Recovery
open MovingFrame

variable {p : Core.Plan} {a : StripSpace.Parameters} {d : Core.Scene p a}
  {n : ℕ} {A : Set a.enlarge.space}

set_option maxRecDepth 10000

private theorem inverse_odd (d : Core.Scene p a) (x : a.enlarge.space)
    (t : p.I) (z : Point) : d.family.Ψ x t (-z) = -(d.family.Ψ x t z) := by
  have h := d.family.flow x
  have he := h.left t t.property (-(d.family.Ψ x t z))
  rwa [h.forward_odd t t.property, h.right t t.property z] at he

theorem fhat_regular (h : Core.Box a) (d : Core.Scene p a) (x : a.enlarge.space)
    (F : Frame p.T (d.M n x)) (t : p.I) :
    Continuous (fhat d x F t) ∧ HasCompactSupport (fhat d x F t) ∧
    (∀ z, fhat d x F t z ∈ Icc (0:ℝ) 1) ∧ (∀ z, fhat d x F t (-z) = fhat d x F t z) := by
  obtain ⟨hc,hk⟩ := SpreadMotion.transported (motion d x) (w := a.width n)
    (Real.exp_pos _) (h.packet_smooth x n).continuous (h.packet_compact x n) F t
  refine ⟨hc,hk,fun _ => h.packet_range x n _,fun z => ?_⟩
  simp only [fhat, Function.comp_apply, map_neg, inverse_odd, h.packet_even]

theorem phat_regular (h : Core.Box a) (d : Core.Scene p a) (x : a.enlarge.space)
    (F : Frame p.T (d.M n x)) (t : p.I) :
    Continuous (phat d x F t) ∧ HasCompactSupport (phat d x F t) ∧
    (∀ z, phat d x F t z ∈ Icc (0:ℝ) 1) ∧ (∀ z, phat d x F t (-z) = phat d x F t z) := by
  obtain ⟨hc,hk⟩ := SpreadMotion.transported (motion d x) (w := a.width n)
    (Real.exp_pos _) (h.normalized_smooth x n).continuous (h.normalized_compact x n) F t
  refine ⟨hc,hk,fun _ => h.normalized_unit x n _,fun z => ?_⟩
  simp only [phat, Function.comp_apply, map_neg, inverse_odd, h.normalized_even]

theorem speed_le (hr : p.Ready a) (s : d.Stage n A) (ham : s.Matched) (x : A) (t : p.I) :
    |speed d x.val (s.frame x) t| ≤ 2 * Scales.H p.b (n+1) := by
  have hg := ((s.member x).ratio t p.T t.property.1 t.property.2 le_rfl).trans
    (mul_le_mul_of_nonneg_right (hr.p_bound n)
      ((s.frame x).positive _ (right_mem_Icc.mpr hr.time.le)).le)
  have h := Widths.rate_bounds hr.box.αpos.le hr.box.αlt.le
    (Scales.H_pos p.b (n+1)) ((s.frame x).positive _ t.property) hg
  rw [speed, Core.WidthScale.image_rate (F := s.frame x) hr.scale (ham x) t.property,
    abs_of_pos h.1]
  exact h.2

theorem late_le (hr : p.Ready a) (s : d.Stage n A) (ham : s.Matched) (x : A) (t : p.I) :
    |late d x.val (s.frame x) t| ≤
      Real.exp (-(a.c/2) * Scales.L p.b (n+1)) * (2 * Scales.H p.b (n+1)) := by
  have h := hr.box.relative_mass x.val n
  rw [hr.scale] at h
  rw [late_eq _ _ _ _ hr.box, abs_mul, mul_comm, abs_of_nonneg h.1]
  exact mul_le_mul h.2 (speed_le hr s ham x t) (abs_nonneg _) (Real.exp_pos _).le

/-- The exact residual seen by a moving tracer. No condition on the
current packet beyond its membership in the trial family is used. -/
theorem residual (h : Core.Box a) (d : Core.Scene p a) (x : a.enlarge.space)
    (F : Frame p.T (d.M n x)) (t : p.I) (z : Point) :
    F.residual (a.width n) (d.family.v x) t z =
      old d x F t z + speed d x F t • Local.K a.α (fhat d x F t) z +
        late d x F t • Local.K a.α (phat d x F t) z := by
  have hq := (d.family.flow x).input t.property (h.packet_smooth x n) (h.packet_compact x n)
  have hp := (d.family.flow x).input t.property
    (h.normalized_smooth x n) (h.normalized_compact x n)
  have he : Core.rest a x n ∘ d.family.Ψ x t =
      a.amplitude x.val (n+1) • (Core.packet a x n ∘ d.family.Ψ x t) +
      VelocitySplit.mass x (n+1) • (Core.normalized a x n ∘ d.family.Ψ x t) := by
    funext y
    simp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul,
      h.mass_normalized]
    exact h.rest_split x n _
  have hw : 0 < a.width n := Real.exp_pos _
  rw [Frame.residual, h.law_prefix d.seed d.scale d.family x n t.property,
    he, Local.K_add h.αpos h.αlt (hq.smul _) (hp.smul _),
    Local.K_smul h.αpos h.αlt hq, Local.K_smul h.αpos h.αlt hp]
  simp only [Pi.add_apply, Pi.smul_apply]
  rw [add_sub_right_comm, map_add, map_add, map_smul, map_smul,
    K_frame F hw t.property, K_frame F hw t.property, smul_smul, smul_smul, ← add_assoc]
  rfl

end Gsqg.Plane.Recovery

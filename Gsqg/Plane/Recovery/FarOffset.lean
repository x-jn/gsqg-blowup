module

public import Gsqg.Plane.Recovery.OffsetField
public import Gsqg.Plane.Recovery.SpreadMotion
public import Gsqg.Plane.Recovery.FarPlan
public import Gsqg.Plane.Core.General.Packets.Geometry

/-! # True transported scalars on the moving chart -/

@[expose] public section
noncomputable section
open Set
namespace Gsqg.Plane.Recovery.Offset

open MovingFrame
open Core.General (Space Scene packet normalized amplitude mass rest prefixField shift)
open StripSpace (Parameters)

variable {p : Core.Plan} {a : Parameters} {d : Scene p a} {n : ℕ} {A : Set (Space p a)}

set_option maxRecDepth 12000

def motion (d : Scene p a) (x : Space p a) : Motion a.α p.T (d.family.v x) :=
  ⟨d.family.Φ x,d.family.Ψ x,d.family.flow x⟩

theorem source_eq (d : Scene p a) (x : Space p a) (F : Frame p.T (d.M n x)) (t : ℝ)
    (hr : p.Ready a) (z : Point) :
    source d x F t z = late d x F t * phat d x F t (z - shift x n t) := by
  simp only [source,late,phat,Function.comp_apply]
  rw [mul_comm (mass x (n+1)),mul_assoc,hr.mass_normalized]

theorem late_eq (d : Scene p a) (x : Space p a) (F : Frame p.T (d.M n x)) (t : ℝ)
    (hr : p.Ready a) :
    late d x F t = speed d x F t * (mass x (n+1) / amplitude x n) := by
  have hm := hr.amplitude_pos x n
  rw [late,speed]
  field_simp

theorem fhat_regular (hr : p.Ready a) (d : Scene p a) (x : Space p a)
    (F : Frame p.T (d.M n x)) (t : p.I) :
    Continuous (fhat d x F t) ∧ HasCompactSupport (fhat d x F t) ∧
    (∀ z, fhat d x F t z ∈ Icc (0:ℝ) 1) := by
  obtain ⟨hc,hk⟩ := SpreadMotion.transported (motion d x) (w := a.width n)
    (Real.exp_pos _) (hr.packet_smooth x n).continuous (hr.packet_compact x n) F t
  exact ⟨hc,hk,fun _ => hr.packet_range x n _⟩

theorem phat_regular (hr : p.Ready a) (d : Scene p a) (x : Space p a)
    (F : Frame p.T (d.M n x)) (t : p.I) :
    Continuous (phat d x F t) ∧ HasCompactSupport (phat d x F t) ∧
    (∀ z, phat d x F t z ∈ Icc (0:ℝ) 1) := by
  obtain ⟨hc,hk⟩ := SpreadMotion.transported (motion d x) (w := a.width n)
    (Real.exp_pos _) (hr.normalized_smooth x n).continuous (hr.normalized_compact x n) F t
  exact ⟨hc,hk,fun _ => hr.normalized_unit x n _⟩

theorem speed_eq (hr : p.Ready a) (s : d.Stage n A) (ham : s.Matched) (x : A) (t : p.I) :
    speed d x.val (s.frame x) t =
      Scales.H p.b (n+1) * ((s.frame x).g t / (s.frame x).g p.T)^a.α := by
  rw [speed,ham x,Core.General.Scene.Stage.amplitude,StripMap.imageAmplitude,
    Frame.δ,StripSpace.Parameters.width,hr.scale]
  exact Widths.amplitude_identity ((s.frame x).positive _ t.property)
    ((s.frame x).positive _ (right_mem_Icc.mpr hr.time.le))

theorem speed_bound (hr : p.Ready a) (s : d.Stage n A) (ham : s.Matched) (x : A) (t : p.I) :
    speed d x.val (s.frame x) t ∈ Ioc 0 (2 * Scales.H p.b (n+1)) := by
  have hg := ((s.member x).ratio t p.T t.property.1 t.property.2 le_rfl).trans
    (mul_le_mul_of_nonneg_right (hr.p_bound n)
      ((s.frame x).positive _ (right_mem_Icc.mpr hr.time.le)).le)
  rw [speed_eq hr s ham x t]
  exact Widths.rate_bounds hr.box.αpos.le hr.box.αlt.le
    (Scales.H_pos p.b (n+1)) ((s.frame x).positive _ t.property) hg

theorem speed_le (hr : p.Ready a) (s : d.Stage n A) (ham : s.Matched) (x : A) (t : p.I) :
    |speed d x.val (s.frame x) t| ≤ 2 * Scales.H p.b (n+1) := by
  have h := speed_bound hr s ham x t
  rw [abs_of_pos h.1]
  exact h.2

theorem late_le (hr : p.Ready a) (s : d.Stage n A) (ham : s.Matched) (x : A) (t : p.I) :
    |late d x.val (s.frame x) t| ≤
      Real.exp (-(a.c/2) * Scales.L p.b (n+1)) * (2 * Scales.H p.b (n+1)) := by
  have h := hr.relative_mass x.val n
  rw [hr.scale] at h
  rw [late_eq _ _ _ _ hr,abs_mul,mul_comm,abs_of_nonneg h.1]
  exact mul_le_mul h.2 (speed_le hr s ham x t) (abs_nonneg _) (Real.exp_pos _).le

end Gsqg.Plane.Recovery.Offset

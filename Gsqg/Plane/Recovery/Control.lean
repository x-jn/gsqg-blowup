module

public import Gsqg.Plane.Recovery.Split
public import Gsqg.Plane.Recovery.OldStage

/-! # Residual bounds on every moving comparison rectangle

The increment estimate is applied twice. First we absorb only the older
and younger terms, retaining the actual velocity of the current packet.
This gives the input for spreading. A second application gives the full
Hölder bound used by the backward trajectories.
-/

@[expose] public section
noncomputable section
open Set Filter Real
namespace Gsqg.Plane.Recovery
open MovingFrame TrajectoryBox Scales

set_option maxRecDepth 10000
set_option maxHeartbeats 500000

variable {p : Core.Plan} {a : StripSpace.Parameters} {d : Core.Scene p a}
  {n : ℕ} {A : Set a.enlarge.space} {α c C B : ℝ}

private def Holder (α B : ℝ) : Prop :=
  ∀ {f : Field}, Continuous f → HasCompactSupport f →
    (∀ z, f z ∈ Icc (0:ℝ) 1) → (∀ z, f (-z) = f z) →
    ∀ z, ‖Local.K α f z‖ ≤ B * ‖z‖ ^ (1-α)

private theorem holder (ha : 0 < α) (hu : α < 1) : ∃ B : ℝ, 0 < B ∧ Holder α B := by
  obtain ⟨B,hB,h⟩ := K_holder ha hu
  refine ⟨B,hB,?_⟩
  intro f hf hc hr he z
  have hh := h hf hc (B := 1) (fun y => by rw [abs_of_nonneg (hr y).1]; exact (hr y).2) z
  rwa [K_even_zero α he,sub_zero,mul_one] at hh

/-- Keep the current velocity explicit while absorbing the other two. -/
private theorem isolate (hr : p.Ready a)
    (s : d.Stage n A) (ham : s.Matched) (x : A) (t : p.I)
    (hB : 0 < B) (hk : Holder a.α B)
    {R : ℝ} (hR : 1 ≤ R) (z : Point) (hz : ‖z‖ ≤ R)
    (ho : ‖old d x.val (s.frame x) t z‖ ≤ exp (-√(L p.b n)/2))
    (he : exp (-√(L p.b n)/2) + B * exp (-(a.c/2) * L p.b (n+1)) *
      (2 * H p.b (n+1)) * R ≤ 1) :
    ‖(s.frame x).residual (a.width n) (d.family.v x.val) t z‖ ≤
      1 + 2*H p.b (n+1) * ‖Local.K a.α (fhat d x.val (s.frame x) t) z‖ := by
  obtain ⟨hc,hs,hrg,hoe⟩ := phat_regular hr.box d x.val (s.frame x) t
  have hx : ‖z‖ ^ (1-a.α) ≤ R :=
    (Real.rpow_le_rpow (norm_nonneg _) hz (sub_nonneg.mpr hr.box.αlt.le)).trans
      (Real.rpow_le_self_of_one_le hR (sub_le_self _ hr.box.αpos.le))
  have hp := (hk hc hs hrg hoe z).trans (mul_le_mul_of_nonneg_left hx hB.le)
  have ht := mul_le_mul (late_le hr s ham x t) hp (norm_nonneg _)
    (mul_nonneg (exp_pos _).le (mul_nonneg (by norm_num) (H_pos _ _).le))
  rw [residual hr.box, add_right_comm]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    exact (add_le_add ho ht).trans (le_trans (by apply le_of_eq; ring) he)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (speed_le hr s ham x t) (norm_nonneg _)

/-- The two estimates used by spreading and comparison, with a common
threshold for all strip indices and all actual motions. -/
def Boxes (α c C b : ℝ) : Prop :=
  ∀ {p : Core.Plan} {a : StripSpace.Parameters} {d : Core.Scene p a}
    {n : ℕ} {A : Set a.enlarge.space},
    a.α = α → p.c = c → p.C = C → p.b = b →
    p.Ready a → OldControl a.α d.K p.γ p.CV p.b →
    ∀ (s : d.Stage n A), s.Matched → ∀ (x : A), ∃ Z : ℝ,
      Control (s.frame x) (d.family.v x.val) (a.width n)
        (Q p.b (n+1)) (H p.b (n+1)) Z (outerRadius p.b n) a.α ∧
      ∀ t : p.I, ∀ z : Point, ‖z‖ ≤ Q p.b (n+1)^5 * outerRadius p.b n →
        |((s.frame x).residual (a.width n) (d.family.v x.val) t z).2| ≤
          1 + 2*H p.b (n+1) *
            ‖Local.K a.α (fhat d x.val (s.frame x) t) z -
              Local.K a.α (fhat d x.val (s.frame x) t) 0‖

theorem eventually_boxes (ha : 0 < α) (hu : α < 1) (hc : 0 < c) (hC : 1 ≤ C) :
    ∀ᶠ b : ℝ in atTop, Boxes α c C b := by
  obtain ⟨B,hB,hk⟩ := holder ha hu
  filter_upwards [control_of_M1 (zero_le_one.trans hC) ha hu.le (2*B),
    SpreadPhysical.exterior_scales (show 0 < α*c/2 by positivity) B] with b hctl he
  intro p a d n A heα hpc hpC hb hr hold s ham x
  subst α c C b
  have hR : 1 ≤ Q p.b (n+1)^5 * outerRadius p.b n := by
    rw [outerRadius_eq]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_Q _ _))
      (Real.one_le_exp (by positivity))
  have hbudget : exp (-√(L p.b n)/2) + B * exp (-(a.c/2) * L p.b (n+1)) *
      (2 * H p.b (n+1)) * (Q p.b (n+1)^5 * outerRadius p.b n) ≤ 1 := by
    rw [hr.lower]
    exact he n
  have hm (t : p.I) (z : Point) (hz : ‖z‖ ≤ Q p.b (n+1)^5 * outerRadius p.b n) :=
    isolate hr s ham x t hB hk hR z hz
      ((hold rfl rfl rfl rfl rfl hr s x t).2.1 z hz) hbudget
  have h := s.member x
  refine ⟨2*B,hctl n (s.frame x) (d.family.v x.val) (a.width n)
    (exp_pos _) h.cont h.size (fun r h₁ v h₂ => h.ratio r v h₁.1 h₂.1 h₂.2) ?_,?_⟩
  · intro r ht z hz
    obtain ⟨hf,hf',hbnd,hev⟩ := fhat_regular hr.box d x.val (s.frame x) ⟨r,ht⟩
    refine (hm ⟨r,ht⟩ z hz).trans (by
      have hH := H_pos p.b (n+1)
      have h' := mul_le_mul_of_nonneg_left (hk hf hf' hbnd hev z)
        (show 0 ≤ 2*H p.b (n+1) by positivity)
      exact (add_le_add le_rfl h').trans_eq (by ring))
  · intro t z hz
    have hev := (fhat_regular hr.box d x.val (s.frame x) t).2.2.2
    rw [K_even_zero _ hev, sub_zero, ← Real.norm_eq_abs]
    exact (norm_snd_le _).trans (hm t z hz)

end Gsqg.Plane.Recovery

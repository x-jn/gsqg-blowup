module

public import Gsqg.Plane.Recovery.Frames
public import Gsqg.Plane.Recovery.OffsetOutput

/-!
# The true frame and the reference frame with a displacement

The error is sampled at the true frame point and at the translated
reference point. Only the active part of the scalar has a local
pointwise estimate. The velocity of the origin therefore needs the
same layer estimate as the velocity of a moving particle.
-/

@[expose] public section
noncomputable section
open Set Real MeasureTheory
namespace Gsqg.Plane.Recovery.Offset
open MovingFrame FrameComparison CenterCell

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

variable {S α : ℝ} {M : ℝ → Mat} {u : Velocity} {h : Motion α S u} {F : Frame S M}

/-- Both transported scalars are nonnegative and at most one. The young
scalar enters the velocity only after multiplication by ε and restriction
to the exterior of the prescribed moving strip. -/
def Comparison (γ ε A : ℝ) (q p W : Field) (a y : Point) : Prop :=
  (1+|y.2|) * |q y - W (y+a)| ≤ A ∧
  (3*γ/2 ≤ |y.2| → (1+|y.2|) * (ε * p y) ≤ A)

structure Data (h : Motion α S u) (F : Frame S M) where
  w : ℝ
  D : ℝ
  E : ℝ
  Q : ℝ
  Cw : ℝ
  γ : ℝ
  ε : ℝ
  c : ℝ
  q : Field
  p : Field
  a : ℝ → Point
  W : Path
  U : Velocity
  G : Velocity
  geometry : Geometry F u w Q D E α
  time : S ≤ Q
  large : 128 ≤ Q
  extent : 1 ≤ D
  Cw_nonneg : 0 ≤ Cw
  depth : E = Q ^ (Cw + 6)
  gap : 0 < γ
  gap_small : γ ≤ 1/16
  eps : 0 ≤ ε
  eps_small : (1+2*D)*ε ≤ 1
  cost : 0 ≤ c
  gain : 5*c*Q^Cw ≤ Q^(Cw+3)
  escape : 2*c ≤ γ*Q^(Cw+3)
  prefactor : (1+S)*(1+2*D) ≤ exp (E/2)
  M_cont : ContinuousOn M (Icc 0 S)
  q_unit : ∀ y, q y ∈ Icc (0:ℝ) 1
  p_unit : ∀ y, p y ∈ Icc (0:ℝ) 1
  plateau : ∀ y : Point, |y.1| ≤ D*Q^1000/2*w → |y.2| ≤ 3/4*w → q y = 1
  tail : ∀ y : Point, p y ≠ 0 → |y.2| ≤ γ/2*w
  strip : Output F (D*Q^1000) w E Q Cw γ a q W U
  offset : ∀ r ∈ Icc 0 S, ‖a r‖ ≤ γ/16
  ode : ∀ r ∈ Icc 0 S, HasDerivWithinAt a (F.drift r (a r) + U r (a r)) (Icc 0 S) r
  reference : ∀ r ∈ Icc 0 S, ∀ Z : Point, ‖Z‖ ≤ D*Q^1000/2 → ‖U r Z‖ ≤ c/2
  split : ∀ r ∈ Icc 0 S, ∀ z : Point, ‖z + a r‖ ≤ D*Q^1000/2 →
    F.residual w u r z = (U r (z+a r) - U r (a r)) + (G r z - G r 0)
  localEstimate : ∀ r ∈ Icc 0 S, ∀ (z : Point) (A : ℝ), 0 ≤ A →
    (∀ y : Point, ‖y-z‖ ≤ D/(100*E) → ‖y+a r‖ ≤ D*Q^1000/2 ∧
      Comparison γ ε A (q ∘ h.Ψ r ∘ F.A w r) (p ∘ h.Ψ r ∘ F.A w r) (W r) (a r) y) →
    ‖G r z‖ ≤ c/2*A

namespace Data

variable (d : Data h F)

def label (r : ℝ) (z : Point) := h.Ψ r (F.A d.w r z)
def Λ := d.Q ^ (d.Cw + 3)
def R := d.D * d.Q ^ 1000
def size := d.D / (100*d.E)
def b (r : ℝ) := 2 * (d.strip.self r + d.strip.ext)

def OnLayer (i : ℕ) (A : ℝ → ℝ) : Prop :=
  ∀ r ∈ Icc 0 S, ∀ y ∈ layer F d.Q d.D d.E i r,
    Comparison d.γ d.ε (A r) (d.q ∘ d.label r) (d.p ∘ d.label r) (d.W r) (d.a r) y

theorem one_Q : 1 ≤ d.Q := by linarith [d.large]
theorem Q_pos : 0 < d.Q := zero_lt_one.trans_le d.one_Q
theorem weight : 1 ≤ d.Q ^ d.Cw := one_le_rpow d.one_Q d.Cw_nonneg
theorem Λ_nonneg : 0 ≤ d.Λ := rpow_nonneg d.Q_pos.le _
theorem horizon : exp 2 * d.Λ * S ≤ d.E := by
  rw [d.depth]
  exact Recurrence.horizon d.Cw (Real.exp_one_lt_three.le.trans d.geometry.large) d.time

theorem b_nonneg {r : ℝ} (hr : r ∈ Icc 0 S) : 0 ≤ d.b r :=
  mul_nonneg zero_le_two (add_nonneg (d.strip.self_nonneg r hr) d.strip.ext_nonneg)

theorem b_int : IntervalIntegrable d.b volume 0 S :=
  (d.strip.self_int.add intervalIntegrable_const).const_mul _

theorem b_bound (t : Icc 0 S) : (∫ r in (0:ℝ)..t.val, d.b r) ≤ d.γ/2 := by
  refine (intervalIntegral.integral_mono_interval le_rfl t.property.1 t.property.2
    ((ae_restrict_iff' measurableSet_Ioc).mpr
      (ae_of_all _ (fun _ hr => d.b_nonneg (Ioc_subset_Icc_self hr)))) d.b_int).trans ?_
  unfold b
  rw [intervalIntegral.integral_const_mul]
  linarith only [d.strip.budget]

theorem b_int_to (t : Icc 0 S) : IntervalIntegrable d.b volume 0 t.val := by
  refine d.b_int.mono_set ?_
  rw [uIcc_of_le t.property.1,uIcc_of_le h.positive.le]
  exact Icc_subset_Icc_right t.property.2

theorem radius_bound {i : ℕ} (hi : i ≤ ⌈d.E⌉₊) :
    d.D ≤ radius d.D ⌈d.E⌉₊ i ∧ radius d.D ⌈d.E⌉₊ i ≤ 2*d.D :=
  radius_bounds d.geometry.size (Nat.ceil_pos.mpr (zero_lt_one.trans_le d.geometry.depth)) hi

theorem size_bound : d.size ≤ d.D/2 :=
  div_le_div_of_nonneg_left d.geometry.size.le (by norm_num) (by linarith [d.geometry.depth])

theorem layer_mono {i : ℕ} (hi : i ≤ ⌈d.E⌉₊) {r : ℝ} (hr : r ∈ Icc 0 S) :
    layer F d.Q d.D d.E i r ⊆ box (aspect F d.Q r) (2*d.D) :=
  box_mono (zero_le_one.trans (d.geometry.lower hr)) (d.radius_bound hi).2

theorem inner_mem {i : ℕ} (hi : i ≤ ⌈d.E⌉₊) {r : ℝ} (hr : r ∈ Icc 0 S)
    {y : Point} (hy : ‖y‖ ≤ d.D) : y ∈ layer F d.Q d.D d.E i r := by
  have h := hy.trans (d.radius_bound hi).1
  exact ⟨(norm_fst_le y).trans (h.trans
    (le_mul_of_one_le_right ((norm_nonneg _).trans h) (d.geometry.lower hr))),
    (norm_snd_le y).trans h⟩

theorem center_mem {i : ℕ} (hi : i ≤ ⌈d.E⌉₊) {r : ℝ} (hr : r ∈ Icc 0 S)
    {y : Point} (hy : ‖y - 0‖ ≤ d.size) : y ∈ layer F d.Q d.D d.E i r := by
  rw [sub_zero] at hy
  exact d.inner_mem hi hr (hy.trans (d.size_bound.trans (by linarith [d.extent])))

theorem box_shift {r : ℝ} (hr : r ∈ Icc 0 S) {y : Point}
    (hy : y ∈ box (aspect F d.Q r) (2*d.D)) : ‖y+d.a r‖ ≤ d.R/2 := by
  have h' := d.geometry.lower hr
  have hb := box_sup_bound h' (d.geometry.upper hr) hy
  have hv : 1 ≤ d.D*d.Q^4 :=
    one_le_mul_of_one_le_of_one_le d.extent (h'.trans (d.geometry.upper hr))
  have hm : 8 * d.Q^4 ≤ d.Q^1000 := by
    calc
      _ ≤ d.Q * d.Q^4 :=
        mul_le_mul_of_nonneg_right (by linarith [d.large]) (by positivity)
      _ = d.Q^5 := by ring
      _ ≤ _ := pow_le_pow_right₀ d.one_Q (by norm_num)
  unfold R
  refine (norm_add_le _ _).trans ?_
  linarith only [hb,hv,d.offset r hr,d.gap_small,
    mul_le_mul_of_nonneg_left hm d.geometry.size.le]

theorem layer_shift {i : ℕ} (hi : i ≤ ⌈d.E⌉₊) {r : ℝ} (hr : r ∈ Icc 0 S)
    {y : Point} (hy : y ∈ layer F d.Q d.D d.E i r) : ‖y+d.a r‖ ≤ d.R/2 :=
  d.box_shift hr (d.layer_mono hi hr hy)

theorem center_bound {r : ℝ} (hr : r ∈ Icc 0 S) : ‖d.a r‖ ≤ d.R/2 := by
  have hh := d.layer_shift le_rfl hr
    (d.inner_mem le_rfl hr (show ‖(0:Point)‖ ≤ d.D by simpa using d.geometry.size.le))
  simpa using hh

theorem horizontal {r : ℝ} (hr : r ∈ Icc 0 S) {z : Point}
    (hz : z ∈ box (aspect F d.Q r) (2*d.D)) :
    |(d.w • z).1| ≤ d.R/2*d.w := by
  have h := (norm_fst_le z).trans ((box_sup_bound
    (d.geometry.lower hr) (d.geometry.upper hr) hz).trans
      (radius_fits d.geometry.size.le (by linarith [d.large])))
  rw [Prod.smul_fst,smul_eq_mul,abs_mul,abs_of_pos d.geometry.width,mul_comm d.w]
  exact mul_le_mul_of_nonneg_right h d.geometry.width.le

theorem difference {i : ℕ} (hi : i ≤ ⌈d.E⌉₊) {A : ℝ → ℝ} (ha : d.OnLayer i A)
    {r : ℝ} (hr : r ∈ Icc 0 S) (ha₀ : 0 ≤ A r)
    {z : Point} (hn : ∀ y : Point, ‖y-z‖ ≤ d.size → y ∈ layer F d.Q d.D d.E i r) :
    ‖d.G r z - d.G r 0‖ ≤ d.c*A r := by
  have hu (y : Point) (hy : y ∈ layer F d.Q d.D d.E i r) :=
    And.intro (d.layer_shift hi hr hy) (ha r hr y hy)
  have hz := d.localEstimate r hr z (A r) ha₀ (fun y hy => hu y (hn y hy))
  have ho := d.localEstimate r hr 0 (A r) ha₀ (fun y hy => hu y (d.center_mem hi hr hy))
  exact (norm_sub_le _ _).trans ((add_le_add hz ho).trans_eq (by ring))

end Data

end Gsqg.Plane.Recovery.Offset

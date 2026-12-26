module

public import Gsqg.Plane.Exterior.Kinematics
public import Gsqg.Plane.Exterior.CoreVelocity
public import Gsqg.Plane.IncrementDerivative

/-!
# Velocity slopes and quantitative smallness

Only the amplitude and first derivative of an initial exterior component
enter its estimate. The two estimates will be added after interpolation.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace Gsqg.Plane.Exterior
open Local

/-- The loss due to the change of norm and the bootstrap margin. -/
def loss (α : ℝ) : ℝ := (16 : ℝ) ^ α

theorem loss_pos (α : ℝ) : 0 < loss α := by unfold loss; positivity

/-- The coefficient for one component in the product norm. -/
def unitSlope (α : ℝ) : ℝ := 2 * gradientConstant α * loss α

variable {α R ε m l T D s t : ℝ} {g f j : Data} {v Φ Ψ : Velocity}

theorem unitSlope_nonneg (ha : 0 < α) (hu : α < 1) : 0 ≤ unitSlope α :=
  mul_nonneg (mul_nonneg zero_le_two (gradientConstant_nonneg ha hu)) (loss_pos α).le

theorem enlarge_slope (hl : 0 < l) (hb : m^(1-α)*l^α ≤ ε) :
    m^(1-α)*(16*l)^α ≤ loss α * ε := by
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 16) hl.le, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hb (loss_pos α).le

theorem velocity_slope (ha : 0 < α) (hu : α < 1)
    {a : E → ℝ} (hm : Measurable a) (hb : ∀ z, ‖a z‖ ≤ m)
    (hl : 0 ≤ l) (hp : ∀ x y, ‖a x - a y‖ ≤ l * ‖x-y‖) (x y : Point) :
    ‖inc α a x - inc α a y‖ ≤ 2 * (gradientConstant α * m^(1-α) * l^α) * ‖x-y‖ := by
  have hd (z : E) := hasFDerivAt_centeredVelocity_pointwise ha hu hm hb hl
    (x := z) (fun w => hp w z)
  have hb' (z : E) :
      ‖fderiv ℝ (centeredVelocity α a) z‖ ≤ gradientConstant α * m^(1-α) * l^α := by
    rw [(hd z).fderiv]
    exact norm_centeredDerivative_le ha hu hm hb hl (fun w => hp w z)
  have hc := (norm_nonneg _).trans (hb' 0)
  refine inChart_lip hc ?_ x y
  intro z w
  exact (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
    (fun p _ => (hd p).differentiableAt) (fun p _ => hb' p) (mem_univ w) (mem_univ z)

theorem Size.inc_lip (hg : Size R m l g) (ha : 0 < α) (hu : α < 1)
    (h : Core.Motion T v Φ Ψ) (ht : t ∈ Icc 0 T)
    (hb : m^(1-α)*l^α ≤ ε) (hp : Slope g Ψ t (16*l)) (x y : Point) :
    ‖inc α (shifted g Ψ t) x - inc α (shifted g Ψ t) y‖ ≤ unitSlope α * ε * ‖x-y‖ := by
  have hl := hg.lpos
  refine (velocity_slope ha hu (measurable_shifted h ht g) (hg.bound_shifted Ψ t)
    (by positivity : 0 ≤ 16*l) hp x y).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have he := mul_le_mul_of_nonneg_left (enlarge_slope hl hb)
    (mul_nonneg zero_le_two (gradientConstant_nonneg ha hu))
  simpa only [unitSlope, mul_assoc] using he

/-- Scale inequalities used in the transport argument. -/
structure Window (α R ε D T : ℝ) : Prop where
  large : 8 < R
  positive : 0 < D
  tolerance : 0 < ε
  small : D*T ≤ 1/128
  growth : 4 * incrementConstant α * R^(-α) + 2 * unitSlope α * ε ≤ D
  exterior : farCoefficient α * R^(-α) + 2 * unitSlope α * ε ≤ D

theorem Window.radius (h : Window α R ε D T) : 0 < R :=
  lt_trans (by norm_num) h.large

/-- Quantitative data on the three initial profiles. -/
structure Inputs (α R ε : ℝ) (f g j : Data) (m l n k : ℝ) : Prop where
  core : ∀ z : E, ‖f z‖ ≤ 2
  support : ∀ z : E, f z ≠ 0 → ‖z‖ ≤ R/8
  first : Size R m l g
  second : Size R n k j
  small₁ : m^(1-α)*l^α ≤ ε
  small₂ : n^(1-α)*k^α ≤ ε

theorem inputs_of_ready {C : ℝ} (A : Core.EvenCore α C) (x : A.X)
    (hr : 24*A.R ≤ R) (hg : Ready α R ε g) (hj : Ready α R ε j) :
    ∃ m l n k, Inputs α R ε (A.f x) g j m l n k := by
  obtain ⟨m,l,hg,he⟩ := hg.size
  obtain ⟨n,k,hj,he'⟩ := hj.size
  refine ⟨m,l,n,k,?_,?_,hg,hj,he,he'⟩
  · intro z
    rw [Real.norm_of_nonneg ((A.peak x).nonneg z)]
    rcases eq_or_ne z 0 with rfl | hn
    · exact (A.center x).2
    exact ((A.peak x).strict z hn).le.trans (A.center x).2
  · intro z hz
    have h : ‖z‖ < 3*A.R := lt_of_not_ge fun he => hz (A.support x z he)
    linarith

end Gsqg.Plane.Exterior

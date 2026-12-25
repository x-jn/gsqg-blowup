module

public import Gsqg.FirstNonlinearSource
public import Gsqg.FirstNonlinearImage
public import Gsqg.FirstNonlinearExterior
public import Gsqg.FirstResidualIdentity
public import Gsqg.FirstShiftLoss

@[expose] public section

/-! # The first-strip nonlinear source operator
The first-grid norms control both the forcing at zero and the
difference at two admissible graph corrections. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Gsqg.GraphFront
namespace Gsqg.FirstNonlinear
open Mixed (first)
open FirstAnalyticMajorant (size peak)
open VerticalJet (Jet component coord)
open GraphLinear (Data)
open GraphRemainder (residualTerm)
open StarProduct (synth)
open Weighted (Front both)
open FirstSourceControl (Times R)
open FirstMass (Family Admissible nm factor)
open FirstNonlinearCut (regular rank)
open FirstNonlinearExterior (Ball)
open FirstNonlinearImage (Image)
open SourceMajorant (Profile moment)

set_option maxRecDepth 4000
set_option maxHeartbeats 850000

variable {I : Type*} {N : ℕ} {r : I → ℝ} {F : Front}
    {L l B D p C : ℝ} {P : Data (both F)} {hN : 0 < N}

abbrev Curve (hN : 0 < N) (P : Data (both F)) (L : ℝ) := Times L → Coeff hN P

def values {P : Data (both F)} (u : Curve hN P L) : Vector L F := fun t => (u t).val

theorem values_valid (u : Curve hN P L) :
    ∀ t, Integrable (values u t) (first N hN) := fun t => (u t).property.2.1

@[simp] theorem values_zero : values (0 : Curve hN P L) = 0 := rfl

@[simp] theorem values_add (x y : Curve hN P L) :
    values (x+y) = values x + values y := rfl

@[simp] theorem values_sub (x y : Curve hN P L) :
    values (x-y) = values x - values y := rfl

structure System (hN : 0 < N) (P : Data (both F)) (L l D B : ℝ) where
  w : Curve hN P L
  u : Family F → Curve hN P L
  zero : u 0 = 0
  grid : ∀ x, Admissible L l N x → ∀ t (j : ℤ), (u x t).val ((j:ℝ)/N) = x j t
  wave : jets N (R L l) (values w) ≤ ENNReal.ofReal (B*(L^78)⁻¹)
  profile : P.p = Weighted.p F
  ref : P.L = l
  large : 32 * D * (B+2) ≤ L
  scale : 2 ≤ L
  positive : 0 < l
  radius : ∀ t, 0 ≤ R L l t
  upper : P.L ≤ D
  lower : 1 ≤ D*P.L
  one : 1 ≤ D
  nonneg : 0 ≤ B

namespace System
variable (s : System hN P L l D B) {x y : Family F}

include s in
theorem hL : 1 ≤ L := by linarith [s.scale]

def total (x : Family F) : Vector L F := values (s.w + s.u x)

@[simp] theorem total_zero : s.total 0 = values s.w := by simp [total,s.zero]

theorem valid (x : Family F) :
    ∀ t, Integrable (s.total x t) (first N hN) := values_valid _

theorem total_sub (x y : Family F) :
    s.total x - s.total y = values (s.u x - s.u y) := by
  simp [total]

theorem small (hx : Admissible L l N x) :
    ENNReal.ofReal D * jets N (R L l) (s.total x) ≤ 1/32 := by
  have hu := input_small s.hL hx (u := values (s.u x)) (s.grid x hx)
  have h := FirstNonlinearExterior.mass_add hN (R L l) (values s.w) (values (s.u x))
  have h' := h.trans (add_le_add s.wave hu)
  exact (mul_le_mul_right (h'.trans le_self_add) _).trans (threshold s.one s.nonneg s.hL s.large)

theorem small' (hx : Admissible L l N x) :
    jets N (R L l) (s.total x) ≤ 1/32 :=
  (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.mpr s.one)).trans (s.small hx)

def ball (x : Family F) (hx : Admissible L l N x) : Ball (both F) hN (R L l) :=
  ⟨s.total x,s.valid x,s.small' hx⟩

theorem correction (hx : Admissible L l N x) (hy : Admissible L l N y) :
    jets N (R L l) (s.total x-s.total y) ≤ ENNReal.ofReal (L^122)*nm L l N (x-y) ∧
    energy P N (R L l) (s.total x-s.total y) ≤ ENNReal.ofReal ((L^73)⁻¹)*nm L l N (x-y) := by
  rw [s.total_sub]
  exact input_diff s.hL hx hy (u := values (s.u x)) (v := values (s.u y))
    (s.grid x hx) (s.grid y hy) s.profile

abbrev Field (F : Front) (hN : 0 < N) (L l : ℝ) :=
  Ball (both F) hN (R L l) → Vector L F

def exterior (G : Field F hN L l) (x : Family F) : Vector L F := by
  classical
  exact if hx : Admissible L l N x then
    fun t => ({0}:Set ℝ)ᶜ.indicator (G (s.ball x hx) t) else 0

theorem exterior_eq (G : Field F hN L l) (hx : Admissible L l N x) :
    s.exterior G x = fun t => ({0}:Set ℝ)ᶜ.indicator (G (s.ball x hx) t) := by
  simp only [exterior,dite_eq_left hx]

theorem exterior_bounds (q : ExteriorComposition.Scale P.α l N)
    {G H : Field F hN L l} (hg : FirstNonlinearExterior.Scaled q (both F) (R L l) G H L) :
    jets N (R L l) (s.exterior G 0) ≤ ENNReal.ofReal (L^476)⁻¹ ∧
    ∀ x y, Admissible L l N x → Admissible L l N y →
      jets N (R L l) (s.exterior G x-s.exterior G y) ≤
        ENNReal.ofReal (L^266)⁻¹ * nm L l N (x-y) := by
  constructor
  · rw [s.exterior_eq G (FirstSourceControl.zero_mem L l N)]
    exact hg.projected _
  intro x y hx hy
  rw [s.exterior_eq G hx,s.exterior_eq G hy]
  exact FirstNonlinearExterior.projected_diff q hg (s.ball x hx) (s.ball y hy) _
    (s.correction hx hy).1

open FirstNonlinearImage (jointInput mass multiple radius Bounds)
open FirstIntegral (p₁)

theorem mass_eq (Y : Vector L F) :
    mass N (R L l) (p₁ F) Y = jets N (R L l) Y := by
  unfold mass jets FirstNonlinearImage.mag
  simp only [FirstIntegral.p₁_eq,ofReal_norm]

theorem joint_small {U V : Vector L F}
    (hu : jets N (R L l) U ≤ 1/32) (hv : jets N (R L l) V ≤ 1/32) :
    size N (R L l) (jointInput U V) ≤ 1 :=
  (FirstAnalyticMajorant.size_add N (R L l) (fun t k => ‖U t k‖ₑ) (fun t k => ‖V t k‖ₑ)).trans
    ((add_le_add hu hv).trans (by
      have e := (show (1:ℝ)/32 + 1/32 ≤ 1 by norm_num)
      have h := ENNReal.ofReal_le_ofReal e
      rw [ENNReal.ofReal_add (by norm_num) (by norm_num),
        ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_one,ENNReal.ofReal_ofNat] at h
      exact h))

end System
end Gsqg.FirstNonlinear

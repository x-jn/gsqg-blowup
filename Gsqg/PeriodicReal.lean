module

public import Gsqg.GraphSymmetry
public import Gsqg.FrozenParam

@[expose] public section

/-!
# Real resonance coordinates

The real system uses the first coordinate unchanged and multiplies the
second complex coordinate by i. Thus the real pair `(P,Q)` corresponds
to the complex pair `(P,-iQ)` for the generator with factor `-iκ`.
-/

noncomputable section

open Gsqg.Weighted Gsqg.WeightedBlock
open scoped InnerProductSpace

namespace Gsqg.PeriodicReal

variable (F : Front)

def real : Submodule ℝ (H F) :=
  (WeightedFlow.reflect (μ F) - 1).ker

instance : CompleteSpace (real F) :=
  (WeightedFlow.reflect (μ F) - 1).isClosed_ker.completeSpace_coe

theorem mem_real {x : H F} : x ∈ real F ↔ star x = x := by
  change WeightedFlow.reflect (μ F) x - x = 0 ↔ _
  rw [WeightedFlow.reflect_apply,sub_eq_zero]

def R (x : H F) (h : IsReal F x) : real F :=
  ⟨x, (mem_real F).mpr (GraphSymmetry.star_eq F h)⟩

abbrev E := (real F) × (real F)

def restrict (L : H F →L[ℂ] H F) (h : ∀ x, star (L x) = L (star x)) :
    real F →L[ℝ] real F :=
  ((L.restrictScalars ℝ).comp (real F).subtypeL).codRestrict (real F) fun x =>
    (mem_real F).mpr ((h x).trans (congrArg L ((mem_real F).mp x.property)))

def A (W : Data) : E F →L[ℝ] E F :=
  W.κ • ((-(restrict F (K F W) (star_K F W)).comp
    (ContinuousLinearMap.snd ℝ (real F) (real F))).prod
    ((restrict F (D F W) (star_D F W)).comp (ContinuousLinearMap.fst ℝ (real F) (real F))))

def B (κ : ℝ) : E F →L[ℝ] E F :=
  let S := restrict F (FrozenParam.shear F) (star_mult F (FrozenParam.coordinate F))
  κ • ((-S.comp (ContinuousLinearMap.snd ℝ (real F) (real F))).prod
    (S.comp (ContinuousLinearMap.fst ℝ (real F) (real F))))

@[simp] theorem A_fst (W : Data) (z : E F) :
    ((A F W z).1 : H F) = W.κ • -(K F W z.2) := rfl

@[simp] theorem A_snd (W : Data) (z : E F) :
    ((A F W z).2 : H F) = W.κ • D F W z.1 := rfl

@[simp] theorem B_fst (κ : ℝ) (z : E F) :
    ((B F κ z).1 : H F) = κ • -(FrozenParam.shear F z.2) := rfl

@[simp] theorem B_snd (κ : ℝ) (z : E F) :
    ((B F κ z).2 : H F) = κ • FrozenParam.shear F z.1 := rfl

abbrev exponential {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (t : ℝ) (L : X →L[ℝ] X) : X →L[ℝ] X := NormedSpace.exp (t • L)

def U (W : Data) (ρ : ℝ) : E F →L[ℝ] E F :=
  exponential (Real.pi / (W.κ * ρ)) (A F W)

variable (x y : real F)

def u : E F := (x,0)
def v : E F := (0,y)
def p : E F →L[ℝ] ℝ :=
  (⟪(y : H F),(x : H F)⟫_ℝ)⁻¹ •
    ((innerSL ℝ (y : H F)).comp ((real F).subtypeL.comp
      (ContinuousLinearMap.fst ℝ (real F) (real F))))
def q : E F →L[ℝ] ℝ :=
  (⟪(y : H F),(x : H F)⟫_ℝ)⁻¹ •
    ((innerSL ℝ (x : H F)).comp ((real F).subtypeL.comp
      (ContinuousLinearMap.snd ℝ (real F) (real F))))

@[simp] theorem p_apply (z : E F) :
    p F x y z = (⟪(y : H F),(x : H F)⟫_ℝ)⁻¹ * ⟪(y : H F),(z.1 : H F)⟫_ℝ := rfl
@[simp] theorem q_apply (z : E F) :
    q F x y z = (⟪(y : H F),(x : H F)⟫_ℝ)⁻¹ * ⟪(x : H F),(z.2 : H F)⟫_ℝ := rfl

def P : E F →L[ℝ] E F :=
  (p F x y).smulRight (u F x) + (q F x y).smulRight (v F y)

@[simp] theorem P_fst (z : E F) :
    ((P F x y z).1 : H F) = (p F x y z) • (x : H F) := by
  change p F x y z • (x : H F) + q F x y z • (0:H F) = _
  simp

@[simp] theorem P_snd (z : E F) :
    ((P F x y z).2 : H F) = (q F x y z) • (y : H F) := by
  change p F x y z • (0:H F) + q F x y z • (y : H F) = _
  simp

end Gsqg.PeriodicReal

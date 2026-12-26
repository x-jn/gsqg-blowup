module

public import Gsqg.Plane.Recovery.CompareCaps
public import Gsqg.ComparisonDerivative
public import Gsqg.StripGevrey

/-!
# Matrix recovery in a translated comparison chart

The physical self velocity is centered at zero before applying the
frame. The translated smooth field is differentiated at the reference
point, and constants disappear on differentiation. The width cancels
between the forward and inverse maps of the chart.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Gsqg.Plane.Recovery.Offset

open MovingFrame
open Gsqg.ComparisonDerivative (raw predicted entry_bound)

variable {S w t α D A C d R ν b : ℝ} {M : ℝ → Mat} {a : Point}
  {U V k : Point → Point}

/-- Recover the measured derivative in the physical basis. The last
matrix Z can be any prescribed reference derivative. -/
theorem rotated_difference (F : Frame S M) (hw : 0 < w) (ht : t ∈ Icc 0 S)
    (hu : DifferentiableAt ℝ U 0) (hv : DifferentiableAt ℝ V a)
    (hk : DifferentiableAt ℝ k 0)
    (hsplit : ∀ z, F.B w t (b • (U (F.A w t z) - U 0)) =
      V (z+a) + ν • (k z - k 0)) (Mp Z : Mat) :
    raw Mp b U - predicted Mp (F.e t) ν Z =
      (F.O t).comp ((fderiv ℝ V a + ν • (fderiv ℝ k 0 - Z)).comp (transpose (F.e t))) := by
  have hu' : HasFDerivAt U (fderiv ℝ U 0) (F.A w t 0) := by
    rw [map_zero]
    exact hu.hasFDerivAt
  have hv' : HasFDerivAt (fun z => V (z+a)) (fderiv ℝ V a) 0 := by
    rw [hasFDerivAt_comp_add_right,zero_add]
    exact hv.hasFDerivAt
  have h₁ := (F.B w t).hasFDerivAt.comp (0:Point)
    (((hu'.comp 0 (F.A w t).hasFDerivAt).sub_const (U 0)).const_smul b)
  have h₂ := hv'.add ((hk.hasFDerivAt.sub_const (k 0)).const_smul ν)
  have hd := (h₁.congr_of_eventuallyEq (Eventually.of_forall fun z => (hsplit z).symm)).unique h₂
  apply ContinuousLinearMap.ext
  intro x
  have he := congrArg (fun L : Mat => F.A w t (L (transpose (F.e t) x))) hd
  change F.A w t (F.B w t (b • fderiv ℝ U 0 (F.A w t (transpose (F.e t) x)))) =
    F.A w t (fderiv ℝ V a (transpose (F.e t) x) + ν • fderiv ℝ k 0 (transpose (F.e t) x)) at he
  rw [F.A_B hw ht] at he
  have hδ := F.δ_pos hw ht
  have hi : F.A w t (transpose (F.e t) x) = F.δ w t • x := by
    change F.δ w t • rotation (F.e t) (transpose (F.e t) x) = _
    rw [rotation_transpose (F.unit _ ht)]
  rw [hi,map_smul,smul_comm] at he
  change F.δ w t • _ = F.δ w t • F.O t _ at he
  have he' := congrArg (fun z : Point => (F.δ w t)⁻¹ • z) he
  simp only [inv_smul_smul₀ hδ.ne'] at he'
  change Mp x + b • fderiv ℝ U 0 x -
      (Mp x + ν • rotation (F.e t) (Z (transpose (F.e t) x))) =
    F.O t (fderiv ℝ V a (transpose (F.e t) x) +
      ν • (fderiv ℝ k 0 (transpose (F.e t) x) - Z (transpose (F.e t) x)))
  rw [add_sub_add_left_eq_sub,he',smul_sub,← add_sub_assoc,map_sub,map_smul,Frame.O]

/-- The n=1 part of the Gevrey estimate controls the whole derivative at
the given point. The product norm costs a factor of two. -/
theorem third_bound (hD : 0 < D) (hd : 0 < d) (hA : C^2 / 3 ≤ A) (hcut : 4*A ≤ d)
    (ha : a ∈ Compactness.box R) (h : StripGevrey.Third α D C d R V) :
    ‖fderiv ℝ V a‖ ≤ D ^ (-α/2) / 2 := by
  let L := fderiv ℝ V a
  let B := D ^ (-α/2) / 4
  have h₀ := Real.rpow_nonneg hD.le (-α/2)
  have he (j : Fin 2) : ‖L (Module.Basis.finTwoProd ℝ j)‖ ≤ B := by
    have hm := (Kernel.norm_le_radius _).trans (h.bound [j] _ ha)
    simp only [MixedDeriv.jet_cons,MixedDeriv.jet_nil,List.length_cons,List.length_nil,
      Compactness.fieldBounds,Nat.zero_add,Nat.one_add,Nat.factorial_one,Nat.cast_one,
      one_pow,mul_one,pow_one] at hm
    rw [show Nat.succ 1 = 2 from rfl] at hm
    refine hm.trans ?_
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hd).mpr
    unfold B
    linarith only [mul_le_mul_of_nonneg_right hA h₀,mul_le_mul_of_nonneg_right hcut h₀]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hv : L v = v.1 • L (Module.Basis.finTwoProd ℝ 0) +
      v.2 • L (Module.Basis.finTwoProd ℝ 1) := by
    rw [← map_smul L,← map_smul L,← map_add]
    congr 1
    ext <;> simp
  change ‖L v‖ ≤ _
  rw [hv]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul]
  exact (add_le_add (mul_le_mul (norm_fst_le v) (he 0) (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul (norm_snd_le v) (he 1) (norm_nonneg _) (norm_nonneg _))).trans_eq
      (by unfold B; ring)

/-- Partition the tolerance between the two terms of the differentiated
identity, then convert to the four entries used by the matrix projection. -/
theorem box_of_rotated {M₁ M₂ X Y : Mat} {e : Point} {r : ℝ}
    (he : dot e e = 1)
    (h : M₁ - M₂ = (rotation e).comp ((X+Y).comp (transpose e)))
    (hx : ‖X‖ ≤ r/2) (hy : ‖Y‖ ≤ r/2) (hr : 2*r ≤ R) :
    FirstStretch.Box (M₁ - M₂) R := by
  apply ComparisonData.box_of_entries
  intro i j
  have hi : StripMatrix.entry (M₁ - M₂) i j =
      StripMatrix.entry M₁ i j - StripMatrix.entry M₂ i j := by
    unfold StripMatrix.entry
    split <;> rfl
  rw [← hi,h]
  exact (entry_bound he _ i j).trans ((mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans ((add_le_add hx hy).trans_eq (by ring : r/2+r/2 = r)))
    (by norm_num : (0:ℝ) ≤ 2)).trans hr)

end Gsqg.Plane.Recovery.Offset

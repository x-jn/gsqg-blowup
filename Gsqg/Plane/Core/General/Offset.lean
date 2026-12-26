module

public import Gsqg.Plane.Core.General.Offset.Ratio
public import Gsqg.Plane.RealStrip.Offset

/-!
# Selection of the relative wave position

The source is an arbitrary continuous family of sufficiently small
forces on the physical slab. The chosen paths take values in the
compact offset factor and solve the affine equation at every time,
including the endpoints in the one-sided sense.
-/

@[expose] public section
noncomputable section

namespace Gsqg.Plane.Core.General.Offset

set_option maxRecDepth 4500
set_option maxHeartbeats 600000

/-!
## Scalar variation of constants at either endpoint

The bound requires only an ordered comparison of the homogeneous
solutions on the segment between the prescribed endpoint and the
observation time. Differentiation is within the closed physical slab.
-/

section Scalar

open Set MeasureTheory

variable {T b t D m : ℝ} {r v : ℝ → ℝ}

def solve (b : ℝ) (r v : ℝ → ℝ) (t : ℝ) : ℝ :=
  r t * ∫ u in b..t, v u / r u

@[simp] theorem solve_at (b : ℝ) (r v : ℝ → ℝ) : solve b r v b = 0 := by
  simp [solve]

theorem solve_deriv (hb : b ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (hp : ∀ u ∈ Icc 0 T, 0 < r u) (hr : ContinuousOn r (Icc 0 T))
    (hv : ContinuousOn v (Icc 0 T))
    (hd : HasDerivWithinAt r (D * r t) (Icc 0 T) t) :
    HasDerivWithinAt (solve b r v) (D * solve b r v t + v t) (Icc 0 T) t := by
  have hc := hv.div hr fun u hu => (hp u hu).ne'
  have hi := (hc.mono (uIcc_subset_Icc hb ht)).intervalIntegrable (μ := volume)
  have : Fact (t ∈ Icc 0 T) := ⟨ht⟩
  have h : HasDerivWithinAt (fun w => ∫ u in b..w, v u / r u) (v t / r t) (Icc 0 T) t :=
    intervalIntegral.integral_hasDerivWithinAt_right hi
      (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hc t ht)
  exact (hd.fun_mul h).congr_deriv (by
    unfold solve
    rw [mul_div_cancel₀ _ (hp t ht).ne',mul_assoc])

/-- If the forcing and the homogeneous weight are fixed, the condition
at either endpoint determines the scalar solution. -/
theorem solve_unique (hb : b ∈ Icc 0 T)
    (hp : ∀ u ∈ Icc 0 T, 0 < r u) (hv : ContinuousOn v (Icc 0 T))
    {A z : ℝ → ℝ} (hr : ∀ t ∈ Icc 0 T, HasDerivWithinAt r (A t * r t) (Icc 0 T) t)
    (hz : ∀ t ∈ Icc 0 T, HasDerivWithinAt z (A t * z t + v t) (Icc 0 T) t)
    (h₀ : z b = 0) : EqOn z (solve b r v) (Icc 0 T) := by
  let w := fun u => (z u - solve b r v u)/r u
  have hd (u) (hu : u ∈ Icc 0 T) : HasDerivWithinAt w 0 (Icc 0 T) u := by
    have hs := solve_deriv hb hu hp (fun _ ht => (hr _ ht).continuousWithinAt) hv (hr u hu)
    apply (((hz _ hu).sub hs).fun_div (hr _ hu) (hp _ hu).ne').congr_deriv
    simp only [Pi.sub_apply]
    ring
  intro u hu
  have hc := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0:ℝ)) hd (fun _ _ => (by simp : ‖(0:ℝ)‖ ≤ 0)) hb hu
  rw [zero_mul,norm_le_zero_iff,sub_eq_zero] at hc
  simp only [w,h₀,solve_at,sub_zero,zero_div] at hc
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hc).resolve_right (hp _ hu).ne')

theorem solve_bound (hb : b ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (hp : ∀ u ∈ Icc 0 T, 0 < r u) (hD : 0 ≤ D) (hm : 0 ≤ m)
    (hr : ∀ u ∈ uIcc b t, r t ≤ D * r u)
    (hv : ∀ u ∈ Icc 0 T, |v u| ≤ m) :
    |solve b r v t| ≤ D * m * T := by
  rw [solve, ← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
  have hspan : |t - b| ≤ T := abs_le.mpr ⟨by linarith [ht.1,hb.2],by linarith [ht.2,hb.1]⟩
  refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const ?_)
    (mul_le_mul_of_nonneg_left hspan (mul_nonneg hD hm))
  intro u hu
  have hu' := uIoc_subset_uIcc hu
  have hui := uIcc_subset_Icc hb ht hu'
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (hp t ht),abs_div,abs_of_pos (hp u hui),
    ← mul_div_assoc,div_le_iff₀ (hp u hui)]
  exact (mul_le_mul (hr u hu') (hv u hui) (abs_nonneg _)
    (mul_nonneg hD (hp u hui).le)).trans_eq (by ring)

section Family

variable {X : Type*} [TopologicalSpace X] {r v : X → ℝ → ℝ}

/-- The endpoint is fixed. No uniform lower bound away from zero on the
fundamental solution, or compactness of the parameter, is needed. -/
theorem solve_joint (hb : b ∈ Icc 0 T)
    (hp : ∀ x t, t ∈ Icc 0 T → 0 < r x t)
    (hr : Continuous fun z : X × Icc 0 T => r z.1 z.2)
    (hv : Continuous fun z : X × Icc 0 T => v z.1 z.2) :
    Continuous fun z : X × Icc 0 T => solve b (r z.1) (v z.1) z.2 := by
  have hT := hb.1.trans hb.2
  let u := fun x t => v x (projIcc 0 T hT t) / r x (projIcc 0 T hT t)
  have hc : Continuous u.uncurry :=
    (hv.div hr fun z => (hp _ _ z.2.property).ne').comp
      (continuous_fst.prodMk ((continuous_projIcc (h := hT)).comp continuous_snd))
  have hi := intervalIntegral.continuous_parametric_primitive_of_continuous
    (μ := volume) (a₀ := b) hc
  refine (hr.mul (hi.comp (continuous_fst.prodMk continuous_snd.subtypeVal))).congr ?_
  intro z
  change r z.1 z.2 * (∫ t in b..z.2.val, u z.1 t) = _
  unfold solve
  refine congrArg (r z.1 z.2 * ·) (intervalIntegral.integral_congr ?_)
  intro t ht
  have h := uIcc_subset_Icc hb z.2.property ht
  simp [u,projIcc_of_mem hT h]

end Family

end Scalar

/-!
## Two-ended choice of a relative wave position

We rotate a forced equation to the axes of the predicted physical
frame. Its triangular part has a terminal condition on the first
coordinate and an initial condition on the second. The rotation back
gives the old moving-frame drift, the added strip matrix and the force.
-/

section Equation

open Set MovingFrame
open EarlyStretch (update)

variable {T t : ℝ} {M N U : ℝ → Mat} (F : Frame T M) (G : Frame T N)
    (f : ℝ → Point)

def firstWeight (t : ℝ) := F.g t * G.g t
def secondWeight (t : ℝ) := F.g t / G.g t

def rotated (t : ℝ) := transpose (G.e t) (F.O t (f t))
def second := solve 0 (secondWeight F G) fun t => (rotated F G f t).2
def drive (t : ℝ) := shear (N t) (G.e t) * second F G f t + (rotated F G f t).1
def first := solve T (firstWeight F G) (drive F G f)
def coordinates (t : ℝ) : Point := (first F G f t,second F G f t)
def path (t : ℝ) : Point := transpose (F.e t) (G.O t (coordinates F G f t))

theorem ends : (coordinates F G f T).1 = 0 ∧ (coordinates F G f 0).2 = 0 := by
  simp [coordinates,first,second]

theorem first_pos (ht : t ∈ Icc 0 T) : 0 < firstWeight F G t :=
  mul_pos (F.positive t ht) (G.positive t ht)

theorem second_pos (ht : t ∈ Icc 0 T) : 0 < secondWeight F G t :=
  div_pos (F.positive t ht) (G.positive t ht)

theorem firstWeight_deriv (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (firstWeight F G)
      ((chi (M t) (F.e t) + chi (N t) (G.e t))*firstWeight F G t) (Icc 0 T) t := by
  apply ((F.dg _ ht).fun_mul (G.dg _ ht)).congr_deriv
  unfold firstWeight
  ring

theorem secondWeight_deriv (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (secondWeight F G)
      ((chi (M t) (F.e t) - chi (N t) (G.e t))*secondWeight F G t) (Icc 0 T) t := by
  have hp := (G.positive _ ht).ne'
  apply ((F.dg _ ht).fun_div (G.dg _ ht) hp).congr_deriv
  unfold secondWeight
  field_simp

private theorem second_deriv (hc : ContinuousOn (rotated F G f) (Icc 0 T))
    (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (second F G f)
      ((chi (M t) (F.e t) - chi (N t) (G.e t)) * second F G f t +
        (rotated F G f t).2) (Icc 0 T) t :=
  solve_deriv (left_mem_Icc.mpr (ht.1.trans ht.2)) ht
    (fun _ hu => second_pos F G hu)
    (fun _ hu => (secondWeight_deriv F G hu).continuousWithinAt)
    hc.snd (secondWeight_deriv F G ht)

private theorem first_deriv (hc : ContinuousOn (rotated F G f) (Icc 0 T))
    (hs : ContinuousOn (FirstStretch.b₀ N G) (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (first F G f)
      ((chi (M t) (F.e t) + chi (N t) (G.e t)) * first F G f t + drive F G f t)
      (Icc 0 T) t := by
  have hy : ContinuousOn (second F G f) (Icc 0 T) :=
    fun _ hu => (second_deriv F G f hc hu).continuousWithinAt
  have hd : ContinuousOn (drive F G f) (Icc 0 T) := (hs.mul hy).add hc.fst
  exact solve_deriv (right_mem_Icc.mpr (ht.1.trans ht.2)) ht
    (fun _ hu => first_pos F G hu)
    (fun _ hu => (firstWeight_deriv F G hu).continuousWithinAt) hd (firstWeight_deriv F G ht)

/-- The two boundary conditions give uniqueness by solving the lower
equation before the upper one. -/
theorem unique (hT : 0 ≤ T) (hc : ContinuousOn (rotated F G f) (Icc 0 T))
    (hs : ContinuousOn (FirstStretch.b₀ N G) (Icc 0 T))
    {x y : ℝ → ℝ} (hx₀ : x T = 0) (hy₀ : y 0 = 0)
    (hy : ∀ t ∈ Icc 0 T, HasDerivWithinAt y
      ((chi (M t) (F.e t) - chi (N t) (G.e t)) * y t +
        (rotated F G f t).2) (Icc 0 T) t)
    (hx : ∀ t ∈ Icc 0 T, HasDerivWithinAt x
      ((chi (M t) (F.e t) + chi (N t) (G.e t)) * x t +
        (shear (N t) (G.e t) * y t + (rotated F G f t).1)) (Icc 0 T) t) :
    EqOn (fun t => (x t,y t)) (coordinates F G f) (Icc 0 T) := by
  have h₂ : EqOn y (second F G f) (Icc 0 T) :=
    solve_unique (left_mem_Icc.mpr hT) (fun _ ht => second_pos F G ht) hc.snd
      (A := fun t => chi (M t) (F.e t) - chi (N t) (G.e t))
      (fun _ ht => secondWeight_deriv F G ht) hy hy₀
  have hc₂ : ContinuousOn (second F G f) (Icc 0 T) :=
    fun _ hu => (second_deriv F G f hc hu).continuousWithinAt
  have h₁ : EqOn x (first F G f) (Icc 0 T) := by
    refine solve_unique (right_mem_Icc.mpr hT) (fun _ ht => first_pos F G ht)
      (v := drive F G f) ((hs.mul hc₂).add hc.fst)
      (A := fun t => chi (M t) (F.e t) + chi (N t) (G.e t))
      (fun _ ht => firstWeight_deriv F G ht) ?_ hx₀
    intro t ht
    exact (hx _ ht).congr_deriv (by unfold drive; rw [h₂ ht])
  exact fun _ ht => Prod.ext (h₁ ht) (h₂ ht)

theorem path_zero : path F G 0 = 0 := by
  funext t
  have hz : coordinates F G 0 t = 0 := by
    ext <;> simp [coordinates,first,drive,second,solve,rotated]
  rw [path,hz,map_zero,map_zero,Pi.zero_apply]

private theorem physical_action (ht : t ∈ Icc 0 T) (a : ℝ) (x v : Point) :
    omega (N t) (G.e t) • G.O t (J x) +
      G.O t ((a + chi (N t) (G.e t)) * x.1 +
        (shear (N t) (G.e t)*x.2 + (transpose (G.e t) v).1),
        (a - chi (N t) (G.e t)) * x.2 + (transpose (G.e t) v).2) =
      N t (G.O t x) + a • G.O t x + v := by
  have hi : Function.LeftInverse (rotation (G.e t)) (transpose (G.e t)) :=
    rotation_transpose (G.unit t ht)
  apply hi.injective
  unfold Frame.O
  rw [map_add,map_smul,transpose_rotation (G.unit _ ht),transpose_rotation (G.unit _ ht),
    map_add,map_add,map_smul,transpose_rotation (G.unit _ ht),conjugation (G.trace _ ht)]
  ext <;> simp only [J_apply,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul] <;> ring

private theorem physical_deriv (hc : ContinuousOn (rotated F G f) (Icc 0 T))
    (hs : ContinuousOn (FirstStretch.b₀ N G) (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    let w := fun u => G.O u (coordinates F G f u)
    HasDerivWithinAt w
      (N t (w t) + chi (M t) (F.e t) • w t + F.O t (f t)) (Icc 0 T) t := by
  intro w
  have hd := (first_deriv F G f hc hs ht).prodMk (second_deriv F G f hc ht)
  exact ((G.dO ht).clm_apply hd).congr_deriv
    (physical_action G ht (chi (M t) (F.e t)) (coordinates F G f t) (F.O t (f t)))

/-- The transformed velocity, expressed through the two physical
matrices. This form also bounds the speed without dividing by ν. -/
def velocity (t : ℝ) (x : Point) : Point :=
  omega (M t) (F.e t) • -(J x) +
    transpose (F.e t) (N t (F.O t x) + chi (M t) (F.e t) • F.O t x + F.O t (f t))

theorem path_deriv (hc : ContinuousOn (rotated F G f) (Icc 0 T))
    (hs : ContinuousOn (FirstStretch.b₀ N G) (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (path F G f)
      (velocity (N := N) F f t (path F G f t)) (Icc 0 T) t := by
  have hd := transpose.hasFDerivAt.comp_hasDerivWithinAt t (F.de _ ht)
  apply (hd.clm_apply (physical_deriv F G f hc hs ht)).congr_deriv
  unfold velocity path
  have smul_apply (c : ℝ) (B : Mat) (x : Point) : (c • B) x = c • B x := rfl
  simp only [Function.comp_apply,Frame.O,map_smul,smul_apply,
    Stretch.transpose_J,rotation_transpose (F.unit _ ht)]

theorem velocity_eq (ν : ℝ → ℝ) (U : ℝ → Mat) (ht : t ∈ Icc 0 T) (x : Point) :
    velocity (N := update F ν U 0) F f t x =
      F.drift t x + ν t • U t x + f t := by
  unfold velocity Frame.O
  have hz : (0 : ℝ → Mat) t (rotation (F.e t) x) = 0 := rfl
  rw [EarlyStretch.update_action,transpose_rotation (F.unit _ ht),hz,add_zero]
  simp only [map_add,map_smul,
    transpose_rotation (F.unit _ ht),conjugation (F.trace _ ht)]
  ext <;> simp only [Frame.drift,J_apply,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    Prod.fst_neg,Prod.snd_neg,smul_eq_mul] <;> ring

section Parameters

variable {X : Type*} [TopologicalSpace X]
    {M N : X → ℝ → Mat} {F : ∀ x, Frame T (M x)} {G : ∀ x, Frame T (N x)}
    {f : X → ℝ → Point}

theorem rotated_joint (hF : FrameExistence.ContinuousFrame F)
    (hG : FrameExistence.ContinuousFrame G)
    (hf : Continuous fun z : X × Icc 0 T => f z.1 z.2) :
    Continuous fun z : X × Icc 0 T => rotated (F z.1) (G z.1) (f z.1) z.2 :=
  (transpose.continuous.comp hG.e).clm_apply (hF.O.clm_apply hf)

/-- Both endpoint choices are made by integrals with continuous
parameters. In particular one does not choose solutions separately
and then assert continuity of their dependence on the input. -/
theorem path_joint (hT : 0 ≤ T) (hF : FrameExistence.ContinuousFrame F)
    (hG : FrameExistence.ContinuousFrame G)
    (hf : Continuous fun z : X × Icc 0 T => f z.1 z.2) :
    Continuous fun z : X × Icc 0 T => path (F z.1) (G z.1) (f z.1) z.2 := by
  have hc := rotated_joint hF hG hf
  have hy : Continuous fun z : X × Icc 0 T => second (F z.1) (G z.1) (f z.1) z.2 :=
    solve_joint (r := fun x => secondWeight (F x) (G x))
      (v := fun x t => (rotated (F x) (G x) (f x) t).2) (left_mem_Icc.mpr hT)
      (fun x _ ht => second_pos (F x) (G x) ht)
      (hF.g.div hG.g fun z => ((G z.1).positive _ z.2.property).ne') hc.snd
  have hx : Continuous fun z : X × Icc 0 T => first (F z.1) (G z.1) (f z.1) z.2 :=
    solve_joint (r := fun x => firstWeight (F x) (G x))
      (v := fun x => drive (F x) (G x) (f x)) (right_mem_Icc.mpr hT)
      (fun x _ ht => first_pos (F x) (G x) ht) (hF.g.mul hG.g)
      ((hG.shear.mul hy).add hc.fst)
  exact (transpose.continuous.comp hF.e).clm_apply (hG.O.clm_apply (hx.prodMk hy))

theorem path_joint_deriv (hF : FrameExistence.ContinuousFrame F)
    (hG : FrameExistence.ContinuousFrame G)
    (hf : Continuous fun z : X × Icc 0 T => f z.1 z.2) (x : X) (ht : t ∈ Icc 0 T) :
    let z := path (F x) (G x) (f x)
    HasDerivWithinAt z (velocity (N := N x) (F x) (f x) t (z t)) (Icc 0 T) t := by
  have hi : Continuous fun u : Icc 0 T => (x,u) := continuous_const.prodMk continuous_id
  exact path_deriv (F x) (G x) (f x)
    (continuousOn_iff_continuous_domRestrict.mpr ((rotated_joint hF hG hf).comp hi))
    (continuousOn_iff_continuous_domRestrict.mpr (hG.shear.comp hi)) ht

end Parameters

end Equation

/-!
## Polynomial cost of the two-ended offset

All bounds are in the maximum norm on the two real coordinates. Each
passage through a rotation costs a factor of two. The estimates for the
two integrals are applied in opposite time directions.
-/

section Bounds

open Set MovingFrame
open StripTimes (epsilon)

variable {T t Q m l : ℝ} {M N : ℝ → Mat} {F : Frame T M} {G : Frame T N}
    {f : ℝ → Point}

private theorem axes {e : Point} (he : dot e e = 1) (x : Point) :
    ‖rotation e x‖ ≤ 2 * ‖x‖ ∧ ‖transpose e x‖ ≤ 2 * ‖x‖ := by
  have h := mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 2) (FirstStretch.unit_norm he)
  exact ⟨((rotation e).le_opNorm _).trans (mul_le_mul_of_nonneg_right
    ((PredictionRate.axes e).1.trans h) (norm_nonneg _)),
    ((transpose e).le_opNorm _).trans (mul_le_mul_of_nonneg_right
    ((PredictionRate.axes e).2.trans h) (norm_nonneg _))⟩

private theorem turn (F : Frame T M) (G : Frame T N) (ht : t ∈ Icc 0 T) (x : Point) :
    ‖transpose (F.e t) (G.O t x)‖ ≤ 4 * ‖x‖ := by
  exact (axes (F.unit _ ht) _).2.trans ((mul_le_mul_of_nonneg_left
    (axes (G.unit _ ht) x).1 (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

private theorem components (F : Frame T M) (G : Frame T N)
    (hf : ∀ t ∈ Icc 0 T, ‖f t‖ ≤ m) (ht : t ∈ Icc 0 T) :
    |(rotated F G f t).1| ≤ 4*m ∧ |(rotated F G f t).2| ≤ 4*m := by
  have h : ‖rotated F G f t‖ ≤ 4*m := (turn G F ht _).trans
    (mul_le_mul_of_nonneg_left (hf t ht) (by norm_num))
  exact max_le_iff.mp h

namespace Control

variable (h : Control Q F G) (hm : 0 ≤ m) (hf : ∀ t ∈ Icc 0 T, ‖f t‖ ≤ m)
include h hm hf

theorem second_bound (ht : t ∈ Icc 0 T) :
    |second F G f t| ≤ 8*T*m := by
  have hr (u : ℝ) (hu : u ∈ uIcc 0 t) :
      secondWeight F G t ≤ 2 * secondWeight F G u := by
    rw [uIcc_of_le ht.1] at hu
    exact h.forward u t hu.1 hu.2 ht.2
  have hy := solve_bound (left_mem_Icc.mpr (ht.1.trans ht.2)) ht
    (fun _ hu => second_pos F G hu) (by norm_num : (0:ℝ) ≤ 2)
    (by positivity : 0 ≤ 4*m) hr
    (v := fun t => (rotated F G f t).2) (fun _ hu => (components F G hf hu).2)
  exact hy.trans_eq (by ring)

theorem drive_bound {B : ℝ} (ht : t ∈ Icc 0 T) (hN : ‖N t‖ ≤ B) :
    |drive F G f t| ≤ 4*(1+8*B*T)*m := by
  have hB := (norm_nonneg _).trans hN
  have hs := (Stretch.shear_opNorm _ (G.unit _ ht)).trans
    (mul_le_mul_of_nonneg_left hN (by norm_num))
  have hb := mul_le_mul hs (h.second_bound hm hf ht) (abs_nonneg _) (by positivity)
  unfold drive
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact (add_le_add hb (components F G hf ht).1).trans_eq (by ring)

theorem first_bound {B : ℝ} (hN : ∀ u ∈ Icc 0 T, ‖N u‖ ≤ B) (ht : t ∈ Icc 0 T) :
    |first F G f t| ≤ 16*T*(1+8*B*T)*m := by
  have hB := (norm_nonneg _).trans (hN _ ht)
  have hT := ht.1.trans ht.2
  have hr (u : ℝ) (hu : u ∈ uIcc T t) :
      firstWeight F G t ≤ 4 * firstWeight F G u := by
    rw [uIcc_of_ge ht.2] at hu
    exact h.backward t u ht.1 hu.1 hu.2
  have hx := solve_bound (right_mem_Icc.mpr hT) ht
    (fun _ hu => first_pos F G hu) (by norm_num : (0:ℝ) ≤ 4)
    (by positivity : 0 ≤ 4*(1+8*B*T)*m) hr (v := drive F G f)
    (fun _ hu => h.drive_bound hm hf hu (hN _ hu))
  exact hx.trans_eq (by ring)

/-- Time dependence before using the coarse strip budgets. Here one may
take B equal to C times the next height. -/
theorem path_cost {B : ℝ} (hN : ∀ u ∈ Icc 0 T, ‖N u‖ ≤ B) (ht : t ∈ Icc 0 T) :
    ‖path F G f t‖ ≤ 64*T*(1+8*B*T)*m := by
  have hB := (norm_nonneg _).trans (hN _ ht)
  have hT := ht.1.trans ht.2
  have hy := h.second_bound hm hf ht
  have hcoord : ‖coordinates F G f t‖ ≤ 16*T*(1+8*B*T)*m :=
    max_le (h.first_bound hm hf hN ht) (hy.trans (by
      linarith only [mul_nonneg hT hm,show 0 ≤ T^2*B*m by positivity]))
  exact (turn F G ht _).trans ((mul_le_mul_of_nonneg_left hcoord
    (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring))

theorem path_bound (ht : t ∈ Icc 0 T) : ‖path F G f t‖ ≤ 576*Q^6*m := by
  have hQ : 1 ≤ Q := (by norm_num : (1:ℝ) ≤ 16).trans h.large
  have hq := zero_le_one.trans hQ
  have hT := ht.1.trans ht.2
  have h₁ : 1 + 8*Q^4*T ≤ 9*Q^5 := by
    linarith only [one_le_pow₀ hQ (n := 5),
      mul_le_mul_of_nonneg_left h.time (by positivity : 0 ≤ Q^4)]
  refine (h.path_cost hm hf h.new ht).trans ?_
  apply mul_le_mul_of_nonneg_right _ hm
  exact (mul_le_mul (mul_le_mul_of_nonneg_left h.time (by norm_num : (0:ℝ) ≤ 64))
    h₁ (by positivity) (by positivity)).trans_eq (by ring)

end Control

private theorem rate_norm {B : ℝ} {V : Mat} {e : Point} (he : dot e e = 1) (hv : ‖V‖ ≤ B) :
    |chi V e| ≤ 2*B ∧ |omega V e| ≤ 2*B := by
  have he' := FirstStretch.unit_norm he
  have hs := (FirstStretch.dot_matrix V e e)
  have hr := (FirstStretch.dot_matrix V (J e) e)
  rw [FirstStretch.J_norm] at hr
  have hh : 2*‖V‖*‖e‖*‖e‖ ≤ 2*B :=
    (mul_le_of_le_one_right (by positivity) he').trans
      ((mul_le_of_le_one_right (by positivity) he').trans
        (mul_le_mul_of_nonneg_left hv (by norm_num)))
  exact ⟨hs.trans hh,hr.trans hh⟩

/-- The forcing enters without loss after the two rotations cancel. -/
theorem velocity_cost {B : ℝ} (F : Frame T M) (ht : t ∈ Icc 0 T)
    (hM : ‖M t‖ ≤ B) (hN : ‖N t‖ ≤ B) (f : ℝ → Point) (x : Point) :
    ‖velocity (N := N) F f t x‖ ≤ 14*B*‖x‖ + ‖f t‖ := by
  have hB := (norm_nonneg _).trans hM
  have hO : ‖F.O t x‖ ≤ 2*‖x‖ := (axes (F.unit _ ht) x).1
  have hc := rate_norm (F.unit _ ht) hM
  have h₁ : ‖omega (M t) (F.e t) • -J x‖ ≤ 2*B*‖x‖ := by
    rw [norm_smul,Real.norm_eq_abs,norm_neg,FirstStretch.J_norm]
    exact mul_le_mul_of_nonneg_right hc.2 (norm_nonneg _)
  have h₂ : ‖N t (F.O t x)‖ ≤ B * (2*‖x‖) :=
    ((N t).le_opNorm _).trans (mul_le_mul hN hO (norm_nonneg _) hB)
  have h₃ : ‖chi (M t) (F.e t) • F.O t x‖ ≤ 2*B * (2*‖x‖) := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul hc.1 hO (norm_nonneg _) (by positivity)
  have h₄ : transpose (F.e t) (F.O t (f t)) = f t := transpose_rotation (F.unit _ ht) _
  rw [velocity,map_add,h₄,← add_assoc]
  apply (norm_add_le _ _).trans
  refine add_le_add ?_ le_rfl
  apply (norm_add_le _ _).trans
  refine (add_le_add h₁ ((axes (F.unit _ ht) _).2.trans
    (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add h₂ h₃)) (by norm_num)))).trans_eq ?_
  ring

theorem Control.velocity_bound (h : Control Q F G) (hm : 0 ≤ m)
    (hf : ∀ t ∈ Icc 0 T, ‖f t‖ ≤ m) (ht : t ∈ Icc 0 T) :
    ‖velocity (N := N) F f t (path F G f t)‖ ≤ 8065*Q^10*m := by
  have hQ : 1 ≤ Q := (by norm_num : (1:ℝ) ≤ 16).trans h.large
  have h₁ := mul_le_mul_of_nonneg_left (h.path_bound hm hf ht)
    (by positivity : 0 ≤ 14*Q^4)
  have h₂ := le_mul_of_one_le_left hm (one_le_pow₀ hQ (n := 10))
  apply (velocity_cost F ht (h.old _ ht) (h.new _ ht) f _).trans
  linarith only [h₁,h₂,hf _ ht]

private theorem budget {B : ℝ} {n : ℕ} (hQ : 16 ≤ Q)
    (hB : B ≤ 65536) (hn : 4 + n ≤ 100) (he : 0 ≤ m) :
    B*Q^n*((Q⁻¹)^100*m) ≤ m := by
  have hp : 0 < Q := lt_of_lt_of_le (by norm_num) hQ
  have h₁ : B ≤ Q^4 := hB.trans ((by norm_num : (65536:ℝ) = 16^4).le.trans
    (pow_le_pow_left₀ (by norm_num) hQ _))
  have h₂ : B*Q^n ≤ Q^100 := by
    exact (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ Q^n)).trans
      ((pow_add Q 4 n).symm.le.trans (pow_le_pow_right₀ (by linarith) hn))
  rw [← mul_assoc,inv_pow,← div_eq_mul_inv]
  exact mul_le_of_le_one_left he ((div_le_one (by positivity : 0 < Q^100)).mpr h₂)

theorem Control.small (h : Control Q F G) (hl : 0 < l)
    (hf : ∀ t ∈ Icc 0 T, ‖f t‖ ≤ (Q⁻¹)^100 * epsilon l) (ht : t ∈ Icc 0 T) :
    ‖path F G f t‖ ≤ epsilon l ∧
    ‖velocity (N := N) F f t (path F G f t)‖ ≤ Real.sqrt (epsilon l) := by
  have he : 0 ≤ epsilon l := (Real.exp_pos _).le
  have hm : 0 ≤ (Q⁻¹)^100 * epsilon l := by positivity
  have hε : epsilon l ≤ Real.sqrt (epsilon l) := by
    unfold epsilon StripTimes.nextScale
    exact Real.le_sqrt_self_iff.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  exact ⟨(h.path_bound hm hf ht).trans (budget (B := 576) (n := 6) h.large (by norm_num) (by norm_num) he),
    (h.velocity_bound hm hf ht).trans
      ((budget (B := 8065) (n := 10) h.large (by norm_num) (by norm_num) he).trans hε)⟩

end Bounds

section Selection

open Set MovingFrame
open StripTimes (epsilon)
open TimeChange (speed)
open EarlyStretch (update)
open StripSpace (Parameters)

variable {X : Type*} [TopologicalSpace X] {M N U : X → ℝ → Mat}
    {f : X → ℝ → Point} {T Q l : ℝ}

theorem compact {F : ∀ x, Frame T (M x)} {G : ∀ x, Frame T (N x)}
    (hT : 0 ≤ T) (hl : 0 < l)
    (hF : FrameExistence.ContinuousFrame F) (hG : FrameExistence.ContinuousFrame G)
    (hf : Continuous fun z : X × Icc 0 T => f z.1 z.2)
    (hsmall : ∀ x t, t ∈ Icc 0 T → ‖f x t‖ ≤ (Q⁻¹)^100 * epsilon l)
    (hc : ∀ x, Control Q (F x) (G x)) :
    ∃ h : C(X,RealStrip.Offset T l), ∀ x t, t ∈ Icc 0 T →
      let z := Compactness.rep (h x).val
      HasDerivWithinAt z (velocity (N := N x) (F x) (f x) t (z t)) (Icc 0 T) t := by
  let z := fun x => path (F x) (G x) (f x)
  let v := fun x t => velocity (N := N x) (F x) (f x) t (z x t)
  have hd (x : X) (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt (z x) (v x t) (Icc 0 T) t :=
    path_joint_deriv hF hG hf x ht
  let k := (⟨_,path_joint hT hF hG hf⟩ : C(X × Icc 0 T,Point)).curry
  have hb (x : X) :
      (∀ t, ‖k x t‖ ≤ epsilon l) ∧
      ∀ t u, ‖k x t - k x u‖ ≤ Real.sqrt (epsilon l) * |t.val-u.val| := by
    refine ⟨fun t => ((hc x).small hl (hsmall x) t.property).1,?_⟩
    intro t u
    have hv (r) (hr : r ∈ Icc 0 T) : ‖v x r‖ ≤ Real.sqrt (epsilon l) :=
      ((hc x).small hl (hsmall x) hr).2
    exact (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (hd x) hv u.property t.property
  let h : C(X,RealStrip.Offset T l) :=
    ⟨fun x => ⟨k x,hb x⟩,k.continuous.subtype_mk hb⟩
  have he (x) : EqOn (Compactness.rep (h x).val) (z x) (Icc 0 T) :=
    fun _ ht => Compactness.rep_of_mem _ ht
  refine ⟨h,?_⟩
  intro x t ht
  dsimp only
  apply ((hd x t ht).congr_of_mem (fun _ hu => he x hu) ht).congr_deriv
  exact (congrArg (velocity (N := N x) (F x) (f x) t) (he x ht)).symm

variable {p : Plan} {a : Parameters} {n : ℕ} {s : X → ℝ → ℝ} {freq : ℝ}

set_option maxHeartbeats 900000 in
/-- The free offset selected at one ordinary stage. The predicted
matrix is evaluated in the supplied frame, and the force is sampled
from the trial independently of the returned path. -/
theorem select (hr : p.Ready a)
    (hs : Scale a.α p.τ p.c₀ p.β p.cA p.CA p.lo p.hi p.c p.C (Scales.L p.b n))
    (F : ∀ x, Frame p.T (M x))
    (hM : Continuous fun z : X × p.I => M z.1 z.2.val)
    (hU : Continuous fun z : X × p.I => U z.1 z.2.val)
    (hf : Continuous fun z : X × p.I => f z.1 z.2.val)
    (hsmall : ∀ x t, t ∈ p.I →
      ‖f x t‖ ≤ (Scales.Q p.b (n+1))⁻¹ ^ 100 * epsilon (Scales.L p.b n))
    (hfreq : freq ∈ Icc p.lo p.hi)
    (old : ∀ x, LaterStretch.Member p.c p.C p.τ (Scales.L p.b n) (Scales.H p.b n)
      (Scales.p p.b n) (F x) (s x))
    (d : ∀ x, Matrix.Strip p.T (Scales.Q p.b (n+1)) (Scales.L p.b (n+1))
      (FirstScale.duration p.c₀ freq (Scales.L p.b (n+1))) p.β p.cA p.CA freq p.τ
      (speed a.α (Scales.H p.b (n+1)) p.T (F x).g) (U x)) :
    ∃ h : C(X,RealStrip.Offset p.T (Scales.L p.b n)), ∀ x t, t ∈ p.I →
      let z := Compactness.rep (h x).val
      HasDerivWithinAt z ((F x).drift t (z t) +
        speed a.α (Scales.H p.b (n+1)) p.T (F x).g t • U x t (z t) + f x t) p.I t := by
  let ν := fun x => speed a.α (Scales.H p.b (n+1)) p.T (F x).g
  let N := fun x => update (F x) (ν x) (U x) 0
  choose G hG using fun x => control hr hs hfreq (old x) (d x)
  have hN : Continuous fun z : X × p.I => N z.1 z.2.val :=
    (Matrix.joint_prediction a.α (Scales.H p.b (n+1)) hr.time.le hM F hU).add
      (continuous_const (y := (0:Mat)))
  obtain ⟨h,hd⟩ := compact hr.time.le (Scales.L_pos hr.widths.base n)
    (FrameExistence.frame_continuous hr.time.le hM F)
    (FrameExistence.frame_continuous hr.time.le hN G) hf hsmall hG
  exact ⟨h,fun x t ht => (hd x t ht).congr_deriv
    (velocity_eq (F x) (f x) (ν x) (U x) ht _)⟩

end Selection

end Gsqg.Plane.Core.General.Offset

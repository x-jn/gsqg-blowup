module

public import Gsqg.EarlyCommutation
public import Gsqg.FirstSmoothLocal
public import Gsqg.FirstSmoothReverse
public import Mathlib.Analysis.ODE.Gronwall

@[expose] public section

/-!
# Propagation of smoothness for the first strip

In Step 5 of (st:S1), after cutting off the exterior velocity it is
enough to know that the self-interaction kernel belongs to L¹. Compare
the first derivatives of the given solution along two characteristics.
A weighted iteration bounds their difference without initially assuming
the existence of second derivatives. This permits a uniform local time
for further upgrades, independent of higher derivatives.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal

namespace Gsqg.FirstSmooth
open EarlyKernel EarlyTensor EarlyHigher EarlyUnique EarlySmooth EarlyCommutation
open EarlyTransport (read read_at)
open Transport (Trajectory)

variable {S K L B M A D R E : ℝ} {k : Time S → Point → Point} {V ext : Domain S → Point}
    {w : Domain S → ℝ} {X Y : ℝ → Point}

private theorem trajectories (hV : BddJet 1 B V)
    (hX : Trajectory S (read V) X) (hY : Trajectory S (read V) Y)
    (t r : Time S) (htr : t.val ≤ r.val) :
    ‖X r - Y r‖ ≤ Real.exp (B*S) * ‖X t - Y t‖ := by
  have hB := (norm_nonneg _).trans (hV.bound (t,0))
  have hc : Icc t.val S ⊆ Icc 0 S := Icc_subset_Icc t.property.1 le_rfl
  have hv (s : ℝ) : LipschitzWith B.toNNReal (read V s) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal B hB]
    by_cases hs : s ∈ Icc 0 S
    · rw [read_at V ⟨s,hs⟩,read_at V ⟨s,hs⟩]
      exact hV.succ_lip _ x y
    · simp only [EarlyTransport.read,dite_eq_right hs,sub_self,norm_zero]
      exact mul_nonneg hB (norm_nonneg _)
  have hd {Z : ℝ → Point} (h : Trajectory S (read V) Z) (s : ℝ) (hs : s ∈ Ico t.val S) :
      HasDerivWithinAt Z (read V s (Z s)) (Ici s) s :=
    (h s (hc (Ico_subset_Icc_self hs))).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc
        (t.property.1.trans hs.1) le_rfl))
  have h := dist_le_of_trajectories_ODE hv ((HasDerivWithinAt.continuousOn hX).mono hc)
    (hd hX) ((HasDerivWithinAt.continuousOn hY).mono hc) (hd hY) le_rfl r ⟨htr,r.property.2⟩
  rw [dist_eq_norm,dist_eq_norm,Real.coe_toNNReal B hB,mul_comm ‖X t - Y t‖] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ((sub_le_self _ t.property.1).trans r.property.2) hB))
    (norm_nonneg _))

set_option maxHeartbeats 600000 in
private theorem half {F : ℝ → ℝ} (t : Time S)
    (hD : 0 ≤ D) (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 0 ≤ R) (ht : ‖F S‖ ≤ A)
    (hf : ∀ r : Time S, t.val ≤ r.val → ∃ v : ℝ, HasDerivWithinAt F v (Icc 0 S) r ∧
      ‖v‖ ≤ R * (D * weight S R r) + B) :
    ‖F t‖ ≤ (D/2 + (A + S*B)) * weight S R t := by
  let J : EarlyExistence.Slab S t (S - t) :=
    ⟨t.property.1, sub_nonneg.mpr t.property.2, by linarith⟩
  let G := fun r => F (t.val + r)
  have hg : ‖G (S-t)‖ ≤ A := by simpa [G] using ht
  have hd : ∀ s ∈ Icc 0 (S-t.val), ∃ v : ℝ, HasDerivWithinAt G v (Icc 0 (S-t.val)) s ∧
      ‖v‖ ≤ R * (D * weight (S-t.val) R s) + B := by
    intro s hs
    let u := J.time ⟨s,hs⟩
    obtain ⟨v,hv,hb⟩ := hf u (le_add_of_nonneg_right hs.1)
    refine ⟨v,?_,?_⟩
    · have hc : HasDerivWithinAt (fun z => t.val+z) 1 (Icc 0 (S-t.val)) s :=
        (hasDerivWithinAt_id s _).const_add _
      have hm : MapsTo (fun z => t.val+z) (Icc 0 (S-t.val)) (Icc 0 S) :=
        fun z hz => (J.time ⟨z,hz⟩).property
      change HasDerivWithinAt F v (Icc 0 S) (t.val+s) at hv
      simpa only [mul_one] using! hv.comp s hc hm
    · rw [show weight (S-t.val) R s = weight S R u by
        change Real.exp (2*R*(S-t.val-s)) = Real.exp (2*R*(S-(t.val+s)))
        rw [sub_sub]]
      exact hb
  have h := halve hD hA hB hr hg hd ⟨0,left_mem_Icc.mpr J.length⟩
  simp only [G, add_zero, weight, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (sub_le_self _ t.property.1) hB))) (Real.exp_pos _).le)

private theorem conv_diff (hk : GoodKernel M k) (hw : BddJet 1 K w)
    (t : Time S) (x y : Point)
    (hd : ∀ z, ‖Dx w (t,x-z) - Dx w (t,y-z)‖ ≤ D) :
    ‖Dx (conv scalar k w) (t,x) - Dx (conv scalar k w) (t,y)‖ ≤ M * D := by
  rw [conv_Dx scalar hk hw.lower]
  let H := scalar.precompR Point
  let f := fun a z => H (k t z) (Dx w (t,a-z))
  have hi (a : Point) : Integrable (f a) :=
    conv_integrable H (hk.integrable t) hw.deriv.cont hw.deriv.bound (t,a)
  change ‖(∫ z, f x z) - (∫ z, f y z)‖ ≤ M * D
  rw [← integral_sub (hi x) (hi y)]
  have hH := (scalar.norm_precompR_le Point).trans scalar_norm
  have hle (z : Point) : ‖f x z - f y z‖ ≤ ‖k t z‖ * D := by
    unfold f
    rw [← map_sub]
    exact (H.le_opNorm₂ _ _).trans
      (mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) hH) (hd z) (norm_nonneg _) (norm_nonneg _))
  have h := norm_integral_le_of_norm_le ((hk.integrable t).norm.mul_const D)
    (Eventually.of_forall hle)
  rw [integral_mul_const] at h
  exact h.trans (mul_le_mul_of_nonneg_right (hk.bound t) ((norm_nonneg _).trans (hd 0)))

private theorem vel_diff (hk : GoodKernel M k) (hw : BddJet 1 K w)
    (he : BddJet 2 A ext) (t : Time S) (x y : Point)
    (hd : ∀ z, ‖Dx w (t,x-z) - Dx w (t,y-z)‖ ≤ D) :
    ‖Dx (velocity k ext w) (t,x) - Dx (velocity k ext w) (t,y)‖ ≤ M * D + A * ‖x-y‖ := by
  have h (a : Point) : Dx (velocity k ext w) (t,a) =
      Dx (conv scalar k w) (t,a) + Dx ext (t,a) :=
    (((scalar_bddJet hk hw.lower).has t a).add (he.has t a)).fderiv
  rw [h, h, add_sub_add_comm]
  exact (norm_add_le _ _).trans
    (add_le_add (conv_diff hk hw t x y hd) (he.deriv.succ_lip t x y))

private theorem gradient_along (hw : BddJet 1 K w) (hV : BddJet 1 B V)
    (hp : ∀ t : Time S, ∀ x, HasDerivWithinAt (fun r => read w r x)
      (-(Dx w (t,x) (V (t,x)))) (Icc 0 S) t)
    (hX : Trajectory S (read V) X) (e : Point) (t : Time S) :
    HasDerivWithinAt (fun r => read (direction e w) r (X r))
      (-(Dx w (t,X t) (Dx V (t,X t) e))) (Icc 0 S) t := by
  have hl : Law 0 V w (fun _ => 0) := by
    intro r _ x
    simpa only [zero_sub] using hp r x
  have hz : BddJet 1 0 (fun _ : Domain S => (0 : ℝ)) := by
    simp [BddJet,BoundJet,Dx,show Dx (fun _ : Domain S => (0 : ℝ)) = fun _ => 0 from funext (fun p => by simp [Dx]),continuous_const]
  have hr : Regular B V := ⟨hV.cont,hV.has,hV.deriv.cont,hV.deriv.bound⟩
  have h := hl.raise le_rfl hw hz hr e X hX t t.property.1
  simpa [EarlyCommutation.comm, Dx] using h

private theorem comm_difference (hk : GoodKernel M k) (hw : BddJet 1 K w)
    (he : BddJet 2 A ext) (hV : BddJet 1 B (velocity k ext w))
    (t : Time S) (x y e : Point)
    (hd : ∀ z, ‖Dx w (t,x-z) - Dx w (t,y-z)‖ ≤ D) :
    ‖-(Dx w (t,x) (Dx (velocity k ext w) (t,x) e)) -
      -(Dx w (t,y) (Dx (velocity k ext w) (t,y) e))‖ ≤
      ((B+K*M)*D + K*A*‖x-y‖)*‖e‖ := by
  let V := velocity k ext w
  have heq : ‖Dx w (t,x) - Dx w (t,y)‖ ≤ D := by simpa only [sub_zero] using hd 0
  have hD := (norm_nonneg _).trans heq
  have hK := (norm_nonneg _).trans (hw.bound (t,x))
  rw [neg_sub_neg, norm_sub_rev]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Dx w (t,y) (Dx V (t,x) e)) _).trans ?_
  have h₁ : ‖Dx w (t,x) (Dx V (t,x) e) - Dx w (t,y) (Dx V (t,x) e)‖ ≤
      D * (B*‖e‖) :=
    ((Dx w (t,x) - Dx w (t,y)).le_opNorm _).trans
      (mul_le_mul heq (((Dx V (t,x)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hV.deriv.bound _) (norm_nonneg _))) (norm_nonneg _) hD)
  have h₂ : ‖Dx w (t,y) (Dx V (t,x) e) - Dx w (t,y) (Dx V (t,y) e)‖ ≤
      K*((M*D+A*‖x-y‖)*‖e‖) := by
    rw [← map_sub]
    exact ((Dx w (t,y)).le_opNorm _).trans
      (mul_le_mul (hw.deriv.bound _) (((Dx V (t,x) - Dx V (t,y)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (vel_diff hk hw he t x y hd) (norm_nonneg _)))
        (norm_nonneg _) hK)
  exact (add_le_add h₁ h₂).trans (le_of_eq (by ring))


private def Osc (w : Domain S → ℝ) (R L D : ℝ) :=
  ∀ (t : Time S) (x y : Point),
    ‖Dx w (t,x) - Dx w (t,y)‖ ≤ (L*‖x-y‖ + D) * weight S R t

private theorem Osc.shifted (h : Osc w R L D) (hd : 0 ≤ D) (hl : 0 ≤ L)
    (hE : 1 ≤ E) (t : Time S) (x y : Point) {d : ℝ} (hxy : ‖x-y‖ ≤ E*d) (z : Point) :
    ‖Dx w (t,x-z) - Dx w (t,y-z)‖ ≤ E * ((L*d+D)*weight S R t) := by
  refine (h t (x-z) (y-z)).trans ?_
  rw [sub_sub_sub_cancel_right, ← mul_assoc E, mul_add E, mul_left_comm E L]
  exact mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left hxy hl) (le_mul_of_one_le_left hd hE))
    (Real.exp_pos _).le

set_option maxHeartbeats 500000 in
private theorem improve {F : ℝ} (hS : 0 ≤ S)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hF : 0 ≤ F)
    (hk : GoodKernel M k) (hw : BddJet 1 K w)
    (he : BddJet 2 A ext) (hp : PDE k ext w)
    (hV : BddJet 1 B (velocity k ext w))
    (ht : ∀ x y, ‖Dx w (⟨S,right_mem_Icc.mpr hS⟩,x) -
      Dx w (⟨S,right_mem_Icc.mpr hS⟩,y)‖ ≤ F*‖x-y‖)
    (heq : E = Real.exp (B*S)) (hE : 1 ≤ E)
    (hr : R = (B+K*M)*E) (hR : 0 ≤ R)
    (hl : L = 2*(F*E+S*(K*A*E))) (hL : 0 ≤ L)
    (hD : 0 ≤ D) (h : Osc w R L D) :
    Osc w R L (D/2) := by
  intro t x y
  obtain ⟨X,hX,rfl⟩ := characteristic hV t x
  obtain ⟨Y,hY,rfl⟩ := characteristic hV t y
  let d := ‖X t-Y t‖
  have hd : 0 ≤ d := norm_nonneg _
  have hE' : 0 ≤ E := zero_le_one.trans hE
  have hxy (r : Time S) (htr : t.val ≤ r.val) : ‖X r-Y r‖ ≤ E*d := by
    rw [heq]
    exact trajectories hV hX hY t r htr
  have hwg : 0 ≤ weight S R t := (Real.exp_pos _).le
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (add_nonneg (mul_nonneg hL hd) (by positivity)) hwg)
  intro e
  let U := fun r => read (direction e w) r (X r) - read (direction e w) r (Y r)
  let s : Time S := ⟨S,right_mem_Icc.mpr hS⟩
  have hu : ‖U S‖ ≤ F * (E*d) * ‖e‖ := by
    unfold U
    rw [read_at _ s,read_at _ s]
    exact ((Dx w (s,X s)-Dx w (s,Y s)).le_opNorm e).trans
      (mul_le_mul_of_nonneg_right ((ht _ _).trans
        (mul_le_mul_of_nonneg_left (hxy s t.property.2) hF)) (norm_nonneg _))

  have hv : ∀ r : Time S, t.val ≤ r.val → ∃ v : ℝ, HasDerivWithinAt U v (Icc 0 S) r ∧
      ‖v‖ ≤ R * (((L*d+D)*‖e‖)*weight S R r) + K*A*(E*d)*‖e‖ := by
    intro r htr
    refine ⟨_, (gradient_along hw hV hp hX e r).sub (gradient_along hw hV hp hY e r), ?_⟩
    have hh := h.shifted hD hL hE r _ _ (hxy r htr)
    refine (comm_difference hk hw he hV r _ _ e hh).trans ?_
    refine (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hxy r htr) (mul_nonneg hK hA)))
      (norm_nonneg e)).trans ?_
    exact le_of_eq (by rw [hr]; ring)
  have hz := half t (by positivity) (by positivity) (by positivity) hR hu hv
  unfold U at hz
  rw [read_at _ t, read_at _ t] at hz
  refine hz.trans (le_of_eq ?_)
  change _ = ((L*d+D/2)*weight S R t)*‖e‖
  rw [hl]
  ring

/-- Global Lipschitz control of the first spatial derivative. Both the
sharp term in the velocity difference and the commuted transport term
only require the first derivatives of w. The additive error in Osc is
halved at each step and tends to zero. -/
theorem lipschitz (hS : 0 ≤ S) (hk : GoodKernel M k) (hw : BddJet 1 K w)
    (he : BddJet 2 A ext) (hp : PDE k ext w) {F : ℝ}
    (hf : BddJet 2 F (fun p : Domain S => w (⟨S,right_mem_Icc.mpr hS⟩,p.2))) :
    ∃ C, LipJet 1 C w := by
  let s : Time S := ⟨S,right_mem_Icc.mpr hS⟩
  have hK := (norm_nonneg _).trans (hw.bound (s,0))
  have hA := (norm_nonneg _).trans (he.bound (s,0))
  have hF := (norm_nonneg _).trans (hf.bound (s,0))
  have hM := (integral_nonneg fun y => norm_nonneg _).trans (hk.bound s)
  let B := M*K+A
  have hB : 0 ≤ B := by unfold B; positivity
  have hV : BddJet 1 B (velocity k ext w) :=
    velocity_bounded hk (forget_lip he.lower) hw
  let E := Real.exp (B*S)
  have hE : 1 ≤ E := Real.one_le_exp (mul_nonneg hB hS)
  let R := (B+K*M)*E
  have hR : 0 ≤ R := by unfold R; positivity
  let L := 2*(F*E+S*(K*A*E))
  have hL : 0 ≤ L := by unfold L; positivity
  let D := fun n : ℕ => (1/2:ℝ)^n * (K+K)
  have hi (n : ℕ) : Osc w R L (D n) := by
    induction n with
    | zero =>
      intro t x y
      have hd : 0 ≤ D 0 := by unfold D; positivity
      refine (norm_sub_le _ _).trans ((add_le_add (hw.deriv.bound _) (hw.deriv.bound _)).trans ?_)
      refine le_trans ?_ (le_mul_of_one_le_right
        (add_nonneg (mul_nonneg hL (norm_nonneg _)) hd) (weight_ge hR t))
      simp only [D,pow_zero,one_mul]
      exact le_add_of_nonneg_left (mul_nonneg hL (norm_nonneg _))
    | succ n ih =>
      have ht (x y : Point) : ‖Dx w (s,x) - Dx w (s,y)‖ ≤ F*‖x-y‖ := hf.deriv.succ_lip s x y
      have hd : 0 ≤ D n := by unfold D; positivity
      rw [show D (n+1) = D n/2 by unfold D; rw [pow_succ]; ring]
      exact improve hS hK hA hF hk hw he hp hV ht rfl hE rfl hR rfl hL hd ih
  have hlim : Tendsto D atTop (𝓝 0) := by
    simpa only [D,zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const (K+K)
  refine ⟨max K (L*weight S R 0),BoundJet.succ hw.cont
    (fun p => (hw.bound p).trans (le_max_left _ _)) hw.has ?_⟩
  rw [BoundJet]
  refine ⟨hw.deriv.cont,fun p => (hw.deriv.bound p).trans (le_max_left _ _),?_⟩
  intro _ t x y
  have hb := (hlim.const_add (L*‖x-y‖)).mul_const (weight S R t)
  rw [add_zero] at hb
  refine (ge_of_tendsto hb (Eventually.of_forall fun n => hi n t x y)).trans ?_
  rw [mul_right_comm L]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_max_right _ _)) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (sub_le_sub_left t.property.1 S) (by positivity))) hL

/-- All bounded, jointly continuous spatial derivatives are recovered
in the terminal-value convention used by the strip analysis. -/
theorem backward (hS : 0 ≤ S) (hk : GoodKernel M k)
    (hw : BddJet 1 K w) (hp : PDE k ext w)
    (he : ∀ n : ℕ, ∃ A : ℝ, BddJet n A ext)
    (hf : ∀ n : ℕ, ∃ F : ℝ, BddJet n F
      (fun p : Domain S => w (⟨S,right_mem_Icc.mpr hS⟩,p.2))) :
    ∀ n : ℕ, ∃ C, 0 ≤ C ∧ BddJet n C w := by
  obtain ⟨_,ha⟩ := he 2
  obtain ⟨_,hb⟩ := hf 2
  obtain ⟨_,hl⟩ := lipschitz hS hk hw ha hp hb
  exact FirstSmoothLocal.smooth hS hk hl hp he hf

/-- Spatial smoothness in physical time for the first strip. The exterior
field is the field after cutoff and g can be the periodic kernel restricted
to one cell. Only joint C¹ control of the transported scalar is needed,
besides its smooth initial data. -/
theorem smooth {T : ℝ} {g : Point → Point} {ext : Domain T → Point}
    {W : ℝ → Point → ℝ} (hT : 0 ≤ T) (hg : Integrable g)
    (he : ∀ n : ℕ, ∃ A, BddJet n A ext)
    (hw : BddJet 1 K (fun p : Domain T => W p.1 p.2))
    (hf : ∀ n : ℕ, ∃ F, BddJet n F (fun p : Domain T => W 0 p.2))
    (hp : ∀ t : Icc (0:ℝ) T, ∀ x, HasDerivWithinAt (fun r => W r x)
      (-(fderiv ℝ (W t) x (Kernel.convolve g (W t) x + ext (t,x)))) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (W t) := by
  apply FirstSmoothReverse.forward hT hg he hw hf hp
  intro k e w M hk hw' hp' he' hf'
  exact FirstSmoothLocal.smooth_slice (backward hT hk hw' hp' he' hf')

end Gsqg.FirstSmooth

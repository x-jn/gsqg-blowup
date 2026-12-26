module

public import Gsqg.Plane.Moments
public import Gsqg.Plane.SobolevScale
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Fixed and moving centers for the planar equation

The action on Schwartz data is the same translation used by the exterior
moment construction. Fixed translations preserve admissible time intervals.
A material translation also acts on the transport velocity by subtraction
of its value at the center. The latter field is represented by a difference
of convolution kernels.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal

namespace Gsqg.Plane.Spatial.Translation

open MomentCorrection

variable {α S τ s K ε : ℝ} {f q : Data} {θ : ScalarPath} {u : VectorPath} {m : ℕ}

theorem shift_apply (a : E) (f : Data) (x : E) : shift a f x = f (x - a) := rfl

theorem shift_inverse (a : E) (f : Data) : shift (-a) (shift a f) = f := by
  ext x
  simp only [shift_apply, sub_neg_eq_add, add_sub_cancel_right]

theorem shift_inverse' (a : E) (f : Data) : shift a (shift (-a) f) = f := by
  ext x
  simp only [shift_apply, sub_neg_eq_add, sub_add_cancel]

theorem compact (a : E) (hf : Compact f) : Compact (shift a f) :=
  HasCompactSupport.comp_homeomorph hf (Homeomorph.subRight a)

theorem small (a : E) (hf : Small s ε f) : Small s ε (shift a f) := by
  simpa only [one_mul] using small_of_fourier_bound (g := shift a f) one_pos
    (fun ζ => by rw [shift_fourier, one_mul]) hf

theorem gap (a : E) (hf : Gap K f) : Gap K (shift a f) := by
  intro ξ hξ
  apply norm_eq_zero.mp
  unfold fourier
  rw [shift_fourier]
  exact norm_eq_zero.mpr (hf ξ hξ)

/-- Total-degree cancellation is preserved about every new center, even
though the moments here are always taken about the original origin. -/
theorem moments (a : E) (hf : Moments m f) : Moments m (shift a f) := by
  rintro ⟨p, q⟩ hpq
  refine ⟨integral_exists _ _, ?_⟩
  let F (i j : ℕ) (x : E) :=
    (a 0 ^ (p - i) * (p.choose i : ℝ) * (a 1 ^ (q - j) * (q.choose j : ℝ))) *
      (monomial (i, j) x * f x)
  have hi (i j : ℕ) : Integrable (F i j) := (integral_exists _ f).const_mul _
  rw [← integral_add_right_eq_self (fun x => monomial (p, q) x * shift a f x) a]
  calc
    _ = ∫ x, ∑ i ∈ Finset.range (p+1), ∑ j ∈ Finset.range (q+1), F i j x := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [shift_apply, add_sub_cancel_right, monomial, PiLp.add_apply, add_pow (x 0),
        add_pow (x 1), Finset.sum_mul, Finset.mul_sum, F]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = 0 := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
      apply Finset.sum_eq_zero
      intro i h₁
      rw [integral_finsetSum _ (fun j _ => hi i j)]
      apply Finset.sum_eq_zero
      intro j h₂
      have h : i + j ≤ m := Nat.le_trans
        (Nat.add_le_add (Nat.le_of_lt_succ (Finset.mem_range.mp h₁))
          (Nat.le_of_lt_succ (Finset.mem_range.mp h₂))) hpq
      dsimp only [F]
      rw [integral_const_mul, (hf (i,j) h).2, mul_zero]

def vector (a : E) (v : E → E) : E → E := fun x => v (x - a)

theorem vector_inverse (a : E) (v : E → E) : vector (-a) (vector a v) = v := by
  funext x
  simp only [vector, sub_neg_eq_add, add_sub_cancel_right]

theorem vector_inverse' (a : E) (v : E → E) : vector a (vector (-a) v) = v := by
  funext x
  simp only [vector, sub_neg_eq_add, sub_add_cancel]

theorem law (a : E) {v : E → E} (h : Law α f v) : Law α (shift a f) (vector a v) := by
  intro x
  obtain ⟨hi, he⟩ := h (x - a)
  have hform : (fun y => shift a f y • kernel α (x - y)) =
      (fun y => f (y - a) • kernel α (x - a - (y - a))) := by
    funext y
    rw [shift_apply, sub_sub_sub_cancel_right]
  rw [hform]
  refine ⟨hi.comp_sub_right a, ?_⟩
  rw [integral_sub_right_eq_self (fun y => f y • kernel α (x - a - y)) a]
  exact he

theorem derivative (a : E) (f : Data) (x : E) :
    fderiv ℝ (shift a f : E → ℝ) x = fderiv ℝ (f : E → ℝ) (x - a) :=
  fderiv_comp_sub (f := (f : E → ℝ)) a

theorem solves (a : E) (h : Solves α f S θ u) :
    Solves α (shift a f) S (fun t => shift a (θ t)) (fun t => vector a (u t)) := by
  let g : ℝ × E → ℝ × E := fun p => (p.1, p.2 - a)
  have hg : ContDiff ℝ ∞ g := contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)
  have hm : MapsTo g (Icc 0 S ×ˢ univ) (Icc 0 S ×ˢ univ) := fun _ hp => ⟨hp.1, mem_univ _⟩
  refine ⟨h.positive, by rw [h.initial], (shift a).continuous.comp_continuousOn h.decay,
    h.smooth.comp hg.contDiffOn hm, h.velocitySmooth.comp hg.contDiffOn hm,
    fun t ht => law a (h.law t ht), ?_⟩
  intro t ht x
  rw [derivative]
  exact h.transport t ht (x - a)

theorem solves_inverse (a : E) (h : Solves α (shift a f) S θ u) :
    Solves α f S (fun t => shift (-a) (θ t)) (fun t => vector (-a) (u t)) := by
  simpa only [shift_inverse] using solves (-a) h

theorem existsThrough_iff (a : E) : ExistsThrough α (shift a f) S ↔ ExistsThrough α f S := by
  constructor
  · rintro ⟨ψ, v, h⟩
    exact ⟨_, _, solves_inverse a h⟩
  · rintro ⟨ψ, v, h⟩
    exact ⟨_, _, solves a h⟩

theorem lifetime_shift (a : E) (α : ℝ) (f : Data) :
    lifetime α (shift a f) = lifetime α f := by
  simp only [lifetime, existsThrough_iff]

theorem maximal (a : E) (h : Maximal α f θ u) :
    Maximal α (shift a f) (fun t => shift a (θ t)) (fun t => vector a (u t)) := by
  constructor
  · rw [lifetime_shift]
    exact h.positive
  · intro S hS hlt
    rw [lifetime_shift] at hlt
    exact solves a (h.solves S hS hlt)
  · intro S hex
    rw [lifetime_shift]
    exact h.extendible _ ((existsThrough_iff a).mp hex)
  · intro S ψ v hψ
    obtain ⟨hθ, hu⟩ := h.unique _ _ _ (solves_inverse a hψ)
    constructor
    · intro t ht
      simpa only [shift_inverse'] using congrArg (shift a) (hθ ht)
    · intro t ht
      simpa only [vector_inverse'] using congrArg (vector a) (hu ht)

theorem short_iff (a : E) : Short α τ (shift a f) ↔ Short α τ f := by
  unfold Short
  rw [lifetime_shift]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨ψ, v, h⟩
    have hm := maximal (-a) h
    rw [shift_inverse] at hm
    exact ⟨_, _, hm⟩
  · rintro ⟨ψ, v, h⟩
    exact ⟨_, _, maximal a h⟩

/-- A fixed center shared by the background and perturbation. -/
def EvenAt (a : E) (f : Data) : Prop := ∀ x : E, f (a - x) = f (a + x)

theorem central_iff (a : E) (f : Data) : Central (shift (-a) f) ↔ EvenAt a f := by
  simp only [Central, shift_apply, EvenAt, neg_neg, sub_eq_add_neg, add_comm a]

theorem even_shift (a : E) (hf : Central f) : EvenAt a (shift a f) := by
  rwa [← central_iff, shift_inverse]

theorem moments_at (h : BStatement true) (hα : 0 < α) (hu : α < 1) (a : E)
    (hf : EvenAt a f) (hs : s < 1 + α) (hε : 0 < ε) (hτ : 0 < τ) (m : ℕ) :
    ∃ b : Data, EvenAt a b ∧ Compact b ∧ Moments m b ∧ Small s ε b ∧ Short α τ (f + b) := by
  obtain ⟨q, hp, hc, hm, hsm, hsh⟩ := h α hα hu _ (fun _ => (central_iff a f).mpr hf)
    s hs ε τ hε hτ m
  have h' := (short_iff a).mpr hsh
  rw [map_add, shift_inverse'] at h'
  exact ⟨_, even_shift a (hp rfl), compact a hc, moments a hm, small a hsm, h'⟩

theorem frequency_at (h : CStatement true) (hα : 0 < α) (hu : α < 1) (a : E)
    (hf : EvenAt a f) (hs : s < 1 + α) (hε : 0 < ε) (hτ : 0 < τ) (hK : 0 < K) :
    ∃ b : Data, EvenAt a b ∧ Gap K b ∧ Small s ε b ∧ Short α τ (f + b) := by
  obtain ⟨q, hp, hg, hsm, hsh⟩ := h α hα hu _ (fun _ => (central_iff a f).mpr hf)
    s hs ε τ hε hτ K hK
  have h' := (short_iff a).mpr hsh
  rw [map_add, shift_inverse'] at h'
  exact ⟨_, even_shift a (hp rfl), gap a hg, small a hsm, h'⟩

/-- Velocity in coordinates relative to a reference point. -/
def relative (a : E) (v : E → E) (x : E) : E := v (x + a) - v a

theorem relative_zero (a : E) (v : E → E) : relative a v 0 = 0 := by
  simp [relative]

/-- Cancellation of the constant velocity inside an absolutely integrable
difference of kernels. The two kernels are evaluated against the same datum. -/
theorem relative_law (a : E) {v : E → E} (h : Law α f v) (x : E) :
    Integrable (fun y => shift (-a) f y • (kernel α (x - y) - kernel α (-y))) ∧
    relative a v x = ∫ y, shift (-a) f y • (kernel α (x - y) - kernel α (-y)) := by
  obtain ⟨hi, he⟩ := law (-a) h x
  obtain ⟨hj, hf⟩ := law (-a) h 0
  simp only [vector, sub_neg_eq_add, zero_add, zero_sub] at he hj hf
  simp only [smul_sub]
  refine ⟨hi.sub hj, ?_⟩
  rw [integral_sub hi hj, ← he, ← hf]
  rfl

/-- Chain rule in the assigned solution class. Taking the derivative
within the closed time interval handles both endpoints. -/
theorem along (h : Solves α f S θ u) {t : ℝ} (ht : t ∈ Icc 0 S)
    {z : ℝ → E} {w : E} (hz : HasDerivWithinAt z w (Icc 0 S) t) :
    HasDerivWithinAt (fun r => θ r (z r))
      (fderiv ℝ (θ t : E → ℝ) (z t) (w - u t (z t))) (Icc 0 S) t := by
  let G : ℝ × E → ℝ := fun p => θ p.1 p.2
  let D := fderivWithin ℝ G (Icc 0 S ×ˢ univ) (t, z t)
  have hG : HasFDerivWithinAt G D (Icc 0 S ×ˢ univ) (t, z t) :=
    (h.smooth.differentiableOn (by simp) _ ⟨ht, mem_univ _⟩).hasFDerivWithinAt
  have ht' : HasDerivWithinAt (fun r => θ r (z t)) (D (1,0)) (Icc 0 S) t :=
    hG.comp_hasDerivWithinAt (f := fun r => (r, z t)) t
      (HasDerivWithinAt.prodMk (hasDerivWithinAt_id t (Icc 0 S))
        (hasDerivWithinAt_const t (Icc 0 S) (z t))) (fun _ hr => ⟨hr, mem_univ _⟩)
  have htime : D (1,0) = -(fderiv ℝ (θ t : E → ℝ) (z t) (u t (z t))) :=
    (uniqueDiffOn_Icc h.positive _ ht).eq_deriv _ ht' (h.transport t ht (z t))
  have hspace : fderiv ℝ (θ t : E → ℝ) (z t) w = D (0,w) := by
    have hd : HasFDerivAt (θ t : E → ℝ) (D.comp (ContinuousLinearMap.inr ℝ ℝ E)) (z t) :=
      hG.comp_hasFDerivAt (f := fun x => (t, x)) (z t)
        ((hasFDerivAt_const t (z t)).prodMk (hasFDerivAt_id (z t)))
        (Eventually.of_forall fun _ => ⟨ht, mem_univ _⟩)
    rw [hd.fderiv]
    rfl
  have htotal : HasDerivWithinAt (fun r => θ r (z r)) (D (1,w)) (Icc 0 S) t :=
    hG.comp_hasDerivWithinAt (f := fun r => (r, z r)) t
      (HasDerivWithinAt.prodMk (hasDerivWithinAt_id t (Icc 0 S)) hz)
      (fun _ hr => ⟨hr, mem_univ _⟩)
  rw [show ((1,w) : ℝ × E) = (1,0) + (0,w) by simp, map_add, htime, ← hspace,
    add_comm, ← sub_eq_add_neg, ← map_sub] at htotal
  exact htotal

/-- A material path gives an exact moving-frame transport law without a
parity assumption or an imposed smallness of the uncentered velocity. -/
theorem moving_transport (h : Solves α f S θ u) {t : ℝ} (ht : t ∈ Icc 0 S)
    {c : ℝ → E} (hc : HasDerivWithinAt c (u t (c t)) (Icc 0 S) t) (x : E) :
    HasDerivWithinAt (fun r => shift (-(c r)) (θ r) x)
      (-(fderiv ℝ (shift (-(c t)) (θ t) : E → ℝ) x (relative (c t) (u t) x)))
        (Icc 0 S) t := by
  rw [derivative, relative, sub_neg_eq_add, ← map_neg, neg_sub]
  simpa only [shift_apply, sub_neg_eq_add] using along h ht (hc.const_add x)

/-- Transport along any such path preserves its scalar value on the
entire closed time interval. -/
theorem material_value (h : Solves α f S θ u) {c : ℝ → E}
    (hc : ∀ t ∈ Icc 0 S, HasDerivWithinAt c (u t (c t)) (Icc 0 S) t)
    {t : ℝ} (ht : t ∈ Icc 0 S) : θ t (c t) = f (c 0) := by
  have hd (r : ℝ) (hr : r ∈ Icc 0 S) :
      HasDerivWithinAt (fun v => θ v (c v)) 0 (Icc 0 S) r := by
    simpa only [sub_self, map_zero] using along h hr (hc r hr)
  have hn := (convex_Icc (0:ℝ) S).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0 : ℝ)) (C := 0) hd (fun _ _ => by simp) (left_mem_Icc.mpr h.positive.le) ht
  rw [h.initial, zero_mul] at hn
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hn (norm_nonneg _)))

/-- Remainder after removing the entire linear part of the velocity. -/
def residual (a : E) (v : E → E) (x : E) : E :=
  relative a v x - fderiv ℝ v a x

/-- For a center and a deformation matrix transported by the material
velocity and its spatial derivative, only the nonlinear remainder enters. -/
theorem deformed_transport (h : Solves α f S θ u) {t : ℝ} (ht : t ∈ Icc 0 S)
    {c : ℝ → E} (hc : HasDerivWithinAt c (u t (c t)) (Icc 0 S) t)
    {L : ℝ → E →L[ℝ] E}
    (hL : HasDerivWithinAt L ((fderiv ℝ (u t) (c t)).comp (L t)) (Icc 0 S) t) (x : E) :
    HasDerivWithinAt (fun r => θ r (L r x + c r))
      (-(fderiv ℝ (θ t : E → ℝ) (L t x + c t) (residual (c t) (u t) (L t x))))
        (Icc 0 S) t := by
  have hpath := (hL.clm_apply (hasDerivWithinAt_const t (Icc 0 S) x)).add hc
  simp only [ContinuousLinearMap.comp_apply, map_zero, add_zero] at hpath
  rw [← map_neg, residual, relative, neg_sub, sub_sub_eq_add_sub]
  exact along h ht hpath

/-- A quantitative spatial Taylor estimate on a ball. -/
theorem residual_le {R M : ℝ} {v : E → E} (hv : ContDiff ℝ ∞ v) (a : E) (hM : 0 ≤ M)
    (hbound : ∀ y ∈ Metric.closedBall a R, ‖fderiv ℝ (fderiv ℝ v) y‖ ≤ M)
    (x : E) (hx : ‖x‖ ≤ R) : ‖residual a v x‖ ≤ M * ‖x‖ ^ 2 := by
  have ha : a ∈ Metric.closedBall a ‖x‖ := Metric.mem_closedBall_self (norm_nonneg x)
  have hx' : x + a ∈ Metric.closedBall a ‖x‖ := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right]
  have hdiff := hv.differentiable (by simp)
  have hdiff' := (hv.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  let L := fderiv ℝ v a
  have hd (y : E) (_ : y ∈ Metric.closedBall a ‖x‖) :
      DifferentiableAt ℝ (v - (L : E → E)) y := (hdiff y).sub L.differentiableAt
  have hD (y : E) (hy : y ∈ Metric.closedBall a ‖x‖) :
      ‖fderiv ℝ (v - (L : E → E)) y‖ ≤ M * ‖x‖ := by
    rw [fderiv_sub (hdiff y) L.differentiableAt, ContinuousLinearMap.fderiv]
    have hb := (convex_closedBall a ‖x‖).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hdiff' z) (fun z hz => hbound z (Metric.closedBall_subset_closedBall hx hz)) ha hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    exact hb.trans (mul_le_mul_of_nonneg_left hy hM)
  have hh := (convex_closedBall a ‖x‖).norm_image_sub_le_of_norm_fderiv_le hd hD ha hx'
  rw [Pi.sub_apply, Pi.sub_apply, add_sub_cancel_right, map_add,
    show v (x+a) - (L x + L a) - (v a - L a) = residual a v x by
      unfold residual relative L
      abel, mul_assoc, ← sq] at hh
  exact hh

section Tube

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Restriction to a spatial slice preserves smoothness at all times,
including the endpoints. -/
theorem slice_smooth {v : ℝ → E → F}
    (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (Icc 0 S ×ˢ univ))
    {t : ℝ} (ht : t ∈ Icc 0 S) : ContDiff ℝ ∞ (v t) := by
  apply contDiffOn_univ.mp
  exact hv.comp (contDiffOn_const.prodMk contDiffOn_id) (fun x _ => ⟨ht, mem_univ x⟩)

theorem spatial_derivative {v : ℝ → E → F} (hS : 0 < S)
    (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (Icc 0 S ×ˢ univ)) :
    ContDiffOn ℝ ∞ (Function.uncurry fun t => fderiv ℝ (v t)) (Icc 0 S ×ˢ univ) := by
  have hD := hv.fderivWithin (m := ∞) ((uniqueDiffOn_Icc hS).prod uniqueDiffOn_univ)
    (by simp)
  apply (hD.clm_comp (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ E))).congr
  rintro ⟨t, x⟩ hx
  have h := (hv.differentiableOn (by simp) _ hx).hasFDerivWithinAt
  have hs := h.comp_hasFDerivAt (f := fun y => (t, y)) x
    ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
    (Eventually.of_forall fun _ => ⟨hx.1, mem_univ _⟩)
  exact hs.fderiv

omit [NormedSpace ℝ F] in
theorem tube_bound {v : ℝ → E → F}
    (hv : ContinuousOn (Function.uncurry v) (Icc 0 S ×ˢ univ)) {c : ℝ → E}
    (hc : ContinuousOn c (Icc 0 S)) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 S, ∀ y ∈ Metric.closedBall (c t) R, ‖v t y‖ ≤ M := by
  let g : ℝ × E → ℝ × E := fun p => (p.1, p.2 + c p.1)
  have hg : ContinuousOn g (Icc 0 S ×ˢ Metric.closedBall 0 R) :=
    continuousOn_fst.prodMk (continuousOn_snd.add (hc.comp continuousOn_fst (fun _ h => h.1)))
  have hm : MapsTo g (Icc 0 S ×ˢ Metric.closedBall 0 R) (Icc 0 S ×ˢ univ) :=
    fun _ h => ⟨h.1, mem_univ _⟩
  obtain ⟨M, hb⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : E) R)
    ).exists_bound_of_continuousOn (hv.comp hg hm)
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  intro t ht y hy
  have hz : y - c t ∈ Metric.closedBall 0 R := by
    rwa [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm, ← Metric.mem_closedBall]
  have hl := hb (t, y - c t) ⟨ht, hz⟩
  simpa only [Function.comp_apply, Function.uncurry_apply_pair, g, sub_add_cancel] using
    hl.trans (le_max_left M 0)

end Tube

/-- The spatial Hessian is bounded on every fixed compact tube of a
closed solution. The constant may depend on the solution, radius and
time interval. No uniformity at a singular endpoint is asserted. -/
theorem residual_uniform (h : Solves α f S θ u) {c : ℝ → E} (hc : ContinuousOn c (Icc 0 S))
    (R : ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 S, ∀ x : E, ‖x‖ ≤ R →
      ‖residual (c t) (u t) x‖ ≤ M * ‖x‖ ^ 2 := by
  have h2 := spatial_derivative h.positive (spatial_derivative h.positive h.velocitySmooth)
  obtain ⟨M, hM, hb⟩ := tube_bound h2.continuousOn hc R
  exact ⟨M, hM, fun t ht => residual_le (slice_smooth h.velocitySmooth ht) _ hM (hb t ht)⟩

/-- Quadratic drift in the deformed frame on any given closed solution.
The coefficient uses bounds for the deformation, the velocity Hessian,
and the scalar gradient along the corresponding tube. -/
theorem deformed_increment (h : Solves α f S θ u) {c : ℝ → E}
    (hc : ∀ t ∈ Icc 0 S, HasDerivWithinAt c (u t (c t)) (Icc 0 S) t)
    {L : ℝ → E →L[ℝ] E}
    (hL : ∀ t ∈ Icc 0 S,
      HasDerivWithinAt L ((fderiv ℝ (u t) (c t)).comp (L t)) (Icc 0 S) t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖x‖ ≤ 1 → ∀ t ∈ Icc 0 S,
      ‖θ t (L t x + c t) - f (L 0 x + c 0)‖ ≤ C * ‖x‖ ^ 2 * t := by
  have hc' : ContinuousOn c (Icc 0 S) := fun t ht => (hc t ht).continuousWithinAt
  have hL' : ContinuousOn L (Icc 0 S) := fun t ht => (hL t ht).continuousWithinAt
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hL'
  let B := max R 0
  have hB : 0 ≤ B := le_max_right _ _
  obtain ⟨M, hM, hr⟩ := residual_uniform h hc' B
  have hD := spatial_derivative (v := fun t => (θ t : E → ℝ)) h.positive h.smooth
  obtain ⟨P, hP, hg⟩ := tube_bound hD.continuousOn hc' B
  refine ⟨P * (M * B ^ 2), by positivity, ?_⟩
  intro x hx t ht
  let d (r : ℝ) := -(fderiv ℝ (θ r : E → ℝ) (L r x + c r) (residual (c r) (u r) (L r x)))
  have hd (r : ℝ) (hr' : r ∈ Icc 0 S) :
      HasDerivWithinAt (fun v => θ v (L v x + c v)) (d r) (Icc 0 S) r :=
    deformed_transport h hr' (hc r hr') (hL r hr') x
  have hbound (r : ℝ) (hrt : r ∈ Icc 0 S) :
      ‖d r‖ ≤ P * (M * B ^ 2) * ‖x‖ ^ 2 := by
    have hl : ‖L r x‖ ≤ B * ‖x‖ :=
      ((L r).le_opNorm x).trans (mul_le_mul_of_nonneg_right
        ((hR r hrt).trans (le_max_left R 0)) (norm_nonneg _))
    have hb : ‖L r x‖ ≤ B := hl.trans ((mul_le_mul_of_nonneg_left hx hB).trans_eq (mul_one _))
    have hpt : L r x + c r ∈ Metric.closedBall (c r) B := by
      rwa [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right]
    dsimp only [d]
    rw [norm_neg]
    calc
      _ ≤ ‖fderiv ℝ (θ r : E → ℝ) (L r x + c r)‖ * ‖residual (c r) (u r) (L r x)‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ P * (M * ‖L r x‖ ^ 2) :=
        mul_le_mul (hg r hrt _ hpt) (hr r hrt _ hb) (norm_nonneg _) hP
      _ ≤ P * (M * (B * ‖x‖) ^ 2) := by gcongr
      _ = _ := by ring
  have hincr := (convex_Icc (0:ℝ) S).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hbound (left_mem_Icc.mpr h.positive.le) ht
  simpa only [h.initial, sub_zero, Real.norm_of_nonneg ht.1] using hincr

/-- Drift of the odd difference. The exact initial odd part is retained
for a general background. It vanishes when the initial scalar is even
on the portion of the initial frame under consideration. -/
theorem odd_difference (h : Solves α f S θ u) {c : ℝ → E}
    (hc : ∀ t ∈ Icc 0 S, HasDerivWithinAt c (u t (c t)) (Icc 0 S) t)
    {L : ℝ → E →L[ℝ] E}
    (hL : ∀ t ∈ Icc 0 S,
      HasDerivWithinAt L ((fderiv ℝ (u t) (c t)).comp (L t)) (Icc 0 S) t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖x‖ ≤ 1 → ∀ t ∈ Icc 0 S,
      ‖(θ t (c t - L t x) - θ t (c t + L t x)) -
        (f (c 0 - L 0 x) - f (c 0 + L 0 x))‖ ≤ C * ‖x‖ ^ 2 * t := by
  obtain ⟨C, hC, hinc⟩ := deformed_increment h hc hL
  refine ⟨2 * C, by positivity, ?_⟩
  intro x hx t ht
  have hp := hinc x hx t ht
  have hm := hinc (-x) (by rwa [norm_neg]) t ht
  rw [add_comm (L t x), add_comm (L 0 x)] at hp
  rw [map_neg, map_neg, norm_neg, add_comm (-(L t x)), add_comm (-(L 0 x)),
    ← sub_eq_add_neg, ← sub_eq_add_neg] at hm
  have ht' := norm_sub_le (θ t (c t - L t x) - f (c 0 - L 0 x))
    (θ t (c t + L t x) - f (c 0 + L 0 x))
  rw [sub_sub_sub_comm] at ht'
  exact ht'.trans ((add_le_add hm hp).trans_eq (by ring))

end Gsqg.Plane.Spatial.Translation

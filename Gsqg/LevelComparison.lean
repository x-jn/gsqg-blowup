module

public import Gsqg.Partials
public import Gsqg.EarlyTensor
public import Gsqg.StripTimes
public import Gsqg.LevelVelocity
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section

/-!
# Comparing terminal level sets without extending the graphs

In st:ut0, i indexes the scales and data and δ i is the error at the join.
Every constant in a comparison is uniform in i. Compare the perturbed jet
at one point with the background jet at a possibly different point. The
extra derivative is needed only for this change of point in the background.
On a closed band clipping is used to find the inverse. Derivatives of the
profile across either moving edge are computed using weighted jets.
-/

noncomputable section
namespace Gsqg.LevelComparison

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff NNReal

variable {ι : Type} {δ : ι → ℝ≥0} {n : ℕ}
  {E F G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {s : Set E} {f g : ι → E → F} {u v : ι → E → G}

/-- Compare values at different points, in one fixed norm. -/
def Close (δ : ι → ℝ≥0) (s : Set E) (f g : ι → E → F) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ (∀ i x, x ∈ s → ‖f i x‖ ≤ C) ∧ (∀ i x, x ∈ s → ‖g i x‖ ≤ C) ∧
    ∀ i x y, x ∈ s → y ∈ s → dist (f i x) (g i y) ≤ C * (δ i + dist x y)

/-- Close through order n. The final order need not be Lipschitz for
the perturbed graph. -/
structure Jets (δ : ι → ℝ≥0) (s : Set E) (n : ℕ) (f g : ι → E → F) : Prop where
  left : ∀ i, ContDiffOn ℝ n (f i) s
  right : ∀ i, ContDiffOn ℝ n (g i) s
  bound : ∀ k ≤ n, Close δ s (fun i ↦ iteratedFDerivWithin ℝ k (f i) s)
    (fun i ↦ iteratedFDerivWithin ℝ k (g i) s)

namespace Close

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem congr {f' g' : ι → E → F} (h : Close δ s f g)
    (hf : ∀ i, EqOn (f' i) (f i) s) (hg : ∀ i, EqOn (g' i) (g i) s) :
    Close δ s f' g' := by
  obtain ⟨C,hC,ha,hb,h⟩ := h
  exact ⟨C,hC,fun i x hx ↦ (hf i hx).symm ▸ ha i x hx,fun i x hx ↦ (hg i hx).symm ▸ hb i x hx,
    fun i x y hx hy ↦ by rw [hf i hx,hg i hy]; exact h i x y hx hy⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem const (a : F) : Close δ s (fun _ _ ↦ a) (fun _ _ ↦ a) :=
  ⟨‖a‖,norm_nonneg _,fun _ _ _ ↦ le_rfl,fun _ _ _ ↦ le_rfl,
    fun _ _ _ _ _ ↦ by rw [dist_self]; positivity⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem add {p q : ι → E → F} (hf : Close δ s f g) (hp : Close δ s p q) :
    Close δ s (fun i x ↦ f i x + p i x) (fun i x ↦ g i x + q i x) := by
  obtain ⟨A,hA,ha,hb,hf⟩ := hf
  obtain ⟨B,hB,hc,hd,hp⟩ := hp
  refine ⟨A+B,by positivity,fun i x hx ↦ (norm_add_le _ _).trans (add_le_add (ha i x hx) (hc i x hx)),
    fun i x hx ↦ (norm_add_le _ _).trans (add_le_add (hb i x hx) (hd i x hx)),?_⟩
  intro i x y hx hy
  rw [add_mul]
  exact (dist_add_add_le _ _ _ _).trans (add_le_add (hf i x y hx hy) (hp i x y hx hy))

omit [NormedSpace ℝ E] in
theorem bilinear (hf : Close δ s f g) (hu : Close δ s u v)
    (L : F →L[ℝ] G →L[ℝ] H) :
    Close δ s (fun i x ↦ L (f i x) (u i x)) (fun i x ↦ L (g i x) (v i x)) := by
  obtain ⟨A,hA,ha,hb,hf⟩ := hf
  obtain ⟨B,hB,hc,hd,hu⟩ := hu
  have h (x : F) (y : G) (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ B) :
      ‖L x y‖ ≤ ‖L‖ * A * B := (L.le_opNorm₂ x y).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hx (norm_nonneg L)) hy (norm_nonneg _) (by positivity))
  refine ⟨2 * (‖L‖ * A * B),by positivity,
    fun i x hx ↦ by linarith [h _ _ (ha i x hx) (hc i x hx),norm_nonneg (L (f i x) (u i x))],
    fun i x hx ↦ by linarith [h _ _ (hb i x hx) (hd i x hx),norm_nonneg (L (g i x) (v i x))],?_⟩
  intro i x y hx hy
  specialize hf i x y hx hy
  specialize hu i x y hx hy
  rw [dist_eq_norm] at hf hu ⊢
  refine (norm_sub_le_norm_sub_add_norm_sub _ (L (f i x) (v i y)) _).trans ?_
  rw [← map_sub,show L (f i x) (v i y) - L (g i y) (v i y) = L (f i x-g i y) (v i y)
    by rw [map_sub]; rfl]
  have h₁ := (L.le_opNorm₂ (f i x) _).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (ha i x hx) (norm_nonneg L)) hu (norm_nonneg _) (by positivity))
  have h₂ := (L.le_opNorm₂ _ (v i y)).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hf (norm_nonneg L)) (hd i y hy) (norm_nonneg _) (by positivity))
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end Close

namespace Jets

theorem base (h : Jets δ s n f g) : Close δ s f g := by
  simpa only [Close,norm_iteratedFDerivWithin_zero,dist_iteratedFDerivWithin_zero] using
    h.bound 0 (Nat.zero_le _)

theorem zero (h : Close δ s f g) (hf : ∀ i, ContinuousOn (f i) s)
    (hg : ∀ i, ContinuousOn (g i) s) : Jets δ s 0 f g := by
  refine ⟨fun i ↦ contDiffOn_zero.mpr (hf i),fun i ↦ contDiffOn_zero.mpr (hg i),?_⟩
  rintro _ hk
  obtain rfl := Nat.eq_zero_of_le_zero hk
  simpa only [Close,norm_iteratedFDerivWithin_zero,dist_iteratedFDerivWithin_zero] using h

theorem down (h : Jets δ s (n+1) f g) : Jets δ s n f g :=
  ⟨fun i ↦ (h.left i).of_le (by simp),fun i ↦ (h.right i).of_le (by simp),
    fun k hk ↦ h.bound k (Nat.le_succ_of_le hk)⟩

theorem deriv (h : Jets δ s (n+1) f g) (hs : UniqueDiffOn ℝ s) :
    Jets δ s n (fun i ↦ fderivWithin ℝ (f i) s) (fun i ↦ fderivWithin ℝ (g i) s) := by
  refine ⟨fun i ↦ (h.left i).fderivWithin hs (by simp),
    fun i ↦ (h.right i).fderivWithin hs (by simp),?_⟩
  intro k hk
  obtain ⟨C,hC,ha,hb,hd⟩ := h.bound (k+1) (Nat.succ_le_succ hk)
  refine ⟨C,hC,fun i x hx ↦ by rw [norm_iteratedFDerivWithin_fderivWithin hs hx]; exact ha i x hx,
    fun i x hx ↦ by rw [norm_iteratedFDerivWithin_fderivWithin hs hx]; exact hb i x hx,?_⟩
  intro i x y hx hy
  specialize hd i x y hx hy
  dsimp only at hd
  rw [iteratedFDerivWithin_succ_eq_comp_right hs hx,
    iteratedFDerivWithin_succ_eq_comp_right hs hy,Function.comp_apply,Function.comp_apply,
    LinearIsometryEquiv.dist_map] at hd
  exact hd

theorem step {D D₀ : ι → E → E →L[ℝ] F} (hs : UniqueDiffOn ℝ s)
    (h : Close δ s f g) (hD : Jets δ s n D D₀)
    (hf : ∀ i x, x ∈ s → HasFDerivWithinAt (f i) (D i x) s x)
    (hg : ∀ i x, x ∈ s → HasFDerivWithinAt (g i) (D₀ i x) s x) :
    Jets δ s (n+1) f g := by
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [Nat.cast_succ,contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hs]
    exact ⟨by simp,D i,hD.left i,hf i⟩
  · intro i
    rw [Nat.cast_succ,contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hs]
    exact ⟨by simp,D₀ i,hD.right i,hg i⟩
  rintro (_|k) hk
  · simpa only [Close,norm_iteratedFDerivWithin_zero,dist_iteratedFDerivWithin_zero] using h
  obtain ⟨C,hC,ha,hb,hd⟩ := hD.bound k (Nat.le_of_succ_le_succ hk)
  have he (i) (x) (hx : x ∈ s) :
      iteratedFDerivWithin ℝ (k+1) (f i) s x =
        (continuousMultilinearCurryRightEquiv' ℝ k E F).symm (iteratedFDerivWithin ℝ k (D i) s x) := by
    rw [iteratedFDerivWithin_succ_eq_comp_right hs hx,Function.comp_apply]
    exact congrArg _ (iteratedFDerivWithin_congr
      (show EqOn (fderivWithin ℝ (f i) s) (D i) s from fun y hy ↦
        (hf i y hy).fderivWithin (hs y hy)) hx k)
  have he' (i) (x) (hx : x ∈ s) :
      iteratedFDerivWithin ℝ (k+1) (g i) s x =
        (continuousMultilinearCurryRightEquiv' ℝ k E F).symm (iteratedFDerivWithin ℝ k (D₀ i) s x) := by
    rw [iteratedFDerivWithin_succ_eq_comp_right hs hx,Function.comp_apply]
    exact congrArg _ (iteratedFDerivWithin_congr
      (show EqOn (fderivWithin ℝ (g i) s) (D₀ i) s from fun y hy ↦
        (hg i y hy).fderivWithin (hs y hy)) hx k)
  exact ⟨C,hC,fun i x hx ↦ by simp only [he i x hx,LinearIsometryEquiv.norm_map]; exact ha i x hx,
    fun i x hx ↦ by simp only [he' i x hx,LinearIsometryEquiv.norm_map]; exact hb i x hx,
    fun i x y hx hy ↦ by
      simp only [he i x hx,he' i y hy,LinearIsometryEquiv.dist_map]; exact hd i x y hx hy⟩

theorem const (hs : UniqueDiffOn ℝ s) (a : F) :
    Jets δ s n (fun _ _ ↦ a) (fun _ _ ↦ a) := by
  induction n generalizing F with
  | zero => exact zero (.const a) (fun _ ↦ continuousOn_const) (fun _ ↦ continuousOn_const)
  | succ n ih =>
    exact step hs (.const a) (ih (0 : E →L[ℝ] F))
      (fun _ _ _ ↦ hasFDerivWithinAt_const ..) (fun _ _ _ ↦ hasFDerivWithinAt_const ..)

theorem has (h : Jets δ s (n+1) f g) (i : ι) (x : E) (hx : x ∈ s) :
    HasFDerivWithinAt (f i) (fderivWithin ℝ (f i) s x) s x ∧
      HasFDerivWithinAt (g i) (fderivWithin ℝ (g i) s x) s x :=
  ⟨((h.left i).differentiableOn (by simp) _ hx).hasFDerivWithinAt,
    ((h.right i).differentiableOn (by simp) _ hx).hasFDerivWithinAt⟩

theorem add {p q : ι → E → F} (hf : Jets δ s n f g) (hp : Jets δ s n p q)
    (hs : UniqueDiffOn ℝ s) :
    Jets δ s n (fun i x ↦ f i x + p i x) (fun i x ↦ g i x + q i x) := by
  induction n generalizing F with
  | zero =>
    exact zero (hf.base.add hp.base)
      (fun i ↦ (hf.left i).continuousOn.add (hp.left i).continuousOn)
      (fun i ↦ (hf.right i).continuousOn.add (hp.right i).continuousOn)
  | succ n ih =>
    exact step hs (hf.base.add hp.base) (ih (hf.deriv hs) (hp.deriv hs))
      (fun i x hx ↦ (hf.has i x hx).1.add (hp.has i x hx).1)
      (fun i x hx ↦ (hf.has i x hx).2.add (hp.has i x hx).2)

theorem bilinear (hf : Jets δ s n f g) (hu : Jets δ s n u v) (hs : UniqueDiffOn ℝ s)
    (L : F →L[ℝ] G →L[ℝ] H) :
    Jets δ s n (fun i x ↦ L (f i x) (u i x)) (fun i x ↦ L (g i x) (v i x)) := by
  induction n generalizing F G H with
  | zero =>
    exact zero (hf.base.bilinear hu.base L)
      (fun i ↦ (L.continuous.comp_continuousOn (hf.left i).continuousOn).clm_apply
        (hu.left i).continuousOn)
      (fun i ↦ (L.continuous.comp_continuousOn (hf.right i).continuousOn).clm_apply
        (hu.right i).continuousOn)
  | succ n ih =>
    exact step hs (hf.base.bilinear hu.base L)
      ((ih hf.down (hu.deriv hs) (L.precompR E)).add
        (ih (hf.deriv hs) hu.down (L.precompL E)) hs)
      (fun i x hx ↦ L.hasFDerivWithinAt_of_bilinear (hf.has i x hx).1 (hu.has i x hx).1)
      (fun i x hx ↦ L.hasFDerivWithinAt_of_bilinear (hf.has i x hx).2 (hu.has i x hx).2)

theorem comp {A B : ι → E → G →L[ℝ] H} {P Q : ι → E → F →L[ℝ] G}
    (h : Jets δ s n A B) (hp : Jets δ s n P Q) (hs : UniqueDiffOn ℝ s) :
    Jets δ s n (fun i x ↦ (A i x).comp (P i x)) (fun i x ↦ (B i x).comp (Q i x)) :=
  h.bilinear hp hs (compL ℝ F G H)

theorem neg (hf : Jets δ s n f g) (hs : UniqueDiffOn ℝ s) :
    Jets δ s n (fun i x ↦ -f i x) (fun i x ↦ -g i x) := by
  have h := (const (δ := δ) (n := n) hs (-(ContinuousLinearMap.id ℝ F))).bilinear hf hs
    (ContinuousLinearMap.apply ℝ F (E' := F)).flip
  simpa using h

end Jets

section Inverse

variable {V : Type} [NormedRing V] [HasSummableGeomSeries V] [NormedAlgebra ℝ V]
  {a b : ι → E → V}

def InvertibleBounded (s : Set E) (a : ι → E → V) : Prop :=
  ∀ i x, x ∈ s → IsUnit (a i x) ∧ ‖Ring.inverse (a i x)‖ ≤ 2

omit [NormedSpace ℝ E] [NormedAlgebra ℝ V] [HasSummableGeomSeries V] in
theorem Close.inv (h : Close δ s a b) (ha : InvertibleBounded s a) (hb : InvertibleBounded s b) :
    Close δ s (fun i x ↦ Ring.inverse (a i x)) (fun i x ↦ Ring.inverse (b i x)) := by
  obtain ⟨C,hC,_,_,he⟩ := h
  refine ⟨max 2 (4*C),by positivity,fun i x hx ↦ (ha i x hx).2.trans (le_max_left ..),
    fun i x hx ↦ (hb i x hx).2.trans (le_max_left ..),?_⟩
  intro i x y hx hy
  specialize he i x y hx hy
  rw [dist_eq_norm] at he ⊢
  rw [Ring.inverse_sub_inverse (iff_of_true (ha i x hx).1 (hb i y hy).1)]
  refine (norm_mul_le ..).trans ?_
  have hi := (norm_mul_le ..).trans (mul_le_mul (ha i x hx).2
    ((norm_sub_rev _ _).le.trans he) (norm_nonneg _) (by norm_num))
  exact (mul_le_mul hi (hb i y hy).2 (norm_nonneg _) (by positivity)).trans
    ((le_of_eq (by ring : 2 * (C * (↑(δ i) + dist x y)) * 2 =
      4*C*(↑(δ i) + dist x y))).trans
        (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)))

theorem Jets.inv (h : Jets δ s n a b) (hs : UniqueDiffOn ℝ s)
    (ha : InvertibleBounded s a) (hb : InvertibleBounded s b) :
    Jets δ s n (fun i x ↦ Ring.inverse (a i x)) (fun i x ↦ Ring.inverse (b i x)) := by
  have hi (z : V) (hz : IsUnit z) : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ V (Ring.inverse z) (Ring.inverse z)) z := by
    obtain ⟨r,hr⟩ := hz
    rw [← hr,Ring.inverse_unit]
    exact hasFDerivAt_ringInverse r
  induction n with
  | zero =>
    apply zero (h.base.inv ha hb)
    · intro i x hx
      exact (hi _ (ha i x hx).1).continuousAt.comp_continuousWithinAt
        ((h.left i).continuousOn x hx)
    · intro i x hx
      exact (hi _ (hb i x hx).1).continuousAt.comp_continuousWithinAt
        ((h.right i).continuousOn x hx)
  | succ n ih =>
    have h₁ := ih h.down
    exact step hs (h.base.inv ha hb)
      ((h₁.bilinear h₁ hs (-ContinuousLinearMap.mulLeftRight ℝ V)).comp (h.deriv hs) hs)
      (fun i x hx ↦ (hi _ (ha i x hx).1).comp_hasFDerivWithinAt x (h.has i x hx).1)
      (fun i x hx ↦ (hi _ (hb i x hx).1).comp_hasFDerivWithinAt x (h.has i x hx).2)

end Inverse
/-- A supremum bound, in the standard iterated Fréchet derivative
notation. In particular the order-zero bound controls the values. -/
structure Bounded (s : Set E) (n : ℕ) (C : ℝ) (u : E → F) : Prop where
  reg : ContDiffOn ℝ n u s
  bound : ∀ k ≤ n, ∀ x ∈ s, ‖iteratedFDerivWithin ℝ k u s x‖ ≤ C

theorem Bounded.mono {s' : Set E} {C : ℝ} {u : E → F} (h : Bounded s n C u)
    (hsub : s' ⊆ s) (hs : UniqueDiffOn ℝ s') (ht : UniqueDiffOn ℝ s) : Bounded s' n C u := by
  refine ⟨h.reg.mono hsub,fun k hk x hx ↦ ?_⟩
  rw [iteratedFDerivWithin_subset hsub hs ht (h.reg.of_le (by exact_mod_cast hk)) hx]
  exact h.bound k hk x (hsub hx)

theorem Jets.of_difference (hs : UniqueDiffOn ℝ s) (hv : Convex ℝ s)
    (hd : ∀ i, δ i ≤ 1) {K : ℝ} (hK : 0 ≤ K)
    (h₀ : ∀ i, Bounded s (n+1) K (g i))
    (he : ∀ i, Bounded s n (δ i) (f i - g i)) : Jets δ s n f g := by
  have hg (i) := (h₀ i).reg.of_le (show (n : ℕ∞ω) ≤ ↑(n+1:ℕ) by simp)
  have hf (i) : ContDiffOn ℝ n (f i) s := by
    simpa using ((he i).reg.add (hg i))
  refine ⟨hf,hg,?_⟩
  intro k hk
  have h₁ (i) (x) (hx : x ∈ s) :
      ‖iteratedFDerivWithin ℝ k (f i) s x - iteratedFDerivWithin ℝ k (g i) s x‖ ≤ δ i := by
    rw [← iteratedFDerivWithin_sub_apply ((hf i).of_le (by exact_mod_cast hk) x hx)
      ((hg i).of_le (by exact_mod_cast hk) x hx) hs hx]
    exact (he i).bound k hk x hx
  have hb (i) (x) (hx : x ∈ s) := (h₀ i).bound k (Nat.le_succ_of_le hk) x hx
  refine ⟨1+K,by positivity,?_,fun i x hx ↦ (hb i x hx).trans (by linarith),?_⟩
  · intro i x hx
    exact (norm_le_norm_sub_add _ _).trans (add_le_add ((h₁ i x hx).trans
      (show (δ i : ℝ) ≤ 1 by exact_mod_cast hd i)) (hb i x hx))
  intro i x y hx hy
  have h₂ := hv.norm_image_sub_le_of_norm_fderivWithin_le
    ((h₀ i).reg.differentiableOn_iteratedFDerivWithin
      (m := k) (by exact_mod_cast Nat.lt_succ_of_le hk) hs)
    (fun z hz ↦ (norm_fderivWithin_iteratedFDerivWithin (𝕜 := ℝ)).le.trans
      ((h₀ i).bound (k+1) (Nat.succ_le_succ hk) z hz)) hy hx
  rw [dist_eq_norm,dist_eq_norm]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (iteratedFDerivWithin ℝ k (g i) s x) _).trans ?_
  exact (add_le_add (h₁ i x hx) h₂).trans (by nlinarith [norm_nonneg (x-y),(δ i).coe_nonneg])

theorem Jets.difference (h : Jets δ s n f g) (hs : UniqueDiffOn ℝ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, Bounded s n C (f i) ∧ Bounded s n C (g i) ∧
      Bounded s n (C*δ i) (f i-g i) := by
  have hb (k : Fin (n+1)) := h.bound k (Nat.le_of_lt_succ k.isLt)
  choose A hA ha hb hd using hb
  let C := ∑ k, A k
  have hC (j : Fin (n+1)) : A j ≤ C :=
    Finset.single_le_sum (fun k _ ↦ hA k) (Finset.mem_univ j)
  refine ⟨C,Finset.sum_nonneg (fun k _ ↦ hA k),?_⟩
  intro i
  refine ⟨⟨h.left i,fun k hk x hx ↦ (ha ⟨k,Nat.lt_succ_of_le hk⟩ i x hx).trans (hC _)⟩,
    ⟨h.right i,fun k hk x hx ↦ (hb ⟨k,Nat.lt_succ_of_le hk⟩ i x hx).trans (hC _)⟩,
    ⟨(h.left i).sub (h.right i),?_⟩⟩
  intro k hk x hx
  rw [iteratedFDerivWithin_sub_apply (((h.left i).of_le (by exact_mod_cast hk)) x hx)
    (((h.right i).of_le (by exact_mod_cast hk)) x hx) hs hx,← dist_eq_norm]
  let j : Fin (n+1) := ⟨k,Nat.lt_succ_of_le hk⟩
  exact (hd j i x x hx hx).trans (by
    rw [dist_self,add_zero]
    exact mul_le_mul_of_nonneg_right (hC j) (δ i).coe_nonneg)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G] in
theorem Close.pull {t : Set G} {r r₀ : ι → G → E} (h : Close δ s f g)
    (hm : ∀ i, MapsTo (r i) t s) (hm₀ : ∀ i, MapsTo (r₀ i) t s)
    {K : ℝ} (hK : 0 ≤ K)
    (hr : ∀ i x y, x ∈ t → y ∈ t → dist (r i x) (r₀ i y) ≤ K * (δ i + dist x y)) :
    Close δ t (fun i x ↦ f i (r i x)) (fun i x ↦ g i (r₀ i x)) := by
  obtain ⟨C,hC,ha,hb,hd⟩ := h
  have hck : C ≤ C*(1+K) := le_mul_of_one_le_right hC (by linarith)
  refine ⟨C*(1+K),by positivity,
    fun i _ hx ↦ (ha i _ (hm i hx)).trans hck,fun i _ hx ↦ (hb i _ (hm₀ i hx)).trans hck,?_⟩
  intro i x y hx hy
  apply (hd i _ _ (hm i hx) (hm₀ i hy)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [hr i x y hx hy,dist_nonneg (x := x) (y := y)]) hC

theorem Jets.precomp {t : Set G} (h : Jets δ s n f g) (hs : UniqueDiffOn ℝ s)
    (ht : UniqueDiffOn ℝ t) (P : G →L[ℝ] E) (hm : MapsTo P t s) :
    Jets δ t n (fun i x ↦ f i (P x)) (fun i x ↦ g i (P x)) := by
  have hc := h.base.pull (fun _ ↦ hm) (fun _ ↦ hm) (norm_nonneg P)
    (fun i x y _ _ ↦ (P.lipschitzWith.dist_le_mul x y).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (δ i).coe_nonneg) (norm_nonneg P)))
  induction n generalizing F with
  | zero =>
    exact zero hc (fun i ↦ (h.left i).continuousOn.comp P.continuous.continuousOn hm)
      (fun i ↦ (h.right i).continuousOn.comp P.continuous.continuousOn hm)
  | succ n ih =>
    have hd := h.deriv hs
    have hd' := ih hd (hd.base.pull (fun _ ↦ hm) (fun _ ↦ hm) (norm_nonneg P)
      (fun i x y _ _ ↦ (P.lipschitzWith.dist_le_mul x y).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (δ i).coe_nonneg) (norm_nonneg P))))
    exact step ht hc (hd'.comp (const ht P) ht)
      (fun i x hx ↦ (h.has i _ (hm hx)).1.comp x P.hasFDerivWithinAt hm)
      (fun i x hx ↦ (h.has i _ (hm hx)).2.comp x P.hasFDerivWithinAt hm)


open LevelGraph

variable {a b : ℝ} {p : ℝ → ℝ}

abbrev Slab (a b : ℝ) : Set (Plane × ℝ) := univ ×ˢ Icc a b
abbrev Sheet (a b : ℝ) := Band (univ : Set Plane) a b

/-- The inverse estimate is proved from the displacement below. Its
successive derivatives are compared by propagating the linearizations. -/
structure Comparison (δ : ι → ℝ≥0) (n : ℕ) (A B : ι → Sheet a b) : Prop where
  width : a < b
  small : ∀ i, (A i).K ≤ 1/2 ∧ (B i).K ≤ 1/2
  shift : ∃ K : ℝ, 0 ≤ K ∧ ∀ i x y, dist ((A i).invY x) ((B i).invY y) ≤ K * (δ i + dist x y)
  jets : Jets δ (Slab a b) n (fun i ↦ (A i).A) (fun i ↦ (B i).A)

theorem invertible {A : ι → Sheet a b} (ha : ∀ i, (A i).K ≤ 1/2) :
    InvertibleBounded (Slab a b) (fun i z ↦ 1-((A i).A z).comp (inr ℝ Plane ℝ)) := by
  intro i z hz
  let L := ((A i).A z).comp (inr ℝ Plane ℝ)
  have hL : ‖L‖ ≤ 1/2 := ((A i).bound z hz).trans (by exact_mod_cast ha i)
  have hu : IsUnit (1-L) := IsUnit.one_sub_of_norm_lt_one (by linarith)
  let P := Ring.inverse (1-L)
  have hp : P * (1-L) = 1 := Ring.inverse_mul_cancel _ hu
  rw [mul_sub,mul_one] at hp
  have ht : ‖P‖ ≤ ‖P - P*L‖ + ‖P*L‖ := norm_le_norm_sub_add _ _
  rw [hp,norm_one] at ht
  have hb := (norm_mul_le P L).trans (mul_le_mul_of_nonneg_left hL (norm_nonneg _))
  exact ⟨hu,show ‖P‖ ≤ 2 by linarith⟩

omit [NormedSpace ℝ E] in
theorem Close.smul {p q : ι → E → ℝ} (hp : Close δ s p q) (h : Close δ s f g) :
    Close δ s (fun i x ↦ p i x • f i x) (fun i x ↦ q i x • g i x) :=
  hp.bilinear h (lsmul ℝ ℝ)

theorem Close.post {R S : ι → Plane → ℝ}
    (h : ∃ K : ℝ, 0 ≤ K ∧ ∀ i x y, dist (R i x) (S i y) ≤ K * (δ i + dist x y))
    (hp : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖p x‖ ≤ M)
    (hd : ∃ L : ℝ, 0 ≤ L ∧ ∀ x, HasDerivAt p (deriv p x) x ∧ ‖deriv p x‖ ≤ L) :
    Close δ univ (fun i x ↦ p (R i x)) (fun i x ↦ p (S i x)) := by
  obtain ⟨K,hK,h⟩ := h
  obtain ⟨M,hM,hp⟩ := hp
  obtain ⟨L,hL,hd⟩ := hd
  refine ⟨max M (L*K),by positivity,fun _ _ _ ↦ (hp _).trans (le_max_left ..),
    fun _ _ _ ↦ (hp _).trans (le_max_left ..),?_⟩
  intro i x y _ _
  have h₁ := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun x _ ↦ (hd x).1.differentiableAt) (fun x _ ↦ (hd x).2)
    (mem_univ (S i y)) (mem_univ (R i x))
  rw [← dist_eq_norm,← dist_eq_norm] at h₁
  apply h₁.trans
  exact (mul_le_mul_of_nonneg_left (h i x y) hL).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))

theorem bounded_support (hp : Continuous p) (hc : HasCompactSupport p) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖p x‖ ≤ M := by
  obtain ⟨M,hM⟩ := hc.isCompact.exists_bound_of_continuousOn hp.continuousOn
  refine ⟨max 0 M,le_max_left ..,fun x ↦ ?_⟩
  by_cases h : x ∈ tsupport p
  · exact (hM x h).trans (le_max_right ..)
  · rw [image_eq_zero_of_notMem_tsupport h,norm_zero]
    exact le_max_left ..

namespace Comparison

variable {A B : ι → Sheet a b} (h : Comparison δ n A B)
include h

omit h in
theorem down (h : Comparison δ (n+1) A B) : Comparison δ n A B :=
  ⟨h.width,h.small,h.shift,h.jets.down⟩

theorem unique : UniqueDiffOn ℝ (Slab a b) :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Icc h.width)

theorem linearization :
    Jets δ (Slab a b) n (fun i z ↦ FlowImplicit.linearization ((A i).A z))
      (fun i z ↦ FlowImplicit.linearization ((B i).A z)) := by
  have r := h.jets.comp (Jets.const h.unique (inr ℝ Plane ℝ)) h.unique
  have l := h.jets.comp (Jets.const h.unique (inl ℝ Plane ℝ)) h.unique
  have d := (Jets.const h.unique (1 : ℝ →L[ℝ] ℝ)).add (r.neg h.unique) h.unique
  exact (d.inv h.unique (invertible (A := A) (fun i ↦ (h.small i).1))
    (invertible (A := B) (fun i ↦ (h.small i).2))).comp l h.unique

theorem tangent :
    Jets δ (Slab a b) n (fun i ↦ (A i).tangentLift) (fun i ↦ (B i).tangentLift) :=
  (Jets.const h.unique (inl ℝ Plane ℝ)).add
    ((Jets.const h.unique (inr ℝ Plane ℝ)).comp h.linearization h.unique) h.unique

omit [NormedSpace ℝ F] in
theorem atLabel {f g : ι → Plane × ℝ → F} (hf : Close δ (Slab a b) f g) :
    Close δ univ (fun i x ↦ f i ((A i).atLabel x)) (fun i x ↦ g i ((B i).atLabel x)) := by
  obtain ⟨K,hK,hη⟩ := h.shift
  refine hf.pull (fun i _ hx ↦ (A i).atLabel_mem hx) (fun i _ hx ↦ (B i).atLabel_mem hx)
    (show 0 ≤ 1+K by positivity) ?_
  intro i x y _ _
  rw [Prod.dist_eq]
  have hp : dist ((A i).clip ((A i).invY x)) ((B i).clip ((B i).invY y)) ≤
      dist ((A i).invY x) ((B i).invY y) := by
    simpa only [NNReal.coe_one,one_mul] using!
      (LipschitzWith.projIcc h.width.le).dist_le_mul ((A i).invY x) ((B i).invY y)
  exact max_le (show dist x y ≤ _ by nlinarith [(δ i).coe_nonneg,dist_nonneg (x := x) (y := y)])
    ((hp.trans (hη i x y)).trans (by nlinarith [(δ i).coe_nonneg,dist_nonneg (x := x) (y := y)]))

theorem weighted_base {f g : ι → Plane × ℝ → F} (hp : ContDiff ℝ ∞ p)
    (hs : ∀ y, y ∉ interior (Icc a b) → p y = 0)
    (hf : Close δ (Slab a b) f g) :
    Close δ univ (fun i ↦ (A i).weighted p (f i)) (fun i ↦ (B i).weighted p (g i)) := by
  have hc : HasCompactSupport p := HasCompactSupport.of_support_subset_isCompact
    (show IsCompact (Icc a b) from isCompact_Icc)
    (fun y hy ↦ by_contra fun h ↦ hy (hs y (fun hz ↦ h (interior_subset hz))))
  obtain ⟨L,hL,hd⟩ := bounded_support (contDiff_infty_iff_deriv.mp hp).2.continuous hc.deriv
  exact (Close.post h.shift (bounded_support hp.continuous hc)
    ⟨L,hL,fun x ↦ ⟨((contDiff_infty_iff_deriv.mp hp).1 x).hasDerivAt,hd x⟩⟩).smul (h.atLabel hf)

theorem weighted {f g : ι → Plane × ℝ → F} (hp : ContDiff ℝ ∞ p)
    (hs : ∀ y, y ∉ interior (Icc a b) → p y = 0)
    (hf : Jets δ (Slab a b) n f g) :
    Jets δ univ n (fun i ↦ (A i).weighted p (f i)) (fun i ↦ (B i).weighted p (g i)) := by
  induction n generalizing F p with
  | zero =>
    exact Jets.zero (h.weighted_base hp hs hf.base)
      (fun i ↦ ((A i).weighted_smooth uniqueDiffOn_univ h.width 0 (h.jets.left i)
        hp hs (hf.left i)).continuousOn)
      (fun i ↦ ((B i).weighted_smooth uniqueDiffOn_univ h.width 0 (h.jets.right i)
        hp hs (hf.right i)).continuousOn)
  | succ n ih =>
    have h₁ := (hf.deriv h.unique).comp h.down.tangent h.unique
    have h₂ := h.down.linearization.bilinear hf.down h.unique (smulRightL ℝ ℝ ℝ Plane F)
    have hw := (ih h.down hp hs h₁).add (ih h.down (contDiff_infty_iff_deriv.mp hp).2
      (support_deriv isClosed_Icc hp hs) h₂) uniqueDiffOn_univ
    exact Jets.step uniqueDiffOn_univ (h.weighted_base hp hs hf.base) hw
      (fun i _ hx ↦ (A i).weighted_deriv hx hp hs ((hf.left i).differentiableOn (by simp)))
      (fun i _ hx ↦ (B i).weighted_deriv hx hp hs ((hf.right i).differentiableOn (by simp)))

theorem levels_base (hp : Continuous p)
    (hs : ∀ y, y ∉ interior (Icc a b) → p y = 0) :
    Close δ univ (fun i ↦ levels (A i).H p) (fun i ↦ levels (B i).H p) := by
  have hs' (y) (hy : y ∉ Icc a b) := hs y (fun h ↦ hy (interior_subset h))
  have hc : HasCompactSupport p := HasCompactSupport.of_support_subset_isCompact
    (show IsCompact (Icc a b) from isCompact_Icc)
    (fun y hy ↦ by_contra fun h ↦ hy (hs' y h))
  have hi := hp.integrable_of_hasCompactSupport hc (μ := volume)
  obtain ⟨L,hL,hd⟩ := bounded_support hp hc
  have h₁ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖tail p x‖ ≤ M := by
    refine ⟨∫ x, ‖p x‖,integral_nonneg (fun _ ↦ norm_nonneg _),fun x ↦ ?_⟩
    exact (norm_integral_le_integral_norm _).trans (setIntegral_le_integral hi.norm
      (Filter.Eventually.of_forall fun x ↦ norm_nonneg (p x)))
  have h₂ (x) : HasDerivAt (tail p) (deriv (tail p) x) x ∧ ‖deriv (tail p) x‖ ≤ L := by
    rw [(tail_deriv hi hp x).deriv,norm_neg]
    exact ⟨tail_deriv hi hp x,hd _⟩
  exact (Close.post h.shift h₁ ⟨L,hL,h₂⟩).congr
    (fun i _ hx ↦ (A i).levels_eq hx hs') (fun i _ hx ↦ (B i).levels_eq hx hs')

/-- The differentiated primitives satisfy the same comparison on the
entire plane, whether the two inverses are inside their bands or not. -/
theorem levels_jets (hp : ContDiff ℝ ∞ p)
    (hs : ∀ y, y ∉ interior (Icc a b) → p y = 0) :
    Jets δ univ (n+1) (fun i ↦ levels (A i).H p) (fun i ↦ levels (B i).H p) := by
  have hc : HasCompactSupport p := HasCompactSupport.of_support_subset_isCompact
    (show IsCompact (Icc a b) from isCompact_Icc)
    (fun y hy ↦ by_contra fun h ↦ hy (hs y (fun hz ↦ h (interior_subset hz))))
  have hi := hp.continuous.integrable_of_hasCompactSupport hc (μ := volume)
  exact Jets.step uniqueDiffOn_univ (h.levels_base hp.continuous hs)
    (h.weighted hp.neg (fun y hy ↦ by simp [hs y hy]) h.linearization)
    (fun i _ hx ↦ (A i).levels_deriv hx hi hp.continuous hs)
    (fun i _ hx ↦ (B i).levels_deriv hx hi hp.continuous hs)

end Comparison

section Construction

/-- Spatial graph functions are already expressed in (X,y) coordinates,
so the physical scale has been paid in their C^m estimates. -/
def strip (a b : ℝ) : Set Plane := univ ×ˢ Icc a b

def projection : Plane × ℝ →L[ℝ] Plane :=
  ((fst ℝ ℝ ℝ).comp (fst ℝ Plane ℝ)).prod (snd ℝ Plane ℝ)

def height : Plane × ℝ →L[ℝ] ℝ := (snd ℝ ℝ ℝ).comp (fst ℝ Plane ℝ)

def displacement (f : Plane → ℝ) (z : Plane × ℝ) := height z - f (projection z)

theorem project : MapsTo projection (Slab a b) (strip a b) :=
  fun _ hz ↦ ⟨trivial,hz.2⟩

theorem unique_strip (hab : a < b) : UniqueDiffOn ℝ (strip a b) :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hab)

structure Regular (a b : ℝ) (f : Plane → ℝ) : Prop where
  width : a < b
  smooth : ContDiffOn ℝ 1 f (strip a b)
  small : ∀ x ∈ strip a b, ‖fderivWithin ℝ f (strip a b) x‖ ≤ 1/2

variable {r : Plane → ℝ}

theorem Bounded.first {K : ℝ} (h : Bounded (strip a b) (n+1) K r)
    (hab : a < b) (x : Plane) (hx : x ∈ strip a b) :
    ‖fderivWithin ℝ r (strip a b) x‖ ≤ K := by
  have he := h.bound 1 (Nat.succ_le_succ (Nat.zero_le _)) x hx
  rwa [← norm_iteratedFDerivWithin_fderivWithin (n := 0) (unique_strip hab) hx,
    norm_iteratedFDerivWithin_zero] at he

def band (h : Regular a b r) : Sheet a b where
  le := h.width.le
  H := displacement r
  A := fun z ↦ height + -((fderivWithin ℝ r (strip a b) (projection z)).comp projection)
  smooth := continuousOn_const.add (((h.smooth.continuousOn_fderivWithin
    (unique_strip h.width) le_rfl).comp projection.continuous.continuousOn project).clm_comp
      continuousOn_const).neg
  deriv := by
    intro z hz
    exact height.hasFDerivWithinAt.sub
      (((h.smooth.differentiableOn one_ne_zero _ (project hz)).hasFDerivWithinAt).comp z
        projection.hasFDerivWithinAt project)
  K := 1/2
  small := by norm_num
  bound := by
    intro z hz
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    let D := fderivWithin ℝ r (strip a b) (projection z)
    change ‖(0:ℝ) + -(D (0,v))‖ ≤ _
    rw [zero_add,norm_neg]
    simpa using (D.le_opNorm (0,v)).trans
      (mul_le_mul_of_nonneg_right (h.small _ (project hz)) (norm_nonneg _))

/-- This is the actual closed image, including the two moving edges. -/
theorem band_image (h : Regular a b r) :
    (band h).sheet = (fun z : Plane ↦ (z.1,z.2+r z)) '' strip a b := by
  ext x
  rw [(band h).in_sheet trivial]
  constructor
  · rintro ⟨y,hy,he⟩
    refine ⟨(x.1,y),⟨trivial,hy⟩,?_⟩
    change x.2 - r (x.1,y) = y at he
    exact Prod.ext rfl (sub_eq_iff_eq_add.mp he).symm
  · rintro ⟨z,hz,rfl⟩
    exact ⟨z.2,hz.2,show z.2+r z-r z=z.2 by ring⟩

theorem unique_sheet (h : Regular a b r) : UniqueDiffOn ℝ (band h).sheet := by
  let L : ℝ →L[ℝ] Plane := inr ℝ ℝ ℝ
  let D := fun z ↦ L.comp (fderivWithin ℝ r (strip a b) z)
  rw [band_image]
  refine (unique_strip h.width).image (f' := fun z ↦ 1+D z) ?_ ?_
  · intro z hz
    have he : (fun z : Plane ↦ (z.1,z.2+r z)) = fun z ↦ z + L (r z) := by
      funext z
      ext <;> simp [L]
    rw [he]
    exact (hasFDerivWithinAt_id (𝕜 := ℝ) z (strip a b)).add
      (L.hasFDerivAt.comp_hasFDerivWithinAt z
        (h.smooth.differentiableOn one_ne_zero _ hz).hasFDerivWithinAt)
  · intro z hz
    have hD : ‖D z‖ ≤ 1/2 := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
      intro y
      simpa [D,L] using ((fderivWithin ℝ r (strip a b) z).le_opNorm y).trans
        (mul_le_mul_of_nonneg_right (h.small z hz) (norm_nonneg _))
    have hu : IsUnit (1 + D z) := by
      rw [← sub_neg_eq_add]
      exact IsUnit.one_sub_of_norm_lt_one (by rw [norm_neg]; linarith)
    apply Function.Surjective.denseRange
    intro w
    exact ⟨Ring.inverse (1+D z) w,congrArg (fun T : Plane →L[ℝ] Plane ↦ T w)
      (Ring.mul_inverse_cancel _ hu)⟩

variable {R S : ι → Plane → ℝ} {m : ℕ}

/-- The only smallness thresholds needed at t₀ are 1/4 for the background
and 1/4 for the error. Constants are independent of the horizontal scale. -/
structure Data (δ : ι → ℝ≥0) (m : ℕ) (a b : ℝ) (R S : ι → Plane → ℝ) : Prop where
  width : a < b
  small : ∀ i, δ i ≤ 1/4
  background : ∀ i, Bounded (strip a b) (m+1) (1/4) (S i)
  error : ∀ i, Bounded (strip a b) m (δ i) (R i-S i)

namespace Data

variable (h : Data δ (n+1) a b R S)
include h

theorem jets : Jets δ (strip a b) (n+1) R S :=
  Jets.of_difference (unique_strip h.width) (convex_univ.prod (convex_Icc ..))
    (fun i ↦ (h.small i).trans (by exact_mod_cast (show (1:ℝ)/4 ≤ 1 by norm_num))) (by norm_num) h.background h.error

theorem right (i) : Regular a b (S i) :=
  ⟨h.width,(h.jets.right i).of_le (by simp),
    fun x hx ↦ ((h.background i).first h.width x hx).trans (by norm_num)⟩

theorem left (i) : Regular a b (R i) := by
  refine ⟨h.width,(h.jets.left i).of_le (by simp),fun z hz ↦ ?_⟩
  have he := (h.error i).first h.width z hz
  rw [fderivWithin_sub (unique_strip h.width z hz)
    ((h.jets.left i).differentiableOn (by simp) _ hz)
    ((h.jets.right i).differentiableOn (by simp) _ hz)] at he
  have hd : (δ i : ℝ) ≤ 1/4 := by exact_mod_cast h.small i
  exact (norm_le_norm_sub_add _ _).trans
    ((add_le_add he ((h.background i).first h.width z hz)).trans (by linarith))

theorem shift :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i x y, dist ((band (h.left i)).invY x) ((band (h.right i)).invY y)
      ≤ K * (δ i + dist x y) := by
  obtain ⟨C,hC,_,_,hc⟩ := h.jets.base
  refine ⟨2*(1+C),by positivity,?_⟩
  intro i x y
  let A := band (h.left i)
  let B := band (h.right i)
  let v := A.clip (A.invY x)
  have hv := A.clip_mem (A.invY x)
  have hd := (B.contract (u := y) trivial).dist_le_of_fixedPoint (A.invY x)
    (y := B.invY y) (B.fixed trivial)
  have h₁ : dist (A.invY x) (B.extH (y,A.invY x)) ≤ (1+C)*(δ i+dist x y) := by
    have hh : x.2 - R i (x.1,v) = A.invY x := A.fixed trivial
    change dist (A.invY x) (y.2 - S i (y.1,v)) ≤ _
    rw [← hh]
    have he := hc i (x.1,v) (y.1,v) ⟨trivial,hv⟩ ⟨trivial,hv⟩
    rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg] at he
    refine (dist_sub_sub_le _ _ _ _).trans ?_
    rw [Prod.dist_eq] at *
    exact (add_le_add (le_max_right _ _) he).trans (by
      nlinarith [(δ i).coe_nonneg,le_max_left (dist x.1 y.1) (dist x.2 y.2)])
  change _ ≤ _ / (1-((1/2 : ℝ≥0):ℝ)) at hd
  norm_num at hd
  change dist (A.invY x) (B.invY y) ≤ _
  linarith

theorem compare : Comparison δ n (fun i ↦ band (h.left i)) (fun i ↦ band (h.right i)) := by
  have hs : UniqueDiffOn ℝ (Slab a b) := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc h.width)
  have hu := unique_strip h.width
  have hd := (h.jets.deriv hu).precomp hu hs projection project
  exact ⟨h.width,fun _ ↦ ⟨le_rfl,le_rfl⟩,h.shift,
    (Jets.const hs height).add ((hd.comp (Jets.const hs projection) hs).neg hs) hs⟩

end Data
end Construction
section InverseSheets

theorem atLabel_sheet (A : Sheet a b) (x : Plane) (hx : x ∈ A.sheet) :
    HasFDerivWithinAt A.atLabel (A.tangentLift (A.atLabel x)) A.sheet x := by
  have h := (hasFDerivWithinAt_id (𝕜 := ℝ) x A.sheet).prodMk (A.sheet_deriv hx)
  have e : A.tangentLift (A.atLabel x) =
      (ContinuousLinearMap.id ℝ Plane).prod (FlowImplicit.linearization (A.lin x)) := by
    apply ContinuousLinearMap.ext
    intro v
    simp [Band.tangentLift,Band.atLabel,Band.lin]
  rw [e]
  exact h.congr' (fun y hy ↦ by simp [Band.atLabel,A.clip_eq hy.2]) hx

theorem sheet_chain (A : Sheet a b) (hs : UniqueDiffOn ℝ A.sheet)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M : Plane × ℝ → F} (hM : DifferentiableOn ℝ M (Slab a b)) :
    EqOn (fderivWithin ℝ (fun x ↦ M (A.atLabel x)) A.sheet)
      (fun x ↦ (fderivWithin ℝ M (Slab a b) (A.atLabel x)).comp
        (A.tangentLift (A.atLabel x))) A.sheet := by
  intro x hx
  exact ((hM _ (A.atLabel_mem hx.1)).hasFDerivWithinAt.comp x (atLabel_sheet A x hx)
    (fun _ hy ↦ A.atLabel_mem hy.1)).fderivWithin (hs x hx)

namespace Comparison

variable {A B : ι → Sheet a b} (h : Comparison δ n A B)
include h

/-- Comparison on two different moving closed sheets. The labels can be
at their respective endpoints and the points need not coincide. -/
theorem pull_sheet (hA : ∀ i, UniqueDiffOn ℝ (A i).sheet)
    (hB : ∀ i, UniqueDiffOn ℝ (B i).sheet) {P Q : ι → Plane × ℝ → F}
    (hp : Jets δ (Slab a b) n P Q) (k : ℕ) (hk : k ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i x y, x ∈ (A i).sheet → y ∈ (B i).sheet →
      dist (iteratedFDerivWithin ℝ k (fun z ↦ P i ((A i).atLabel z)) (A i).sheet x)
        (iteratedFDerivWithin ℝ k (fun z ↦ Q i ((B i).atLabel z)) (B i).sheet y) ≤
      C * (δ i + dist x y) := by
  induction n generalizing F k with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hk
    obtain ⟨C,hC,_,_,hc⟩ := h.atLabel hp.base
    exact ⟨C,hC,fun i x y _ _ ↦ by
      rw [dist_iteratedFDerivWithin_zero]; exact hc i x y trivial trivial⟩
  | succ n ih =>
    cases k with
    | zero =>
      obtain ⟨C,hC,_,_,hc⟩ := h.atLabel hp.base
      exact ⟨C,hC,fun i x y _ _ ↦ by
        rw [dist_iteratedFDerivWithin_zero]; exact hc i x y trivial trivial⟩
    | succ k =>
      have hg := (hp.deriv h.unique).comp h.down.tangent h.unique
      obtain ⟨C,hC,hg⟩ := ih h.down hg k (Nat.le_of_succ_le_succ hk)
      refine ⟨C,hC,fun i x y hx hy ↦ ?_⟩
      rw [iteratedFDerivWithin_succ_eq_comp_right (hA i) hx,
        iteratedFDerivWithin_succ_eq_comp_right (hB i) hy,Function.comp_apply,Function.comp_apply,
        LinearIsometryEquiv.dist_map,
        iteratedFDerivWithin_congr
          (sheet_chain (A i) (hA i) ((hp.left i).differentiableOn (by simp))) hx,
        iteratedFDerivWithin_congr
          (sheet_chain (B i) (hB i) ((hp.right i).differentiableOn (by simp))) hy]
      exact hg i x y hx hy

theorem inverse (hA : ∀ i, UniqueDiffOn ℝ (A i).sheet)
    (hB : ∀ i, UniqueDiffOn ℝ (B i).sheet) (k : ℕ) (hk : k ≤ n+1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i x y, x ∈ (A i).sheet → y ∈ (B i).sheet →
      dist (iteratedFDerivWithin ℝ k (A i).invY (A i).sheet x)
        (iteratedFDerivWithin ℝ k (B i).invY (B i).sheet y) ≤
      C * (δ i + dist x y) := by
  cases k with
  | zero =>
    obtain ⟨C,hC,hη⟩ := h.shift
    exact ⟨C,hC,fun i x y _ _ ↦ by rw [dist_iteratedFDerivWithin_zero]; exact hη i x y⟩
  | succ k =>
    obtain ⟨C,hC,hg⟩ := h.pull_sheet hA hB h.linearization k (Nat.le_of_succ_le_succ hk)
    have hi (A : Sheet a b) (hs : UniqueDiffOn ℝ A.sheet) :
        EqOn (fderivWithin ℝ A.invY A.sheet)
          (fun z ↦ FlowImplicit.linearization (A.A (A.atLabel z))) A.sheet :=
      fun x hx ↦ (A.sheet_deriv hx).fderivWithin (hs x hx)
    refine ⟨C,hC,fun i x y hx hy ↦ ?_⟩
    rw [iteratedFDerivWithin_succ_eq_comp_right (hA i) hx,
      iteratedFDerivWithin_succ_eq_comp_right (hB i) hy,Function.comp_apply,Function.comp_apply,
      LinearIsometryEquiv.dist_map,iteratedFDerivWithin_congr (hi _ (hA i)) hx,
      iteratedFDerivWithin_congr (hi _ (hB i)) hy]
    exact hg i x y hx hy

end Comparison

/-- In particular the vertical inverse has C^m difference O(δ)
on overlap, without ever extending the graph across a boundary. -/
theorem Data.inverse {R S : ι → Plane → ℝ} (h : Data δ (n+1) a b R S)
    (k : ℕ) (hk : k ≤ n+1) :
    let A := fun i ↦ band (h.left i)
    let B := fun i ↦ band (h.right i)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i x y, x ∈ (A i).sheet → y ∈ (B i).sheet →
      dist (iteratedFDerivWithin ℝ k (A i).invY (A i).sheet x)
        (iteratedFDerivWithin ℝ k (B i).invY (B i).sheet y) ≤
      C * (δ i + dist x y) :=
  h.compare.inverse (fun i ↦ unique_sheet (h.left i)) (fun i ↦ unique_sheet (h.right i)) k hk

end InverseSheets

section TwoBands

variable {e : ℝ} {R S : ι → Plane → ℝ}

/-- The terminal scalar with horizontal rescaling already applied. -/
def scalar (p : ℝ → ℝ) (r : Plane → ℝ) := levels (displacement r) p

def rescale (Z : LevelGraph.Point → ℝ) (t l : ℝ) (u : Plane) := Z ((t,l*u.1),u.2)

theorem scalar_eq (p : ℝ → ℝ) (Z : LevelGraph.Point → ℝ) (t : ℝ) (lam : ℝ → ℝ) :
    scalar p (rescale Z t (lam t)) = LevelVelocity.slice (W p lam Z) t := by
  funext z
  rfl

theorem split_integrable {r : Plane → ℝ} (h : Regular a b r) (hp : Integrable p)
    (hs : ∀ y, y ∉ Icc a b → p y = 0) (z : Plane) :
    Integrable ({y | displacement r (z,y) < y}.indicator p) := by
  let A := band h
  refine (hp.indicator (measurableSet_Ioi (a := A.invY z))).congr
    (Filter.Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ Icc a b
  · change (Ioi (A.invY z)).indicator p y = {v | A.H (z,v)<v}.indicator p y
    simp only [indicator,mem_Ioi,mem_ofPred_eq,A.threshold_iff trivial hy]
  · simp [indicator,hs y hy]

theorem split_scalar {r : Plane → ℝ} (ha : Regular (1-e) (1+e) r)
    (hb : Regular (-1-e) (-1+e) r) (hp : Continuous p)
    (hs : (plus e).indicator p + (minus e).indicator p = p) :
    scalar ((plus e).indicator p) r + scalar ((minus e).indicator p) r = scalar p r := by
  have h₁ (z) := split_integrable (p := (plus e).indicator p) ha
    ((integrable_indicator_iff (show MeasurableSet (plus e) from measurableSet_Icc)).mpr
      hp.integrableOn_Icc) (fun _ hy ↦ indicator_of_notMem hy _) z
  have h₂ (z) := split_integrable (p := (minus e).indicator p) hb
    ((integrable_indicator_iff (show MeasurableSet (minus e) from measurableSet_Icc)).mpr
      hp.integrableOn_Icc) (fun _ hy ↦ indicator_of_notMem hy _) z
  funext z
  simp only [Pi.add_apply,scalar,levels]
  rw [← integral_add' (h₁ z) (h₂ z),← indicator_add',hs]

theorem two_bands (h : Data δ (n+1) (1-e) (1+e) R S)
    (h' : Data δ (n+1) (-1-e) (-1+e) R S) (he : e ≤ 1/10)
    (hp : ContDiff ℝ ∞ p)
    (hs : ∀ y, y ∉ interior (plus e) ∪ interior (minus e) → p y = 0) :
    Jets δ univ (n+1) (fun i ↦ scalar p (R i)) (fun i ↦ scalar p (S i)) := by
  have hd : Disjoint (plus e) (minus e) := by
    refine Set.disjoint_left.mpr ?_
    intro y hy hz
    linarith [show 1-e ≤ y from hy.1,show y ≤ -1+e from hz.2]
  have heq : (plus e).indicator p + (minus e).indicator p = p := by
    rw [Pi.add_def,← indicator_union_of_disjoint hd]
    ext y
    by_cases hy : y ∈ plus e ∪ minus e
    · exact indicator_of_mem hy _
    · rw [indicator_of_notMem hy]
      exact (hs y (fun h' ↦ hy (h'.elim (fun h ↦ Or.inl (interior_subset h))
        (fun h ↦ Or.inr (interior_subset h))))).symm
  have h₁ : Jets δ univ (n+1) (fun i ↦ scalar ((plus e).indicator p) (R i))
      (fun i ↦ scalar ((plus e).indicator p) (S i)) := by
    apply h.compare.levels_jets (smooth_part isClosed_Icc isClosed_Icc hd heq hp)
    intro y hy
    by_cases hℓ : y ∈ plus e
    · change (plus e).indicator p y = 0
      rw [indicator_of_mem hℓ]
      exact hs y (fun h ↦ h.elim hy (fun h ↦ Set.disjoint_left.mp hd hℓ (interior_subset h)))
    · exact indicator_of_notMem hℓ _
  have h₂ : Jets δ univ (n+1) (fun i ↦ scalar ((minus e).indicator p) (R i))
      (fun i ↦ scalar ((minus e).indicator p) (S i)) := by
    apply h'.compare.levels_jets
      (smooth_part isClosed_Icc isClosed_Icc hd.symm ((add_comm _ _).trans heq) hp)
    intro y hy
    by_cases hℓ : y ∈ minus e
    · change (minus e).indicator p y = 0
      rw [indicator_of_mem hℓ]
      exact hs y (fun h ↦ h.elim (fun h ↦ Set.disjoint_left.mp hd (interior_subset h) hℓ) hy)
    · exact indicator_of_notMem hℓ _
  have he₁ : (fun i ↦ scalar ((plus e).indicator p) (R i) +
      scalar ((minus e).indicator p) (R i)) = fun i ↦ scalar p (R i) :=
    funext fun i ↦ split_scalar (h.left i) (h'.left i) hp.continuous heq
  have he₂ : (fun i ↦ scalar ((plus e).indicator p) (S i) +
      scalar ((minus e).indicator p) (S i)) = fun i ↦ scalar p (S i) :=
    funext fun i ↦ split_scalar (h.right i) (h'.right i) hp.continuous heq
  rw [← he₁,← he₂]
  exact h₁.add h₂ uniqueDiffOn_univ

def domain (e : ℝ) : Set Plane := univ ×ˢ bands e

/-- Index all choices of graphs simultaneously to make dependence of
the comparison constant on only the front and order explicit. -/
structure Terminal (e : ℝ) (m : ℕ) where
  R : Plane → ℝ
  S : Plane → ℝ
  δ : ℝ≥0
  small : δ ≤ 1/4
  background : Bounded (domain e) (m+1) (1/4) S
  error : Bounded (domain e) m δ (R-S)

theorem terminal_data {m : ℕ} (he : 0 < e) (hab : a < b) (hs : Icc a b ⊆ bands e) :
    Data (Terminal.δ (e := e) (m := m)) m a b Terminal.R Terminal.S := by
  have hu : UniqueDiffOn ℝ (domain e) := uniqueDiffOn_univ.prod (unique_bands he)
  have hsub : strip a b ⊆ domain e := fun _ h ↦ ⟨trivial,hs h.2⟩
  exact ⟨hab,Terminal.small,
    fun i ↦ i.background.mono hsub (unique_strip hab) hu,
    fun i ↦ i.error.mono hsub (unique_strip hab) hu⟩

/-- Uniform bound for the true terminal profiles and their difference,
in physical coordinates, with no support or derivative assumptions on
an extension of either graph. -/
theorem terminal (B : Weighted.Front) (he : B.ε ≤ 1/10) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℝ≥0, d ≤ 1/4 → ∀ R S : Plane → ℝ,
      Bounded (domain B.ε) (n+2) (1/4) S → Bounded (domain B.ε) (n+1) d (R-S) →
      Bounded univ (n+1) C (scalar (Weighted.p B) R) ∧
      Bounded univ (n+1) C (scalar (Weighted.p B) S) ∧
      Bounded univ (n+1) (C*d) (scalar (Weighted.p B) R-scalar (Weighted.p B) S) := by
  have h := two_bands
    (terminal_data (m := n+1) B.small.1 (by linarith [B.small.1] : 1-B.ε < 1+B.ε)
      subset_union_left)
    (terminal_data B.small.1 (by linarith [B.small.1] : -1-B.ε < -1+B.ε)
      subset_union_right) he (LevelVelocity.smooth_p B) (LevelVelocity.support_p B)
  obtain ⟨C,hC,hb⟩ := h.difference uniqueDiffOn_univ
  exact ⟨C,hC,fun d hd R S hs hr ↦ hb ⟨R,S,d,hd,hs,hr⟩⟩

end TwoBands
section Coordinates

variable {m : ℕ} {K : ℝ} {r : Plane → ℝ} {e : ℝ}

/-- Convert a tensor bound to a classical mixed partial bound, including
the top derivative when only finitely many derivatives are available. -/
theorem Bounded.coord (h : Bounded univ (m+1) K r) (i : Fin 2) :
    Bounded univ m K (Partials.coord i r) := by
  have hd : ContDiff ℝ m (fderiv ℝ r) :=
    (contDiffOn_univ.mp h.reg).fderiv_right (by simp)
  refine ⟨(hd.clm_apply contDiff_const).contDiffOn,?_⟩
  intro k hk z hz
  have he : ‖Module.Basis.finTwoProd ℝ i‖ = 1 := by fin_cases i <;> simp [Prod.norm_def]
  have hu := norm_iteratedFDeriv_clm_apply_const (x := z) (c := Module.Basis.finTwoProd ℝ i)
    hd.contDiffAt (n := k) (by exact_mod_cast hk)
  rw [he,one_mul,norm_iteratedFDeriv_fderiv] at hu
  rw [iteratedFDerivWithin_univ]
  exact hu.trans (by simpa only [iteratedFDerivWithin_univ] using (h.bound (k+1) (Nat.succ_le_succ hk) z hz))

theorem Bounded.iterate (h : Bounded univ m K r) (i : Fin 2) (k : ℕ) (hk : k ≤ m) :
    Bounded univ (m-k) K ((Partials.coord i)^[k] r) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h' := ih (by omega)
    rw [show m-k = m-(k+1)+1 by omega] at h'
    exact h'.coord i

theorem Bounded.mixed (h : Bounded univ m K r) (i j : ℕ) (hij : i+j ≤ m) (z : Plane) :
    |Partials.mixed i j r z| ≤ K := by
  have h' := ((h.iterate 1 j (by omega)).iterate 0 i (by omega)).bound 0 (Nat.zero_le _) z trivial
  simpa only [norm_iteratedFDerivWithin_zero,Real.norm_eq_abs,Partials.mixed] using h'

/-- The horizontal dilation in st:Zs0 acts only on X. -/
def dilation (L : ℝ) : Plane →L[ℝ] Plane := (L • fst ℝ ℝ ℝ).prod (snd ℝ ℝ ℝ)

theorem norm_dilation (L : ℝ) (hL : 1 ≤ L) : ‖dilation L‖ ≤ L := by
  have hp : 0 ≤ L := by linarith
  apply ContinuousLinearMap.opNorm_le_bound _ hp
  intro z
  change ‖(L*z.1,z.2)‖ ≤ _
  rw [Prod.norm_mk,norm_mul,Real.norm_of_nonneg hp]
  exact max_le (mul_le_mul_of_nonneg_left (norm_fst_le z) hp)
    ((norm_snd_le z).trans (le_mul_of_one_le_left (norm_nonneg _) hL))

theorem Bounded.dilate (h : Bounded (domain e) m K r) (he : 0 < e) (hK : 0 ≤ K)
    (L : ℝ) (hL : 1 ≤ L) :
    Bounded (domain e) m (K * L^m) (r ∘ dilation L) := by
  have hu : UniqueDiffOn ℝ (domain e) := uniqueDiffOn_univ.prod (unique_bands he)
  have heq : dilation L ⁻¹' domain e = domain e := by
    ext z
    exact ⟨fun h ↦ ⟨trivial,h.2⟩,fun h ↦ ⟨trivial,h.2⟩⟩
  have hv : UniqueDiffOn ℝ (dilation L ⁻¹' domain e) := by rwa [heq]
  refine ⟨h.reg.comp (dilation L).contDiff.contDiffOn (fun _ hx ↦ ⟨trivial,hx.2⟩),?_⟩
  intro k hk z hz
  have hz' : dilation L z ∈ domain e := ⟨trivial,hz.2⟩
  have hd := (dilation L).iteratedFDerivWithin_comp_right h.reg hu hv hz' (i := k)
    (by exact_mod_cast hk)
  rw [heq] at hd
  rw [hd]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_mul (h.bound k hk _ hz') ((pow_le_pow_left₀ (norm_nonneg _) (norm_dilation L hL) k).trans
    (pow_le_pow_right₀ hL hk)) (by positivity) hK

end Coordinates

/-- The physical time t₀ and λ(t₀)=Q^A in st:ut0. The background is
estimated at its own physical scale, as in st:slow, whereas the error
bound on the two original bands is the unscaled one in st:Zs0. -/
theorem st_ut0 (B : Weighted.Front) (he : B.ε ≤ 1/10) (n : ℕ) (A D : ℝ) (hA : 0 ≤ A) :
    ∃ D' : ℝ, ∀ Q err t : ℝ, 2 ≤ Q → 0 ≤ err →
      Q^(D + A*(n+1:ℕ)) * err ≤ 1/4 →
      ∀ (Z F : LevelGraph.Point → ℝ) (lam : ℝ → ℝ), lam t = Q^A →
      Bounded (domain B.ε) (n+2) (1/4) (rescale F t (lam t)) →
      Bounded (domain B.ε) (n+1) (Q^D * err) (rescale Z t 1 - rescale F t 1) →
      let W := LevelVelocity.slice (W (Weighted.p B) lam Z) t
      let Wb := LevelVelocity.slice (LevelGraph.W (Weighted.p B) lam F) t
      ContDiff ℝ (n+1) W ∧ ContDiff ℝ (n+1) Wb ∧ ∀ i j : ℕ, i+j ≤ n+1 →
        ∀ z : Plane, |Partials.mixed i j (W-Wb) z| ≤ Q^D' * err := by
  obtain ⟨C,hC,h⟩ := terminal B he n
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt C (show (1:ℝ) < 2 by norm_num)
  refine ⟨N + (D + A*(n+1:ℕ)),?_⟩
  intro Q err t hQ herr hsmall Z F lam hl hF hZ W Wb
  have hQ' : 0 < Q := by linarith
  have hL : 1 ≤ lam t := by rw [hl]; exact Real.one_le_rpow (by linarith) hA
  have hD : Q^D * err * (lam t)^(n+1) = Q^(D + A*(n+1:ℕ)) * err := by
    rw [hl,Real.rpow_add hQ',Real.rpow_mul hQ'.le,Real.rpow_natCast]
    ring
  have hLt : 0 < lam t := by linarith
  let d : ℝ≥0 := ⟨Q^D * err * (lam t)^(n+1),by positivity⟩
  have hd : d ≤ 1/4 := by
    have hh : (d : ℝ) ≤ 1/4 := hD.le.trans hsmall
    exact_mod_cast hh
  have hr : Bounded (domain B.ε) (n+1) d (rescale Z t (lam t) - rescale F t (lam t)) := by
    have heq : rescale Z t (lam t) - rescale F t (lam t) =
        (rescale Z t 1 - rescale F t 1) ∘ dilation (lam t) := by
      ext z
      simp [rescale,dilation]
    rw [heq]
    exact hZ.dilate B.small.1 (by positivity) _ hL
  obtain ⟨ha,hb,hc⟩ := h d hd _ _ hF hr
  rw [scalar_eq] at ha hb
  rw [scalar_eq,scalar_eq] at hc
  refine ⟨by simpa using contDiffOn_univ.mp ha.reg,
    by simpa using contDiffOn_univ.mp hb.reg,?_⟩
  intro i j hij z
  apply (hc.mixed i j hij z).trans
  have hn := hN.le.trans (pow_le_pow_left₀ (by norm_num) hQ N)
  rw [Real.rpow_add hQ',Real.rpow_natCast,mul_assoc]
  change C * (Q^D * err * (lam t)^(n+1)) ≤ _
  rw [hD]
  exact mul_le_mul_of_nonneg_right hn (by positivity)

section Mixed

open Module Partials
open scoped Topology

variable {U : Set Plane} {f : Plane → ℝ} {m : ℕ} {K : ℝ}

theorem smooth_coord_open (hs : IsOpen U) (h : ContDiffOn ℝ (m+1:ℕ) f U) (i : Fin 2) :
    ContDiffOn ℝ m (coord i f) U :=
  (h.fderiv_of_isOpen hs (m := m) (by simp)).clm_apply contDiffOn_const

theorem coord_congr {g : Plane → ℝ} (hs : IsOpen U) (h : EqOn f g U) (i : Fin 2) :
    EqOn (coord i f) (coord i g) U := by
  intro z hz
  have he : f =ᶠ[𝓝 z] g := Filter.eventuallyEq_of_mem (hs.mem_nhds hz) h
  unfold coord
  rw [he.fderiv_eq]

theorem coord_comm_open (hs : IsOpen U) (h : ContDiffOn ℝ 2 f U) (i j : Fin 2) :
    EqOn (coord i (coord j f)) (coord j (coord i f)) U := by
  intro z hz
  have hf := h.contDiffAt (hs.mem_nhds hz)
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  unfold coord
  rw [fderiv_clm_apply hd (differentiableAt_const _),fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using hf.isSymmSndFDerivAt (by simp) (Basis.finTwoProd ℝ i) (Basis.finTwoProd ℝ j)

theorem iterate_open (hs : IsOpen U) (h : ContDiffOn ℝ m f U)
    (i : Fin 2) (k : ℕ) (hk : k ≤ m) :
    ContDiffOn ℝ (m-k:ℕ) ((coord i)^[k] f) U := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have hu := ih (by omega)
    rw [show m-k = m-(k+1)+1 by omega] at hu
    rw [Function.iterate_succ_apply']
    exact smooth_coord_open hs hu i

theorem move_right (hs : IsOpen U) (h : ContDiffOn ℝ m f U)
    (i j : Fin 2) (k : ℕ) (hk : k+1 ≤ m) :
    EqOn ((coord j)^[k] (coord i f)) (coord i ((coord j)^[k] f)) U := by
  induction k with
  | zero => intro z hz; rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    refine (coord_congr hs (ih (by omega)) j).trans ?_
    exact coord_comm_open hs ((iterate_open hs h j k (by omega)).of_le
      (by exact_mod_cast (show 2 ≤ m-k by omega))) j i

theorem mixed_right (hs : IsOpen U) (h : ContDiffOn ℝ m f U) (i j : ℕ) (hk : i+j+1 ≤ m) :
    EqOn (mixed i j (coord 0 f)) (mixed (i+1) j f) U := by
  induction i with
  | zero =>
    rw [← coord_first_mixed]
    exact move_right hs h 0 1 j (by omega)
  | succ i ih =>
    rw [← coord_first_mixed,← coord_first_mixed (a := i+1)]
    exact coord_congr hs (ih (by omega)) 0

theorem tensor_order (hs : IsOpen U) (h : ContDiffOn ℝ m f U)
    (hK : 0 ≤ K) (hp : ∀ i j : ℕ, i+j=m → ∀ z ∈ U, |mixed i j f z| ≤ K) :
    ∀ z ∈ U, ‖iteratedFDeriv ℝ m f z‖ ≤ 2^m * K := by
  induction m generalizing f with
  | zero =>
    intro z hz
    rw [norm_iteratedFDeriv_zero,pow_zero,one_mul,Real.norm_eq_abs]
    exact hp 0 0 rfl z hz
  | succ m ih =>
    intro z hz
    have hi (a : Fin 2) : ‖iteratedFDeriv ℝ m (coord a f) z‖ ≤ 2^m * K := by
      refine ih (smooth_coord_open hs h a) ?_ z hz
      intro i j hij w hw
      fin_cases a
      · change |mixed i j (coord 0 f) w| ≤ K
        rw [mixed_right hs h i j (by omega) hw]
        exact hp _ _ (by omega) w hw
      · change |mixed i j (coord 1 f) w| ≤ K
        have he : mixed i j (coord 1 f) = mixed i (j+1) f := by rw [mixed,mixed,Function.iterate_succ_apply]
        rw [he]
        exact hp _ _ (by omega) w hw
    have hd := (h.contDiffAt (hs.mem_nhds hz)).fderiv_right (m := m) (by simp)
    rw [← norm_iteratedFDeriv_fderiv]
    apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    intro w
    let L := iteratedFDeriv ℝ m (fderiv ℝ f) z w
    have hL (i : Fin 2) : ‖L (Basis.finTwoProd ℝ i)‖ ≤ 2^m*K*(∏ j, ‖w j‖) := by
      have he := (ContinuousLinearMap.apply ℝ ℝ (Basis.finTwoProd ℝ i)).iteratedFDeriv_comp_left
        hd (i := m) le_rfl
      have hb := ((iteratedFDeriv ℝ m (coord i f) z).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right (hi i) (by positivity))
      unfold coord at hb
      change ‖iteratedFDeriv ℝ m ((ContinuousLinearMap.apply ℝ ℝ (Basis.finTwoProd ℝ i)) ∘
        fderiv ℝ f) z w‖ ≤ _ at hb
      rw [he] at hb
      exact hb
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    have hv : v = v.1 • Basis.finTwoProd ℝ 0 + v.2 • Basis.finTwoProd ℝ 1 := by ext <;> simp
    change ‖L v‖ ≤ _
    conv_lhs => rw [hv,map_add,map_smul,map_smul]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,pow_succ]
    exact (add_le_add
      (mul_le_mul (norm_fst_le v) (hL 0) (norm_nonneg _) (norm_nonneg _))
      (mul_le_mul (norm_snd_le v) (hL 1) (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)

/-- Bounds for the ordered mixed derivatives on the interior suffice.
At the moving edges it is the relative tensor that extends continuously. -/
theorem Bounded.of_mixed (hu : UniqueDiffOn ℝ U) (hd : U ⊆ closure (interior U))
    (h : ContDiffOn ℝ m f U) (hK : 0 ≤ K)
    (hp : ∀ i j : ℕ, i+j ≤ m → ∀ z ∈ interior U, |Partials.mixed i j f z| ≤ K) :
    Bounded U m (2^m*K) f := by
  refine ⟨h,?_⟩
  intro k hk z hz
  have hc := h.continuousOn_iteratedFDerivWithin (m := k) (by exact_mod_cast hk) hu
  refine ContinuousWithinAt.closure_le (hd hz) ((hc z hz).mono interior_subset).norm
    continuousWithinAt_const ?_
  intro w hw
  rw [iteratedFDerivWithin_congr_set (Filter.eventuallyEqSet_univ.mpr <|
    mem_interior_iff_mem_nhds.mp hw) k,iteratedFDerivWithin_univ]
  exact (tensor_order (m := k) isOpen_interior ((h.of_le (by exact_mod_cast hk)).mono interior_subset)
    hK (fun i j hij ↦ hp i j (hij.le.trans hk)) w hw).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) hK)

theorem dense_domain {e : ℝ} (he : 0 < e) :
    domain e ⊆ closure (interior (domain e)) := by
  rw [domain,interior_prod_eq,interior_univ,closure_prod_eq,closure_univ]
  intro z hz
  refine ⟨trivial,?_⟩
  rcases hz.2 with h|h
  · apply closure_mono (interior_mono (subset_union_left (s := plus e) (t := minus e)))
    rw [plus,closure_interior_Icc (by linarith : 1-e ≠ 1+e)]
    exact h
  · apply closure_mono (interior_mono (subset_union_right (s := plus e) (t := minus e)))
    rw [minus,closure_interior_Icc (by linarith : -1-e ≠ -1+e)]
    exact h

end Mixed

/-- Use exactly the ordered mixed derivatives in st:Zs0. Neither graph
needs values or estimates on the gap between the two bands. -/
theorem st_ut0_mixed (B : Weighted.Front) (he : B.ε ≤ 1/10) (n : ℕ) (A D : ℝ) (hA : 0 ≤ A) :
    ∃ D' : ℝ, ∀ Q err t : ℝ, 2 ≤ Q → 0 ≤ err →
      Q^((n+1:ℕ) + D + A*(n+1:ℕ)) * err ≤ 1/4 →
      ∀ (Z F : LevelGraph.Point → ℝ) (lam : ℝ → ℝ), lam t = Q^A →
      let S := rescale F t (lam t)
      let P := rescale Z t 1 - rescale F t 1
      ContDiffOn ℝ (n+2:ℕ) S (domain B.ε) →
      ContDiffOn ℝ (n+1:ℕ) P (domain B.ε) →
      (∀ i j : ℕ, i+j ≤ n+2 → ∀ z ∈ interior (domain B.ε),
        |Partials.mixed i j S z| ≤ (1/4)/2^(n+2)) →
      (∀ i j : ℕ, i+j ≤ n+1 → ∀ z ∈ interior (domain B.ε),
        |Partials.mixed i j P z| ≤ Q^D * err) →
      let W := LevelVelocity.slice (W (Weighted.p B) lam Z) t
      let Wb := LevelVelocity.slice (LevelGraph.W (Weighted.p B) lam F) t
      ContDiff ℝ (n+1) W ∧ ContDiff ℝ (n+1) Wb ∧ ∀ i j : ℕ, i+j ≤ n+1 →
        ∀ z : Plane, |Partials.mixed i j (W-Wb) z| ≤ Q^D' * err := by
  obtain ⟨D',h⟩ := st_ut0 B he n A ((n+1:ℕ) + D) hA
  refine ⟨D',?_⟩
  intro Q err t hQ herr hsmall Z F lam hL S P hS hP hbg hE
  have hu : UniqueDiffOn ℝ (domain B.ε) := uniqueDiffOn_univ.prod (unique_bands B.small.1)
  have hd := dense_domain B.small.1
  have hQ' : 0 < Q := by linarith
  have hs := Bounded.of_mixed hu hd hS (by positivity : (0:ℝ) ≤ (1/4)/2^(n+2)) hbg
  rw [mul_div_cancel₀ _ (by positivity)] at hs
  have hp := Bounded.of_mixed hu hd hP (by positivity : (0:ℝ) ≤ Q^D * err) hE
  refine h Q err t hQ herr hsmall Z F lam hL hs ⟨hP,?_⟩
  intro k hk z hz
  apply (hp.bound k hk z hz).trans
  rw [Real.rpow_add hQ',Real.rpow_natCast,mul_assoc]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hQ (n+1)) (by positivity)

section Thresholds

open Filter Real StripTimes

/-- The actual terminal error weight in §5.8, including r(sₑ). -/
def errorWeight (c C₆ l : ℝ) : ℝ :=
  q l ^ C₆ * ((nextScale l ^ 78)⁻¹ * exp (-c * nextScale l))

/-- The majorant on the right is the input called terminal in
the weighted bootstrap, at the fixed exponent D+C₆. -/
theorem errorWeight_budget {l : ℝ} (h : 1 ≤ nextScale l) (c C₆ D : ℝ) :
    q l ^ D * errorWeight c C₆ l ≤ q l ^ (D+C₆) * exp (-(c * nextScale l)) := by
  rw [errorWeight,← mul_assoc,← Real.rpow_add (q_pos _),neg_mul]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_pos_of_pos (q_pos _) _).le
  exact mul_le_of_le_one_left (exp_pos _).le (inv_le_one_of_one_le₀ (one_le_pow₀ h))

theorem errorWeight_small {c : ℝ} (hc : 0 < c) (C₆ D : ℝ) :
    ∀ᶠ l in atTop, 0 ≤ errorWeight c C₆ l ∧
      q l ^ D * errorWeight c C₆ l ≤ exp (-(c/2) * nextScale l) ∧
      exp (-(c/2) * nextScale l) ≤ 1/4 := by
  have hL : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num)
  have h0 : Tendsto (fun l ↦ exp (-(c/2) * nextScale l)) atTop (nhds 0) :=
    tendsto_exp_atBot.comp (hL.const_mul_atTop_of_neg (by linarith : -(c/2) < 0))
  filter_upwards [hL.eventually_ge_atTop 1, h0.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    Scales.Q_subpower (N := D + C₆) (by positivity : 0 < c/2) (by norm_num : (0:ℝ) < 5/4)]
    with l h hsmall hQ
  have hq := q_pos l
  have hL' : 0 < nextScale l := zero_lt_one.trans_le h
  change q l ^ (D+C₆) ≤ exp (c/2 * nextScale l) at hQ
  refine ⟨by unfold errorWeight; positivity,?_,hsmall⟩
  apply (errorWeight_budget h c C₆ D).trans
  apply (mul_le_mul_of_nonneg_right hQ (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith

/-- For fixed order and constants, the threshold is uniform in the
exterior data. The smallness assumptions have been eliminated using
the scales of §5.1 and the background estimate of st:slow(ii). -/
theorem st_ut0_large (B : Weighted.Front) (he : B.ε ≤ 1/10) (n : ℕ) (A D H C₆ c : ℝ)
    (hA : 0 ≤ A) (hc : 0 < c) :
    ∃ D' : ℝ, ∀ᶠ l in atTop, ∀ t : ℝ, ∀ (Z F : LevelGraph.Point → ℝ) (lam : ℝ → ℝ),
      lam t = q l ^ A →
      let S := rescale F t (lam t)
      let P := rescale Z t 1 - rescale F t 1
      ContDiffOn ℝ (n+2:ℕ) S (domain B.ε) →
      ContDiffOn ℝ (n+1:ℕ) P (domain B.ε) →
      (∀ i j : ℕ, i+j ≤ n+2 → ∀ z ∈ interior (domain B.ε),
        |Partials.mixed i j S z| ≤ H * epsilon l ^ 3) →
      (∀ i j : ℕ, i+j ≤ n+1 → ∀ z ∈ interior (domain B.ε),
        |Partials.mixed i j P z| ≤ q l ^ D * errorWeight c C₆ l) →
      let W := LevelVelocity.slice (W (Weighted.p B) lam Z) t
      let Wb := LevelVelocity.slice (LevelGraph.W (Weighted.p B) lam F) t
      ContDiff ℝ (n+1) W ∧ ContDiff ℝ (n+1) Wb ∧ ∀ i j : ℕ, i+j ≤ n+1 →
        ∀ z : Plane, |Partials.mixed i j (W-Wb) z| ≤ q l ^ D' * errorWeight c C₆ l ∧
          q l ^ D' * errorWeight c C₆ l ≤ exp (-(c/2) * nextScale l) := by
  obtain ⟨D',h⟩ := st_ut0_mixed B he n A D hA
  have hL : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num)
  have hε : Tendsto epsilon atTop (nhds 0) :=
    tendsto_exp_atBot.comp <| tendsto_neg_atTop_atBot.comp <|
      (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/15)).comp hL
  have hb : Tendsto (fun l ↦ H * epsilon l ^ 3) atTop (nhds 0) := by
    simpa using (hε.pow 3).const_mul H
  refine ⟨D',?_⟩
  filter_upwards [power_absorbed 2 0 (by norm_num : (0:ℝ) < 1),
    hb.eventually (ge_mem_nhds (by positivity : (0:ℝ) < (1/4)/2^(n+2))),
    errorWeight_small hc C₆ ((n+1:ℕ)+D+A*(n+1:ℕ)), errorWeight_small hc C₆ D']
    with l hq hbg hsmall hfin
  intro t Z F lam hl S P hS hP hsb hpb W Wb
  have hQ : 2 ≤ q l := by simpa using hq
  obtain ⟨u,v,w⟩ := h (q l) _ t hQ hsmall.1 (hsmall.2.1.trans hsmall.2.2) Z F lam hl
    hS hP (fun i j hij z hz ↦ (hsb i j hij z hz).trans hbg) hpb
  exact ⟨u,v,fun i j hij z ↦ ⟨w i j hij z,hfin.2.1⟩⟩

end Thresholds

section EarlyTransport

open EarlyTensor

variable {T K : ℝ}

/-- Transfer a static terminal bound to the curried spatial norm of
the local early transport construction. No loss in the constant. -/
theorem Bounded.early {g : Plane → F} (h : Bounded univ n K g) (T : ℝ) :
    BddJet n K (fun p : EarlyKernel.Domain T ↦ g p.2) := by
  induction n generalizing F with
  | zero =>
    rw [BddJet,BoundJet]
    refine ⟨(contDiffOn_univ.mp h.reg).continuous.comp continuous_snd,?_,by simp⟩
    intro p
    simpa only [norm_iteratedFDerivWithin_zero] using (h.bound 0 le_rfl p.2 trivial)
  | succ n ih =>
    have hg := contDiffOn_univ.mp h.reg
    refine BoundJet.succ (D := fun p ↦ fderiv ℝ g p.2) (hg.continuous.comp continuous_snd)
      (fun p ↦ ?_) (fun t x ↦ (hg.differentiable (by simp) x).hasFDerivAt) (ih ?_)
    · simpa only [norm_iteratedFDerivWithin_zero] using (h.bound 0 (Nat.zero_le _) p.2 trivial)
    · refine ⟨(hg.fderiv_right (by simp)).contDiffOn,?_⟩
      intro k hk z hz
      rw [iteratedFDerivWithin_univ,norm_iteratedFDeriv_fderiv]
      simpa only [iteratedFDerivWithin_univ] using (h.bound (k+1) (Nat.succ_le_succ hk) z hz)

/-- In the reverse direction, a time-dependent jet controls each slice
on the full plane, hence also the ordered mixed derivatives. -/
theorem Bounded.of_early {g : EarlyKernel.Domain T → F} (h : BddJet n K g)
    (t : Icc (0:ℝ) T) : Bounded univ n K (fun x ↦ g (t,x)) := by
  induction n generalizing F with
  | zero =>
    refine ⟨(h.slice t).contDiffOn,?_⟩
    intro k hk z hz
    rw [Nat.eq_zero_of_le_zero hk,norm_iteratedFDerivWithin_zero]
    exact h.bound (t,z)
  | succ n ih =>
    refine ⟨(h.slice t).contDiffOn,?_⟩
    intro k hk z hz
    cases k with
    | zero =>
      rw [norm_iteratedFDerivWithin_zero]
      exact h.bound (t,z)
    | succ k =>
      rw [iteratedFDerivWithin_univ,← norm_iteratedFDeriv_fderiv]
      have hd := (ih h.deriv).bound k (Nat.le_of_succ_le_succ hk) z hz
      rw [iteratedFDerivWithin_univ] at hd
      exact hd

/-- The background needs one more derivative in the commutator. Obtain
it by using the zero graph as comparison profile. This does not require
a derivative of order m+2 of either input. -/
theorem terminal_early (B : Weighted.Front) (he : B.ε ≤ 1/10) (n : ℕ) :
    ∃ C Cb : ℝ, 0 ≤ C ∧ 0 ≤ Cb ∧ ∀ T : ℝ, ∀ d : ℝ≥0, d ≤ 1/4 → ∀ R S : Plane → ℝ,
      Bounded (domain B.ε) (n+2) (1/4) S → Bounded (domain B.ε) (n+1) d (R-S) →
      let W := scalar (Weighted.p B) R
      let Wb := scalar (Weighted.p B) S
      BddJet (n+1) C (fun p : EarlyKernel.Domain T ↦ W p.2) ∧
      BddJet (n+2) Cb (fun p : EarlyKernel.Domain T ↦ Wb p.2) ∧
      BddJet (n+1) (C*d) (fun p : EarlyKernel.Domain T ↦ W p.2 - Wb p.2) := by
  obtain ⟨C,hC,h⟩ := terminal B he n
  obtain ⟨Cb,hCb,hb⟩ := terminal B he (n+1)
  refine ⟨C,Cb,hC,hCb,?_⟩
  intro T d hd R S hs hr W Wb
  obtain ⟨ha,_,hc⟩ := h d hd R S hs hr
  have h0 : Bounded (domain B.ε) (n+3) (1/4) (fun _ ↦ (0:ℝ)) := by
    refine ⟨contDiffOn_const,?_⟩
    intro k hk z hz
    cases k with
    | zero => rw [norm_iteratedFDerivWithin_zero]; norm_num
    | succ k => rw [iteratedFDerivWithin_const_of_ne (by omega : k+1 ≠ 0)]; simp
  have hb' := (hb (1/4) le_rfl S 0 h0 (by simpa using hs)).1
  exact ⟨ha.early T,hb'.early T,hc.early T⟩

end EarlyTransport

end Gsqg.LevelComparison

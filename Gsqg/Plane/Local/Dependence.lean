module

public import Gsqg.Plane.Local.Comparison
public import Gsqg.Plane.Local.Differential
public import Gsqg.Plane.Local.Package
public import Gsqg.Plane.Local.Velocity

/-!
# Dependence of the full planar solution on Schwartz data

The weighted comparison for scalar values extends to finitely many
coordinate derivatives. At a maximum over these derivatives the current
difference bounds the entire velocity difference at the same orders.
All constants are computed from one reference solution on a closed time
interval. The proof applies to arbitrary parameter spaces.
-/

@[expose] public section
noncomputable section

open Set Filter Metric Module Gsqg.MixedDeriv
open scoped ContDiff Topology

namespace Gsqg.Plane.Local
namespace Dependence

open Comparison

variable {α S t A B C M r : ℝ} {k m : ℕ} {a b : Path} {u v : Velocity}
    {f g : Field} {p : Word} {x : Point}

theorem jet_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : Point → F} (hb : ContDiff ℝ ∞ b) (ha : ContDiff ℝ ∞ a) (p : Word) :
    jet p (b - a) = jet p b - jet p a := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    funext x
    change fderiv ℝ (jet p (b-a)) x (Basis.finTwoProd ℝ i) = _
    rw [ih, fderiv_sub ((jet_smooth hb p).differentiable (by simp) x)
      ((jet_smooth ha p).differentiable (by simp) x)]
    rfl

private theorem smooth_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : ℝ → Point → F} (h : ContDiffOn ℝ ∞ a.uncurry (Slab S)) (ht : t ∈ Icc 0 S) :
    ContDiff ℝ ∞ (a t) :=
  h.comp_contDiff ((contDiff_const (c := t)).prodMk contDiff_id) (fun _ => ⟨ht,trivial⟩)

theorem continuous_jet_diff (h : Passive S f a u) (l : Passive S g b v) (p : Word) :
    ContinuousOn (J p (b-a)).uncurry (Slab S) := by
  refine ((l.jet_smooth p).continuousOn.sub (h.jet_smooth p).continuousOn).congr ?_
  intro z hz
  exact congrFun (jet_sub (smooth_slice l.smooth hz.1) (smooth_slice h.smooth hz.1) p) z.2

def weighted (k : ℕ) (a : Path) (p : Word) (t : ℝ) (x : Point) : ℝ :=
  W k x * J p a t x

theorem abs_weighted (k : ℕ) (a : Path) (p : Word) (t : ℝ) (x : Point) :
    |weighted k a p t x| = W k x * |J p a t x| := by
  rw [weighted, abs_mul, abs_of_pos (W_pos _ _)]

/-- The maximum is attained once its positivity is witnessed. The joint
tail bound is used only for this individual pair of solutions. -/
theorem exists_max (hB : 0 ≤ B)
    (hc : ∀ p : Word, ContinuousOn (J p a).uncurry (Slab S))
    (hM : ∀ t ∈ Icc 0 S, AtMost (k+1) m (a t) M)
    (hp : p.length ≤ m) (ht : t ∈ Icc 0 S)
    (hpos : 0 < discount B t (weighted k a p t x)) :
    ∃ q : Word, q.length ≤ m ∧ ∃ s ∈ Icc 0 S, ∃ y : Point,
      ∀ i : Word, i.length ≤ m → ∀ r ∈ Icc 0 S, ∀ z : Point,
      discount B r (weighted k a i r z) ≤ discount B s (weighted k a q s y) := by
  let F := fun (i : Word) (w : Z) => discount B w.1 (weighted k a i w.1 w.2)
  let R := max ‖x‖ (M / F p (t,x))
  let U := Icc 0 S ×ˢ closedBall (0 : Point) R
  have hx : (t,x) ∈ U := ⟨ht,mem_closedBall_zero_iff.mpr (le_max_left ..)⟩
  have he (i : Word) : ∃ w ∈ U, IsMaxOn (F i) U w := by
    have hF : ContinuousOn (F i) (Slab S) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn.mul
        (continuous_sat.comp_continuousOn
          (((continuous_W k).comp continuous_snd).continuousOn.mul (hc i)))
    exact (isCompact_Icc.prod (isCompact_closedBall _ _)).exists_isMaxOn ⟨_,hx⟩
      (hF.mono (prod_mono_right (subset_univ _)))
  choose w hw hmax using he
  obtain ⟨q, hq, hm⟩ := Set.exists_max_image {q : Word | q.length ≤ m}
    (fun q => F q (w q)) (List.finite_length_le (Fin 2) m) ⟨p,hp⟩
  refine ⟨q,hq,(w q).1,(hw q).1,(w q).2,fun i hi r hr z => ?_⟩
  by_cases hz : z ∈ closedBall (0 : Point) R
  · exact (hmax i (show (r,z) ∈ U from ⟨hr,hz⟩)).trans (hm i hi)
  refine le_trans ?_ ((hmax p hx).trans (hm p hp))
  rw [mem_closedBall_zero_iff, not_le] at hz
  have hn : ‖z‖ ≤ Q z :=
    (by nlinarith [sq_nonneg (‖z‖ - 1)] : ‖z‖ ≤ 1 + ‖z‖^2).trans (Q_bounds z).1
  have hMz : M ≤ Q z * F p (t,x) :=
    (div_le_iff₀ hpos).mp ((le_max_right _ _).trans (hz.le.trans hn))
  refine (discount_le_abs hB hr.1 _).trans ?_
  rw [abs_weighted]
  apply le_of_mul_le_mul_left _ (Q_pos z)
  rw [← mul_assoc, mul_comm (Q z), ← W_succ]
  exact (hM r hr i hi z).trans hMz

/-- Testing on a curve only requires its velocity at the given time. -/
private theorem along (h : Passive S f a u) (p : Word)
    {v : Velocity} {X : ℝ → Point} (ht : t ∈ Icc 0 S)
    (hX : HasDerivWithinAt X (v t (X t)) (Icc 0 S) t) :
    HasDerivWithinAt (fun s => J p a s (X s))
      (-(jet p (PicardJets.adv (a t) (u t)) (X t)) +
        PicardJets.adv (jet p (a t)) (v t) (X t)) (Icc 0 S) t := by
  have hd := (h.jet_deriv p ht (X t)).comp_hasDerivWithinAt (l := (J p a).uncurry)
    (t := Slab S) t ((hasDerivWithinAt_id t (Icc 0 S)).prodMk hX)
    (fun _ hr => ⟨hr,trivial⟩)
  refine hd.congr_deriv ?_
  rw [assemble_apply, PicardJets.adv, EnergyUnique.gradient_components _ (v t (X t))]
  simp only [J, jet_cons, Basis.finTwoProd_zero, Basis.finTwoProd_one, smul_eq_mul,
    one_mul, add_assoc]

private theorem adv_sub_left {a b : Field} (hb : ContDiff ℝ ∞ b)
    (ha : ContDiff ℝ ∞ a) (v : Point → Point) :
    PicardJets.adv (b-a) v = PicardJets.adv b v - PicardJets.adv a v := by
  funext x
  rw [PicardJets.adv, fderiv_sub (hb.differentiable (by simp) x) (ha.differentiable (by simp) x)]
  rfl

private theorem adv_sub_right (a : Field) (u v : Point → Point) :
    PicardJets.adv a (v-u) = PicardJets.adv a v - PicardJets.adv a u := by
  funext x
  simp only [PicardJets.adv, Pi.sub_apply, map_sub]

private theorem along_diff {X : ℝ → Point} (h : Passive S f a u)
    (l : Passive S g b v) (ht : t ∈ Icc 0 S) (p : Word)
    (hX : HasDerivWithinAt X (v t (X t)) (Icc 0 S) t) :
    HasDerivWithinAt (fun s => J p (b-a) s (X s))
      (-(jet p (PicardJets.adv (b t - a t) (v t)) (X t) -
        PicardJets.adv (jet p (b t - a t)) (v t) (X t)) -
        jet p (PicardJets.adv (a t) (v t - u t)) (X t)) (Icc 0 S) t := by
  have h₁ := smooth_slice h.smooth ht
  have h₂ := smooth_slice l.smooth ht
  have hu := smooth_slice h.velocitySmooth ht
  have hv := smooth_slice l.velocitySmooth ht
  have hd := (along (v := v) l p ht hX).sub (along (v := v) h p ht hX)
  refine (hd.congr_deriv ?_).congr_of_mem ?_ ht
  · rw [adv_sub_left h₂ h₁, adv_sub_right,
      jet_sub (PicardJets.adv_smooth h₂ hv) (PicardJets.adv_smooth h₁ hv),
      jet_sub (PicardJets.adv_smooth h₁ hv) (PicardJets.adv_smooth h₁ hu),
      jet_sub h₂ h₁, adv_sub_left (jet_smooth h₂ p) (jet_smooth h₁ p)]
    simp only [Pi.sub_apply]
    ring
  · intro s hs
    exact congrFun (jet_sub (smooth_slice l.smooth hs) (smooth_slice h.smooth hs) p) (X s)

open PicardJets (adv)

private theorem weighted_adv {a : Field} {v : Point → Point}
    (ha : ContDiff ℝ ∞ a) (hv : ContDiff ℝ ∞ v) (hp : p.length ≤ m)
    (cancel : Bool) (hM : 0 ≤ M)
    (hh : ∀ i j : Word, i.length + j.length = p.length + 1 → 0 < i.length →
      (cancel = true → 0 < j.length) → W k x * |jet i a x| * ‖jet j v x‖ ≤ M) :
    W k x * |jet p (adv a v) x - (if cancel then adv (jet p a) v x else 0)| ≤
      2^(m+1) * M := by
  have hW := W_pos k x
  have h := PicardJets.adv_estimate ha hv p cancel x (div_nonneg hM hW.le)
    (fun i j e hi hj => (le_div_iff₀ hW).mpr (by
      rw [mul_comm _ (W k x), ← mul_assoc]
      exact hh i j e hi hj))
  refine (mul_le_mul_of_nonneg_left h hW.le).trans ?_
  rw [mul_left_comm, mul_div_cancel₀ _ hW.ne']
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hp)) hM

private theorem weighted_source {a b : Field} {u v : Point → Point}
    (h₁ : ContDiff ℝ ∞ a) (h₂ : ContDiff ℝ ∞ b)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hp : p.length ≤ m) (hA : 0 ≤ A) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (ha : AtMost k (m+1) a A) (hd : AtMost k m (b-a) r)
    (hv₀ : ∀ j : Word, j.length ≤ m → ‖jet j v x‖ ≤ C * (A+r))
    (hv₁ : ∀ j : Word, j.length ≤ m → ‖jet j (v-u) x‖ ≤ C * r) :
    W k x * |-(jet p (adv (b-a) v) x - adv (jet p (b-a)) v x) -
      jet p (adv a (v-u)) x| ≤ 2 * 2^(m+1) * (C * (A+r) * r) := by
  have ht : 0 ≤ C * (A+r) * r := by positivity
  have h₃ := weighted_adv (x := x) (k := k) (h₂.sub h₁) hv hp true ht
    (fun i j hlen _ hj => by
      have hj' := hj rfl
      rw [mul_comm (C * (A+r))]
      exact mul_le_mul (hd i (by omega) x) (hv₀ j (by omega)) (norm_nonneg _) hr)
  have h₄ := weighted_adv (x := x) (k := k) h₁ (hv.sub hu) hp false ht
    (fun i j hlen hi _ => by
      rw [mul_right_comm C, mul_comm (C * r)]
      exact mul_le_mul ((ha i (by omega) x).trans (le_add_of_nonneg_right hr))
        (hv₁ j (by omega)) (norm_nonneg _) (by positivity))
  simp only [↓reduceIte, Bool.false_eq_true, sub_zero] at h₃ h₄
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (W_nonneg _ _)).trans ?_
  rw [abs_neg, mul_add, mul_assoc 2, two_mul]
  exact add_le_add h₃ h₄

/-- For all words through order `m` the rate after saturation depends only
on the reference solution. -/
def growth (C A : ℝ) (k m : ℕ) : ℝ :=
  (2 * (k:ℝ) + 2 * 2^(m+1)) * C * (A+1)

private theorem weighted_rate {D : ℝ}
    (h : Passive S f a u) (l : Passive S g b v)
    (ht : t ∈ Icc 0 S) (hp : p.length ≤ m)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hr : r = |weighted k (b-a) p t x|)
    (ha : AtMost k (m+1) (a t) A) (hd : AtMost k m (b t - a t) r)
    (hv₀ : ∀ j : Word, j.length ≤ m → ‖jet j (v t) x‖ ≤ C * (A+r))
    (hv₁ : ∀ j : Word, j.length ≤ m → ‖jet j (v t - u t) x‖ ≤ C * r)
    (hD : |D| ≤ 2 * (k:ℝ) * ‖v t x‖ * W k x) :
    |D * J p (b-a) t x + W k x *
      (-(jet p (adv (b t - a t) (v t)) x - adv (jet p (b t - a t)) (v t) x) -
        jet p (adv (a t) (v t - u t)) x)| ≤
      growth C A k m * (1 + r^2) * r := by
  have hr₀ : 0 ≤ r := hr.symm ▸ abs_nonneg _
  have h₁ : |D * J p (b-a) t x| ≤ 2 * (k:ℝ) * (C * (A+r) * r) := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right hD (abs_nonneg _)).trans ?_
    rw [abs_weighted] at hr
    rw [mul_assoc _ (W k x), ← hr, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hv₀ [] (Nat.zero_le m)) hr₀) (by positivity)
  have h₂ := weighted_source (smooth_slice h.smooth ht) (smooth_slice l.smooth ht)
    (smooth_slice h.velocitySmooth ht) (smooth_slice l.velocitySmooth ht)
    hp hA hC hr₀ ha hd hv₀ hv₁
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (W k x), abs_of_pos (W_pos _ _)]
  refine (add_le_add h₁ h₂).trans ?_
  have hAr : A + r ≤ (A + 1) * (1 + r^2) := by
    nlinarith [sq_nonneg (r - 1), mul_nonneg hA (sq_nonneg r)]
  unfold growth
  rw [← add_mul]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hAr hC) hr₀) (by positivity)).trans_eq (by ring)

/-- A straight line through the maximizing point has the prescribed
velocity there. No construction of a flow is needed. -/
private theorem max_rate
    (h : Passive S f a u) (l : Passive S g b v)
    (ht : t ∈ Icc 0 S) (ht0 : 0 < t) (hp : p.length ≤ m)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hr : r = |weighted k (b-a) p t x|)
    (hne : weighted k (b-a) p t x ≠ 0)
    (ha : AtMost k (m+1) (a t) A) (hd : AtMost k m (b t - a t) r)
    (hv₀ : ∀ j : Word, j.length ≤ m → ‖jet j (v t) x‖ ≤ C * (A+r))
    (hv₁ : ∀ j : Word, j.length ≤ m → ‖jet j (v t - u t) x‖ ≤ C * r)
    (hm : ∀ s ∈ Icc 0 S, ∀ z : Point,
      discount B s (weighted k (b-a) p s z) ≤ discount B t (weighted k (b-a) p t x)) :
    B ≤ growth C A k m := by
  let X := fun s : ℝ => x + (s-t) • v t x
  have hx : X t = x := by simp [X]
  have hX : HasDerivWithinAt X (v t (X t)) (Icc 0 S) t := by
    rw [hx]
    simpa only [X, one_smul] using
      (((hasDerivAt_id' t).sub_const t).smul_const (v t x)).const_add x |>.hasDerivWithinAt
  obtain ⟨D, hW, hD⟩ := W_along k hX
  have ht' := hW.mul (along_diff h l ht p hX)
  have hne' : weighted k (b-a) p t (X t) ≠ 0 := by rw [hx]; exact hne
  have hlow := time_at_max (B := B) (w := fun s => weighted k (b-a) p s (X s))
    ht ht0 hne' (fun s hs => by rw [hx]; exact hm s hs (X s)) ht'
  rw [hx] at hD hlow
  have hup := weighted_rate h l ht hp hA hC hr ha hd hv₀ hv₁ hD
  rw [hr] at hup
  exact le_of_mul_le_mul_right (le_of_mul_le_mul_right (hlow.trans hup)
    (abs_pos.mpr hne)) (by positivity)

/-- A continuous gauge for the weighted words. -/
def gauge (k m : ℕ) (f : Data) : ℝ :=
  2^k * (2^(2*k) * (Finset.Iic (2*k,m)).sup (schwartzSeminormFamily ℝ Point ℝ)
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ L f))

theorem gauge_nonneg (k m : ℕ) (f : Data) : 0 ≤ gauge k m f :=
  mul_nonneg (by positivity) (mul_nonneg (by positivity) (apply_nonneg _ _))

theorem gauge_zero (k m : ℕ) : gauge k m 0 = 0 := by simp [gauge]

theorem continuous_gauge (k m : ℕ) : Continuous (gauge k m) :=
  continuous_const.mul <| continuous_const.mul <|
    ((schwartz_withSeminorms ℝ Point ℝ).continuous_finsetSup_seminorm
      (Finset.Iic (2*k,m))).comp (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ L).continuous

theorem gauge_bound (k m : ℕ) (f : Data) : AtMost k m (pull f) (gauge k m f) := by
  let fp := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ L f
  intro p hp x
  have hw : W k x ≤ 2^k * (1 + ‖x‖)^(2*k) := by
    rw [W, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (Q_pos _).le
      ((Q_bounds x).2.trans (by nlinarith [norm_nonneg x])) _
  rw [← Real.norm_eq_abs]
  refine (mul_le_mul hw (word_bound (smooth_pull f) p x)
    (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (SchwartzMap.one_add_le_sup_seminorm_apply
    (𝕜 := ℝ) (m := (2*k,m)) (le_refl (2*k)) hp fp x) (by positivity)

theorem uniform_gauge {θ : ScalarPath} (h : ContinuousOn θ (Icc 0 S)) (k m : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Icc 0 S, AtMost k m (pull (θ t)) A := by
  obtain ⟨A,hA⟩ := (isCompact_Icc.image_of_continuousOn
    ((continuous_gauge k m).comp_continuousOn h)).bddAbove
  exact ⟨max 0 A, le_max_left .., fun t ht p hp x =>
    (gauge_bound k m (θ t) p hp x).trans
      ((hA ⟨t,ht,rfl⟩).trans (le_max_right ..))⟩

private theorem pull_input (f : Data) : BddInput (pull f) :=
  ⟨(smooth_pull f).continuous, _, gauge_nonneg 2 0 f, gauge_bound 2 0 f [] le_rfl⟩

theorem velocity_single (ha : 0 < α) (hb : α < 1) (hK : OperatorBound α C)
    {f : Data} (hA : 0 ≤ A) (hk : 2 ≤ k) (h : AtMost k m (pull f) A)
    (hp : p.length ≤ m) (x : Point) :
    ‖jet p (K α (pull f)) x‖ ≤ C * A := by
  have he : jet p (K α (pull f)) = K α (jet p (pull f)) :=
    jet_KV ha hb (a := fun _ => pull f) (reg_pull 1 f []) p (left_mem_Icc.mpr zero_le_one)
  rw [he]
  exact hK _ A (jet_smooth (smooth_pull f) p).continuous hA
    (fun y => (mul_le_mul_of_nonneg_right (W_mono hk y) (abs_nonneg _)).trans (h p hp y)) x


theorem velocity_pair (ha : 0 < α) (hb : α < 1) (hK : OperatorBound α C)
    {f g : Data} {θ ψ : ScalarPath} {u v : VectorPath}
    (h : Solves α f S θ u) (l : Solves α g S ψ v)
    (ht : t ∈ Icc 0 S) (hA : 0 ≤ A) (hr : 0 ≤ r) (hk : 2 ≤ k)
    (href : AtMost k (m+1) (pull (θ t)) A)
    (hd : AtMost k m (pull (ψ t) - pull (θ t)) r) (x : Point) :
    (∀ j : Word, j.length ≤ m → ‖jet j (pullVelocity v t) x‖ ≤ C * (A+r)) ∧
    (∀ j : Word, j.length ≤ m →
      ‖jet j (pullVelocity v t - pullVelocity u t) x‖ ≤ C * r) := by
  rw [pullVelocity_eq h ht, pullVelocity_eq l ht,
    ← K_sub ha hb (pull_input _) (pull_input _)]
  have hl : AtMost k m (pull (ψ t)) (A+r) := by
    intro j hj y
    have hd' := hd j hj y
    rw [jet_sub (smooth_pull _) (smooth_pull _), Pi.sub_apply] at hd'
    have hi (z w : ℝ) : |z| ≤ |w| + |z-w| :=
      (by simpa using abs_add_le w (z-w))
    exact (mul_le_mul_of_nonneg_left (hi _ (jet j (pull (θ t)) y))
      (W_nonneg k y)).trans (by
        rw [mul_add]
        exact add_le_add (href j (Nat.le_succ_of_le hj) y) hd')
  exact ⟨fun _ hj => velocity_single ha hb hK (add_nonneg hA hr) hk hl hj x,
    fun _ hj => velocity_single ha hb hK (f := ψ t - θ t) hr hk hd hj x⟩

/-- At a violating maximum the difference dominates both the initial
gauge and any additional source error included in `D`. This applies to
active and passive scalars. -/
theorem compare_passive {D : ℝ} {f g : Data} {θ ψ : ScalarPath}
    (h : Passive S (pull f) (fun t => pull (θ t)) u)
    (l : Passive S (pull g) (fun t => pull (ψ t)) v)
    (hc : ContinuousOn θ (Icc 0 S)) (hc' : ContinuousOn ψ (Icc 0 S))
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hD : gauge k m (g-f) ≤ D)
    (href : ∀ s ∈ Icc 0 S, AtMost k (m+1) (pull (θ s)) A)
    (hv : ∀ s ∈ Icc 0 S, ∀ r : ℝ, D ≤ r →
      AtMost k m (pull (ψ s) - pull (θ s)) r → ∀ y,
      (∀ j : Word, j.length ≤ m → ‖jet j (v s) y‖ ≤ C * (A+r)) ∧
      (∀ j : Word, j.length ≤ m → ‖jet j (v s - u s) y‖ ≤ C * r))
    (p : Word) (hp : p.length ≤ m) (t : ℝ) (ht : t ∈ Icc 0 S) (x : Point) :
    discount (growth C A k m + 1) t (weighted k (fun s => pull (ψ s - θ s)) p t x) ≤
      D^2 := by
  let B := growth C A k m + 1
  have hB : 0 < B := by unfold B growth; positivity
  have hD₀ := (gauge_nonneg _ _ _).trans hD
  let d : Path := (fun s => pull (ψ s)) - (fun s => pull (θ s))
  change discount B t (weighted k d p t x) ≤ _
  by_contra! hgt
  obtain ⟨M,_,htail⟩ := uniform_gauge (hc'.sub hc) (k+1) m
  obtain ⟨q,hq,s,hs,y,hm⟩ := exists_max (a := d) hB.le
    (continuous_jet_diff h l) htail hp ht
    ((sq_nonneg _).trans_lt hgt)
  have hbad := hgt.trans_le (hm p hp t ht x)
  have hs₀ : 0 < s := by
    rcases hs.1.eq_or_lt with he | he
    · subst s
      exfalso
      apply hbad.not_ge
      rw [discount, mul_zero, Real.exp_zero, one_mul]
      refine (sat_le_sq _).trans ?_
      rw [← sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _)
      rw [abs_weighted]
      change W k y * |jet q (pull (ψ 0 - θ 0)) y| ≤ _
      rw [initial_of_passive h, initial_of_passive l]
      exact (gauge_bound k m _ q hq y).trans hD
    · exact he
  have hne : weighted k d q s y ≠ 0 := by
    intro hz
    have hpos := (sq_nonneg _).trans_lt hbad
    simp [discount, hz, sat] at hpos
  let r := |weighted k d q s y|
  have hd : AtMost k m (pull (ψ s) - pull (θ s)) r := by
    intro i hi z
    have hj := (sat_le_iff _ _).mp (le_of_mul_le_mul_left (hm i hi s hs z) (Real.exp_pos _))
    rw [abs_weighted] at hj
    exact hj
  have hr : D ≤ r := by
    apply (sq_le_sq₀ hD₀ (abs_nonneg _)).mp
    refine hbad.le.trans ?_
    rw [discount, sq_abs]
    have hel : Real.exp (-(2*B)*s) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hs.1)
    exact (mul_le_of_le_one_left (sat_nonneg _) hel).trans (sat_le_sq _)
  obtain ⟨hv₀,hv₁⟩ := hv s hs r hr hd y
  have hbound := max_rate h l hs hs₀ hq hA hC
    (r := r) rfl hne (href s hs) hd hv₀ hv₁ (hm q hq)
  exact (lt_add_one _).not_ge hbound

/-- A single reference path controls every solution on the same interval.
The polynomial weight can be any of the powers `k ≥ 2`. -/
theorem compare_words (ha : 0 < α) (hb : α < 1)
    {f : Data} {θ : ScalarPath} {u : VectorPath}
    (h : Solves α f S θ u) (hk : 2 ≤ k) (m : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {g : Data} {ψ : ScalarPath} {v : VectorPath},
      Solves α g S ψ v → ∀ p : Word, p.length ≤ m → ∀ t ∈ Icc 0 S, ∀ x : Point,
      discount B t (weighted k (fun s => pull (ψ s - θ s)) p t x) ≤
        (gauge k m (g - f))^2 := by
  obtain ⟨A,hA,href⟩ := uniform_gauge h.decay k (m+1)
  obtain ⟨C,hC,hK⟩ := K_bound ha hb
  have hC' := zero_le_one.trans hC
  let B := growth C A k m + 1
  have hB : 0 < B := by unfold B growth; positivity
  refine ⟨B,hB,?_⟩
  intro g ψ v l
  exact compare_passive (ofSolves h) (ofSolves l) h.decay l.decay hA hC' le_rfl href
    (fun s hs r hr hd y => velocity_pair ha hb hK h l hs hA
      ((gauge_nonneg _ _ _).trans hr) hk (href s hs) hd y)

/-- Local Lipschitz control of every finite family of weighted derivatives
in terms of finitely many initial seminorms. -/
theorem stability_words (ha : 0 < α) (hb : α < 1)
    {f : Data} {θ : ScalarPath} {u : VectorPath}
    (h : Solves α f S θ u) (hk : 2 ≤ k) (m : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ {g : Data} {ψ : ScalarPath} {v : VectorPath},
      Solves α g S ψ v → M * gauge k m (g - f) ≤ 1 → ∀ t ∈ Icc 0 S,
      AtMost k m (pull (ψ t - θ t)) (M * gauge k m (g - f)) := by
  obtain ⟨B,hB,hbound⟩ := compare_words ha hb h hk m
  refine ⟨2 * Real.exp (2 * B * S), by positivity, ?_⟩
  intro g ψ v l hs t ht p hp x
  have hdiff := undo_discount ht hB (gauge_nonneg _ _ _) (hbound l p hp t ht x) hs
  rw [abs_weighted] at hdiff
  exact hdiff

/-- Uniform control in the topology on the Schwartz space in product coordinates. -/
theorem tendsto_difference (ha : 0 < α) (hb : α < 1)
    {X : Type*} [TopologicalSpace X] {f : X → Data} {θ : X → ScalarPath}
    {u : X → VectorPath} (hf : Continuous f) (h : ∀ a, Solves α (f a) S (θ a) (u a))
    (z : X × Icc (0:ℝ) S) :
    Tendsto (fun q : X × Icc (0:ℝ) S => SchwartzMap.compCLMOfContinuousLinearEquiv ℝ L
      (θ q.1 q.2.val - θ z.1 q.2.val)) (𝓝 z) (𝓝 0) := by
  rw [(schwartz_withSeminorms ℝ Point ℝ).tendsto_nhds]
  rintro ⟨k,m⟩ ε hε
  obtain ⟨M,hM,hm⟩ := stability_words ha hb (h z.1) (le_max_right k 2) m
  let d := fun q : X × Icc (0:ℝ) S => M * gauge (max k 2) m (f q.1 - f z.1)
  have hd : Continuous d :=
    continuous_const.mul ((continuous_gauge _ _).comp
      ((hf.comp continuous_fst).sub continuous_const))
  have hz : d z = 0 := by simp [d, gauge_zero]
  have hd' : Tendsto d (𝓝 z) (𝓝 0) := by simpa only [hz] using hd.tendsto z
  have hv : Tendsto (fun q => 2^m * d q) (𝓝 z) (𝓝 0) := by
    simpa only [mul_zero] using hd'.const_mul (2^m)
  filter_upwards [hd'.eventually (gt_mem_nhds zero_lt_one),
    hv.eventually (gt_mem_nhds hε)] with q hq hε'
  rw [sub_zero]
  have hq' := hm (h q.1) hq.le q.2.val q.2.property
  have hn : 0 ≤ d q := mul_nonneg hM.le (gauge_nonneg _ _ _)
  refine (seminorm_of_atMost (k := k) (m := m) hn ?_).trans_lt hε'
  intro p hp x
  exact (mul_le_mul_of_nonneg_right (W_mono (le_max_left k 2) x) (abs_nonneg _)).trans
    (hq' p hp x)


theorem continuous_scalar (ha : 0 < α) (hb : α < 1)
    {X : Type*} [TopologicalSpace X] {f : X → Data} {θ : X → ScalarPath}
    {u : X → VectorPath} (hf : Continuous f) (h : ∀ a, Solves α (f a) S (θ a) (u a)) :
    Continuous (fun z : X × Icc (0:ℝ) S => θ z.1 z.2.val) := by
  rw [continuous_iff_continuousAt]
  intro z
  let T : SchwartzMap Point ℝ →L[ℝ] Data :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ L.symm
  have hd := (T.continuous.tendsto 0).comp (tendsto_difference ha hb hf h z)
  have he (a : Data) : T (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ L a) = a := by
    ext x
    change a (L (L.symm x)) = a x
    rw [L.apply_symm_apply]
  have hr : Continuous (fun q : X × Icc (0:ℝ) S => θ z.1 q.2.val) :=
    (h z.1).decay.domRestrict.comp continuous_snd
  simpa only [ContinuousAt, Function.comp_def, map_zero, he, zero_add, sub_add_cancel] using
    hd.add (hr.tendsto z)


open LineDeriv

/-- A point-independent operator norm bound for all velocity tensors. -/
theorem norm_velocity_tensor (ha : 0 < α) (hb : α < 1) (m : ℕ) (f : Data) (x : E) :
    ‖iteratedFDeriv ℝ m (velocity α f) x‖ ≤ constant α * size 0 m f := by
  apply ContinuousMultilinearMap.opNorm_le_bound
    (mul_nonneg (constant_pos ha hb).le (size_nonneg _ _ _))
  intro v
  rw [velocity_iterated ha hb, mul_assoc]
  apply norm_velocity ha hb
  intro y
  rw [SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv, ← Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left ((iteratedFDeriv ℝ m f y).le_opNorm v)
    (weight_pos y).le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by simpa only [pow_zero, one_mul] using size_le 0 m f y)
    (by positivity)

/-- Uniform continuity in the data for fixed spatial evaluation point,
with a modulus valid simultaneously at all points. -/
theorem dist_velocity_tensor (ha : 0 < α) (hb : α < 1) (m : ℕ) (f g : Data) (x : E) :
    dist (iteratedFDeriv ℝ m (velocity α f) x) (iteratedFDeriv ℝ m (velocity α g) x) ≤
      constant α * size 0 m (g - f) := by
  have hs (a : Data) : ContDiffAt ℝ m (velocity α a) x :=
    ((velocity_smooth ha hb a).of_le (by simp)).contDiffAt
  have he : velocity α (g-f) = velocity α g - velocity α f :=
    funext (velocity_sub ha hb f g)
  rw [dist_comm, dist_eq_norm, ← iteratedFDeriv_sub_apply (hs _) (hs _), ← he]
  exact norm_velocity_tensor ha hb m _ _

theorem continuous_velocity_tensor (ha : 0 < α) (hb : α < 1) (m : ℕ) :
    Continuous (fun z : Data × E => iteratedFDeriv ℝ m (velocity α z.1) z.2) := by
  rw [continuous_iff_continuousAt]
  intro z
  have hr : Continuous (fun q : Data × E => iteratedFDeriv ℝ m (velocity α z.1) q.2) :=
    ((velocity_smooth ha hb z.1).continuous_iteratedFDeriv (by simp)).comp continuous_snd
  apply (hr.tendsto z).congr_dist
  let d := fun q : Data × E => constant α * size 0 m (q.1 - z.1)
  have hd : Continuous d :=
    continuous_const.mul ((continuous_size _ _).comp (continuous_fst.sub continuous_const))
  have hz : d z = 0 := by simp [d, size]
  have hd' : Tendsto d (𝓝 z) (𝓝 0) := by simpa only [hz] using hd.tendsto z
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd'
    (fun _ => dist_nonneg) (fun q => dist_velocity_tensor ha hb m z.1 q.1 q.2)


end Dependence

/-- Closed-interval dependence in the full Schwartz topology, together
with joint continuity of all Euclidean spatial derivatives of velocity. -/
theorem continuous_family {α S : ℝ} (ha : 0 < α) (hb : α < 1)
    {X : Type*} [TopologicalSpace X] {f : X → Data}
    {θ : X → ScalarPath} {u : X → VectorPath}
    (hf : Continuous f) (h : ∀ a, Solves α (f a) S (θ a) (u a)) :
    Continuous (fun z : X × Icc (0 : ℝ) S => θ z.1 z.2.val) ∧
    ∀ m : ℕ, Continuous (fun z : (X × Icc (0 : ℝ) S) × E =>
      iteratedFDeriv ℝ m (u z.1.1 z.1.2.val) z.2) := by
  have hc := Dependence.continuous_scalar ha hb hf h
  refine ⟨hc, fun m => ?_⟩
  have hv := (Dependence.continuous_velocity_tensor ha hb m).comp
    ((hc.comp continuous_fst).prodMk continuous_snd)
  refine hv.congr fun z => ?_
  rw [((h z.1.1).law _ z.1.2.property).eq_velocity]
  rfl

/-- In particular, spatial Jacobians of the trial velocity are jointly
continuous in the parameter, closed-interval time and space. -/
theorem continuous_velocity_deriv {α S : ℝ} (ha : 0 < α) (hb : α < 1)
    {X : Type*} [TopologicalSpace X] {f : X → Data}
    {θ : X → ScalarPath} {u : X → VectorPath}
    (hf : Continuous f) (h : ∀ a, Solves α (f a) S (θ a) (u a)) :
    Continuous (fun z : (X × Icc (0 : ℝ) S) × E =>
      fderiv ℝ (u z.1.1 z.1.2.val) z.2) := by
  have hc := (continuousMultilinearCurryFin1 ℝ E E).continuous.comp
    ((continuous_family ha hb hf h).2 1)
  refine hc.congr fun z => ?_
  ext v
  simp only [Function.comp_apply, continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
  rfl

end Gsqg.Plane.Local

module

public import Gsqg.FrontGainBounds
public import Gsqg.ModeSmooth
public import Gsqg.ModeGamma

@[expose] public section

/-!
# Quantitative regularity of real modes, Lemma 2.6(ii)

The second quotient is centered by its profile coefficient before the
induction. This makes its natural scale a/(1+B), including small κ. All
constants are chosen before the frequency and shear.
-/

noncomputable section

open Set MeasureTheory InnerProductSpace
open scoped ContDiff InnerProductSpace

namespace Gsqg.ModeDerivative

open Weighted WeightedBlock ModeScale ModeSmooth Coercivity

variable (F : Front) {α d c C δ k L τ x A B : ℝ} {n : ℕ} {v : H F × H F}
    {r : Regime} {f g : ℝ → ℝ}

/-- Ordinary derivatives on a closed face are determined by the values
on that face when both representatives are smooth near the point. -/
theorem jet_eq (hx : x ∈ plus F) (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x)
    (he : EqOn f g (plus F)) : iteratedDeriv n f x = iteratedDeriv n g x := by
  have hu : UniqueDiffOn ℝ (plus F) := uniqueDiffOn_Icc (left_lt_right F)
  rw [← iteratedDerivWithin_eq_iteratedDeriv hu hf hx,
    ← iteratedDerivWithin_eq_iteratedDeriv hu hg hx, iteratedDerivWithin_congr he hx]

/-- Identify the signed integral in (fr:gain) with the real row acting
on the prescribed weighted equivalence class. -/
theorem row_eq (r : Regime) {w : H F} (hw : Represents F w f)
    {j : ℝ} (hj : 0 ≤ j) (s : ℝ) :
    R F (physicalKernel r hj) s w = FrontGainBounds.folded F r.α j s f := by
  funext x
  rw [R_packed F hw,← setIntegral_eq_integral_of_forall_compl_eq_zero (s := plus F)
    (f := fun y => M (physicalKernel r hj) s x y * pack F f y)
    (fun y hy => by simp [pack,weight_zero F hy])]
  refine setIntegral_congr_fun measurableSet_Icc ?_
  intro y hy
  simp only [pack, weight_eq F hy, ← mul_assoc]
  rfl

theorem row_bound (ha : 0 < α) (h1 : α < 1) (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ r : Regime, r.α = α → ∀ j : ℝ, ∀ hj : 0 ≤ j,
      ∀ s : ℝ, |s| ≤ 1 → ∀ w : H F, ∀ g : ℝ → ℝ, Represents F w g →
      (∀ x ∈ plus F, ContDiffAt ℝ ∞ g x) → ∀ B : ℝ, 0 ≤ B →
      (∀ i ≤ n, ∀ y ∈ plus F, |iteratedDeriv i g y| ≤ B) →
      ∀ x ∈ plus F, |iteratedDeriv (n+1) (R F (physicalKernel r hj) s w) x| ≤ D * B := by
  obtain ⟨D,hD,hd⟩ := FrontGainBounds.fr_gain F ha h1 n
  refine ⟨D,hD,?_⟩
  intro r hr j hj s hs w g hw hg B hb hB x hx
  subst α
  rw [row_eq F r hw hj s,← Real.norm_eq_abs]
  refine hd j hj s hs g (fun y hy => ((hg y hy).of_le (by simp)).contDiffWithinAt)
    B hb ?_ x hx
  intro i hi y hy
  rw [iteratedDerivWithin_eq_iteratedDeriv (show UniqueDiffOn ℝ (plus F) from uniqueDiffOn_Icc (left_lt_right F))
    ((hg y hy).of_le (by simp)) hy,Real.norm_eq_abs]
  exact hB i hi y hy

/-- Uniformity for all positive derivatives of U_B up to n. -/
theorem U_bound (ha : 0 < α) (h1 : α < 1) (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ r : Regime, r.α = α → ∀ j : ℕ, 0 < j → j ≤ n →
      ∀ x ∈ plus F, |iteratedDeriv j (U F (physical r)).value x| ≤ D * (1+r.B) := by
  induction n with
  | zero => exact ⟨1,one_pos,fun _ _ _ hj hj' => (hj.not_ge hj').elim⟩
  | succ n ih =>
    obtain ⟨D,hD,h⟩ := ih
    obtain ⟨E,hE,he⟩ := row_bound F ha h1 n
    refine ⟨max D (1+E),lt_max_of_lt_left hD,?_⟩
    intro r hr j hj hj' x hx
    have hb := r.hB
    rcases Nat.eq_or_lt_of_le hj' with rfl | hj'
    · have hi := he r hr 0 le_rfl (-1) (by norm_num) (profile F) (fun _ => 1)
        (represents_profile F) (fun _ _ => contDiffAt_const) 1 zero_le_one (by
          intro i _ y _
          cases i <;> simp [iteratedDeriv_const]) x hx
      have hu : (U F (physical r)).value =
          fun y => r.B * id y + R F (physicalKernel r (le_refl 0)) (-1) (profile F) y := by
        funext y
        rw [R_profile]
        rfl
      have hd := R_gain F r (n := n) (represents_profile F)
        (fun _ _ => contDiffAt_const) (le_refl 0) (-1)
      rw [hu, iteratedDeriv_fun_add ((contDiffAt_const (c:=r.B)).mul contDiffAt_id) hd.contDiffAt,
        iteratedDeriv_const_mul_field r.B id, iteratedDeriv_id]
      refine (abs_add_le _ _).trans ((add_le_add (b := r.B) ?_ hi).trans
        (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))))
      · cases n <;> simp [abs_of_nonneg hb,hb]
      · nlinarith
    · exact (h r hr j hj (Nat.le_of_lt_succ hj') x hx).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

/-- Bound all terms of the product rule except the one containing the
highest derivative of g. The zeroth derivative of f is never used. -/
theorem lower_product (hf : ContDiffAt ℝ (n+1 : ℕ) f x)
    (hg : ContDiffAt ℝ (n+1 : ℕ) g x) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hA : ∀ i : ℕ, 0 < i → i ≤ n+1 → |iteratedDeriv i f x| ≤ A)
    (hB : ∀ i ≤ n, |iteratedDeriv i g x| ≤ B) :
    |iteratedDeriv (n+1) (f*g) x - f x * iteratedDeriv (n+1) g x| ≤
      2^(n+1) * A * B := by
  rw [mul_comm f g,iteratedDeriv_mul hg hf,Finset.sum_range_succ]
  simp only [Nat.choose_self,Nat.cast_one,one_mul,Nat.sub_self,iteratedDeriv_zero]
  rw [mul_comm (iteratedDeriv (n+1) g x),add_sub_cancel_right]
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), ((n+1).choose i : ℝ) * B * A := by
      rw [← Real.norm_eq_abs]
      refine norm_sum_le_of_le _ fun i hi => ?_
      rw [norm_mul,norm_mul,Real.norm_natCast,Real.norm_eq_abs,Real.norm_eq_abs]
      have hit := Finset.mem_range.mp hi
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hB _ (Nat.le_of_lt_succ hit)) (by positivity))
        (hA _ (Nat.sub_pos_of_lt hit) (Nat.sub_le _ _)) (abs_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [← Finset.sum_mul,← Finset.sum_mul,← Nat.cast_sum,mul_right_comm _ A B]
      have he : ∑ i ∈ Finset.range (n+1), (n+1).choose i ≤ 2^(n+1) := by
        rw [← Nat.sum_range_choose (n+1)]
        exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ _))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast he) hb) ha

private theorem spectrum_of_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {K D : E →L[ℂ] E} {u : E} {v : E × E} {t : ℝ}
    (hk : 0 ≤ K) (hp : IsMode K D u t v) :
    (t : ℂ) ∈ spectrum ℂ (sandwich K D) := by
  let S := CFC.sqrt K
  have hS : S (S v.2) = v.1 := by
    change (S*S) v.2 = _
    rw [show S*S = K from CFC.sqrt_mul_sqrt_self _ hk,hp.1]
  have hn : S v.2 ≠ 0 := by
    intro h
    rw [h,map_zero] at hS
    have h' := hp.2.2.1
    rw [← hS,inner_zero_left] at h'
    exact zero_ne_one h'
  have he : sandwich K D (S v.2) = (t : ℂ) • S v.2 := by
    change S (D (S (S v.2))) = _
    rw [hS,hp.2.1,map_smul]
  rw [spectrum.mem_iff,Algebra.algebraMap_eq_smul_one]
  intro h
  apply hn
  apply (ContinuousLinearMap.isUnit_iff_bijective.mp h).1
  rw [map_zero]
  exact sub_eq_zero.mpr he.symm

/-- A normalized real pair necessarily comes from the unique unstable
branch furnished by Lemma 2.5. -/
theorem match_tau (P : Data) {t : ℝ} (hb : Bounds F P d c C δ)
    (ht : Unstable F P d c C t) (hτ : 0 < τ) (hp : RealPair F P τ v) : τ = t := by
  have hs := spectrum_of_pair (K_nonneg F P hb) hp.1
  have hlt : -τ^2 < 3*d*(1+P.B)*(c*θ P) := by
    have := hb.hd
    have := hb.hc
    have := P.hB
    have := θ_pos P
    exact (neg_neg_of_pos (sq_pos_of_pos hτ)).trans (by positivity)
  have hq := (ht.low_spectrum _ hlt).mp hs
  exact (sq_eq_sq₀ hτ.le ht.positive.le).mp (neg_injective hq)

def centered (P : Data) (τ : ℝ) (v : H F × H F) (x : ℝ) :=
  second F P τ v x - amp F v.2

/-- Projecting off the profile corresponds to subtracting the constant β
from the representative of the second quotient. -/
theorem centered_rep (P : Data) (ht : 0 < τ) (hp : RealPair F P τ v) :
    Represents F (cut (profile F) v.2) (centered F P τ v) := by
  rw [cut_apply,show ⟪profile F, v.2⟫_ℂ = (amp F v.2 : ℂ) from real_inner hp.2.2]
  filter_upwards [Lp.coeFn_sub v.2 ((amp F v.2 : ℂ) • profile F),
    Lp.coeFn_smul (amp F v.2 : ℂ) (profile F),profile_ae F,
    (represents F P v ht hp).2] with x ha hb hc hd
  simp only [ha,hb,hc,hd,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,centered,
    Complex.ofReal_sub,Complex.ofReal_mul]
  ring

theorem centered_smooth (ht : 0 < τ) (hp : RealPair F (physical r) τ v) :
    ContDiff ℝ ∞ (centered F (physical r) τ v) :=
  (smooth F v r ht hp).2.sub contDiff_const

theorem centered_system (P : Data) (ht : 0 < τ) (hp : RealPair F P τ v) {x : ℝ}
    (hx : x ∈ plus F) :
    (U F P).value x * first F P τ v x + τ^2 * centered F P τ v x =
      R F P.G 1 v.1 x - τ^2 * amp F v.2 ∧
    (U F P).value x * centered F P τ v x - first F P τ v x =
      R F P.G (-1) (cut (profile F) v.2) x - γ F P x * amp F v.2 := by
  rw [minus_cut F _ hx hp.2.2,centered]
  obtain ⟨h₁,h₂⟩ := system F P v ht x
  constructor <;> linarith only [h₁,h₂]

/-- Uniform data for the induction. The frequency and shear do not enter
the constants d and A. -/
structure Input (r : Regime) (τ : ℝ) (v : H F × H F) (d A : ℝ) : Prop where
  positive : 0 < τ
  pair : RealPair F (physical r) τ v
  amp_pos : 0 < amp F v.1
  beta_pos : 0 < amp F v.2
  lower : ∀ x ∈ plus F, d * (1+r.B) ≤ (U F (physical r)).value x
  beta : θ (physical r) * amp F v.2 ≤ A * amp F v.1
  xi : amp F v.1 ≤ ‖v.1‖
  eta : amp F v.1 ≤ A * (1+r.B) * ‖v.2‖
  height : amp F v.2 ≤ ‖v.2‖
  zero : ∀ x ∈ plus F, |first F (physical r) τ v x| ≤ A * amp F v.1 ∧
    |centered F (physical r) τ v x| ≤ A * amp F v.1 / (1+r.B)

theorem beta_scale {P : Data} {X : ℝ} (hc : 0 < c) (hs : Sizes F P v c C X δ) :
    θ P * amp F v.2 ≤ (1/√c * (2/√c)) * amp F v.1 := by
  have hp := Real.sqrt_pos.mpr hc
  have hθ := θ_pos P
  have he : √(θ P) ≤ 2/√c * amp F v.1 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hp]
    linarith only [hs.lower]
  have h := mul_le_mul ((mul_le_mul_of_nonneg_right hs.height.1
    (Real.sqrt_nonneg (θ P))).trans hs.height.2) he (Real.sqrt_nonneg _) (by positivity)
  rwa [mul_assoc (amp F v.2),Real.mul_self_sqrt hθ.le,mul_comm (amp F v.2),
    ← mul_assoc] at h

/-- In the second equation the same centering as in Lemma 2.6(i)
bounds the quotient after subtracting β. -/
private theorem initial_center {u t y z a b d M A : ℝ} (ha : 0 ≤ a) (hd : 0 < d)
    (hm : 0 < M) (hu : d*M ≤ u) (hA : 1/d ≤ A)
    (h₁ : |t-a| ≤ a/2) (h₂ : |z-u*b+a| ≤ a/2) (he : u*y-t = z) :
    |y-b| ≤ A*a/M := by
  rw [le_div_iff₀ hm]
  apply (mul_le_mul_iff_right₀ hd).mp
  calc
    _ ≤ u * |y-b| := by
      rw [mul_comm |y-b| M,← mul_assoc]
      exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)
    _ = |z-u*b+a+(t-a)| := by
      conv_lhs => lhs; rw [← abs_of_pos ((mul_pos hd hm).trans_le hu)]
      rw [← abs_mul,← he]
      ring_nf
    _ ≤ a := by linarith only [h₁,h₂,abs_add_le (z-u*b+a) (t-a)]
    _ ≤ _ := by
      rw [div_le_iff₀ hd] at hA
      linarith only [mul_le_mul_of_nonneg_right hA ha]

/-- A single thickness suffices for the entire induction and all r. -/
theorem inputs (ha : 0 < α) (h1 : α < 1) :
    ∃ ε d A : ℝ, 0 < ε ∧ 0 < d ∧ 0 < A ∧
    ∀ F : Front, F.ε ≤ ε → ∀ r : Regime, r.α = α → m F (physical r) < 0 →
    ∀ τ : ℝ, 0 < τ → ∀ v, RealPair F (physical r) τ v → Input F r τ v d A := by
  obtain ⟨c,C,k,L,hc,hC,hk,hL,hu⟩ := uniform_control ha h1
  obtain ⟨J,hJ,hg⟩ := uniform_gamma ha h1
  let d := d₀ α
  have hd : 0 < d := d₀_pos ha h1
  let N := coefficient α d c C k L J
  have hN : 0 < N := lt_max_of_lt_left (by positivity)
  obtain ⟨ε,hε,_,he⟩ := choose_thickness h1
    (lt_min (threshold_pos hd hc hC k L) (div_pos (by norm_num : (0:ℝ) < 1/2) hN))
  let A := max (max (1/√c * (2/√c)) C) (max 2 (1/d))
  have hA₁ : 1/√c * (2/√c) ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  have hA₂ : C ≤ A := (le_max_right _ _).trans (le_max_left _ _)
  have hA₃ : 2 ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hA₄ : 1/d ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨ε,d,A,hε,hd,hC.trans_le hA₂,?_⟩
  intro F hf r hr hm τ ht v hv
  obtain ⟨hb,hs⟩ := le_min_iff.mp (he F.ε ⟨F.small.1,hf⟩)
  have h := hu F (hb.trans (min_le_left _ _)) r hr
  obtain ⟨t,ht'⟩ := spectrum_of_negative F _ h.bounds hm
  obtain rfl := match_tau F _ h.bounds ht' ht hv
  have hsz := h.sizes hb ht hv
  have hβ := (beta_scale F hc hsz).trans (mul_le_mul_of_nonneg_right hA₁ hsz.pos.le)
  have hU (x : ℝ) (hx : x ∈ plus F) : d * (1+r.B) ≤ (U F (physical r)).value x :=
    (mul_le_mul_of_nonneg_right (show d ≤ 4*d by linarith) (by linarith [r.hB])).trans
      (U_lower F _ h.bounds x hx)
  refine ⟨ht,hv,hsz.pos,hsz.pos',hU,hβ,hsz.width.1,?_,hsz.height.1,?_⟩
  · have hη := (K F (physical r)).le_opNorm v.2
    rw [hv.1.1] at hη
    exact hsz.width.1.trans <| hη.trans <| mul_le_mul_of_nonneg_right
      (h.normK.trans (mul_le_mul_of_nonneg_right hA₂ (by linarith [(physical r).hB]))) (norm_nonneg _)
  intro x hx
  have hδ := F.small.1.trans_le h.bounds.thin
  have hs' : coefficient r.α d c C k L J * error α F.ε * amp F v.1 ≤ amp F v.1 / 2 := by
    rw [hr]
    rw [le_div_iff₀ hN] at hs
    change N * _ * _ ≤ _
    linarith only [mul_le_mul_of_nonneg_right hs hsz.pos.le]
  have h₁ := (first_close F v r hx h hv ht' hsz hm hJ (hg F r hr)).trans hs'
  have h₂ := (second_residual F v r hx h hv ht' hsz hm hJ (hg F r hr)).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right _ _) hδ.le) hsz.pos.le).trans hs')
  refine ⟨?_,initial_center hsz.pos.le hd (by linarith [r.hB]) (hU x hx) hA₄ h₁ h₂
    (system F _ v ht x).2⟩
  rw [abs_le] at h₁ ⊢
  constructor <;> linarith only [h₁,hsz.pos,mul_le_mul_of_nonneg_right hA₃ hsz.pos.le]

/-- Differentiation is local on the closed face. No assertion on the
equations at artificially chosen exterior values is required. -/
theorem centered_jet (h : Input F r τ v d A) (n : ℕ) (hx : x ∈ plus F) :
    let P := physical r
    let f := first F P τ v
    let g := centered F P τ v
    let U₀ := (U F P).value
    iteratedDeriv (n+1) (U₀*f) x + τ^2 * iteratedDeriv (n+1) g x =
      iteratedDeriv (n+1) (R F P.G 1 v.1) x ∧
    iteratedDeriv (n+1) (U₀*g) x - iteratedDeriv (n+1) f x =
      iteratedDeriv (n+1) (R F P.G (-1) (cut (profile F) v.2)) x -
        iteratedDeriv (n+1) (γ F P) x * amp F v.2 := by
  intro P f g U₀
  have hf : ContDiff ℝ ∞ f := (smooth F v r h.positive h.pair).1
  have hg : ContDiff ℝ ∞ g := centered_smooth F h.positive h.pair
  have hf' : ContDiff ℝ (n+1 : ℕ) f := hf.of_le (by simp)
  have hg' : ContDiff ℝ (n+1 : ℕ) g := hg.of_le (by simp)
  have hu : ContDiff ℝ (n+1 : ℕ) U₀ := (U_smooth F r).of_le (by simp)
  have hγ : ContDiff ℝ (n+1 : ℕ) (γ F P) := (ModeGamma.smooth F r).of_le (by simp)
  have hX := R_gain F r (n := n) (represents F _ v h.positive h.pair).1
    (fun _ _ => (hf.of_le (by simp)).contDiffAt) r.hk.le 1
  have hY := R_gain F r (n := n) (centered_rep F _ h.positive h.pair)
    (fun _ _ => (hg.of_le (by simp)).contDiffAt) r.hk.le (-1)
  have h₁ : EqOn (fun y => (U₀*f) y + τ^2 * g y)
      (fun y => R F P.G 1 v.1 y - τ^2 * amp F v.2) (plus F) :=
    fun _ hy => (centered_system F P h.positive h.pair hy).1
  have h₂ : EqOn (fun y => (U₀*g) y - f y)
      (fun y => R F P.G (-1) (cut (profile F) v.2) y - γ F P y * amp F v.2) (plus F) :=
    fun _ hy => (centered_system F P h.positive h.pair hy).2
  have huf : ContDiff ℝ (n+1 : ℕ) (U₀*f) := hu.mul hf'
  have hug : ContDiff ℝ (n+1 : ℕ) (U₀*g) := hu.mul hg'
  constructor
  · have he' := jet_eq F (n := n+1) hx (huf.add (contDiff_const.mul hg')).contDiffAt
      (hX.sub contDiff_const).contDiffAt h₁
    rw [iteratedDeriv_fun_add huf.contDiffAt (contDiffAt_const.mul hg'.contDiffAt),
      iteratedDeriv_const_mul_field,iteratedDeriv_fun_sub hX.contDiffAt contDiffAt_const,
      iteratedDeriv_const,ite_eq_right (Nat.succ_ne_zero _),sub_zero] at he'
    exact he'
  · have he' := jet_eq F (n := n+1) hx (hug.sub hf').contDiffAt
      (hY.sub (hγ.mul contDiff_const)).contDiffAt h₂
    rw [iteratedDeriv_fun_sub hug.contDiffAt hf'.contDiffAt,
      iteratedDeriv_fun_sub hY.contDiffAt (hγ.contDiffAt.mul contDiffAt_const),
      iteratedDeriv_mul_const_field] at he'
    exact he'

private def stepBound (d p q : ℝ) := max (max (p/d) q) ((max (p/d) q + q) / d)

/-- The inversion has no loss in τ. The second bound gains the full
factor 1/(1+B) even when the first residual is as large as O((1+B)a). -/
private theorem invert {u M t a p q y : ℝ} (hd : 0 < d) (hM : 0 < M)
    (hu : d*M ≤ u) (ht : 0 ≤ t) (ha : 0 ≤ a) (hp : 0 ≤ p)
    (h₁ : |u*x+t*y| ≤ p*M*a) (h₂ : |u*y-x| ≤ q*a) :
    |x| ≤ stepBound d p q * a ∧ |y| ≤ stepBound d p q * a / M := by
  have hu' := (mul_pos hd hM).trans_le hu
  have h₁' : |u*x+t*y-u*0-t*0| ≤ u * (p/d*a) := by
    simp only [mul_zero,sub_zero]
    refine h₁.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hu (by positivity)))
    exact le_of_eq (by field_simp)
  have h₂' : |u*y-x-u*0+0| ≤ q*a := by simpa using h₂
  have hx := eliminate hu' ht h₁' h₂'
  rw [sub_zero,← max_mul_of_nonneg _ _ ha] at hx
  refine ⟨hx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ha),?_⟩
  rw [le_div_iff₀ hM]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) ha)
  rw [div_mul_eq_mul_div,le_div_iff₀ hd]
  calc
    _ ≤ u * |y| := by
      rw [mul_comm |y| M,mul_comm (M * |y|),← mul_assoc]
      exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)
    _ = |u*y-x+x| := by rw [sub_add_cancel,abs_mul,abs_of_pos hu']
    _ ≤ _ := by linarith only [hx,h₂,abs_add_le (u*y-x) x]

/-- One common estimate for the two rows. The next derivative is
present only through the commutator with multiplication by U_B. -/
theorem residual_bound (ha : 0 < α) (h1 : α < 1) (n : ℕ) :
    ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ r : Regime, r.α = α → ∀ s : ℝ, |s| ≤ 1 →
      ∀ w : H F, ∀ g : ℝ → ℝ, Represents F w g →
      (∀ x ∈ plus F, ContDiffAt ℝ ∞ g x) → ∀ B : ℝ, 0 ≤ B →
      (∀ i ≤ n, ∀ y ∈ plus F, |iteratedDeriv i g y| ≤ B) →
      ∀ x ∈ plus F,
        let P := physical r
        let u := (U F P).value
        |iteratedDeriv (n+1) (R F P.G s w) x -
          (iteratedDeriv (n+1) (u*g) x - u x * iteratedDeriv (n+1) g x)| ≤
          H₀ * (1+r.B) * B := by
  obtain ⟨D,hD,hd⟩ := row_bound F ha h1 n
  obtain ⟨E,hE,he⟩ := U_bound F ha h1 (n+1)
  refine ⟨D+2^(n+1)*E,by positivity,?_⟩
  intro r hr s hs w g hw hg B hb hB x hx P u
  have hX := hd r hr r.κ r.hk.le s hs w g hw hg B hb hB x hx
  have hf : ContDiffAt ℝ (n+1 : ℕ) u x := ((U_smooth F r).of_le (by simp)).contDiffAt
  have h₀ := r.hB
  have hU := lower_product hf ((hg x hx).of_le (by simp))
    (show 0 ≤ E * (1+r.B) by positivity) hb (fun i hi hi' => he r hr i hi hi' x hx)
      (fun i hi => hB i hi x hx)
  refine (abs_sub _ _).trans ((add_le_add hX hU).trans ?_)
  linarith only [mul_nonneg (mul_nonneg hD.le h₀) hb]

/-- The estimates before removing the centering of η. They retain the
factor (1+B) in the second row and hold uniformly for all lower orders. -/
theorem centered_bound (ha : 0 < α) (h1 : α < 1) (hd : 0 < d) (hA : 0 < A)
    (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ r : Regime, r.α = α → ∀ τ : ℝ, ∀ v, Input F r τ v d A →
    ∀ j ≤ n, ∀ x ∈ plus F,
      |iteratedDeriv j (first F (physical r) τ v) x| ≤ D * amp F v.1 ∧
      |iteratedDeriv j (centered F (physical r) τ v) x| ≤ D * amp F v.1 / (1+r.B) := by
  induction n with
  | zero =>
    refine ⟨A,hA,?_⟩
    intro r _ τ v h j hj x hx
    obtain rfl := Nat.eq_zero_of_le_zero hj
    simpa using h.zero x hx
  | succ n ih =>
    obtain ⟨D,hD,hder⟩ := ih
    obtain ⟨E,hE,he⟩ := residual_bound F ha h1 n
    obtain ⟨J,hJ,hj⟩ := ModeGamma.bound F ha h1 (n+1)
    let p := E*D
    let q := E*D+J*A
    let D' := stepBound d p q
    refine ⟨max D D',lt_max_of_lt_left hD,?_⟩
    intro r hr τ v h j ht x hx
    have h₀ := hder r hr τ v h
    have hb := r.hB
    have haa := h.amp_pos
    have hm : 0 < 1+r.B := by positivity
    rcases Nat.eq_or_lt_of_le ht with rfl|ht
    · have hs := smooth F v r h.positive h.pair
      have hX := he r hr 1 (by norm_num) v.1 _ (represents F _ v h.positive h.pair).1
        (fun _ _ => hs.1.contDiffAt) _ (mul_pos hD haa).le
        (fun i hi y hy => (h₀ i hi y hy).1) x hx
      have hY := he r hr (-1) (by norm_num) _ _ (centered_rep F _ h.positive h.pair)
        (fun _ _ => (centered_smooth F h.positive h.pair).contDiffAt)
        _ (div_pos (mul_pos hD haa) hm).le (fun i hi y hy => (h₀ i hi y hy).2) x hx
      obtain ⟨h₁,h₂⟩ := centered_jet F h n hx
      dsimp only at hX hY
      rw [← h₁,add_sub_sub_cancel] at hX
      have hγ := hj r hr x hx
      have hγ' : |iteratedDeriv (n+1) (γ F (physical r)) x * amp F v.2| ≤ J * A * amp F v.1 := by
        rw [abs_mul,abs_of_pos h.beta_pos]
        exact (mul_le_mul_of_nonneg_right hγ h.beta_pos.le).trans
          (by rw [mul_assoc, mul_assoc J]; exact mul_le_mul_of_nonneg_left h.beta hJ.le)
      have he₁ : |(U F (physical r)).value x * iteratedDeriv (n+1) (first F (physical r) τ v) x +
          τ^2 * iteratedDeriv (n+1) (centered F (physical r) τ v) x| ≤ p * (1+r.B) * amp F v.1 := by
        unfold p
        convert hX using 1 <;> ring_nf
      have he₂ : |(U F (physical r)).value x * iteratedDeriv (n+1) (centered F (physical r) τ v) x -
          iteratedDeriv (n+1) (first F (physical r) τ v) x| ≤ q * amp F v.1 := by
        rw [mul_assoc E, mul_div_cancel₀ _ hm.ne'] at hY
        refine le_trans ?_ ((add_le_add hY hγ').trans ?_)
        · have tri {x y z : ℝ} (e : x = y-z) : |x| ≤ |y| + |z| := e.symm ▸ abs_sub y z
          apply tri
          linarith only [h₂]
        · unfold q
          exact le_of_eq (by ring)
      obtain ⟨hf,hg⟩ := invert hd hm (h.lower x hx) (sq_nonneg _) haa.le
        (mul_pos hE hD).le he₁ he₂
      have hm' := mul_le_mul_of_nonneg_right (le_max_right D D') haa.le
      exact ⟨hf.trans hm',hg.trans (div_le_div_of_nonneg_right hm' hm.le)⟩
    · have hm' := mul_le_mul_of_nonneg_right (le_max_left D D') haa.le
      obtain ⟨hf,hg⟩ := h₀ j (Nat.le_of_lt_succ ht) x hx
      exact ⟨hf.trans hm',hg.trans (div_le_div_of_nonneg_right hm' hm.le)⟩

/-- Put back the profile coefficient. The derivative of this constant
vanishes at all positive orders. -/
theorem uncenter (h : Input F r τ v d A) (hD : 0 < B)
    (hg : |iteratedDeriv n (centered F (physical r) τ v) x| ≤ B * amp F v.1 / (1+r.B)) :
    |iteratedDeriv n (second F (physical r) τ v) x| ≤ (B*A+1) * ‖v.2‖ := by
  have hb := r.hB
  have ht : B * amp F v.1 / (1+r.B) ≤ B * A * ‖v.2‖ := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h.eta hD.le]
  have hs : ContDiff ℝ n (second F (physical r) τ v) :=
    (smooth F v r h.positive h.pair).2.of_le (by simp)
  unfold centered at hg
  rw [iteratedDeriv_fun_sub hs.contDiffAt contDiffAt_const,iteratedDeriv_const] at hg
  have hc : |if n = 0 then amp F v.2 else 0| ≤ ‖v.2‖ := by
    split
    · rw [abs_of_pos h.beta_pos]
      exact h.height
    · rw [abs_zero]
      exact norm_nonneg _
  rw [add_mul,one_mul]
  have tri {x y a b : ℝ} (h₁ : |x-y| ≤ a) (h₂ : |y| ≤ b) : |x| ≤ a+b := by
    have h' := (abs_add_le (x-y) y).trans (add_le_add h₁ h₂)
    rwa [sub_add_cancel] at h'
  exact tri (hg.trans ht) hc

/-- Lemma 2.6(ii), first two estimates, with the choice of thickness
before every derivative order, and the constants before κ, B and τ. -/
theorem uniform (ha : 0 < α) (h1 : α < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ F : Front, F.ε ≤ ε → ∀ n : ℕ, ∃ D : ℝ, 0 < D ∧
    ∀ r : Regime, r.α = α → m F (physical r) < 0 → ∀ τ : ℝ, 0 < τ →
    ∀ v, RealPair F (physical r) τ v → ∀ x ∈ plus F,
      |iteratedDeriv n (first F (physical r) τ v) x| ≤ D * ‖v.1‖ ∧
      |iteratedDeriv n (second F (physical r) τ v) x| ≤ D * ‖v.2‖ := by
  obtain ⟨ε,d,A,hε,hd,hA,h⟩ := inputs ha h1
  refine ⟨ε,hε,?_⟩
  intro F hf n
  obtain ⟨B,hB,hb⟩ := centered_bound F ha h1 hd hA n
  refine ⟨max B (B*A+1),lt_max_of_lt_left hB,?_⟩
  intro r hr hm τ ht v hv x hx
  have hin := h F hf r hr hm τ ht v hv
  obtain ⟨hf,hg⟩ := hb r hr τ v hin n le_rfl x hx
  exact ⟨hf.trans (mul_le_mul (le_max_left _ _) hin.xi hin.amp_pos.le
    (le_trans hB.le (le_max_left _ _))),
    (uncenter F hin hB hg).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩

end Gsqg.ModeDerivative

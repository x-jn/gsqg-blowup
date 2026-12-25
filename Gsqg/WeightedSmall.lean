module

public import Gsqg.WeightedStable
public import Gsqg.GrowthShift

@[expose] public section

/-!
# Four frequency ranges of the physical frozen group

Lemma 2.10. The norm on pairs is the Hilbert product norm. The growth
rate on the unstable band is κτ with τ the positive square root of
the dispersion branch. At the crossing the short-time bound alone applies.
-/

noncomputable section
open Set
namespace Gsqg.WeightedSmall

open Weighted WeightedBlock WeightedProjection WeightedGroup
open CriticalBand CriticalWindow Dispersion

variable {F : Front} {P : Data} {p : H F × H F}
variable {α B x L a R c C N τ u t d : ℝ}

/-- One normalized real pair for both signs and every group estimate. -/
structure Active (F : Front) (P : Data) (p : H F × H F) (τ c C N : ℝ) : Prop where
  negative : m F P < 0
  positive : 0 < τ
  mode : RealPair F P τ p
  lower : c * |m F P| * θ P ≤ τ^2
  upper : τ^2 ≤ 2*C * |m F P| * θ P
  project : ProjectionBounds F P p τ c C
  group : Growth F P p τ N

/-- Select the thickness before varying the front, frequency or shear. -/
theorem uniform_active (ha : 0 < α) (h1 : α < 1) :
    ∃ ε c C N : ℝ, 0 < ε ∧ ε ≤ 1/4 ∧ 0 < c ∧ 0 < C ∧ 0 < N ∧
      ∀ F : Front, F.ε ≤ ε → Thin α F ∧ ∀ B : ℝ, ∀ hb : 0 ≤ B, ∀ x : ℝ,
        let P := input ha h1 hb x
        m F P < 0 → Active F P (modes F P) (√(square F P)) c C N := by
  obtain ⟨c,C,k,l,hc,hC,_,_,hb⟩ := ModeScale.uniform_control ha h1
  have hd := d₀_pos ha h1
  obtain ⟨ε,hε,hε',he⟩ := ModeScale.choose_thickness h1
    (lt_min (ModeScale.threshold_pos hd hc hC k l) (show 0 < d₀ α / 8 by positivity))
  let N := 1 + groupCost (d₀ α) c C k
  have hN : 0 < N := by
    have hcost := cost_pos hc hC
    have hm : 0 < modeCost c C := hcost.trans_le (le_max_right _ _)
    unfold N groupCost stableCost
    positivity
  refine ⟨ε,c,C,N,hε,hε',hc,hC,hN,?_⟩
  intro F hf
  have h := he F.ε ⟨F.small.1,hf⟩
  have ht : Thin α F := by unfold Thin; linarith only [h.trans (min_le_right _ _)]
  refine ⟨ht,?_⟩
  intro B hB x P hm
  have hctrl := hb F (ht.small ha h1) (regime ha h1 hB x) rfl
  obtain ⟨_,_,hut,hp⟩ := front_root hctrl.bounds hm
  have hs := h.trans (min_le_left _ _)
  exact ⟨hm,hut.positive,hp,hut.lower,hut.upper,bounds_of_control hctrl hs hm hut hp,
    group_estimates F P hctrl hm hut hp (hctrl.estimates hs hm hut hp)⟩

/-- Summary shift at the end of Lemma 2.10, valid even for large shear. -/
theorem shift (ha : 0 < α) (h1 : α < 1) :
    ∃ A > 0, ∀ F, ∀ h : Thin α F, ∀ B : ℝ, 0 ≤ B →
      0 ≤ critical ha h1 h 0 - critical ha h1 h B ∧
      critical ha h1 h 0 - critical ha h1 h B ≤ A * B := by
  obtain ⟨K,hk⟩ := critical_lipschitz ha h1
  refine ⟨(K:ℝ)+1,by positivity,?_⟩
  intro F h B hB
  have hd := (critical_decreases ha h1 h).antitoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hB) hB
  have ht := (hk F h).dist_le_mul _ (mem_Ici.mpr le_rfl) _ (mem_Ici.mpr hB)
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hd),
    zero_sub,abs_neg,abs_of_nonneg hB] at ht
  exact ⟨sub_nonneg.mpr hd,by linarith only [ht,hB]⟩

/-- Uniform lower bound for half of the unperturbed threshold. -/
theorem half_lower (ha : 0 < α) (h1 : α < 1) :
    ∃ r > 0, ∀ F, ∀ h : Thin α F, r ≤ critical ha h1 h 0 / 2 := by
  have hp := critHigh_pos ha h1
  refine ⟨(critHigh α)^((α-1)⁻¹ : ℝ) / 2, by positivity,?_⟩
  intro F h
  have hw := critical_spec ha h1 h (le_refl 0)
  have hu := hw.powers.2
  rw [add_zero,mul_one] at hu
  have hn := sub_neg.mpr h1
  have he := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hw.pos _) hu (inv_neg_iff.mpr hn).le
  rw [← Real.rpow_mul hw.pos.le, mul_inv_cancel₀ hn.ne,Real.rpow_one] at he
  exact div_le_div_of_nonneg_right he zero_le_two

theorem covers_low {ha : 0 < α} {h1 : α < 1} {h : Thin α F} {B₁ : ℝ}
    (hb : 0 ≤ B) (hb' : B ≤ B₁)
    (hnear : 3/4 * critical ha h1 h 0 ≤ critical ha h1 h B₁)
    (hx : x ≤ critical ha h1 h 0 / 2) :
    x ≤ 2/3 * critical ha h1 h B := by
  have hdec := (critical_decreases ha h1 h).antitoneOn
    (mem_Ici.mpr hb) (mem_Ici.mpr (hb.trans hb')) hb'
  linarith

def scale (α B x : ℝ) := (√(1 + B * x ^ (-1-α)))⁻¹

theorem scale_pos (α : ℝ) (hb : 0 ≤ B) (hx : 0 < x) : 0 < scale α B x := by
  unfold scale
  positivity

theorem scale_le_one (α : ℝ) (hb : 0 ≤ B) (hx : 0 < x) : scale α B x ≤ 1 := by
  have hs := Real.sqrt_le_sqrt (show 1 ≤ 1 + B * x ^ (-1-α) from
    le_add_of_nonneg_right (by positivity))
  rw [Real.sqrt_one] at hs
  exact inv_le_one_of_one_le₀ hs

theorem scale_sq (α : ℝ) (hb : 0 ≤ B) (hx : 0 < x) :
    scale α B x ^ 2 = x ^ (1+α) / (B + x ^ (1+α)) := by
  unfold scale
  rw [inv_pow,Real.sq_sqrt (by positivity),show -1-α = -(1+α) by ring,Real.rpow_neg hx.le]
  have h := Real.rpow_pos_of_pos hx (1+α)
  field_simp
  ring

theorem power (α : ℝ) (hx : 0 < x) : x^2 * x^(α-1) = x^(1+α) := by
  rw [← Real.rpow_two,← Real.rpow_add hx]
  congr 1
  ring

variable {ha : 0 < α} {h1 : α < 1} {hb : 0 ≤ B}

/-- Two-sided comparison before removing either part of ϑ. -/
structure LowData (M T x B α a A D K : ℝ) : Prop where
  lower : a * x^(α-1) ≤ M
  upper : M ≤ A * x^(α-1)
  tlow : (B + x^(1+α))/K ≤ T
  thigh : T ≤ B + x^(1+α)
  small : T ≤ D * x^(α-1)

def lowA (α R : ℝ) := lower α R * (1-α) / 3

theorem lowA_pos (h1 : α < 1) (R : ℝ) : 0 < lowA α R :=
  div_pos (mul_pos (lower_pos h1 R) (sub_pos.mpr h1)) (by norm_num)

theorem low_data (H : Crossing F ha h1 hb L) (hr : L ≤ R)
    (hx : 0 < x) (hl : x ≤ 2/3 * L) :
    let P := input ha h1 hb x
    LowData |m F P| (θ P) x B α (lowA α R) (upper α) (critLow α)⁻¹ (cap α R) := by
  intro P
  have hw : x < L := by linarith only [hl,H.pos]
  have hu := (H.left_difference hr hx hw.le).2
  have hk : P.κ = x := ite_eq_left hx
  have ht : θ P = B + min 1 (x^(1+α)) := by rw [θ,low,hk]; rfl
  have h₁ := compare_weight ha hb (show x ∈ Ioo 0 R from ⟨hx,hw.trans_le hr⟩)
  rw [ht]
  refine ⟨?_,hu.trans (mul_le_mul_of_nonneg_left (sub_le_self _
    (Real.rpow_nonneg H.pos.le _)) (upper_pos h1).le),h₁.1,h₁.2,?_⟩
  · have h₂ := low_negative H hr hx hl
    rw [abs_of_neg (H.left x ⟨hx,hw⟩)]
    unfold lowA
    linarith only [h₂]
  · rw [le_inv_mul_iff₀ (critLow_pos ha h1)]
    refine le_trans ?_ (H.powers.1.trans (Real.rpow_le_rpow_of_nonpos hx hw.le (sub_nonpos.mpr h1.le)))
    exact mul_le_mul_of_nonneg_left (by linarith only [min_le_left (1:ℝ) (x^(1+α))])
      (critLow_pos ha h1).le

section Low

variable {M T A D K : ℝ} (h : LowData M T x B α a A D K)
include h

theorem LowData.ratio (ha : 0 < a) (hD : 0 < D) : T ≤ D/a * M := by
  refine h.small.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h.lower
    (show 0 ≤ D / a by positivity)))
  field_simp

theorem LowData.principal (hx : 0 < x) (hb : 0 ≤ B) (ht : 0 < T)
    (ha : 0 < a) (hA : 0 < A) (hK : 0 < K) :
    √a * scale α B x ≤ x * √(M / T) ∧
    x * √(M / T) ≤ √(A*K) * scale α B x := by
  have hm := (mul_pos ha (Real.rpow_pos_of_pos hx (α-1))).trans_le h.lower
  have hs := scale_pos α hb hx
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt ha.le,scale_sq α hb hx,mul_pow,
      Real.sq_sqrt (div_nonneg hm.le ht.le),← mul_div_assoc,← mul_div_assoc]
    refine div_le_div₀ (by positivity) ?_ ht h.thigh
    rw [← power α hx,mul_left_comm a]
    exact mul_le_mul_of_nonneg_left h.lower (sq_nonneg _)
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt (div_nonneg hm.le ht.le),
      Real.sq_sqrt (by positivity),scale_sq α hb hx,← mul_div_assoc]
    refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h.upper (sq_nonneg x))
      (by positivity) h.tlow).trans_eq ?_
    rw [← power α hx]
    field_simp

def ratioSum (M T : ℝ) := √(M/T) + √(T/M)

theorem LowData.relative (hx : 0 < x) (hb : 0 ≤ B) (ht : 0 < T)
    (ha : 0 < a) (hA : 0 < A) (hD : 0 < D) (hK : 0 < K) :
    √a * scale α B x ≤ x * ratioSum M T ∧
    x * ratioSum M T ≤ (1 + D/a) * √(A*K) * scale α B x := by
  obtain ⟨hl,hu⟩ := h.principal hx hb ht ha hA hK
  have hm := (mul_pos ha (Real.rpow_pos_of_pos hx (α-1))).trans_le h.lower
  have hj := (div_le_iff₀ hm).mpr (h.ratio ha hD)
  have he : √(T/M) = T/M * √(M/T) := by
    rw [Real.sqrt_div ht.le, Real.sqrt_div hm.le]
    field_simp
    rw [Real.sq_sqrt ht.le,Real.sq_sqrt hm.le]
    ring
  unfold ratioSum
  rw [mul_add]
  refine ⟨hl.trans (le_add_of_nonneg_right (by positivity)),?_⟩
  rw [he, mul_assoc (1 + D/a)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (show 0 ≤ 1 + D/a by positivity))
  linarith only [mul_le_mul_of_nonneg_right hj (show 0 ≤ x * √(M/T) by positivity)]

def shape (α B x : ℝ) := x^(2+2*α) + B*x^(1+α)

theorem LowData.growth (hx : 0 < x) (hb : 0 ≤ B) (ht : 0 < T)
    (ha : 0 < a) (hA : 0 < A) (hK : 0 < K) (hc : 0 < c) (hC : 0 < C)
    (hl : c*M*T ≤ τ^2) (hu : τ^2 ≤ 2*C*M*T) :
    c*a/K * shape α B x ≤ (x*τ)^2 ∧ (x*τ)^2 ≤ 2*C*A * shape α B x := by
  have he : shape α B x = x^(1+α) * (B+x^(1+α)) := by
    rw [shape, show 2+2*α = 1+α+(1+α) by ring,Real.rpow_add hx]
    ring
  have he' : shape α B x = x^2 * x^(α-1) * (B+x^(1+α)) := by rw [power α hx,he]
  rw [he',mul_pow]
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (sq_nonneg _))
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul_of_nonneg_left h.lower hc.le) h.tlow (by positivity)
        (mul_nonneg hc.le ((mul_pos ha (Real.rpow_pos_of_pos hx _)).le.trans h.lower)))
      (sq_nonneg _))
    field_simp
  · refine (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul
      (mul_le_mul_of_nonneg_left h.upper (by positivity : 0 ≤ 2*C))
      h.thigh ht.le (by positivity)) (sq_nonneg _)).trans_eq ?_
    ring

theorem LowData.short (hx : 0 < x) (t : ℝ) :
    x * (x * (M+T) * |t|) ≤ (A+D) * (x^(1+α) * |t|) := by
  rw [← power α hx]
  linarith only [mul_le_mul_of_nonneg_right (add_le_add h.upper h.small)
    (show 0 ≤ x^2 * |t| by positivity)]

end Low


section Estimates

variable {a A D K : ℝ}

theorem norm_pair_le (v : Pair F) : ‖v‖ ≤ ‖v.fst‖ + ‖v.snd‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  nlinarith only [mul_nonneg (norm_nonneg v.fst) (norm_nonneg v.snd)]

def forceCost (c C a A D K : ℝ) := cost c C / 2 * (1 + √(D/a) + √(A*K))

theorem forceCost_pos (hc : 0 < c) (hC : 0 < C) (a A D K : ℝ) :
    0 < forceCost c C a A D K := by
  have := cost_pos hc hC
  unfold forceCost
  positivity

theorem Active.force (h : Active F P p τ c C N)
    (hl : LowData |m F P| (θ P) P.κ P.B P.α a A D K)
    (hc : 0 < c) (hC : 0 < C) (ha : 0 < a) (hA : 0 < A) (hD : 0 < D) (hK : 0 < K)
    (hu : |u| = τ) (v w : H F) :
    let X := proj F p u (forcing F P.κ v w)
    let b := forceCost c C a A D K
    ‖X.fst‖ ≤ b * P.κ * (‖v‖ + ‖w‖) ∧ ‖X.snd‖ ≤ b * (‖v‖ + P.κ * ‖w‖) := by
  intro X b
  have hx := P.hk
  have hn := abs_pos.mpr h.negative.ne
  have h₁ := Real.sqrt_le_sqrt ((div_le_iff₀ hn).mpr (hl.ratio ha hD))
  have h₂ := (hl.principal hx P.hB (θ_pos P) ha hA hK).2.trans
    (mul_le_of_le_one_right (Real.sqrt_nonneg _) (scale_le_one P.α P.hB hx))
  obtain ⟨he,hv,hw⟩ := h.project.forced u hu v w
  have hf : X.fst = coeff F p u (forcing F P.κ v w) • p.1 := by
    unfold X
    rw [he]
    rfl
  have hs : ‖X.snd‖ = ‖coeff F p u (forcing F P.κ v w) • ((τ : ℂ) • p.2)‖ := by
    unfold X
    rw [he]
    change ‖coeff F p u _ • (Complex.I * (u : ℂ)) • p.2‖ = _
    rw [norm_smul,norm_smul,norm_smul,norm_smul,norm_mul,Complex.norm_I,one_mul,
      Complex.norm_real,Real.norm_eq_abs,hu,Complex.norm_real,Real.norm_of_nonneg h.positive.le]
  have hz := cost_pos hc hC
  rw [hf,hs]
  unfold b forceCost
  constructor
  · refine hv.trans ?_
    linarith only [mul_le_mul_of_nonneg_right h₁
      (show 0 ≤ cost c C * P.κ * ‖w‖ by positivity),
      show 0 ≤ cost c C * P.κ * (‖w‖ + √(D/a) * ‖v‖ + √(A*K) * (‖v‖+‖w‖)) by positivity]
  · refine hw.trans ?_
    linarith only [mul_le_mul_of_nonneg_right h₂
      (show 0 ≤ cost c C * ‖v‖ by positivity),
      show 0 ≤ cost c C * (‖v‖ + √(D/a) * (‖v‖ + P.κ*‖w‖) + √(A*K)*P.κ*‖w‖) by positivity]

theorem Active.force_evolve (h : Active F P p τ c C N)
    (hl : LowData |m F P| (θ P) P.κ P.B P.α a A D K)
    (hc : 0 < c) (hC : 0 < C) (ha : 0 < a) (hA : 0 < A) (hD : 0 < D) (hK : 0 < K)
    (hR : P.κ ≤ R) (hu : |u| = τ) (v w : H F) (t : ℝ) :
    let X := proj F p u (forcing F P.κ v w)
    ‖S F P t X‖ = Real.exp (P.κ*u*t) * ‖X‖ ∧
      ‖S F P t X‖ ≤ forceCost c C a A D K * (2+R) *
        Real.exp (P.κ*u*t) * (‖v‖ + P.κ * ‖w‖) := by
  intro X
  have hp : RealPair F P u p := by
    rcases le_total 0 u with hu' | hu'
    · rw [abs_of_nonneg hu'] at hu
      rw [hu]
      exact h.mode
    · rw [abs_of_nonpos hu'] at hu
      rw [neg_eq_iff_eq_neg.mp hu]
      exact negative_pair F P h.mode
  have he : ‖S F P t X‖ = Real.exp (P.κ*u*t) * ‖X‖ := by
    unfold X
    rw [proj_evolve F P hp, norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  refine ⟨he,?_⟩
  rw [he,mul_comm _ (Real.exp _),mul_assoc (Real.exp _)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  obtain ⟨hv,hw⟩ := h.force hl hc hC ha hA hD hK hu v w
  refine ((norm_pair_le _).trans (add_le_add hv hw)).trans ?_
  have hf := forceCost_pos hc hC a A D K
  have hk := P.hk
  have hr := hk.trans_le hR
  linarith only [mul_le_mul_of_nonneg_right hR (show 0 ≤ forceCost c C a A D K * ‖v‖ by positivity),
    show 0 ≤ forceCost c C a A D K * (‖v‖ + R * P.κ * ‖w‖) by positivity]

def transientCost (a A D K : ℝ) := max (A+D) ((1+D/a)*√(A*K))

theorem transientCost_pos (hA : 0 < A) (hD : 0 < D) (a K : ℝ) :
    0 < transientCost a A D K := lt_max_of_lt_left (add_pos hA hD)

theorem Active.low_group (h : Active F P p τ c C N)
    (hl : LowData |m F P| (θ P) P.κ P.B P.α a A D K)
    (hN : 0 < N) (ha : 0 < a) (hA : 0 < A) (hD : 0 < D) (hK : 0 < K) (t : ℝ) :
    P.κ * ‖S F P t‖ ≤ N * (1+transientCost a A D K) *
      (P.κ + min 1 (P.κ^(1+P.α)*|t|)) * Real.exp (P.κ*τ*|t|) := by
  have hk := P.hk
  let z := P.κ^(1+P.α)*|t|
  let b := transientCost a A D K
  have hp : 0 < b := transientCost_pos hA hD a K
  have hz : 0 ≤ z := by unfold z; positivity
  have hj := (hl.relative hk P.hB (θ_pos P) ha hA hD hK).2
  have hm : P.κ * loss F P t ≤ b * min 1 z := by
    rw [loss,mul_min_of_nonneg _ _ hp.le,mul_one,mul_min_of_nonneg _ _ hk.le]
    exact le_min ((min_le_right ..).trans ((hj.trans (mul_le_of_le_one_right (by positivity)
      (scale_le_one P.α P.hB hk))).trans (le_max_right ..)))
      ((min_le_left ..).trans ((hl.short hk t).trans
        (mul_le_mul_of_nonneg_right (le_max_left ..) hz)))
  have hn : P.κ * (1 + loss F P t) ≤ (1+b)*(P.κ + min 1 z) := by
    linarith only [hm,mul_pos hp hk,le_min zero_le_one hz]
  refine (mul_le_mul_of_nonneg_left (h.group.full t) hk.le).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hn
    (show 0 ≤ N * Real.exp (P.κ*τ*|t|) by positivity)]

theorem Active.low_evolve (h : Active F P p τ c C N)
    (hl : LowData |m F P| (θ P) P.κ P.B P.α a A D K)
    (hN : 0 < N) (ha : 0 < a) (hA : 0 < A) (hD : 0 < D) (hK : 0 < K)
    (hR : P.κ ≤ R) (v w : H F) (t : ℝ) :
    ‖S F P t (forcing F P.κ v w)‖ ≤ N * (1+transientCost a A D K) * (R+1) *
      Real.exp (P.κ*τ*|t|) * (‖v‖ + ‖w‖) := by
  have hk := P.hk
  have hp := transientCost_pos hA hD a K
  have hf : ‖forcing F P.κ v w‖ ≤ P.κ * (‖v‖ + ‖w‖) := by
    refine (norm_pair_le _).trans_eq ?_
    change ‖(P.κ : ℂ) • v‖ + ‖(P.κ : ℂ) • w‖ = _
    rw [norm_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg hk.le,mul_add]
  apply ((S F P t).le_opNorm _).trans
  refine (mul_le_mul_of_nonneg_left hf (norm_nonneg _)).trans ?_
  rw [← mul_assoc,mul_comm _ P.κ]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (h.low_group hl hN ha hA hD hK t).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hR (min_le_left ..))
    (by positivity)) (Real.exp_pos _).le

end Estimates



theorem growth_eq {h : Thin α F} (hx : x ∈ Ioo 0 (critical ha h1 h B)) :
    let P := input ha h1 hb x
    GrowthShift.growth ha h1 h hb x = P.κ * √(square F P) := by
  intro P
  have hk : P.κ = x := ite_eq_left hx.1
  rw [GrowthShift.growth,Band.growth,Band.rate,ite_eq_left hx,hk]
  rfl

/-- Part (I) with explicit constants. The component and evolution statements
use the same pair, for either sign of the real eigenvalue. -/
structure Low (F : Front) (P : Data) (p : H F × H F) (τ c C N a A D K R : ℝ) : Prop where
  active : Active F P p τ c C N
  scale_bound : scale P.α P.B P.κ ≤ 1
  projection : ∀ u : ℝ, |u| = τ →
    lowerCost c C * √a * scale P.α P.B P.κ ≤ P.κ * ‖proj F p u‖ ∧
    P.κ * ‖proj F p u‖ ≤ cost c C / 2 * ((1+D/a)*√(A*K)) * scale P.α P.B P.κ
  zero : ‖projZero F p τ‖ ≤ N
  center : ∀ t, ‖S F P t ∘L projZero F p τ‖ ≤ N
  sigma2 : c*a/K * shape P.α P.B P.κ ≤ (P.κ*τ)^2 ∧
    (P.κ*τ)^2 ≤ 2*C*A * shape P.α P.B P.κ
  group : ∀ t, P.κ * ‖S F P t‖ ≤ N * (1+transientCost a A D K) *
      (P.κ + min 1 (P.κ^(1+P.α)*|t|)) * Real.exp (P.κ*τ*|t|)
  forced : ∀ u : ℝ, |u| = τ → ∀ v w : H F,
    let X := proj F p u (forcing F P.κ v w)
    let b := forceCost c C a A D K
    ‖X.fst‖ ≤ b * P.κ * (‖v‖ + ‖w‖) ∧ ‖X.snd‖ ≤ b * (‖v‖ + P.κ * ‖w‖)
  forced_proj : ∀ u : ℝ, |u| = τ → ∀ v w : H F, ∀ t : ℝ,
    let X := proj F p u (forcing F P.κ v w)
    ‖S F P t X‖ = Real.exp (P.κ*u*t) * ‖X‖ ∧
      ‖S F P t X‖ ≤ forceCost c C a A D K * (2+R) *
        Real.exp (P.κ*u*t) * (‖v‖ + P.κ * ‖w‖)
  forced_group : ∀ v w : H F, ∀ t : ℝ,
    ‖S F P t (forcing F P.κ v w)‖ ≤ N * (1+transientCost a A D K) * (R+1) *
      Real.exp (P.κ*τ*|t|) * (‖v‖ + ‖w‖)

theorem Active.low {A D K : ℝ} (h : Active F P p τ c C N)
    (hl : LowData |m F P| (θ P) P.κ P.B P.α a A D K)
    (hc : 0 < c) (hC : 0 < C) (hN : 0 < N)
    (ha : 0 < a) (hA : 0 < A) (hD : 0 < D) (hK : 0 < K) (hR : P.κ ≤ R) :
    Low F P p τ c C N a A D K R := by
  have hx := P.hk
  have ht := θ_pos P
  refine ⟨h,scale_le_one P.α P.hB hx,?_,h.group.zero,h.group.remainder,
    hl.growth hx P.hB ht ha hA hK hc hC h.lower h.upper,h.low_group hl hN ha hA hD hK,
    fun _ => h.force hl hc hC ha hA hD hK,fun _ => h.force_evolve hl hc hC ha hA hD hK hR,
    h.low_evolve hl hN ha hA hD hK hR⟩
  intro u hu
  obtain ⟨hl',hu'⟩ := hl.relative hx P.hB ht ha hA hD hK
  unfold ratioSum at hl' hu'
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.project.lower u hu) hx.le)
    linarith only [mul_le_mul_of_nonneg_left hl' (lowerCost_pos hc hC).le]
  · refine (mul_le_mul_of_nonneg_left (h.project.upper u hu) hx.le).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hu' (div_nonneg (cost_pos hc hC).le zero_le_two)]

theorem fr_small_I (ha : 0 < α) (h1 : α < 1) :
    ∃ ε c C N R : ℝ, 0 < ε ∧ ε ≤ 1/4 ∧ 0 < c ∧ 0 < C ∧ 0 < N ∧ 0 < R ∧
    ∀ F : Front, F.ε ≤ ε → ∃ h : Thin α F, ∀ B : ℝ, ∀ hb : 0 ≤ B, ∀ x : ℝ,
      0 < x → x ≤ 2/3 * critical ha h1 h B →
      let P := input ha h1 hb x
      Low F P (modes F P) (√(square F P)) c C N (lowA α R) (upper α) (critLow α)⁻¹ (cap α R) R := by
  obtain ⟨ε,c,C,N,he,he',hc,hC,hN,hu⟩ := uniform_active ha h1
  obtain ⟨R,hR,hhi⟩ := high_scale ha h1
  refine ⟨ε,c,C,N,R,he,he',hc,hC,hN,hR,?_⟩
  intro F hf
  obtain ⟨h,hactive⟩ := hu F hf
  refine ⟨h,?_⟩
  intro B hb x hx hl P
  have hw := critical_spec ha h1 h hb
  have hl' : x < critical ha h1 h B := by linarith only [hw.pos,hl]
  have hr := critical_le ha h1 h hb hR (hhi R le_rfl)
  have hk : P.κ = x := ite_eq_left hx
  have hs : LowData |m F P| (θ P) P.κ P.B P.α (lowA α R) (upper α) (critLow α)⁻¹ (cap α R) := by
    rw [hk]
    exact low_data hw hr hx hl
  exact (hactive B hb x (hw.left x ⟨hx,hl'⟩)).low hs hc hC hN (lowA_pos h1 R) (upper_pos h1)
    (inv_pos.mpr (critLow_pos ha h1)) (cap_pos α R) (hk.le.trans (hl'.le.trans hr))


variable {M T A b r δ : ℝ}

def linearA (α R : ℝ) := stable α R * ((1-α) * R ^ (α-2))

theorem linearA_pos (ha : 0 < α) (h1 : α < 1) (hR : 0 < R) :
    0 < linearA α R :=
  mul_pos (stable_pos ha h1 R) (mul_pos (sub_pos.mpr h1) (Real.rpow_pos_of_pos hR _))

theorem gap_ratio (ha : 0 < a) (hd : 0 < δ) (hm : a*δ ≤ M) (ht : 0 ≤ T) (ht' : T ≤ 2) :
    √(T/M) * √δ ≤ √(2/a) := by
  have hh := (mul_pos ha hd).trans_le hm
  rw [← Real.sqrt_mul (div_nonneg ht hh.le)]
  apply Real.sqrt_le_sqrt
  rw [div_mul_eq_mul_div,div_le_div_iff₀ hh ha]
  linarith only [hm,mul_le_mul_of_nonneg_right ht' (mul_pos ha hd).le]

/-- Stable time factor at and above the crossing. At δ = 0 the second
entry of the minimum is infinite and only the time bound is used. -/
def stableTime (δ t : ℝ) : ℝ := if δ = 0 then |t| else min |t| (√δ)⁻¹

theorem absorb (hC : 0 < C) (hk : 1 ≤ a) (hu : u ≤ a*t) :
    C*(1+u) ≤ C*a*(1+t) := by
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [hk,hu]) hC.le

theorem fr_small_III (ha : 0 < α) (h1 : α < 1) :
    ∃ K > 0, ∀ F, ∀ h : Thin α F, ∀ B, ∀ hb : 0 ≤ B, B ≤ 1 →
      ∀ x ∈ Icc (critical ha h1 h B) (critical ha h1 h 0 + 1), ∀ t : ℝ,
      ‖S F (input ha h1 hb x) t‖ ≤ K * (1 + stableTime (x-critical ha h1 h B) t) := by
  obtain ⟨C,hC,hstable⟩ := WeightedStable.uniform_stable ha h1
  obtain ⟨R,hR,hhi⟩ := high_scale ha h1
  let a := linearA α (R+1)
  have hA : 0 < a := linearA_pos ha h1 (by positivity)
  let K := 1 + 2*(R+1) + √(2/a)
  have hK : 1 ≤ K := by unfold K; linarith only [hR,Real.sqrt_nonneg (2/a)]
  have hK' := zero_lt_one.trans_le hK
  refine ⟨C*K,mul_pos hC hK',?_⟩
  intro F h B hb hB x hx t
  have hs := critical_spec ha h1 h hb
  have hx' := hs.pos.trans_le hx.1
  have hr := hx.2.trans (add_le_add_left (critical_le ha h1 h (le_refl 0) hR (hhi R le_rfl)) 1)
  obtain ⟨_,ht,hg⟩ := hstable F h B hb x hx.1
  have hl : x*(1+B) ≤ K := by
    refine (mul_le_mul hr (show 1+B ≤ 2 by linarith) (by positivity) (by positivity)).trans ?_
    unfold K
    linarith only [Real.sqrt_nonneg (2/a)]
  have htime := (ht t).trans (absorb hC hK (mul_le_mul_of_nonneg_right hl (abs_nonneg t)))
  unfold stableTime
  split_ifs with he
  · exact htime
  have hd := lt_of_le_of_ne (sub_nonneg.mpr hx.1) (Ne.symm he)
  have hm : a * (x-critical ha h1 h B) ≤ m F (input ha h1 hb x) := right_linear hs hx.1 hr
  rw [← min_add_add_left,mul_min_of_nonneg _ _ (mul_pos hC hK').le]
  refine le_min htime ((hg ((mul_pos hA hd).trans_le hm) t).trans (absorb hC hK ?_))
  rw [← div_eq_mul_inv,le_div_iff₀ (Real.sqrt_pos.mpr hd)]
  refine (gap_ratio hA hd hm (by positivity : 0 ≤ 1+B) (by linarith)).trans ?_
  unfold K
  exact le_add_of_nonneg_left (by positivity)

theorem fr_small_IV (ha : 0 < α) (h1 : α < 1) :
    ∃ C > 0, ∀ F, ∀ h : Thin α F, ∀ δ ∈ Ioc (0:ℝ) 1,
      ∀ x ≥ critical ha h1 h 0 + δ, ∀ B, ∀ hb : 0 ≤ B, ∀ t : ℝ,
      ‖S F (input ha h1 hb x) t‖ ≤ C / √δ :=
  WeightedStable.uniform_high ha h1


/-- Above half the unsheared threshold the horizontal scale is bounded
away from zero. This gives constants on a fixed compact interval. -/
def linearB (α r : ℝ) := upper α * (r ^ (α-1) / r)

theorem linearB_pos (h1 : α < 1) (hr : 0 < r) : 0 < linearB α r :=
  mul_pos (upper_pos h1) (div_pos (Real.rpow_pos_of_pos hr _) hr)

def weightFloor (α r : ℝ) := min 1 (r ^ (1+α))

theorem weightFloor_pos (α : ℝ) (hr : 0 < r) : 0 < weightFloor α r :=
  lt_min zero_lt_one (Real.rpow_pos_of_pos hr _)

structure NearData (M T δ a A b R : ℝ) : Prop where
  positive : 0 < δ
  le : δ ≤ R
  lower : a*δ ≤ M
  upper : M ≤ A*δ
  floor : b ≤ T
  high : T ≤ 2

theorem near_data (H : Crossing F ha h1 hb L) (hr : 0 < r) (hx : r ≤ x) (hl : x < L)
    (hR : L ≤ R) (hB : B ≤ 1) :
    let P := input ha h1 hb x
    NearData |m F P| (θ P) (L-x) (linearA α R) (linearB α r) (weightFloor α r) R := by
  intro P
  have he := near_bounds H hr (show x ∈ Icc r R from ⟨hx,hl.le.trans hR⟩) ⟨hx.trans hl.le,hR⟩
  rw [abs_sub_comm x L,abs_of_pos (sub_pos.mpr hl)] at he
  have hk : P.κ = x := ite_eq_left (hr.trans_le hx)
  have ht : θ P = B + min 1 (x^(1+α)) := by rw [θ,low,hk]; rfl
  rw [ht]
  refine ⟨sub_pos.mpr hl,by linarith only [hx,hr,hR],he.1,he.2,?_,?_⟩
  · have hpow := Real.rpow_le_rpow hr.le hx (show 0 ≤ 1 + α by positivity)
    exact (min_le_min le_rfl hpow).trans (le_add_of_nonneg_left hb)
  · linarith only [min_le_left (1:ℝ) (x^(1+α)),hB]

def nearSum (a A b R : ℝ) := √(A/b)*R + √(2/a)

theorem NearData.relative (h : NearData M T δ a A b R) (ha : 0 < a) (hA : 0 < A) (hb : 0 < b) :
    √(b/A) / √δ ≤ ratioSum M T ∧ ratioSum M T ≤ nearSum a A b R / √δ := by
  have hd := h.positive
  have hm := (mul_pos ha hd).trans_le h.lower
  have ht := hb.trans_le h.floor
  unfold ratioSum
  constructor
  · refine le_trans ?_ (le_add_of_nonneg_left (Real.sqrt_nonneg _))
    rw [← Real.sqrt_div (by positivity),show b/A/δ = b/(A*δ) by field_simp]
    exact Real.sqrt_le_sqrt (div_le_div₀ ht.le h.floor hm h.upper)
  · rw [le_div_iff₀ (Real.sqrt_pos.mpr hd),add_mul]
    refine add_le_add ?_ (gap_ratio ha hd h.lower ht.le h.high)
    rw [← Real.sqrt_mul (by positivity : 0 ≤ M/T)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h.le (Real.sqrt_nonneg _))
    refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
      (div_le_div₀ (by positivity) h.upper hb h.floor) hd.le)).trans_eq ?_
    rw [show A*δ/b * δ = A/b * δ^2 by ring,Real.sqrt_mul (by positivity),Real.sqrt_sq hd.le]

def nearCost (a A b R : ℝ) := max (R*(A*R+2)) (nearSum a A b R)

theorem nearCost_pos (hA : 0 < A) (hR : 0 < R) (a b : ℝ) : 0 < nearCost a A b R :=
  lt_max_of_lt_left (by positivity)

theorem NearData.short (h : NearData |m F P| (θ P) δ a A b R)
    (ha : 0 < a) (hA : 0 < A) (hb : 0 < b) (hx : P.κ ≤ R) (t : ℝ) :
    loss F P t ≤ nearCost a A b R * min |t| (√δ)⁻¹ := by
  have hk := P.hk
  have hr := hk.trans_le hx
  rw [loss,mul_min_of_nonneg _ _ (nearCost_pos hA hr a b).le]
  refine le_min ((min_le_left ..).trans ?_) ((min_le_right ..).trans ?_)
  · refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_max_left ..)) (abs_nonneg _)
    exact mul_le_mul hx (add_le_add (h.upper.trans (mul_le_mul_of_nonneg_left h.le hA.le)) h.high)
      (add_nonneg (abs_nonneg _) (θ_pos P).le) hr.le
  · rw [← div_eq_mul_inv]
    exact (h.relative ha hA hb).2.trans
      (div_le_div_of_nonneg_right (le_max_right ..) (Real.sqrt_nonneg _))

theorem NearData.growth (h : NearData |m F P| (θ P) δ a A b R) (hw : Active F P p τ c C N)
    (hb : 0 < b) (hc : 0 < c) (hC : 0 < C) :
    c*a*b*δ ≤ τ^2 ∧ τ^2 ≤ 4*C*A*δ := by
  have hm := abs_nonneg (m F P)
  have hd := h.positive
  constructor
  · refine le_trans ?_ hw.lower
    rw [mul_assoc (c*a),mul_comm b δ,← mul_assoc, mul_assoc c]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h.lower hc.le) h.floor hb.le (mul_nonneg hc.le hm)
  · refine hw.upper.trans ?_
    refine (mul_le_mul_of_nonneg_left h.high (mul_nonneg (by positivity : 0 ≤ 2*C) hm)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left h.upper hC.le]


/-- Part (II). Here δ is the strictly positive gap from the crossing. -/
structure Below (F : Front) (P : Data) (p : H F × H F) (τ c C N δ a A b R : ℝ) : Prop where
  active : Active F P p τ c C N
  positive : 0 < δ
  tau2 : c*a*b*δ ≤ τ^2 ∧ τ^2 ≤ 4*C*A*δ
  zero : ‖projZero F p τ‖ ≤ N
  center : ∀ t, ‖S F P t ∘L projZero F p τ‖ ≤ N
  projection : ∀ u : ℝ, |u| = τ →
    lowerCost c C * √(b/A) / √δ ≤ ‖proj F p u‖ ∧
    ‖proj F p u‖ ≤ cost c C / 2 * nearSum a A b R / √δ
  group : ∀ t, ‖S F P t‖ ≤ N * (1+nearCost a A b R) *
    (1 + min |t| (√δ)⁻¹) * Real.exp (P.κ*τ*|t|)
  forward : ∀ t ≥ 0, ‖S F P t ∘L (1 - proj F p τ)‖ ≤
    (N * √R + cost c C / 2 * nearSum a A b R) / √δ

theorem Active.below (h : Active F P p τ c C N)
    (hl : NearData |m F P| (θ P) δ a A b R)
    (hc : 0 < c) (hC : 0 < C) (hN : 0 < N)
    (ha : 0 < a) (hA : 0 < A) (hb : 0 < b) (hR : P.κ ≤ R) :
    Below F P p τ c C N δ a A b R := by
  have hx := P.hk
  have hr := hx.trans_le hR
  have hd := Real.sqrt_pos.mpr hl.positive
  have hp (u : ℝ) (hu : |u| = τ) :
      lowerCost c C * √(b/A) / √δ ≤ ‖proj F p u‖ ∧
      ‖proj F p u‖ ≤ cost c C / 2 * nearSum a A b R / √δ := by
    obtain ⟨hl',hu'⟩ := hl.relative ha hA hb
    rw [mul_div_assoc,mul_div_assoc (cost c C / 2)]
    exact ⟨(mul_le_mul_of_nonneg_left hl' (lowerCost_pos hc hC).le).trans (h.project.lower u hu),
      (h.project.upper u hu).trans (mul_le_mul_of_nonneg_left hu'
        (div_nonneg (cost_pos hc hC).le zero_le_two))⟩
  refine ⟨h,hl.positive,hl.growth h hb hc hC,h.group.zero,h.group.remainder,hp,?_,?_⟩
  · intro t
    have hb' := nearCost_pos hA hr a b
    have hm := le_min (abs_nonneg t) (inv_nonneg.mpr hd.le)
    have hu : 1+loss F P t ≤ (1+nearCost a A b R) * (1+min |t| (√δ)⁻¹) := by
      linarith only [hl.short ha hA hb hR t,hm,hb']
    refine (h.group.full t).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hu (mul_pos hN (Real.exp_pos (P.κ*τ*|t|))).le]
  · intro t ht
    have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg (mul_pos hx h.positive).le ht))
    refine (h.group.forward t).trans ?_
    rw [add_div]
    exact add_le_add ((le_div_iff₀ hd).mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hl.le)
      hN.le)) ((mul_le_of_le_one_left (norm_nonneg _) he).trans
      (hp (-τ) (by rw [abs_neg,abs_of_pos h.positive])).2)

theorem fr_small_II (ha : 0 < α) (h1 : α < 1) :
    ∃ ε c C N R r : ℝ, 0 < ε ∧ ε ≤ 1/4 ∧ 0 < c ∧ 0 < C ∧ 0 < N ∧ 0 < R ∧ 0 < r ∧
    ∀ F : Front, F.ε ≤ ε → ∃ h : Thin α F, ∀ B : ℝ, ∀ hb : 0 ≤ B, B ≤ 1 →
      ∀ x ∈ Ico (critical ha h1 h 0 / 2) (critical ha h1 h B),
      let P := input ha h1 hb x
      Below F P (modes F P) (√(square F P)) c C N (critical ha h1 h B - x)
        (linearA α R) (linearB α r) (weightFloor α r) R := by
  obtain ⟨ε,c,C,N,he,he',hc,hC,hN,hu⟩ := uniform_active ha h1
  obtain ⟨R,hR,hhi⟩ := high_scale ha h1
  obtain ⟨r,hr,hr'⟩ := half_lower ha h1
  refine ⟨ε,c,C,N,R,r,he,he',hc,hC,hN,hR,hr,?_⟩
  intro F hf
  obtain ⟨h,hactive⟩ := hu F hf
  refine ⟨h,?_⟩
  intro B hb hB x hx P
  have hw := critical_spec ha h1 h hb
  have hrx := (hr' F h).trans hx.1
  have hx' := hr.trans_le hrx
  have hk : P.κ = x := ite_eq_left hx'
  have hle := critical_le ha h1 h hb hR (hhi R le_rfl)
  have hs := near_data hw hr hrx hx.2 hle hB
  exact (hactive B hb x (hw.left x ⟨hx',hx.2⟩)).below hs hc hC hN (linearA_pos ha h1 hR)
    (linearB_pos h1 hr) (weightFloor_pos α hr) (hk.le.trans (hx.2.le.trans hle))

end Gsqg.WeightedSmall

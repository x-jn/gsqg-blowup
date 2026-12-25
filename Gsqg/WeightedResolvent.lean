module

public import Gsqg.WeightedStable
public import Gsqg.WeightedCenter

@[expose] public section

/-!
# The real resolvent of the frozen block, Lemma 2.12

For a real shift, skew symmetry in the energy implies an exact sum
of squares for the shifted equation. The two form bounds for D and K
give a lower bound for the second square with the product of the gaps.
We retain this product since only D loses a factor δ on the stable side.
-/

noncomputable section
open Set InnerProductSpace
open scoped InnerProductSpace
namespace Gsqg.WeightedResolvent

open Weighted WeightedBlock WeightedConjugacy WeightedGroup ModeScale
open WeightedProjection Dispersion CriticalBand CriticalWindow Coercivity

section Inverses

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {A : V →L[ℂ] V} {z : ℂ}

lemma solve (hz : z ∉ spectrum ℂ A) (x : V) :
    z • resolvent A z x - A (resolvent A z x) = x := by
  have h := (spectrum.resolvent_eq_iff_mul_left_eq_one (spectrum.notMem_iff.mp hz)).mp rfl
  rw [Algebra.algebraMap_eq_smul_one] at h
  exact congrArg (fun L : V →L[ℂ] V => L x) h

lemma undo (hz : z ∉ spectrum ℂ A) (x : V) :
    resolvent A z (z • x - A x) = x := by
  have h := (spectrum.resolvent_eq_iff_mul_right_eq_one (spectrum.notMem_iff.mp hz)).mp rfl
  rw [Algebra.algebraMap_eq_smul_one] at h
  exact congrArg (fun L : V →L[ℂ] V => L x) h

end Inverses

variable {F : Front} {P : Data} {p : H F × H F}
variable {α ζ τ d c C δ k L a b lo hi : ℝ}

theorem transfer {R : ℝ} (hz : (ζ:ℂ) ∉ spectrum ℂ (block F P))
    (h : ‖resolvent (block F P) (ζ:ℂ)‖ ≤ R) :
    (ζ:ℂ) ∉ spectrum ℂ (scalar F P) ∧ ‖resolvent (scalar F P) (ζ:ℂ)‖ ≤ R := by
  have hs : (ζ:ℂ) ∉ spectrum ℂ (scalar F P) := by
    rwa [spectrum_scalar, ← spectrum_block]
  refine ⟨hs,?_⟩
  have he : resolvent (scalar F P) (ζ:ℂ) =
      (change F).conjContinuousAlgEquiv (resolvent (block F P) (ζ:ℂ)) := by
    apply ContinuousLinearMap.ext
    intro X
    obtain ⟨v,rfl⟩ := energy_onto F X
    apply (WeightedCenter.regular.mp hs).1
    dsimp only
    rw [solve hs, ← change_apply, ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply,
      ContinuousLinearEquiv.symm_apply_apply]
    simp only [change_apply]
    rw [intertwine, ← map_smul, ← map_sub,
      solve hz]
  rw [he,norm_conjugate]
  exact h

section Energy

lemma energy_shift (F : Front) (P : Data) (ζ : ℝ) (X : Pair F) :
    E F P ((ζ:ℂ) • X - block F P X) = ζ^2 * E F P X + E F P (block F P X) := by
  have he : quadratic F P ((ζ:ℂ) • X - block F P X) =
      (ζ:ℂ)^2 * quadratic F P X + quadratic F P (block F P X) := by
    apply mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr P.hk.ne'))
    rw [mul_add, mul_left_comm _ ((ζ:ℂ)^2), ← bracket_block, ← bracket_block, ← bracket_block,
      map_sub, map_smul]
    have hs := bracket_skew F P X (block F P X)
    have fst (Y Z : Pair F) : ((ζ:ℂ) • Y - Z).fst = (ζ:ℂ) • Y.fst - Z.fst := rfl
    have snd (Y Z : Pair F) : ((ζ:ℂ) • Y - Z).snd = (ζ:ℂ) • Y.snd - Z.snd := rfl
    simp only [bracket, fst,snd,
      inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at hs ⊢
    linear_combination -(ζ:ℂ) * hs
  unfold E
  rw [he, ← Complex.ofReal_pow, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

lemma reverse_form (T : H F →L[ℂ] H F) (u : H F) (ha : 0 < a)
    (hl : a * ‖u‖^2 ≤ form T u) : a * form T u ≤ ‖T u‖^2 := by
  have hu := re_inner_le_norm (𝕜 := ℂ) u (T u)
  have h : a * ‖u‖ ≤ ‖T u‖ := by
    by_cases hv : u = 0
    · simp [hv]
    apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hv)).mp
    nlinarith only [hl.trans hu]
  exact (mul_le_mul_of_nonneg_left hu ha.le).trans (by
    rw [← mul_assoc, sq]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _))

def GapAt (F : Front) (P : Data) (a b : ℝ) (X : Pair F) :=
  a * ‖X.fst‖^2 ≤ form (D F P) X.fst ∧ b * ‖X.snd‖^2 ≤ form (K F P) X.snd

lemma gap_energy {X : Pair F} (h : GapAt F P a b X) :
    min a b * ‖X‖^2 ≤ E F P X := by
  rw [E_eq,WithLp.prod_norm_sq_eq_of_L2, mul_add]
  exact add_le_add ((mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans h.1)
    ((mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans h.2)

lemma gap_velocity {X : Pair F} (ha : 0 < a) (hb : 0 < b)
    (h : GapAt F P a b X) (hA : GapAt F P a b (block F P X)) :
    P.κ^2 * (a*b) * E F P X ≤ E F P (block F P X) := by
  rw [E_eq,E_eq]
  refine le_trans ?_ (add_le_add hA.1 hA.2)
  change _ ≤ a * ‖(-Complex.I * P.κ) • K F P X.snd‖^2 +
    b * ‖(-Complex.I * P.κ) • D F P X.fst‖^2
  simp only [norm_smul,norm_mul,norm_neg,Complex.norm_I,
    one_mul,Complex.norm_real,Real.norm_of_nonneg P.hk.le]
  nlinarith only [mul_le_mul_of_nonneg_left (reverse_form _ _ ha h.1)
    (show 0 ≤ P.κ^2 * b by positivity),
    mul_le_mul_of_nonneg_left (reverse_form _ _ hb h.2)
    (show 0 ≤ P.κ^2 * a by positivity)]

lemma from_energy {X Y : Pair F} {r g : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hl : 0 < lo) (hh : 0 < hi) (hd : 0 < δ) (hg : 0 < g) (hg' : g ≤ 1)
    (hr : 0 < r) (hmin : lo * δ * (1+P.B) ≤ min a b) (hprod : g*r ≤ a*b)
    (h : GapAt F P a b X) (hA : GapAt F P a b (block F P X))
    (hY : E F P Y ≤ hi * (1+P.B) * ‖Y‖^2)
    (he : (ζ:ℂ) • X - block F P X = Y) :
    ‖X‖ ≤ Real.sqrt (hi/(lo*g)) / (Real.sqrt δ * Real.sqrt (ζ^2 + P.κ^2*r)) * ‖Y‖ := by
  have hκ := P.hk
  have hB : 0 < 1 + P.B := by linarith [P.hB]
  have hu : lo*δ*(1+P.B)*‖X‖^2 ≤ E F P X :=
    (mul_le_mul_of_nonneg_right hmin (sq_nonneg _)).trans (gap_energy h)
  have ht : g*(ζ^2+P.κ^2*r) ≤ ζ^2+P.κ^2*(a*b) := by
    nlinarith only [mul_le_mul_of_nonneg_right hg' (sq_nonneg ζ),
      mul_le_mul_of_nonneg_left hprod (sq_nonneg P.κ)]
  have h₀ := mul_le_mul ht hu (by positivity) (by positivity)
  have hs := gap_velocity ha hb h hA
  rw [← he, energy_shift] at hY
  have hf : (ζ^2 + P.κ^2*(a*b)) * E F P X ≤
      hi * (1+P.B) * ‖((ζ:ℂ) • X - block F P X)‖^2 := by linarith only [hY,hs]
  rw [he] at hf
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,div_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hd.le,
    Real.sq_sqrt (by positivity)]
  field_simp
  apply (mul_le_mul_iff_left₀ hB).mp
  linarith only [h₀.trans hf]

end Energy


section Stable

lemma stable_regular (h : Control F P d c C δ k L)
    (ha : 0 < a) (hD : ∀ v, a * ‖v‖^2 ≤ form (D F P) v) (ζ : ℝ) :
    (ζ:ℂ) ∉ spectrum ℂ (block F P) := by
  have hk := K_nonneg F P h.bounds
  have hb := mul_pos h.bounds.hc (θ_pos P)
  obtain ⟨_,_,_,hr,hs,hf⟩ := sqrt_data hk (K_lower F P h.bounds) (D_symm F P)
  have hm : a * (c*θ P) ≤ sInf (spectrum ℝ (Hblock F P)) := by
    apply (le_inf_iff (unit F) (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hs)).mpr
    intro v
    rw [mul_assoc,hf]
    exact (mul_le_mul_of_nonneg_left (hr v) ha.le).trans (hD _)
  rw [spectrum_block, Ablock, frozen_spectrum _ hk (K_unit F P h.bounds) P.hk,
    ← Complex.ofReal_div, ← Complex.ofReal_pow, ← Complex.ofReal_neg]
  intro he
  have hu : -(ζ / P.κ)^2 ∈ spectrum ℝ (Hblock F P) := spectrum.of_algebraMap_mem ℂ he
  have hp := (mul_pos ha hb).trans_le (hm.trans
    (csInf_le (spectrum.isCompact ℝ (Hblock F P)).bddBelow hu))
  exact (neg_nonpos.mpr (sq_nonneg _)).not_gt hp

def stableCost (a b C : ℝ) := Real.sqrt (C/(min a b * min 1 (a*b)))

lemma stableCost_pos (ha : 0 < a) (hb : 0 < b) (hC : 0 < C) : 0 < stableCost a b C :=
  by unfold stableCost; positivity

lemma stable_norm {e : ℝ} (h : Control F P d c C e k L) (hd : δ ∈ Ioc (0:ℝ) 1)
    (ha : 0 < a) (hb : 0 < b) (hD : ∀ v, a*δ*(1+P.B) * ‖v‖^2 ≤ form (D F P) v)
    (hK : ∀ v, b*(1+P.B) * ‖v‖^2 ≤ form (K F P) v) (ζ : ℝ) :
    (ζ:ℂ) ∉ spectrum ℂ (block F P) ∧ ‖resolvent (block F P) (ζ:ℂ)‖ ≤
      stableCost a b C / (Real.sqrt δ * Real.sqrt (ζ^2 + δ*P.κ^2*(1+P.B)^2)) := by
  have hκ := P.hk
  have hB : 0 < 1+P.B := by linarith [P.hB]
  have hp := hd.1
  have hC : 0 < C := by linarith [h.bounds.hC]
  have hz := stable_regular h (by positivity) hD ζ
  have hg (X : Pair F) : GapAt F P (a*δ*(1+P.B)) (b*(1+P.B)) X := ⟨hD _,hK _⟩
  refine ⟨hz,?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (stableCost_pos ha hb hC).le (by positivity))
  intro Y
  rw [show δ*P.κ^2*(1+P.B)^2 = P.κ^2*(δ*(1+P.B)^2) by ring]
  refine from_energy (g := min 1 (a*b)) (lo := min a b) (by positivity) (by positivity)
    (by positivity) hC hp (by positivity) (min_le_left _ _) (by positivity) ?_ ?_ (hg _)
    (hg _) (WeightedStable.E_upper h Y) (solve hz Y)
  · apply le_min
    · gcongr
      exact min_le_left _ _
    · have hu := mul_le_mul (min_le_right a b) hd.2 hp.le hb.le
      gcongr
      simpa using hu
  · nlinarith only [mul_le_mul_of_nonneg_right (min_le_right 1 (a*b))
      (show 0 ≤ δ*(1+P.B)^2 by positivity)]

/-- Part (ii) on the actual block, uniformly in the shear. -/
theorem uniform_high_block (ha : 0 < α) (h1 : α < 1) :
    ∃ C > 0, ∀ F, ∀ h : Thin α F, ∀ δ ∈ Ioc (0:ℝ) 1,
      ∀ x ≥ critical ha h1 h 0 + δ, ∀ B, ∀ hb : 0 ≤ B, ∀ ζ : ℝ,
      let P := input ha h1 hb x
      (ζ:ℂ) ∉ spectrum ℂ (block F P) ∧ ‖resolvent (block F P) (ζ:ℂ)‖ ≤
        C / (Real.sqrt δ * Real.sqrt (ζ^2 + δ*x^2*(1+B)^2)) := by
  obtain ⟨c,C,k,L,hc,hC,_,_,hu⟩ := uniform_control ha h1
  obtain ⟨a,ha',hD⟩ := stable_gap ha h1
  obtain ⟨b,hb',hθ⟩ := WeightedStable.uniform_theta ha h1
  refine ⟨stableCost a (c*b) C, stableCost_pos ha' (mul_pos hc hb') hC,?_⟩
  intro F h δ hd x hx B hb ζ P
  have hs : critical ha h1 h B ≤ x :=
    ((critical_decreases ha h1 h).antitoneOn (mem_Ici.mpr (le_refl 0))
      (mem_Ici.mpr hb) hb).trans ((le_add_of_nonneg_right hd.1.le).trans hx)
  have hκ := (critical_spec ha h1 h hb).pos.trans_le hs
  have hp : P.κ = x := by simp [P,input,physical,regime,hκ]
  have hctrl := hu F (h.small ha h1) (regime ha h1 hb x) rfl
  have hK (v : H F) : c*b*(1+P.B)*‖v‖^2 ≤ form (K F P) v := by
    rw [mul_assoc c b]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hθ F h B hb x hs) hc.le) (sq_nonneg _)).trans (K_lower F P hctrl.bounds v)
  have he := stable_norm (P := P) hctrl hd ha' (mul_pos hc hb') (hD F h δ hd x hx B hb) hK ζ
  rw [hp] at he
  exact he

/-- Part (ii) on the scalar weighted space used by the wave recursion. -/
theorem uniform_high (ha : 0 < α) (h1 : α < 1) :
    ∃ C > 0, ∀ F, ∀ h : Thin α F, ∀ δ ∈ Ioc (0:ℝ) 1,
      ∀ x ≥ critical ha h1 h 0 + δ, ∀ B, ∀ hb : 0 ≤ B, ∀ ζ : ℝ,
      let P := input ha h1 hb x
      (ζ:ℂ) ∉ spectrum ℂ (scalar F P) ∧ ‖resolvent (scalar F P) (ζ:ℂ)‖ ≤
        C / (Real.sqrt δ * Real.sqrt (ζ^2 + δ*x^2*(1+B)^2)) := by
  obtain ⟨C,hC,h⟩ := uniform_high_block ha h1
  refine ⟨C,hC,?_⟩
  intro F he δ hd x hx B hb ζ _
  exact (h F he δ hd x hx B hb ζ).elim transfer

end Stable


section UnstableBand

lemma inverse_mode (hp : RealPair F P τ p) (hz : (ζ:ℂ) ∉ spectrum ℂ (block F P))
    (he : ζ ≠ P.κ*τ) : resolvent (block F P) (ζ:ℂ) ∘L proj F p τ =
      (((ζ - P.κ*τ : ℝ) : ℂ))⁻¹ • proj F p τ := by
  apply ContinuousLinearMap.ext
  intro X
  apply (WeightedCenter.regular.mp hz).1
  change (ζ:ℂ) • resolvent (block F P) (ζ:ℂ) (proj F p τ X) -
      block F P (resolvent (block F P) (ζ:ℂ) (proj F p τ X)) =
    (ζ:ℂ) • ((((ζ - P.κ*τ : ℝ) : ℂ))⁻¹ • proj F p τ X) -
      block F P ((((ζ - P.κ*τ : ℝ) : ℂ))⁻¹ • proj F p τ X)
  rw [solve hz,map_smul,proj_eigen F P hp,smul_comm (ζ:ℂ),← smul_sub,← sub_smul,
    ← Complex.ofReal_sub,inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr he))]

lemma center_fixed (hp : RealPair F P τ p) (ht : τ ≠ 0)
    (hz : (ζ:ℂ) ∉ spectrum ℂ (block F P)) (Y : Pair F) :
    let X := resolvent (block F P) (ζ:ℂ) (projZero F p τ Y)
    InCenter F p X ∧ InCenter F p (block F P X) := by
  intro X
  have he : (ζ:ℂ) • X - block F P X = projZero F p τ Y := solve hz _
  have hx : projZero F p τ X = X := by
    apply (WeightedCenter.regular.mp hz).1
    dsimp only
    rw [← projZero_comm F P hp,← map_smul,← map_sub,he]
    exact (projections F P hp ht Y).2.2.2.2
  exact ⟨(projZero_range F P hp ht X).mp ⟨_,hx⟩,
    (projZero_range F P hp ht _).mp ⟨block F P X,by rw [projZero_comm F P hp,hx]⟩⟩

def centerCost (lo hi : ℝ) := Real.sqrt (hi/(lo*min 1 (lo^2)))

lemma centerCost_pos (hl : 0 < lo) (hh : 0 < hi) : 0 < centerCost lo hi :=
  by unfold centerCost; positivity

lemma inverse_center (hl : 0 < lo) (hh : 0 < hi)
    (h : ModeScale.Complement F P p lo hi) (hp : RealPair F P τ p)
    (ht : τ ≠ 0) (hz : (ζ:ℂ) ∉ spectrum ℂ (block F P)) :
    ‖resolvent (block F P) (ζ:ℂ) ∘L projZero F p τ‖ ≤
      centerCost lo hi * ‖projZero F p τ‖ / Real.sqrt (ζ^2+P.κ^2*(1+P.B)*θ P) := by
  have hb : 0 < 1+P.B := by linarith [P.hB]
  have hθ := θ_pos P
  have hk := P.hk
  have hco := centerCost_pos hl hh
  have gap {X : Pair F} (hx : InCenter F p X) :
      GapAt F P (lo*(1+P.B)) (lo*(1+P.B)) X :=
    ⟨(h.dForm _ hx.1).1,(h.kForm _ hx.2).1⟩
  have hθ' : θ P ≤ 1+P.B := by
    unfold θ low
    linarith [min_le_left 1 (P.κ ^ (1+P.α))]
  have hprod : min 1 (lo^2) * ((1+P.B)*θ P) ≤ lo*(1+P.B)*(lo*(1+P.B)) := by
    refine (mul_le_mul (min_le_right _ _) (mul_le_mul_of_nonneg_left hθ' hb.le)
      (mul_pos hb hθ).le (sq_nonneg lo)).trans ?_
    exact le_of_eq (by ring)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro Y
  obtain ⟨hx,hax⟩ := center_fixed hp ht hz Y
  have hu := from_energy (lo := lo) (δ := 1) (ζ := ζ) (by positivity) (by positivity)
    hl hh zero_lt_one (by positivity) (min_le_left _ _) (by positivity)
    (by rw [mul_one,min_self]) hprod (gap hx) (gap hax)
    (center_energy F P h (projZero_mem F P hp ht Y)).2 (solve hz _)
  rw [Real.sqrt_one,one_mul,← mul_assoc (P.κ^2)] at hu
  refine hu.trans ?_
  rw [mul_div_right_comm]
  exact le_trans (mul_le_mul_of_nonneg_left ((projZero F p τ).le_opNorm Y) (by positivity))
    (le_of_eq (mul_assoc _ _ _).symm)

/-- Both signed modes and the entire remaining operator at a real point. -/
structure Split (F : Front) (P : Data) (p : H F × H F) (τ ζ R : ℝ) : Prop where
  regular : (ζ:ℂ) ∉ spectrum ℂ (block F P)
  positive : resolvent (block F P) (ζ:ℂ) ∘L proj F p τ =
    (((ζ - P.κ*τ : ℝ) : ℂ))⁻¹ • proj F p τ
  negative : resolvent (block F P) (ζ:ℂ) ∘L proj F p (-τ) =
    (((ζ + P.κ*τ : ℝ) : ℂ))⁻¹ • proj F p (-τ)
  complement : ‖resolvent (block F P) (ζ:ℂ) ∘L projZero F p τ‖ ≤
    R / Real.sqrt (ζ^2+P.κ^2*(1+P.B)*θ P)

def splitCost (d c C k : ℝ) := centerCost (compLower d c C k) C * (1+cost c C)

lemma splitCost_pos (hd : 0 < d) (hc : 0 < c) (hC : 0 < C) (hk : 0 < k) :
    0 < splitCost d c C k :=
  mul_pos (centerCost_pos (compLower_pos hd hk c C) hC) (add_pos zero_lt_one (cost_pos hc hC))

theorem split_of_control (h : Control F P d c C δ k L) (hm : m F P < 0)
    (ht : Unstable F P d c C τ) (hp : RealPair F P τ p)
    (he : Estimates F P p d c C δ k L)
    (hz : ζ ≠ P.κ*τ) (hn : ζ ≠ -(P.κ*τ)) :
    Split F P p τ ζ (splitCost d c C k) := by
  have hr : (ζ:ℂ) ∉ spectrum ℂ (block F P) := by
    rw [spectrum_block,ht.real]
    exact not_or_intro hz hn
  refine ⟨hr,inverse_mode hp hr hz,?_,?_⟩
  · simpa only [mul_neg,sub_neg_eq_add] using
      inverse_mode (negative_pair F P hp) hr (by rwa [mul_neg])
  · have hl := compLower_pos h.bounds.hd h.hk c C
    have hC : 0 < C := by linarith [h.bounds.hC]
    have hu := (component_scales h.bounds.hc hC hm ht he.sizes).1
    refine (inverse_center hl hC he.complementary hp ht.positive.ne' hr).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((projZero_le F p ht.positive.ne').trans (add_le_add_right hu _))
        (centerCost_pos hl hC).le) (Real.sqrt_nonneg _)


theorem uniform_input (ha : 0 < α) (h1 : α < 1) :
    ∃ ε c C k L : ℝ, 0 < ε ∧ ε ≤ 1/4 ∧ 0 < c ∧ 0 < C ∧ 0 < k ∧
      ∀ F : Front, F.ε ≤ ε → ∀ h : Thin α F, ∀ B, ∀ hb : 0 ≤ B,
        ∀ x ∈ Ioo 0 (critical ha h1 h B),
        let P := input ha h1 hb x
        let τ := Real.sqrt (square F P)
        let p := modes F P
        m F P < 0 ∧ Control F P (d₀ α) c C (error α F.ε) k L ∧
        Unstable F P (d₀ α) c C τ ∧ RealPair F P τ p ∧
        Estimates F P p (d₀ α) c C (error α F.ε) k L := by
  obtain ⟨c,C,k,L,hc,hC,hk,_,hu⟩ := uniform_control ha h1
  obtain ⟨ε,hε,hε',he⟩ := choose_thickness h1 (threshold_pos (d₀_pos ha h1) hc hC k L)
  refine ⟨ε,c,C,k,L,hε,hε',hc,hC,hk,?_⟩
  intro F hF h B hb x hx P τ p
  have hm := (critical_spec ha h1 h hb).left x hx
  have hctrl := hu F (h.small ha h1) (regime ha h1 hb x) rfl
  obtain ⟨_,_,ht,hp⟩ := front_root (P := P) hctrl.bounds hm
  exact ⟨hm,hctrl,ht,hp,hctrl.estimates (he _ ⟨F.small.1,hF⟩) hm ht hp⟩

/-- Part (i), evaluated at the canonical analytic mode. -/
theorem uniform_unstable (ha : 0 < α) (h1 : α < 1) :
    ∃ ε R : ℝ, 0 < ε ∧ ε ≤ 1/4 ∧ 0 < R ∧
      ∀ F : Front, F.ε ≤ ε → ∀ h : Thin α F, ∀ B, ∀ hb : 0 ≤ B,
        ∀ x ∈ Ioo 0 (critical ha h1 h B),
        let P := input ha h1 hb x
        let τ := Real.sqrt (square F P)
        ∀ ζ : ℝ, ζ ≠ x*τ → ζ ≠ -(x*τ) → Split F P (modes F P) τ ζ R := by
  obtain ⟨ε,c,C,k,L,hε,hε',hc,hC,hk,hu⟩ := uniform_input ha h1
  refine ⟨ε,splitCost (d₀ α) c C k,hε,hε',splitCost_pos (d₀_pos ha h1) hc hC hk,?_⟩
  intro F hF h B hb x hx P τ ζ hz hn
  obtain ⟨hm,hctrl,ht,hp,he⟩ := hu F hF h B hb x hx
  have hk' : P.κ = x := by simp [P,input,physical,regime,hx.1]
  exact split_of_control hctrl hm ht hp he (by rwa [hk']) (by rwa [hk'])

end UnstableBand

section Wave

variable {R n M T J : ℝ}

/-- Multiplication by the positive branch parameter removes the singularity
of either spectral projection even as the two eigenlines merge. -/
lemma scaled_proj (hc : 0 < c) (hC : 0 < C) (hm : m F P < 0)
    (ht : Unstable F P d c C τ) (hs : Sizes F P p c C (X d c C k L) δ)
    {u : ℝ} (hu : |u| = τ) :
    τ * ‖proj F p u‖ ≤ cost c C / 2 * Real.sqrt (2*C) * (|m F P|+θ P) := by
  have hm' := abs_pos.mpr hm.ne
  have hθ := θ_pos P
  have hp := cost_pos hc hC
  have hmθ := (root_bounds hc hC ht).2
  refine (mul_le_mul hmθ (proj_upper hc hC hm ht hs hu) (norm_nonneg _) (by positivity)).trans ?_
  rw [Real.sqrt_div hm'.le, Real.sqrt_div hθ.le]
  apply le_of_eq
  field_simp
  ring_nf
  simp only [Real.sq_sqrt hθ.le,Real.sq_sqrt hm'.le]

lemma away {x : ℝ} (hx : 0 < x) (ht : 0 < τ) (hn : 2 ≤ n)
    (hz : n*(x*τ) ≤ |ζ|) : n*(x*τ)/2 ≤ |ζ-x*τ| ∧ n*(x*τ)/2 ≤ |ζ+x*τ| := by
  have hp := mul_pos hx ht
  have hh := mul_le_mul_of_nonneg_right hn hp.le
  have h := abs_sub_abs_le_abs_sub ζ (x*τ)
  have h' := abs_sub_abs_le_abs_sub ζ (-(x*τ))
  rw [abs_neg,sub_neg_eq_add] at h'
  rw [abs_of_pos hp] at h h'
  constructor <;> linarith

lemma mode_norm {M : Pair F →L[ℂ] Pair F} {u : ℝ}
    (ha : 0 < a) (ha' : a ≤ P.κ) (ht : 0 < τ) (hn : 0 < n)
    (hg : n*(P.κ*τ)/2 ≤ |u|) (hm : τ*‖M‖ ≤ J) :
    ‖(u:ℂ)⁻¹ • M‖ ≤ (2*J/a)/(n*τ^2) := by
  have hk := P.hk
  have hu : 0 < |u| := lt_of_lt_of_le (by positivity) hg
  have hJ : 0 ≤ J := (mul_nonneg ht.le (norm_nonneg _)).trans hm
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,inv_mul_eq_div,
    div_le_div_iff₀ hu (by positivity),div_mul_eq_mul_div,le_div_iff₀ ha]
  have hl := mul_le_mul ha' hm (by positivity) hk.le
  nlinarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ n*τ by positivity),
    mul_le_mul_of_nonneg_left hg hJ]

lemma rest_norm (ha : 0 < a) (ha' : a ≤ P.κ) (ht : 0 < τ) (hn : 0 < n)
    (hz : n*(P.κ*τ) ≤ |ζ|) (hR : 0 ≤ R) (hu : τ ≤ T) :
    R / Real.sqrt (ζ^2 + P.κ^2*(1+P.B)*θ P) ≤ (R*T/a)/(n*τ^2) := by
  have hk := P.hk
  have hb := P.hB
  have hθ := θ_pos P
  have hg : n*(P.κ*τ) ≤ Real.sqrt (ζ^2 + P.κ^2*(1+P.B)*θ P) :=
    hz.trans (by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity)))
  have hT := ht.trans_le hu
  rw [div_le_div_iff₀ (by positivity) (by positivity), div_mul_eq_mul_div,le_div_iff₀ ha]
  nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul ha' hu ht.le hk.le)
    (show 0 ≤ R*n*τ by positivity), mul_le_mul_of_nonneg_left hg (mul_nonneg hR hT.le)]


lemma wave_resolvent (ha : 0 < a) (ha' : a ≤ P.κ) (ht : 0 < τ) (hn : 2 ≤ n)
    (hz : n*(P.κ*τ) ≤ |ζ|) (hR : 0 < R) (hu : τ ≤ T)
    (hj : ∀ u, |u| = τ → τ*‖proj F p u‖ ≤ J)
    (hs : ζ ≠ P.κ*τ → ζ ≠ -(P.κ*τ) → Split F P p τ ζ R) :
    (ζ:ℂ) ∉ spectrum ℂ (block F P) ∧ ‖resolvent (block F P) (ζ:ℂ)‖ ≤
      ((4*J+R*T)/a)/(n*τ^2) := by
  have hn' : 0 < n := by linarith
  have hk := P.hk
  obtain ⟨h₁,h₂⟩ := away hk ht hn hz
  have hp : 0 < n*(P.κ*τ)/2 := by positivity
  have he := hs (sub_ne_zero.mp (abs_pos.mp (hp.trans_le h₁)))
    (sub_ne_zero.mp (by rw [sub_neg_eq_add]; exact abs_pos.mp (hp.trans_le h₂)))
  let Q := resolvent (block F P) (ζ:ℂ)
  have hsum : Q = Q ∘L proj F p τ + Q ∘L proj F p (-τ) + Q ∘L projZero F p τ := by
    apply ContinuousLinearMap.ext
    intro Y
    change Q Y = Q (proj F p τ Y) + Q (proj F p (-τ) Y) +
      Q (Y - proj F p τ Y - proj F p (-τ) Y)
    rw [map_sub,map_sub]
    abel
  have hpos : ‖Q ∘L proj F p τ‖ ≤ (2*J/a)/(n*τ^2) := by
    rw [show Q ∘L proj F p τ = _ from he.positive]
    exact mode_norm ha ha' ht hn' h₁ (hj _ (abs_of_pos ht))
  have hneg : ‖Q ∘L proj F p (-τ)‖ ≤ (2*J/a)/(n*τ^2) := by
    rw [show Q ∘L proj F p (-τ) = _ from he.negative]
    exact mode_norm ha ha' ht hn' h₂ (hj _ (by rw [abs_neg,abs_of_pos ht]))
  have hr := he.complement.trans (rest_norm ha ha' ht hn' hz hR.le hu)
  refine ⟨he.regular,?_⟩
  change ‖Q‖ ≤ _
  rw [hsum]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add hpos hneg)) hr).trans ?_)
  exact le_of_eq (by ring)

def waveCost (a M d c C k : ℝ) :=
  (4*(cost c C / 2 * Real.sqrt (2*C) * (M+1)) +
    splitCost d c C k * Real.sqrt (2*C*M))/a

lemma waveCost_pos (ha : 0 < a) (hM : 0 < M) (hd : 0 < d) (hc : 0 < c) (hC : 0 < C)
    (hk : 0 < k) : 0 < waveCost a M d c C k := by
  have hp := cost_pos hc hC
  have he := splitCost_pos hd hc hC hk
  unfold waveCost
  positivity

lemma wave_control (ha : 0 < a) (ha' : a ≤ P.κ) (hb : P.B = 0)
    (hm : m F P < 0) (hM : |m F P| ≤ M) (h : Control F P d c C δ k L)
    (ht : Unstable F P d c C τ) (hp : RealPair F P τ p)
    (he : Estimates F P p d c C δ k L) (hn : 2 ≤ n)
    (hz : n*(P.κ*τ) ≤ |ζ|) :
    (ζ:ℂ) ∉ spectrum ℂ (block F P) ∧ ‖resolvent (block F P) (ζ:ℂ)‖ ≤
      waveCost a M d c C k / (n*τ^2) := by
  have hc := h.bounds.hc
  have hC : 0 < C := by linarith only [h.bounds.hC]
  have hθ : θ P ≤ 1 := by rw [θ,hb,zero_add]; exact min_le_left _ _
  have hu : τ ≤ Real.sqrt (2*C*M) := by
    rw [← Real.sqrt_sq ht.positive.le]
    apply Real.sqrt_le_sqrt
    refine ht.upper.trans ?_
    exact (mul_le_of_le_one_right (by positivity) hθ).trans
      (mul_le_mul_of_nonneg_left hM (by positivity))
  refine wave_resolvent ha ha' ht.positive hn hz (splitCost_pos h.bounds.hd hc hC h.hk) hu ?_
    (split_of_control h hm ht hp he)
  intro u h'
  have hc' := cost_pos hc hC
  exact (scaled_proj hc hC hm ht he.sizes h').trans
    (mul_le_mul_of_nonneg_left (add_le_add hM hθ) (by positivity))

/-- Part (iii) for the block. The stronger statement covers real n ≥ 2 and
both signs, and only uses the defining high-branch equation for λ_f. -/
theorem uniform_wave_block (ha : 0 < α) (h1 : α < 1) :
    ∃ ε C : ℝ, 0 < ε ∧ ε ≤ 1/4 ∧ 0 < C ∧
      ∀ F : Front, F.ε ≤ ε → ∀ h : Thin α F,
      ∀ x ∈ Ico (critical ha h1 h 0 / 2) (critical ha h1 h 0),
        let P := input ha h1 (le_refl 0) x
        let μ := Real.sqrt (square F P)
        ∀ n ≥ (2:ℝ), ∀ ζ : ℝ, n*(x*μ) ≤ |ζ| →
          (ζ:ℂ) ∉ spectrum ℂ (block F P) ∧
            ‖resolvent (block F P) (ζ:ℂ)‖ ≤ C / (n*μ^2) := by
  obtain ⟨ε,c,C,k,L,hε,hε',hc,hC,hk,hu⟩ := uniform_input ha h1
  obtain ⟨r,hr,hr'⟩ := WeightedStable.threshold_floor ha h1
  let a := r/2
  have ha' : 0 < a := half_pos hr
  let M := 2 * (FrozenKernel.g α * a^(α-1))
  have hg := FrozenKernel.g_pos h1
  have hM : 0 < M := by unfold M; positivity
  have hd := d₀_pos ha h1
  refine ⟨ε,waveCost a M (d₀ α) c C k,hε,hε',waveCost_pos ha' hM hd hc hC hk,?_⟩
  intro F hF h x hx P μ n hn ζ hz
  have hax : a ≤ x :=
    (div_le_div_of_nonneg_right (hr' F h 0 ⟨le_rfl,zero_le_one⟩) zero_le_two).trans hx.1
  have hκ := ha'.trans_le hax
  have hκ' : P.κ = x := by simp [P,input,physical,regime,hκ]
  obtain ⟨hm,hctrl,ht,hp,he⟩ := hu F hF h 0 (le_refl 0) x ⟨hκ,hx.2⟩
  have hM' : |m F P| ≤ M := by
    rw [abs_of_neg hm]
    have hl := m_lower ha h1 (le_refl 0) F (h.small ha h1) hκ
    have hh := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos ha' hax (sub_nonpos.mpr h1.le)) hg.le
    unfold M
    linarith only [hl,hh,hd]
  exact wave_control ha' (by rwa [hκ']) rfl hm hM' hctrl ht hp he hn (by rwa [hκ'])

/-- Part (iii) on the weighted scalar space, for use in Lemma 3.17. -/
theorem uniform_wave (ha : 0 < α) (h1 : α < 1) :
    ∃ ε C : ℝ, 0 < ε ∧ ε ≤ 1/4 ∧ 0 < C ∧
      ∀ F : Front, F.ε ≤ ε → ∀ h : Thin α F,
      ∀ x ∈ Ico (critical ha h1 h 0 / 2) (critical ha h1 h 0),
        let P := input ha h1 (le_refl 0) x
        let μ := Real.sqrt (square F P)
        ∀ n ≥ (2:ℝ), ∀ ζ : ℝ, n*(x*μ) ≤ |ζ| →
          (ζ:ℂ) ∉ spectrum ℂ (scalar F P) ∧
            ‖resolvent (scalar F P) (ζ:ℂ)‖ ≤ C / (n*μ^2) := by
  obtain ⟨ε,C,hε,hε',hC,hu⟩ := uniform_wave_block ha h1
  refine ⟨ε,C,hε,hε',hC,?_⟩
  intro F hF h x hx _ _ n hn ζ hz
  exact (hu F hF h x hx n hn ζ hz).elim transfer

end Wave

/-- The high harmonics in (H2). The estimate keeps the inverse frequency
factor even before transfer to the continuous space. The sign of the
horizontal mode can be absorbed in the arbitrary real shift. -/
theorem uniform_harmonic (ha : 0 < α) (h1 : α < 1) :
    ∃ C > 0, ∀ F, ∀ h : Thin α F, ∀ l ≥ 3/4 * critical ha h1 h 0,
      ∀ k ≥ (2:ℝ), ∀ ζ : ℝ, let P := input ha h1 (le_refl 0) (l*k)
      (ζ:ℂ) ∉ spectrum ℂ (scalar F P) ∧
        ‖resolvent (scalar F P) (ζ:ℂ)‖ ≤ C / (l*k) := by
  obtain ⟨C,hC,hu⟩ := uniform_high ha h1
  obtain ⟨a,ha',ha₀⟩ := WeightedStable.threshold_floor ha h1
  let δ := min 1 (a/2)
  have hd : 0 < δ := lt_min zero_lt_one (half_pos ha')
  refine ⟨C/δ,by positivity,?_⟩
  intro F h l hl k hk ζ P
  have h₀ := ha₀ F h 0 ⟨le_rfl,zero_le_one⟩
  have h₁ : 0 < l := by linarith
  have h₂ : 0 < k := by linarith
  have hx : critical ha h1 h 0 + δ ≤ l*k := by
    linarith only [mul_le_mul_of_nonneg_left hk h₁.le,
      show δ ≤ a/2 from min_le_right _ _, h₀, hl]
  obtain ⟨hr,he⟩ := hu F h δ ⟨hd,min_le_left _ _⟩ (l*k) hx 0 (le_refl 0) ζ
  refine ⟨hr,he.trans ?_⟩
  rw [div_div,add_zero,one_pow,mul_one]
  apply div_le_div_of_nonneg_left hC.le (by positivity)
  calc
    _ = Real.sqrt δ * Real.sqrt (δ*(l*k)^2) := by
      rw [Real.sqrt_mul hd.le,Real.sqrt_sq (mul_pos h₁ h₂).le,← mul_assoc (Real.sqrt δ),
        Real.mul_self_sqrt hd.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))
      (Real.sqrt_nonneg _)

end Gsqg.WeightedResolvent

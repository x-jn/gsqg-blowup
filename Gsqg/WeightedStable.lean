module

public import Gsqg.WeightedGroup
public import Gsqg.CriticalWindow

@[expose] public section

/-!
# The stable region, Lemma 2.9

The conserved energy directly controls Q down to the crossing. Integrating
the equation for P then gives linear growth with no division by the bottom
of the spectrum. When the bottom is positive the same energy controls P as
well. Taking the better estimate gives the group bound across the threshold.
-/

noncomputable section

open MeasureTheory Set Filter InnerProductSpace
open scoped InnerProductSpace Topology

namespace Gsqg.WeightedStable

open Weighted WeightedBlock WeightedConjugacy WeightedGroup ModeScale
open Dispersion CriticalBand CriticalWindow

variable {F : Front} {P : Data} {d c C δ k L b : ℝ}

section Energy

lemma pair_norm (X : Pair F) : ‖X‖ ≤ ‖X.fst‖ + ‖X.snd‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  nlinarith [mul_nonneg (norm_nonneg X.fst) (norm_nonneg X.snd)]

lemma norm_from_square {x y a R : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 < a)
    (hr : 0 ≤ R) (h : a*x^2 ≤ R*y^2) : x ≤ Real.sqrt (R/a) * y := by
  apply (sq_le_sq₀ hx (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity),div_mul_eq_mul_div,le_div_iff₀ ha,mul_comm]
  exact h

variable (h : Control F P d c C δ k L)

include h

lemma E_upper (X : Pair F) : E F P X ≤ C * (1+P.B) * ‖X‖ ^ 2 := by
  rw [E_eq,WithLp.prod_norm_sq_eq_of_L2,mul_add (C * (1+P.B))]
  refine add_le_add (h.upperD _) ?_
  refine (re_inner_le_norm (𝕜 := ℂ) X.snd (K F P X.snd)).trans ?_
  rw [sq,← mul_assoc,mul_comm (C*(1+P.B)*‖X.snd‖)]
  exact mul_le_mul_of_nonneg_left ((K F P).le_of_opNorm_le h.normK X.snd) (norm_nonneg _)

lemma E_K (hm : 0 ≤ m F P) (X : Pair F) :
    c*θ P * ‖X.snd‖^2 ≤ E F P X := by
  rw [E_eq]
  refine (WeightedBlock.K_lower F P h.bounds X.snd).trans (le_add_of_nonneg_left ?_)
  exact (mul_nonneg hm (sq_nonneg _)).trans (inf_form (unit F) (D_sa F P) X.fst)

lemma E_D (X : Pair F) : m F P * ‖X.fst‖^2 ≤ E F P X := by
  rw [E_eq]
  refine (inf_form (unit F) (D_sa F P) X.fst).trans (le_add_of_nonneg_right ?_)
  exact (mul_nonneg (mul_pos h.bounds.hc (θ_pos P)).le (sq_nonneg _)).trans
    (WeightedBlock.K_lower F P h.bounds X.snd)

lemma second_bound (hm : 0 ≤ m F P) (hb : 0 < b) (hθ : b*(1+P.B) ≤ θ P)
    (X : Pair F) (t : ℝ) :
    ‖(S F P t X).snd‖ ≤ Real.sqrt (C/(c*b)) * ‖X‖ := by
  have hc := h.bounds.hc
  have hC : 0 < C := by linarith [h.bounds.hC]
  have hB : 0 < 1 + P.B := by linarith [P.hB]
  have hu := (E_K h hm (S F P t X)).trans ((E_conserved F P X t).le.trans (E_upper h X))
  apply norm_from_square (norm_nonneg _) (norm_nonneg _) (mul_pos hc hb) hC.le
  apply (mul_le_mul_iff_left₀ hB).mp
  nlinarith only [hu,mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hθ hc.le) (sq_nonneg ‖(S F P t X).snd‖)]

lemma first_bound (hm : 0 < m F P) (X : Pair F) (t : ℝ) :
    ‖(S F P t X).fst‖ ≤ Real.sqrt C * Real.sqrt ((1+P.B)/m F P) * ‖X‖ := by
  have hC : 0 < C := by linarith [h.bounds.hC]
  have hB : 0 < 1 + P.B := by linarith [P.hB]
  rw [← Real.sqrt_mul hC.le, ← mul_div_assoc]
  exact norm_from_square (norm_nonneg _) (norm_nonneg _) hm (mul_pos hC hB).le
    ((E_D h (S F P t X)).trans ((E_conserved F P X t).le.trans (E_upper h X)))

lemma velocity_bound (hm : 0 ≤ m F P) (hb : 0 < b) (hθ : b*(1+P.B) ≤ θ P)
    (X : Pair F) (t : ℝ) :
    ‖(block F P (S F P t X)).fst‖ ≤
      P.κ * (C * (1+P.B) * (Real.sqrt (C/(c*b)) * ‖X‖)) := by
  have hC : 0 < C := by linarith [h.bounds.hC]
  have hB : 0 < 1 + P.B := by linarith [P.hB]
  change ‖(-Complex.I * P.κ) • K F P (S F P t X).snd‖ ≤ _
  rw [norm_smul,norm_mul,norm_neg,Complex.norm_I,one_mul,
    Complex.norm_real,Real.norm_of_nonneg P.hk.le]
  refine mul_le_mul_of_nonneg_left ?_ P.hk.le
  exact ((K F P).le_of_opNorm_le h.normK _).trans (mul_le_mul_of_nonneg_left
    (second_bound h hm hb hθ X t) (mul_pos hC hB).le)

/-- Unlike the coercive bound this estimate applies when m = 0. -/
lemma first_linear (hm : 0 ≤ m F P) (hb : 0 < b) (hθ : b*(1+P.B) ≤ θ P)
    (X : Pair F) (t : ℝ) :
    ‖(S F P t X).fst‖ ≤ ‖X‖ +
      P.κ * (C * (1+P.B) * (Real.sqrt (C/(c*b)) * ‖X‖)) * |t| := by
  have hu := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => (S F P s X).fst) (f' := fun s => (block F P (S F P s X)).fst)
    (fun s _ => (S_fst F P X s).hasDerivWithinAt)
    (fun s _ => velocity_bound h hm hb hθ X s) (convex_univ : Convex ℝ (Set.univ : Set ℝ))
    (Set.mem_univ 0) (Set.mem_univ t)
  rw [S_zero, sub_zero, Real.norm_eq_abs] at hu
  have hx : ‖X.fst‖ ≤ ‖X‖ := by apply WithLp.norm_fst_le
  exact (norm_le_insert' _ X.fst).trans (add_le_add hx hu)

end Energy

section Uniform

def linearCost (C c b : ℝ) := 1 + Real.sqrt (C/(c*b)) + C*Real.sqrt (C/(c*b)) + Real.sqrt C

lemma linearCost_pos (hC : 0 ≤ C) (c b : ℝ) : 0 < linearCost C c b := by
  unfold linearCost
  positivity

/-- The critical linear bound and the positive-m bound, simultaneously. -/
theorem stable_operator (h : Control F P d c C δ k L) (hm : 0 ≤ m F P)
    (hb : 0 < b) (hθ : b*(1+P.B) ≤ θ P) :
    (∀ t : ℝ, ‖S F P t‖ ≤ linearCost C c b * (1 + P.κ*(1+P.B)*|t|)) ∧
    (0 < m F P → ∀ t : ℝ, ‖S F P t‖ ≤ linearCost C c b *
      (1 + Real.sqrt ((1+P.B)/m F P))) := by
  let Q := Real.sqrt (C/(c*b))
  have hC : 0 < C := by linarith [h.bounds.hC]
  have hκ := P.hk
  have hB : 0 < 1 + P.B := by linarith [P.hB]
  have hQ : 0 ≤ Q := Real.sqrt_nonneg _
  have hU := linearCost_pos hC.le c b
  have h₀ : 1 + Q ≤ linearCost C c b := by
    unfold linearCost Q
    linarith [mul_nonneg hC.le hQ,Real.sqrt_nonneg C]
  have h₁ : C * Q ≤ linearCost C c b := by
    change C*Q ≤ 1+Q+C*Q+Real.sqrt C
    linarith [Real.sqrt_nonneg C]
  have h₂ : Real.sqrt C ≤ linearCost C c b := by
    change Real.sqrt C ≤ 1+Q+C*Q+Real.sqrt C
    linarith [mul_nonneg hC.le hQ]
  constructor
  · intro t
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro X
    refine (pair_norm _).trans ((add_le_add
      (first_linear h hm hb hθ X t) (second_bound h hm hb hθ X t)).trans ?_)
    calc
      _ = ((1 + Q) + C*Q * (P.κ*(1+P.B)*|t|)) * ‖X‖ := by unfold Q; ring
      _ ≤ _ := by
        rw [mul_add (linearCost _ _ _), mul_one]
        exact mul_le_mul_of_nonneg_right
          (add_le_add h₀ (mul_le_mul_of_nonneg_right h₁ (by positivity))) (norm_nonneg _)
  · intro hm' t
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro X
    refine (pair_norm _).trans ((add_le_add
      (first_bound h hm' X t) (second_bound h hm hb hθ X t)).trans ?_)
    rw [← add_mul, mul_add (linearCost _ _ _), mul_one, add_comm (linearCost _ _ _)]
    exact mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_right h₂ (Real.sqrt_nonneg _)) (by linarith))
      (norm_nonneg _)

/-- The lower cutoff for B ≤ 1 comes from an actual negative direction,
uniform over the front, so the argument also works at the crossing. -/
lemma threshold_floor {α : ℝ} (ha : 0 < α) (h1 : α < 1) :
    ∃ a : ℝ, 0 < a ∧ ∀ F, ∀ h : Thin α F, ∀ B ∈ Icc (0:ℝ) 1,
      a ≤ critical ha h1 h B := by
  obtain ⟨a,hg,ha'⟩ := ((low_frequency (B := 1) ha h1).and self_mem_nhdsWithin).exists
  have hp : 0 < a := ha'
  refine ⟨a,hp,?_⟩
  intro F he B hb
  have hneg : m F (input ha h1 hb.1 a) < 0 := by
    apply m_negative F (regime ha h1 hb.1 a)
    simp only [regime,ite_eq_left hp]
    linarith [hb.2]
  exact le_of_not_gt fun hlt =>
    hneg.not_ge ((critical_spec ha h1 he hb.1).right _ hlt).le

lemma uniform_theta {α : ℝ} (ha : 0 < α) (h1 : α < 1) :
    ∃ b : ℝ, 0 < b ∧ ∀ F, ∀ h : Thin α F, ∀ B, ∀ hb : 0 ≤ B,
      ∀ x ≥ critical ha h1 h B, b*(1+B) ≤ θ (input ha h1 hb x) := by
  obtain ⟨a,hp,ha'⟩ := threshold_floor ha h1
  let b := min 1 (a^(1+α)) / 2
  have hb₀ : 0 < b := half_pos (lt_min zero_lt_one (Real.rpow_pos_of_pos hp _))
  have hb₁ : b ≤ 1/2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  refine ⟨b,hb₀,?_⟩
  intro F h B hb x hx
  have hx' := (critical_spec ha h1 h hb).pos.trans_le hx
  have ht := low_pos (input ha h1 hb x)
  simp only [θ,low,input,physical,regime,ite_eq_left hx'] at ht ⊢
  rcases le_total 1 B with hB|hB
  · nlinarith [mul_le_mul_of_nonneg_right hb₁ hb]
  · have he := (ha' F h B ⟨hb,hB⟩).trans hx
    have hr : min 1 (a^(1+α)) ≤ min 1 (x^(1+α)) :=
      min_le_min le_rfl (Real.rpow_le_rpow hp.le he (by positivity))
    have hmul : b*(1+B) ≤ b*2 :=
      mul_le_mul_of_nonneg_left (by linarith) hb₀.le
    unfold b at *
    linarith

theorem uniform_stable {α : ℝ} (ha : 0 < α) (h1 : α < 1) :
    ∃ C > 0, ∀ F, ∀ h : Thin α F, ∀ B, ∀ hb : 0 ≤ B, ∀ x ≥ critical ha h1 h B,
      let P := input ha h1 hb x
      0 ≤ m F P ∧ (∀ t : ℝ, ‖S F P t‖ ≤ C * (1 + x*(1+B)*|t|)) ∧
      (0 < m F P → ∀ t : ℝ, ‖S F P t‖ ≤ C * (1 + Real.sqrt ((1+B)/m F P))) := by
  obtain ⟨c,C,k,L,_,hC,_,_,hu⟩ := uniform_control ha h1
  obtain ⟨b,hb',ht⟩ := uniform_theta ha h1
  refine ⟨linearCost C c b, linearCost_pos hC.le c b,?_⟩
  intro F h B hb x hx P
  have hs := critical_spec ha h1 h hb
  have hx' := hs.pos.trans_le hx
  have hm : 0 ≤ m F P := by
    change 0 ≤ m F (input ha h1 hb x)
    rcases hx.eq_or_lt with hx | hx
    · rw [← hx, hs.zero]
    · exact (hs.right _ hx).le
  have hc : Control F P (d₀ α) c C (error α F.ε) k L :=
    hu F (h.small ha h1) (regime ha h1 hb x) rfl
  obtain ⟨hl,hp⟩ := stable_operator hc hm hb' (ht F h B hb x hx)
  have he : P.κ = x := by simp [P,input,physical,regime,hx']
  rw [he] at hl
  exact ⟨hm,hl,hp⟩

/-- Pointwise minimum in 2.9, taking the linear entry at the threshold. -/
def factor (x B m t : ℝ) := if m = 0 then x*(1+B)*|t|
  else min (x*(1+B)*|t|) (Real.sqrt ((1+B)/m))

theorem uniform_minimum {α : ℝ} (ha : 0 < α) (h1 : α < 1) :
    ∃ C > 0, ∀ F, ∀ h : Thin α F, ∀ B, ∀ hb : 0 ≤ B, ∀ x ≥ critical ha h1 h B,
      let P := input ha h1 hb x
      0 ≤ m F P ∧ ∀ t : ℝ, ‖S F P t‖ ≤ C * (1 + factor x B (m F P) t) := by
  obtain ⟨C,hC,hs⟩ := uniform_stable ha h1
  refine ⟨C,hC,?_⟩
  intro F h B hb x hx P
  obtain ⟨hm,ht,hg⟩ := hs F h B hb x hx
  refine ⟨hm,?_⟩
  intro t
  unfold factor
  split_ifs with he
  · exact ht t
  rw [← min_add_add_left, mul_min_of_nonneg _ _ hC.le]
  exact le_min (ht t) (hg (lt_of_le_of_ne hm (Ne.symm he)) t)

/-- The second assertion of 2.9. The gap from 2.4(v) absorbs arbitrary B. -/
theorem uniform_high {α : ℝ} (ha : 0 < α) (h1 : α < 1) :
    ∃ C > 0, ∀ F, ∀ h : Thin α F, ∀ δ ∈ Ioc (0:ℝ) 1,
      ∀ x ≥ critical ha h1 h 0 + δ, ∀ B, ∀ hb : 0 ≤ B, ∀ t : ℝ,
        ‖S F (input ha h1 hb x) t‖ ≤ C / Real.sqrt δ := by
  obtain ⟨C,hC,hs⟩ := uniform_stable ha h1
  obtain ⟨a,ha',hg⟩ := stable_gap ha h1
  refine ⟨C * (1 + Real.sqrt (1/a)), by positivity,?_⟩
  intro F h δ hδ x hx B hb t
  let P := input ha h1 hb x
  have hd := hδ.1
  have hB : 0 < 1+B := by linarith
  have hκ : critical ha h1 h B ≤ x :=
    ((critical_decreases ha h1 h).antitoneOn (mem_Ici.mpr (le_refl 0))
      (mem_Ici.mpr hb) hb).trans ((le_add_of_nonneg_right hd.le).trans hx)
  have hm : a*δ*(1+B) ≤ m F P :=
    (le_inf_iff (unit F) (D_sa F P)).mpr (hg F h δ hδ x hx B hb)
  have hm' : 0 < m F P := (mul_pos (mul_pos ha' hd) hB).trans_le hm
  have he : Real.sqrt ((1+B)/m F P) * Real.sqrt δ ≤ Real.sqrt (1/a) := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hm' ha']
    linarith only [hm]
  refine (hs F h B hb x hκ).2.2 hm' t |>.trans ?_
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hd), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  rw [add_mul, one_mul]
  exact add_le_add (Real.sqrt_le_one.mpr hδ.2) he

end Uniform

end Gsqg.WeightedStable

module

public import Gsqg.WaveHigh

@[expose] public section

/-!
# Quartic feedback into the fifth wave coefficient, Remark 3.19(ii)

Delete the fourth and fifth multilinear forms in the recursion itself.
The first three rows are unchanged. Parity rules out resonant output
at order four, and the resulting fourth-row error enters order five
through the two ordered quadratic terms. The actual infinite-strip
symbols are used in the last section.
-/

noncomputable section
open Finset
open scoped Gsqg.GraphFront
namespace Gsqg.FifthFeedback
open WaveCoefficients

variable {E : Type*} [NormedAddCommGroup E] {D : Forms E} {Z Y : Coeff E}
    {w : ℤ → ℝ} {n i : ℕ} {C U : ℝ}

/-- Delete precisely the two omitted arities, at every degree. -/
def reduced (D : Forms E) : Forms E := fun i =>
  if i = 4 ∨ i = 5 then fun _ _ => 0 else D i

theorem reduced_adds (hD : AddsModes D) : AddsModes (reduced D) := by
  intro i hi a k hk
  unfold reduced at hk
  split at hk
  · exact (hk rfl).elim
  exact hD i hi a k hk

theorem unchanged (D : Forms E) (Z : Coeff E) (hn : n ≤ 3) :
    Q (reduced D) Z n = Q D Z n := by
  funext k
  rw [Q_eq,Q_eq]
  refine sum_congr rfl fun i hi => ?_
  have h := (mem_Icc.mp hi).2
  rw [reduced,ite_eq_right (by omega : ¬(i = 4 ∨ i = 5))]

theorem degree {ν : Fin i → Fin n} (hν : ν ∈ parts n i) (j : Fin i) :
    1 ≤ (ν j).val ∧ (ν j).val + i ≤ n + 1 := by
  obtain ⟨hp,hs⟩ := (mem_filter.mp hν).2
  have h : (ν j).val - 1 ≤ ∑ a, ((ν a).val - 1) :=
    single_le_sum (f := fun a => (ν a).val - 1) (fun _ _ => Nat.zero_le _) (mem_univ j)
  have hh : (∑ a, ((ν a).val - 1)) + i = n := by
    calc
      _ = ∑ a, ((ν a).val - 1 + 1) := by rw [sum_add_distrib]; simp
      _ = _ := (sum_congr rfl fun a _ => Nat.sub_add_cancel (hp a)).trans hs
  exact ⟨hp j,by omega⟩

def term (D : Forms E) (Z : Coeff E) {n i : ℕ} (ν : Fin i → Fin n) :=
  D i (fun j => Z (ν j).val)

def unitCost (C U : ℝ) (i : ℕ) := C * ((i:ℝ)^2 * 8^i) * U^i
def cost (C U : ℝ) (n : ℕ) :=
  ∑ i ∈ Icc 2 n, ∑ _ ∈ parts n i, unitCost C U i

theorem cost_nonneg (hC : 0 ≤ C) (hU : 0 ≤ U) (n : ℕ) : 0 ≤ cost C U n :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by unfold unitCost; positivity

theorem direct (hw : ∀ k, 0 ≤ w k) (hT : Tame w C D) (hC : 0 ≤ C)
    (hs : ∀ n, Function.support (Z n) ⊆ ↑(window n))
    (hi : 2 ≤ i) (ν : Fin i → Fin n) (h : ∀ j, X w Z (ν j).val ≤ U) (K : Finset ℤ) :
    mass w K (term D Z ν) ≤ unitCost C U i := by
  refine (hT.bound i hi (fun j => Z (ν j).val) (fun j => (ν j).val) (fun j => hs _) K).trans ?_
  unfold unitCost
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (prod_le_prod₀ (fun _ _ => mass_nonneg hw _ _) (fun j _ => h j)).trans_eq
    (by rw [prod_const,card_univ,Fintype.card_fin])

theorem rows (hw : ∀ k, 0 ≤ w k) {K : Finset ℤ}
    (A : ∀ i, (Fin i → Fin n) → ℤ → E)
    (h : ∀ i ∈ Icc 2 n, ∀ ν ∈ parts n i, mass w K (A i ν) ≤ unitCost C U i) :
    mass w K (fun k => ∑ i ∈ Icc 2 n, ∑ ν ∈ parts n i, A i ν k) ≤ cost C U n := by
  refine (mass_sum _ (fun i k => ∑ ν ∈ parts n i, A i ν k) hw K).trans ?_
  refine sum_le_sum fun i hi => ?_
  exact (mass_sum _ (A i) hw K).trans (sum_le_sum (h i hi))

theorem support_sub {u v : ℤ → E} {n : ℕ}
    (hu : Function.support u ⊆ ↑(window n)) (hv : Function.support v ⊆ ↑(window n)) :
    Function.support (u - v) ⊆ ↑(window n) := by
  intro k hk
  by_contra ho
  have hu' : u k = 0 := by by_contra h; exact ho (hu h)
  have hv' : v k = 0 := by by_contra h; exact ho (hv h)
  exact hk (by simp [hu',hv'])

/-- Both possible positions of the fourth-order correction are kept. -/
theorem quadratic (hw : ∀ k, 0 ≤ w k) (hT : Tame w C D) (hC : 0 ≤ C)
    (hs : ∀ n, Function.support (Z n) ⊆ ↑(window n))
    (hs' : ∀ n, Function.support (Y n) ⊆ ↑(window n))
    (h₁ : Z 1 = Y 1) (hZ : X w Z 1 ≤ U) (hΔ : mass w (window 4) (Z 4 - Y 4) ≤ U)
    {ν : Fin 2 → Fin n} (hν : (ν 0).val = 4 ∧ (ν 1).val = 1 ∨
      (ν 0).val = 1 ∧ (ν 1).val = 4) (K : Finset ℤ) :
    mass w K (term D Z ν - term (reduced D) Y ν) ≤ unitCost C U 2 := by
  let Δ := Z 4 - Y 4
  have hd : Function.support Δ ⊆ ↑(window 4) := support_sub (hs 4) (hs' 4)
  have hd' := (window 4).finite_toSet.subset hd
  have hy := (window 4).finite_toSet.subset (hs' 4)
  have hx := (window 1).finite_toSet.subset (hs 1)
  have hm : Y 4 + Δ = Z 4 := by unfold Δ; abel
  have eq (W : Coeff E) :
      (fun j => W (ν j).val) = two (W (ν 0).val) (W (ν 1).val) := by
    funext j
    fin_cases j <;> simp
  have hu := (mass_nonneg hw (window 1) (Z 1)).trans hZ
  have hz := mul_le_mul hZ hΔ (mass_nonneg hw (window 4) Δ) hu
  have hp : 0 ≤ C * (2^2 * 8^2) := by positivity
  unfold term
  rw [eq Z,eq Y,reduced,ite_eq_right (by omega : ¬(2 = (4:ℕ) ∨ 2 = 5))]
  rcases hν with h|h
  · have he := hT.add_left _ _ _ hy hd' hx
    rw [hm] at he
    rw [h.1,h.2,← h₁,he,add_sub_cancel_left]
    have ht := hT.bound 2 le_rfl (two Δ (Z 1)) (fun j => if j = 0 then 4 else 1)
      (by intro j; unfold two; split; exact hd; exact hs 1) K
    have ht' : mass w K (D 2 (two Δ (Z 1))) ≤
        C*(2^2*8^2)*(mass w (window 4) Δ * X w Z 1) := by simpa [Fin.prod_univ_two,X] using ht
    simpa [unitCost,sq] using ht'.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hΔ hZ (mass_nonneg hw _ _) hu) hp)
  have he := hT.add_right _ _ _ hx hy hd'
  rw [hm] at he
  rw [h.1,h.2,← h₁,he,add_sub_cancel_left]
  have ht := hT.bound 2 le_rfl (two (Z 1) Δ) (fun j => if j = 0 then 1 else 4)
    (by intro j; unfold two; split; exact hs 1; exact hd) K
  have ht' : mass w K (D 2 (two (Z 1) Δ)) ≤
      C*(2^2*8^2)*(X w Z 1 * mass w (window 4) Δ) := by simpa [Fin.prod_univ_two,X] using ht
  simpa [unitCost,sq] using ht'.trans (mul_le_mul_of_nonneg_left hz hp)


theorem source_error (hw : ∀ k, 0 ≤ w k) (hT : Tame w C D) (hC : 0 ≤ C)
    (hs : ∀ n, Function.support (Z n) ⊆ ↑(window n))
    (hs' : ∀ n, Function.support (Y n) ⊆ ↑(window n))
    (h₃ : ∀ m ≤ 3, Z m = Y m)
    (h₁ : X w Z 1 ≤ U) (hn : n ≤ 5)
    (h₂ : n = 5 → X w Z 2 ≤ U)
    (hΔ : n = 5 → mass w (window 4) (Z 4 - Y 4) ≤ U) (K : Finset ℤ) :
    mass w K (Q D Z n - Q (reduced D) Y n) ≤ cost C U n := by
  let A := fun i (ν : Fin i → Fin n) => term D Z ν - term (reduced D) Y ν
  have he : Q D Z n - Q (reduced D) Y n =
      fun k => ∑ i ∈ Icc 2 n, ∑ ν ∈ parts n i, A i ν k := by
    funext k
    simp only [Pi.sub_apply,Q_eq,← sum_sub_distrib,A,term]
  rw [he]
  apply rows hw A
  intro i hi ν hν
  obtain ⟨hi,hi'⟩ := mem_Icc.mp hi
  have hp := degree hν
  by_cases ht : i = 4 ∨ i = 5
  · have hz : term (reduced D) Y ν = 0 := by
      funext k
      simp only [term,reduced,ite_eq_left ht,Pi.zero_apply]
    unfold A
    rw [hz,sub_zero]
    refine direct hw hT hC hs hi ν ?_ K
    intro j
    have hm := hp j
    by_cases h : (ν j).val = 1
    · rw [h]; exact h₁
    rw [show (ν j).val = 2 by omega]
    exact h₂ (by omega)
  by_cases hsmall : ∀ j, (ν j).val ≤ 3
  · have hz : term D Z ν = term (reduced D) Y ν := by
      rw [term,term,reduced,ite_eq_right ht]
      exact congrArg (D i) (funext fun j => h₃ _ (hsmall j))
    have hu : 0 ≤ U := (mass_nonneg hw (window 1) (Z 1)).trans h₁
    simp only [A,hz,sub_self,mass,Pi.zero_apply,norm_zero,mul_zero,sum_const_zero]
    unfold unitCost
    positivity
  push Not at hsmall
  obtain ⟨j,hj⟩ := hsmall
  have hm := hp j
  have hi2 : i = 2 := by omega
  subst i
  have hn5 : n = 5 := by omega
  refine quadratic hw hT hC hs hs' (h₃ 1 (by omega)) h₁ (hΔ hn5) ?_ K
  have he' := (mem_filter.mp hν).2.2
  rw [Fin.sum_univ_two] at he'
  have hp₀ := hp 0
  have hp₁ := hp 1
  fin_cases j <;> simp at hj <;> omega

section Resolution

variable [NormedSpace ℝ E] [NormedSpace ℂ E]
    {l μ R : ℝ} {S : Pencil E} {v b : E}

def computed (l : ℝ) (S : Pencil E) (D : Forms E) (v b : E) :=
  coeff l S (reduced D) (seed v b)

theorem formal (hz : Formal l S D (seed v b) Z) (hi : InvertibleTail S) :
    Formal l S (reduced D) (seed v b) (computed l S D v b) := by
  apply coeff_formal _ _ hi (seed_zero _ _)
  intro k
  by_cases hk : k = 0
  · rw [hk,seed_zero,map_zero]
  simpa only [hz.first,Q_one,Pi.zero_apply,smul_zero] using hz.equation 1 le_rfl k hk

theorem same (hz : Formal l S D (seed v b) Z)
    (hy : Formal l S (reduced D) (seed v b) Y) (hi : InvertibleTail S) :
    ∀ n ≤ 3, Z n = Y n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases h0 : n = 0
    · rw [h0,hz.start,hy.start]
    by_cases h1 : n = 1
    · rw [h1,hz.first,hy.first]
    funext k
    by_cases hk : k = 0
    · rw [hk,hz.mean,hy.mean]
    apply (hi n (by omega) k hk).1
    rw [hz.equation n (by omega) k hk,hy.equation n (by omega) k hk,unchanged D Y hn,
      Q_congr (Z := Z) (V := Y) (n := n) D (fun j hj => ih j hj (by omega))]

theorem support (hz : Formal l S D (seed v b) Z) (hi : InvertibleTail S) (hD : AddsModes D)
    (n : ℕ) : Function.support (Z n) ⊆ ↑(window n) :=
  fun _ hk => mem_Icc.mpr (abs_le.mp (hz.frequency hi hD n _ hk).2.1)

theorem zero_even (hz : Formal l S D (seed v b) Z) (hi : InvertibleTail S) (hD : AddsModes D)
    (hn : n = 2 ∨ n = 4) (k : ℤ) (hk : |k| = 1) : Z n k = 0 := by
  by_contra h
  have h' := (hz.frequency hi hD n k h).2.2
  rcases (abs_eq (by norm_num : (0:ℤ) ≤ 1)).mp hk with ht|ht <;> omega

theorem even_bound (hw : ∀ k, 0 ≤ w k) (hr : Estimate l μ R S) (hR : 0 ≤ R)
    (hn : 2 ≤ n) {u f : ℤ → E}
    (h₀ : u 0 = 0) (hν : ∀ k, |k| = 1 → u k = 0)
    (he : ∀ k, k ≠ 0 → S n k (u k) = factor l k • f k) :
    mass w (window n) u ≤ R * mass w (window n) f := by
  unfold mass
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (hw k)
  by_cases hk : k = 0
  · rw [hk,h₀,norm_zero]; positivity
  by_cases h : |k| = 1
  · rw [hν _ h,norm_zero]; positivity
  simpa only [theta,ite_eq_right h,mul_one] using hr n hn k hk _ _ (he k hk)


theorem second (hz : Formal l S D (seed v b) Z) (hi : InvertibleTail S) (hD : AddsModes D)
    (hw : ∀ k, 0 ≤ w k) (hr : Estimate l μ R S) (hR : 0 ≤ R)
    (hT : Tame w C D) (hC : 0 ≤ C) (h₁ : X w Z 1 ≤ U) :
    X w Z 2 ≤ R * cost C U 2 := by
  refine (even_bound hw hr hR (n := 2) (u := Z 2) le_rfl (f := Q D Z 2) (hz.mean _)
    (zero_even hz hi hD (.inl rfl)) (hz.equation _ (by omega))).trans ?_
  apply mul_le_mul_of_nonneg_left _ hR
  refine rows hw (fun _ ν => term D Z ν) ?_
  intro i hi' ν hν
  refine direct hw hT hC (support hz hi hD) (mem_Icc.mp hi').1 ν ?_ _
  intro j
  have h := degree hν j
  have h' := (mem_Icc.mp hi').1
  rw [show (ν j).val = 1 by omega]
  exact h₁

theorem diff_eq (hz : Formal l S D (seed v b) Z)
    (hy : Formal l S (reduced D) (seed v b) Y)
    (hn : 1 ≤ n) (k : ℤ) (hk : k ≠ 0) :
    S n k ((Z n - Y n) k) = factor l k • ((Q D Z n - Q (reduced D) Y n) k) := by
  rw [Pi.sub_apply,map_sub,hz.equation n hn k hk,hy.equation n hn k hk,Pi.sub_apply,smul_sub]

/-- An omitted quartic vertex does not incur a resonant inverse. -/
theorem fourth (hz : Formal l S D (seed v b) Z)
    (hy : Formal l S (reduced D) (seed v b) Y) (hi : InvertibleTail S) (hD : AddsModes D)
    (hw : ∀ k, 0 ≤ w k) (hr : Estimate l μ R S) (hR : 0 ≤ R)
    (hT : Tame w C D) (hC : 0 ≤ C) (h₁ : X w Z 1 ≤ U) :
    mass w (window 4) (Z 4 - Y 4) ≤ R * cost C U 4 := by
  have he := even_bound hw hr hR (n := 4) (u := Z 4 - Y 4) (by omega)
    (by simp [hz.mean,hy.mean]) (fun k hk => by
      rw [Pi.sub_apply,zero_even hz hi hD (.inr rfl) k hk,
        zero_even hy hi (reduced_adds hD) (.inr rfl) k hk,sub_self])
    (diff_eq hz hy (by omega))
  exact he.trans (mul_le_mul_of_nonneg_left (source_error hw hT hC
    (support hz hi hD) (support hy hi (reduced_adds hD)) (same hz hy hi) h₁
    (by omega) (by omega) (by omega) _) hR)

def envelope (C R U : ℝ) := max U (max (R * cost C U 2) (R * cost C U 4))

/-- Only the inversion at order five can cost μ⁻². This includes
the error propagated through both orderings of the quadratic term. -/
theorem fifth (hz : Formal l S D (seed v b) Z)
    (hy : Formal l S (reduced D) (seed v b) Y) (hi : InvertibleTail S) (hD : AddsModes D)
    (hw : ∀ k, 1 ≤ w k) (hr : Estimate l μ R S) (hR : 0 ≤ R)
    (hT : Tame w C D) (hC : 0 ≤ C) (h₁ : X w Z 1 ≤ U)
    (k : ℤ) (hk : k ≠ 0) :
    ‖Z 5 k - Y 5 k‖ ≤ R * cost C (envelope C R U) 5 * theta μ k := by
  have hw' (k) := zero_le_one.trans (hw k)
  have h₂ := second hz hi hD hw' hr hR hT hC h₁
  have h₄ := fourth hz hy hi hD hw' hr hR hT hC h₁
  have he := source_error (n := 5) (U := envelope C R U) hw' hT hC (support hz hi hD)
    (support hy hi (reduced_adds hD)) (same hz hy hi) (h₁.trans (le_max_left _ _))
    le_rfl (fun _ => h₂.trans ((le_max_left _ _).trans (le_max_right _ _)))
    (fun _ => h₄.trans ((le_max_right _ _).trans (le_max_right _ _))) {k}
  rw [mass,sum_singleton] at he
  have hθ : 0 ≤ theta μ k := by unfold theta; split <;> positivity
  rw [mul_right_comm]
  exact (hr 5 (by omega) k hk _ _ (diff_eq hz hy (by omega) k hk)).trans
    (mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left (norm_nonneg _) (hw k)).trans he)
      (mul_nonneg hR hθ))

end Resolution


section Actual
open Weighted (Front both)
open WaveBootstrap (weight)
open WaveResolvent (Space Bounds costAll costAll_pos)

variable {F : Front} {he : F.ε ≤ 1/10} {α l μ R H : ℝ} {ha : 0 < α}
    {h1 : α < 1} {hl : 0 ≤ l} {M : ℕ → ℝ} {e : Space F 0}

/-- The same seed and resolvent as in the full wave. Only the
multilinear forms of orders four and five are suppressed. -/
def approximation (s : WaveHigh.Series F he ha h1 l μ hl e) : Coeff (Space F 1) :=
  computed l (WaveSpectrum.family F ha h1 1 l μ)
    (WaveKernel.forms F he ha h1 l hl 1 le_rfl)
    (s.u 0) (GraphNegative.jet (both F) 1 (s.u 0))

def uniformCost (F : Front) (ha : 0 < α) (h1 : α < 1) (H : ℝ) (M : ℕ → ℝ) :=
  let C := WaveTame.constant F α
  let U := 2 * (1+H) * costAll F ha h1 1
  M 1 * cost C (envelope C (M 1) U) 5

theorem uniform_nonneg (F : Front) (ha : 0 < α) (h1 : α < 1) (hH : 0 ≤ H)
    (hM : 0 ≤ M 1) : 0 ≤ uniformCost F ha h1 H M := by
  have hu := costAll_pos F ha h1 1
  exact mul_nonneg hM (cost_nonneg (WaveTame.constant_nonneg _ _)
    (le_max_of_le_left (by positivity)) _)

set_option maxHeartbeats 600000 in
theorem physical (s : WaveHigh.Series F he ha h1 l μ hl e)
    (hb : Bounds F ha h1 l μ R M) (hh : l ≤ H) :
    (∀ n ≤ 3, s.Z 0 n = approximation s n) ∧
    mass (weight l) (window 4) (s.Z 0 4 - approximation s 4) ≤
      M 1 * cost (WaveTame.constant F α) (2 * (1+H) * costAll F ha h1 1) 4 ∧
    ‖s.Z 0 5 1 - approximation s 5 1‖ ≤ uniformCost F ha h1 H M * (μ^2)⁻¹ := by
  have hi := WaveSpectrum.invertible_tail F ha h1 hb 1
  have hR := WaveSpectrum.estimate_tail F ha h1 hb 1
  have hw (k) : 1 ≤ weight l k := le_add_of_nonneg_right (mul_nonneg hl (abs_nonneg _))
  have hD := WaveKernel.adds F he ha h1 l hl 1 le_rfl
  have ht := WaveTame.tame F he ha h1 l hl
  have hc := WaveTame.constant_nonneg F α
  have hy := formal (s.formal 0) hi
  have hZ : X (weight l) (s.Z 0) 1 ≤ 2 * (1+H) * costAll F ha h1 1 := by
    rw [← s.full,WaveHigh.X,Pi.add_apply,s.first_outer,add_zero]
    exact (s.seed_limits hh 0).2
  refine ⟨same (s.formal 0) hy hi,fourth (s.formal 0) hy hi hD
    (WaveBootstrap.weight_nonneg hl) hR (hb.pos_m 1).le ht hc hZ,?_⟩
  have hb' := fifth (s.formal 0) hy hi hD hw hR (hb.pos_m 1).le ht hc hZ 1 one_ne_zero
  rw [theta,abs_one,ite_eq_left rfl] at hb'
  exact hb'

/-- The discarded terms thus contribute at most O(μ²) after the
normalization used in the reported fifth-coefficient computation. -/
theorem normalized (s : WaveHigh.Series F he ha h1 l μ hl e)
    (hb : Bounds F ha h1 l μ R M) (hh : l ≤ H) (hμ : 0 < μ) :
    ‖μ^4 • s.Z 0 5 1 - μ^4 • approximation s 5 1‖ ≤
      uniformCost F ha h1 H M * μ^2 := by
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ μ^4)]
  refine (mul_le_mul_of_nonneg_left (physical s hb hh).2.2 (by positivity)).trans_eq ?_
  field_simp

open GraphEnergy (embed)
open scoped InnerProductSpace

/-- The coefficients in the numerical comparison concern an orthogonal
projection in L²(|p| dy), distinct from the growing spectral projection. -/
def scalar (x y : Weighted.W F) := ⟪x,y⟫_ℂ / ⟪x,x⟫_ℂ

theorem scalar_iff {x : Weighted.W F} (hx : x ≠ 0) (y : Weighted.W F) (c : ℂ) :
    ⟪x,y - c • x⟫_ℂ = 0 ↔ c = scalar x y := by
  rw [inner_sub_right,inner_smul_right,sub_eq_zero,scalar,
    eq_div_iff (inner_self_ne_zero.mpr hx),eq_comm]

theorem scalar_diff {x : Weighted.W F} (hx : x ≠ 0) (y z : Weighted.W F) :
    ‖scalar x y - scalar x z‖ * ‖x‖ ≤ ‖y-z‖ := by
  have hp := norm_pos_iff.mpr hx
  rw [scalar,scalar,← sub_div,← inner_sub_right,norm_div,inner_self_eq_norm_sq_to_K,
    norm_pow,RCLike.norm_ofReal,abs_of_nonneg hp.le,div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right (norm_inner_le_norm (𝕜 := ℂ) x (y-z)) hp.le).trans_eq (by ring)

def reference (s : WaveHigh.Series F he ha h1 l μ hl e) :=
  embed F 1 (s.Z 0 1 1)

theorem reference_ne (s : WaveHigh.Series F he ha h1 l μ hl e) : reference s ≠ 0 := by
  have hu := WaveTame.lifted_norm F ha h1 s.leading (s.lift 0)
  have hp : 0 < ‖s.u 0‖ := zero_lt_one.trans_le hu
  intro h
  have hz : s.Z 0 1 1 = 0 := GraphEnergy.embed_injective F 1
    (h.trans (map_zero (embed F 1)).symm)
  rw [(s.formal 0).first,seed,ite_eq_left rfl,neg_eq_zero] at hz
  exact (norm_pos_iff.mp hp) hz

/-- Use n = 3 and n = 5 for b₃ and b₅ respectively. -/
def projected (s : WaveHigh.Series F he ha h1 l μ hl e)
    (W : Coeff (Space F 1)) (n : ℕ) :=
  scalar (reference s) (embed F 1 (μ^(n-1) • W n 1))

theorem projected_error (s : WaveHigh.Series F he ha h1 l μ hl e)
    (hb : Bounds F ha h1 l μ R M) (hh : l ≤ H) (hμ : 0 < μ) :
    projected s (s.Z 0) 3 = projected s (approximation s) 3 ∧
    ‖projected s (s.Z 0) 5 - projected s (approximation s) 5‖ * ‖reference s‖ ≤
      Real.sqrt 2 * (uniformCost F ha h1 H M * μ^2) := by
  constructor
  · unfold projected
    rw [(physical s hb hh).1 3 le_rfl]
  unfold projected
  refine (scalar_diff (reference_ne s) _ _).trans ?_
  rw [← map_sub]
  exact (GraphEnergy.norm_le F 1 _).trans
    (mul_le_mul_of_nonneg_left (normalized s hb hh hμ) (Real.sqrt_nonneg _))

end Actual
end Gsqg.FifthFeedback

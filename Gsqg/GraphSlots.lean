module

public import Gsqg.GraphInputs
public import Gsqg.ModeIntegral

@[expose] public section

/-!
# Choosing free factors for the graph Leibniz formulas

For §3, (nl:leibf) and Lemma 3.8, the unweighted top derivative is
enough for vertical differentiation. A term carrying a horizontal
derivative must use its prescribed free slot. In either case the other
slots are chosen separately for each multi-index.
-/

open Set MeasureTheory Filter
noncomputable section
namespace Gsqg.GraphSlots
open AnalyticGraph VerticalJet GraphInputs ModeIntegral

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} {a : Option ι → ℕ}

/-- The two largest orders are free, so a nonfree factor has at most
one third of the total order in (nl:tame)(b). -/
theorem largest_two (hn : 2 ≤ Fintype.card ι) (ha : (∑ j, a j) ≤ m) :
    ∃ s : Finset ι, s.card + 2 = Fintype.card ι ∧
      ∀ k ∈ s, 3 * a (some k) ≤ m := by
  have h₀ : (Finset.univ : Finset ι).Nonempty :=
    Finset.card_pos.mp (by simpa using (show 0 < Fintype.card ι by omega))
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image _ (fun k => a (some k)) h₀
  obtain ⟨t,ht⟩ := Fintype.exists_ne_of_one_lt_card hn i
  have h₁ : (Finset.univ.erase i).Nonempty := ⟨t, by simp [ht]⟩
  obtain ⟨j,hji,hj⟩ := Finset.exists_max_image _ (fun k => a (some k)) h₁
  have hne := (Finset.mem_erase.mp hji).1
  refine ⟨(Finset.univ.erase i).erase j, (ModeContinuity.two_free hne.symm).2.2, ?_⟩
  intro k hk
  obtain ⟨hkj,hki⟩ := Finset.mem_erase.mp hk
  have hj' : some j ∈ Finset.univ.erase (some i) := by simp [hne]
  have hk' : some k ∈ (Finset.univ.erase (some i)).erase (some j) := by
    simp [hkj, (Finset.mem_erase.mp hki).1]
  have hb := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) hk'
  rw [← Finset.add_sum_erase _ a (Finset.mem_univ (some i)),
    ← Finset.add_sum_erase _ a hj'] at ha
  have h₃ := hi k (Finset.mem_univ k)
  have h₄ := hj k hki
  omega

/-- In (nl:tame)(a,c), the horizontal derivative fixes one free
position. The other is chosen to maximize the remaining order. -/
theorem prescribed (hn : 2 ≤ Fintype.card ι) (i : ι) (ha : (∑ j, a j) ≤ m) :
    ∃ j : ι, j ≠ i ∧ ∀ k ∈ (Finset.univ.erase i).erase j,
      a (some k) ≤ a (some j) ∧ a (some k) + a (some j) ≤ m := by
  obtain ⟨t,ht⟩ := Fintype.exists_ne_of_one_lt_card hn i
  have h₁ : (Finset.univ.erase i).Nonempty := ⟨t, by simp [ht]⟩
  obtain ⟨j,hji,hj⟩ := Finset.exists_max_image _ (fun k => a (some k)) h₁
  refine ⟨j,(Finset.mem_erase.mp hji).1, fun k hk =>
    ⟨hj k (Finset.mem_erase.mp hk).2, ?_⟩⟩
  have hk' : some k ∈ Finset.univ.erase (some j) := by simp [(Finset.mem_erase.mp hk).1]
  have hb := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) hk'
  rw [← Finset.add_sum_erase _ a (Finset.mem_univ (some j))] at ha
  omega

/-- The sole loss of a derivative on a nonfree factor in (nl:tame)(c)
is the pair of first-order factors at m = 2. -/
theorem prescribed_bound {u v : ℕ} (hm : 2 ≤ m) (h : u ≤ v) (hv : u + v ≤ m) :
    u + 1 ≤ m-1 ∨ (m = 2 ∧ u = 1 ∧ v = 1) := by omega

variable {E : Set ℝ} [CompactSpace E] {μ : Measure ℝ} {ρ L : ℝ}

/-- Reading a component after taking a vertical derivative, including
truncation at the two endpoints of each component of E. -/
theorem component_shift {j n r : ℕ} (h : j+n ≤ m) (hr : r ≤ n) (u : Jet E m) :
    component E n r (derivativeCLM E m h u) = component E m (j+r) u := by
  rw [component_eq E n hr, coord_derivativeCLM, component_eq E m (show j+r ≤ m by omega)]
  rfl

/-- Vertical terms use the full unweighted graph and only the lower
weighted norm with m' = max(1,m-1). -/
structure VerticalData (μ : Measure ℝ) (ρ L : ℝ) (A : ℝ → Jet E m) : Prop where
  unweighted : IsGraph μ 0 ρ L A
  weighted : ∀ j ≤ max 1 (m-1),
    IsGraph μ 1 ρ L (fun k => component E m j (A k))

theorem of_truncated {A : ℝ → Jet E m} (hm : 0 + max 1 (m-1) ≤ m)
    (h₀ : IsGraph μ 0 ρ L A)
    (h₁ : IsGraph μ 1 ρ L (fun k => derivativeCLM E m hm (A k))) :
    VerticalData μ ρ L A := by
  refine ⟨h₀, fun j hj => ?_⟩
  simpa only [component_shift hm hj, zero_add] using graph_component h₁ j

theorem of_full {A : ℝ → Jet E m} (h : IsGraph μ 1 ρ L A) :
    VerticalData μ ρ L A :=
  ⟨h.mono (Nat.zero_le _) le_rfl, fun j _ => graph_component h j⟩

variable (P : Family ι E m)

theorem vertical_domain (hρ : 0 ≤ ρ)
    (hA : ∀ i, VerticalData μ ρ P.lambda (P.A i)) (ha : (∑ j, a j) ≤ m) :
    P.Domain μ a := by
  obtain ⟨s,hs,h⟩ := largest_two P.card ha
  have hm := P.order
  refine ⟨s,hs,fun i hi => ?_, fun i _ =>
    ((graph_component (hA i).unweighted _).integrable hρ).norm,fun i hi => ?_⟩
  · have := h i hi
    omega
  · have := h i hi
    have h₀ := weighted_norm ((hA i).weighted (a (some i)) (by omega)) hρ P.scale
    have h₁ := weighted_norm ((hA i).weighted (a (some i)+1) (by omega)) hρ P.scale
    simp only [mul_add]
    exact h₀.add h₁

/-- The data after placing the horizontal derivative in position i. -/
def shifted (i : ι) : Family ι E m :=
  { P with
    A := insertX (n := fun _ => m) P.lambda P.A i
    measurable := insert_measurable (n := fun _ => m) P.measurable P.lambda i }

theorem shifted_self (i : ι) : (shifted P i).A i = dX P.lambda (P.A i) := by
  funext t
  simp only [shifted, insertX, ↓reduceIte, dX, Complex.ofReal_mul]
  congr 1
  ring

theorem shifted_ne {i j : ι} (hne : j ≠ i) : (shifted P i).A j = P.A j := by
  funext t
  simp [shifted, insertX, hne]

theorem shifted_domain (hρ : 0 ≤ ρ)
    (hA : ∀ i, IsGraph μ 1 ρ P.lambda (P.A i)) (i : ι) (ha : (∑ j, a j) ≤ m) :
    (shifted P i).Domain μ a := by
  obtain ⟨j,hne,h⟩ := prescribed P.card i ha
  have hm := P.order
  refine ⟨(Finset.univ.erase i).erase j, (ModeContinuity.two_free hne.symm).2.2,
    fun k hk => ?_, fun k _ => ?_, fun k hk => ?_⟩
  · obtain ⟨h₀,h₁⟩ := h k hk
    omega
  · by_cases hk : k = i
    · subst k
      rw [shifted_self]
      exact ((graph_component ((hA i).dx P.scale).1 _).integrable hρ).norm
    · rw [shifted_ne P hk]
      exact ((graph_component (hA k) _).integrable hρ).norm
  · rw [shifted_ne P (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1]
    exact weighted_component (hA k) hρ P.scale _

open Gsqg.Multilinear (frequencies spectral)
open Gsqg.CauchyKernel (coefficient)
open Gsqg.Compactness (rep rep_of_mem)


variable [SigmaFinite μ]

/-- The mode of one derivative distribution has an absolutely integrable
C(E)-valued representative. Independence from a particular set of jet
orders is useful when the top order on a slot still has one derivative
to spare. -/
def TermIntegrable (μ : Measure ℝ) [SigmaFinite μ] (x : ℝ) (a : Option ι → ℕ) : Prop :=
  ∃ f : (ι → ℝ) → C(E,ℂ), (∀ k y, f k y = P.term a x k y) ∧
    Integrable f (frequencies ι μ)

omit [DecidableEq ι] in
theorem eval_integrable {x : ℝ} (h : TermIntegrable P μ x a) (y : E) :
    Integrable (fun k => P.term a x k y) (frequencies ι μ) := by
  obtain ⟨f,hf,hi⟩ := h
  have he : Integrable (fun k => f k y) (frequencies ι μ) :=
    (ContinuousMap.evalCLM ℂ y).integrable_comp hi
  exact he.congr (Eventually.of_forall fun k => hf k y)

/-- The only summands needed to integrate the whole jet are those at
orders 0 and m. -/
theorem jet_integrable {x : ℝ} (h₀ : TermIntegrable P μ x 0)
    (hm : ∀ a : Option ι → ℕ, (∑ j, a j) = m → TermIntegrable P μ x a) :
    Integrable (P.coefficientJet x) (frequencies ι μ) := by
  refine integrable_of_endpoints P.shape P.small ?_ ?_
  · obtain ⟨f,hf,hi⟩ := h₀
    exact hi.congr (Eventually.of_forall (fun k => ContinuousMap.ext fun y =>
      (hf k y).trans (P.coefficientJet_zero x k y).symm))
  · let S := Finset.piAntidiag (Finset.univ : Finset (Option ι)) m
    choose! f hf hi using fun a (ha : a ∈ S) => hm a (Finset.mem_piAntidiag.mp ha).1
    have hsum : Integrable (fun k => ∑ a ∈ S, (Nat.multinomial Finset.univ a : ℂ) • f a k) (frequencies ι μ) :=
      integrable_finsetSum S (f := fun a k => (Nat.multinomial Finset.univ a : ℂ) • f a k)
        fun a ha => (hi a ha).smul (Nat.multinomial Finset.univ a : ℂ)
    refine hsum.congr (Eventually.of_forall fun k => ?_)
    ext y
    rw [P.coefficientJet_leibniz le_rfl, sum_apply]
    refine Finset.sum_congr rfl (fun a ha => ?_)
    rw [smul_apply, smul_eq_mul, hf a ha]

/-- Exchange every admissible order, including intermediate orders,
once the jet and the terms at that order have been integrated. -/
theorem vertical_exchange {x : ℝ} {r : ℕ} (hr : r ≤ m)
    (hi : Integrable (P.coefficientJet x) (frequencies ι μ))
    (h : ∀ a : Option ι → ℕ, (∑ j, a j) = r → TermIntegrable P μ x a) :
    ContDiffOn ℝ m (P.form μ 0 x) E ∧
      ∀ y ∈ E, iteratedDerivWithin r (P.form μ 0 x) E y =
        ∑ a ∈ Finset.piAntidiag (Finset.univ : Finset (Option ι)) r,
          (Nat.multinomial Finset.univ a : ℂ) * P.form μ a x y := by
  let U := ∫ k, P.coefficientJet x k ∂frequencies ι μ
  have he : EqOn (P.form μ 0 x) (rep (component E m 0 U)) E := by
    intro y hy
    rw [rep_of_mem _ hy]
    unfold U
    rw [component_integral hi]
    exact integral_congr_ae (Eventually.of_forall fun k => (P.coefficientJet_zero x k ⟨y,hy⟩).symm)
  refine ⟨(contDiff_component P.pieces P.unique U).congr (fun _ hy => he hy), ?_⟩
  intro y hy
  rw [iteratedDerivWithin_congr he hy, component_derivative P.pieces P.unique U hr hy,
    rep_of_mem _ hy]
  unfold U
  rw [component_integral hi]
  simp_rw [P.coefficientJet_leibniz hr]
  have hterm (a : Option ι → ℕ) (ha : a ∈ Finset.piAntidiag Finset.univ r) :
      Integrable (fun k => (Nat.multinomial Finset.univ a : ℂ) * P.term a x k y)
        (frequencies ι μ) :=
    (eval_integrable P (h a (Finset.mem_piAntidiag.mp ha).1) ⟨y,hy⟩).const_mul _
  rw [integral_finsetSum _ hterm]
  simp_rw [integral_const_mul]
  rfl

omit [DecidableEq ι] [SigmaFinite μ] in
/-- The zero distribution gives precisely the horizontal domain. -/
theorem horizontal_domain (h : P.Domain μ 0) :
    HorizontalDomain (n := fun _ => m) μ P.lambda P.A := h

omit [SigmaFinite μ] in
theorem all_horizontal_domains (hρ : 0 ≤ ρ)
    (hA : ∀ i, IsGraph μ 1 ρ P.lambda (P.A i)) :
    HorizontalDomain (n := fun _ => m) μ P.lambda P.A ∧
    ∀ i, HorizontalDomain μ P.lambda (insertX (n := fun _ => m) P.lambda P.A i) :=
  ⟨horizontal_domain P (vertical_domain P hρ (fun i => of_full (hA i)) (by simp)),
    fun i => horizontal_domain (shifted P i) (shifted_domain P hρ hA i (by simp))⟩

/-- The horizontal rule at an arbitrary vertical derivative distribution,
including the case in which a differentiated input is only continuous. -/
theorem horizontal_term {x : ℝ} (y : E) (ha : (∑ j, a j) ≤ m)
    (h : ∀ u, TermIntegrable P μ u a)
    (hi : ∀ i, TermIntegrable (shifted P i) μ x a) :
    HasDerivAt (fun u => (P.lambda : ℂ) * P.form μ a u y)
      (∑ i, (shifted P i).form μ a x y) x := by
  have hd (i : ι) : a (some i) + 0 ≤ m := by
    rw [Nat.add_zero]
    exact (ModeLeibniz.degree_le a _).trans ha
  let B := fun (i : ι) (t : ℝ) => derivativeCLM E m (hd i) (P.A i t)
  let K := coefficient (Fintype.card ι - 1) P.α P.c P.χ (iteratedDeriv (a none) P.q) y
  have he : applied (n := fun _ => 0) B =
      fun i t => rep (component E m (a (some i)) (P.A i t)) := by
    funext i t
    simp only [applied, B, component_shift (hd i) le_rfl, Nat.add_zero]
  have hei (i : ι) : applied (insertX (n := fun _ => 0) P.lambda B i) =
      fun j t => rep (component E m (a (some j)) ((shifted P i).A j t)) := by
    funext j t
    simp only [applied,insertX,B, shifted, map_smul, component_shift (hd j) le_rfl, Nat.add_zero]
  have hv (u : ℝ) :
      Integrable (spectral K P.lambda y (applied (n := fun _ => 0) B) u) (frequencies ι μ) := by
    rw [he]
    exact eval_integrable P (h u) y
  have hv' (i : ι) :
      Integrable (spectral K P.lambda y (applied (insertX (n := fun _ => 0) P.lambda B i)) x)
        (frequencies ι μ) := by
    rw [hei]
    exact eval_integrable _ (hi i) y
  have hh := horizontal_exchange (n := fun _ => 0) B y x hv hv'
  simp_rw [he,hei] at hh
  exact hh

/-- All vertical orders of the original graph form satisfy the
multinomial identity under precisely the lower weighted hypothesis. -/
theorem vertical_graph (hρ : 0 ≤ ρ)
    (hA : ∀ i, VerticalData μ ρ P.lambda (P.A i)) (x : ℝ) {r : ℕ} (hr : r ≤ m) :
    ContDiffOn ℝ m (P.form μ 0 x) E ∧
      ∀ y ∈ E, iteratedDerivWithin r (P.form μ 0 x) E y =
        ∑ a ∈ Finset.piAntidiag (Finset.univ : Finset (Option ι)) r,
          (Nat.multinomial Finset.univ a : ℂ) * P.form μ a x y :=
  vertical_exchange P hr (P.coefficientJet_integrable x (vertical_domain P hρ hA (by simp))
    (fun _ ha => vertical_domain P hρ hA ha.le))
    (fun _ ha => P.term_integrable x (ha.trans_le hr) (vertical_domain P hρ hA (ha.trans_le hr)))

/-- The mixed terms in (nl:tame)(a,c), including x derivatives of
the zeroth and highest vertical derivatives. No loss of radius occurs. -/
theorem mixed (hρ : 0 ≤ ρ)
    (hA : ∀ i, IsGraph μ 1 ρ P.lambda (P.A i)) (x : ℝ) (y : E)
    {r : ℕ} (hr : r ≤ m) :
    HasDerivAt (fun u => (P.lambda : ℂ) * iteratedDerivWithin r (P.form μ 0 u) E y)
      (∑ a ∈ Finset.piAntidiag (Finset.univ : Finset (Option ι)) r,
          (Nat.multinomial Finset.univ a : ℂ) * ∑ i, (shifted P i).form μ a x y) x := by
  have hv := fun i => of_full (hA i)
  have he := fun u => (vertical_graph P hρ hv u hr).2 y y.property
  simp_rw [he, Finset.mul_sum _ _ (P.lambda : ℂ)]
  refine HasDerivAt.fun_sum (fun a ha => ?_)
  have h := (Finset.mem_piAntidiag.mp ha).1.trans_le hr
  have hd := horizontal_term P (μ := μ) (x := x) y h
    (fun u => P.term_integrable u h (vertical_domain P hρ hv h))
    (fun i => (shifted P i).term_integrable x h (shifted_domain P hρ hA i h))
  simpa only [mul_left_comm (P.lambda : ℂ)] using
    hd.const_mul (Nat.multinomial Finset.univ a : ℂ)

end Gsqg.GraphSlots

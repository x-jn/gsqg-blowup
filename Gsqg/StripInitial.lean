module

public import Gsqg.StripLinearLow
public import Gsqg.GraphNegative

@[expose] public section

/-!
# Initial trace of the strip selector (st:lin)

The first graph estimate uses a power of Q on the active frequency band.
Below the lower cutoff and above 7/2 the actual selected trace is zero.
In particular the exponent is fixed before the two weight exponents.
-/

noncomputable section
open MeasureTheory Set
open Gsqg.Weighted (Front both)
open Gsqg.GraphEnergy (iota)
open Gsqg.VerticalJet (Jet)
open Gsqg.CriticalBand (Thin)
open Gsqg.EvolutionPhysical (Slab)
open Gsqg.EvolutionSelected (degree cutoff)
open Gsqg.EvolutionFrozen (scaleQ)
open Gsqg.GraphContinuity (selector)
open Gsqg.StripLinearLow (Ready endpoint datum)
open scoped Gsqg.GraphFront

namespace Gsqg.StripInitial

variable {F : Front} {a T Q CΛ k l α μ Z C A c₀ L : ℝ} {n₆ : ℕ}
  {ha : 0 < α} {h1 : α < 1} {hf : Thin α F}
  {lam B : ℝ → ℝ} {x : Jet (both F) 1} {N : ℝ → Jet (both F) 1}

def exponent (α CΛ : ℝ) : ℕ := (EvolutionGrowth.exponent (degree α CΛ) + 3) * 24

/-- Apply the Λ1 argument of GraphEndpoint.of_Lambda1 in the box
already used by the strip selector. The terminal graph is identified by
uniqueness before the estimate is applied to the source. -/
theorem on_band (hc : GraphEndpoint.Control ha h1 F 1 Q)
    (w : Slab a T Q CΛ l lam B) (hk : 0 < k)
    (hq : EvolutionGrowth.threshold α ≤ Q) (hl : l⁻¹ ≤ Q)
    (hlo : Q ^ (-cutoff α CΛ) ≤ k) (hhi : k ≤ 7/2)
    (hμ : 0 ≤ μ) (hx : datum ha h1 hf w hk μ x) (hN : IntervalIntegrable N volume a 0) :
    let f := selector ha h1 (w.coeff hk) hN w.join x (endpoint ha h1 hf w hk μ) k
    ‖f a‖ ≤ Q ^ exponent α CΛ * ‖iota F 1 (f a)‖ := by
  let P := w.coeff hk
  have hreg : EvolutionGrowth.Regime α Q a 0 (degree α CΛ) P.κ P.B :=
    EvolutionGrowth.Regime.of_Lambda1 (CΛ := CΛ) (C₁ := cutoff α CΛ)
      (lam := lam) (B := B) w.start_neg hq w.frequency hl w.final.symm.le hlo hhi
      w.nonnegative w.lip.choose_spec w.lipB.choose_spec w.anti w.antiB w.derivative
  have hκ : l*k = P.κ 0 := by change l*k = lam 0*k; rw [w.final]
  have ht := GraphEndpoint.physical_tests (c := P) (k := k) (le := lam (-T))
    hf ha h1 w.join (Q^(-cutoff α CΛ)) hμ w.frequency.le hκ rfl
  obtain ⟨y,_,hu,hb,_⟩ := GraphEndpoint.ev_graph_ii (c := P) hreg hc w.join ht
  have he : x = y := hu x hx
  subst x
  exact hb N hN

/-- No inverse frequency bound is used to obtain the zero initial value. -/
theorem outside (ha : 0 < α) (h1 : α < 1) (hf : Thin α F)
    (w : Slab a T Q CΛ l lam B) (hk : 0 < k)
    (ho : k < Q ^ (-cutoff α CΛ) ∨ 7/2 < k)
    (hN : IntervalIntegrable N volume a 0) (x : Jet (both F) 1) (μ : ℝ) :
    selector ha h1 (w.coeff hk) hN w.join x (endpoint ha h1 hf w hk μ) k a = 0 := by
  apply GraphEndpoint.selector_zero
  exact ite_eq_left (ho.imp_right Or.inl)

theorem positive (hc : GraphEndpoint.Control ha h1 F 1 Q)
    (w : Slab a T Q CΛ l lam B) (hk : 0 < k)
    (hq : EvolutionGrowth.threshold α ≤ Q) (hl : l⁻¹ ≤ Q)
    (hμ : 0 ≤ μ) (hx : datum ha h1 hf w hk μ x) (hN : IntervalIntegrable N volume a 0) :
    let f := selector ha h1 (w.coeff hk) hN w.join x (endpoint ha h1 hf w hk μ) k
    ‖f a‖ ≤ Q ^ exponent α CΛ * ‖iota F 1 (f a)‖ := by
  by_cases ho : k < Q ^ (-cutoff α CΛ) ∨ 7/2 < k
  · dsimp only
    rw [outside ha h1 hf w hk ho hN]
    simp
  · obtain ⟨hlo,hhi⟩ := not_or.mp ho
    exact on_band hc w hk hq hl (le_of_not_gt hlo) (le_of_not_gt hhi) hμ hx hN

theorem initial (s : Ready ha h1 hf Z C A c₀ L l n₆)
    (w : Slab a T (scaleQ L) CΛ l lam B) (hk : 0 < k)
    (hx : datum ha h1 hf w hk ((L^40)⁻¹) x) (hN : IntervalIntegrable N volume a 0) :
    let f := selector ha h1 (w.coeff hk) hN w.join x (endpoint ha h1 hf w hk ((L^40)⁻¹)) k
    ‖f a‖ ≤ scaleQ L ^ exponent α CΛ * ‖iota F 1 (f a)‖ :=
  positive s.control w hk s.growth s.inverse
    (inv_nonneg.mpr (pow_nonneg s.scale.le _)) hx hN

theorem solution (s : Ready ha h1 hf Z C A c₀ L l n₆)
    (w : Slab a T (scaleQ L) CΛ l lam B) (hk : 0 < k)
    (hx : datum ha h1 hf w hk ((L^40)⁻¹) x) (hN : IntervalIntegrable N volume a 0) :
    let f := selector ha h1 (w.coeff hk) hN w.join x (endpoint ha h1 hf w hk ((L^40)⁻¹)) k
    GraphFront.Solution F 1 ha h1 (fun t => lam t*k) B N a 0 a (f a) f ∧
    ‖f a‖ ≤ scaleQ L ^ exponent α CΛ * ‖iota F 1 (f a)‖ := by
  intro f
  refine ⟨?_,initial s w hk hx hN⟩
  let D := endpoint ha h1 hf w hk ((L^40)⁻¹)
  let y := GraphContinuity.branchTrace ha h1 (w.coeff hk) N w.join x (D.branch k)
  have hs : GraphFront.Solution F 1 ha h1 (fun t => lam t*k) B N a 0 a y f :=
    GraphContinuity.solve_graph ha h1 (w.coeff hk) hN (left_mem_Icc.mpr w.start_neg.le) y
  exact hs.2.1.symm ▸ hs


theorem weighted (s : Ready ha h1 hf Z C A c₀ L l n₆)
    (w : Slab a T (scaleQ L) CΛ l lam B) (hk : 0 < k)
    (hx : datum ha h1 hf w hk ((L^40)⁻¹) x) (hN : IntervalIntegrable N volume a 0) :
    let f := selector ha h1 (w.coeff hk) hN w.join x (endpoint ha h1 hf w hk ((L^40)⁻¹)) k
    ‖f a‖ ≤ scaleQ L ^ exponent α CΛ * GraphBounds.weightedNorm (GraphFront.phi F) (f a) := by
  intro f
  have hq : 0 ≤ scaleQ L := (Real.exp_pos _).le
  exact (initial s w hk hx hN).trans
    (mul_le_mul_of_nonneg_left (GraphDuhamel.iota_le_weighted (f a)) (pow_nonneg hq _))

open GraphNegative (jet jet_norm iota_jet pair_norm)

def conjugate (N : ℝ → Jet (both F) 1) (t : ℝ) := jet (both F) 1 (N t)

theorem conj_integrable (hN : IntervalIntegrable N volume a 0) :
    IntervalIntegrable (conjugate N) volume a 0 :=
  ⟨(jet (both F) 1).integrable_comp hN.1,(jet (both F) 1).integrable_comp hN.2⟩

/-- Reverse the sign of the graph generator using the conjugated source.
Taking the trace costs exactly the same power as on the positive axis. -/
theorem negative (s : Ready ha h1 hf Z C A c₀ L l n₆)
    (w : Slab a T (scaleQ L) CΛ l lam B) (hk : k < 0)
    (hx : datum ha h1 hf w (neg_pos.mpr hk) ((L^40)⁻¹) x)
    (hN : IntervalIntegrable N volume a 0) :
    let p := neg_pos.mpr hk
    let u := selector ha h1 (w.coeff p) (conj_integrable hN) w.join x
      (endpoint ha h1 hf w p ((L^40)⁻¹)) (-k)
    let f := conjugate u
    GraphExistence.Solves
      (fun t => -GraphFront.graphOperator F ha h1 1 (lam t*(-k)) (B t))
      (fun t => (-Complex.I * ((lam t*(-k):ℝ):ℂ)) • N t) a 0 a (f a) f ∧
    ‖f a‖ ≤ scaleQ L ^ exponent α CΛ * ‖iota F 1 (f a)‖ := by
  intro p u f
  obtain ⟨hu,hb⟩ := solution s w p hx (conj_integrable hN)
  constructor
  · have hg := (GraphNegative.graph_iff (w.coeff p) ha h1 (conjugate N) a (u a) u).mp hu
    simp only [conjugate, GraphNegative.jet_involutive _ _ _] at hg
    exact hg
  · change ‖jet (both F) 1 (u a)‖ ≤ _ * ‖iota F 1 (jet (both F) 1 (u a))‖
    rw [jet_norm, iota_jet, pair_norm]
    exact hb

/-- The sign convention in §4.1 and the imposed zero *output* at the
integer atom. The selector on each open half-line has a canonical datum. -/
def Selected (ha : 0 < α) (h1 : α < 1) (hf : Thin α F)
    (w : Slab a T Q CΛ l lam B) (μ k : ℝ) (hN : IntervalIntegrable N volume a 0)
    (f : ℝ → Jet (both F) 1) : Prop :=
  if hk : 0 < k then
    ∃ x, datum ha h1 hf w hk μ x ∧
      f = selector ha h1 (w.coeff hk) hN w.join x (endpoint ha h1 hf w hk μ) k
  else if hk : k < 0 then
    let p := neg_pos.mpr hk
    ∃ x, datum ha h1 hf w p μ x ∧ f = conjugate
      (selector ha h1 (w.coeff p) (conj_integrable hN) w.join x (endpoint ha h1 hf w p μ) (-k))
  else f = 0

set_option maxHeartbeats 600000 in
/-- All frequencies, including zero. The left trace is that of the
unique selector for the given source, and the exponent is common. -/
theorem all_frequencies (s : Ready ha h1 hf Z C A c₀ L l n₆)
    (w : Slab a T (scaleQ L) CΛ l lam B) (hN : IntervalIntegrable N volume a 0)
    (k : ℝ) :
    (∃! f, Selected ha h1 hf w ((L^40)⁻¹) k hN f) ∧
    ∀ f, Selected ha h1 hf w ((L^40)⁻¹) k hN f →
      ‖f a‖ ≤ scaleQ L ^ exponent α CΛ * ‖iota F 1 (f a)‖ := by
  have hm := inv_nonneg.mpr (pow_nonneg s.scale.le 40)
  rcases lt_trichotomy 0 k with hk|hk|hk
  · simp only [Selected,dite_eq_left hk]
    obtain ⟨x,hx,hu⟩ := StripLinearLow.unique_datum s.control hf w hk hm
    constructor
    · refine ⟨_,⟨x,hx,rfl⟩,?_⟩
      rintro f ⟨y,hy,rfl⟩
      rw [hu y hy]
    · rintro f ⟨y,hy,rfl⟩
      exact initial s w hk hy hN
  · subst k
    simp only [Selected,dite_eq_right (lt_irrefl (0:ℝ))]
    refine ⟨⟨0,rfl,fun _ he => he⟩,?_⟩
    rintro _ rfl
    rw [Pi.zero_apply, map_zero, norm_zero, norm_zero, mul_zero]
  · simp only [Selected,dite_eq_right hk.not_gt,dite_eq_left hk]
    obtain ⟨x,hx,hu⟩ := StripLinearLow.unique_datum s.control hf w (neg_pos.mpr hk) hm
    constructor
    · refine ⟨_,⟨x,hx,rfl⟩,?_⟩
      rintro f ⟨y,hy,rfl⟩
      rw [hu y hy]
    · rintro f ⟨y,hy,rfl⟩
      exact (negative s w hk hy hN).2

end Gsqg.StripInitial

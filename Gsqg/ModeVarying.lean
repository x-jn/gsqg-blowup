module

public import Gsqg.GraphSlots
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

/-!
# Vertical differentiation with unequal orders of regularity

In (nl:leibf) the domain is tested afresh for each differentiated term.
Even a slot carrying the entire derivative of order m may be weighted
when its coefficient has one further vertical derivative. No other
input then needs this extra derivative.
-/

open Set MeasureTheory
noncomputable section
namespace Gsqg.ModeVarying
open VerticalJet ModeIntegral GraphSlots Multilinear

variable {E : Set ℝ} [CompactSpace E] {m : ℕ}

/-- The zeroth coordinate determines the entire jet. In particular,
measurability of a higher-order representative is automatic when its
zeroth coordinate agrees with a measurable differentiated input. -/
theorem measurable_lift (hp : LocalPieces E) (hu : UniqueDiffOn ℝ E)
    {B : ℝ → Jet E m} (h : StronglyMeasurable (fun k => component E m 0 (B k))) :
    StronglyMeasurable B := by
  let : MeasurableSpace (Jet E m) := borel _
  let : BorelSpace (Jet E m) := ⟨rfl⟩
  have hinj : Function.Injective (component E m 0) := by
    rw [component_eq E m (Nat.zero_le m)]
    exact coord_zero_injective E m hp hu
  have he := (component E m 0).continuous.measurableEmbedding hinj
  exact (he.measurable_comp_iff.mp h.measurable).stronglyMeasurable

variable {ι : Type*} [Fintype ι] {μ : Measure ℝ} (P : Family ι E m)
  {a : Option ι → ℕ}

/-- The actual domain for a single differentiated term. The array B
represents the differentiated inputs themselves. The two free inputs
can be represented at order zero, while the remaining inputs must have
a first derivative. The orders and the free indices may vary by term. -/
def Domain (μ : Measure ℝ) (a : Option ι → ℕ) : Prop :=
  ∃ (s : Finset ι) (n : ι → ℕ) (B : ∀ i, ℝ → Jet E (n i)),
    s.card + 2 = Fintype.card ι ∧
    (∀ i k, component E (n i) 0 (B i k) = component E m (a (some i)) (P.A i k)) ∧
    (∀ i ∈ s, 0 < n i) ∧
    (∀ i ∉ s, Integrable (fun k => ‖component E (n i) 0 (B i k)‖) μ) ∧
    (∀ i ∈ s, Integrable (fun k => (1+P.lambda*|k|) *
      (‖component E (n i) 0 (B i k)‖ + ‖component E (n i) 1 (B i k)‖)) μ)

/-- Bounds in terms of the original, untruncated input arrays. -/
def Bounds (μ : Measure ℝ) {N : ι → ℕ} (A : ∀ i, ℝ → Jet E (N i))
    (a : Option ι → ℕ) : Prop :=
  ∃ s : Finset ι, s.card + 2 = Fintype.card ι ∧
    (∀ i ∈ s, a (some i) < N i) ∧
    (∀ i ∉ s, Integrable (fun k => ‖component E (N i) (a (some i)) (A i k)‖) μ) ∧
    (∀ i ∈ s, Integrable (fun k => (1+P.lambda*|k|) *
      (‖component E (N i) (a (some i)) (A i k)‖ +
       ‖component E (N i) (a (some i)+1) (A i k)‖)) μ)

/-- Restricting an array of order Nᵢ to its first m+1 entries. -/
def lower {n : ℕ} (h : m ≤ n) : Jet E n →L[ℂ] Jet E m :=
  derivativeCLM E n (show 0 + m ≤ n by simpa using h)

theorem lower_component {n j : ℕ} (h : m ≤ n) (hj : j ≤ m) (u : Jet E n) :
    component E m j (lower h u) = component E n j u := by
  simp only [lower, component_shift _ hj, zero_add]

/-- If two input arrays agree in order zero, truncation identifies all
common coordinates, including at the endpoints of both intervals. -/
theorem lower_eq {n : ℕ} (h : m ≤ n) (hp : LocalPieces E) (hu : UniqueDiffOn ℝ E)
    {u : Jet E n} {v : Jet E m} (he : component E n 0 u = component E m 0 v) :
    lower h u = v := by
  have h₀ := (lower_component h (Nat.zero_le m) u).trans he
  rw [component_eq E m (Nat.zero_le m)] at h₀
  exact coord_zero_injective E m hp hu h₀

/-- Check the domain after taking the indicated derivatives from
untruncated arrays. Only the slots selected for the weighted norm
must have one coordinate left over. -/
theorem of_orders {N : ι → ℕ} {A : ∀ i, ℝ → Jet E (N i)}
    (ho : ∀ i, m ≤ N i)
    (he : ∀ i k, component E (N i) 0 (A i k) = component E m 0 (P.A i k))
    (ha : (∑ j, a j) ≤ m) (h : Bounds P μ A a) : Domain P μ a := by
  obtain ⟨s,hs,hd,hf,hw⟩ := h
  let n := fun i => N i - a (some i)
  have hm (i : ι) : a (some i) ≤ m := (ModeLeibniz.degree_le a _).trans ha
  have hl (i : ι) : a (some i) + n i ≤ N i :=
    (Nat.add_sub_of_le ((hm i).trans (ho i))).le
  let B := fun i k => derivativeCLM E (N i) (hl i) (A i k)
  have hz (i : ι) (k : ℝ) :
      component E (n i) 0 (B i k) = component E (N i) (a (some i)) (A i k) := by
    simpa only [Nat.add_zero] using component_shift (hl i) (Nat.zero_le (n i)) (A i k)
  have hn (i : ι) (hi : i ∈ s) : 0 < n i := Nat.sub_pos_of_lt (hd i hi)
  refine ⟨s,n,B,hs,?_,hn,?_,?_⟩
  · intro i k
    rw [hz, ← lower_component (ho i) (hm i), lower_eq (ho i) P.pieces P.unique (he i k)]
  · intro i hi
    simp_rw [hz]
    exact hf i hi
  · intro i hi
    have h₁ (k : ℝ) :
        component E (n i) 1 (B i k) = component E (N i) (a (some i)+1) (A i k) :=
      component_shift (hl i) (hn i hi) _
    simp_rw [hz, h₁]
    exact hw i hi

/-- For common orders this recovers the original scope of admissible
terms without imposing any bound on intermediate derivatives. -/
theorem of_common (ha : (∑ j, a j) ≤ m) (h : P.Domain μ a) : Domain P μ a :=
  of_orders P (N := fun _ => m) (A := P.A) (fun _ => le_rfl) (fun _ _ => rfl) ha h

variable [SigmaFinite μ]

/-- The integrable representative agrees with the actual coefficient
at every frequency tuple, including the tuples of integer atoms. -/
theorem term_integrable (x : ℝ) (ha : (∑ j, a j) ≤ m) (h : Domain P μ a) :
    TermIntegrable P μ x a := by
  classical
  obtain ⟨s,n,B,hs,he,hd,hf,hw⟩ := h
  have hm (i : ι) : StronglyMeasurable (B i) := by
    apply measurable_lift P.pieces P.unique
    simp_rw [he]
    exact (component E m (a (some i))).continuous.comp_stronglyMeasurable (P.measurable i)
  have hg : KernelFubini.Geometry E (ModeLeibniz.plus P.ε) (ModeLeibniz.minus P.ε) :=
    KernelFubini.geometry_intervals P.small P.upper rfl rfl P.shape
  have : Nonempty E := ⟨⟨1,P.shape.ge (Or.inl ⟨by linarith [P.small],by linarith [P.small]⟩)⟩⟩
  have hr := (ModeLeibniz.degree_le a none).trans ha
  have hi := KernelFubini.term_integrable B (fun _ => 0) x hg hs hd P.scale hm hf hw
    P.alpha_pos P.alpha_lt P.nonneg P.cutoff P.cutoff_bound
    (P.regular.continuous_iteratedDeriv _ (Nat.cast_le.mpr hr))
    (fun _ ht => P.support_iterated hr ht)
  simp_rw [he] at hi
  exact hi

variable [DecidableEq ι]

/-- The two endpoint estimates imply strong measurability and absolute
integrability in Cᵐ(E), even when the extra derivatives used to estimate
the endpoints belong to different inputs. -/
theorem jet (x : ℝ) (h₀ : Domain P μ 0)
    (hm : ∀ a : Option ι → ℕ, (∑ j, a j) = m → Domain P μ a) :
    Integrable (P.coefficientJet x) (frequencies ι μ) :=
  jet_integrable P (term_integrable P x (by simp) h₀)
    (fun a ha => term_integrable P x ha.le (hm a ha))

/-- Vertical identity (nl:leibf) assuming just the domain conditions
on the original term and each term of the derivative. -/
theorem vertical (x : ℝ) (h₀ : Domain P μ 0)
    (hm : ∀ a : Option ι → ℕ, (∑ j, a j) = m → Domain P μ a) :
    ContDiffOn ℝ m (P.form μ 0 x) E ∧
      ∀ y ∈ E, iteratedDerivWithin m (P.form μ 0 x) E y =
        ∑ a ∈ Finset.piAntidiag (Finset.univ : Finset (Option ι)) m,
          (Nat.multinomial Finset.univ a : ℂ) * P.form μ a x y :=
  vertical_exchange P le_rfl (jet P x h₀ hm)
    (fun a ha => term_integrable P x ha.le (hm a ha))

/-- Direct application to original inputs of orders Nᵢ ≥ m. The only
compatibility requirement is equality of the undifferentiated functions.
In particular a slot with aᵢ = m < Nᵢ can carry the weight. -/
theorem vertical_of_orders {N : ι → ℕ} {A : ∀ i, ℝ → Jet E (N i)}
    (ho : ∀ i, m ≤ N i)
    (he : ∀ i k, component E (N i) 0 (A i k) = component E m 0 (P.A i k))
    (x : ℝ) (h₀ : Bounds P μ A 0)
    (hm : ∀ a : Option ι → ℕ, (∑ j, a j) = m → Bounds P μ A a) :
    ContDiffOn ℝ m (P.form μ 0 x) E ∧
      ∀ y ∈ E, iteratedDerivWithin m (P.form μ 0 x) E y =
        ∑ a ∈ Finset.piAntidiag (Finset.univ : Finset (Option ι)) m,
          (Nat.multinomial Finset.univ a : ℂ) * P.form μ a x y :=
  vertical P x (of_orders P ho he (by simp) h₀)
    (fun a ha => of_orders P ho he ha.le (hm a ha))

/-- The horizontal formula can also be applied to an individual
vertical summand using a fresh domain test after every insertion. -/
theorem horizontal (x : ℝ) (y : E) (ha : (∑ j, a j) ≤ m)
    (h : Domain P μ a) (hi : ∀ i, Domain (shifted P i) μ a) :
    HasDerivAt (fun u => (P.lambda : ℂ) * P.form μ a u y)
      (∑ i, (shifted P i).form μ a x y) x :=
  horizontal_term P y ha (fun u => term_integrable P u ha h)
    (fun i => term_integrable _ x ha (hi i))

/-- Differentiating first vertically and then horizontally requires
bounds only for the original term, the terms of the top derivative
and the horizontal insertions in those terms. -/
theorem mixed (x : ℝ) (y : E) (h₀ : Domain P μ 0)
    (hm : ∀ a : Option ι → ℕ, (∑ j, a j) = m → Domain P μ a)
    (hi : ∀ a : Option ι → ℕ, (∑ j, a j) = m → ∀ i, Domain (shifted P i) μ a) :
    HasDerivAt (fun u => (P.lambda : ℂ) * iteratedDerivWithin m (P.form μ 0 u) E y)
      (∑ a ∈ Finset.piAntidiag (Finset.univ : Finset (Option ι)) m,
          (Nat.multinomial Finset.univ a : ℂ) * ∑ i, (shifted P i).form μ a x y) x := by
  have he := fun u => (vertical P u h₀ hm).2 y y.property
  simp_rw [he, Finset.mul_sum _ _ (P.lambda : ℂ)]
  refine HasDerivAt.fun_sum (fun a ha => ?_)
  have h := (Finset.mem_piAntidiag.mp ha).1
  have hd := horizontal P x y h.le (hm a h) (hi a h)
  simpa only [mul_left_comm (P.lambda : ℂ)] using
    hd.const_mul (Nat.multinomial Finset.univ a : ℂ)

end Gsqg.ModeVarying

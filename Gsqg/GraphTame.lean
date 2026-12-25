module

public import Gsqg.ModeCount
public import Gsqg.GraphDerivative

@[expose] public section

/-!
# Tame estimates on actual Fourier coefficients

Section 3, Lemma 3.8. Apply the free-pair estimates to the same density
for each differentiated summand. Sum the estimates with the exact
multinomial coefficients and recover the sum norm on vertical jets.
-/

noncomputable section
open MeasureTheory Filter Set Finset
open scoped ENNReal
namespace Gsqg.GraphTame

open ModeIntegral ModeCount GraphFrequency GraphSlots GraphInputs VerticalJet
open AnalyticGraph (IsGraph dX norm_dX)

variable {n m : ℕ} {E : Set ℝ} [CompactSpace E] {μ : Measure ℝ}
    {a : Index (Fin n)} {s : Finset (Fin n)} {ρ : ℝ}
    {D : Index (Fin n) → ℝ → C(E,ℂ)} {U : Fin n → Index (Fin n) → ℝ → C(E,ℂ)}
    {Q : ℕ → ℝ} {G : ℝ → Jet E m}

section Terms

variable (P : Family (Fin n) E m)

/-- Cost of the r-th derivative of the fixed coefficient. Only the
zeroth cost occurs in the leading terms of (b) and (c). -/
def constant (Q : ℕ → ℝ) (r : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (P.c * Q r * 8^n *
    ∫ z, Multilinear.majorant P.α z ∂Multilinear.strip)

theorem plain_fits (hρ : 0 ≤ ρ)
    (hA : ∀ i, VerticalData μ ρ P.lambda (P.A i)) (hs : Selected m a none s) :
    Fits P μ a s := by
  refine ⟨hs.1,hs.positive P.order,fun i _ =>
    ((graph_component (hA i).unweighted _).integrable hρ).norm,fun i hi => ?_⟩
  have := hs.2 i hi
  have h₀ := weighted_norm ((hA i).weighted (a (some i)) (by omega)) hρ P.scale
  have h₁ := weighted_norm ((hA i).weighted (a (some i)+1) (by omega)) hρ P.scale
  simp only [mul_add]
  exact h₀.add h₁

theorem shifted_fits (hρ : 0 ≤ ρ)
    (hA : ∀ i, IsGraph μ 1 ρ P.lambda (P.A i)) {i : Fin n}
    (hs : Selected m a (some i) s) : Fits (shifted P i) μ a s := by
  refine ⟨hs.1,hs.positive P.order,fun k _ => ?_,fun k hk => ?_⟩
  · by_cases hk : k = i
    · subst k
      rw [shifted_self]
      exact ((graph_component ((hA i).dx P.scale).1 _).integrable hρ).norm
    · rw [shifted_ne P hk]
      exact ((graph_component (hA k) _).integrable hρ).norm
  · have hki : k ≠ i := fun h => hs.free k hk (by rw [h])
    rw [shifted_ne P hki]
    exact weighted_component (hA k) hρ P.scale _

/-- Individual norm appearing on the left of the summation bounds. -/
def term (D : Index (Fin n) → ℝ → C(E,ℂ))
    (U : Fin n → Index (Fin n) → ℝ → C(E,ℂ))
    (a : Index (Fin n)) (u : Option (Fin n)) (k : ℝ) : ℝ≥0∞ :=
  match u with
  | none => ‖D a k‖ₑ
  | some i => ‖U i a k‖ₑ

variable [SigmaFinite μ]

theorem plain_entry (hm : StripMeasure μ) (hρ : 0 ≤ ρ)
    (hA : ∀ i, VerticalData μ ρ P.lambda (P.A i))
    (hQ : ∀ r ≤ m, ∀ t, ‖iteratedDeriv r P.q t‖ ≤ Q r)
    (ha : a ∈ through (Fin n) m) (h : Density P μ a (D a)) :
    Entry μ P.A P.lambda (constant P Q) a none (fun k => ‖D a k‖ₑ) := by
  obtain ⟨s,hs⟩ := exists_selected P.card ha none
  have hd := mem_through.mp ha
  have hb := all_bounds P hm hd h (plain_fits P hρ hA hs)
    (hQ _ ((ModeLeibniz.degree_le a none).trans hd))
  simpa only [ofReal_norm] using! of_estimates (A := P.A) (l := P.lambda) (Q := Q) hs hb

theorem all_entries (hm : StripMeasure μ) (hρ : 0 ≤ ρ)
    (hA : ∀ i, IsGraph μ 1 ρ P.lambda (P.A i))
    (hQ : ∀ r ≤ m, ∀ t, ‖iteratedDeriv r P.q t‖ ≤ Q r)
    (h : Densities P μ D U) (a : Index (Fin n)) (ha : a ∈ through (Fin n) m)
    (u : Option (Fin n)) :
    Entry μ P.A P.lambda (constant P Q) a u (term D U a u) := by
  have hd := mem_through.mp ha
  cases u with
  | none => exact plain_entry P hm hρ (fun i => of_full (hA i)) hQ ha (h.plain a hd)
  | some i =>
    obtain ⟨s,hs⟩ := exists_selected P.card ha (some i)
    have hb := all_bounds (shifted P i) hm hd (h.horizontal i a hd) (shifted_fits P hρ hA hs)
      (hQ _ ((ModeLeibniz.degree_le a none).trans hd))
    simpa only [ofReal_norm] using! of_estimates (A := P.A) (l := P.lambda) (Q := Q) hs hb

end Terms
section Norms

theorem term_vertical (D : Index (Fin n) → ℝ → C(E,ℂ)) (r : ℕ) (k : ℝ) :
    ‖vertical r D k‖ₑ ≤ ∑ a ∈ degree (Fin n) r,
      (multiplicity a : ℝ≥0∞) * ‖D a k‖ₑ := by
  refine (eNorm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro a _
  rw [eNorm_smul, ← ofReal_norm (Nat.multinomial _ _ : ℂ), Complex.norm_natCast,
    ENNReal.ofReal_natCast]
  exact le_rfl

theorem term_total (U : Fin n → Index (Fin n) → ℝ → C(E,ℂ)) (a : Index (Fin n)) (k : ℝ) :
    ‖total U a k‖ₑ ≤ ∑ i, ‖U i a k‖ₑ := by
  simpa only [total,linearCombination,one_smul] using
    (eNorm_sum_le univ (fun i => U i a k))

theorem term_mixed (D : Index (Fin n) → ℝ → C(E,ℂ))
    (U : Fin n → Index (Fin n) → ℝ → C(E,ℂ)) (r : ℕ) (k : ℝ) :
    ‖vertical r D k‖ₑ + ‖vertical r (total U) k‖ₑ ≤
    ∑ a ∈ degree (Fin n) r, ∑ u, (multiplicity a : ℝ≥0∞) * term D U a u k := by
  refine (add_le_add (term_vertical D r k) (term_vertical (total U) r k)).trans ?_
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  rw [Fintype.sum_option,← Finset.mul_sum]
  exact add_le_add le_rfl (mul_le_mul_right (term_total U a k) _)

theorem norm_range (u : Jet E m) :
    ‖u‖ = ∑ r ∈ range (m+1), ‖component E m r u‖ := by
  rw [norm_eq_sum, ← Fin.sum_univ_eq_sum_range]
  simp only [component_val]

theorem eNorm_range (u : Jet E m) :
    ‖u‖ₑ = ∑ r ∈ range (m+1), ‖component E m r u‖ₑ := by
  rw [← ofReal_norm,norm_range,ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
  simp only [ofReal_norm]

theorem ell_eq (A : Fin n → ℝ → Jet E m) {l : ℝ} (hl : 0 ≤ l) (i : Fin n) (k : ℝ) :
    ENNReal.ofReal (ell A l i m k) = ‖A i k‖ₑ * (1 + Wiener.horizontal l k) := by
  unfold ell value Wiener.horizontal
  rw [← norm_range, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity)
    (by positivity), ENNReal.ofReal_one,ofReal_norm,mul_comm]

theorem eNorm_split {l : ℝ} (hl : 0 ≤ l) (G : ℝ → Jet E m) (k : ℝ) :
    ‖G k‖ₑ * (1 + Wiener.horizontal l k) = ‖G k‖ₑ + ‖dX l G k‖ₑ := by
  rw [mul_add,mul_one,← ofReal_norm (dX l G k),norm_dX hl,ENNReal.ofReal_mul
    (by positivity),ofReal_norm,mul_comm ‖G k‖ₑ]
  rfl

/-- Read the horizontal contribution from the differentiated output.
The identities are required only almost everywhere in frequency. -/
theorem sum_norm {l : ℝ} (hl : 0 ≤ l)
    (hG : ∀ r ≤ m, (fun k => component E m r (G k)) =ᵐ[μ] vertical r D)
    (hX : ∀ r ≤ m, (fun k => component E m r (dX l G k)) =ᵐ[μ] vertical r (total U)) :
    ∀ᵐ k ∂μ, ‖G k‖ₑ * (1 + Wiener.horizontal l k) ≤
      ∑ a ∈ through (Fin n) m, ∑ u, (multiplicity a : ℝ≥0∞) * term D U a u k := by
  have hh : ∀ᵐ k ∂μ, ∀ r ∈ range (m+1),
      component E m r (G k) = vertical r D k ∧
      component E m r (dX l G k) = vertical r (total U) k := by
    apply (eventually_all_finset _).mpr
    intro r hr
    have h := Nat.le_of_lt_succ (mem_range.mp hr)
    exact (hG r h).and (hX r h)
  filter_upwards [hh] with k hk
  rw [eNorm_split hl,eNorm_range,eNorm_range,← Finset.sum_add_distrib,sum_through]
  apply Finset.sum_le_sum
  intro r hr
  rw [(hk r hr).1,(hk r hr).2]
  exact term_mixed D U r k

end Norms
section Tame

variable [SigmaFinite μ]

/-- Lemma 3.8(a) on a Fourier jet of the actual output. -/
theorem tame_a (P : Family (Fin n) E 1) (hm : StripMeasure μ) (hρ : 0 ≤ ρ)
    (hA : ∀ i, IsGraph μ 1 ρ P.lambda (P.A i))
    (hQ : ∀ r ≤ 1, ∀ t, ‖iteratedDeriv r P.q t‖ ≤ Q r)
    (hD : Densities P μ D U) {G : ℝ → Jet E 1}
    (hG : ∀ r ≤ 1, (fun k => component E 1 r (G k)) =ᵐ[μ] vertical r D)
    (hX : ∀ r ≤ 1, (fun k => component E 1 r (dX P.lambda G k)) =ᵐ[μ]
      vertical r (total U)) :
    ∀ᵐ k ∂μ, ‖G k‖ₑ * (1 + Wiener.horizontal P.lambda k) ≤
      (↑(3*n^2 : ℕ) : ℝ≥0∞) * (lowerConstant (constant P Q) 1 *
        Push.star μ (fun i t => ‖P.A i t‖ₑ * (1 + Wiener.horizontal P.lambda t)) k) := by
  have hn : 2 ≤ n := by simpa using P.card
  have hw := wiener_a hm.frequency P.scale hn (all_entries P hm hρ hA hQ hD)
  simp only [ModeCount.product,ell_eq P.A P.scale] at hw
  filter_upwards [sum_norm P.scale hG hX, hw] with k hk hk'
  exact hk.trans hk'

/-- Lemma 3.8(b) requires only the vertical array, with the horizontal
weight on the truncated input. -/
theorem tame_b (P : Family (Fin n) E m) (hm : StripMeasure μ) (hρ : 0 ≤ ρ)
    (hA : ∀ i, VerticalData μ ρ P.lambda (P.A i))
    (hQ : ∀ r ≤ m, ∀ t, ‖iteratedDeriv r P.q t‖ ≤ Q r)
    (h : ∀ a ∈ degree (Fin n) m, Density P μ a (D a)) :
    ∀ᵐ k ∂μ, ‖vertical m D k‖ₑ ≤
      constant P Q 0 * (∑ i, verticalTop μ P.A P.lambda i k) +
      (↑((m+1)^m) : ℝ≥0∞) * (lowerConstant (constant P Q) m *
        ∑ S ∈ supports (Fin n) m, ModeCount.product μ P.A P.lambda (lowOrder m S) k) := by
  have hw := wiener_b hm.frequency P.scale P.order (T := fun a k => ‖D a k‖ₑ)
    (fun a ha => plain_entry P hm hρ hA hQ (mem_through.mpr (mem_degree.mp ha).le) (h a ha))
  filter_upwards [hw] with k hk
  exact (term_vertical D m k).trans hk

/-- Lemma 3.8(c), including the mixed derivative at the top order. -/
theorem tame_c (P : Family (Fin n) E m) (hm : StripMeasure μ) (hρ : 0 ≤ ρ)
    (ho : 2 ≤ m) (hA : ∀ i, IsGraph μ 1 ρ P.lambda (P.A i))
    (hQ : ∀ r ≤ m, ∀ t, ‖iteratedDeriv r P.q t‖ ≤ Q r)
    (hD : Densities P μ D U)
    (hG : ∀ r ≤ m, (fun k => component E m r (G k)) =ᵐ[μ] vertical r D)
    (hX : ∀ r ≤ m, (fun k => component E m r (dX P.lambda G k)) =ᵐ[μ]
      vertical r (total U)) :
    ∀ᵐ k ∂μ, ‖G k‖ₑ * (1 + Wiener.horizontal P.lambda k) ≤
      (↑(4*n^2 : ℕ) : ℝ≥0∞) * (constant P Q 0 *
        ∑ i, ModeCount.product μ P.A P.lambda (highOrder m i) k) +
      (↑(2*(m+1)^(m+1)*n : ℕ) : ℝ≥0∞) * (lowerConstant (constant P Q) m *
        ∑ S ∈ supports (Fin n) m, ModeCount.product μ P.A P.lambda (lowOrder m S) k) := by
  have hn : 2 ≤ n := by simpa using P.card
  have hw := wiener_c hm.frequency P.scale hn ho (all_entries P hm hρ hA hQ hD)
  filter_upwards [sum_norm P.scale hG hX, hw] with k hk hk'
  exact hk.trans hk'

end Tame
section Profile

/-- Derivative sizes of the fixed profile, independent of n and of the
number of derivatives requested. -/
def profileSize (q : ℝ → ℂ) (r : ℕ) : ℝ :=
  sSup (Set.range fun t => ‖iteratedDeriv r q t‖)

variable (P : Family (Fin n) E m)

theorem profile_bound : ∀ r ≤ m, ∀ t, ‖iteratedDeriv r P.q t‖ ≤ profileSize P.q r := by
  intro r hr t
  apply le_csSup _ (Set.mem_range_self t)
  obtain ⟨B,hB⟩ := (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace E)).exists_bound_of_continuousOn
    (P.regular.continuous_iteratedDeriv _ (Nat.cast_le.mpr hr)).continuousOn
  refine ⟨max B 0, ?_⟩
  rintro _ ⟨x,rfl⟩
  by_cases hx : x ∈ E
  · exact (hB x hx).trans (le_max_left _ _)
  · dsimp only
    rw [P.support_iterated hr hx,norm_zero]
    exact le_max_right _ _

/-- The coefficient outside the exponential growth factor is independent
of n. At r = 0 it only uses the zeroth derivative. -/
def base (α c : ℝ) (Q : ℕ → ℝ) (r : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (c * Q r * ∫ z, Multilinear.majorant α z ∂Multilinear.strip)

theorem constant_eq (Q : ℕ → ℝ) (r : ℕ) :
    constant P Q r = base P.α P.c Q r * 8^n := by
  unfold constant base
  rw [mul_right_comm, ENNReal.ofReal_mul' (by positivity : (0:ℝ) ≤ 8^n)]
  simp

theorem lower_eq (Q : ℕ → ℝ) (j : ℕ) :
    lowerConstant (constant P Q) j = lowerConstant (base P.α P.c Q) j * 8^n := by
  simp only [lowerConstant, constant_eq, Finset.sum_mul]

theorem lower_finite (α c : ℝ) (Q : ℕ → ℝ) (j : ℕ) :
    lowerConstant (base α c Q) j ≠ ⊤ := by
  apply ENNReal.sum_ne_top.mpr
  exact fun _ _ => ENNReal.ofReal_ne_top

end Profile

open StarProduct (synth)
variable [SigmaFinite μ]

/-- Part (b) with no artificially imposed mixed derivative at the
highest order. The estimated coefficient represents the actual
vertical derivative of the integral. -/
theorem exists_tame_b (P : Family (Fin n) E m) (hm : StripMeasure μ) (hρ : 0 ≤ ρ)
    (hA : ∀ i, VerticalData μ ρ P.lambda (P.A i)) :
    ∃ H : ℝ → C(E,ℂ), Integrable H μ ∧
      (∀ x (y : E), synth μ H x y = iteratedDerivWithin m (P.form μ 0 x) E y) ∧
      ∀ᵐ k ∂μ, ‖H k‖ₑ ≤
        constant P (profileSize P.q) 0 * (∑ i, verticalTop μ P.A P.lambda i k) +
        (↑((m+1)^m) : ℝ≥0∞) * (lowerConstant (constant P (profileSize P.q)) m *
          ∑ S ∈ supports (Fin n) m, ModeCount.product μ P.A P.lambda (lowOrder m S) k) := by
  choose! D hd using fun a (ha : a ∈ degree (Fin n) m) =>
    density_exists P hm (mem_degree.mp ha).le (vertical_domain P hρ hA (mem_degree.mp ha).le)
  have hi := fun a ha => (hd a ha).integrable
  refine ⟨vertical m D,integrable_lc _ _ _ hi,?_,tame_b P hm hρ hA (profile_bound P) hd⟩
  intro x y
  unfold degree at hi
  rw [vertical,synth_lc _ _ _ hi,sum_apply,
    (vertical_graph P hρ hA x le_rfl).2 y y.property]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [smul_apply,smul_eq_mul,(hd a ha).inverse]
/-- Part (a) for a jet representing the actual integral (3.19).
There is no output regularity hypothesis. -/
theorem exists_tame_a (P : Family (Fin n) E 1) (hm : StripMeasure μ) (hρ : 0 ≤ ρ)
    (hA : ∀ i, IsGraph μ 1 ρ P.lambda (P.A i)) :
    ∃ G : ℝ → Jet E 1, Integrable G μ ∧ Integrable (dX P.lambda G) μ ∧
      (∀ x (y : E), component E 1 0 (synth μ G x) y = P.form μ 0 x y) ∧
      ∀ᵐ k ∂μ, ‖G k‖ₑ * (1 + Wiener.horizontal P.lambda k) ≤
        (↑(3*n^2 : ℕ) : ℝ≥0∞) * ((lowerConstant (base P.α P.c (profileSize P.q)) 1 * 8^n) *
          Push.star μ (fun i t => ‖P.A i t‖ₑ * (1 + Wiener.horizontal P.lambda t)) k) := by
  obtain ⟨D,U,G,hD,hG⟩ := GraphDerivative.jet_exists P hm hρ hA
  refine ⟨G,hG.integrable,hG.derivative,hG.inverse,?_⟩
  rw [← lower_eq P]
  exact tame_a P hm hρ hA (profile_bound P) hD hG.plain hG.horizontal

/-- Part (c) with the exponential growth factored out of both terms.
The leading constant only uses the zeroth norm of the profile. -/
theorem exists_tame_c (P : Family (Fin n) E m) (hm : StripMeasure μ) (hρ : 0 ≤ ρ)
    (ho : 2 ≤ m) (hA : ∀ i, IsGraph μ 1 ρ P.lambda (P.A i)) :
    ∃ G : ℝ → Jet E m, Integrable G μ ∧ Integrable (dX P.lambda G) μ ∧
      (∀ x (y : E), component E m 0 (synth μ G x) y = P.form μ 0 x y) ∧
      ∀ᵐ k ∂μ, ‖G k‖ₑ * (1 + Wiener.horizontal P.lambda k) ≤
        (↑(4*n^2 : ℕ) : ℝ≥0∞) * ((base P.α P.c (profileSize P.q) 0 * 8^n) *
          ∑ i, ModeCount.product μ P.A P.lambda (highOrder m i) k) +
        (↑(2*(m+1)^(m+1)*n : ℕ) : ℝ≥0∞) * ((lowerConstant (base P.α P.c (profileSize P.q)) m * 8^n) *
          ∑ S ∈ supports (Fin n) m, ModeCount.product μ P.A P.lambda (lowOrder m S) k) := by
  obtain ⟨D,U,G,hD,hG⟩ := GraphDerivative.jet_exists P hm hρ hA
  refine ⟨G,hG.integrable,hG.derivative,hG.inverse,?_⟩
  rw [← constant_eq P, ← lower_eq P]
  exact tame_c P hm hρ ho hA (profile_bound P) hD hG.plain hG.horizontal

end Gsqg.GraphTame

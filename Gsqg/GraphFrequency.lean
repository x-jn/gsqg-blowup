module

public import Gsqg.GraphSlots
public import Gsqg.KernelFrequency

@[expose] public section

/-!
# One density for all free pairs in the graph estimates

For (nl:sup), (nl:L2), and (nl:leibf), the choice of free factors
affects the majorant and not the actual coefficient. In the first
strip, rescaling the argument converts the transform on ℤ/N to a
transform supported on the integer atoms of the mixed measure.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal
namespace Gsqg.GraphFrequency
open Mixed StarProduct ModeIntegral KernelFrequency GraphSlots VerticalJet
open Gsqg.Multilinear (phase frequencies spectral)

section First

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {f g : ℝ → X} {N : ℕ} {hN : 0 < N}

/-- Place the first-strip coefficient at n/N on the integer atom n. -/
def dilate (N : ℕ) (hN : 0 < N) (f : ℝ → X) :=
  assemble 0 (fun n => f (firstGrid N hN n))

omit [NormedSpace ℂ X] [CompleteSpace X] in
theorem integrable_dilate (hf : Integrable f (first N hN)) :
    Integrable (dilate N hN f) mixed :=
  integrable_assemble_iff.mpr ⟨integrable_zero _ _ _, (integrable_atoms_iff _).mp hf⟩

theorem synth_dilate (hf : Integrable f (first N hN)) (x : ℝ) :
    synth mixed (dilate N hN f) x = synth (first N hN) f (N*x) := by
  have h₁ := Push.integrable_phase (S := fun k => k) (integrable_dilate hf) measurable_id x
  have h₂ := Push.integrable_phase (S := fun k => k) hf measurable_id (N*x)
  unfold synth first
  rw [integral_mixed h₁, integral_atoms (g := firstGrid N hN) h₂]
  have he : (fun k => Complex.exp (↑(k*x) * Complex.I) • dilate N hN f k) =ᵐ[volume] (fun _ => 0) := by
    filter_upwards [assemble_ae (0 : ℝ → X) (fun n => f (firstGrid N hN n))] with k hk
    simp only [dilate,hk,Pi.zero_apply,smul_zero]
  rw [integral_congr_ae he, integral_zero,zero_add]
  have hN' : (N : ℝ) ≠ 0 := by positivity
  refine tsum_congr fun n => ?_
  rw [dilate,assemble_int,firstGrid_apply, div_mul_eq_mul_div, mul_left_comm _ (N:ℝ),
    mul_div_cancel_left₀ _ hN']

theorem first_injective (hf : Integrable f (first N hN)) (hg : Integrable g (first N hN))
    (he : synth (first N hN) f = synth (first N hN) g) : f =ᵐ[first N hN] g := by
  have h := synth_injective_ae (integrable_dilate hf) (integrable_dilate hg)
    (by funext x; rw [synth_dilate hf,synth_dilate hg,he])
  apply ae_atoms_iff.mpr
  intro n
  simpa only [dilate,assemble_int] using (ae_mixed_iff.mp h).2 n

end First

/-- The two frequency measures of §3.1, with no exclusion of k = 0. -/
def StripMeasure (μ : Measure ℝ) : Prop :=
  μ = mixed ∨ ∃ N : ℕ, ∃ hN : 0 < N, μ = first N hN

variable {μ : Measure ℝ}

theorem StripMeasure.frequency (hm : StripMeasure μ) : Push.FrequencyMeasure μ := by
  rcases hm with rfl|⟨N,hN,rfl⟩
  · exact Push.mixed_frequency
  · exact Push.first_frequency N hN

theorem StripMeasure.injective {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {f g : ℝ → X} (hm : StripMeasure μ) (hf : Integrable f μ)
    (hg : Integrable g μ) (he : synth μ f = synth μ g) : f =ᵐ[μ] g := by
  rcases hm with rfl|⟨_,_,rfl⟩
  · exact synth_injective_ae hf hg he
  · exact first_injective hf hg he

theorem synth_phase {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (G : ℝ → X)
    (x : ℝ) : synth μ G x = ∫ k, phase (k*x) • G k ∂μ := by
  simp only [synth,phase,mul_comm Complex.I]

variable {n : ℕ} {E : Set ℝ} [CompactSpace E]

section FreePair

variable {m : Fin n → ℕ} {A : ∀ i, ℝ → Jet E (m i)} {d : Fin n → ℕ}
    {s t : Finset (Fin n)} {l α c Q R : ℝ} {χ : ℝ → ℝ} {q : ℝ → ℂ}
    {G H : ℝ → C(E,ℂ)}

/-- The choice of free indices and of the upper bound on q does not
change the density, even at the atoms. -/
theorem unique (hm : StripMeasure μ) (h : Estimates A d μ s l α c Q χ q G)
    (h' : Estimates A d μ t l α c R χ q H) : G =ᵐ[μ] H := by
  apply hm.injective h.integrable h'.integrable
  funext x
  ext y
  rw [synth_phase, synth_phase, h.inverse, h'.inverse]

theorem transfer (hm : StripMeasure μ) (h : Estimates A d μ s l α c Q χ q G)
    (h' : Estimates A d μ t l α c R χ q H) : Estimates A d μ t l α c R χ q G := by
  have he := unique hm h h'
  refine ⟨h.integrable,h.inverse,h.carrier,?_,?_⟩
  · filter_upwards [he,h'.sup] with k hk hle
    rwa [hk]
  · intro φ P B hw i hi
    filter_upwards [he,h'.energy hw hi] with k hk hle
    rwa [hk]

end FreePair

open Gsqg.Compactness (rep rep_of_mem)

omit [CompactSpace E] in
/-- Both total representatives are zero extensions. -/
theorem ext_eq_rep (u : C(E,ℂ)) : ModeContinuity.ext u = rep u := by
  funext y
  by_cases hy : y ∈ E
  · rw [ModeContinuity.ext_apply u hy, rep_of_mem _ hy]
  · unfold ModeContinuity.ext
    have hn : ¬∃ a : E, (a : ℝ) = y := by
      rintro ⟨a,rfl⟩
      exact hy a.property
    rw [Function.extend_apply' _ _ _ hn]
    simp [rep,hy]

variable {m : ℕ} (P : Family (Fin n) E m)
  {a : Option (Fin n) → ℕ} {s : Finset (Fin n)} {Q : ℝ} {G H : ℝ → C(E,ℂ)}

/-- The nonfree factors are exactly the members of s. -/
structure Fits (μ : Measure ℝ) (a : Option (Fin n) → ℕ) (s : Finset (Fin n)) : Prop where
  card : s.card + 2 = Fintype.card (Fin n)
  order : ∀ i ∈ s, a (some i) < m
  free : ∀ i ∉ s, Integrable (fun k => ‖component E m (a (some i)) (P.A i k)‖) μ
  weighted : ∀ i ∈ s, Integrable (fun k => (1+P.lambda*|k|) *
      (‖component E m (a (some i)) (P.A i k)‖ +
       ‖component E m (a (some i)+1) (P.A i k)‖)) μ

theorem fits_iff : P.Domain μ a ↔ ∃ s, Fits P μ a s := by
  constructor
  · rintro ⟨s,hc,ho,hf,hw⟩
    exact ⟨s,hc,ho,hf,hw⟩
  · rintro ⟨s,hc,ho,hf,hw⟩
    exact ⟨s,hc,ho,hf,hw⟩

/-- Actual estimates from Lemma 3.6 at a given Leibniz summand. -/
abbrev Bounds (μ : Measure ℝ) (a : Option (Fin n) → ℕ) (s : Finset (Fin n))
    (Q : ℝ) (G : ℝ → C(E,ℂ)) :=
  Estimates (m := fun _ => m) P.A (fun i => a (some i)) μ s
    P.lambda P.α P.c Q P.χ (iteratedDeriv (a none) P.q) G

theorem scalar_eq (a : Option (Fin n) → ℕ) :
    KernelFubini.scalar (m := fun _ => m) P.A (fun i => a (some i)) =
      fun i t => rep (component E m (a (some i)) (P.A i t)) := by
  funext i t
  exact ext_eq_rep _

variable [SigmaFinite μ]

/-- A frequency representation of the differentiated summand of (3.19). -/
structure Density (μ : Measure ℝ) [SigmaFinite μ] (a : Option (Fin n) → ℕ)
    (G : ℝ → C(E,ℂ)) : Prop where
  integrable : Integrable G μ
  inverse : ∀ x (y : E), synth μ G x y = P.form μ a x y
  carrier : Function.support G ⊆ sumSet (m := fun _ => m) P.A (fun i => a (some i))

theorem of_bounds (h : Bounds P μ a s Q G) : Density P μ a G := by
  refine ⟨h.integrable,fun x y => ?_,h.carrier⟩
  rw [synth_phase,h.inverse]
  rw [scalar_eq P]
  rfl

theorem density_unique (hm : StripMeasure μ) (h : Density P μ a G)
    (h' : Density P μ a H) : G =ᵐ[μ] H := by
  apply hm.injective h.integrable h'.integrable
  funext x
  ext y
  rw [h.inverse,h'.inverse]

theorem bounds_exist (hm : StripMeasure μ) (ha : (∑ j, a j) ≤ m) (hs : Fits P μ a s)
    (hq : ∀ t, ‖iteratedDeriv (a none) P.q t‖ ≤ Q) : ∃ G, Bounds P μ a s Q G := by
  have hr := (ModeLeibniz.degree_le a none).trans ha
  have hgeom := KernelFubini.geometry_intervals P.small P.upper
    (show ModeLeibniz.plus P.ε = _ from rfl) (show ModeLeibniz.minus P.ε = _ from rfl) P.shape
  have : Nonempty E := ⟨⟨1,P.shape.ge (Or.inl ⟨by linarith [P.small],by linarith [P.small]⟩)⟩⟩
  exact frequency_estimates (m := fun _ => m) P.A (fun i => a (some i)) hgeom
    hs.order P.scale hm.frequency hs.card P.measurable hs.free hs.weighted
    P.alpha_pos P.alpha_lt P.nonneg P.cutoff P.cutoff_bound
    (P.regular.continuous_iteratedDeriv _ (Nat.cast_le.mpr hr)) hq
    (fun _ ht => P.support_iterated hr ht)

omit [SigmaFinite μ] in
theorem weight_bound (ha : (∑ j, a j) ≤ m) :
    ∃ Q, ∀ t, ‖iteratedDeriv (a none) P.q t‖ ≤ Q := by
  have hr := (ModeLeibniz.degree_le a none).trans ha
  obtain ⟨B,hB⟩ := (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace E)).exists_bound_of_continuousOn
    (P.regular.continuous_iteratedDeriv _ (Nat.cast_le.mpr hr)).continuousOn
  refine ⟨max B 0, fun t => ?_⟩
  by_cases ht : t ∈ E
  · exact (hB t ht).trans (le_max_left _ _)
  · rw [P.support_iterated hr ht,norm_zero]
    exact le_max_right _ _

theorem density_exists (hm : StripMeasure μ) (ha : (∑ j, a j) ≤ m) (h : P.Domain μ a) :
    ∃ G, Density P μ a G := by
  obtain ⟨s,hs⟩ := (fits_iff P).mp h
  obtain ⟨_,hq⟩ := weight_bound P ha
  obtain ⟨G,hG⟩ := bounds_exist P hm ha hs hq
  exact ⟨G,of_bounds P hG⟩

/-- The very same density satisfies the C⁰ and energy convolution
bounds for *every* admissible pair of free factors. -/
theorem all_bounds (hm : StripMeasure μ) (ha : (∑ j, a j) ≤ m) (h : Density P μ a G)
    (hs : Fits P μ a s) (hq : ∀ t, ‖iteratedDeriv (a none) P.q t‖ ≤ Q) :
    Bounds P μ a s Q G := by
  obtain ⟨H,hH⟩ := bounds_exist P hm ha hs hq
  have he := density_unique P hm h (of_bounds P hH)
  refine ⟨h.integrable,?_,h.carrier,?_,?_⟩
  · intro x y
    rw [← synth_phase,h.inverse]
    rw [scalar_eq P]
    rfl
  · filter_upwards [he,hH.sup] with k hk hle
    rwa [hk]
  · intro φ V B hw i hi
    filter_upwards [he,hH.energy hw hi] with k hk hle
    rwa [hk]


open AnalyticGraph

/-- The same array of densities may be used for every order up to m,
including the horizontally differentiated terms. -/
structure Densities (μ : Measure ℝ) [SigmaFinite μ] (D : (Option (Fin n) → ℕ) → ℝ → C(E,ℂ))
    (U : Fin n → (Option (Fin n) → ℕ) → ℝ → C(E,ℂ)) : Prop where
  plain : ∀ a, (∑ j, a j) ≤ m → Density P μ a (D a)
  horizontal : ∀ i a, (∑ j, a j) ≤ m → Density (shifted P i) μ a (U i a)

theorem array_exists (hm : StripMeasure μ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hA : ∀ i, IsGraph μ 1 ρ P.lambda (P.A i)) : ∃ D U, Densities P μ D U := by
  choose! D hD using fun (a : Option (Fin n) → ℕ) (ha : (∑ j, a j) ≤ m) =>
    density_exists P hm ha (vertical_domain P hρ (fun i => of_full (hA i)) ha)
  choose! U hU using fun (i : Fin n) (a : Option (Fin n) → ℕ) (ha : (∑ j, a j) ≤ m) =>
    density_exists (shifted P i) hm ha (shifted_domain P hρ hA i ha)
  exact ⟨D,U,hD,hU⟩

section Finite

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {ι : Type*} (S : Finset ι) (c : ι → ℂ) (F : ι → ℝ → X)

def linearCombination (k : ℝ) : X := ∑ i ∈ S, c i • F i k

omit [SigmaFinite μ] [CompleteSpace X] in
theorem integrable_lc (h : ∀ i ∈ S, Integrable (F i) μ) :
    Integrable (linearCombination S c F) μ :=
  integrable_finsetSum S (f := fun i k => c i • F i k) fun i hi => (h i hi).smul _

omit [SigmaFinite μ] [CompleteSpace X] in
theorem synth_lc (h : ∀ i ∈ S, Integrable (F i) μ) (x : ℝ) :
    synth μ (linearCombination S c F) x = ∑ i ∈ S, c i • synth μ (F i) x := by
  unfold synth linearCombination
  simp_rw [Finset.smul_sum, smul_comm _ (c _)]
  rw [integral_finsetSum]
  · simp only [integral_smul]
  · intro i hi
    exact (Push.integrable_phase (S := fun k => k) (h i hi) measurable_id x).smul (c i)

end Finite

variable {D : (Option (Fin n) → ℕ) → ℝ → C(E,ℂ)}
    {U : Fin n → (Option (Fin n) → ℕ) → ℝ → C(E,ℂ)}

/-- Coefficient of the vertical derivative, before any estimates. -/
def vertical (r : ℕ) (D : (Option (Fin n) → ℕ) → ℝ → C(E,ℂ)) :=
  linearCombination (Finset.piAntidiag Finset.univ r)
    (fun a => (Nat.multinomial Finset.univ a : ℂ)) D

def total (U : Fin n → (Option (Fin n) → ℕ) → ℝ → C(E,ℂ)) (a : Option (Fin n) → ℕ) :=
  linearCombination Finset.univ (fun _ => 1) (fun i => U i a)

theorem integrable_vertical (h : Densities P μ D U) {r : ℕ} (hr : r ≤ m) :
    Integrable (vertical r D) μ :=
  integrable_lc _ _ _ fun a ha => (h.plain a ((Finset.mem_piAntidiag.mp ha).1.trans_le hr)).integrable

theorem integrable_total (h : Densities P μ D U) (ha : (∑ j, a j) ≤ m) :
    Integrable (total U a) μ := integrable_lc _ _ _ fun i _ => (h.horizontal i a ha).integrable

theorem integrable_mixed (h : Densities P μ D U) {r : ℕ} (hr : r ≤ m) :
    Integrable (vertical r (total U)) μ :=
  integrable_lc _ _ _ fun _ ha => integrable_total P h ((Finset.mem_piAntidiag.mp ha).1.trans_le hr)

theorem inverse_total (h : Densities P μ D U) (ha : (∑ j, a j) ≤ m) (x : ℝ) (y : E) :
    synth μ (total U a) x y = ∑ i, (shifted P i).form μ a x y := by
  rw [total,synth_lc _ _ _ (fun i _ => (h.horizontal i a ha).integrable),sum_apply]
  simp only [one_smul, (h.horizontal _ a ha).inverse]

theorem inverse_vertical (h : Densities P μ D U) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hA : ∀ i, IsGraph μ 1 ρ P.lambda (P.A i)) {r : ℕ} (hr : r ≤ m) (x : ℝ) (y : E) :
    synth μ (vertical r D) x y = iteratedDerivWithin r (P.form μ 0 x) E y := by
  rw [vertical,synth_lc _ _ _ (fun a ha =>
    (h.plain a ((Finset.mem_piAntidiag.mp ha).1.trans_le hr)).integrable),sum_apply,
    (vertical_graph P hρ (fun i => of_full (hA i)) x hr).2 y y.property]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  rw [smul_apply,smul_eq_mul,(h.plain a ((Finset.mem_piAntidiag.mp ha).1.trans_le hr)).inverse]

theorem inverse_mixed (h : Densities P μ D U) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hA : ∀ i, IsGraph μ 1 ρ P.lambda (P.A i)) {r : ℕ} (hr : r ≤ m) (x : ℝ) (y : E) :
    HasDerivAt (fun u => (P.lambda : ℂ) * iteratedDerivWithin r (P.form μ 0 u) E y)
      (synth μ (vertical r (total U)) x y) x := by
  rw [vertical,synth_lc _ _ _ (fun _ ha =>
    integrable_total P h ((Finset.mem_piAntidiag.mp ha).1.trans_le hr)),sum_apply]
  refine (GraphSlots.mixed P hρ hA x y hr).congr_deriv ?_
  refine Finset.sum_congr rfl (fun a ha => ?_)
  rw [smul_apply,smul_eq_mul,inverse_total P h ((Finset.mem_piAntidiag.mp ha).1.trans_le hr)]

end Gsqg.GraphFrequency

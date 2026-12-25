module

public import Gsqg.StripSeries
public import Gsqg.StripNonempty
public import Gsqg.Widths
public import Gsqg.FirstScale
public import Gsqg.Witness

@[expose] public section

/-!
# The outer data lemma with actual scale parameters

This combines all three assertions of `ou:X` with a single choice of scale
threshold. The general result is uniform over the allowed integer period
counts and frequencies. The specialization supplies the exact count used in
`co:hyp`. Index 0 denotes the first strip throughout.
-/

noncomputable section
open Set Filter Real TopologicalSpace
open scoped ContDiff

namespace Gsqg.StripData

open StripSpace StripSpace.Parameters

/-- The original derivative bounds, before allowing the periodic cutoffs. -/
def baseParameters (α c C b lam : ℝ) (N : ℕ) (threshold : ℕ → ℝ)
    (R : ℕ → ℕ → ℝ) (B : ℕ → ℝ) : Parameters where
  α := α
  c := c
  C := C
  δ := lam / N
  L := Scales.L b
  threshold := threshold
  fixedBound := R
  commonBound := B

/-- The hypotheses and conclusions here make explicit which series are
taken on the entire data set and which depend on a single datum. -/
structure Conclusions (a : Parameters) : Prop where
  nonempty : a.space.Nonempty
  compact : IsCompact a.space
  convex : Convex ℝ a.space
  metrizable : MetrizableSpace a.space
  locallyConvex : LocallyConvexSpace ℝ Data
  smooth : ∀ s : Set ℕ, ∀ x : a.space, SmoothPeriodic (a.series s x)
  even : ∀ s : Set ℕ, ∀ x : a.space, ∀ z, a.series s x (-z) = a.series s x z
  continuous : ∀ s : Set ℕ, ∀ k, ∃ G : C(a.space, C(Point,Tensor k)),
    ∀ x z, G x z = iteratedFDeriv ℝ k (a.series s x) z
  convergence : ∀ s : Set ℕ, ∀ k, TendstoUniformly
    (fun (r : Finset s) (p : a.space × Point) =>
      iteratedFDeriv ℝ k (fun y => ∑ j ∈ r, a.term p.1 j y) p.2)
    (fun p => iteratedFDeriv ℝ k (a.series s p.1) p.2) atTop
  norms : ∀ k, ∃ B : ℝ, ∀ x : a.space,
    Summable (fun j => |a.amplitude x j| * profileNorm k (component x j)) ∧
    (∑' j, |a.amplitude x j| * profileNorm k (component x j)) ≤ B
  partialSums : ∀ k, ∃ B : ℝ, ∀ (s : Finset ℕ) (x : a.space) (z : Point),
    ‖iteratedFDeriv ℝ k (fun y => ∑ j ∈ s, a.term x j y) z‖ ≤ B
  amplitudes : ∀ x : a.space, ∀ j, 0 < a.amplitude x j
  tails : ∀ x : a.space, ∀ j : ℕ,
    Summable (fun n => a.amplitude x (j+1+n)) ∧
    (∑' n, a.amplitude x (j+1+n)) ≤ 2 * exp (-a.c * a.L j) ∧
    (j ≠ 0 → (∑' n, a.amplitude x (j+1+n)) ≤
      exp (-(a.c/2) * a.L j) * a.amplitude x j) ∧
    (∑' n : ℕ, a.amplitude x (j+n)) ≤ 2 * a.amplitude x j
  datum : ∀ x : a.space, Datum (fun z => a.series univ x z - mean (a.series univ x))

/-- Exact agreement with the series used by the maximal-lifetime witness. -/
theorem series_univ (a : Parameters) (x : a.space) :
    a.series univ x = Plateau.raw (a.amplitude x) (profile x) := by
  funext z
  exact (Equiv.Set.univ ℕ).tsum_eq (fun j => a.amplitude x j * profile x j z)

/-- The first amplitude is polynomially bounded below from the lower
frequency bound and the upper count bound, even for a general count in S₁. -/
theorem first_lower {α b lam l D : ℝ} {N : ℕ} (hα : 0 < α) (hb : 0 < b) (hl : 0 < l)
    (hlam : l ≤ lam) (hn : b ≤ N) (hn' : (N : ℝ) ≤ b ^ D) :
    l ^ α / b ^ (α * D) ≤ (lam / N) ^ α := by
  rw [mul_comm α, Real.rpow_mul hb.le, ← Real.div_rpow hl.le (Real.rpow_pos_of_pos hb _).le]
  exact Real.rpow_le_rpow (by positivity)
    (div_le_div₀ (hl.trans_le hlam).le hlam (hb.trans_le hn) hn') hα.le

/-- Lemma `ou:X`. The threshold is independent of the data, the allowed
frequency and period count, and all the chosen derivative bounds. -/
theorem outer_data {α c C l : ℝ} (hα : 0 < α) (hα' : α < 1)
    (hc : 0 < c) (hC : c ≤ C) (hl : 0 < l) (u D : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ lam, l ≤ lam → lam ≤ u → ∀ N : ℕ, b ≤ N → (N : ℝ) ≤ b ^ D →
      ∀ threshold R B, Conclusions (baseParameters α c C b lam N threshold R B).enlarge := by
  obtain ⟨b₀,hb₀⟩ := nonempty_enlarged
  filter_upwards [eventually_ge_atTop b₀, eventually_gt_atTop 1, eventually_ge_atTop u,
    Widths.amplitudes hc (Real.rpow_pos_of_pos hl α) C (α*D)]
    with b hb₀' hb hu htail
  intro lam hlam hlam' N hn hn' threshold R B
  let d := baseParameters α c C b lam N threshold R B
  let a := d.enlarge
  have hb' : 0 < b := zero_lt_one.trans hb
  have hδ : 0 < a.δ := div_pos (hl.trans_le hlam) (hb'.trans_le hn)
  have hδ' : a.δ ≤ 1 := (div_le_one (hb'.trans_le hn)).mpr (hlam'.trans (hu.trans hn))
  have hL : 1 < a.L 0 := hb
  have hstep : ∀ n, a.L (n+1) = a.L n ^ (5/4 : ℝ) := Scales.L_succ b
  refine ⟨hb₀ d hα hα' hδ hδ' hC hb₀' hstep, a.compact_space, a.convex_space, a.metrizable,
    locally_convex, a.smooth_series hc hL hstep, a.even_series, a.continuous_series hc hL hstep,
    a.uniform_series hc hL hstep, a.uniform_norms hc hL hstep, a.partial_sums hc hL hstep,
    ?_, ?_, ?_⟩
  · intro x j
    have hx := a.stripBounds x.property
    exact (Plateau.amplitudes_of_box hc hδ hL hstep hx.amp_first hx.amp_later).1 j
  · intro x
    exact htail (a.amplitude x) (first_lower hα hb' hl hlam hn hn')
      (a.stripBounds x.property).amp_later
  · intro x
    rw [series_univ]
    exact Plateau.datum_of_strips hα' hδ hc hL hstep (a.stripBounds x.property)

/-- The count used in §7 meets the general hypotheses, including the
rounding loss in the exponent. -/
theorem chosen_count {α c C l : ℝ} (hα : 0 < α) (hα' : α < 1)
    (hc : 0 < c) (hC : c ≤ C) (hl : 0 < l) (u : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ lam, l ≤ lam → lam ≤ u → ∀ threshold R B,
      Conclusions (baseParameters α c C b lam (FirstScale.waveCount α b) threshold R B).enlarge := by
  filter_upwards [outer_data hα hα' hc hC hl u (FirstScale.countExponent α),
    eventually_ge_atTop 2] with b h hb
  intro lam hlam hlam'
  obtain ⟨_,hn,hn'⟩ := FirstScale.waveCount_bounds hα hα' hb
  exact h lam hlam hlam' _ hn hn'

namespace Conclusions

variable {a : Parameters} (h : Conclusions a)

/-- Continuity into the compact-open jet topology, simultaneously for all
orders, for every tail as well as the entire sum. -/
theorem continuous_jets (s : Set ℕ) :
    Continuous fun x : a.space => ofSmooth (a.series s x) (h.smooth s x).1 := by
  apply continuous_pi
  intro k
  obtain ⟨G,hG⟩ := h.continuous s k
  exact G.continuous.congr fun x => ContinuousMap.ext (hG x)

include h

/-- A direct interface to the physical initial series in `ou:theta0`. -/
theorem initial_continuous (k : ℕ) :
    ∃ G : C(a.space, C(Point,Tensor k)), ∀ x z,
      G x z = iteratedFDeriv ℝ k (Plateau.raw (a.amplitude x) (profile x)) z := by
  obtain ⟨G,hG⟩ := h.continuous univ k
  exact ⟨G,fun x z => by rw [hG,series_univ]⟩

/-- Given the local theory and the contradiction to universal survival, the
witness belongs to the very same compact data set. It need not coincide with
a fixed point obtained under the assumption of universal survival. -/
theorem same_witness {T : ℝ} (ht : LocalTheory a.α) (hT : 0 < T)
    (hf : ¬∀ x : a.space, ExistsThrough a.α (a.series univ x) T) :
    ∃ x : a.space, ∃ t : ℝ, t ≤ T ∧
      BlowupAt a.α t (fun z => a.series univ x z - mean (a.series univ x)) := by
  obtain ⟨x, _, hx⟩ := Lifetime.failing_datum (admissible := univ) (a.series univ) hT
    (fun h' => hf fun x => h' x (mem_univ _))
  refine ⟨x,Lifetime.blowup_at_of_le ht (h.datum x) ?_⟩
  rw [Shift.lifetime_centered]
  exact hx

end Conclusions

end Gsqg.StripData

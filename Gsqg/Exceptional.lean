module

public import Gsqg.Mixed
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Analytic.Constructions

@[expose] public section

/-!
# Exceptional frequencies and continuity of the branch in §4

The scalar inputs to Lemma 4.8(i) are the spectral facts in §§2 and 4.
Frequency is measured in the unscaled variable `k`. We also prove that the
finite excluded set is negligible for the mixed measure of §5 and that the
precise branch of Definition 4.3 is eventually fixed at each other positive
frequency. No conclusion of this kind is used for the grid of the first strip.
-/

open Set Filter MeasureTheory
open scoped Topology

noncomputable section

namespace Gsqg.Exceptional

/-- A compact real interval suffices for the analytic argument. Analyticity
is needed only in its interior. There is no endpoint analyticity assumption. -/
theorem finite_level {f : ℝ → ℝ} {a b z : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Icc a b)) (ha : AnalyticOnNhd ℝ f (Ioo a b))
    (hleft : f a ≠ z) (hright : f b ≠ z) :
    (Icc a b ∩ f ⁻¹' {z}).Finite := by
  let K := Icc a b ∩ f ⁻¹' {z}
  have hk : IsCompact K := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hs : K ⊆ Ioo a b := by
    intro x hx
    have he : f x = z := hx.2
    exact ⟨lt_of_le_of_ne hx.1.1 (fun h => hleft (h.symm ▸ he)),
      lt_of_le_of_ne hx.1.2 (fun h => hright (h ▸ he))⟩
  rcases ha.eqOn_or_eventually_ne_of_preconnected (analyticOnNhd_const (v := z))
    isPreconnected_Ioo with he | he
  · have h₁ : closure (Ioo a b) ⊆ K :=
      closure_minimal (fun _ hx => ⟨Ioo_subset_Icc_self hx, he hx⟩) hk.isClosed
    rw [closure_Ioo hab.ne] at h₁
    exact False.elim (hleft (h₁ (left_mem_Icc.mpr hab.le)).2)
  · have h₂ : {x | f x ≠ z} ∈ codiscreteWithin K :=
      codiscreteWithin_mono hs he
    refine (hk.finite_sdiff_of_mem_codiscreteWithin h₂).subset ?_
    exact fun _ hx => ⟨hx, fun h => h hx.2⟩

/-- Parameters entering the four exceptional tests. `σ` stands for
`σ_f(k)` and is extended by zero at zero. The final two thresholds are
`λ(s_e)` and `κ_c(B(s_e))` in the paper. -/
structure Parameters where
  k₁ : ℝ
  σ : ℝ → ℝ
  h : ℝ
  stretchE : ℝ
  κe : ℝ

/-- The exceptional set of Lemma 4.8(i). -/
def Parameters.exceptional (D : Parameters) : Set ℝ :=
  {k | 0 < k ∧ (k = D.k₁ ∨ k = 7 / 2 ∨ D.σ k = D.h ∨ D.stretchE * k = D.κe)}

/-- The scalar conclusions needed from the spectral and wave estimates.
`c` is the right endpoint of the final unstable band in `k` coordinates. -/
structure Spectral (D : Parameters) (c : ℝ) : Prop where
  cutoff : D.k₁ < 1
  growth : 0 < D.h
  band : 0 < c
  band_lt : c < 2
  zero : D.σ 0 = 0
  above : ∀ k, c ≤ k → D.σ k = 0
  continuous : ContinuousOn (fun k => D.σ k ^ 2) (Icc 0 c)
  analytic : AnalyticOnNhd ℝ (fun k => D.σ k ^ 2) (Ioo 0 c)
  at_one : D.σ 1 < D.h
  stretch : 0 < D.stretchE
  before_crossing : D.stretchE < D.κe
  after_crossing : D.κe < D.stretchE * 2

variable {D : Parameters} {c : ℝ}

/-- The only nontrivial source of infinitely many candidates is the
level set of the final growth rate. Its square has an isolated positive level. -/
theorem Spectral.finite_growth_level (h : Spectral D c) :
    {k | 0 < k ∧ D.σ k = D.h}.Finite := by
  have hne : (0 : ℝ) ≠ D.h ^ 2 := (sq_pos_of_pos h.growth).ne
  have hf := finite_level (z := D.h ^ 2) h.band h.continuous h.analytic
    (by simpa [h.zero] using hne) (by simpa [h.above c le_rfl] using hne)
  refine hf.subset ?_
  rintro k ⟨hk, he⟩
  have hlt : k < c := by
    by_contra! hck
    exact h.growth.ne ((h.above k hck).symm.trans he)
  exact ⟨⟨hk.le, hlt.le⟩, congrArg (fun x : ℝ => x ^ 2) he⟩

/-- Lemma 4.8(i), finiteness. -/
theorem Spectral.finite (h : Spectral D c) : D.exceptional.Finite := by
  have hf := ((h.finite_growth_level.insert (D.κe / D.stretchE)).insert (7 / 2)).insert D.k₁
  refine hf.subset ?_
  rintro k ⟨hk, e | e | e | e⟩
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr (Or.inr ⟨hk, e⟩))
  · exact Or.inr (Or.inr (Or.inl ((eq_div_iff h.stretch.ne').mpr ((mul_comm _ _).trans e))))

/-- Lemma 4.8(i), avoidance of every atom, including the zero atom. -/
theorem Spectral.integer (h : Spectral D c) (n : ℤ) : (n : ℝ) ∉ D.exceptional := by
  rintro ⟨hn, he⟩
  have hp : (0 : ℤ) < n := by exact_mod_cast hn
  have one : (1 : ℝ) ≤ n := by exact_mod_cast (show (1 : ℤ) ≤ n by omega)
  rcases he with e | e | e | e
  · exact h.cutoff.not_ge (e ▸ one)
  · have he' : (n : ℝ) * 2 = 7 := (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mp e
    have h' : n * 2 = 7 := by exact_mod_cast he'
    omega
  · by_cases h₁ : n = 1
    · exact h.at_one.ne (by simpa [h₁] using e)
    have h₂ : (2 : ℝ) ≤ n := by exact_mod_cast (show (2 : ℤ) ≤ n by omega)
    exact h.growth.ne ((h.above n (h.band_lt.le.trans h₂)).symm.trans e)
  · by_cases h₁ : n = 1
    · exact h.before_crossing.ne (by simpa [h₁] using e)
    have h₂ : (2 : ℝ) ≤ n := by exact_mod_cast (show (2 : ℤ) ≤ n by omega)
    exact h.after_crossing.not_ge ((mul_le_mul_of_nonneg_left h₂ h.stretch.le).trans_eq e)

/-- The exceptional frequencies may therefore be excluded in §5.11
Step 3(c) for both signs. The zero output must still be handled separately. -/
theorem Spectral.ae_regular (h : Spectral D c) :
    ∀ᵐ k ∂Gsqg.Mixed.mixed, k ∉ D.exceptional ∧ -k ∉ D.exceptional := by
  rw [Gsqg.Mixed.ae_mixed_iff]
  refine ⟨?_, fun n => ⟨h.integer n, by simpa using h.integer (-n)⟩⟩
  filter_upwards [h.finite.countable.ae_notMem volume,
    (h.finite.image (fun k => -k)).countable.ae_notMem volume] with k hk hk'
  exact ⟨hk, fun e => hk' ⟨-k, e, neg_neg _⟩⟩


/-- Cases in Definition 4.3. The second and third use a backward auxiliary solution. -/
inductive Branch where
  | zeroInitial
  | terminalZero
  | terminalEarly
deriving DecidableEq

/-- In the terminal-time test equality is assigned to the early branch. -/
def Parameters.branch (D : Parameters) (k : ℝ) : Branch :=
  if k < D.k₁ ∨ 7 / 2 < k ∨ D.κe ≤ D.stretchE * k then .zeroInitial
  else if D.h < D.σ k then .terminalZero else .terminalEarly

/-- The mode of the wave in Proposition 4.6. -/
theorem Spectral.first_branch (h : Spectral D c) :
    D.branch 1 = .terminalEarly := by
  simp only [Parameters.branch, mul_one, not_lt.mpr h.cutoff.le,
    not_le.mpr h.before_crossing, not_lt.mpr h.at_one.le]
  norm_num

/-- All higher integer frequencies belong to the zero-initial-value branch. -/
theorem Spectral.higher_branch (h : Spectral D c) (n : ℤ) (hn : 2 ≤ n) :
    D.branch n = .zeroInitial := by
  apply ite_eq_left
  exact Or.inr (Or.inr (h.after_crossing.le.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hn) h.stretch.le)))

private theorem eventually_lt_iff {ι : Type*} {l : Filter ι}
    {f g : ι → ℝ} {x y : ℝ} (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y))
    (hne : x ≠ y) : ∀ᶠ i in l, f i < g i ↔ x < y := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact (hf.eventually_lt hg h).mono (fun _ hi => iff_of_true hi h)
  · exact (hg.eventually_lt hf h).mono (fun _ hi => iff_of_false hi.not_gt h.not_gt)

/-- The same branch, including the terminal time, applies eventually.
The frequency itself can also vary as in the parameter argument of 4.8(iii). -/
theorem branch_eventually {ι : Type*} {l : Filter ι} {F : ι → Parameters}
    {k : ℝ} {q : ι → ℝ} (hk : 0 < k) (hreg : k ∉ D.exceptional)
    (hq : Tendsto q l (𝓝 k)) (hcut : Tendsto (fun i => (F i).k₁) l (𝓝 D.k₁))
    (hrate : Tendsto (fun i => (F i).σ (q i)) l (𝓝 (D.σ k)))
    (hg : Tendsto (fun i => (F i).h) l (𝓝 D.h))
    (hstretch : Tendsto (fun i => (F i).stretchE) l (𝓝 D.stretchE))
    (hκ : Tendsto (fun i => (F i).κe) l (𝓝 D.κe)) :
    ∀ᶠ i in l, (F i).branch (q i) = D.branch k := by
  simp only [Parameters.exceptional, mem_ofPred_eq, hk, true_and, not_or] at hreg
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hreg
  filter_upwards [eventually_lt_iff hq hcut h₁,
    eventually_lt_iff tendsto_const_nhds hq (Ne.symm h₂),
    eventually_lt_iff hg hrate (Ne.symm h₃),
    eventually_lt_iff (hstretch.mul hq) hκ h₄] with i e₁ e₂ e₃ e₄
  simp only [Parameters.branch, ← not_lt, e₁, e₂, e₃, e₄]


/-- Freeze the growth function at the final shear, retaining the exact
frequency scale in `σ_f(k) = σ(λ_f k, B₀)` and `h = λ_f μ`. -/
def frozen (σ : ℝ → ℝ) (k₁ μ lf learly κe : ℝ) : Parameters where
  k₁ := k₁
  σ k := σ (lf * k)
  h := lf * μ
  stretchE := learly
  κe := κe

/-- Rescale the endpoint and analyticity inputs from the frozen physical
frequency. The two upper threshold comparisons use only monotonicity
`κ_c(B) ≤ κ₀` and `λ_f ≥ 3κ₀/4`. The strict comparisons for frequency one
are those of Proposition 4.6, Step 1. -/
theorem spectral_of_frozen {σ : ℝ → ℝ} {k₁ μ lf learly κe κf κ₀ : ℝ}
    (hk : k₁ < 1) (hμ : 0 < μ) (hkf : 0 < κf)
    (hf : κf ≤ κ₀) (he : κe ≤ κ₀) (hl : 3 / 4 * κ₀ ≤ lf) (hle : lf ≤ learly)
    (hfirst : σ lf < lf * μ) (hcross : learly < κe)
    (hz : σ 0 = 0) (hs : ∀ r, κf ≤ r → σ r = 0)
    (hc : ContinuousOn (fun r => σ r ^ 2) (Icc 0 κf))
    (ha : AnalyticOnNhd ℝ (fun r => σ r ^ 2) (Ioo 0 κf)) :
    Spectral (frozen σ k₁ μ lf learly κe) (κf / lf) := by
  have hlp : 0 < lf := by linarith
  have hscale : AnalyticOnNhd ℝ (fun k => lf * k) (Ioo 0 (κf / lf)) :=
    analyticOnNhd_const.mul analyticOnNhd_id
  refine ⟨hk, mul_pos hlp hμ, div_pos hkf hlp, (div_lt_iff₀ hlp).mpr (by linarith),
    ?_, ?_, ?_, ?_, ?_, hlp.trans_le hle, hcross, ?_⟩
  · simp only [frozen, mul_zero, hz]
  · intro k hk'
    exact hs _ ((div_le_iff₀ hlp).mp hk' |>.trans_eq (mul_comm _ _))
  · apply hc.comp (continuous_const.mul continuous_id).continuousOn
    exact fun k h => ⟨mul_nonneg hlp.le h.1,
      (mul_comm lf k).le.trans ((le_div_iff₀ hlp).mp h.2)⟩
  · exact ha.comp hscale (fun k h => ⟨mul_pos hlp h.1,
      (mul_comm lf k).trans_lt ((lt_div_iff₀ hlp).mp h.2)⟩)
  · simpa only [frozen, mul_one] using hfirst
  · change κe < learly * 2
    linarith


section Measurability

variable {X Y : Type*} [TopologicalSpace X] [Nonempty X] [TopologicalSpace Y]
  [TopologicalSpace.PseudoMetrizableSpace Y]

/-- Parameter-dependent application to a strongly measurable source,
proved by simple approximation. Neither space needs to be separable. -/
theorem measurable_family {T : Type*} [MeasurableSpace T] (F : T → X → Y)
    (hF : ∀ t, Continuous (F t)) (hm : ∀ x, StronglyMeasurable (fun t => F t x))
    {g : T → X} (hg : StronglyMeasurable g) :
    StronglyMeasurable fun t => F t (g t) := by
  induction g, hg using StronglyMeasurable.induction' with
  | const c => exact hm c
  | @pcw f g s _ _ hs hf hg =>
    classical
    have he : (fun t => F t (s.piecewise f g t)) =
        s.piecewise (fun t => F t (f t)) (fun t => F t (g t)) := by
      ext t
      by_cases ht : t ∈ s <;> simp [piecewise, ht]
    rw [he]
    exact hf.piecewise hs hg
  | @lim f g _ _ ih hlim =>
    refine stronglyMeasurable_of_tendsto (f := fun n t => F t (f n t)) atTop ih
      (tendsto_pi_nhds.mpr ?_)
    exact fun t => ((hF t).tendsto _).comp (hlim t)

/-- The measure-theoretic step of 4.8(iii). Take X to be time L¹ and Y
to be continuous graph trajectories. For the exceptional values the output
may be assigned independently, with no continuity in either argument. -/
theorem Spectral.stronglyMeasurable_selector (h : Spectral D c)
    (F : Ioi (0 : ℝ) → X → Y)
    (hF : ∀ k, k.val ∉ D.exceptional → Continuous (F k))
    (hcont : ∀ x, ContinuousOn (fun k => F k x) {k | k.val ∉ D.exceptional})
    {N : Ioi (0 : ℝ) → X} (hN : StronglyMeasurable N) :
    StronglyMeasurable fun k => F k (N k) := by
  let S := {k : Ioi (0 : ℝ) | k.val ∉ D.exceptional}
  have hS : Sᶜ.Countable := by
    have hc := h.finite.countable.preimage
      (Subtype.val_injective : Function.Injective (@Subtype.val ℝ (· ∈ Ioi 0)))
    simpa only [S, compl_ofPred, not_not, preimage] using hc
  have hSm : MeasurableSet S := by simpa using hS.measurableSet.compl
  apply stronglyMeasurable_of_restrict_of_restrict_compl hSm
  · exact measurable_family (fun k : S => F k.val) (fun k => hF k.val k.property)
      (fun x => (continuousOn_iff_continuous_domRestrict.mp (hcont x)).stronglyMeasurable)
      (hN.comp_measurable measurable_subtypeVal)
  · have : Countable ↥(Sᶜ) := hS.to_subtype
    exact (continuousOn_empty _).stronglyMeasurable_of_countable_compl (Set.to_countable _)

end Measurability

end Gsqg.Exceptional

module

public import Gsqg.Plane.Local

/-!
# Localization of gradient blowup and the singular set

A bounded exterior contribution can neither account for divergence of
the gradient integral nor carry its growing supremum near the maximal
time. Compact confinement of the unbounded gradients produces a limiting
spatial point. The set of all such points is closed.
-/

@[expose] public section

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace Gsqg.Plane.Local

variable {α T B q : ℝ} {f : Data} {θ : ScalarPath} {u : VectorPath} {A : Set E}

theorem le_gradOn (f : Data) {x : E} (hx : x ∈ A) :
    ENNReal.ofReal ‖fderiv ℝ f x‖ ≤ gradOn A f :=
  le_iSup₂_of_le x hx le_rfl

theorem gradOn_le_gradSup (A : Set E) (f : Data) :
    gradOn A f ≤ Amplitude.gradSup f :=
  iSup₂_le fun x _ => le_iSup (fun y => ENNReal.ofReal ‖fderiv ℝ f y‖) x

theorem gradOn_ne_top (A : Set E) (f : Data) : gradOn A f ≠ ⊤ :=
  (lt_of_le_of_lt (gradOn_le_gradSup A f) (gradSup_ne_top f).lt_top).ne

theorem gradOn_mono {D : Set E} (h : A ⊆ D) (f : Data) : gradOn A f ≤ gradOn D f :=
  iSup₂_le fun _ hx => le_gradOn f (h hx)

/-- For sets contained in the closure of their interior, continuity
recovers even boundary values from the essential supremum. -/
theorem gradOn_eq_essSup (hA : MeasurableSet A) (hi : A ⊆ closure (interior A)) (f : Data) :
    gradOn A f = essSup (fun x => ENNReal.ofReal ‖fderiv ℝ f x‖) (volume.restrict A) := by
  let F := fun x => ENNReal.ofReal ‖fderiv ℝ f x‖
  let M := essSup F (volume.restrict A)
  have hc : ContinuousOn F A := ENNReal.continuous_ofReal.comp_continuousOn
    ((f.smooth 1).continuous_fderiv (by simp)).norm.continuousOn
  refine le_antisymm ?_ (essSup_le_of_ae_le _ ?_)
  · have hae : (fun x => max (F x) M) =ᵐ[volume.restrict A] fun _ => M := by
      filter_upwards [ENNReal.ae_le_essSup (μ := volume.restrict A) F] with x hx
      exact max_eq_right hx
    have he := Measure.eqOn_of_ae_eq hae (hc.sup (continuousOn_const (c := M)))
      continuousOn_const hi
    exact iSup₂_le fun _ hx => max_eq_right_iff.mp (he hx)
  · filter_upwards [ae_restrict_mem (μ := volume) hA] with x hx
    exact le_gradOn f hx

theorem gradOn_eq_eLpNorm (hA : IsOpen A) (f : Data) :
    gradOn A f = eLpNorm (fun x => ‖fderiv ℝ f x‖) ⊤ (volume.restrict A) := by
  have hc := ((f.smooth 1).continuous_fderiv (by simp)).norm
  rw [gradOn_eq_essSup hA.measurableSet (by rw [hA.interior_eq]; exact subset_closure),
    eLpNorm_exponent_top hc.aestronglyMeasurable, eLpNormEssSup]
  simp only [Real.eNorm_eq_ofReal (norm_nonneg _)]

theorem gradSup_le_max (hB : ∀ x ∉ A, ‖fderiv ℝ f x‖ ≤ B) :
    Amplitude.gradSup f ≤ max (ENNReal.ofReal B) (gradOn A f) := by
  refine iSup_le fun x => ?_
  by_cases hx : x ∈ A
  · exact (le_gradOn f hx).trans (le_max_right _ _)
  · exact (ENNReal.ofReal_le_ofReal (hB x hx)).trans (le_max_left _ _)

/-- If the gradient dominates the exterior bound, the local and global
suprema agree even when the local supremum is not attained. -/
theorem gradOn_eq_gradSup (hB : ∀ x ∉ A, ‖fderiv ℝ f x‖ ≤ B) (hg : max 0 B < grad f) :
    gradOn A f = Amplitude.gradSup f := by
  have hlt : ENNReal.ofReal B < Amplitude.gradSup f := by
    rw [gradSup_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (le_max_left _ _) hg)).mpr
      (lt_of_le_of_lt (le_max_right _ _) hg)
  exact le_antisymm (gradOn_le_gradSup _ _) ((le_max_iff.mp (gradSup_le_max hB)).resolve_left
    hlt.not_ge)

theorem eventually_gradOn_eq_gradSup (ha : 0 < α) (hb : α < 1) (hT : 0 < T)
    (h : Maximal α f θ u) (he : lifetime α f = ENNReal.ofReal T)
    (hB : ∀ t ∈ Ico 0 T, ∀ x ∉ A, ‖fderiv ℝ (θ t) x‖ ≤ B) :
    ∀ᶠ t in 𝓝[<] T, gradOn A (θ t) = Amplitude.gradSup (θ t) := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hT),
    (tendsto_gradient ha hb hT h he).eventually (eventually_gt_atTop (max 0 B))] with t ht ht' hg
  exact gradOn_eq_gradSup (hB t ⟨le_of_lt ht', ht⟩) hg

theorem tendsto_gradOn (ha : 0 < α) (hb : α < 1) (hT : 0 < T)
    (h : Maximal α f θ u) (he : lifetime α f = ENNReal.ofReal T)
    (hB : ∀ t ∈ Ico 0 T, ∀ x ∉ A, ‖fderiv ℝ (θ t) x‖ ≤ B) :
    Tendsto (fun t => gradOn A (θ t)) (𝓝[<] T) (𝓝 ⊤) := by
  refine (ENNReal.tendsto_ofReal_atTop.comp (tendsto_gradient ha hb hT h he)).congr' ?_
  filter_upwards [eventually_gradOn_eq_gradSup ha hb hT h he hB] with t ht
  exact ((ht.trans (gradSup_eq _))).symm

/-- A bounded exterior contributes at most a finite constant on `[0,T)`. -/
theorem localized_gradient_power (ha : 0 < α) (hb : α < 1) (hT : 0 < T)
    (h : Maximal α f θ u) (he : lifetime α f = ENNReal.ofReal T)
    (hB : ∀ t ∈ Ico 0 T, ∀ x ∉ A, ‖fderiv ℝ (θ t) x‖ ≤ B) (hq : α ≤ q) :
    (∫⁻ t in Ico 0 T, gradOn A (θ t) ^ q) = ⊤ := by
  by_contra hn
  have hq' := ha.le.trans hq
  have hl : (∫⁻ t in Ico 0 T, Amplitude.gradSup (θ t) ^ q) ≤
      ∫⁻ t in Ico 0 T, (ENNReal.ofReal B) ^ q + gradOn A (θ t) ^ q := by
    apply setLIntegral_mono' measurableSet_Ico
    intro t ht
    rcases le_max_iff.mp (gradSup_le_max (hB t ht)) with h₁ | h₂
    · exact (ENNReal.rpow_le_rpow h₁ hq').trans (le_add_of_nonneg_right zero_le)
    · exact (ENNReal.rpow_le_rpow h₂ hq').trans (le_add_of_nonneg_left zero_le)
  rw [gradient_power_blowup ha hb hT h he hq, lintegral_add_left measurable_const,
    setLIntegral_const] at hl
  exact (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg hq' ENNReal.ofReal_ne_top) measure_Ico_lt_top,
    lt_of_le_of_ne le_top hn⟩).not_ge hl

theorem localized_gradient (ha : 0 < α) (hb : α < 1) (hT : 0 < T)
    (h : Maximal α f θ u) (he : lifetime α f = ENNReal.ofReal T)
    (hB : ∀ t ∈ Ico 0 T, ∀ x ∉ A, ‖fderiv ℝ (θ t) x‖ ≤ B) :
    (∫⁻ t in Ico 0 T, gradOn A (θ t)) = ⊤ := by
  simpa only [ENNReal.rpow_one] using localized_gradient_power ha hb hT h he hB hb.le

/-- On open sets the localized divergence is divergence of the actual
Lebesgue essential supremum. -/
theorem localized_eLpNorm_power (ha : 0 < α) (hb : α < 1) (hT : 0 < T)
    (h : Maximal α f θ u) (he : lifetime α f = ENNReal.ofReal T)
    (hB : ∀ t ∈ Ico 0 T, ∀ x ∉ A, ‖fderiv ℝ (θ t) x‖ ≤ B) (hq : α ≤ q) (hA : IsOpen A) :
    (∫⁻ t in Ico 0 T, eLpNorm (fun x => ‖fderiv ℝ (θ t) x‖) ⊤ (volume.restrict A) ^ q) = ⊤ := by
  simp_rw [← gradOn_eq_eLpNorm hA]
  exact localized_gradient_power ha hb hT h he hB hq

/-- Points approached by diverging gradients at times tending to `T`
from below. The spatial points may vary along the sequence. -/
def singularSet (T : ℝ) (θ : ScalarPath) : Set E :=
  {x | ∃ t : ℕ → ℝ, ∃ z : ℕ → E, (∀ n, t n ∈ Ico 0 T) ∧
    Tendsto t atTop (𝓝[<] T) ∧ Tendsto z atTop (𝓝 x) ∧
    Tendsto (fun n => ‖fderiv ℝ (θ (t n)) (z n)‖) atTop atTop}

private theorem approach_endpoint {t : ℕ → ℝ}
    (ht : ∀ n, t n ∈ Ico 0 T) (hs : ∀ n : ℕ, T - 1 / ((n : ℝ) + 1) < t n) :
    Tendsto t atTop (𝓝[<] T) := by
  have hl : Tendsto (fun n : ℕ => T - 1 / ((n : ℝ) + 1)) atTop (𝓝 T) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := T)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le hl
    tendsto_const_nhds (fun n => (hs n).le) (fun n => (ht n).2.le),
    Eventually.of_forall fun n => (ht n).2⟩

/-- A singular point sees arbitrarily large gradients in every spatial
neighborhood and every final time interval. -/
theorem mem_singularSet_iff {x : E} :
    x ∈ singularSet T θ ↔ ∀ s < T, ∀ M : ℝ, x ∈ closure
      {y | ∃ t ∈ Ico 0 T, s < t ∧ M < ‖fderiv ℝ (θ t) y‖} := by
  constructor
  · rintro ⟨t, z, ht, ht', hz, hg⟩ s hs M
    refine isClosed_closure.mem_of_tendsto hz ?_
    filter_upwards [ht'.eventually (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hs)),
      hg.eventually (eventually_gt_atTop M)] with n hn hgn
    exact subset_closure ⟨t n, ht n, hn, hgn⟩
  · intro h
    have hseq (n : ℕ) : ∃ (t : ℝ) (z : E), t ∈ Ico 0 T ∧
        T - 1 / ((n : ℝ) + 1) < t ∧ dist x z < 1 / ((n : ℝ) + 1) ∧
        (n : ℝ) < ‖fderiv ℝ (θ t) z‖ := by
      have hp : 0 < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨z, ⟨t, ht, hl, hg⟩, hd⟩ := Metric.mem_closure_iff.mp
        (h _ (sub_lt_self T hp) n) _ hp
      exact ⟨t, z, ht, hl, hd, hg⟩
    choose t z ht hl hd hg using hseq
    refine ⟨t, z, ht, approach_endpoint ht hl, Metric.tendsto_nhds.mpr ?_,
      tendsto_atTop_mono (fun n => (hg n).le) tendsto_natCast_atTop_atTop⟩
    intro ε hε
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds hε)]
      with n hn
    exact (dist_comm _ _).trans_lt ((hd n).trans hn)

theorem isClosed_singularSet (T : ℝ) (θ : ScalarPath) : IsClosed (singularSet T θ) := by
  have he : singularSet T θ = ⋂ s < T, ⋂ M : ℝ, closure
      {y | ∃ t ∈ Ico 0 T, s < t ∧ M < ‖fderiv ℝ (θ t) y‖} := by
    ext x
    simp only [mem_singularSet_iff, Set.mem_iInter]
  rw [he]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_closure

theorem singularSet_subset_closure
    (hB : ∀ t ∈ Ico 0 T, ∀ x ∉ A, ‖fderiv ℝ (θ t) x‖ ≤ B) :
    singularSet T θ ⊆ closure A := by
  rintro x ⟨t, z, ht, _, hz, hg⟩
  refine isClosed_closure.mem_of_tendsto hz ?_
  filter_upwards [hg.eventually (eventually_gt_atTop B)] with n hn
  apply subset_closure
  by_contra h'
  exact hn.not_ge (hB _ (ht n) _ h')

theorem isCompact_singularSet
    (hB : ∀ t ∈ Ico 0 T, ∀ x ∉ A, ‖fderiv ℝ (θ t) x‖ ≤ B) (hA : IsCompact A) :
    IsCompact (singularSet T θ) :=
  hA.closure.of_isClosed_subset (isClosed_singularSet _ _) (singularSet_subset_closure hB)

/-- Compact confinement is needed only for times sufficiently close to
the endpoint. Select gradients above all exterior bounds before taking
the spatial subsequence. -/
theorem singularSet_nonempty_of_tendsto (hT : 0 < T)
    (hg : Tendsto (fun t => grad (θ t)) (𝓝[<] T) atTop)
    (hB : ∀ᶠ t in 𝓝[<] T, ∀ x ∉ A, ‖fderiv ℝ (θ t) x‖ ≤ B) (hA : IsCompact A) :
    (singularSet T θ).Nonempty := by
  have hseq (n : ℕ) : ∃ (t : ℝ) (z : E), t ∈ Ico 0 T ∧
      T - 1 / ((n : ℝ) + 1) < t ∧ z ∈ A ∧ (n : ℝ) < ‖fderiv ℝ (θ t) z‖ := by
    have hnear : ∀ᶠ t in 𝓝[<] T, T - 1 / ((n : ℝ) + 1) < t :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (sub_lt_self T (by positivity)))
    have hpos : ∀ᶠ t in 𝓝[<] T, 0 < t :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hT)
    have hlt : ∀ᶠ t in 𝓝[<] T, t < T := self_mem_nhdsWithin
    obtain ⟨t, ht, h₁, h₂, h₃, h₄⟩ := (hnear.and (hpos.and (hlt.and (hB.and
      (hg.eventually (eventually_gt_atTop (max B (n : ℝ)))))))).exists
    have hz : ∃ z, max B (n : ℝ) < ‖fderiv ℝ (θ t) z‖ := by
      by_contra! hn
      exact h₄.not_ge (grad_le ((Nat.cast_nonneg n).trans (le_max_right _ _)) hn)
    obtain ⟨z, hz⟩ := hz
    refine ⟨t, z, ⟨h₁.le, h₂⟩, ht, ?_, (le_max_right _ _).trans_lt hz⟩
    by_contra hn
    exact hz.not_ge ((h₃ z hn).trans (le_max_left _ _))
  choose t z ht hl hz hd using hseq
  obtain ⟨x, _, φ, hφ, hx⟩ := hA.tendsto_subseq hz
  have hgrad : Tendsto (fun n => ‖fderiv ℝ (θ (t n)) (z n)‖) atTop atTop :=
    tendsto_atTop_mono (fun n => (hd n).le) tendsto_natCast_atTop_atTop
  exact ⟨x, t ∘ φ, z ∘ φ, fun n => ht (φ n), (approach_endpoint ht hl).comp hφ.tendsto_atTop,
    hx, hgrad.comp hφ.tendsto_atTop⟩

theorem singularSet_nonempty (ha : 0 < α) (hb : α < 1) (hT : 0 < T)
    (h : Maximal α f θ u) (he : lifetime α f = ENNReal.ofReal T)
    (hB : ∀ t ∈ Ico 0 T, ∀ x ∉ A, ‖fderiv ℝ (θ t) x‖ ≤ B) (hA : IsCompact A) :
    (singularSet T θ).Nonempty := by
  refine singularSet_nonempty_of_tendsto (B := B) hT (tendsto_gradient ha hb hT h he) ?_ hA
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hT)] with t ht ht'
  exact hB t ⟨le_of_lt ht', ht⟩

/-- The center of the confining ball may move, and only its limit is
used to locate the singular set. -/
theorem singularSet_subset_of_eventually {X : ℝ → E} {x : E} {r : ℝ}
    (hX : Tendsto X (𝓝[<] T) (𝓝 x))
    (hB : ∀ᶠ t in 𝓝[<] T, ∀ y, r < ‖y - X t‖ → ‖fderiv ℝ (θ t) y‖ ≤ B) :
    singularSet T θ ⊆ Metric.closedBall x r := by
  rintro y ⟨t, z, _, ht, hz, hg⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  by_contra! hr
  have hn := (hz.sub (hX.comp ht)).norm
  obtain ⟨n, h₁, h₂, h₃⟩ := ((ht.eventually hB).and
    ((hn.eventually (Ioi_mem_nhds hr)).and (hg.eventually (eventually_gt_atTop B)))).exists
  exact h₃.not_ge (h₁ _ h₂)

theorem singularSet_subset (hT : 0 < T) {X : ℝ → E} {x : E} {r : ℝ}
    (hX : Tendsto X (𝓝[<] T) (𝓝 x))
    (hB : ∀ t ∈ Ico 0 T, ∀ y, r < ‖y - X t‖ → ‖fderiv ℝ (θ t) y‖ ≤ B) :
    singularSet T θ ⊆ Metric.closedBall x r := by
  refine singularSet_subset_of_eventually (B := B) hX ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hT)] with t ht ht'
  exact hB t ⟨le_of_lt ht', ht⟩

end Gsqg.Plane.Local

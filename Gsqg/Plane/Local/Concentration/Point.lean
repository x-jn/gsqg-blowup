module

public import Gsqg.Plane.Local.Concentration

/-!
# A single point carrying the critical integral

For compact confinement, the critical gradient integral diverges on
every neighborhood of at least one fixed singular point. The point is
chosen independently of the neighborhood and of the larger exponent.
-/

@[expose] public section

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace Gsqg.Plane.Local

variable {α T B q : ℝ} {f : Data} {θ : ScalarPath} {u : VectorPath} {A : Set E}

theorem norm_fderiv_le_gradOn (f : Data) {x : E} (hx : x ∈ A) :
    ‖fderiv ℝ f x‖ ≤ (gradOn A f).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal (gradOn_ne_top _ _)).mp (le_gradOn f hx)

theorem gradOn_le {M : ℝ} (hM : 0 ≤ M) (h : ∀ x ∈ A, ‖fderiv ℝ f x‖ ≤ M) :
    (gradOn A f).toReal ≤ M := by
  have hu : gradOn A f ≤ ENNReal.ofReal M :=
    iSup₂_le fun x hx => ENNReal.ofReal_le_ofReal (h x hx)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hu).trans_eq (ENNReal.toReal_ofReal hM)

theorem gradOn_le_grad_sub_add (A : Set E) (f g : Data) :
    (gradOn A f).toReal ≤ grad (f - g) + (gradOn A g).toReal := by
  refine gradOn_le (add_nonneg (grad_nonneg _) ENNReal.toReal_nonneg) fun x hx => ?_
  have h := norm_fderiv_le_grad (f - g) x
  change ‖fderiv ℝ ((f : E → ℝ) - (g : E → ℝ)) x‖ ≤ _ at h
  rw [fderiv_sub (f.differentiable x) (g.differentiable x)] at h
  exact (norm_le_norm_sub_add _ _).trans (add_le_add h (norm_fderiv_le_gradOn g hx))

/-- Domain-independent continuity on Schwartz space, including unbounded
sets with no compactness or boundary regularity. -/
theorem continuous_gradOn (A : Set E) : Continuous (gradOn A) := by
  have hzero : grad 0 = 0 := by simp [grad]
  have hc : Continuous fun f => (gradOn A f).toReal := by
    refine continuous_iff_continuousAt.mpr fun f => ?_
    have hl : Tendsto (fun g => (gradOn A f).toReal - grad (f - g)) (𝓝 f)
        (𝓝 (gradOn A f).toReal) := by
      simpa only [Function.comp_def, id_eq, Pi.sub_apply, sub_self, hzero, sub_zero] using!
        ((continuous_const (y := (gradOn A f).toReal)).sub
          (continuous_grad.comp ((continuous_const (y := f)).sub continuous_id))).tendsto f
    have hu : Tendsto (fun g => grad (g - f) + (gradOn A f).toReal) (𝓝 f)
        (𝓝 (gradOn A f).toReal) := by
      simpa only [Function.comp_def, id_eq, Pi.sub_apply, Pi.add_apply, sub_self, hzero, zero_add] using!
        ((continuous_grad.comp (continuous_id.sub (continuous_const (y := f)))).add
          (continuous_const (y := (gradOn A f).toReal))).tendsto f
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu (fun g => ?_)
      (fun g => gradOn_le_grad_sub_add A g f)
    exact sub_le_iff_le_add'.mpr (gradOn_le_grad_sub_add A f g)
  exact (ENNReal.continuous_ofReal.comp hc).congr fun f =>
    ENNReal.ofReal_toReal (gradOn_ne_top _ _)

private theorem continuousOn_before_endpoint (hT : 0 < T) (h : Maximal α f θ u)
    (he : lifetime α f = ENNReal.ofReal T) : ContinuousOn θ (Ico 0 T) := by
  intro t ht
  obtain ⟨S, hs, hst⟩ := exists_between ht.2
  have hc := (regular_before h hT he S (ht.1.trans_lt hs) hst).decay t ⟨ht.1, hs.le⟩
  refine hc.mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs)]
    with t ht ht'
  exact ⟨ht.1, le_of_lt ht'⟩

/-- Finiteness on a union uses the measurability just proved. -/
theorem gradOn_integral_union_ne_top {D : Set E}
    (hc : ContinuousOn θ (Ico 0 T)) (hq : 0 ≤ q)
    (ha : (∫⁻ t in Ico 0 T, gradOn A (θ t) ^ q) ≠ ⊤)
    (hd : (∫⁻ t in Ico 0 T, gradOn D (θ t) ^ q) ≠ ⊤) :
    (∫⁻ t in Ico 0 T, gradOn (A ∪ D) (θ t) ^ q) ≠ ⊤ := by
  have hm : AEMeasurable (fun t => gradOn A (θ t) ^ q) (volume.restrict (Ico 0 T)) :=
    (ENNReal.continuous_rpow_const.comp_continuousOn
      ((continuous_gradOn A).comp_continuousOn hc)).aemeasurable measurableSet_Ico
  have hl : (∫⁻ t in Ico 0 T, gradOn (A ∪ D) (θ t) ^ q) ≤
      ∫⁻ t in Ico 0 T, gradOn A (θ t) ^ q + gradOn D (θ t) ^ q := by
    refine lintegral_mono fun t => ?_
    have hb : gradOn (A ∪ D) (θ t) ≤ max (gradOn A (θ t)) (gradOn D (θ t)) := by
      refine iSup₂_le fun x hx => ?_
      rcases hx with hx | hx
      · exact (le_gradOn _ hx).trans (le_max_left _ _)
      · exact (le_gradOn _ hx).trans (le_max_right _ _)
    rcases le_max_iff.mp hb with h | h
    · exact (ENNReal.rpow_le_rpow h hq).trans (le_add_of_nonneg_right zero_le)
    · exact (ENNReal.rpow_le_rpow h hq).trans (le_add_of_nonneg_left zero_le)
  rw [lintegral_add_left' hm] at hl
  exact (hl.trans_lt (ENNReal.add_lt_top.mpr ⟨ha.lt_top, hd.lt_top⟩)).ne

/-- One point witnesses divergence for every open neighborhood. -/
theorem exists_critical_gradient_point (ha : 0 < α) (hb : α < 1) (hT : 0 < T)
    (h : Maximal α f θ u) (he : lifetime α f = ENNReal.ofReal T)
    (hB : ∀ t ∈ Ico 0 T, ∀ x ∉ A, ‖fderiv ℝ (θ t) x‖ ≤ B) (hA : IsCompact A) :
    ∃ x ∈ A, ∀ U : Set E, IsOpen U → x ∈ U →
      (∫⁻ t in Ico 0 T, gradOn U (θ t) ^ α) = ⊤ := by
  by_contra hn
  suffices (∫⁻ t in Ico 0 T, gradOn A (θ t) ^ α) ≠ ⊤ from
    this (localized_gradient_power ha hb hT h he hB le_rfl)
  refine hA.induction_on (p := fun D => (∫⁻ t in Ico 0 T, gradOn D (θ t) ^ α) ≠ ⊤)
    ?_ ?_ ?_ ?_
  · simp [gradOn, ENNReal.zero_rpow_of_pos ha]
  · intro U V huv hv
    exact ((lintegral_mono (fun t => ENNReal.rpow_le_rpow
      (gradOn_mono huv (θ t)) ha.le)).trans_lt hv.lt_top).ne
  · exact fun _ _ => gradOn_integral_union_ne_top (continuousOn_before_endpoint hT h he) ha.le
  · intro x hx
    have hl : ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
        (∫⁻ t in Ico 0 T, gradOn U (θ t) ^ α) ≠ ⊤ := by
      by_contra! hlocal
      exact hn ⟨x, hx, hlocal⟩
    obtain ⟨U, hu, hx, hfin⟩ := hl
    exact ⟨U, mem_nhdsWithin_of_mem_nhds (hu.mem_nhds hx), hfin⟩

theorem gradOn_power_top_of_le (ha : 0 ≤ α) (hq : α ≤ q)
    (h : (∫⁻ t in Ico 0 T, gradOn A (θ t) ^ α) = ⊤) :
    (∫⁻ t in Ico 0 T, gradOn A (θ t) ^ q) = ⊤ := by
  by_contra hn
  have hl : (∫⁻ t in Ico 0 T, gradOn A (θ t) ^ α) ≤
      ∫⁻ t in Ico 0 T, (1 : ℝ≥0∞) + gradOn A (θ t) ^ q := by
    refine lintegral_mono fun t => ?_
    rcases le_total (gradOn A (θ t)) 1 with ht | ht
    · exact (ENNReal.rpow_le_one ht ha).trans (le_add_of_nonneg_right zero_le)
    · exact (ENNReal.rpow_le_rpow_of_exponent_le ht hq).trans (le_add_of_nonneg_left zero_le_one)
  rw [h, lintegral_add_left measurable_const, setLIntegral_const, one_mul] at hl
  exact (ENNReal.add_lt_top.mpr ⟨measure_Ico_lt_top, lt_of_le_of_ne le_top hn⟩).not_ge hl

theorem gradOn_power_ne_top_of_bound (hq : 0 ≤ q)
    (hB : ∀ t ∈ Ico 0 T, ∀ x ∈ A, ‖fderiv ℝ (θ t) x‖ ≤ B) :
    (∫⁻ t in Ico 0 T, gradOn A (θ t) ^ q) ≠ ⊤ := by
  have hl : (∫⁻ t in Ico 0 T, gradOn A (θ t) ^ q) ≤
      ∫⁻ _t in Ico 0 T, ENNReal.ofReal B ^ q := by
    refine setLIntegral_mono' measurableSet_Ico fun t ht => ENNReal.rpow_le_rpow ?_ hq
    exact iSup₂_le fun x hx => ENNReal.ofReal_le_ofReal (hB t ht x hx)
  rw [setLIntegral_const] at hl
  exact (hl.trans_lt (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg hq ENNReal.ofReal_ne_top) measure_Ico_lt_top)).ne

/-- At a point with divergent gradient integral on each neighborhood,
the gradients become unbounded arbitrarily late and arbitrarily close. -/
theorem singular_of_local_gradient_power {x : E} (hq : 0 ≤ q) (hT : 0 < T)
    (h : Maximal α f θ u) (he : lifetime α f = ENNReal.ofReal T)
    (hd : ∀ U : Set E, IsOpen U → x ∈ U →
      (∫⁻ t in Ico 0 T, gradOn U (θ t) ^ q) = ⊤) :
    x ∈ singularSet T θ := by
  refine mem_singularSet_iff.mpr fun s hs M => ?_
  by_contra hx
  let D := {y | ∃ t ∈ Ico 0 T, s < t ∧ M < ‖fderiv ℝ (θ t) y‖}
  obtain ⟨S, hS, hst⟩ := exists_between (max_lt hT hs)
  have hc := continuous_grad.comp_continuousOn
    (regular_before h hT he S ((le_max_left _ _).trans_lt hS) hst).decay
  obtain ⟨L, hL⟩ := (isCompact_Icc.image_of_continuousOn hc).bddAbove
  refine gradOn_power_ne_top_of_bound (B := max L M) hq ?_
    (hd (closure D)ᶜ isClosed_closure.isOpen_compl hx)
  intro t ht y hy
  rcases le_or_gt t S with ht' | ht'
  · exact (norm_fderiv_le_grad (θ t) y).trans
      ((hL ⟨t, ⟨ht.1, ht'⟩, rfl⟩).trans (le_max_left _ _))
  · refine le_trans (le_of_not_gt fun hgrad => hy (subset_closure ?_)) (le_max_right _ _)
    exact ⟨t, ht, ((le_max_right _ _).trans_lt hS).trans ht', hgrad⟩

/-- A fixed singular point simultaneously witnesses divergence of every
gradient power at least `α` on every open neighborhood in the true spatial
Lebesgue `L∞` norm. -/
theorem exists_singular_eLpNorm_point (ha : 0 < α) (hb : α < 1) (hT : 0 < T)
    (h : Maximal α f θ u) (he : lifetime α f = ENNReal.ofReal T)
    (hB : ∀ t ∈ Ico 0 T, ∀ x ∉ A, ‖fderiv ℝ (θ t) x‖ ≤ B) (hA : IsCompact A) :
    ∃ x ∈ A, x ∈ singularSet T θ ∧ ∀ U : Set E, IsOpen U → x ∈ U → ∀ q : ℝ, α ≤ q →
      (∫⁻ t in Ico 0 T, eLpNorm (fun y => ‖fderiv ℝ (θ t) y‖) ⊤ (volume.restrict U) ^ q) = ⊤ := by
  obtain ⟨x, hx, hd⟩ := exists_critical_gradient_point ha hb hT h he hB hA
  refine ⟨x, hx, singular_of_local_gradient_power ha.le hT h he hd, fun U hu hxu q hq => ?_⟩
  simp_rw [← gradOn_eq_eLpNorm hu]
  exact gradOn_power_top_of_le ha.le hq (hd U hu hxu)

/-- An exterior bound needed only near the terminal time can be made
uniform on the whole past interval by regularity before that time. -/
theorem bound_exterior_of_eventually (hT : 0 < T)
    (h : Maximal α f θ u) (he : lifetime α f = ENNReal.ofReal T)
    (hB : ∀ᶠ t in 𝓝[<] T, ∀ y ∉ A, ‖fderiv ℝ (θ t) y‖ ≤ B) :
    ∃ L : ℝ, ∀ t ∈ Ico 0 T, ∀ y ∉ A, ‖fderiv ℝ (θ t) y‖ ≤ L := by
  obtain ⟨s, hs, hb⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hB
  obtain ⟨S, hS, hst⟩ := exists_between (max_lt hT hs)
  have hc := continuous_grad.comp_continuousOn
    (regular_before h hT he S ((le_max_left _ _).trans_lt hS) hst).decay
  obtain ⟨L, hL⟩ := (isCompact_Icc.image_of_continuousOn hc).bddAbove
  refine ⟨max L B, fun t ht y hy => ?_⟩
  rcases le_or_gt t S with ht' | ht'
  · exact (norm_fderiv_le_grad (θ t) y).trans
      ((hL ⟨t, ⟨ht.1, ht'⟩, rfl⟩).trans (le_max_left _ _))
  · exact (hb (show t ∈ Ioo s T from ⟨((le_max_right _ _).trans_lt hS).trans ht', ht.2⟩)
      y hy).trans (le_max_right _ _)

/-- A moving center confines a single singular point carrying all
critical and supercritical integrals to the limiting closed ball. No
assumption on the center away from the terminal time is needed. -/
theorem exists_moving_singular_point (ha : 0 < α) (hb : α < 1) (hT : 0 < T)
    (h : Maximal α f θ u) (he : lifetime α f = ENNReal.ofReal T)
    {X : ℝ → E} {x : E} {r : ℝ}
    (hX : Tendsto X (𝓝[<] T) (𝓝 x))
    (hB : ∀ᶠ t in 𝓝[<] T, ∀ y, r < ‖y - X t‖ → ‖fderiv ℝ (θ t) y‖ ≤ B) :
    ∃ z ∈ Metric.closedBall x r, z ∈ singularSet T θ ∧
      ∀ U : Set E, IsOpen U → z ∈ U → ∀ q : ℝ, α ≤ q →
        (∫⁻ t in Ico 0 T, eLpNorm (fun y => ‖fderiv ℝ (θ t) y‖) ⊤
          (volume.restrict U) ^ q) = ⊤ := by
  have hfix : ∀ᶠ t in 𝓝[<] T, ∀ y ∉ Metric.closedBall x (r + 1),
      ‖fderiv ℝ (θ t) y‖ ≤ B := by
    filter_upwards [hB, Metric.tendsto_nhds.mp hX 1 zero_lt_one] with t ht hx
    intro y hy
    apply ht y
    rw [← dist_eq_norm]
    rw [Metric.mem_closedBall, not_le] at hy
    linarith [dist_triangle y (X t) x]
  obtain ⟨L, hL⟩ := bound_exterior_of_eventually hT h he hfix
  obtain ⟨z, _, hz, hd⟩ := exists_singular_eLpNorm_point ha hb hT h he hL
    (isCompact_closedBall x (r + 1))
  exact ⟨z, singularSet_subset_of_eventually hX hB hz, hz, hd⟩

end Gsqg.Plane.Local

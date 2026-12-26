module

public import Gsqg.Plane.Local.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Tactic.Linarith

/-!
# Gluing planar solutions and restarting inside the common lifespan

Adapted from Jianuo Xu's `Gsqg.Lifetime`. The scalar is continuous in the
Schwartz topology. Compactness of the closed time interval gives control of
the seminorms needed to restart before an endpoint.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff ENNReal Topology

namespace Gsqg.Plane.Local

variable {α s S T : ℝ} {f : Data} {θ ψ : ScalarPath} {u v : VectorPath}

/-- Restriction preserves the one-sided transport equation at the new endpoint. -/
theorem restrict (h : Solves α f S θ u) (hs : 0 < s) (hsS : s ≤ S) :
    Solves α f s θ u := by
  have hi : Icc 0 s ⊆ Icc 0 S := Icc_subset_Icc_right hsS
  exact ⟨hs, h.initial, h.decay.mono hi,
    h.smooth.mono (prod_mono_left hi), h.velocitySmooth.mono (prod_mono_left hi),
    fun t ht => h.law t (hi ht), fun t ht x => (h.transport t (hi ht) x).mono hi⟩

theorem congr (h : Solves α f S θ u) (hθ : EqOn ψ θ (Icc 0 S)) (hu : EqOn v u (Icc 0 S)) :
    Solves α f S ψ v where
  positive := h.positive
  initial := (hθ (left_mem_Icc.mpr h.positive.le)).trans h.initial
  decay := h.decay.congr hθ
  smooth := h.smooth.congr fun p hp => by rw [hθ hp.1]
  velocitySmooth := h.velocitySmooth.congr fun p hp => congrFun (hu hp.1) p.2
  law t ht := by rw [hθ ht, hu ht]; exact h.law t ht
  transport t ht x := by
    rw [hθ ht, hu ht]
    exact (h.transport t ht x).congr_of_mem (fun _ hr => by rw [hθ hr]) ht

theorem closed_positive (h : ExistsThrough α f S) : 0 < S := by
  obtain ⟨_, _, h⟩ := h
  exact h.positive

theorem closed_le_lifetime (h : ExistsThrough α f S) :
    ENNReal.ofReal S ≤ lifetime α f :=
  le_iSup₂ (f := fun R (_ : ExistsThrough α f R) => ENNReal.ofReal R) S h

/-- The supremum provides a *longer* interval whenever S is strictly below it.
This holds also for infinite lifetime and needs no continuation estimate. -/
theorem lt_lifetime_iff :
    ENNReal.ofReal S < lifetime α f ↔ ∃ T : ℝ, S < T ∧ ExistsThrough α f T := by
  constructor
  · intro h
    obtain ⟨T, ht⟩ := lt_iSup_iff.mp h
    obtain ⟨hT, hst⟩ := lt_iSup_iff.mp ht
    exact ⟨T, (ENNReal.ofReal_lt_ofReal_iff (closed_positive hT)).mp hst, hT⟩
  · rintro ⟨T, hst, hT⟩
    exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (closed_positive hT)).mpr hst)
      (closed_le_lifetime hT)

theorem positive_iff :
    0 < lifetime α f ↔ ∃ T : ℝ, ExistsThrough α f T := by
  constructor
  · intro h
    obtain ⟨T, _, hT⟩ := (lt_lifetime_iff (S := 0)).mp (by simpa using h)
    exact ⟨T, hT⟩
  · rintro ⟨T, hT⟩
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (closed_positive hT)) (closed_le_lifetime hT)

theorem closed_of_lt_lifetime (hs : 0 < S) (hl : ENNReal.ofReal S < lifetime α f) :
    ExistsThrough α f S := by
  obtain ⟨T, hst, θ, u, h⟩ := lt_lifetime_iff.mp hl
  exact ⟨θ, u, restrict h hs hst.le⟩

theorem lifetime_le_of_not_closed (hs : 0 < S) (h : ¬ExistsThrough α f S) :
    lifetime α f ≤ ENNReal.ofReal S :=
  le_of_not_gt fun hlt => h (closed_of_lt_lifetime hs hlt)

/-- A regular endpoint is always strictly earlier than the lifetime. -/
theorem not_closed_iff (h : Maximal α f θ u) (hs : 0 < S) :
    ¬ExistsThrough α f S ↔ lifetime α f ≤ ENNReal.ofReal S :=
  ⟨lifetime_le_of_not_closed hs, fun hl hc => (not_lt.mpr hl) (h.extendible S hc)⟩

theorem closed_iff (h : Maximal α f θ u) (hs : 0 < S) :
    ExistsThrough α f S ↔ ENNReal.ofReal S < lifetime α f :=
  ⟨h.extendible S, closed_of_lt_lifetime hs⟩

theorem lifetime_eq (h : Maximal α f θ u) (hT : 0 < T)
    (hl : ∀ s : ℝ, 0 < s → s < T → ExistsThrough α f s)
    (hc : ¬ExistsThrough α f T) : lifetime α f = ENNReal.ofReal T := by
  refine le_antisymm (lifetime_le_of_not_closed hT hc) (le_of_not_gt ?_)
  intro hlt
  have hn := (hlt.trans ENNReal.ofReal_lt_top).ne
  have ht := ENNReal.toReal_pos h.positive.ne' hn
  have he := ENNReal.ofReal_toReal hn
  have hs := hl _ ht ((ENNReal.ofReal_lt_ofReal_iff hT).mp (he.trans_lt hlt))
  exact (h.extendible _ hs).ne he

/-- Uniqueness is only required when the two closed endpoints are equal. -/
def UniqueClosed (α : ℝ) : Prop :=
  ∀ {f : Data} {S : ℝ} {θ ψ : ScalarPath} {u v : VectorPath},
    Solves α f S θ u → Solves α f S ψ v →
    EqOn θ ψ (Icc 0 S) ∧ EqOn u v (Icc 0 S)

theorem agree (hu : UniqueClosed α) (h : Solves α f S θ u) (k : Solves α f T ψ v)
    (hs : s ∈ Icc 0 S) (ht : s ∈ Icc 0 T) : θ s = ψ s ∧ u s = v s := by
  have hp := lt_min h.positive k.positive
  have hmem : s ∈ Icc 0 (min S T) := ⟨hs.1, le_min hs.2 ht.2⟩
  have H := hu (restrict h hp (min_le_left ..)) (restrict k hp (min_le_right ..))
  exact ⟨H.1 hmem, H.2 hmem⟩

/-- The compatible family of *all* closed solutions glues by pointwise choice.
Smoothness follows by equality on each closed subinterval. -/
theorem glue (hu : UniqueClosed α) (f : Data) :
    ∃ θ u, ∀ S ψ v, Solves α f S ψ v →
      EqOn ψ θ (Icc 0 S) ∧ EqOn v u (Icc 0 S) := by
  classical
  let P := fun (t : ℝ) (w : Data × (E → E)) =>
    ∃ S ψ v, Solves α f S ψ v ∧ t ∈ Icc 0 S ∧ ψ t = w.1 ∧ v t = w.2
  let W := fun t => Classical.epsilon (P t)
  refine ⟨fun t => (W t).1, fun t => (W t).2, ?_⟩
  intro S ψ v h
  have H : ∀ t ∈ Icc 0 S, ψ t = (W t).1 ∧ v t = (W t).2 := by
    intro t ht
    have hw : P t (W t) := Classical.epsilon_spec ⟨(ψ t, v t), S, ψ, v, h, ht, rfl, rfl⟩
    obtain ⟨T, χ, w, k, ht', hχ, hw⟩ := hw
    have ha := agree hu h k ht ht'
    exact ⟨ha.1.trans hχ, ha.2.trans hw⟩
  exact ⟨fun _ ht => (H _ ht).1, fun _ ht => (H _ ht).2⟩

/-- Order-theoretic assembly after establishing strict extension analytically. -/
theorem maximal_of_extension (hu : UniqueClosed α) (h0 : ∃ S, ExistsThrough α f S)
    (he : ∀ S, ExistsThrough α f S → ∃ T, S < T ∧ ExistsThrough α f T) :
    ∃ θ u, Maximal α f θ u := by
  obtain ⟨θ, u, h⟩ := glue hu f
  refine ⟨θ, u, positive_iff.mpr h0, ?_, fun S hc => lt_lifetime_iff.mpr (he S hc), h⟩
  intro S hS hl
  obtain ⟨ψ, v, k⟩ := closed_of_lt_lifetime hS hl
  exact congr k (h S ψ v k).1.symm (h S ψ v k).2.symm

theorem maximal_unique (h : Maximal α f θ u) (k : Maximal α f ψ v)
    (hs : 0 ≤ s) (hl : ENNReal.ofReal s < lifetime α f) :
    θ s = ψ s ∧ u s = v s := by
  obtain ⟨T, hst, hT⟩ := lt_lifetime_iff.mp hl
  have hm : s ∈ Icc 0 T := ⟨hs, hst.le⟩
  have hk := k.unique T θ u (h.solves T (closed_positive hT) (h.extendible T hT))
  exact ⟨hk.1 hm, hk.2 hm⟩

/-- The equations without a choice of time origin. -/
private structure OnInterval (α : ℝ) (I : Set ℝ) (θ : ScalarPath) (u : VectorPath) : Prop where
  decay : ContinuousOn θ I
  smooth : ContDiffOn ℝ ∞ (fun p : ℝ × E => θ p.1 p.2) (I ×ˢ (univ : Set E))
  velocitySmooth : ContDiffOn ℝ ∞ (Function.uncurry u) (I ×ˢ (univ : Set E))
  law : ∀ t ∈ I, Law α (θ t) (u t)
  transport : ∀ t ∈ I, ∀ x,
    HasDerivWithinAt (fun r => θ r x) (-(fderiv ℝ (θ t : E → ℝ) x (u t x))) I t

private theorem onInterval (h : Solves α f S θ u) : OnInterval α (Icc 0 S) θ u :=
  ⟨h.decay, h.smooth, h.velocitySmooth, h.law, h.transport⟩

private theorem OnInterval.congr {I : Set ℝ} (h : OnInterval α I θ u)
    (hθ : EqOn ψ θ I) (hu : EqOn v u I) : OnInterval α I ψ v where
  decay := h.decay.congr hθ
  smooth := h.smooth.congr fun p hp => by rw [hθ hp.1]
  velocitySmooth := h.velocitySmooth.congr fun p hp => congrFun (hu hp.1) p.2
  law t ht := by rw [hθ ht, hu ht]; exact h.law t ht
  transport t ht x := by
    rw [hθ ht, hu ht]
    exact (h.transport t ht x).congr_of_mem (fun _ hr => by rw [hθ hr]) ht

private theorem OnInterval.shift {I J : Set ℝ} (h : OnInterval α I θ u) (b : ℝ)
    (hm : MapsTo (fun t => t + b) J I) :
    OnInterval α J (fun t => θ (t + b)) (fun t => u (t + b)) := by
  let F : ℝ × E → ℝ × E := fun p => (p.1 + b, p.2)
  have hd : ContDiff ℝ ∞ F := (contDiff_fst.add contDiff_const).prodMk contDiff_snd
  have hF : MapsTo F (J ×ˢ (univ : Set E)) (I ×ˢ (univ : Set E)) :=
    fun _ hp => ⟨hm hp.1, hp.2⟩
  refine ⟨h.decay.comp (continuous_id.add continuous_const).continuousOn hm,
    h.smooth.comp hd.contDiffOn hF, h.velocitySmooth.comp hd.contDiffOn hF,
    fun _ ht => h.law _ (hm ht), ?_⟩
  intro t ht x
  have ht' := h.transport _ (hm ht) x
  have hr : HasDerivWithinAt (fun r => r + b) 1 J t :=
    ((hasDerivAt_id' t).add_const b).hasDerivWithinAt
  exact (ht'.comp t hr hm).congr_deriv (mul_one _)

private theorem OnInterval.solves (h : OnInterval α (Icc 0 S) θ u)
    (hp : 0 < S) (h0 : θ 0 = f) : Solves α f S θ u :=
  ⟨hp, h0, h.decay, h.smooth, h.velocitySmooth, h.law, h.transport⟩

/-- Rebase the equation at any earlier time s. -/
theorem restart (h : Solves α f S θ u) (hs : 0 ≤ s) (hlt : s < S) :
    Solves α (θ s) (S - s) (fun t => θ (t + s)) (fun t => u (t + s)) := by
  have hm : MapsTo (fun t => t + s) (Icc 0 (S - s)) (Icc 0 S) :=
    fun _ ht => ⟨add_nonneg ht.1 hs, add_le_of_le_sub_right ht.2⟩
  exact ((onInterval h).shift s hm).solves (sub_pos.mpr hlt) (by simp)

/-- The smooth and transport conditions are local in the relative topology.
The strict overlap used below avoids a separate matching-of-jets argument. -/
private theorem OnInterval.localize {I : Set ℝ}
    (hloc : ∀ t ∈ I, ∃ J : Set ℝ, t ∈ J ∧ J ∈ 𝓝[I] t ∧ OnInterval α J θ u) :
    OnInterval α I θ u := by
  have hprod : ∀ p ∈ I ×ˢ (univ : Set E), ∃ J : Set ℝ,
      p ∈ J ×ˢ (univ : Set E) ∧
      J ×ˢ (univ : Set E) ∈ 𝓝[I ×ˢ (univ : Set E)] p ∧ OnInterval α J θ u := by
    intro p hp
    obtain ⟨J, hJ, hN, h⟩ := hloc _ hp.1
    obtain ⟨U, hU, hUI⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hN
    refine ⟨J, ⟨hJ, trivial⟩, ?_, h⟩
    exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Prod.fst ⁻¹' U, continuous_fst.continuousAt.preimage_mem_nhds hU,
        fun _ hq => ⟨hUI ⟨hq.1, hq.2.1⟩, trivial⟩⟩
  constructor
  · intro t ht
    obtain ⟨J, hJ, hN, h⟩ := hloc t ht
    exact (h.decay t hJ).mono_of_mem_nhdsWithin hN
  · intro p hp
    obtain ⟨J, hJ, hN, h⟩ := hprod p hp
    exact (h.smooth p hJ).mono_of_mem_nhdsWithin hN
  · intro p hp
    obtain ⟨J, hJ, hN, h⟩ := hprod p hp
    exact (h.velocitySmooth p hJ).mono_of_mem_nhdsWithin hN
  · intro t ht
    obtain ⟨J, hJ, _, h⟩ := hloc t ht
    exact h.law t hJ
  · intro t ht x
    obtain ⟨J, hJ, hN, h⟩ := hloc t ht
    exact (h.transport t hJ x).mono_of_mem_nhdsWithin hN

/-- Restart a little *before* the right endpoint. Equal initial data and
uniqueness on the overlap give a genuine smooth prolongation. -/
theorem extend_from_interior (hu : UniqueClosed α) (h : Solves α f S θ u)
    (hs : 0 ≤ s) (hlt : s < S) (hT : S - s < T) (he : ExistsThrough α (θ s) T) :
    ExistsThrough α f (s + T) := by
  obtain ⟨ψ, v, k⟩ := he
  have ha := hu (restart h hs hlt) (restrict k (sub_pos.mpr hlt) hT.le)
  let Θ : ScalarPath := fun t => if t ≤ S then θ t else ψ (t + -s)
  let V : VectorPath := fun t => if t ≤ S then u t else v (t + -s)
  have hl : OnInterval α (Icc 0 S) Θ V := by
    apply (onInterval h).congr
    · exact fun _ ht => ite_eq_left ht.2
    · exact fun _ ht => ite_eq_left ht.2
  have hm : MapsTo (fun t => t + -s) (Icc s (s + T)) (Icc 0 T) := by
    intro t ht
    change 0 ≤ t + -s ∧ t + -s ≤ T
    constructor <;> linarith [ht.1, ht.2]
  have hr : OnInterval α (Icc s (s + T)) Θ V := by
    apply ((onInterval k).shift (-s) hm).congr
    · intro t ht
      by_cases htS : t ≤ S
      · have hj : t + -s ∈ Icc 0 (S - s) := ⟨(hm ht).1, by linarith⟩
        simp only [Θ, ite_eq_left htS]
        simpa using ha.1 hj
      · exact ite_eq_right htS
    · intro t ht
      by_cases htS : t ≤ S
      · have hj : t + -s ∈ Icc 0 (S - s) := ⟨(hm ht).1, by linarith⟩
        simp only [V, ite_eq_left htS]
        simpa using ha.2 hj
      · exact ite_eq_right htS
  have hfull : OnInterval α (Icc 0 (s + T)) Θ V := by
    apply OnInterval.localize
    intro t ht
    rcases lt_or_ge t S with htS | htS
    · refine ⟨Icc 0 S, ⟨ht.1, htS.le⟩, ?_, hl⟩
      exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Iio S, Iio_mem_nhds htS, fun _ hq => ⟨hq.2.1, le_of_lt hq.1⟩⟩
    · have hst := hlt.trans_le htS
      refine ⟨Icc s (s + T), ⟨hst.le, ht.2⟩, ?_, hr⟩
      exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Ioi s, Ioi_mem_nhds hst, fun _ hq => ⟨le_of_lt hq.1, hq.2.2⟩⟩
  exact ⟨Θ, V, hfull.solves (by linarith [h.positive])
    (by simp [Θ, h.positive.le, h.initial])⟩

/-- A common positive time on sublevel sets of a continuous function of
the datum gives a strict extension of every closed solution. -/
theorem extend_closed {A : Data → ℝ} (hA : Continuous A) (hu : UniqueClosed α)
    (h0 : ∀ M : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ g : Data, A g ≤ M → ExistsThrough α g δ)
    (h : ExistsThrough α f S) : ∃ T, S < T ∧ ExistsThrough α f T := by
  obtain ⟨θ, u, h⟩ := h
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn
    (hA.comp_continuousOn h.decay)).bddAbove
  obtain ⟨δ, hδ, hlocal⟩ := h0 M
  obtain ⟨s, hs, hsS⟩ := exists_between (max_lt h.positive (sub_lt_self S hδ))
  obtain ⟨hs0, hδs⟩ := max_lt_iff.mp hs
  have hsM : A (θ s) ≤ M := hM ⟨s, ⟨hs0.le,hsS.le⟩,rfl⟩
  exact ⟨s + δ, by linarith, extend_from_interior hu h hs0.le hsS
    (by linarith) (hlocal (θ s) hsM)⟩

/-- A common interval and uniqueness suffice to obtain the full maximal
solution, with no gradient divergence hypothesis. -/
theorem maximal_of_common {α : ℝ}
    (hu : ∀ {f : Data} {S : ℝ} {θ ψ : ScalarPath} {u v : VectorPath},
      Solves α f S θ u → Solves α f S ψ v →
      EqOn θ ψ (Icc 0 S) ∧ EqOn u v (Icc 0 S))
    (h0 : ∀ M : ℝ, ∃ S : ℝ, 0 < S ∧ ∀ f : Data, low f ≤ M → ExistsThrough α f S)
    (f : Data) : ∃ θ u, Maximal α f θ u := by
  have hc : Continuous low := by
    unfold low
    exact (((SchwartzMap.continuous_seminorm (𝕜 := ℝ) 0 0).add
      (SchwartzMap.continuous_seminorm (𝕜 := ℝ) 4 0)).add
      (SchwartzMap.continuous_seminorm (𝕜 := ℝ) 0 1)).add
      (SchwartzMap.continuous_seminorm (𝕜 := ℝ) 4 1)
  obtain ⟨S, _, hs⟩ := h0 (low f)
  exact maximal_of_extension hu ⟨S, hs f le_rfl⟩ (fun _ => extend_closed hc hu h0)

end Gsqg.Plane.Local

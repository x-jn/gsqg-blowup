module

public import Gsqg.Spec
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

/-!
# The continuation functional in in:main and ou:local(i)

For a jointly smooth scalar, the spatial derivative varies continuously up
to each included time endpoint. On the closed cell its Euclidean magnitude
has a finite maximum. This maximum agrees with the essential supremum even
if all maximizers are on the boundary.
-/

noncomputable section

namespace Gsqg.Gradient

open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology

variable {α S T : ℝ} {θ : Path} {u : Velocity} {f : Field}

theorem cell_compact : IsCompact cell := isCompact_Icc

theorem cell_nonempty : cell.Nonempty := by
  have h := Real.pi_pos.le
  exact ⟨(0, 0), ⟨⟨neg_nonpos.mpr h, neg_nonpos.mpr h⟩, ⟨h, h⟩⟩⟩

theorem cell_closure_interior : closure (interior cell) = cell := by
  have h : -Real.pi ≠ Real.pi :=
    ((neg_lt_zero.mpr Real.pi_pos).trans Real.pi_pos).ne
  unfold cell
  rw [← Icc_prod_Icc, interior_prod_eq, closure_prod_eq, closure_interior_Icc h]

theorem gradSize_nonneg (g : Field) (x : Point) : 0 ≤ gradSize g x :=
  Real.sqrt_nonneg _

theorem gradSize_le (g : Field) {x : Point} (hx : x ∈ cell) :
    ENNReal.ofReal (gradSize g x) ≤ gradSup g :=
  le_iSup₂_of_le x hx le_rfl

theorem gradSize_continuous (h : ContDiff ℝ ∞ f) : Continuous (gradSize f) := by
  have hc (v : Point) : Continuous (fun x => fderiv ℝ f x v) :=
    (h.continuous_fderiv (by simp)).clm_apply continuous_const
  exact (((hc (1,0)).pow 2).add ((hc (0,1)).pow 2)).sqrt

theorem attained (h : ContinuousOn (gradSize f) cell) :
    ∃ x ∈ cell, gradSup f = ENNReal.ofReal (gradSize f x) := by
  obtain ⟨x, hx, hm⟩ := cell_compact.exists_isMaxOn cell_nonempty h
  exact ⟨x, hx, le_antisymm (iSup₂_le fun y hy =>
    ENNReal.ofReal_le_ofReal (hm hy)) (gradSize_le f hx)⟩

theorem finite (h : ContinuousOn (gradSize f) cell) : gradSup f ≠ ⊤ := by
  obtain ⟨x, _, hx⟩ := attained h
  rw [hx]
  exact ENNReal.ofReal_ne_top

/-- Lebesgue a.e. on the fundamental cell. Boundary values follow by continuity. -/
theorem gradSup_eq_essSup (h : ContinuousOn (gradSize f) cell) :
    gradSup f = essSup (fun x => ENNReal.ofReal (gradSize f x))
      (volume.restrict cell) := by
  let F := fun x => ENNReal.ofReal (gradSize f x)
  let M := essSup F (volume.restrict cell)
  have hc : ContinuousOn F cell := ENNReal.continuous_ofReal.comp_continuousOn h
  refine le_antisymm ?_ (essSup_le_of_ae_le _ ?_)
  · have hae : (fun x => max (F x) M) =ᵐ[volume.restrict cell] fun _ => M := by
      filter_upwards [ENNReal.ae_le_essSup (μ := volume.restrict cell) F] with x hx
      exact max_eq_right hx
    have heq := Measure.eqOn_of_ae_eq hae (hc.sup (continuousOn_const (c := M))) continuousOn_const
      cell_closure_interior.symm.subset
    exact iSup₂_le fun x hx => max_eq_right_iff.mp (heq hx)
  · filter_upwards [ae_restrict_mem (μ := volume) cell_compact.measurableSet] with x hx
    exact gradSize_le f hx

/-- L∞ norm of the Euclidean gradient magnitude in Mathlib. A nonzero
normalization of the cell measure, such as division by its area, is allowed. -/
theorem gradSup_eq_eLpNorm (h : ContinuousOn (gradSize f) cell)
    (c : ℝ≥0∞) (hc : c ≠ 0) :
    gradSup f = eLpNorm (gradSize f) ⊤ (c • volume.restrict cell) := by
  have hm := h.aestronglyMeasurable (μ := volume) cell_compact.measurableSet
  rw [gradSup_eq_essSup h, eLpNorm_exponent_top (hm.smul_measure c),
    eLpNormEssSup, essSup_ennreal_smul_measure hc]
  simp only [Real.eNorm_eq_ofReal (gradSize_nonneg _ _)]

/-- Spatial derivatives come from the joint hypothesis on the time cylinder.
No smooth extension of the trajectory outside its time domain is used. -/
theorem continuousOn_spatial (s : Set ℝ)
    (h : ContDiffOn ℝ ∞ (Function.uncurry θ) (s ×ˢ (univ : Set Point))) :
    ContinuousOn (fun p : ℝ × Point => fderiv ℝ (θ p.1) p.2)
      (s ×ˢ (univ : Set Point)) := by
  let A := s ×ˢ (univ : Set Point)
  have hc : ContDiffOn ℝ ∞ (Function.uncurry fun p : ℝ × Point => θ p.1)
      (A ×ˢ (univ : Set Point)) :=
    h.comp ((contDiffOn_fst.fst).prodMk contDiffOn_snd) (fun _ hx => ⟨hx.1.1, hx.2⟩)
  intro x hx
  have hd := ContDiffWithinAt.fderivWithin (m := 0)
    (f := fun p : ℝ × Point => θ p.1) (g := Prod.snd)
    (hc (x, x.2) ⟨hx, trivial⟩) contDiffWithinAt_snd uniqueDiffOn_univ
    (by simp) hx (by simp)
  simpa only [fderivWithin_univ] using hd.continuousWithinAt

theorem continuousOn_gradSize (s : Set ℝ)
    (h : ContDiffOn ℝ ∞ (Function.uncurry θ) (s ×ˢ (univ : Set Point))) :
    ContinuousOn (fun p : ℝ × Point => gradSize (θ p.1) p.2) (s ×ˢ univ) := by
  have hc (v : Point) := (continuousOn_spatial s h).clm_apply (continuousOn_const (c := v))
  exact (((hc (1,0)).pow 2).add ((hc (0,1)).pow 2)).sqrt

/-- The ENNReal formulation is the norm of a continuous family on a compact space. -/
theorem continuousOn_gradSup (s : Set ℝ)
    (h : ContDiffOn ℝ ∞ (Function.uncurry θ) (s ×ˢ (univ : Set Point))) :
    ContinuousOn (fun t => gradSup (θ t)) s := by
  let _ : CompactSpace cell := isCompact_iff_compactSpace.mp cell_compact
  let F : C(s × cell, ℝ) :=
    ⟨fun p => gradSize (θ p.1) p.2,
      (continuousOn_gradSize s h).comp_continuous
        (continuous_subtypeVal.prodMap continuous_subtypeVal)
        (fun p => ⟨p.1.property, trivial⟩)⟩
  rw [continuousOn_iff_continuous_domRestrict]
  refine F.curry.continuous.eNorm.congr ?_
  intro t
  rw [ContinuousMap.eNorm_eq_iSup_eNorm]
  change (⨆ x : cell, ‖gradSize (θ t) x‖ₑ) = gradSup (θ t)
  simp only [Real.eNorm_eq_ofReal (gradSize_nonneg _ _), iSup_subtype, gradSup]

theorem closed_continuousOn (h : Solves α f S θ u) :
    ContinuousOn (fun t => gradSup (θ t)) (Icc 0 S) :=
  continuousOn_gradSup _ h.smooth

theorem closed_gradSize (h : Solves α f S θ u) {t : ℝ} (ht : t ∈ Icc 0 S) :
    Continuous (gradSize (θ t)) := by
  rw [← continuousOn_univ]
  exact ContinuousOn.uncurry_left (f := fun r => gradSize (θ r)) t ht
    (continuousOn_gradSize _ h.smooth)

theorem closed_finite (h : Solves α f S θ u) {t : ℝ} (ht : t ∈ Icc 0 S) :
    gradSup (θ t) ≠ ⊤ :=
  finite (closed_gradSize h ht).continuousOn

theorem closed_lintegral_ne_top (h : Solves α f S θ u) :
    (∫⁻ t in Ico 0 S, gradSup (θ t)) ≠ ⊤ := by
  obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h.positive.le)
    (closed_continuousOn h)
  refine ne_of_lt ((setLIntegral_mono' measurableSet_Ico
    (g := fun _ => gradSup (θ x)) (fun _ ht => hm (Ico_subset_Icc_self ht))).trans_lt ?_)
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top (closed_finite h hx).lt_top measure_Ico_lt_top

/-- The time domain works for finite and infinite lifetimes alike. -/
def times (α : ℝ) (f : Field) : Set ℝ :=
  {t | 0 ≤ t ∧ ENNReal.ofReal t < lifetime α f}

theorem times_measurable (α : ℝ) (f : Field) : MeasurableSet (times α f) :=
  measurableSet_Ici.inter (isOpen_lt ENNReal.continuous_ofReal continuous_const).measurableSet

theorem times_eq (hT : lifetime α f = ENNReal.ofReal T) (hp : 0 < T) :
    times α f = Ico 0 T := by
  ext t
  simp only [times, mem_ofPred_eq, hT, ENNReal.ofReal_lt_ofReal_iff hp, mem_Ico]

theorem longer_closed (h : Maximal α f θ u) {t : ℝ} (ht : t ∈ times α f) :
    ∃ R, t < R ∧ Solves α f R θ u := by
  obtain ⟨R, hR⟩ := lt_iSup_iff.mp ht.2
  obtain ⟨hr, hR'⟩ := lt_iSup_iff.mp hR
  have htR := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.1).mp hR'
  exact ⟨R, htR, h.solves R (ht.1.trans_lt htR) (h.extendible R hr)⟩

theorem maximal_finite (h : Maximal α f θ u) {t : ℝ} (ht : t ∈ times α f) :
    gradSup (θ t) ≠ ⊤ := by
  obtain ⟨_, hR, hs⟩ := longer_closed h ht
  exact closed_finite hs ⟨ht.1, hR.le⟩

theorem maximal_continuousOn (h : Maximal α f θ u) :
    ContinuousOn (fun t => gradSup (θ t)) (times α f) := by
  intro t ht
  obtain ⟨R, hR, hs⟩ := longer_closed h ht
  refine (closed_continuousOn hs t ⟨ht.1, hR.le⟩).mono_of_mem_nhdsWithin ?_
  exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨Iio R, Iio_mem_nhds hR, fun _ hx => ⟨hx.2.1, le_of_lt hx.1⟩⟩

theorem maximal_measurable (h : Maximal α f θ u) :
    Measurable (fun t : times α f => gradSup (θ t)) :=
  (maximal_continuousOn h).domRestrict.measurable

theorem maximal_aemeasurable (h : Maximal α f θ u) :
    AEMeasurable (fun t => gradSup (θ t)) (volume.restrict (times α f)) :=
  (maximal_continuousOn h).aemeasurable (times_measurable α f)

/-- Restriction to a finite interval where the integral in ℝ and the nonnegative
integral agree. Integrability is established before conversion. -/
theorem closed_integrable (h : Solves α f S θ u) :
    IntegrableOn (fun t => (gradSup (θ t)).toReal) (Icc 0 S) := by
  have hc : ContinuousOn (fun t => (gradSup (θ t)).toReal) (Icc 0 S) :=
    ENNReal.continuousOn_toReal.comp (closed_continuousOn h) (fun _ ht => closed_finite h ht)
  exact hc.integrableOn_Icc

theorem closed_integral (h : Solves α f S θ u) :
    (∫ t in Ico 0 S, (gradSup (θ t)).toReal) =
      (∫⁻ t in Ico 0 S, gradSup (θ t)).toReal := by
  apply integral_toReal
  · exact ((closed_continuousOn h).mono Ico_subset_Icc_self).aemeasurable measurableSet_Ico
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ico] with t ht
    exact (closed_finite h (Ico_subset_Icc_self ht)).lt_top

/-- Exhaustion by compactly contained times. The value at T is never sampled. -/
theorem exhaust (hp : 0 < T) (g : ℝ → ℝ≥0∞) :
    (∫⁻ t in Ico 0 T, g t) = ⨆ S : Ioo 0 T, ∫⁻ t in Ico 0 (S : ℝ), g t := by
  obtain ⟨r, hr, hrmem, hlim⟩ := exists_seq_strictMono_tendsto' hp
  have hd : Directed (· ⊆ ·) (fun n => Ico 0 (r n)) := by
    intro i j
    exact ⟨max i j, fun _ hx => ⟨hx.1, hx.2.trans_le (hr.monotone (le_max_left i j))⟩,
      fun _ hx => ⟨hx.1, hx.2.trans_le (hr.monotone (le_max_right i j))⟩⟩
  have he : Ico 0 T = ⋃ n, Ico 0 (r n) := by
    ext t
    simp only [mem_Ico, mem_iUnion]
    constructor
    · intro ht
      obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds ht.2)).exists
      exact ⟨n, ht.1, hn⟩
    · rintro ⟨n, ht, hn⟩
      exact ⟨ht, hn.trans (hrmem n).2⟩
  refine le_antisymm ?_ (iSup_le fun s =>
    lintegral_mono_set fun _ ht => ⟨ht.1, ht.2.trans s.property.2⟩)
  rw [he, setLIntegral_iUnion_of_directed g hd]
  exact iSup_le fun n => le_iSup_of_le (⟨r n, hrmem n⟩ : Ioo 0 T) le_rfl

/-- The alternative formulation of blowup by unbounded truncated real integrals.
It follows for precisely the trajectory occurring in the maximal solution. -/
theorem diverges_iff_unbounded (h : Maximal α f θ u) (hT : lifetime α f = ENNReal.ofReal T)
    (hp : 0 < T) :
    Diverges θ T ↔
    ∀ M : ℝ, ∃ S ∈ Ioo 0 T, M < ∫ t in Ico 0 S, (gradSup (θ t)).toReal := by
  have hs (r : ℝ) (hr : r ∈ Ioo 0 T) : Solves α f r θ u :=
    h.solves _ hr.1 (hT ▸ (ENNReal.ofReal_lt_ofReal_iff hp).mpr hr.2)
  rw [Diverges, exhaust hp, iSup_eq_top]
  constructor
  · intro hd M
    obtain ⟨s, hlt⟩ := hd (ENNReal.ofReal (max 0 M)) ENNReal.ofReal_lt_top
    have hr := hs s.val s.property
    refine ⟨s.val, s.property, ?_⟩
    rw [closed_integral hr]
    exact (le_max_right _ _).trans_lt
      ((ENNReal.ofReal_lt_iff_lt_toReal (le_max_left 0 M) (closed_lintegral_ne_top hr)).mp hlt)
  · intro hu b hb
    obtain ⟨s, hmem, hlt⟩ := hu b.toReal
    have hr := hs s hmem
    rw [closed_integral hr] at hlt
    exact ⟨⟨s, hmem⟩, (ENNReal.toReal_lt_toReal hb.ne (closed_lintegral_ne_top hr)).mp hlt⟩

end Gsqg.Gradient

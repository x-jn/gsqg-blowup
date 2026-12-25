module

public import Gsqg.FirstExteriorContinuous
public import Gsqg.FirstParity
public import Gsqg.StripSource

@[expose] public section

/-!
# Central parity of the first exterior potential

For the first strip of Proposition 5.13 the unsubtracted stream is real
and even under simultaneous reflection. We use the physical cell
integral of the stream on real graph heights. Only after this argument
may the source selection delete its zero coefficient.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Gsqg.GraphFront ComplexConjugate ENNReal
namespace Gsqg.FirstExteriorParity

open Weighted (Front both)
open FirstNonlinearExterior (value Operator Ball valid)
open FirstExteriorContinuous (Family)
open ExteriorComposition (Scale)
open ExteriorRescaling (CellSource)
open FirstParity (Input Output Regular flip)
open Mixed (first firstGrid)

variable {α f : ℝ} {N : ℕ} {I : Type*} {F : Front} {r : I → ℝ}

def symmetric (q : CellSource) := ∀ᵐ p ∂volume.restrict cell, q (-p) = q p

theorem reflection :
    MeasurePreserving Neg.neg (volume : Measure Point) volume := by
  rw [Measure.volume_eq_prod]
  exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
    (Measure.measurePreserving_neg (volume : Measure ℝ))

theorem symmetric_of_ae {q : CellSource} {u : Gsqg.Field}
    (hu : q =ᵐ[volume.restrict cell] u) (he : ∀ z, u (-z) = u z) : symmetric q := by
  have hh : ∀ᵐ p ∂volume, p ∈ cell → q p = u p :=
    (ae_restrict_iff' measurableSet_Icc).mp hu
  apply (ae_restrict_iff' measurableSet_Icc).mpr
  filter_upwards [hh,reflection.quasiMeasurePreserving.ae hh] with z hz hz'
  intro h
  have hneg : -z ∈ cell := show z ∈ Neg.neg ⁻¹' cell by rwa [Reflection.cell_reflected]
  exact (hz' hneg).trans ((he z).trans (hz h).symm)

/-- Pass from the pointwise transported tails of the outer map to
canonical L¹ representatives, at any continuous change of time. -/
theorem admissible [TopologicalSpace I] {a : StripSpace.Parameters}
    {T γ δ b : ℝ} {u : a.space × Icc 0 T → Gsqg.Field}
    (h : StripSource.Admissible (volume.restrict cell) (StripSource.firstRegion γ δ) b u)
    (t : C(I,Icc 0 T)) :
    ∃ Q : C(a.space, C(Icc 0 T, CellSource)),
      (∀ x τ, Q x τ =ᵐ[volume.restrict cell] u (x,τ)) ∧
      ∀ x, Continuous (fun i => Q x (t i)) ∧
        (∀ i, symmetric (Q x (t i))) ∧
        (∀ i, ∀ᵐ p ∂volume.restrict cell, |Q x (t i) p| ≤ b ∧
          (Q x (t i) p ≠ 0 → |p.2| ≤ 2*γ*δ)) := by
  obtain ⟨Q,hQ⟩ := h.continuous
  refine ⟨Q,hQ,fun x => ⟨(Q x).continuous.comp t.continuous,
    fun i => symmetric_of_ae (hQ x (t i)) (h.even _),?_⟩⟩
  intro i
  filter_upwards [hQ x (t i)] with p hp
  rw [hp]
  refine ⟨h.bound _ _,fun hn => ?_⟩
  exact (show p ∈ StripSource.firstRegion γ δ from
    Classical.byContradiction fun hmem => hn (h.outside _ _ hmem)).2

theorem cell_even {q : CellSource} (he : symmetric q) (α δ X Y : ℝ) :
    (∫ p in cell, ExteriorInversion.original α δ (-X) (-Y) q p) =
      ∫ p in cell, ExteriorInversion.original α δ X Y q p := by
  have h := reflection.setIntegral_preimage_emb measurableEmbedding_neg
    (ExteriorInversion.original α δ (-X) (-Y) q) cell
  rw [Reflection.cell_reflected] at h
  refine h.symm.trans (integral_congr_ae ?_)
  filter_upwards [he] with p hp
  have hneg : ((δ * -X,δ * -Y) : Point) - -p = -((δ*X,δ*Y)-p) := by
    ext <;> simp <;> ring
  simp only [ExteriorInversion.original,hneg,HeatPotential.potential_even,hp]

theorem field_eq {hN : 0 < N} (X : Family I (both F)) (i : I) (x : ℝ) (y : both F) :
    FirstParity.field hN (X i) x y = value hN X i x y := by
  rw [FirstParity.field,GraphEnergy.toFun,Compactness.rep_of_mem _ y.property]
  rfl

section Physical

variable [MeasurableSpace I] (s : Scale α f N) {q : I → CellSource}
    {G H : Ball (both F) s.count r → Family I (both F)}
    {A : ℝ≥0∞} {Z : Ball (both F) s.count r}

theorem real_height (hz : Input s.count Z.val) (i : I) (x : ℝ) (y : both F) :
    ∃ Y : ℝ, (Y:ℂ) = (y:ℂ) + value s.count Z.val i x y := by
  have h := hz.field_sign i (Z.property.1 i) x y
  rw [field_eq] at h
  exact ⟨y.val + (value s.count Z.val i x y).re,by rw [Complex.ofReal_add,Complex.conj_eq_iff_re.mp h]⟩

theorem real (ho : Operator s (both F) q r G H A) (hz : Input s.count Z.val)
    (i : I) (x : ℝ) (y : both F) :
    conj (value s.count (G Z) i x y) = value s.count (G Z) i x y := by
  obtain ⟨Y,hY⟩ := real_height s hz i x y
  rw [ho.physical Z i x y Y hY,Complex.conj_ofReal]

theorem even (ho : Operator s (both F) q r G H A) (hz : Input s.count Z.val)
    (he : ∀ i, symmetric (q i)) (i : I) (x : ℝ) (y : both F) :
    value s.count (G Z) i (-x) (flip y) = value s.count (G Z) i x y := by
  obtain ⟨Y,hY⟩ := real_height s hz i x y
  have hod : value s.count Z.val i (-x) (flip y) = -value s.count Z.val i x y := by
    rw [← field_eq,← field_eq]
    exact hz.field_odd i (Z.property.1 i) x y
  have hy : ((-Y:ℝ):ℂ) = ((flip y):ℂ) + value s.count Z.val i (-x) (flip y) := by
    rw [hod,Complex.ofReal_neg,hY,neg_add,show (flip y).val = -y.val by rfl,Complex.ofReal_neg]
  rw [ho.physical Z i x y Y hY,ho.physical Z i (-x) (flip y) (-Y) hy,neg_div,cell_even (he i)]

/-- The joint measurability needed by Fourier extraction only uses
measurability at individual frequencies of the output. -/
theorem joint {U : Family I (both F)} (hu : valid s.count U)
    (hm : ∀ n, StronglyMeasurable (fun i => U i (firstGrid N s.count n))) (y : both F) :
    Measurable (fun p : I × ℝ => value s.count U p.1 p.2 y) := by
  simp_rw [← field_eq,FirstParity.field_tsum (hu _)]
  apply Measurable.tsum
  intro j
  apply Measurable.mul
  · unfold Multilinear.phase
    fun_prop
  simp_rw [← FirstParity.sensor_apply]
  exact ((FirstParity.sensor F y).continuous.comp_stronglyMeasurable (hm j)).measurable.comp
    measurable_fst

theorem regular (ho : Operator s (both F) q r G H A) (hz : Input s.count Z.val)
    (he : ∀ i, symmetric (q i))
    (hm : ∀ n, StronglyMeasurable (fun i => G Z i (firstGrid N s.count n))) :
    Regular (F:=F) (fun i x y => value s.count (G Z) i x y) :=
  ⟨joint s (ho.integrable Z).1 hm,real s ho hz,even s ho hz he⟩

/-- Actual Ψ, including the unremoved average, is a real even source
in the coefficient conventions of the first-strip solver. -/
theorem output [TopologicalSpace I] [SecondCountableTopology I] [OpensMeasurableSpace I]
    (hf : F.ε ≤ 1/10) (hq : Continuous q) (he : ∀ i, symmetric (q i))
    (hr : ∀ i, 0 ≤ r i) (ho : Operator s (both F) q r G H A)
    (hz : Input s.count Z.val)
    (hc : ∀ n, Continuous (fun i => Z.val i (firstGrid N s.count n))) :
    Output s.count (G Z) := by
  have ht := FirstExteriorContinuous.time s F hf hq hr ho Z hc
  exact (regular s ho hz he (fun n => (ht n).1.stronglyMeasurable)).output
    (ho.integrable Z).1 (fun _ _ _ => rfl)

end Physical

section Projection

variable [MeasurableSpace I] {hN : 0 < N}

/-- Remove just the output at zero. Reality pairs opposite frequencies,
both of which are retained or both deleted. -/
theorem project {U : Family I (both F)} (hu : Output hN U) :
    Output hN (fun i => ({0}:Set ℝ)ᶜ.indicator (U i)) where
  measurable n := by
    by_cases hn : firstGrid N hN n = 0
    · simp only [hn,indicator_of_notMem (notMem_compl_iff.mpr (mem_singleton _))]
      exact stronglyMeasurable_const
    simpa only [indicator_of_mem (mem_compl_singleton_iff.mpr hn)] using hu.measurable n
  real n i := by
    have hr : firstGrid N hN (-n) = -firstGrid N hN n := by simp [neg_div]
    by_cases hn : firstGrid N hN n = 0
    · have hr' := hr.trans (by rw [hn,neg_zero] : -firstGrid N hN n = 0)
      simp only [hr',hn,indicator_of_notMem (notMem_compl_iff.mpr (mem_singleton _)),map_zero]
    rw [indicator_of_mem (mem_compl_singleton_iff.mpr (show firstGrid N hN (-n) ≠ 0 by rw [hr]; exact neg_ne_zero.mpr hn)),
      indicator_of_mem (mem_compl_singleton_iff.mpr hn), hu.real]
  even n i y hy := by
    by_cases hn : firstGrid N hN n = 0
    · rw [hn]
      simp [GraphEnergy.toFun,VerticalJet.rep_zero]
    rw [indicator_of_mem (mem_compl_singleton_iff.mpr hn)]
    exact hu.even n i y hy

omit [MeasurableSpace I] in
theorem project_continuous [TopologicalSpace I] {U : Family I (both F)}
    (hc : ∀ n, Continuous (fun i => U i (firstGrid N hN n))) (n : ℤ) :
    Continuous (fun i => ({0}:Set ℝ)ᶜ.indicator (U i) (firstGrid N hN n)) := by
  by_cases hn : firstGrid N hN n = 0
  · simp only [hn,indicator_of_notMem (notMem_compl_iff.mpr (mem_singleton _))]
    exact continuous_const
  simpa only [indicator_of_mem (mem_compl_singleton_iff.mpr hn)] using hc n

end Projection

end Gsqg.FirstExteriorParity

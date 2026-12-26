module

public import Gsqg.Plane.RealStrip.GeneralExteriorIdentity.Basic

@[expose] public section

/-!
# The zero exterior input on the whole comparison clock

Both paths vanish coefficient by coefficient, including each integer
atom. Their Taylor compositions thus vanish even when evaluated on two
different graphs. The matrix path and the reference shear stay fixed.
-/

noncomputable section
open Set MeasureTheory
open scoped Topology Gsqg.GraphFront Gsqg.CompositionCauchy
namespace Gsqg.Plane.RealStrip.GeneralExteriorIdentity

open GeneralInputs (Params)
open Gsqg.Plane.RealStrip.GeneralExterior (Fields)
open Gsqg.Plane.RealStrip.GeneralClock (Clock)
open LateExteriorSpectrum (Model)
open ClockCoefficients (Window Spectrum)
open ExteriorJets (discs)
open Mixed (mixed integers)
open Weighted (Front both)
open LateExteriorLimit (Space)

set_option maxHeartbeats 1100000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {s : Params} {lo hi f : ℝ} (h : Fields s) (b : Clock s lo hi f)

private theorem gaussian_zero (α ξ : ℝ) (z : ℂ) :
    ExteriorGaussian.density α ξ 0 z = 0 := by
  have he : ∀ᵐ w ∂ExteriorGaussian.measure, (0 : ExteriorGaussian.Source) w.2 = 0 :=
    Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_of_ae (Lp.coeFn_zero ℝ 1 (volume : Measure Point)))
  unfold ExteriorGaussian.density
  apply integral_eq_zero_of_ae
  filter_upwards [he] with w hw
  simp only [ExteriorGaussian.sample, hw, zero_smul, Pi.zero_apply]

private theorem raw_zero (D : Model (Datum s) s.I s.α) (i : Datum s)
    (hz : ∀ t : s.I, ∀ ξ z, D.sum (i,t) ξ z = 0) :
    (path b D i).raw = 0 := by
  let ht := fun x => (b.join x).start.le
  let τ := ClockCoefficients.inverseTime b.coefficients ht
  have hτ : Continuous τ := ClockCoefficients.continuous_inverseTime b.coefficients ht
  let L := ClockCoefficients.lateScale b.coefficients b.pos
    (fun x => (b.join x).boundary) (fun x => (b.join x).late)
  change (D.spectrum τ hτ L).mixed i = 0
  funext k
  by_cases hk : k ∈ range integers
  · obtain ⟨n,rfl⟩ := hk
    exact Spectrum.mixed_int _ _ _
  have hk' : k ≠ 0 := by rintro rfl; exact hk ⟨0,by simp⟩
  apply ContinuousMap.ext
  rintro ⟨t,z⟩
  simp only [Spectrum.mixed, Mixed.ofDensity, Mixed.assemble, dite_eq_right hk,
    D.density_apply τ hτ L i t hk', hz, smul_zero, Pi.zero_apply, zero_apply]

variable (x : Datum s)

private theorem sum_base (t : s.I) (ξ : ℝ) (z : ℂ) :
    (model h).sum (ofSymmetric (x.base b.valid),t) ξ z = 0 := by
  let q := (ofSymmetric (x.base b.valid)).p t
  have hq : q.val = 0 := rfl
  change ExteriorPotential.density q s.M ξ z +
    ExteriorGaussian.normalization s.α • ExteriorGaussian.density s.α ξ 0 z = 0
  simp only [ExteriorPotential.density_zero hq, gaussian_zero, smul_zero, add_zero, Pi.zero_apply]

theorem base_raw_zero : (path b (model h) (ofSymmetric (x.base b.valid))).raw = 0 :=
  raw_zero b _ _ (sum_base h b x)

theorem base_smooth_raw_zero :
    (path b (model h).smooth (ofSymmetric (x.base b.valid))).raw = 0 :=
  raw_zero b _ _ (fun t ξ z => sum_base h b x t ξ z)

private theorem value_zero {I : Set ℝ} [CompactSpace I] {P : LateExteriorLimit.Path I}
    (hz : P.raw = 0) (t : I) (u : ℝ) (y : ℂ) :
    (P.field t).value mixed u y = 0 := by
  unfold CompositionCauchy.Field.value
  apply integral_eq_zero_of_ae
  filter_upwards with k
  by_cases hy : y ∈ discs
  · rw [CompositionCauchy.Field.hat, Compactness.rep_of_mem _ hy, ← P.agrees, hz]
    simp
  simp [CompositionCauchy.Field.hat, Compactness.rep, hy]

theorem base_zero (t : Window s.Q) (u y : ℝ) (_hy : (y:ℂ) ∈ discs) :
    ((path b (model h) (ofSymmetric (x.base b.valid))).field t).value mixed u y = 0 :=
  value_zero (base_raw_zero h b x) t u y

theorem base_smooth_zero (t : Window s.Q) (u y : ℝ) (_hy : (y:ℂ) ∈ discs) :
    ((path b (model h).smooth (ofSymmetric (x.base b.valid))).field t).value mixed u y = 0 :=
  value_zero (base_smooth_raw_zero h b x) t u y

/-- The zero model contributes nothing to the physical potential for
arbitrary complex displacements, including corrections on the real ball. -/
theorem base_physical_zero {F : Front} (Z V : Space (Window s.Q) (both F))
    (u : ℝ) (t : Window s.Q) (y : both F) :
    let i := ofSymmetric (x.base b.valid)
    LateExteriorLimit.physical (path b (model h).smooth i) (path b (model h) i) Z V u t y = 0 := by
  intro i
  rw [LateExteriorLimit.physical, value_zero (base_raw_zero h b x),
    value_zero (base_smooth_raw_zero h b x), sub_zero]

private theorem data_zero {I : Set ℝ} [CompactSpace I] {P : LateExteriorLimit.Path I}
    (hz : P.raw = 0) : P.data = 0 := by
  apply Lp.ext
  filter_upwards [P.mem.coeFn_toL1,Lp.coeFn_zero C(I × discs,ℂ) 1 mixed] with k hk hk'
  exact hk.trans ((congrFun hz k).trans hk'.symm)

theorem base_data_zero : (path b (model h) (ofSymmetric (x.base b.valid))).data = 0 :=
  data_zero (base_raw_zero h b x)

theorem base_smooth_data_zero :
    (path b (model h).smooth (ofSymmetric (x.base b.valid))).data = 0 :=
  data_zero (base_smooth_raw_zero h b x)

private theorem onGraph_zero {I E : Set ℝ} [CompactSpace I] [CompactSpace E]
    {P : LateExteriorLimit.Path I} (hz : P.data = 0) {δ : ℝ}
    (he : δ ≤ 1/10) (hE : E = ModeLeibniz.profile δ) (z : Space I E) :
    P.onGraph he hE z = 0 := by
  subst E
  have hq (q : ℕ) : P.seed he q = 0 := by
    apply norm_le_zero_iff.mp
    simpa only [hz, norm_zero, mul_zero] using P.norm_seed he q
  have ht (q : ℕ) : P.term he z q = 0 := by
    apply norm_le_zero_iff.mp
    refine (LateExteriorLimit.norm_power z (P.seed he q) q).trans ?_
    rw [hq, norm_zero, zero_mul]
  change (∑' q, P.term he z q) = 0
  simp only [ht, tsum_zero]

/-- This is a statement in the full mixed L¹ space. In particular it
does not require a bound on either graph argument. -/
theorem base_source_zero {F : Front} (he : F.ε ≤ 1/10)
    (Z V : Space (Window s.Q) (both F)) :
    let i := ofSymmetric (x.base b.valid)
    LateExteriorLimit.source he (path b (model h).smooth i) (path b (model h) i) Z V = 0 := by
  intro i
  rw [LateExteriorLimit.source, LateExteriorLimit.full,
    onGraph_zero (base_data_zero h b x), onGraph_zero (base_smooth_data_zero h b x), sub_zero]
  apply Lp.ext
  filter_upwards [LateExteriorLimit.project_ae (0 : Space (Window s.Q) (both F)),
    Lp.coeFn_zero C(Window s.Q, VerticalJet.Jet (both F) 1) 1 mixed] with k hk hk'
  by_cases hk₀ : k = 0
  · rw [hk, hk', hk₀]
    simp
  rw [hk, Mixed.nonzero_apply _ hk₀]

end Gsqg.Plane.RealStrip.GeneralExteriorIdentity

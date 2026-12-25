module

public import Gsqg.LateSourceExterior
public import Gsqg.SourceCouplingSlow
public import Gsqg.SourceTailRegular

@[expose] public section

/-!
# Supplying the slow graph and the travelling modes to r₆, r₇ and T₆

The bound for the slow density comes from the very mass used in the
coupling term. Its reconstruction has no atoms. All atoms in the graph
are supplied by the moving fundamental pair and the frozen tail.
-/
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Gsqg.GraphFront Gsqg.CompositionCauchy
namespace Gsqg.LateSourceExteriorData
open Weighted (Front both)
open Mixed (mixed assemble)
open StarProduct (synth)
open VerticalJet (coordCLM)
open LateSpace (Params)
open SourceCouplingInputs (Stage Regular FieldPath)
open SourceTail (J travel majorant)
open StripSourceResidual (reindex start dilation)
open StripSourceSix (LateData Input)
open StripSourceTransfer (Coeff Span)
open StripSourceAverage (Majorant Bound total value)
open StripTimes (epsilon nextScale)
open SourceCutoffPrice (Matching)
open SourceQuadraticWindows (Physical)
open ModeLeibniz (profile)
open StripLinearLow (weight)

set_option maxRecDepth 6000
set_option maxHeartbeats 850000

variable {F : Front} {p : Params} {α C c₀ c₁ l lo m f Λ U V N A M : ℝ}
  {n₆ n₇ : ℕ} {lam shear : ℝ → ℝ}
  {u : FieldPath F} {z : ℝ → J F 1} {Z : ℕ → ℤ → J F 2} {v : J F 1}

section Background

def lift (v : ℝ → J F 1) : Coeff F :=
  fun k => reindex (KernelProfile.both_eq F) (v k)

def background (D : LateData α C c₁ lo m l) (u : FieldPath F)
    (s : Icc (start D) 0) := lift (u s)

def cap (p : Params) (u : FieldPath F) : Majorant :=
  ⨆ t : Span p, fun k => Wiener.joint 1 (p.ρ t) 1 k * ‖u t k‖ₑ

theorem cap_measurable (h : Regular p u) : Measurable (cap p u) := by
  apply measurable_iSup_of_lowerSemicontinuous
  · exact fun t => (Wiener.measurable_joint _ _ _).mul
      (h.meas t t.property).eNorm
  intro k
  have hc := (p.continuous.mono (show Icc p.a 0 ⊆ p.I from
    Icc_subset_Icc p.ha.1 le_rfl)).domRestrict
  have ht : Continuous (fun s : Span p => u s k) := (h.cont k).domRestrict
  simp only [Input.joint_eq]
  apply Continuous.lowerSemicontinuous
  unfold TimeWeight.horizontal
  change Continuous (fun s : Span p =>
    ENNReal.ofReal (Real.exp (p.ρ s * |k|) * (1 + |k|)) * ‖u s k‖ₑ)
  have hr : Continuous (fun s : Span p => p.ρ s) := hc
  have he (s : Span p) :
      ENNReal.ofReal (Real.exp (p.ρ s * |k|) * (1 + |k|) * ‖u s k‖) =
        ENNReal.ofReal (Real.exp (p.ρ s * |k|) * (1 + |k|)) * ENNReal.ofReal ‖u s k‖ :=
    ENNReal.ofReal_mul (by positivity)
  simp_rw [← ofReal_norm, ← he]
  exact ENNReal.continuous_ofReal.comp ((Real.continuous_exp.comp
    (hr.mul continuous_const)).mul continuous_const |>.mul ht.norm)

theorem bound (u : FieldPath F) (s : Span p) :
    Bound (p.ρ s) (lift (u s)) (cap p u) := by
  refine ae_of_all _ fun k => ?_
  rw [cap,iSup_apply,lift,← ofReal_norm,LinearIsometryEquiv.norm_map,ofReal_norm]
  exact le_iSup (fun t : Span p => Wiener.joint 1 (p.ρ t) 1 k * ‖u t k‖ₑ) s

theorem budget (w : Physical p c₀ f Λ n₆ n₇ lam shear)
    (h : Stage p lam u z Z v f M U V A N Λ l) :
    total (cap p u) ≤ ENNReal.ofReal (M * epsilon l ^ 3) := by
  refine le_trans ?_ h.cost
  unfold total StripWaveAssembly.mass
  refine lintegral_mono fun k => ?_
  rw [cap,iSup_apply]
  refine iSup_le fun t => le_iSup_of_le (t:ℝ) (le_iSup_of_le t.property ?_)
  rw [Input.joint_eq,← ofReal_norm,
    ← ENNReal.ofReal_mul (by unfold TimeWeight.horizontal; positivity),div_one]
  have hl := SourceQuadraticWindows.positive w.slab t
  apply ENNReal.ofReal_le_ofReal
  rw [TimeWeight.horizontal,mul_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
    (by positivity)) (norm_nonneg _)

theorem lift_integrable (h : Regular p u) (hc : total (cap p u) < ⊤) (s : Span p) :
    Integrable (lift (u s)) mixed := by
  have hm := (reindex (KernelProfile.both_eq F)).continuous.comp_stronglyMeasurable
    (h.meas s s.property)
  exact ((bound u s).graph hm.aestronglyMeasurable hc).integrable
    (p.radius _ ⟨p.ha.1.trans s.property.1,s.property.2⟩).1

theorem lift_value {v : ℝ → J F 1} (h : Integrable v mixed)
    (x : ℝ) (y : profile F.ε) :
    value (lift v) x y = WaveKernel.value F 1 (synth mixed v x) y := by
  let e := (reindex (KernelProfile.both_eq F)).toContinuousLinearEquiv.toContinuousLinearMap
  have h' : synth mixed (lift v) x = e (synth mixed v x) := StarProduct.synth_map e h x
  have hy : (y:ℝ) ∈ both F := by rw [KernelProfile.both_eq]; exact y.property
  rw [value,h']
  change coordCLM _ 1 0 y (reindex (KernelProfile.both_eq F) _) = _
  rw [LateSourcePhysical.coord_reindex,WaveKernel.value,Compactness.rep_of_mem _ hy]
  rfl

open SourceCouplingSlow (path)
open SourceShearWindows (slowMap slowGraph)
open SlowStrip (Scales)
variable {p₀ : Scales} {j : ℕ} {b : p₀.Fourier (VerticalJet.domain F.ε) j}

theorem slow_value (D : LateData α C c₁ lo m l) (hm : 1 ≤ j)
    (hu : SlowSymmetry.Valid b) (τ : ℝ → p₀.I)
    (s : Icc (start D) 0) (X : ℝ) (y : profile F.ε) :
    value (background D (path F hm b τ) s) X y =
      (SlowProfile.output b ((τ s,X),y) : ℂ) := by
  have hy : (y:ℝ) ∈ both F := by rw [KernelProfile.both_eq]; exact y.property
  have hv := SlowSynthesis.raw_integrable b (τ s)
  have ht := (slowMap F hm).integrable_comp hv
  have hi : Integrable (path F hm b τ s) mixed :=
    Mixed.integrable_ofDensity_iff.mpr ht
  have hband : (y:ℝ) ∈ LevelGraph.bands F.ε := by rw [← LevelVelocity.both_eq F]; exact hy
  rw [background,lift_value hi,SourceCouplingSlow.path_eq,
    slowGraph,StarProduct.synth_map _ hv,← hu.eq _ _ hband,SlowSymmetry.value_mem _ _ _ hband]
  simp only [SlowSynthesis.synthesis,SlowSynthesis.wave,SlowSynthesis.factor,
    pow_zero,mul_one,p₀.clamp_eq]
  let v := synth volume (fun k => Scales.Symbol.raw b k (τ s)) X
  change WaveKernel.value F 1 (GraphFront.lower F hm ((SlowProjection.front F j).symm v)) y =
    coordCLM _ j 0 _ v
  rw [WaveKernel.value,GraphFront.lower_zero,Compactness.rep_of_mem _ hy,
    ← SlowProjection.front_eq _ _ _ hy, LinearIsometryEquiv.apply_symm_apply]
  rfl

end Background

section Continuity

theorem continuous_transform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {I : Type*} [TopologicalSpace I] [FirstCountableTopology I]
    {f : I → ℝ → E} {r : I → ℝ} {G : Majorant}
    (h : ∀ s, Integrable (f s) mixed ∧ Bound (r s) (f s) G)
    (hg : AEMeasurable G mixed) (hG : total G < ⊤) (hr : ∀ s, 0 ≤ r s)
    (hc : ∀ k, Continuous (fun t => f t k)) (X : ℝ) :
    Continuous (fun s => synth mixed (f s) X) := by
  refine continuous_of_dominated
    (F := fun s k => Complex.exp (↑(k*X)*Complex.I) • f s k)
    (fun s => (Push.integrable_phase (h s).1 measurable_id X).1) ?_
    (integrable_toReal_of_lintegral_ne_top hg hG.ne)
    (ae_of_all _ fun k => (hc k).const_smul _)
  intro s
  filter_upwards [(h s).2,ae_lt_top' hg hG.ne] with k hk hf
  simp only [norm_smul,Complex.norm_exp_ofReal_mul_I,one_mul]
  rw [← ENNReal.ofReal_le_iff_le_toReal hf.ne,ofReal_norm]
  exact (le_mul_of_one_le_left (by positivity) (AnalyticGraph.one_le_joint 1 (hr s) 1 k)).trans hk

theorem continuous_synthesis {I : Type*} [TopologicalSpace I] [FirstCountableTopology I]
    {f : I → Coeff F} {r : I → ℝ} {G : Majorant}
    (h : ∀ s, Integrable (f s) mixed ∧ Bound (r s) (f s) G)
    (hg : AEMeasurable G mixed) (hG : total G < ⊤) (hr : ∀ s, 0 ≤ r s)
    (hc : ∀ k, Continuous (fun t => f t k)) (X : ℝ) (y : profile F.ε) :
    Continuous (fun s => value (f s) X y) :=
  (coordCLM _ 1 0 y).continuous.comp (continuous_transform h hg hG hr hc X)

end Continuity

section Wave

def waveCost (U V N : ℝ) := 8 * Real.exp (U/16) * (1+V) + N

theorem wave_bound (w : Physical p c₀ f Λ n₆ n₇ lam shear)
    (h : Stage p lam u z Z v f M U V A N Λ l)
    (hf : f ≤ U) (hV : 0 ≤ V) (hr : ∀ s : Span p, p.ρ s ≤ f/16) :
    SourceTail.Bound (Icc p.a 0) 2 p.ρ (weight p.T p.h p.r₀ p.ω)
      (travel z p.L f Z) (waveCost U V N) (majorant (U/16) (1+V) p.L f Z) := by
  have hx := h.wave p.n₆ h.six
  obtain ⟨_,_,_,_,_,he,hl⟩ := hx
  have hω : WaveVarying.base p.Q p.n₆ p.L f p.T = p.ω := by
    rw [p.w.endpoint,WaveVarying.base,Real.rpow_natCast,h.growth,w.amplitude]
    rfl
  rw [hω] at he
  rw [WaveVarying.lateWeight,hω,← h.growth,StripWave.terminal,← w.amplitude] at hl
  have hz (s : ℝ) (hs : s ∈ Icc p.a 0) :
      StripWave.amplitude p.L f s ≤ weight p.T p.h p.r₀ p.ω s ∧
      ‖z s‖ ≤ (1+V) * weight p.T p.h p.r₀ p.ω s := by
    rcases lt_or_ge s (-p.T) with ht|ht
    · rw [weight,ite_eq_left ht]
      exact ⟨(he _ ⟨hs.1,ht.le⟩).1,(he _ ⟨hs.1,ht.le⟩).2.1⟩
    exact ⟨(hl _ ⟨ht,hs.2⟩).1,(hl _ ⟨ht,hs.2⟩).2.1⟩
  exact (SourceTail.inputs (I := Icc p.a 0) (ρ := p.ρ)
    (b := weight p.T p.h p.r₀ p.ω) (z := z) (V := 1+V) (v := 0) h.tail p.hL w.slab.frequency
    (fun _ hs => hs.2) (fun s hs => hr ⟨s,hs⟩)
    (show f/16 ≤ U/16 by gcongr) zero_le_one (by rw [norm_zero]; positivity)
    (fun s hs => (hz s hs).1) (fun s hs => (hz s hs).2)
    (fun s hs => by simpa only [map_zero,smul_zero,add_zero,one_mul] using (hz s hs).2)).1

theorem wave_cont (h : Stage p lam u z Z v f M U V A N Λ l) (k : ℝ) :
    Continuous (fun s : Span p => StripSourceResidual.wave F (travel z p.L f Z s) k) := by
  by_cases hk : k ∈ range Mixed.integers
  · obtain ⟨j,rfl⟩ := hk
    have hc : ContinuousOn (fun s => travel z p.L f Z s j) (Icc p.a 0) :=
      (SourceTailWindows.line_cont h.cont j).add ((SourceTail.low F).continuous.comp_continuousOn
        (SourceTailWindows.residual_cont h.tail j))
    simp only [Mixed.integers_apply,StripSourceResidual.wave,Mixed.assemble_int]
    exact (reindex (KernelProfile.both_eq F)).continuous.comp hc.domRestrict
  simp [StripSourceResidual.wave,Mixed.assemble,hk]
  exact continuous_const

variable {x : ℤ → J F 1}

theorem wave_value (hi : Integrable (StripSourceResidual.wave F x) mixed)
    (X : ℝ) (y : profile F.ε) :
    value (StripSourceResidual.wave F x) X y =
      ∑' k : ℤ, Complex.exp (↑((k:ℝ)*X)*Complex.I) * WaveKernel.value F 1 (x k) y := by
  let e := coordCLM (profile F.ε) 1 0 y
  let a := fun k => e (StripSourceResidual.wave F x k)
  have hu : Integrable a mixed := e.integrable_comp hi
  have hq : (∫ k, Complex.exp (↑(k*X : ℝ)*Complex.I) • a k) = 0 := by
    refine Eq.trans (integral_congr_ae (g := fun _ => (0:ℂ)) ?_) (integral_zero ..)
    filter_upwards [Mixed.assemble_ae 0
      (fun k => reindex (KernelProfile.both_eq F) (x k))] with k hk
    simp [a,StripSourceResidual.wave,hk]
  change e (synth mixed _ X) = _
  rw [← StarProduct.synth_map e hi, synth,
    Mixed.integral_mixed (Push.integrable_phase (S := fun k => k) hu measurable_id X),
    hq,zero_add]
  refine tsum_congr fun k => ?_
  have hy : (y:ℝ) ∈ both F := by rw [KernelProfile.both_eq]; exact y.property
  simp only [a,e,StripSourceResidual.wave,Mixed.assemble_int,smul_eq_mul]
  rw [LateSourcePhysical.coord_reindex,WaveKernel.value,Compactness.rep_of_mem _ hy]
  rfl

theorem wave_real (hi : Integrable (StripSourceResidual.wave F x) mixed)
    (ho : SourceTailRegular.Odd x) (X : ℝ) (y : profile F.ε) :
    value (StripSourceResidual.wave F x) X y =
      ((value (StripSourceResidual.wave F x) X y).re : ℂ) := by
  rw [wave_value hi]
  symm
  apply Complex.conj_eq_iff_re.mp
  rw [Complex.conj_tsum]
  refine Eq.trans ?_ ((Equiv.neg ℤ).tsum_eq (fun k =>
    Complex.exp (↑((k:ℝ)*X)*Complex.I) * WaveKernel.value F 1 (x k) y))
  refine tsum_congr fun k => ?_
  have hv := ho.real (-k)
  rw [neg_neg] at hv
  simp [← WaveSymmetry.jet_apply,hv,← Complex.exp_conj]

end Wave

theorem plus {v w : Coeff F} (hv : Integrable v mixed) (hw : Integrable w mixed)
    (X : ℝ) (y : profile F.ε) :
    value (v+w) X y = value v X y + value w X y := by
  simp only [value,synth,Pi.add_apply,smul_add]
  rw [integral_add (Push.integrable_phase (S := fun k => k) hv measurable_id X)
    (Push.integrable_phase (S := fun k => k) hw measurable_id X),map_add]

end Gsqg.LateSourceExteriorData

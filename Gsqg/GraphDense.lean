module

public import Gsqg.GraphLinearDifference
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Analysis.Normed.Operator.Extend

@[expose] public section

/-!
# Dense subspace for the extension in Proposition 3.10(a)

The vertical measure is the restriction of Lebesgue measure with
density φ². No positivity at the endpoints is required. Simple
functions in frequency are used with finite-measure supports, so the
proof applies both to the mixed measure and the pure atomic measure.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Gsqg.GraphDense
open GraphLinear VerticalJet

variable {E : Set ℝ} [CompactSpace E] (P : Data E) {μ : Measure ℝ}

def verticalMeasure := (volume.restrict E).withDensity (fun y => ENNReal.ofReal (phi P y ^ 2))

instance : IsFiniteMeasure (verticalMeasure P) := by
  have hE : IsCompact E := isCompact_iff_compactSpace.mpr inferInstance
  have hc : Continuous (phi P) := P.signed.regular.continuous.abs.sqrt
  exact isFiniteMeasure_withDensity_ofReal
    ((hc.pow 2).continuousOn.integrableOn_compact hE).integrable.hasFiniteIntegral

abbrev Energy := Lp ℂ 2 (verticalMeasure P)
abbrev Target (μ : Measure ℝ) := Lp (Energy P) 1 μ

theorem on_set : ∀ᵐ y ∂verticalMeasure P, y ∈ E :=
  (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace E)).measurableSet)

theorem admissible (F : C(E,ℂ)) : MemLp (ModeContinuity.ext F) 2 (verticalMeasure P) := by
  have hE : IsCompact E := isCompact_iff_compactSpace.mpr inferInstance
  apply (memLp_const (μ := verticalMeasure P) (p := 2) ‖F‖).mono'
    (ModeContinuity.ext_measurable hE.measurableSet F).aestronglyMeasurable
  filter_upwards [on_set P] with y hy
  rw [ModeContinuity.ext_apply _ hy]
  exact F.norm_coe_le_norm _

def into : C(E,ℂ) →ₗ[ℂ] Energy P where
  toFun F := (admissible P F).toLp _
  map_add' F G := by
    apply Lp.ext
    filter_upwards [(admissible P (F+G)).coeFn_toLp,(admissible P F).coeFn_toLp,
      (admissible P G).coeFn_toLp,Lp.coeFn_add ((admissible P F).toLp _)
        ((admissible P G).toLp _),on_set P] with y h hF hG he hy
    rw [h,he,Pi.add_apply,hF,hG,ModeContinuity.ext_apply _ hy,ModeContinuity.ext_apply _ hy,
      ModeContinuity.ext_apply _ hy,add_apply]
  map_smul' a F := by
    apply Lp.ext
    filter_upwards [(admissible P (a • F)).coeFn_toLp,(admissible P F).coeFn_toLp,
      Lp.coeFn_smul a ((admissible P F).toLp _),on_set P] with y h hF he hy
    rw [RingHom.id_apply,h,he,Pi.smul_apply,hF,ModeContinuity.ext_apply _ hy,
      ModeContinuity.ext_apply _ hy,smul_apply]

theorem norm_into (F : C(E,ℂ)) : ‖into P F‖ = ModeContinuity.weighted (phi P) F := by
  have hc : Continuous (phi P) := P.signed.regular.continuous.abs.sqrt
  change ‖(admissible P F).toLp _‖ = _
  rw [← Real.sqrt_sq (norm_nonneg _),Weighted.toLp_norm_sq,ModeContinuity.weighted]
  unfold verticalMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (show Measurable (fun y => ENNReal.ofReal (phi P y ^ 2)) from (hc.pow 2).measurable.ennreal_ofReal) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,mul_pow]

def profileMap : C(E,ℂ) →L[ℂ] Energy P :=
  (into P).mkContinuous ‖energy P‖ fun F => by
    have h := (energy P).le_opNorm F
    rw [norm_into]
    exact (KernelFrequency.norm_energyMap (P.signed.profile_weight P.shape (Nat.zero_le 1)) F).symm.le.trans h

theorem profile_norm (F : C(E,ℂ)) :
    ‖profileMap P F‖ₑ = ENNReal.ofReal (ModeContinuity.weighted (phi P) F) := by
  rw [← ofReal_norm]
  exact congrArg _ (norm_into P F)

theorem profile_dense : DenseRange (profileMap P) := by
  refine (BoundedContinuousFunction.toLp_denseRange ℂ (verticalMeasure P) ℝ
    (p := 2) (by norm_num)).mono ?_
  rintro _ ⟨f,rfl⟩
  let F : C(E,ℂ) := ⟨fun y => f y, f.continuous.comp continuous_subtypeVal⟩
  refine ⟨F,?_⟩
  apply Lp.ext
  filter_upwards [(admissible P F).coeFn_toLp,
    BoundedContinuousFunction.coeFn_toLp 2 (verticalMeasure P) ℝ f,on_set P] with t h hf ht
  exact h.trans ((ModeContinuity.ext_apply F ht).trans hf.symm)

def atZero : Jet E 0 →L[ℂ] Energy P :=
  (profileMap P).comp (component E 0 0)

theorem atZero_dense : DenseRange (atZero P) := by
  refine (profile_dense P).mono ?_
  rintro _ ⟨F,rfl⟩
  exact ⟨ofPieces E 0 (fun _ => F) (fun i => Fin.elim0 i),rfl⟩

section Lift

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]

def inputs (μ : Measure ℝ) (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    Submodule ℂ (ℝ → X) where
  carrier := {f | StronglyMeasurable f ∧ Integrable f μ}
  zero_mem' := ⟨stronglyMeasurable_zero,integrable_zero _ _ _⟩
  add_mem' := fun hf hg => ⟨hf.1.add hg.1,hf.2.add hg.2⟩
  smul_mem' := fun c _ hf => ⟨stronglyMeasurable_const.smul hf.1,hf.2.smul c⟩

variable (μ) (T : X →L[ℂ] Y)

def lift : inputs μ X →ₗ[ℂ] Lp Y 1 μ where
  toFun f := (T.integrable_comp f.property.2).toL1 _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(T.integrable_comp (f+g).property.2).coeFn_toL1,
      (T.integrable_comp f.property.2).coeFn_toL1,(T.integrable_comp g.property.2).coeFn_toL1,
      Lp.coeFn_add ((T.integrable_comp f.property.2).toL1 _)
        ((T.integrable_comp g.property.2).toL1 _)] with k h h₁ h₂ h₃
    rw [h,h₃,Pi.add_apply,h₁,h₂]
    exact map_add T _ _
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(T.integrable_comp (c • f).property.2).coeFn_toL1,
      (T.integrable_comp f.property.2).coeFn_toL1,
      Lp.coeFn_smul c ((T.integrable_comp f.property.2).toL1 _)] with k h h₁ h₂
    rw [RingHom.id_apply,h,h₂,Pi.smul_apply,h₁]
    exact map_smul T _ _

theorem lift_coe (f : inputs μ X) : ⇑(lift μ T f) =ᵐ[μ] (fun k => T (f.val k)) :=
  (T.integrable_comp f.property.2).coeFn_toL1

theorem lift_dense (hT : DenseRange T) : DenseRange (lift μ T) := by
  let W := LinearMap.range (lift μ T)
  change ∀ y, y ∈ W.topologicalClosure
  refine Lp.induction (μ := μ) (p := 1) (E := Y) (by norm_num)
    (fun y => y ∈ W.topologicalClosure) ?_ ?_ ?_
  · intro c s hs hf
    rw [Lp.simpleFunc.coe_indicatorConst]
    have hc : Continuous (fun d : Y => indicatorConstLp 1 hs hf.ne d) := by
      refine ((lipschitzWith_iff_norm_sub_le (C := (μ s).toNNReal)).mpr ?_).continuous
      intro a b
      rw [indicatorConstLp_sub,norm_indicatorConstLp (by norm_num) (by norm_num)]
      simp only [ENNReal.toReal_one,div_one,Real.rpow_one,measureReal_def,
        ENNReal.coe_toNNReal_eq_toReal,mul_comm,le_refl]
    refine hT.induction_on c (W.isClosed_topologicalClosure.preimage hc) ?_
    intro d
    apply W.le_topologicalClosure
    let f : inputs μ X := ⟨s.indicator (fun _ => d),stronglyMeasurable_const.indicator hs,
      memLp_one_iff_integrable.mp (memLp_indicator_const 1 hs.nullMeasurableSet d (.inr hf.ne))⟩
    refine ⟨f,Lp.ext ?_⟩
    filter_upwards [lift_coe μ T f,indicatorConstLp_coeFn (p := 1) (hs := hs) (hμs := hf.ne)
      (c := T d)] with k hk hi
    rw [hk,hi]
    change T (s.indicator (fun _ => d) k) = _
    by_cases h : k ∈ s <;> simp [h]
  · intro f g _ _ _ hf hg
    exact W.topologicalClosure.add_mem hf hg
  · exact W.isClosed_topologicalClosure

end Lift

open GraphFrequency GraphCoupling Wiener
open GraphLinear (factor)
variable [SigmaFinite μ] (Z : ℝ → Jet E 1) (z : inputs μ (Jet E 0))

def multiplier (μ : Measure ℝ) (Z : ℝ → Jet E 1) : ℝ≥0∞ :=
  energyConstant P * GraphLinear.factor * (2 * bracket μ 0 (sigma Z))

omit [SigmaFinite μ] in
/-- The input norm uses only the vertical weighted L² measurement. -/
theorem input_norm :
    ‖lift μ (atZero P) z‖ₑ = bracket μ 0 (tau P z.val) := by
  rw [bracket_eq (measurable_tau P z.val z.property.1)]
  change ‖((atZero P).integrable_comp z.property.2).toL1 _‖ₑ = _
  rw [Integrable.eNorm_toL1]
  apply lintegral_congr
  intro k
  simp only [analytic,zero_mul,Real.exp_zero,ENNReal.ofReal_one,mul_one]
  exact profile_norm P _

omit [SigmaFinite μ] in
theorem multiplier_finite (hZ : StronglyMeasurable Z) (hi : Integrable Z μ) :
    multiplier P μ Z < ⊤ := ENNReal.mul_lt_top
  (ENNReal.mul_lt_top ENNReal.ofReal_lt_top GraphLinear.factor_lt)
  (ENNReal.mul_lt_top (by norm_num) (sigma_finite Z hZ hi))

theorem extension_bound (hm : StripMeasure μ) (hZ : StronglyMeasurable Z)
    (hs : AnalyticGraph.mass μ 1 0 P.L Z ≤ 1/32)
    {G : ℕ → ℝ → C(E,ℂ)} (ha : Absolute μ (analytic 0) (linear G))
    (hb : Bounds μ (sigma Z) (ell P Z) (tau P z.val) (energyConstant P)
      (fun q k => energy P (linear G q k))) :
    let hi := ha.integrable (analytic_ge_one (le_refl 0))
    ‖((profileMap P).integrable_comp hi).toL1 _‖ ≤
      (multiplier P μ Z).toReal * ‖lift μ (atZero P) z‖ := by
  intro hi
  have hsmall : bracket μ 0 (ell P Z) ≤ 1/32 := (ell_bracket P Z hZ).le.trans hs
  have hx : AnalyticGraph.IsGraph μ 1 0 P.L Z :=
    ⟨hZ.aestronglyMeasurable,hs.trans_lt (by norm_num)⟩
  have h : ‖((profileMap P).integrable_comp hi).toL1 _‖ₑ ≤
      multiplier P μ Z * ‖lift μ (atZero P) z‖ₑ := by
    rw [Integrable.eNorm_toL1,input_norm]
    have hm' := measurable_sandwich μ (sigma Z) (envelope μ (ell P Z)) (tau P z.val)
    have he := bracket_sandwich (conv hm) (zero hm) (le_refl 0) hsmall (sigma Z) (tau P z.val)
    rw [bracket_eq hm'] at he
    simp only [analytic,zero_mul,Real.exp_zero,ENNReal.ofReal_one,mul_one] at he
    unfold multiplier
    rw [mul_assoc (_ * GraphLinear.factor)]
    refine le_trans ?_ (mul_le_mul_right he (energyConstant P * GraphLinear.factor))
    rw [← lintegral_const_mul _ hm']
    apply lintegral_mono_ae
    filter_upwards [energy_bounds P Z z.val ha hb] with k hk
    exact (profile_norm P _).le.trans hk.1
  have hfin := ENNReal.mul_lt_top (multiplier_finite P Z hZ (hx.integrable le_rfl))
    (show ‖lift μ (atZero P) z‖ₑ < ⊤ from eNorm_lt_top)
  simpa only [ENNReal.toReal_mul,toReal_eNorm] using ENNReal.toReal_mono hfin.ne h

end Gsqg.GraphDense

end


/-!
# Extension of the linear coupling to L¹ of the vertical energy space

The first slot is an arbitrary continuous profile with integrable norm.
Linearity follows by disintegrating the absolutely integrable raw term,
then invoking uniqueness of inverse Fourier synthesis. The extension
uses the bound in the weighted norm, including its full scaling factor.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Gsqg.GraphExtension
open GraphDense GraphFrequency GraphLinear VerticalJet GraphLinearJet
open GraphLinearDifference (term)
open KernelFubini (scalar)
open Gsqg.Multilinear (delta)
open Compactness (rep)
open StarProduct (synth)
open Wiener (Absolute analytic analytic_ge_one)

variable {μ : Measure ℝ} {E : Set ℝ} [CompactSpace E] (P : Data E)
    (Z : space μ P.L E) (z w : inputs μ (Jet E 0))

def entry (q : ℕ) (x : ℝ) (y : E) :=
  term P z.val (fun _ : Fin (q+1) => Z) x y

/-- A single distinguished direction appears exactly once. -/
theorem split (q : ℕ) (x : ℝ) (y : E) (t : (Fin (q+2) → ℝ) × ℝ × ℝ) :
    entry P Z z q x y t =
      kernel P q y t.2 * (delta P.L x y (fun k => rep (component E 0 0 (z.val k)))
        (t.1 0) t.2 * ∏ j : Fin (q+1),
          delta P.L x y (fun k => rep (component E 1 0 (Z.val k))) (t.1 j.succ) t.2) := by
  let V := GraphLinearDifference.slots P z.val (fun _ : Fin (q+1) => Z)
  have hz : scalar V 0 0 = fun k => rep (component E 0 0 (z.val k)) :=
    funext fun k => ext_eq_rep _
  have hZ (j : Fin (q+1)) : scalar V 0 j.succ =
      fun k => rep (component E 1 0 (Z.val k)) :=
    funext fun k => ext_eq_rep _
  change kernel P q y t.2 * (∏ i, delta P.L x y (scalar V 0 i) (t.1 i) t.2) = _
  rw [Fin.prod_univ_succ,hz]
  simp_rw [hZ]

variable [SigmaFinite μ]

theorem entry_integrable (q : ℕ) (x : ℝ) (y : E) :
    Integrable (entry P Z z q x y) (Multilinear.joint (Fin (q+2)) μ) :=
  GraphLinearDifference.integrable P z.val _ z.property.1 z.property.2 x y

def moment (q : ℕ) (x : ℝ) (y : E) :=
  ∫ t, entry P Z z q x y t ∂Multilinear.joint (Fin (q+2)) μ

theorem add (q : ℕ) (x : ℝ) (y : E) :
    moment P Z (z+w) q x y = moment P Z z q x y + moment P Z w q x y := by
  unfold moment
  rw [← integral_add (entry_integrable P Z z q x y) (entry_integrable P Z w q x y)]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [split,Submodule.coe_add,Pi.add_apply,map_add,rep_add,delta]
  ring

omit [SigmaFinite μ] in
theorem smul (c : ℂ) (q : ℕ) (x : ℝ) (y : E) :
    moment P Z (c • z) q x y = c • moment P Z z q x y := by
  unfold moment
  rw [← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [split,Submodule.coe_smul,Pi.smul_apply,delta,
    map_smul,rep_smul,smul_eq_mul]
  ring

theorem inverse {q : ℕ} {G : ℝ → C(E,ℂ)}
    (hG : Bound P Z.val z.val μ q G) (x : ℝ) (y : E) :
    synth μ G x y = moment P Z z q x y := by
  have h : GraphLinearDifference.Bound P z.val (fun _ => Z) (0 : Fin (q+1)) G := hG
  exact GraphLinearDifference.inverse P z.val _ z.property.1 z.property.2 h x y

variable {G : inputs μ (Jet E 0) → ℕ → ℝ → C(E,ℂ)}

structure Choice (G : inputs μ (Jet E 0) → ℕ → ℝ → C(E,ℂ)) : Prop where
  bound : ∀ (z : inputs μ (Jet E 0)) q, Bound P Z.val z.val μ q (G z q)
  absolute : ∀ z, Absolute μ (analytic 0) (linear (G z))
  energy : ∀ z : inputs μ (Jet E 0), Bounds μ (sigma Z.val) (ell P Z.val) (tau P z.val) (energyConstant P)
    (fun q k => GraphLinear.energy P (linear (G z) q k))

theorem choose (hm : StripMeasure μ) (hs : AnalyticGraph.mass μ 1 0 P.L Z.val ≤ 1/32) :
    ∃ G, Choice P Z G := by
  choose F hf ha _ _ hb using fun z : inputs μ (Jet E 0) =>
    coupling P Z.val z.val hm le_rfl Z.property.1 z.property.1 hs z.property.2
  exact ⟨F,hf,ha,hb⟩

theorem coeff_add (hm : StripMeasure μ) (h : Choice P Z G) (q : ℕ) :
    G (z+w) q =ᵐ[μ] G z q + G w q := by
  apply hm.injective (h.bound (z+w) q).integrable
    ((h.bound z q).integrable.add (h.bound w q).integrable)
  funext x
  ext y
  have he : synth μ (G z q + G w q) x = synth μ (G z q) x + synth μ (G w q) x := by
    unfold synth
    simp_rw [Pi.add_apply,smul_add]
    exact integral_add (Push.integrable_phase (S := fun t => t) (h.bound z q).integrable measurable_id x)
      (Push.integrable_phase (S := fun t => t) (h.bound w q).integrable measurable_id x)
  rw [he,add_apply,inverse P Z _ (h.bound (z+w) q),add,
    inverse P Z _ (h.bound z q),inverse P Z _ (h.bound w q)]

theorem coeff_smul (hm : StripMeasure μ) (h : Choice P Z G) (c : ℂ) (q : ℕ) :
    G (c • z) q =ᵐ[μ] c • G z q := by
  apply hm.injective (h.bound (c • z) q).integrable ((h.bound z q).integrable.smul c)
  funext x
  ext y
  have he : synth μ (c • G z q) x = c • synth μ (G z q) x := by
    unfold synth
    simp_rw [Pi.smul_apply,smul_comm _ c]
    rw [integral_smul]
  rw [he,smul_apply,inverse P Z _ (h.bound (c • z) q),smul,
    inverse P Z _ (h.bound z q)]

def output (h : Choice P Z G) : Target P μ :=
  ((profileMap P).integrable_comp ((h.absolute z).integrable
    (analytic_ge_one (le_refl 0)))).toL1 _

omit [SigmaFinite μ] in
theorem output_ae (h : Choice P Z G) :
    ⇑(output P Z z h) =ᵐ[μ] (fun k => profileMap P (∑' q, linear (G z) q k)) :=
  ((profileMap P).integrable_comp ((h.absolute z).integrable
    (analytic_ge_one (le_refl 0)))).coeFn_toL1

def onInputs (hm : StripMeasure μ) (h : Choice P Z G) :
    inputs μ (Jet E 0) →ₗ[ℂ] Target P μ where
  toFun z := output P Z z h
  map_add' z w := by
    apply Lp.ext
    have hw := analytic_ge_one (le_refl 0)
    filter_upwards [output_ae P Z (z+w) h,output_ae P Z z h,output_ae P Z w h,
      Lp.coeFn_add (output P Z z h) (output P Z w h),
      (h.absolute z).ae_summable hw,(h.absolute w).ae_summable hw,
      ae_all_iff.mpr (coeff_add P Z z w hm h)] with k hu hz hw' ha hs ht hk
    rw [hu,ha,Pi.add_apply,hz,hw',← map_add,← hs.of_norm.tsum_add ht.of_norm]
    simp only [linear,hk,Pi.add_apply,smul_add]
  map_smul' c z := by
    apply Lp.ext
    filter_upwards [output_ae P Z (c • z) h,output_ae P Z z h,Lp.coeFn_smul c (output P Z z h),
      (h.absolute z).ae_summable (analytic_ge_one (le_refl 0)),
      ae_all_iff.mpr (coeff_smul P Z z hm h c)] with k hu hz ha hs hk
    rw [RingHom.id_apply,hu,ha,Pi.smul_apply,hz,← map_smul,← hs.of_norm.tsum_const_smul c]
    simp only [linear,hk,Pi.smul_apply,smul_comm _ c]

/-- This operator is defined on all of L¹(μ;L²(E;φ²dy)), where
μ can be either strip measure. It agrees with every choice of the Fourier
coefficients of the coupling. -/
theorem extension (hm : StripMeasure μ) (hs : AnalyticGraph.mass μ 1 0 P.L Z.val ≤ 1/32) :
    ∃ B : Target P μ →L[ℂ] Target P μ,
      (∀ y, ‖B y‖ ≤ (multiplier P μ Z.val).toReal * ‖y‖) ∧
      ∀ (z : inputs μ (Jet E 0)) (H : ℕ → ℝ → C(E,ℂ)),
      (∀ q, Bound P Z.val z.val μ q (H q)) →
      ⇑(B (lift μ (atZero P) z)) =ᵐ[μ]
        (fun k => profileMap P (∑' q, linear H q k)) := by
  obtain ⟨G,h⟩ := choose P Z hm hs
  have hd := lift_dense μ (atZero P) (atZero_dense P)
  have hb (z : inputs μ (Jet E 0)) : ‖onInputs P Z hm h z‖ ≤
      (multiplier P μ Z.val).toReal * ‖lift μ (atZero P) z‖ :=
    extension_bound P Z.val z hm Z.property.1 hs (h.absolute z) (h.energy z)
  refine ⟨(onInputs P Z hm h).extendOfNorm (lift μ (atZero P)),
    LinearMap.norm_extendOfNorm_apply_le hd _ hb,?_⟩
  intro z H hH
  rw [LinearMap.extendOfNorm_eq hd ⟨_,hb⟩]
  refine (output_ae P Z z h).trans ?_
  filter_upwards [ae_all_iff.mpr (fun q => GraphFrequency.unique hm (h.bound z q) (hH q))]
    with k hk
  simp only [linear,hk]

omit [SigmaFinite μ] in
theorem extension_unique {B D : Target P μ →L[ℂ] Target P μ}
    (h : ∀ z, B (lift μ (atZero P) z) = D (lift μ (atZero P) z)) : B = D := by
  have hd := lift_dense μ (atZero P) (atZero_dense P)
  ext1 y
  exact hd.induction_on y (isClosed_eq B.continuous D.continuous) h

end Gsqg.GraphExtension

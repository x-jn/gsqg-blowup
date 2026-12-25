module

public import Gsqg.StripVelocityJets
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-!
# The strip potential for bounded measurable data

Lemma 5.11(i). An integrable kernel smooth off the origin, with integrable
first derivatives, gives a C¹ potential even for discontinuous data. Almost
every line parallel to a fixed displacement misses the singularity. Integrate
the increment on those lines, then use continuity of translations in L¹ to
obtain a Fréchet derivative.
-/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology
namespace Gsqg.StripPotentialGradient

open MatrixContinuity (turn rotatedGradient)
open LevelVelocity (Gd Kd)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : ℝ} {k : Point → E} {W G : Field}

local instance planeHaar : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  infer_instance

/-- In source-point coordinates all the spatial variation lies in k. -/
def convolution (k : Point → E) (W : Field) (x : Point) : E :=
  ∫ y, W y • k (x-y)

theorem pairing (hk : Integrable k) (hw : AEStronglyMeasurable W volume)
    (hb : ∀ y, |W y| ≤ B) (x : Point) :
    Integrable (fun y => W y • k (x-y)) :=
  ((integrable_comp_sub_left k x).mpr hk).bdd_smul B hw
    (.of_forall fun y => by rw [Real.norm_eq_abs]; exact hb _)

omit [NormedSpace ℝ E] in
theorem translation (hk : Integrable k) :
    Continuous (fun x : Point => ((integrable_comp_sub_left k x).mpr hk).toL1
      (fun y => k (x-y))) := by
  let g : Point → C(Point,Point) := fun x => ⟨fun y => x-y,continuous_const.sub continuous_id⟩
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry g
    (continuous_fst.sub continuous_snd)
  have hp (x : Point) : MeasurePreserving (g x) volume volume :=
    volume.measurePreserving_sub_left x
  exact continuous_const.compMeasurePreservingLp hg hp ENNReal.one_ne_top
    (f := fun _ => hk.toL1 k)

theorem convolution_continuous (hk : Integrable k) (hw : AEStronglyMeasurable W volume)
    (hb : ∀ y, |W y| ≤ B) : Continuous (convolution k W) := by
  let v (x : Point) := ((integrable_comp_sub_left k x).mpr hk).toL1 (fun y => k (x-y))
  have h (x z : Point) : dist (convolution k W z) (convolution k W x) ≤ B * dist (v z) (v x) := by
    have hx := (integrable_comp_sub_left k x).mpr hk
    have hz := (integrable_comp_sub_left k z).mpr hk
    rw [dist_eq_norm,convolution,convolution,← integral_sub (pairing hk hw hb z)
      (pairing hk hw hb x),L1.dist_eq_integral_dist,← integral_const_mul]
    have hi := ((L1.integrable_coeFn (v z)).sub (L1.integrable_coeFn (v x))).norm
    have hi' : Integrable (fun y => B * dist (v z y) (v x y)) := by
      simp_rw [dist_eq_norm]
      exact hi.const_mul _
    refine norm_integral_le_of_norm_le hi' ?_
    filter_upwards [hz.coeFn_toL1,hx.coeFn_toL1] with y hy hy'
    change ‖W y • k (z-y) - W y • k (x-y)‖ ≤ B *
      dist (hz.toL1 _ y) (hx.toL1 _ y)
    rw [hy,hy',dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hb y) (norm_nonneg _)
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (h x) ?_
  have hc : Continuous (fun z => B * dist (v z) (v x)) :=
    continuous_const.mul ((translation hk).dist continuous_const)
  simpa only [dist_self,mul_zero] using hc.tendsto x

/-- A line through a fixed point is null in the plane. This also handles
the zero displacement, when it reduces to a single point. -/
theorem misses (x h : Point) :
    ∀ᵐ y : Point, ∀ t : ℝ, x + t • h - y ≠ 0 := by
  let S := Submodule.span ℝ ({h} : Set Point)
  have hS : S ≠ ⊤ := by
    intro he
    have hd : Module.finrank ℝ S ≤ 1 := finrank_span_le_card ({h} : Set Point)
    rw [he,finrank_top,show Module.finrank ℝ Point = 2 by simp [Point,Module.finrank_prod]] at hd
    omega
  have hs : ∀ᵐ y : Point, y ∉ S := by
    rw [ae_iff]
    simp only [not_not]
    exact Measure.addHaar_submodule volume S hS
  filter_upwards [(volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae hs] with y hy
  intro t he
  apply hy
  change x-y ∈ S
  rw [← sub_eq_zero.mp he,sub_add_cancel_left]
  exact S.neg_mem (S.smul_mem t (Submodule.subset_span (mem_singleton h)))

public abbrev time := volume.restrict (Ioc (0:ℝ) 1)

/-- Space-time integrability follows from translation invariance. No
single pointwise majorant uniform along the whole segment is required. -/
theorem segment_integrable {k : Field} (hk : Integrable k) (hm : Measurable k)
    (hw : AEStronglyMeasurable W volume) (hb : ∀ y, |W y| ≤ B) (x h : Point) :
    Integrable (fun p : ℝ × Point => W p.2 * k (x + p.1 • h - p.2)) (time.prod volume) := by
  have hg : Integrable (fun p : ℝ × Point => k (x+p.1 • h-p.2)) (time.prod volume) := by
    have hm' : Measurable (fun p : ℝ × Point => k (x+p.1 • h-p.2)) :=
      hm.comp (by fun_prop : Measurable (fun p : ℝ × Point => x+p.1 • h-p.2))
    rw [integrable_prod_iff hm'.aestronglyMeasurable]
    refine ⟨.of_forall fun t => (integrable_comp_sub_left k (x+t • h)).mpr hk,?_⟩
    have he (t : ℝ) : (∫ y, ‖k (x+t • h-y)‖) = ∫ y, ‖k y‖ :=
      integral_sub_left_eq_self (fun z => ‖k z‖) volume _
    simp_rw [he]
    exact integrable_const _
  exact hg.bdd_smul B (hw.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    (.of_forall fun p => by rw [Function.comp_apply,Real.norm_eq_abs]; exact hb _)

theorem segment (hg : Integrable G) (hd : Integrable (fderiv ℝ G))
    (hs : ∀ y, y ≠ 0 → DifferentiableAt ℝ G y) (hw : AEStronglyMeasurable W volume)
    (hb : ∀ y, |W y| ≤ B) (x h : Point) :
    convolution G W (x+h) - convolution G W x =
      ∫ t in (0:ℝ)..1, convolution (fderiv ℝ G) W (x+t • h) h := by
  let k := fun z => fderiv ℝ G z h
  let L := ContinuousLinearMap.apply ℝ ℝ h
  have hk : Integrable k := L.integrable_comp hd
  have hm : Measurable k := measurable_fderiv_apply_const ℝ G h
  have hi := segment_integrable hk hm hw hb x h
  have he (t : ℝ) : convolution (fderiv ℝ G) W (x+t • h) h =
      ∫ y, W y * k (x+t • h-y) := by
    change L (∫ y, W y • fderiv ℝ G (x+t • h-y)) = _
    rw [← L.integral_comp_comm (pairing hd hw hb _)]
    simp only [map_smul,smul_eq_mul]
    rfl
  simp_rw [he]
  rw [intervalIntegral.integral_of_le zero_le_one,integral_integral_swap hi,
    convolution,convolution,← integral_sub (pairing hg hw hb _) (pairing hg hw hb _)]
  refine integral_congr_ae ?_
  filter_upwards [misses x h,hi.prod_left_ae] with y hy hyi
  have hD (t : ℝ) : HasDerivAt (fun u : ℝ => W y * G (x+u • h-y))
      (W y * k (x+t • h-y)) t := by
    have ht : HasDerivAt (fun u : ℝ => x+u • h-y) h t := by
      simpa only [one_smul] using! (((hasDerivAt_id' t).smul_const h).const_add x).sub_const y
    exact ((hs _ (hy t)).hasFDerivAt.comp_hasDerivAt t ht).const_mul _
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hyi)
  rw [intervalIntegral.integral_of_le zero_le_one,one_smul,zero_smul,add_zero] at hf
  exact hf.symm

/-- The segment formula plus continuity of the candidate derivative
gives a uniform remainder in all directions. -/
theorem derivative_of_segment {D : Point → Point →L[ℝ] ℝ} {F : Field}
    (hc : Continuous D) (hs : ∀ x h, F (x+h) - F x = ∫ t in (0:ℝ)..1, D (x+t • h) h)
    (x : Point) : HasFDerivAt F (D x) x := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x:=x)) ε hε
  filter_upwards [ball_mem_nhds x hδ] with y hy
  have hd : Continuous (fun t : ℝ => D (x+t • (y-x)) (y-x)) := by fun_prop
  have he : F y - F x - D x (y-x) =
      ∫ t in (0:ℝ)..1, D (x+t • (y-x)) (y-x) - D x (y-x) := by
    rw [intervalIntegral.integral_sub (hd.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const,sub_zero,one_smul,← hs,add_sub_cancel]
  change ‖F y - F x - D x (y-x)‖ ≤ ε * ‖y-x‖
  rw [he]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=ε * ‖y-x‖) ?_).trans ?_
  · intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    have hd' : dist (x+t • (y-x)) x < δ := by
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.1.le,
        ← dist_eq_norm]
      exact (mul_le_of_le_one_left dist_nonneg ht.2).trans_lt hy
    change ‖(D (x+t • (y-x))-D x) (y-x)‖ ≤ _
    exact ((D (x+t • (y-x))-D x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((dist_eq_norm _ _).symm.trans_le (h hd').le) (norm_nonneg _))
  · simp

theorem derivative (hg : Integrable G) (hd : Integrable (fderiv ℝ G))
    (hs : ∀ y, y ≠ 0 → DifferentiableAt ℝ G y) (hw : AEStronglyMeasurable W volume)
    (hb : ∀ y, |W y| ≤ B) (x : Point) :
    HasFDerivAt (convolution G W) (convolution (fderiv ℝ G) W x) x :=
  derivative_of_segment (convolution_continuous hd hw hb) (segment hg hd hs hw hb) x

/-- Standard displacement-coordinate convention of §5. -/
def potential (G W : Field) (x : Point) := ∫ y, G y * W (x-y)

theorem potential_integrable (hg : Integrable G) (hw : AEStronglyMeasurable W volume)
    (hb : ∀ y, |W y| ≤ B) (x : Point) :
    Integrable (fun y => G y * W (x-y)) := by
  have hm := hw.comp_quasiMeasurePreserving
    (volume.measurePreserving_sub_left x).quasiMeasurePreserving
  have hi := hg.bdd_smul B hm (.of_forall fun y => by
    rw [Function.comp_apply,Real.norm_eq_abs]
    exact hb _)
  exact hi.congr (.of_forall fun y => mul_comm (W (x-y)) (G y))

theorem potential_eq (G W : Field) : potential G W = convolution G W := by
  funext x
  have he := integral_sub_left_eq_self (fun y => W y • G (x-y)) volume x
  simp only [sub_sub_cancel,smul_eq_mul,mul_comm] at he
  simpa only [potential,convolution,smul_eq_mul,mul_comm] using he

theorem velocity_eq (hg : Integrable G) (hk : Integrable (rotatedGradient G))
    (hs : ∀ y, y ≠ 0 → DifferentiableAt ℝ G y) (hw : AEStronglyMeasurable W volume)
    (hb : ∀ y, |W y| ≤ B) :
    ContDiff ℝ 1 (potential G W) ∧ rotatedGradient (potential G W) =
      Kernel.convolve (rotatedGradient G) W := by
  have hd : Integrable (fderiv ℝ G) := by
    rw [HeatCutoff.recover_eq]
    exact HeatCutoff.recover.integrable_comp hk
  have he : fderiv ℝ (convolution G W) = convolution (fderiv ℝ G) W :=
    funext fun x => (derivative hg hd hs hw hb x).fderiv
  rw [potential_eq]
  constructor
  · rw [contDiff_one_iff_fderiv,he]
    exact ⟨fun x => (derivative hg hd hs hw hb x).differentiableAt,convolution_continuous hd hw hb⟩
  · rw [LevelVelocity.convolve_eq]
    funext x
    rw [rotatedGradient,he,convolution,← turn.integral_comp_comm (pairing hd hw hb x)]
    simp only [map_smul]
    rfl

variable {ρ : ℝ → ℝ} {C α d : ℝ}

theorem Kd_gradient (hρ : HeatCutoff.Cutoff ρ C) (ha : 0 < α) (h1 : α < 1) (hd : 0 < d)
    (hw : AEStronglyMeasurable W volume) (hb : ∀ y, |W y| ≤ B) :
    ContDiff ℝ 1 (potential (Gd ρ α d) W) ∧
      rotatedGradient (potential (Gd ρ α d) W) = Kd ρ α d W := by
  rw [LevelVelocity.Kd_eq]
  refine velocity_eq (LevelVelocity.Gd_integrable hρ ha h1 hd)
    (LevelVelocity.Kd_integrable hρ h1 hd) ?_ hw hb
  intro y hy
  exact ((MatrixContinuity.potential_smooth (hρ.smooth.of_le (by simp))).contDiffAt
    (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by norm_num)

theorem slice_gradient (hρ : HeatCutoff.Cutoff ρ C) (ha : 0 < α) (h1 : α < 1) (hd : 0 < d)
    (w : LevelGraph.Point → ℝ) (t : ℝ)
    (hw : AEStronglyMeasurable (LevelVelocity.slice w t) volume)
    (hb : ∀ y, |LevelVelocity.slice w t y| ≤ B) :
    ContDiff ℝ 1 (LevelGraph.potential (Gd ρ α d) w t) ∧
      rotatedGradient (LevelGraph.potential (Gd ρ α d) w t) =
        Kd ρ α d (LevelVelocity.slice w t) :=
  Kd_gradient hρ ha h1 hd hw hb

/-- Lemma 5.11(i), in terms of the derivative of the scalar potential,
with bounded measurable strip data and the pointwise uniform error. -/
theorem st_vel_i (hρ : HeatCutoff.Cutoff ρ C) (ha : 0 < α) (h1 : α < 1) :
    ∃ D : ℝ, ∃ K : ℕ → ℝ, 0 < D ∧ (∀ n, 0 < K n) ∧
      ∀ {d e : ℝ} {p : ℝ → ℝ} {W : Field}, 0 < d → KernelProfile.Signed e p →
      AEStronglyMeasurable W volume → (∀ z, W z ∈ Icc (0:ℝ) 1) →
      (∀ z : Point, |z.2| ≤ 85/100 → W z = 1) →
      (∀ z : Point, 115/100 ≤ |z.2| → W z = 0) →
      let F := potential (Gd ρ α d) W
      let V := rotatedGradient F
      let g := V - fun z => (TruncatedDrift.Ud ρ α e d p z.2,0)
      ContDiff ℝ 1 F ∧ V = Kd ρ α d W ∧
      (∀ x, ‖V x‖ ≤ D ∧ |(V x).2| ≤ D * StripVelocityJets.distance p W) ∧
      ContDiffOn ℝ ∞ g StripVelocityJets.zone ∧
      ∀ n : ℕ, ∀ x : Point, |x.2| ≤ 1/2 →
        ‖iteratedFDeriv ℝ n g x‖ ≤ K n * StripVelocityJets.distance p W := by
  obtain ⟨D,K,hD,hK,h⟩ := StripVelocityJets.st_vel_i hρ ha h1
  refine ⟨D,K,hD,hK,?_⟩
  intro d e p W hd hp hw hr hi hs F V g
  have hb (y : Point) : |W y| ≤ 1 := (abs_of_nonneg (hr y).1).trans_le (hr y).2
  obtain ⟨hc,he⟩ := Kd_gradient hρ ha h1 hd hw hb
  refine ⟨hc,he,?_⟩
  dsimp only [g,V,F]
  rw [he]
  exact h hd hp hw hr hi hs

end Gsqg.StripPotentialGradient

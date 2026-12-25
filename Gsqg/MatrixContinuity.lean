module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Continuity of the central velocity gradient

Proposition 5.1 (S4), Lemma 5.11 (i) and the time component of (S5).
Work with the actual convolution on the whole plane. The product norm is the
box norm, as in the support condition for the truncated kernel. The Jacobian
is a continuous linear map from the plane to itself.

The singularity is isolated by subtracting a plateau. Differentiation of the
remaining integral only uses the kernel off the origin. The extra unit in
the radius of the integration set allows the observation point to move.
-/

noncomputable section
open Set MeasureTheory Filter Topology Metric

namespace Gsqg.MatrixContinuity

abbrev Plane := ℝ × ℝ

/-- The velocity kernel is evaluated at the difference of the two variables. -/
def velocity (k : Plane → Plane) (f : Plane → ℝ) (x : Plane) : Plane :=
  ∫ z, f z • k (x - z)

/-- Pointwise properties of a finite cutoff velocity kernel used below.
The size estimate here uses the box norm. -/
structure Cutoff (k : Plane → Plane) (d α C : ℝ) : Prop where
  smooth : ContDiffOn ℝ 1 k {0}ᶜ
  vanish : ∀ z, d < ‖z‖ → k z = 0
  size : ∀ z, z ≠ 0 → ‖k z‖ ≤ C * ‖z‖ ^ (-(1 + α))

variable {k : Plane → Plane} {d α C : ℝ}

/-- The local singularity is integrable in two dimensions when α < 1.
No condition on the value assigned to the kernel at the origin is needed. -/
theorem Cutoff.integrable (hk : Cutoff k d α C) (ha : α < 1) : Integrable k := by
  have hdim : Module.finrank ℝ Plane = 2 := by simp [Plane, Module.finrank_prod]
  have hne : ∀ᵐ z : Plane, z ≠ 0 := by simp [ae_iff]
  have h : IntegrableOn k (ball 0 (d + 1)) := by
    refine integrableOn_ball_of_norm_le_rpow (α := 1 + α) (C := C)
      (by simp [hdim]) (by rw [hdim]; push_cast; linarith) ?_ ?_
    · exact ae_restrict_of_ae (hne.mono fun z hz => hk.size z hz)
    · exact (measurable_of_continuousOn_compl_singleton 0
        hk.smooth.continuousOn).aestronglyMeasurable
  apply h.integrable_of_forall_notMem_eq_zero
  intro z hz
  rw [mem_ball_zero_iff, not_lt] at hz
  exact hk.vanish z (by linarith)

/-- Compact region on which to differentiate the kernel. -/
def region (d : ℝ) : Set Plane :=
  closedBall 0 (d + 1) ∩ {z | 17 / 20 ≤ |z.2|}

theorem compact_region (d : ℝ) : IsCompact (region d) :=
  (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_snd.abs)

/-- The 0.35 gap of Lemma 5.11(i) from the 0.85 plateau. -/
theorem separation {x z : Plane} (hx : x ∈ ball 0 (1/2 : ℝ)) (hz : z ∈ region d) :
    7 / 20 ≤ |(x - z).2| := by
  have h1 : |x.2| < 1 / 2 := by
    rw [← Real.norm_eq_abs]
    exact (norm_snd_le x).trans_lt (mem_ball_zero_iff.mp hx)
  have h2 : 17/20 ≤ |z.2| := hz.2
  have h3 := abs_sub_abs_le_abs_sub z.2 x.2
  rw [abs_sub_comm z.2 x.2] at h3
  change _ ≤ |x.2 - z.2|
  linarith

theorem difference_ne_zero {x z : Plane}
    (hx : x ∈ ball 0 (1/2 : ℝ)) (hz : z ∈ region d) : x - z ≠ 0 := by
  have h := separation hx hz
  intro he
  rw [he] at h
  norm_num at h

/-- If the two profiles have the inner and outer plateaux used in Lemma 5.11,
the error is supported on the actual bands and has magnitude at most one. -/
theorem band_bound {f b : Plane → ℝ}
    (hf : ∀ z, f z ∈ Icc (0:ℝ) 1) (hb : ∀ z, b z ∈ Icc (0:ℝ) 1)
    (hi : ∀ z, |z.2| ≤ 17/20 → f z = 1 ∧ b z = 1)
    (ho : ∀ z, 23/20 ≤ |z.2| → f z = 0 ∧ b z = 0) (z : Plane) :
    |f z - b z| ≤ {w : Plane | 17/20 ≤ |w.2| ∧ |w.2| ≤ 23/20}.indicator
        (fun _ => (1:ℝ)) z := by
  by_cases h : 17/20 ≤ |z.2| ∧ |z.2| ≤ 23/20
  · rw [indicator_of_mem (show z ∈ {w : Plane | 17/20 ≤ |w.2| ∧ |w.2| ≤ 23/20} from h)]
    exact abs_le.mpr ⟨by linarith [(hf z).1, (hb z).2], by linarith [(hf z).2, (hb z).1]⟩
  · rw [indicator_of_notMem (show z ∉ {w : Plane | 17/20 ≤ |w.2| ∧ |w.2| ≤ 23/20} from h)]
    by_cases hl : |z.2| ≤ 17/20
    · simp [(hi z hl).1, (hi z hl).2]
    · have hu : 23/20 ≤ |z.2| := by
        by_contra! h'
        exact h ⟨le_of_not_ge hl, h'.le⟩
      simp [(ho z hu).1, (ho z hu).2]

/-- Subtract the constant profile before restricting the integral. The
restriction is valid on a neighborhood, as required for differentiation. -/
theorem velocity_split (hk : Cutoff k d α C) (ha : α < 1)
    {f : Plane → ℝ} (hf : Continuous f) (hb : ∀ z, f z ∈ Icc (0:ℝ) 1)
    (hi : ∀ z, |z.2| ≤ 17/20 → f z = 1)
    {x : Plane} (hx : x ∈ ball 0 (1/2 : ℝ)) :
    velocity k f x = (∫ z, k z) + ∫ z in region d, (f z - 1) • k (x - z) := by
  have hkn : Integrable (fun z => k (x-z)) :=
    (integrable_comp_sub_left k x).mpr (hk.integrable ha)
  have hfc : Integrable (fun z => f z • k (x-z)) :=
    hkn.bdd_smul 1 hf.aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb z).1]
      exact (hb z).2)
  have hs : ∀ z ∉ region d, (f z - 1) • k (x-z) = 0 := by
    intro z hz
    by_cases hy : |z.2| ≤ 17/20
    · simp [hi z hy]
    have hfar : z ∉ closedBall 0 (d+1) := fun h => hz ⟨h, le_of_not_ge hy⟩
    rw [mem_closedBall_zero_iff, not_le] at hfar
    have hsub : ‖z‖ ≤ ‖x‖ + ‖x-z‖ := by
      simpa [sub_sub_cancel] using norm_sub_le x (x-z)
    rw [hk.vanish (x-z) (by linarith [mem_ball_zero_iff.mp hx]), smul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  simp only [sub_smul, one_smul]
  rw [integral_sub hfc hkn, integral_sub_left_eq_self k volume x, add_comm, sub_add_cancel]
  rfl

private theorem hasFDeriv_kernel (hk : Cutoff k d α C)
    {x z : Plane} (hx : x ∈ ball 0 (1/2 : ℝ)) (hz : z ∈ region d) (a : ℝ) :
    HasFDerivAt (fun y => a • k (y-z)) (a • fderiv ℝ k (x-z)) x := by
  have h : DifferentiableAt ℝ k (x-z) :=
    (hk.smooth.differentiableOn_one _ (difference_ne_zero hx hz)).differentiableAt
      (isOpen_compl_singleton.mem_nhds (difference_ne_zero hx hz))
  have h' := (h.hasFDerivAt.comp (f := fun y => y-z) x (hasFDerivAt_sub_const z)).const_smul a
  rw [ContinuousLinearMap.comp_id] at h'
  exact h'

private theorem hasFDeriv_correction (hk : Cutoff k d α C)
    {g : Plane → ℝ} (hg : Continuous g) :
    HasFDerivAt (fun x => ∫ z in region d, g z • k (x-z))
      (∫ z in region d, g z • fderiv ℝ k (-z)) 0 := by
  let U : Set Plane := ball 0 (1/2 : ℝ)
  let F := fun x z : Plane => g z • k (x-z)
  have hmap : MapsTo (fun p : Plane × Plane => p.1 - p.2) (U ×ˢ region d) {0}ᶜ :=
    fun _ hp => difference_ne_zero hp.1 hp.2
  have hK := compact_region d
  have hU : U ∈ 𝓝 (0 : Plane) := ball_mem_nhds _ (by norm_num)
  have hc : ContinuousOn F.uncurry (U ×ˢ region d) :=
    (hg.comp continuous_snd).continuousOn.smul
      (hk.smooth.continuousOn.comp (continuous_fst.sub continuous_snd).continuousOn hmap)
  have hd : ∀ z ∈ region d, DifferentiableOn ℝ (fun x => F x z) U :=
    fun z hz x hx => (hasFDeriv_kernel hk hx hz (g z)).differentiableAt.differentiableWithinAt
  have hc' : ContinuousOn (fun p => fderiv ℝ (fun y => F y p.2) p.1) (U ×ˢ region d) := by
    refine ContinuousOn.congr
      ((hg.comp continuous_snd).continuousOn.smul
        ((hk.smooth.continuousOn_fderiv_of_isOpen isOpen_compl_singleton le_rfl).comp
          (continuous_fst.sub continuous_snd).continuousOn hmap)) ?_
    intro p hp
    exact (hasFDeriv_kernel hk hp.1 hp.2 (g p.2)).fderiv
  have H := hasFDerivAt_integral_of_continuousOn_fderiv_of_t2Space (μ := volume)
    (F := F) hU hK hK.measure_lt_top.ne Subset.rfl hc hd hc'
  have he : (∫ z in region d, fderiv ℝ (fun x => F x z) 0) =
      ∫ z in region d, g z • fderiv ℝ k (-z) := by
    apply setIntegral_congr_fun hK.measurableSet
    intro z hz
    simpa only [zero_sub] using (hasFDeriv_kernel hk (mem_of_mem_nhds hU) hz (g z)).fderiv
  rw [he] at H
  exact H

/-- Differentiation at the origin after removing the singular part. -/
theorem velocity_hasFDerivAt (hk : Cutoff k d α C) (ha : α < 1)
    {f : Plane → ℝ} (hf : Continuous f) (hb : ∀ z, f z ∈ Icc (0:ℝ) 1)
    (hi : ∀ z, |z.2| ≤ 17/20 → f z = 1) :
    HasFDerivAt (velocity k f)
      (∫ z in region d, (f z - 1) • fderiv ℝ k (-z)) 0 := by
  have h := (hasFDeriv_correction hk (hf.sub (continuous_const (y := (1:ℝ)))))
  apply (h.const_add (∫ z, k z)).congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds (0:Plane) (show 0 < (1/2:ℝ) by norm_num)] with x hx
  exact velocity_split hk ha hf hb hi hx

/-- Integrability of the derivative kernel on the region. Compactness is
only used at a fixed finite cutoff. -/
theorem integrable_derivative (hk : Cutoff k d α C) :
    IntegrableOn (fun z => fderiv ℝ k (-z)) (region d) := by
  apply ContinuousOn.integrableOn_compact (compact_region d)
  apply (hk.smooth.continuousOn_fderiv_of_isOpen
    isOpen_compl_singleton le_rfl).comp continuous_neg.continuousOn
  intro z hz
  have h := difference_ne_zero (mem_ball_self (show 0 < (1/2 : ℝ) by norm_num)) hz
  change -z ≠ 0
  simpa only [zero_sub] using h

private theorem integrable_correction (hk : Cutoff k d α C)
    {f : Plane → ℝ} (hf : Continuous f) (hb : ∀ z, f z ∈ Icc (0:ℝ) 1) :
    IntegrableOn (fun z => (f z - 1) • fderiv ℝ k (-z)) (region d) := by
  exact (integrable_derivative hk).bdd_smul 1
    (hf.sub (continuous_const (y := (1:ℝ)))).aestronglyMeasurable
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]
      change |f z - 1| ≤ 1
      exact abs_le.mpr ⟨by linarith [(hb z).1], by linarith [(hb z).2]⟩)

/-- The decomposition in (S4) with the fixed background b. No differentiability
of the transported graph or its inverse enters this identity. -/
theorem gradient_split (hk : Cutoff k d α C) (ha : α < 1)
    {f b : Plane → ℝ} (hf : Continuous f) (hb : Continuous b)
    (hff : ∀ z, f z ∈ Icc (0:ℝ) 1) (hbb : ∀ z, b z ∈ Icc (0:ℝ) 1)
    (hi : ∀ z, |z.2| ≤ 17/20 → f z = 1 ∧ b z = 1) :
    fderiv ℝ (velocity k f) 0 = fderiv ℝ (velocity k b) 0 +
      ∫ z in region d, (f z - b z) • fderiv ℝ k (-z) := by
  rw [(velocity_hasFDerivAt hk ha hf hff (fun z h => (hi z h).1)).fderiv,
      (velocity_hasFDerivAt hk ha hb hbb (fun z h => (hi z h).2)).fderiv]
  rw [add_comm, ← sub_eq_iff_eq_add, ← integral_sub
    (integrable_correction hk hf hff) (integrable_correction hk hb hbb)]
  apply setIntegral_congr_fun (compact_region d).measurableSet
  intro z _
  change (f z-1) • fderiv ℝ k (-z) - (b z-1) • fderiv ℝ k (-z) = _
  apply ContinuousLinearMap.ext
  intro u
  change (f z - 1) • (fderiv ℝ k (-z) u) - (b z - 1) • (fderiv ℝ k (-z) u) =
    (f z - b z) • (fderiv ℝ k (-z) u)
  rw [← sub_smul, sub_sub_sub_cancel_right]

/-- Continuity in any first countable parameter, for example a closed time
interval. Joint continuity of the profile suffices, with no bounds on its
time derivative. In particular no time derivatives at the join are used. -/
theorem continuous_velocity_gradient {T : Type*} [TopologicalSpace T]
    [FirstCountableTopology T] (hk : Cutoff k d α C) (ha : α < 1)
    {W : T → Plane → ℝ} (hW : Continuous W.uncurry)
    (hbound : ∀ t z, W t z ∈ Icc (0:ℝ) 1)
    (hi : ∀ t z, |z.2| ≤ 17/20 → W t z = 1) :
    Continuous (fun t => fderiv ℝ (velocity k (W t)) 0) := by
  have hW' : ∀ t, Continuous (W t) :=
    fun t => hW.comp (continuous_const.prodMk continuous_id)
  have he : ∀ t, fderiv ℝ (velocity k (W t)) 0 =
      ∫ z in region d, (W t z - 1) • fderiv ℝ k (-z) :=
    fun t => (velocity_hasFDerivAt hk ha (hW' t) (hbound t) (hi t)).fderiv
  simp_rw [he]
  apply continuous_of_dominated (bound := fun z => ‖fderiv ℝ k (-z)‖)
  · intro t
    exact (integrable_correction hk (hW' t) (hbound t)).aestronglyMeasurable
  · intro t
    refine Eventually.of_forall fun z => ?_
    have hu : |W t z - 1| ≤ 1 :=
      abs_le.mpr ⟨by linarith [(hbound t z).1], by linarith [(hbound t z).2]⟩
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) hu
  · exact (integrable_derivative hk).norm
  · refine Eventually.of_forall fun z => ?_
    have ht : Continuous (fun t => W t z) :=
      hW.comp (continuous_id.prodMk continuous_const)
    exact (ht.sub continuous_const).smul continuous_const

/-- Support of the derivative, including the boundary of each band. -/
theorem gradient_band {W : Plane → ℝ}
    (hi : ∀ z, |z.2| ≤ 17/20 → W z = 1)
    (ho : ∀ z, 23/20 ≤ |z.2| → W z = 0)
    {z : Plane} (hz : fderiv ℝ W z ≠ 0) :
    17/20 ≤ |z.2| ∧ |z.2| ≤ 23/20 := by
  have hc : ContinuousAt (fun z : Plane => |z.2|) z := continuous_snd.abs.continuousAt
  constructor
  · by_contra! h
    have h1 : W =ᶠ[𝓝 z] (fun _ => (1:ℝ)) :=
      (hc.eventually (gt_mem_nhds h)).mono fun w hw => hi w (le_of_lt hw)
    exact hz (by rw [h1.fderiv_eq]; simp)
  · by_contra! h
    have h0 : W =ᶠ[𝓝 z] (fun _ => (0:ℝ)) :=
      (hc.eventually (lt_mem_nhds h)).mono fun w hw => ho w (le_of_lt hw)
    exact hz (by rw [h0.fderiv_eq]; simp)

/-- In (H3) and (H4) the first field is specified only on a box and the
second away from the central band. The transport term on the target strip
does not depend on either extension. -/
theorem exterior_extension_independent {W : Plane → ℝ}
    (hi : ∀ z, |z.2| ≤ 17/20 → W z = 1)
    (ho : ∀ z, 23/20 ≤ |z.2| → W z = 0)
    {R γ : ℝ} (hR : 1 ≤ R) (hγ : γ ≤ 1/16)
    {V₀ V₀' V₁ V₁' : Plane → Plane}
    (h₀ : ∀ z : Plane, |z.1| ≤ 2*R → |z.2| ≤ 2*R → V₀ z = V₀' z)
    (h₁ : ∀ z : Plane, 2*γ < |z.2| → V₁ z = V₁' z)
    {z : Plane} (hz : |z.1| ≤ R/2) :
    fderiv ℝ W z (V₀ z + V₁ z) = fderiv ℝ W z (V₀' z + V₁' z) := by
  by_cases he : fderiv ℝ W z = 0
  · simp [he]
  obtain ⟨hl, hu⟩ := gradient_band hi ho he
  rw [h₀ z (by linarith) (by linarith), h₁ z (by linarith)]

/-- Testing the trace of a continuous linear map against the two
coordinate vectors. This keeps the norm on matrices equal to the
operator norm, as in the preceding integral estimates. -/
def trace2 : (Plane →L[ℝ] Plane) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.apply ℝ Plane (1,0)) +
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.apply ℝ Plane (0,1))

theorem trace2_apply (A : Plane →L[ℝ] Plane) :
    trace2 A = (A (1,0)).1 + (A (0,1)).2 := rfl

/-- The rotation convention is J(a,b) = (-b,a). -/
def turn : (Plane →L[ℝ] ℝ) →L[ℝ] Plane :=
  (-ContinuousLinearMap.apply ℝ ℝ (0,1)).prod (ContinuousLinearMap.apply ℝ ℝ (1,0))

def rotatedGradient (G : Plane → ℝ) : Plane → Plane := fun z => turn (fderiv ℝ G z)

theorem trace2_rotatedGradient {G : Plane → ℝ} {z : Plane}
    (hG : ContDiffAt ℝ 2 G z) :
    trace2 (fderiv ℝ (rotatedGradient G) z) = 0 := by
  have hDG : ContDiffAt ℝ 1 (fderiv ℝ G) z := hG.fderiv_right (by norm_num)
  have hrot : HasFDerivAt (rotatedGradient G)
      (turn.comp (fderiv ℝ (fderiv ℝ G) z)) z :=
    turn.hasFDerivAt.comp z (hDG.differentiableAt one_ne_zero).hasFDerivAt
  rw [hrot.fderiv]
  change -(fderiv ℝ (fderiv ℝ G) z (1,0) (0,1)) +
    fderiv ℝ (fderiv ℝ G) z (0,1) (1,0) = 0
  rw [hG.isSymmSndFDerivAt (by simp) (1,0) (0,1), neg_add_cancel]

theorem cutoff_rotatedGradient {G : Plane → ℝ}
    (hG : ContDiffOn ℝ 2 G {0}ᶜ) (hs : ∀ z, d < ‖z‖ → G z = 0)
    (hd : ∀ z, z ≠ 0 → ‖fderiv ℝ G z‖ ≤ C * ‖z‖ ^ (-(1 + α))) :
    Cutoff (rotatedGradient G) d α C where
  smooth := by
    have hDG : ContDiffOn ℝ 1 (fderiv ℝ G) {0}ᶜ :=
      hG.fderiv_of_isOpen isOpen_compl_singleton (by norm_num)
    exact turn.contDiff.comp_contDiffOn hDG
  vanish := by
    intro z hz
    have h : G =ᶠ[𝓝 z] (fun _ => (0:ℝ)) :=
      (continuous_norm.continuousAt.eventually (lt_mem_nhds hz)).mono fun w hw => hs w hw
    rw [rotatedGradient, h.fderiv_eq]
    simp
  size := by
    intro z hz
    apply le_trans _ (hd z hz)
    change ‖(-(fderiv ℝ G z (0,1)), fderiv ℝ G z (1,0))‖ ≤ ‖fderiv ℝ G z‖
    rw [Prod.norm_mk, norm_neg]
    exact max_le (by simpa using (fderiv ℝ G z).le_opNorm ((0,1):Plane))
      (by simpa using (fderiv ℝ G z).le_opNorm ((1,0):Plane))

/-- The trace-free assertion of (S4), without regularity of the scalar
beyond the hypotheses already used for its central derivative. -/
theorem trace2_velocity {G : Plane → ℝ}
    (hG : ContDiffOn ℝ 2 G {0}ᶜ) (hk : Cutoff (rotatedGradient G) d α C)
    (ha : α < 1) {f : Plane → ℝ} (hf : Continuous f)
    (hb : ∀ z, f z ∈ Icc (0:ℝ) 1) (hi : ∀ z, |z.2| ≤ 17/20 → f z = 1) :
    trace2 (fderiv ℝ (velocity (rotatedGradient G) f) 0) = 0 := by
  rw [(velocity_hasFDerivAt hk ha hf hb hi).fderiv,
    ← trace2.integral_comp_comm (integrable_correction hk hf hb)]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro z hz
  have hn := difference_ne_zero (mem_ball_self (show 0 < (1/2 : ℝ) by norm_num)) hz
  rw [zero_sub] at hn
  have hG' := hG.contDiffAt (isOpen_compl_singleton.mem_nhds hn)
  change trace2 ((f z - 1) • fderiv ℝ (rotatedGradient G) (-z)) = 0
  rw [map_smul, trace2_rotatedGradient hG', smul_zero]

/-- Local uniform convergence in (S5) only needs to be checked on a
fixed compact region at fixed d. The bound is independent of time. -/
theorem gradient_difference_bound (hk : Cutoff k d α C) (ha : α < 1)
    {f b : Plane → ℝ} (hf : Continuous f) (hb : Continuous b)
    (hff : ∀ z, f z ∈ Icc (0:ℝ) 1) (hbb : ∀ z, b z ∈ Icc (0:ℝ) 1)
    (hi : ∀ z, |z.2| ≤ 17/20 → f z = 1 ∧ b z = 1)
    {ε : ℝ} (he : ∀ z ∈ region d, |f z - b z| ≤ ε) :
    ‖fderiv ℝ (velocity k f) 0 - fderiv ℝ (velocity k b) 0‖ ≤
      ε * ∫ z in region d, ‖fderiv ℝ k (-z)‖ := by
  rw [gradient_split hk ha hf hb hff hbb hi, add_sub_cancel_left, ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((integrable_derivative hk).norm.const_mul ε)
  filter_upwards [ae_restrict_mem (compact_region d).measurableSet] with z hz
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (he z hz) (norm_nonneg _)

/-! ## The finite-cutoff potential

Uniformity in the cutoff scale follows by writing the potential on a
sphere with a second variable equal to the ratio of radius to cutoff.
This avoids taking absolute values of its singular derivatives at zero.
-/

def scaledPotential (ρ : ℝ → ℝ) (c α : ℝ) (p : Plane × ℝ) : ℝ :=
  ρ (p.1.1 * p.2) * ρ (p.1.2 * p.2) *
    (c * (p.1.1 ^ 2 + p.1.2 ^ 2) ^ (-α / 2))

/-- The product cutoff of §3 and §6. The two coordinates have the
same physical scale, and d is the side half-width of the supporting box. -/
def potential (ρ : ℝ → ℝ) (c α d : ℝ) (z : Plane) : ℝ :=
  scaledPotential ρ c α (z, d⁻¹)

variable {ρ : ℝ → ℝ} {c : ℝ}

theorem scaledPotential_smooth (hρ : ContDiff ℝ 2 ρ) :
    ContDiffOn ℝ 2 (scaledPotential ρ c α) {p | p.1 ≠ 0} := by
  unfold scaledPotential
  apply ContDiffOn.mul
  · fun_prop
  apply ContDiffOn.mul contDiffOn_const
  apply ContDiffOn.rpow_const_of_ne (by fun_prop)
  intro p hp h
  apply hp
  apply Prod.ext
  · change p.1.1 = 0
    nlinarith [sq_nonneg p.1.2]
  · change p.1.2 = 0
    nlinarith [sq_nonneg p.1.1]

theorem potential_smooth (hρ : ContDiff ℝ 2 ρ) :
    ContDiffOn ℝ 2 (potential ρ c α d) {0}ᶜ :=
  (scaledPotential_smooth hρ).comp
    (f := fun z : Plane => (z,d⁻¹)) (by fun_prop) (fun _ hz => hz)

theorem potential_vanish (hs : ∀ x, 1 ≤ |x| → ρ x = 0) (hd : 0 < d)
    (z : Plane) (hz : d < ‖z‖) : potential ρ c α d z = 0 := by
  have aux : ∀ x : ℝ, d < |x| → ρ (x * d⁻¹) = 0 := by
    intro x hx
    apply hs
    rw [← div_eq_mul_inv, abs_div, abs_of_pos hd, le_div_iff₀ hd, one_mul]
    exact hx.le
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, lt_max_iff] at hz
  rcases hz with hx | hy
  · simp [potential, scaledPotential, aux _ hx]
  · simp [potential, scaledPotential, aux _ hy]

theorem potential_dilate {r : ℝ} (hr : 0 < r) (u : Plane) :
    potential ρ c α d (r • u) = r ^ (-α) * scaledPotential ρ c α (u, r/d) := by
  have hp : ((r * u.1) ^ 2 + (r * u.2) ^ 2) ^ (-α / 2) =
      r ^ (-α) * (u.1 ^ 2 + u.2 ^ 2) ^ (-α / 2) := by
    rw [show (r * u.1) ^ 2 + (r * u.2) ^ 2 = r ^ 2 * (u.1 ^ 2 + u.2 ^ 2) by ring,
      Real.mul_rpow (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)),
      ← Real.rpow_natCast, ← Real.rpow_mul hr.le, show (↑(2:ℕ):ℝ) * (-α/2) = -α by
        push_cast
        ring]
  simp only [potential, scaledPotential, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hp,
    show r * u.1 * d⁻¹ = u.1 * (r/d) by ring,
    show r * u.2 * d⁻¹ = u.2 * (r/d) by ring]
  ring

private theorem sphere_bound (hρ : ContDiff ℝ 2 ρ) (c α : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Plane, ‖u‖ = 1 → ∀ t ∈ Icc (0:ℝ) 1,
      ‖fderiv ℝ (scaledPotential ρ c α) (u,t)‖ ≤ C := by
  let S := sphere (0:Plane) 1 ×ˢ Icc (0:ℝ) 1
  have hS : IsCompact S := (isCompact_sphere _ _).prod isCompact_Icc
  have hp : IsOpen {p : Plane × ℝ | p.1 ≠ 0} := isOpen_ne_fun continuous_fst continuous_const
  have hs : S ⊆ {p : Plane × ℝ | p.1 ≠ 0} := by
    intro p h
    have h₁ : ‖p.1‖ = 1 := mem_sphere_zero_iff_norm.mp h.1
    exact norm_ne_zero_iff.mp (by rw [h₁]; exact one_ne_zero)
  obtain ⟨M,hM⟩ := hS.exists_bound_of_continuousOn
    (((scaledPotential_smooth (c := c) (α := α) hρ).continuousOn_fderiv_of_isOpen
      hp (by norm_num)).mono hs)
  exact ⟨max M 0, le_max_right _ _, fun u hu t ht =>
    (hM (u,t) ⟨mem_sphere_zero_iff_norm.mpr hu, ht⟩).trans (le_max_left _ _)⟩

private theorem scaled_derivative (hρ : ContDiff ℝ 2 ρ) (c α d : ℝ)
    {r : ℝ} (hr : 0 < r) {u : Plane} (hu : u ≠ 0) (v : Plane) :
    r * fderiv ℝ (potential ρ c α d) (r • u) v =
      r ^ (-α) * fderiv ℝ (scaledPotential ρ c α) (u, r/d) (v,0) := by
  have hp : IsOpen {p : Plane × ℝ | p.1 ≠ 0} := isOpen_ne_fun continuous_fst continuous_const
  have hP : DifferentiableAt ℝ (potential ρ c α d) (r • u) :=
    ((potential_smooth hρ).contDiffAt
      (isOpen_compl_singleton.mem_nhds (smul_ne_zero hr.ne' hu))).differentiableAt (by norm_num)
  have hQ : DifferentiableAt ℝ (scaledPotential ρ c α) (u,r/d) :=
    ((scaledPotential_smooth hρ).contDiffAt
      (hp.mem_nhds (show (u,r/d) ∈ {p : Plane × ℝ | p.1 ≠ 0} from hu))).differentiableAt
      (by norm_num)
  have h₁ := hP.hasFDerivAt.comp (f := fun w : Plane => r • w) u
    ((hasFDerivAt_id (𝕜 := ℝ) u).const_smul r)
  have h₂ := (hQ.hasFDerivAt.comp (f := fun w : Plane => (w,r/d)) u
    ((hasFDerivAt_id (𝕜 := ℝ) u).prodMk (hasFDerivAt_const (r/d) u))).const_smul
      (r ^ (-α))
  have he := h₁.unique (h₂.congr_of_eventuallyEq
    (Eventually.of_forall fun w => potential_dilate hr w))
  have hv := DFunLike.congr_fun he v
  change fderiv ℝ (potential ρ c α d) (r • u) (r • v) =
    r ^ (-α) • fderiv ℝ (scaledPotential ρ c α) (u,r/d) (v,0) at hv
  rw [map_smul] at hv
  exact hv

/-- Kernel size and regularity, uniformly in d, for the product cutoff
defined in §3 and §6. The radial power inside the potential uses the
Euclidean squared radius. -/
theorem potential_cutoff (hρ : ContDiff ℝ 2 ρ) (hs : ∀ x, 1 ≤ |x| → ρ x = 0)
    (c α : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℝ, 0 < d →
      Cutoff (rotatedGradient (potential ρ c α d)) d α C := by
  obtain ⟨C,hC,hbound⟩ := sphere_bound hρ c α
  refine ⟨C,hC,fun d hd => cutoff_rotatedGradient (potential_smooth hρ)
    (potential_vanish hs hd) ?_⟩
  intro z hz
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hpos : 0 ≤ C * ‖z‖ ^ (-(1 + α)) := mul_nonneg hC (Real.rpow_nonneg hr.le _)
  by_cases hsmall : ‖z‖ ≤ d
  · let u := ‖z‖⁻¹ • z
    have hu : ‖u‖ = 1 := by
      rw [show u = ‖z‖⁻¹ • z from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
        inv_mul_cancel₀ hr.ne']
    have hrec : ‖z‖ • u = z := smul_inv_smul₀ hr.ne' z
    have hu' : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
    have hD := hbound u hu (‖z‖/d) ⟨div_nonneg hr.le hd.le, (div_le_one hd).mpr hsmall⟩
    apply ContinuousLinearMap.opNorm_le_bound _ hpos
    intro v
    have hv := scaled_derivative hρ c α d hr hu' v
    rw [hrec] at hv
    have hhv := congrArg norm hv
    rw [norm_mul, norm_mul, Real.norm_of_nonneg hr.le,
      Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)] at hhv
    rw [← mul_le_mul_iff_right₀ hr, hhv]
    calc
      _ ≤ ‖z‖ ^ (-α) * (C * ‖v‖) := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hr.le _)
        simpa using ((fderiv ℝ (scaledPotential ρ c α) (u, ‖z‖/d)).le_opNorm (v,0)).trans
          (mul_le_mul_of_nonneg_right hD (norm_nonneg (v,(0:ℝ))))
      _ = _ := by
        rw [show -(1 + α) = -α - 1 by ring, Real.rpow_sub_one hr.ne']
        field_simp
  · have he : potential ρ c α d =ᶠ[𝓝 z] (fun _ => (0:ℝ)) :=
      (continuous_norm.continuousAt.eventually (lt_mem_nhds (lt_of_not_ge hsmall))).mono
        fun w hw => potential_vanish hs hd w hw
    rw [he.fderiv_eq]
    simpa using hpos

/-- The time continuity and trace conclusions of (S4), with the product-cutoff
kernel itself. The parameter space can be the subtype of a closed interval.
The scalar need only be jointly continuous and have a central plateau. -/
theorem strip_gradient {T : Type*} [TopologicalSpace T] [FirstCountableTopology T]
    (hρ : ContDiff ℝ 2 ρ) (hs : ∀ x, 1 ≤ |x| → ρ x = 0)
    (c : ℝ) (ha : α < 1) (hd : 0 < d)
    {W : T → Plane → ℝ} (hW : Continuous W.uncurry)
    (hbound : ∀ t z, W t z ∈ Icc (0:ℝ) 1)
    (hi : ∀ t z, |z.2| ≤ 17/20 → W t z = 1) :
    let A := fun t => fderiv ℝ (velocity (rotatedGradient (potential ρ c α d)) (W t)) 0
    Continuous A ∧ ∀ t, trace2 (A t) = 0 := by
  obtain ⟨_,_,hK⟩ := potential_cutoff hρ hs c α
  refine ⟨continuous_velocity_gradient (hK d hd) ha hW hbound hi, fun t => ?_⟩
  exact trace2_velocity (potential_smooth hρ) (hK d hd) ha
    (hW.comp (continuous_const.prodMk continuous_id)) (hbound t) (hi t)

/-- Step 5 of §5.11, the map from W to A. Uniform convergence is required
only on the fixed compact spatial region. Time is a free parameter. -/
theorem tendstoUniformly_velocity_gradient {T ι : Type*} {l : Filter ι}
    (hk : Cutoff k d α C) (ha : α < 1)
    {W : T → Plane → ℝ} {V : ι → T → Plane → ℝ}
    (hW : ∀ t, Continuous (W t)) (hV : ∀ i t, Continuous (V i t))
    (hWb : ∀ t z, W t z ∈ Icc (0:ℝ) 1)
    (hVb : ∀ i t z, V i t z ∈ Icc (0:ℝ) 1)
    (hi : ∀ i t z, |z.2| ≤ 17/20 → W t z = 1 ∧ V i t z = 1)
    (h : TendstoUniformlyOn (fun i => (V i).uncurry) W.uncurry l
      (univ ×ˢ region d)) :
    TendstoUniformly (fun i t => fderiv ℝ (velocity k (V i t)) 0)
      (fun t => fderiv ℝ (velocity k (W t)) 0) l := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  let M := ∫ z in region d, ‖fderiv ℝ k (-z)‖
  have hM : 0 ≤ M := integral_nonneg (fun z => norm_nonneg _)
  have hm : 0 < M + 1 := by linarith
  let δ := ε / (M + 1)
  have hδ : 0 < δ := div_pos hε hm
  have ht : δ * M < ε := by
    have he : δ * (M+1) = ε := div_mul_cancel₀ _ hm.ne'
    linarith
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h δ hδ] with i hconv
  intro t
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ ht
  apply gradient_difference_bound hk ha (hW t) (hV i t) (hWb t) (hVb i t) (hi i t)
  intro z hz
  have htz := hconv (t,z) ⟨mem_univ _, hz⟩
  rw [Real.dist_eq] at htz
  exact htz.le

end Gsqg.MatrixContinuity

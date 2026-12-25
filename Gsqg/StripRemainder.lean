module

public import Gsqg.StripExterior
public import Gsqg.HeatCutoff

@[expose] public section

/-!
# Remaining terms in the unprojected field of `ou:V0o`

For a kernel depending smoothly on a cutoff matrix, the same integral
argument applies over the full cell, inside a moving rectangle, or outside
one. The pullback by the inverse frame places the cutoff at the correct
scale. Every continuity assertion is local in the strip index.
-/

noncomputable section
open MeasureTheory Filter Set Real Metric Module
open scoped Topology ContDiff

namespace Gsqg.StripRemainder
open StripRegions MovingFrame StripExterior MixedDeriv

variable {X : Type*} [TopologicalSpace X] {R : ℝ}

private theorem jet_smooth_at {f : Point → Point} {z : Point}
    (hf : ContDiffAt ℝ ∞ f z) (w : List (Fin 2)) :
    ContDiffAt ℝ ∞ (jet w f) z := by
  induction w with
  | nil => exact hf
  | cons i w ih =>
    exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

private theorem diff_nearby {f : Point → Point} {z : Point}
    (hf : ContDiffAt ℝ ∞ f z) (w : List (Fin 2)) :
    ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ (jet w f) y := by
  have h : ContDiffAt ℝ 1 (jet w f) z := (jet_smooth_at hf w).of_le (by simp)
  exact (h.eventually (by simp)).mono fun _ hy => hy.differentiableAt one_ne_zero

private abbrev PairOp := (Point × Point) →L[ℝ] Point

private theorem jet_op {f g : Point → Point} {z : Point}
    (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) (L : PairOp) (w : List (Fin 2)) :
    jet w (fun x => L (f x,g x)) =ᶠ[𝓝 z] fun y => L (jet w f y,jet w g y) := by
  induction w with
  | nil => exact EventuallyEq.rfl
  | cons i w ih =>
    filter_upwards [eventually_eventually_nhds.mpr ih,diff_nearby hf w,diff_nearby hg w]
      with y he h₁ h₂
    have he' : jet w (fun x => L (f x,g x)) =ᶠ[𝓝 y] (fun x => L (jet w f x,jet w g x)) := he
    have hd := L.hasFDerivAt.comp y (h₁.hasFDerivAt.prodMk h₂.hasFDerivAt)
    simp only [jet_cons, he'.fderiv_eq (𝕜 := ℝ)]
    exact congrArg (fun m : Mat => m (Basis.finTwoProd ℝ i)) hd.fderiv

section Regular
variable {F G : X → Point → Point}

private theorem regular_pair (hf : Regular R F) (hg : Regular R G)
    {L : X → PairOp} (hc : Continuous L) :
    Regular R (fun p z => L p (F p z,G p z)) := by
  constructor
  · exact fun p z hz => (L p).contDiff.contDiffAt.comp z
      ((hf.smooth p z hz).prodMk (hg.smooth p z hz))
  · intro w
    apply ((hc.comp continuous_fst).clm_apply ((hf.word w).prodMk (hg.word w))).congr
    exact fun q => (jet_op (hf.smooth q.1 q.2 q.2.property)
      (hg.smooth q.1 q.2 q.2.property) (L q.1) w).self_of_nhds.symm

theorem regular_add (hf : Regular R F) (hg : Regular R G) :
    Regular R (fun p z => F p z + G p z) :=
  regular_pair hf hg (continuous_const (y :=
    ContinuousLinearMap.fst ℝ Point Point + ContinuousLinearMap.snd ℝ Point Point))

theorem regular_sub (hf : Regular R F) (hg : Regular R G) :
    Regular R (fun p z => F p z - G p z) :=
  regular_pair hf hg (continuous_const (y :=
    ContinuousLinearMap.fst ℝ Point Point - ContinuousLinearMap.snd ℝ Point Point))

theorem regular_smul (hf : Regular R F) {c : X → ℝ} (hc : Continuous c) :
    Regular R (fun p z => c p • F p z) :=
  regular_pair hf hf (hc.smul (continuous_const (y := ContinuousLinearMap.fst ℝ Point Point)))

theorem regular_apply (hf : Regular R F) {A : X → Mat} (ha : Continuous A) :
    Regular R (fun p z => A p (F p z)) :=
  regular_pair hf hf (ha.clm_comp (continuous_const (y := ContinuousLinearMap.fst ℝ Point Point)))

private theorem id_word (i : Fin 2) (w : List (Fin 2)) :
    jet (i::w) (id : Point → Point) = fun _ =>
      if w = [] then Basis.finTwoProd ℝ i else 0 := by
  induction w generalizing i with
  | nil => simp
  | cons j w ih =>
    rw [jet_cons,ih j]
    simp

theorem regular_linear {A : X → Mat} (ha : Continuous A) :
    Regular R (fun p z => A p z) := by
  have h : Regular R (fun _ : X => (id : Point → Point)) := by
    constructor
    · exact fun _ _ _ => contDiffAt_id
    · rintro (_|⟨i,w⟩)
      · exact continuous_snd.subtypeVal
      · simp only [id_word]
        exact continuous_const
  exact regular_apply h ha

end Regular

section Integral
variable (d : Rect X) (f : X → Field)

def emptyRect : Rect X := { d with
  r := fun _ => -1
  s := fun _ => -1
  r_cont := continuous_const
  s_cont := continuous_const }

theorem empty_region (p : X) : (emptyRect d).region p = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro _ ⟨z,hz,rfl⟩
  exact (not_lt.mpr (abs_nonneg z.1)) (lt_of_le_of_lt hz.1 (by change (-1:ℝ) < 0; norm_num))

def integrand (K : Triple → Point) (p : X) (ζ y : Point) :=
  f p y • K (ζ,(d.forward p,d.inverse p),y)

theorem all_eq (K : Triple → Point) (p : X) (ζ : Point) :
    integrated (emptyRect d) f K p ζ = ∫ y in cell, integrand d f K p ζ y := by
  rw [integrated,empty_region,sdiff_empty]
  rfl

theorem integrable_model {K : Triple → Point} (hc : Continuous f.uncurry)
    (hK : Continuous K) (p : X) (ζ : Point) :
    IntegrableOn (integrand d f K p ζ) cell := by
  have hh : Continuous (integrand d f K p ζ) :=
    (hc.comp (continuous_const.prodMk continuous_id)).smul
      (hK.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
  exact hh.continuousOn.integrableOn_compact (isCompact_Icc : IsCompact cell)

theorem inside_eq {K : Triple → Point} (hc : Continuous f.uncurry)
    (hK : Continuous K) (p : X) (ζ : Point) :
    (∫ y in cell ∩ d.region p, integrand d f K p ζ y) =
      integrated (emptyRect d) f K p ζ - integrated d f K p ζ := by
  rw [all_eq]
  exact eq_sub_of_add_eq (integral_inter_add_sdiff (d.compact p).measurableSet
    (integrable_model d f hc hK p ζ))

variable [CompactSpace X] [FirstCountableTopology X]

theorem regular_model {K : Triple → Point} (hf : ∀ p, ContDiff ℝ ∞ (f p))
    (hc : Continuous f.uncurry) (hK : ContDiff ℝ ∞ K) :
    Regular R (integrated d f K) := by
  constructor
  · exact fun p _ _ => (integrated_smooth d f hf hK p).contDiffAt
  · intro w
    obtain ⟨L,hL,he⟩ := integrated_word d f hf hK w
    simp only [he]
    exact integrated_continuous d f hc hL.continuous R

end Integral


section SmoothKernel
variable (d : Rect X) (f : X → Field)

def response (k : Mat → Point → Point) (p : X) (ζ y : Point) :=
  f p y • k (d.inverse p) (d.forward p ζ - y)

def inside (k : Mat → Point → Point) (p : X) (ζ : Point) :=
  ∫ y in cell ∩ d.region p, response d f k p ζ y

def outside (k : Mat → Point → Point) (p : X) (ζ : Point) :=
  ∫ y in cell \ d.region p, response d f k p ζ y

def entire (k : Mat → Point → Point) (p : X) (ζ : Point) :=
  ∫ y in cell, response d f k p ζ y

private def cover : ContDiffBump (0 : Point) :=
  ⟨3*π/2, 13*π/8, by positivity, by linarith [pi_pos]⟩

private def extendKernel (k : Mat → Point → Point) (q : Mat × Point) :=
  cover q.2 • k q.1 q.2

private def model (k : Mat → Point → Point) (q : Triple) :=
  extendKernel k (q.2.1.2,q.2.1.1 q.1 - q.2.2)

variable {k : Mat → Point → Point}

private theorem extension_smooth
    (hk : ContDiffOn ℝ ∞ k.uncurry (univ ×ˢ HeatRegularity.box)) :
    ContDiff ℝ ∞ (extendKernel k) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases h : q.2 ∈ HeatRegularity.box
  · have hh := hk.contDiffAt
      ((isOpen_univ.prod isOpen_ball).mem_nhds (show q ∈ univ ×ˢ HeatRegularity.box from
        ⟨mem_univ _,h⟩))
    exact (cover.contDiffAt.comp q contDiffAt_snd).smul hh
  · rw [HeatRegularity.box,mem_ball_zero_iff,not_lt] at h
    apply (contDiffAt_const (c := (0:Point))).congr_of_eventuallyEq
    filter_upwards [continuous_snd.norm.continuousAt.eventually
      (lt_mem_nhds (show 13*π/8 < ‖q.2‖ by linarith [pi_pos]))] with r hr
    rw [extendKernel,cover.zero_of_le_dist (by rw [dist_zero_right]; exact le_of_lt hr),zero_smul]

private theorem model_smooth
    (hk : ContDiffOn ℝ ∞ k.uncurry (univ ×ˢ HeatRegularity.box)) :
    ContDiff ℝ ∞ (model k) :=
  (extension_smooth hk).comp (contDiff_snd.fst.snd.prodMk
    ((contDiff_snd.fst.fst.clm_apply contDiff_fst).sub contDiff_snd.snd))

private theorem response_eq (hs : ∀ p, 2*d.δ p*(2*R) < π/2) (p : X) (ζ : Point)
    (hz : ζ ∈ Compactness.box R) :
    ∀ᶠ z in 𝓝 ζ, EqOn (response d f k p z) (integrand d f (model k) p z) cell := by
  have h : ‖d.forward p ζ‖ < π/2 :=
    ((d.forward_norm p ζ).2.trans (mul_le_mul_of_nonneg_left
      (mem_closedBall_zero_iff.mp hz) (mul_nonneg (by norm_num) (d.pos p).le))).trans_lt (hs p)
  filter_upwards [(d.forward p).continuous.norm.continuousAt.eventually (gt_mem_nhds h)]
    with z hz'
  intro y hy
  rw [TorusKernel.cell_eq,mem_closedBall_zero_iff] at hy
  have hl : ‖d.forward p z‖ < π/2 := hz'
  have hh : ‖d.forward p z - y‖ ≤ 3*π/2 := by linarith [norm_sub_le (d.forward p z) y]
  simp only [integrand,model,extendKernel,response,
    cover.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hh),one_smul]

theorem regular_congr {F G : X → Point → Point} (h : Regular R G)
    (he : ∀ p ζ, ζ ∈ Compactness.box R → F p =ᶠ[𝓝 ζ] G p) :
    Regular R F := by
  constructor
  · exact fun p ζ hz => (h.smooth p ζ hz).congr_of_eventuallyEq (he p ζ hz)
  · exact fun w => (h.word w).congr fun q =>
      (word_congr (he q.1 q.2 q.2.property) w).self_of_nhds.symm

variable [CompactSpace X] [FirstCountableTopology X]

theorem regular_outside (hf : ∀ p, ContDiff ℝ ∞ (f p)) (hc : Continuous f.uncurry)
    (hk : ContDiffOn ℝ ∞ k.uncurry (univ ×ˢ HeatRegularity.box))
    (hs : ∀ p, 2*d.δ p*(2*R) < π/2) :
    Regular R (outside d f k) := by
  apply regular_congr (regular_model d f hf hc (model_smooth hk))
  intro p ζ hz
  filter_upwards [response_eq (k := k) d f hs p ζ hz] with z he
  exact setIntegral_congr_fun (measurableSet_Icc.diff (d.compact p).measurableSet)
    (he.mono sdiff_subset)

theorem regular_entire (hf : ∀ p, ContDiff ℝ ∞ (f p)) (hc : Continuous f.uncurry)
    (hk : ContDiffOn ℝ ∞ k.uncurry (univ ×ˢ HeatRegularity.box))
    (hs : ∀ p, 2*d.δ p*(2*R) < π/2) :
    Regular R (entire d f k) := by
  apply regular_congr (regular_model (emptyRect d) f hf hc (model_smooth hk))
  intro p ζ hz
  filter_upwards [response_eq (k := k) d f hs p ζ hz] with z he
  rw [all_eq]
  exact setIntegral_congr_fun measurableSet_Icc he

theorem regular_inside (hf : ∀ p, ContDiff ℝ ∞ (f p)) (hc : Continuous f.uncurry)
    (hk : ContDiffOn ℝ ∞ k.uncurry (univ ×ˢ HeatRegularity.box))
    (hs : ∀ p, 2*d.δ p*(2*R) < π/2) :
    Regular R (inside d f k) := by
  have hm := model_smooth hk
  apply regular_congr (regular_sub (regular_model (emptyRect d) f hf hc hm)
    (regular_model d f hf hc hm))
  intro p ζ hz
  filter_upwards [response_eq (k := k) d f hs p ζ hz] with z he
  rw [← inside_eq d f hc hm.continuous]
  exact setIntegral_congr_fun (measurableSet_Icc.inter (d.compact p).measurableSet)
    (he.mono inter_subset_left)

end SmoothKernel


section PhysicalKernel
variable {α C : ℝ} {ρ : ℝ → ℝ}

/-- The matrix already includes the factor δ⁻¹. Only d⁻¹ remains. -/
def error (α : ℝ) (ρ : ℝ → ℝ) (d : ℝ) (A : Mat) :=
  HeatCutoff.errorMatrix α ρ (d⁻¹ • A)

theorem error_smooth (hα : 0 < α) (h1 : α < 1) (hc : HeatCutoff.Cutoff ρ C) (d : ℝ) :
    ContDiffOn ℝ ∞ (error α ρ d).uncurry (univ ×ˢ HeatRegularity.box) :=
  (HeatCutoff.joint_smooth hα h1 hc).comp
    (f := fun q : Mat × Point => (d⁻¹ • q.1,q.2))
    (by fun_prop)
    (fun _ hq => ⟨mem_univ _,hq.2⟩)

theorem error_eq (N : Rect X) (p : X) (α : ℝ) (ρ : ℝ → ℝ) (d : ℝ) :
    error α ρ d (N.inverse p) =
      HeatVelocity.kernel α - Kernel.rotate (HeatCutoff.frame (N.unit p))
        (Kernel.velocity (Kernel.potential α (HeatKernel.coefficient α) ρ (N.δ p*d)⁻¹)) := by
  rw [← HeatCutoff.error_rotate, HeatCutoff.error_eq, error, Rect.inverse, smul_smul,
    mul_inv_rev]

theorem regular_smooth (hα : 0 < α) (h1 : α < 1) :
    ContDiffOn ℝ ∞ (Function.uncurry fun _ : Mat => HeatAnalytic.regular α)
      (univ ×ˢ HeatRegularity.box) :=
  (HeatAnalytic.regular_smooth hα h1).comp contDiffOn_snd (fun _ hq => hq.2)

/-- A smooth input under the outside truncation is evaluated on the
complement of the physical rectangle in the cell. -/
theorem outside_eq (N : Rect X) (f : X → Field) (k : Mat → Point → Point) (p : X) (ζ : Point) :
    outside N f k p ζ = TorusKernel.velocity (k (N.inverse p))
      ((N.region p)ᶜ.indicator (f p)) (N.forward p ζ) := by
  rw [outside, TorusKernel.velocity, sdiff_eq, ← setIntegral_indicator
    (N.compact p).measurableSet.compl]
  apply integral_congr_ae
  filter_upwards with y
  by_cases h : y ∈ N.region p <;> simp [h,response]

/-- The two physical convolutions may be separated. Integrability of the
localized kernel follows from the smooth difference and the torus bound. -/
theorem velocity_sub (N : Rect X) (p : X) (d : ℝ)
    (hα : 0 < α) (h1 : α < 1) (hc : HeatCutoff.Cutoff ρ C)
    {f : Field} {B : ℝ} (hf : AEStronglyMeasurable f (volume.restrict cell))
    (hB : ∀ᵐ y ∂volume.restrict cell, ‖f y‖ ≤ B) {x : Point} (hx : ‖x‖ ≤ π/2) :
    TorusKernel.velocity (error α ρ d (N.inverse p)) f x =
      TorusKernel.velocity (HeatVelocity.kernel α) f x -
      TorusKernel.velocity (Kernel.rotate (HeatCutoff.frame (N.unit p))
        (Kernel.velocity (Kernel.potential α (HeatKernel.coefficient α) ρ (N.δ p*d)⁻¹))) f x := by
  let k := Kernel.rotate (HeatCutoff.frame (N.unit p))
    (Kernel.velocity (Kernel.potential α (HeatKernel.coefficient α) ρ (N.δ p*d)⁻¹))
  have hc' : ContinuousOn (fun y => error α ρ d (N.inverse p) (x-y)) cell := by
    apply (error_smooth hα h1 hc d).continuousOn.comp
      (f := fun y : Point => (N.inverse p,x-y))
      (continuous_const.prodMk (continuous_const.sub continuous_id)).continuousOn
    intro y hy
    rw [TorusKernel.cell_eq,mem_closedBall_zero_iff] at hy
    exact ⟨mem_univ _,HeatRegularity.box_mem (by linarith [norm_sub_le x y])⟩
  have hi : Integrable (fun y => f y • error α ρ d (N.inverse p) (x-y)) (volume.restrict cell) :=
    (hc'.integrableOn_compact (isCompact_Icc : IsCompact cell)).bdd_smul B hf hB
  have ht : Integrable (fun y => f y • HeatVelocity.kernel α (x-y)) (volume.restrict cell) :=
    HeatVelocity.convolution_exists hα h1 hf hB x
  have hk : Integrable (fun y => f y • k (x-y)) (volume.restrict cell) := by
    apply (ht.sub hi).congr
    filter_upwards with y
    simp only [Pi.sub_apply,error_eq,smul_sub,sub_sub_cancel,k]
  rw [error_eq,TorusKernel.velocity,TorusKernel.velocity,TorusKernel.velocity,
    ← integral_sub ht hk]
  simp only [Pi.sub_apply,smul_sub,k]

end PhysicalKernel

section Field
open StripSpace StripSpace.Parameters StripSource
variable {a : Parameters} {T : ℝ}

variable (v : Family a T) (j : ℕ) (M : (a.space × Icc 0 T) → Mat)

/-- The complete unprojected field. At Lean index j+1 the current strip
has physical label j+2. The previous sum ends at Lean index j. -/
def raw (O N : Rect (a.space × Icc 0 T)) (ρ : ℝ → ℝ) (d : ℝ) (p : (a.space × Icc 0 T)) (ζ : Point) : Point :=
  N.inverse p
    (exterior O (v.centeredSum j) a.α p ζ - M p (N.forward p ζ)
      + a.amplitude p.1 (j+1) • entire N (v.strip (j+1)) (error a.α ρ d) p ζ
      + outside N (v.tail (j+1)) (error a.α ρ d) p ζ
      + inside N (v.tail (j+1)) (fun _ => HeatAnalytic.regular a.α) p ζ)

theorem tail_smooth (h : StripData.Conclusions a) (p : (a.space × Icc 0 T)) :
    SmoothPeriodic (v.tail j p) := by
  obtain ⟨q,hq,_,_,he⟩ := v.tail_passive h p.1 j
  have hs := hq.slice p.2.property
  rw [he p.2] at hs
  exact hs

variable (δ : (a.space × Icc 0 T) → ℝ) (e : (a.space × Icc 0 T) → Point) (hδ : ∀ p, 0 < δ p)
  (he : ∀ p, dot (e p) (e p) = 1) (hc : Continuous δ) (hec : Continuous e)
  (B : (a.space × Icc 0 T) → ℝ) (hB : Continuous B) {D C : ℝ} (γ : ℝ) {ρ : ℝ → ℝ} (d : ℝ)

/-- The continuity asserted for `V_0^o` in `ou:map`, before applying the L²
projection. It includes the moving tail cutoff on both sides of δON and
the scale and rotation of the Gevrey cutoff. -/
theorem raw_regular (hα : 0 < a.α) (h1 : a.α < 1) (h : StripData.Conclusions a)
    (hR : 2*R < D) (hd : 0 < D) (hb : ∀ p, 1 ≤ B p) (hs : ∀ p, 2*δ p*D ≤ π/2)
    (hM : Continuous M) (hρ : HeatCutoff.Cutoff ρ C) :
    Regular R (raw v j M (older δ e hδ he hc hec B hB D) (later δ e hδ he hc hec R γ) ρ d) := by
  let : TopologicalSpace.MetrizableSpace a.space := a.metrizable
  let : CompactSpace a.space := isCompact_iff_compactSpace.mp a.compact_space
  let N := later δ e hδ he hc hec R γ
  have hs' : ∀ p, 2*N.δ p*(2*R) < π/2 := fun p =>
    (mul_lt_mul_of_pos_left hR (mul_pos (by norm_num) (hδ p))).trans_le (hs p)
  have hk := error_smooth hα h1 hρ d
  have ht := v.continuous_tail h (v.continuous_back hα h1 h) (j+1)
  have htf (p) := (tail_smooth v (j+1) h p).1
  have hA := old_regular v j δ e hδ he hc hec B hB hα h1 h hR hd hb hs
  have hL := regular_linear (R := R) (hM.clm_comp N.forward_continuous)
  have hQ := regular_entire N (v.strip (j+1)) (fun p => (StripMatrix.strip_smooth v (j+1) p).1)
    (v.continuous_strip hα h1 h (j+1)) hk hs'
  have hT := regular_outside N (v.tail (j+1)) htf ht hk hs'
  have hU := regular_inside N (v.tail (j+1)) htf ht (regular_smooth hα h1) hs'
  have ha := (a.continuous_amplitude (j+1)).comp (continuous_fst (Y := Icc 0 T))
  exact regular_apply (regular_add (regular_add
    (regular_add (regular_sub hA hL) (regular_smul hQ ha)) hT) hU) N.inverse_continuous

end Field

end Gsqg.StripRemainder

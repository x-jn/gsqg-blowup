module

public import Gsqg.StripRegions
public import Gsqg.StripMatrix
public import Gsqg.HeatRegularity
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-!
# The exterior contribution to the unprojected field in `ou:V0o`

On the evaluation box, moving the old rectangle keeps the singular kernel
separated from its lattice singularities. A fixed smooth extension on the
resulting closed band permits differentiation to every order, including the
boundary of the evaluation box. The moving indicators are handled separately.
-/

noncomputable section
open MeasureTheory Filter Set Real Metric Module
open scoped Topology ContDiff

namespace Gsqg.StripExterior
open StripRegions MovingFrame HeatVelocity

section Band
variable {α ε : ℝ}

private def near (hε : 0 < ε) : ContDiffBump (0 : Point) :=
  ⟨ε/2, ε, by linarith, by linarith⟩

private def far : ContDiffBump (0 : Point) :=
  ⟨3*π/2, 13*π/8, by positivity, by linarith [pi_pos]⟩

private def safe (α : ℝ) (hε : 0 < ε) (z : Point) : Point :=
  ((1 - near hε z) * far z) • kernel α z

private theorem safe_eq (hε : 0 < ε) {z : Point} (hl : ε ≤ ‖z‖) (hu : ‖z‖ ≤ 3*π/2) :
    safe α hε z = kernel α z := by
  have h : near hε z = 0 := (near hε).zero_of_le_dist (by rw [dist_zero_right]; exact hl)
  rw [safe, h, far.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hu), sub_zero,
    one_mul, one_smul]

private theorem safe_smooth (hα : 0 < α) (h1 : α < 1) (hε : 0 < ε) :
    ContDiff ℝ ∞ (safe α hε) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases h : z = 0
  · subst z
    apply (contDiffAt_const (c := (0 : Point))).congr_of_eventuallyEq
    filter_upwards [ball_mem_nhds (0 : Point) (show 0 < ε/2 by positivity)] with y hy
    rw [safe, (near hε).one_of_mem_closedBall (ball_subset_closedBall hy), sub_self, zero_mul,
      zero_smul]
  by_cases hb : z ∈ HeatRegularity.box
  · have hs : ContDiffAt ℝ ∞ (kernel α) z :=
      (HeatRegularity.component_smooth hα h1
        (show HeatBound.UnitDirection (0,-1) by simp [HeatBound.UnitDirection]) hb h).prodMk
        (HeatRegularity.component_smooth hα h1
          (show HeatBound.UnitDirection (1,0) by simp [HeatBound.UnitDirection]) hb h)
    exact ((contDiffAt_const.sub (near hε).contDiffAt).mul far.contDiffAt).smul hs
  · rw [HeatRegularity.box, mem_ball_zero_iff, not_lt] at hb
    apply (contDiffAt_const (c := (0 : Point))).congr_of_eventuallyEq
    filter_upwards [continuous_norm.continuousAt.eventually
      (lt_mem_nhds (show 13*π/8 < ‖z‖ by linarith [pi_pos]))] with y hy
    rw [safe, far.zero_of_le_dist (by rw [dist_zero_right]; exact le_of_lt hy),
      mul_zero, zero_smul]

end Band

variable {X : Type*} [TopologicalSpace X] (d : Rect X) (f : X → Field)

/-- Spatial argument, forward and inverse transformations, integration variable. -/
abbrev Triple := Point × (Mat × Mat) × Point

/-- A joint kernel with the first variable reserved for spatial differentiation. -/
def integrated (K : Triple → Point) (p : X) (ζ : Point) : Point :=
  ∫ y in cell \ d.region p, f p y • K (ζ,(d.forward p,d.inverse p),y)

private theorem finite_outside (p : X) : volume (cell \ d.region p) ≠ ⊤ :=
  ((measure_mono sdiff_subset).trans_lt (isCompact_Icc : IsCompact cell).measure_lt_top).ne

variable {K : Triple → Point}

private theorem integrand_smooth (hf : ∀ p, ContDiff ℝ ∞ (f p)) (hK : ContDiff ℝ ∞ K)
    (p : X) :
    ContDiff ℝ ∞ (Function.uncurry fun ζ y => f p y • K (ζ,(d.forward p,d.inverse p),y)) :=
  ((hf p).comp contDiff_snd).smul
    (hK.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)))

theorem integrated_smooth (hf : ∀ p, ContDiff ℝ ∞ (f p)) (hK : ContDiff ℝ ∞ K) (p : X) :
    ContDiff ℝ ∞ (integrated d f K p) :=
  (integrand_smooth d f hf hK p).parametric_integral
    (isCompact_Icc : IsCompact cell) sdiff_subset (finite_outside d p)

private def nextK (K : Triple → Point) (e : Point) (t : Triple) : Point :=
  fderiv ℝ K t (e,0,0)

private theorem nextK_smooth (hK : ContDiff ℝ ∞ K) (e : Point) :
    ContDiff ℝ ∞ (nextK K e) :=
  (hK.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

set_option maxHeartbeats 600000 in
private theorem integrated_derivative (hf : ∀ p, ContDiff ℝ ∞ (f p)) (hK : ContDiff ℝ ∞ K)
    (p : X) (ζ e : Point) :
    fderiv ℝ (integrated d f K p) ζ e = integrated d f (nextK K e) p ζ := by
  let H := fun ζ y => f p y • K (ζ,(d.forward p,d.inverse p),y)
  have hH : ContDiffOn ℝ 1 H.uncurry (univ ×ˢ cell) :=
    ((integrand_smooth d f hf hK p).of_le (by simp)).contDiffOn
  have hc : ContinuousOn (fun y => fderiv ℝ (fun z => H z y) ζ) cell :=
    (hH.fderiv_left isOpen_univ (n := 0)).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ hy => ⟨mem_univ _,hy⟩
  have hi : IntegrableOn (fun y => fderiv ℝ (fun z => H z y) ζ) (cell \ d.region p) :=
    (hc.integrableOn_compact (isCompact_Icc : IsCompact cell)).mono_set sdiff_subset
  have hd := hasFDerivAt_integral_of_contDiffOn (f := H) (x₀ := ζ) univ_mem
    (isCompact_Icc : IsCompact cell) (finite_outside d p) sdiff_subset hH
  change fderiv ℝ (fun z => ∫ y in cell \ d.region p, H z y) ζ e = _
  rw [hd.fderiv, ContinuousLinearMap.integral_apply hi]
  apply integral_congr_ae
  filter_upwards with y
  have hk := (hK.differentiable (by simp) (ζ,(d.forward p,d.inverse p),y)).hasFDerivAt
  have hz := (hasFDerivAt_id (𝕜 := ℝ) ζ).prodMk
    (hasFDerivAt_const (𝕜 := ℝ) ((d.forward p,d.inverse p),y) ζ)
  have hh := ((hk.comp ζ hz).const_smul (f p y)).fderiv
  exact congrArg (fun m : Mat => m e) hh

theorem integrated_word (hf : ∀ p, ContDiff ℝ ∞ (f p)) (hK : ContDiff ℝ ∞ K)
    (w : List (Fin 2)) :
    ∃ L, ContDiff ℝ ∞ L ∧ ∀ p, MixedDeriv.jet w (integrated d f K p) = integrated d f L p := by
  induction w with
  | nil => exact ⟨K,hK,fun _ => rfl⟩
  | cons i w ih =>
    obtain ⟨L,hL,h⟩ := ih
    refine ⟨_,nextK_smooth hL (Basis.finTwoProd ℝ i),?_⟩
    intro p
    rw [MixedDeriv.jet_cons,h]
    exact funext fun ζ => integrated_derivative d f hf hL p ζ _

theorem integrated_continuous [CompactSpace X] [FirstCountableTopology X]
    (hc : Continuous f.uncurry) (hK : Continuous K) (Rb : ℝ) :
    Continuous fun q : X × Compactness.box Rb => integrated d f K q.1 q.2 := by
  let Y := X × Compactness.box Rb
  let F : Y → Point → Point :=
    fun q y => f q.1 y • K (q.2,(d.forward q.1,d.inverse q.1),y)
  let u : C(Y,X) := ⟨Prod.fst,continuous_fst⟩
  have hF : Continuous F.uncurry :=
    (hc.comp (continuous_fst.fst.prodMk continuous_snd)).smul
      (hK.comp ((continuous_fst.snd.subtypeVal).prodMk
        (((d.forward_continuous.prodMk d.inverse_continuous).comp continuous_fst.fst).prodMk
          continuous_snd)))
  let : CompactSpace (Compactness.box Rb) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨B,hB⟩ := (isCompact_univ.prod (isCompact_Icc : IsCompact cell)).exists_bound_of_continuousOn
    hF.continuousOn
  apply (d.pull u).integral_outside F _ (abs_nonneg B)
  · exact fun q y hy _ => (hB (q,y) ⟨mem_univ _,hy⟩).trans (le_abs_self B)
  · exact fun q y _ _ => (hF.comp (continuous_id.prodMk continuous_const)).continuousAt
  · exact fun q => (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable

/-- The first summand of the bracket in `ou:V0o`. Both the evaluation point and
the excluded rectangle are transformed by the same physical frame. -/
def exterior (α : ℝ) (p : X) (ζ : Point) : Point :=
  TorusKernel.velocity (kernel α) ((d.region p)ᶜ.indicator (f p)) (d.forward p ζ)

theorem exterior_eq (α : ℝ) (p : X) (ζ : Point) :
    exterior d f α p ζ =
    ∫ y in cell \ d.region p, f p y • kernel α (d.forward p ζ - y) := by
  rw [exterior, TorusKernel.velocity, sdiff_eq, ← setIntegral_indicator
    (d.compact p).measurableSet.compl]
  apply integral_congr_ae
  filter_upwards with y
  by_cases h : y ∈ d.region p <;> simp [h]

private theorem width_lower [CompactSpace X] : ∃ r : ℝ, 0 < r ∧ ∀ p, r ≤ d.δ p := by
  cases isEmpty_or_nonempty X with
  | inl h => exact ⟨1,one_pos,fun p => isEmptyElim p⟩
  | inr h =>
    obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMinOn univ_nonempty d.width_cont.continuousOn
    exact ⟨_,d.pos z,fun p => hz (mem_univ p)⟩

/-- At fixed scale, there is a single smooth kernel valid for the entire
parameter family on a neighbourhood of the evaluation box. -/
theorem smooth_model [CompactSpace X] {α Rb D : ℝ} (hα : 0 < α) (h1 : α < 1)
    (hR : 2*Rb < D) (hD : ∀ p, D ≤ d.r p ∧ D ≤ d.s p)
    (hs : ∀ p, 2*d.δ p*D ≤ π/2) :
    ∃ K : Triple → Point, ContDiff ℝ ∞ K ∧ ∀ p (ζ : Point), ζ ∈ Compactness.box Rb →
      exterior d f α p =ᶠ[𝓝 ζ] integrated d f K p := by
  obtain ⟨r,hr,hmin⟩ := width_lower d
  let R := (2*Rb+D)/2
  have hR' : 2*Rb < R := by unfold R; linarith
  have hl : R < D := by unfold R; linarith
  have he : 0 < r * (D-R) / 2 := by have := sub_pos.mpr hl; positivity
  let K : Triple → Point := fun t => safe α he (t.2.1.1 t.1 - t.2.2)
  refine ⟨K,(safe_smooth hα h1 he).comp
    (((contDiff_snd.fst.fst).clm_apply contDiff_fst).sub contDiff_snd.snd),?_⟩
  intro p ζ hζ
  have hu : ζ ∈ ball (0 : Point) R :=
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hζ).trans_lt hR')
  filter_upwards [isOpen_ball.mem_nhds hu] with z hz
  have hn := mem_ball_zero_iff.mp hz
  rw [exterior_eq,integrated]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Icc.diff (d.compact p).measurableSet)] with y hy
  have hlo : r * (D-R) / 2 ≤ ‖d.forward p z - y‖ :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hmin p)
      (sub_nonneg.mpr hl.le)) (by norm_num)).trans
      (d.exterior_separation (hD p).1 (hD p).2 hn.le hy.2).le
  have hhi : ‖d.forward p z - y‖ ≤ 3*π/2 := by
    have h₀ : y ∈ cell := hy.1
    rw [TorusKernel.cell_eq, mem_closedBall_zero_iff] at h₀
    have hz' := (d.forward_norm p z).2.trans
      ((mul_le_mul_of_nonneg_left (hn.trans hl).le
        (mul_nonneg (by norm_num) (d.pos p).le)).trans (hs p))
    linarith [norm_sub_le (d.forward p z) y]
  exact congrArg (fun v => f p y • v) (safe_eq he hlo hhi).symm

/-- Every spatial word, evaluated up to the faces of the box, varies jointly
continuously with the datum and time. Spatial smoothness is ambient. -/
structure Regular (Rb : ℝ) (F : X → Point → Point) : Prop where
  smooth : ∀ p z, z ∈ Compactness.box Rb → ContDiffAt ℝ ∞ (F p) z
  word : ∀ w, Continuous fun q : X × Compactness.box Rb => MixedDeriv.jet w (F q.1) q.2

theorem word_congr {g h : Point → Point} {z : Point} (he : g =ᶠ[𝓝 z] h)
    (w : List (Fin 2)) : MixedDeriv.jet w g =ᶠ[𝓝 z] MixedDeriv.jet w h := by
  induction w with
  | nil => exact he
  | cons i w ih =>
    filter_upwards [eventually_eventually_nhds.mpr ih] with y hy
    have hxy : MixedDeriv.jet w g =ᶠ[𝓝 y] MixedDeriv.jet w h := hy
    simp only [MixedDeriv.jet_cons, hxy.fderiv_eq (𝕜 := ℝ)]

theorem regular_exterior [CompactSpace X] [FirstCountableTopology X]
    {α Rb D : ℝ} (hα : 0 < α) (h1 : α < 1)
    (hR : 2*Rb < D) (hD : ∀ p, D ≤ d.r p ∧ D ≤ d.s p)
    (hs : ∀ p, 2*d.δ p*D ≤ π/2)
    (hf : ∀ p, ContDiff ℝ ∞ (f p)) (hc : Continuous f.uncurry) :
    Regular Rb (exterior d f α) := by
  obtain ⟨L,hL,h⟩ := smooth_model d f hα h1 hR hD hs
  constructor
  · intro p z hz
    exact (integrated_smooth d f hf hL p).contDiffAt.congr_of_eventuallyEq (h p z hz)
  · intro w
    obtain ⟨M,hM,he⟩ := integrated_word d f hf hL w
    apply (integrated_continuous d f hc hM.continuous Rb).congr
    intro q
    rw [← he]
    exact (word_congr (h q.1 q.2 q.2.property) w).self_of_nhds.symm

section Old
open StripSpace StripSource
variable {a : Parameters} {T Rb D : ℝ} (v : Family a T) (j : ℕ)
  (δ : a.space × Icc 0 T → ℝ) (e : a.space × Icc 0 T → Point)
  (hδ : ∀ p, 0 < δ p) (he : ∀ p, dot (e p) (e p) = 1) (hc : Continuous δ)
  (hec : Continuous e) (B : a.space × Icc 0 T → ℝ) (hB : Continuous B)

/-- The older strips, with the actual advected centered partial sum, scaled
rotation and moving exclusion of `ou:V0o`. Lean strip labels start at zero.
Here `centeredSum j` includes physical strips one through j+1. -/
theorem old_regular (hα : 0 < a.α) (h1 : a.α < 1) (h : StripData.Conclusions a)
    (hR : 2*Rb < D) (hd : 0 < D) (hb : ∀ p, 1 ≤ B p) (hs : ∀ p, 2*δ p*D ≤ π/2) :
    Regular Rb (exterior (older δ e hδ he hc hec B hB D) (v.centeredSum j) a.α) := by
  let : TopologicalSpace.MetrizableSpace a.space := a.metrizable
  let : CompactSpace a.space := isCompact_iff_compactSpace.mp a.compact_space
  apply regular_exterior _ _ hα h1 hR _ hs
  · exact fun p => (StripMatrix.centered_smooth v j p).1
  · exact v.continuous_centeredSum hα h1 h j
  · exact fun p => ⟨le_mul_of_one_le_right hd.le (hb p),le_rfl⟩

end Old

/-- In particular each word is continuous in the datum in the uniform norm
jointly in time and space. -/
def Regular.asPath {Y : Type*} [TopologicalSpace Y] {T Rb : ℝ}
    {F : Y × Icc 0 T → Point → Point} (h : Regular Rb F) (w : List (Fin 2)) :
    C(Y,C(Icc 0 T,C(Compactness.box Rb,Point))) :=
  (⟨_,h.word w⟩ : C((Y × Icc 0 T) × Compactness.box Rb,Point)).curry.curry

theorem Regular.asPath_apply {Y : Type*} [TopologicalSpace Y] {T Rb : ℝ}
    {F : Y × Icc 0 T → Point → Point} (h : Regular Rb F) (w : List (Fin 2)) (x : Y)
    (t : Icc 0 T) (ζ : Compactness.box Rb) :
    h.asPath w x t ζ = MixedDeriv.jet w (F (x,t)) ζ := rfl

end Gsqg.StripExterior

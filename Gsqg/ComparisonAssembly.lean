module

public import Gsqg.ComparisonData
public import Gsqg.ComparisonField
public import Gsqg.AssignedExterior
public import Gsqg.TimeChange
public import Gsqg.StripMollify

@[expose] public section

/-!
# From the assigned strip solution to the physical comparison

Use only the assigned field before the fixed-point and projection tests.
The same exterior rectangles occur in the rough source and in the
physical identity. The plateaus and amplitude identities enter after the
assigned solution has been chosen.
-/

noncomputable section
namespace Gsqg.ComparisonAssembly

open Set Real MeasureTheory Filter Gsqg.MovingFrame Gsqg.StripSpace
  Gsqg.StripSpace.Parameters Gsqg.StripSource Gsqg.Scales Gsqg.ComparisonScales
  Gsqg.AssignedExterior Gsqg.ComparisonField Gsqg.ComparisonData

open scoped Topology

set_option maxRecDepth 8192

def cutoffLength (α b Cw : ℝ) (j : ℕ) := D α b j / (100 * depth b Cw j)

variable {a : Parameters} {b C CV γ Cw A K K₁ Cρ : ℝ} {j : ℕ}
  {ρ : ℝ → ℝ} {M : a.space → ℝ → Mat} {F : ∀ x, Frame (b^40) (M x)}
  {G : Geometry F j C γ} {v : Family a (b^40)} {x : a.space}
  {q₀ : Field} {W : Path}

abbrev Exterior (G : Geometry F j C γ) (v : Family a (b^40)) (ρ : ℝ → ℝ) (CV Cw : ℝ) :=
  G.Projected v ρ CV (cutoffLength a.α b Cw j)

/-- The self contribution to the assigned equation uses the terminal
stretch and the assigned frame. -/
def self {N : ℝ → Mat} (α : ℝ) (F : Frame (b^40) N) (j : ℕ) (ρ : ℝ → ℝ) (Cw : ℝ)
    (W : Path) (r : ℝ) (z : Point) : Point :=
  TimeChange.speed α (H b (j+1)) (b^40) F.g r •
    Kernel.convolve (VelocityPhysical.cutoff α ρ (cutoffLength α b Cw j)) (W r) z

/-- The supremum in S2 is a real maximum on the closed rectangle. -/
def inner (R : ℝ) := {z : Point | |z.1| ≤ R/2 ∧ |z.2| ≤ 1/2}

theorem inner_compact (R : ℝ) : IsCompact (inner R) := by
  have he : inner R = StripSource.region (1/4) (R/4) := by
    rw [inner,StripSource.region,show 2*(R/4) = R/2 by ring,show (2:ℝ)*(1/4)=1/2 by norm_num]
  rw [he]
  exact region_compact _ _

def supRate (R : ℝ) (U : Velocity) (r : ℝ) := ⨆ z : inner R, |(U r z).2|

theorem supRate_control {T : ℝ} (ht : 0 ≤ T) {U : Velocity}
    (hU : Continuous (fun p : Icc 0 T × Point => U p.1 p.2)) (R : ℝ) :
    IntervalIntegrable (supRate R U) volume 0 T ∧
    ∀ r ∈ Icc 0 T, ∀ z : Point, |z.1| ≤ R/2 → |z.2| ≤ 1/2 → |(U r z).2| ≤ supRate R U r := by
  let _ : CompactSpace (inner R) := isCompact_iff_compactSpace.mp (inner_compact R)
  let V : C(Icc 0 T × inner R,ℝ) := ⟨fun p => (U p.1 p.2).2,
    hU.snd.comp (continuous_fst.prodMk continuous_snd.subtypeVal)⟩
  have he (t : Icc 0 T) : ‖V.curry t‖ = supRate R U t := by
    rw [ContinuousMap.norm_eq_iSup_norm]
    simp only [Real.norm_eq_abs]; rfl
  have hc : ContinuousOn (supRate R U) (Icc 0 T) :=
    continuousOn_iff_continuous_domRestrict.mpr (V.curry.continuous.norm.congr he)
  refine ⟨hc.intervalIntegrable_of_Icc ht,?_⟩
  intro r hr z hx hy
  let t : Icc 0 T := ⟨r,hr⟩
  have h := ((V.curry t).norm_coe_le_norm ⟨z,hx,hy⟩).trans_eq (he t)
  rw [Real.norm_eq_abs] at h
  exact h

theorem self_cont {N : ℝ → Mat} (F : Frame (b^40) N)
    {α : ℝ} (hα : 0 < α) (h1 : α < 1) (hc : HeatCutoff.Cutoff ρ Cρ)
    (hw : ContinuousOn W.uncurry (Icc 0 (b^40) ×ˢ (univ : Set Point)))
    (hb : ∀ r ∈ Icc 0 (b^40), ∀ z, W r z ∈ Icc (0:ℝ) 1)
    (j : ℕ) (Cw : ℝ) :
    Continuous (fun p : Icc 0 (b^40) × Point => self α F j ρ Cw W p.1 p.2) := by
  have hd : 0 < cutoffLength α b Cw j := by
    have hq := Q_pos b (j+1)
    unfold cutoffLength depth D
    positivity
  have hki : Integrable (VelocityPhysical.cutoff α ρ (cutoffLength α b Cw j)) :=
    Kernel.velocity_integrable α _ hα h1 (hc.smooth.of_le (by simp))
      (fun _ hr => hc.support _ hr.le) (inv_pos.mpr hd)
  have hwt : Continuous (fun q : Icc 0 (b^40) × Point => W q.1 q.2) :=
    hw.comp_continuous (continuous_fst.subtypeVal.prodMk continuous_snd)
      (fun p => ⟨p.1.property,trivial⟩)
  have hv := smooth_cont (W := fun t : Icc 0 (b^40) => W t) hki hwt (fun t => hb t t.property)
  have hs : ContinuousOn (TimeChange.speed α (H b (j+1)) (b^40) F.g) (Icc 0 (b^40)) :=
    fun r hr => (TimeChange.speed_derivative α _
      (F.positive _ (right_mem_Icc.mpr (by positivity))) (F.positive r hr)
      (χ := fun r => chi (N r) (F.e r)) (F.dg r hr)).continuousWithinAt
  exact ((continuousOn_iff_continuous_domRestrict.mp hs).comp continuous_fst).smul hv

def assigned (E : Exterior G v ρ CV Cw) (x : a.space) (W : Path)
    (t : Icc 0 (b^40)) (z : Point) : Point :=
  StripProjection.coord (E.V (x,t)) [] z +
    Kernel.convolve (HeatAnalytic.plane a.α) (v.source G.m γ (x,t)) z +
    self a.α (F x) j ρ Cw W t z

open Classical in
def field (E : Exterior G v ρ CV Cw) (x : a.space) (W : Path) : Velocity :=
  fun r z => if ht : r ∈ Icc 0 (b^40) then assigned E x W ⟨r,ht⟩ z else 0

theorem field_eq (E : Exterior G v ρ CV Cw) (x : a.space) (W : Path)
    (t : Icc 0 (b^40)) (z : Point) :
    field E x W t z = assigned E x W t z := by
  rw [field,dite_eq_left t.property]

/-- The local parts of S1 through S3 needed by ou:C3. In the equation
it suffices to use the assigned velocity on its own domain. -/
structure Strip (E : Exterior G v ρ CV Cw) (x : a.space) (q₀ : Field) (W : Path) where
  join : ℝ
  join_mem : join ∈ Icc 0 (b^40)
  cont : ContinuousOn W.uncurry (Icc 0 (b^40) ×ˢ (univ : Set Point))
  range : ∀ r ∈ Icc 0 (b^40), ∀ z, W r z ∈ Icc (0:ℝ) 1
  plateau : ∀ r ∈ Icc 0 (b^40), ∀ z : Point, |z.2| ≤ 3/4 → W r z = 1
  support : ∀ r ∈ Icc 0 (b^40), ∀ z : Point, 5/4 ≤ |z.2| → W r z = 0
  diff : ∀ r ∈ Ioo 0 (b^40), r ≠ join → ∀ z, DifferentiableAt ℝ W.uncurry (r,z)
  equation : ∀ r ∈ Ioo 0 (b^40), r ≠ join → ∀ z : Point,
    |z.1| ≤ Widths.Rb a.α (L b j) / 2 → |z.2| ∈ Icc (3/4:ℝ) (5/4) →
    |fderiv ℝ W.uncurry (r,z) (1,(F x).drift r z + field E x W r z)| ≤ exp (-2*depth b Cw j)
  gradient : ∀ r ∈ Ioo 0 (b^40), r ≠ join → ∀ z : Point,
    ‖fderiv ℝ (W r) z‖ ≤ Q b (j+1) ^ Cw
  rate : ℝ → ℝ
  rate_int : IntervalIntegrable rate volume 0 (b^40)
  budget : (∫ r in (0:ℝ)..b^40, rate r) ≤ γ/8
  vertical : ∀ r ∈ Icc 0 (b^40), ∀ z : Point, |z.1| ≤ Widths.Rb a.α (L b j) / 2 →
    |z.2| ≤ 1/2 → |(self a.α (F x) j ρ Cw W r z).2| ≤ rate r
  approx : ∀ y : Point, |y.1| ≤ Widths.Rb a.α (L b j) / 2 * Widths.w (L b j) →
    |q₀ y - W 0 ((Widths.w (L b j))⁻¹ • y)| ≤ exp (-2*depth b Cw j)

variable {E : Exterior G v ρ CV Cw}

theorem supports_equation (s : Strip E x q₀ W) (r : ℝ) (hr : r ∈ Ioo 0 (b^40))
    (hj : r ≠ s.join) (z : Point) (hz : |z.1| ≤ Widths.Rb a.α (L b j) / 2) :
    |fderiv ℝ W.uncurry (r,z) (1,(F x).drift r z + field E x W r z)| ≤ exp (-2*depth b Cw j) := by
  rcases lt_or_ge |z.2| (3/4) with h|h
  · have he : W.uncurry =ᶠ[𝓝 (r,z)] fun _ => (1:ℝ) := by
      filter_upwards [continuous_fst.continuousAt.eventually (Ioo_mem_nhds hr.1 hr.2),
        continuous_snd.snd.abs.continuousAt.eventually (gt_mem_nhds h)] with y hy hy'
      exact s.plateau _ (Ioo_subset_Icc_self hy) _ hy'.le
    rw [he.fderiv_eq,fderiv_const_apply]
    change |(0:ℝ)| ≤ _
    rw [abs_zero]
    exact (exp_pos _).le
  rcases le_or_gt |z.2| (5/4) with h'|h'
  · exact s.equation r hr hj z hz ⟨h,h'⟩
  have he : W.uncurry =ᶠ[𝓝 (r,z)] fun _ => (0:ℝ) := by
    filter_upwards [continuous_fst.continuousAt.eventually (Ioo_mem_nhds hr.1 hr.2),
      continuous_snd.snd.abs.continuousAt.eventually (lt_mem_nhds h')] with y hy hy'
    exact s.support _ (Ioo_subset_Icc_self hy) _ hy'.le
  rw [he.fderiv_eq,fderiv_const_apply]
  change |(0:ℝ)| ≤ _
  rw [abs_zero]
  exact (exp_pos _).le

/-- Passing from the paper's Euclidean gradient norm to the operator
norm in the maximum norm costs at most a factor two. -/
theorem gradient_bound {Q Cw : ℝ} (hQ : 2 ≤ Q) (hC : 2 ≤ Cw)
    {f : Field} {z : Point} (h : gradSize f z ≤ Q) :
    ‖fderiv ℝ f z‖ ≤ Q^Cw := by
  refine (StripMollify.derivative_le_twice_gradient f z).trans ?_
  have ht := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Q) hC
  rw [Real.rpow_two] at ht
  exact (by nlinarith : 2 * gradSize f z ≤ Q^2).trans ht

theorem one_le_radius (h : 0 < a.α) (b : ℝ) (j : ℕ) : 1 ≤ Widths.Rb a.α (L b j) :=
  one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity))
    (one_le_pow₀ (Real.one_le_exp (sq_nonneg _)))

theorem actual (hx : E.Fixed x) (hf : Fixed a x b j (F x) q₀)
    (t : Icc 0 (b^40)) (z : Point) (hz : ‖z‖ ≤ Widths.Rb a.α (L b j) / 2) :
    field E x W t z =
      model v x G.m (F x) G.P G.O G.B ρ (cutoffLength a.α b Cw j) γ W t z := by
  have hbox : z ∈ Compactness.box (Widths.Rb a.α (a.L j)) := by
    rw [G.scales]
    exact mem_closedBall_zero_iff.mpr (by linarith [norm_nonneg z])
  rw [field_eq,assigned,hx.inactive t hbox,model,ComparisonSplit.external,
    VelocityPhysical.rate_eq _ _ _ _ hf.amplitude]
  rfl

def alignment (hx : E.Fixed x) (hf : Fixed a x b j (F x) q₀) (W : Path) :
    Alignment v x (F x) j C γ Cw ρ W (field E x W) where
  m := G.m
  P := G.P
  O := G.O
  B := G.B
  matrix := G.matrix x
  older := G.older x
  width := G.width x
  axis := G.axis x
  source_width := G.source_width x
  source_rotation := G.source_rotation x
  horizontal := G.horizontal x
  vertical := G.vertical x
  plateau := hx.plateau
  field := actual hx hf


theorem actual_cont (h : PlaneBound a.α K₁) (ha : StripData.Conclusions a)
    (hγ : γ ≤ 1/16) (hm : Small a C) (hc : HeatCutoff.Cutoff ρ Cρ)
    (hx : E.Fixed x) (hf : Fixed a x b j (F x) q₀)
    (s : Strip E x q₀ W) :
    ContinuousOn (field E x W).uncurry (Icc 0 (b^40) ×ˢ {z | ‖z‖ ≤ Widths.Rb a.α (L b j)/2}) := by
  have he := E.regular
  rw [G.scales] at he
  have hd : 0 < cutoffLength a.α b Cw j := by
    have hq := Q_pos b (j+1)
    unfold cutoffLength depth D
    positivity
  exact model_cont h ha hγ hm he hc hd (zero_le_one.trans (one_le_radius h.pos b j))
    s.cont s.range (actual hx hf)

/-- The S2 envelope controls the self velocity. The additional contribution
to the vertical budget comes from S-independent bounds on the exterior
terms, including the unmodified rough source. -/
theorem actual_vertical (h : PlaneBound a.α K₁) (ha : StripData.Conclusions a)
    (hγ : γ ≤ 1/16) (hm : Small a C) (hx : E.Fixed x) (hf : Fixed a x b j (F x) q₀)
    (s : Strip E x q₀ W) (r : ℝ) (hr : r ∈ Icc 0 (b^40)) (z : Point)
    (hz : |z.1| ≤ Widths.Rb a.α (L b j)/2) (hy : |z.2| ≤ 1/2) :
    |(field E x W r z).2| ≤ s.rate r + allowance a.α a.c CV K₁ b j := by
  let t : Icc 0 (b^40) := ⟨r,hr⟩
  have he := hx.admissible t
  rw [G.scales] at he
  refine model_vertical (s := s.rate) h ha hγ hm G.scales (one_le_radius h.pos b j)
    t he (actual hx hf t) ?_ z hz hy
  intro y h₁ h₂
  rw [VelocityPhysical.rate_eq _ _ _ _ hf.amplitude]
  exact s.vertical r hr y h₁ h₂

def output (h : PlaneBound a.α K₁) (ha : StripData.Conclusions a)
    (hγ : γ ≤ 1/16) (hm : Small a C) (hc : HeatCutoff.Cutoff ρ Cρ) (hv : 0 ≤ CV)
    (he : b^40 * allowance a.α a.c CV K₁ b j ≤ γ/8)
    (hx : E.Fixed x) (hf : Fixed a x b j (F x) q₀)
    (s : Strip E x q₀ W) :
    Output (F x) (Widths.Rb a.α (L b j)) (Widths.w (L b j)) (depth b Cw j)
      (Q b (j+1)) Cw γ q₀ W (field E x W) where
  join := s.join
  join_mem := s.join_mem
  cont := s.cont
  local_cont := actual_cont h ha hγ hm hc hx hf s
  range := s.range
  plateau := s.plateau
  support := s.support
  approx := s.approx
  diff := s.diff
  transport := supports_equation s
  gradient := s.gradient
  self := s.rate
  ext := allowance a.α a.c CV K₁ b j
  self_nonneg := by
    intro r hr
    have hR := one_le_radius h.pos b j
    exact (abs_nonneg _).trans (s.vertical r hr 0 (by simp; linarith) (by norm_num))
  ext_nonneg := allowance_nonneg h hv _
  self_int := s.rate_int
  self_budget := s.budget
  ext_budget := he
  vertical := actual_vertical h ha hγ hm hx hf s

def inputs (h : PlaneBound a.α K₁) (ha : StripData.Conclusions a)
    (hC : 1 ≤ C) (hp : 0 < γ) (hγ : γ ≤ 1/16) (hCw : 0 ≤ Cw) (hK : 0 ≤ K)
    (hm : Small a C) (hc : HeatCutoff.Cutoff ρ Cρ) (hv : 0 ≤ CV)
    (he : b^40 * allowance a.α a.c CV K₁ b j ≤ γ/8)
    (hb : Bounds a.α a.c γ K Cw C A b j)
    (hx : E.Fixed x) (hf : Fixed a x b j (F x) q₀) (s : Strip E x q₀ W)
    {Z : ℝ} (hg : TrajectoryBox.Control (F x) (v.u x) (a.width j) (Q b (j+1))
      (H b (j+1)) Z (TrajectoryBox.outerRadius b j) a.α) :
    Inputs v x (F x) j C γ Cw A K ρ q₀ W (field E x W) where
  C_ge := hC
  positive := hp
  small := hγ
  exponent := hCw
  K_nonneg := hK
  lt := h.lt
  data := ha
  bounds := hb
  fixed := hf
  Z := Z
  control := by
    rw [Parameters.width,G.scales] at hg
    exact hg
  strip := output h ha hγ hm hc hv he hx hf s
  align := alignment hx hf W


/-- The central error of S3 for the mollified initial data. -/
theorem mollified {m : ℕ} {C : ℕ → ℝ}
    (h : StripMollify.S3 (Widths.Rb a.α (L b j)) (Widths.w (L b j)) (depth b Cw j) m C (W 0) q₀) :
    ∀ y : Point, |y.1| ≤ Widths.Rb a.α (L b j) / 2 * Widths.w (L b j) →
      |q₀ y - W 0 ((Widths.w (L b j))⁻¹ • y)| ≤ exp (-2*depth b Cw j) :=
  h.center_error

theorem from_matches {c : ℝ} {o : StripMap.Outputs a c C} (hr : StripMap.Ready a c C)
    {x : a.enlarge.space} (hx : Outer.Matches o x) (hl : a.L = L b)
    {N : ℝ → Mat} {Y : Frame (b^40) N} (hs : o.stretch x j = Y.g (b^40)) :
    Fixed a.enlarge x b j Y (o.later x j) :=
  ComparisonData.fixed o hr (OldWidths.fixed_of_matches hr hx) hl hs

theorem small {α c : ℝ} (hα : 0 < α) (hc : 0 < c) (C : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ {a : Parameters}, a.α = α → a.c = c → a.L = L b → Small a C := by
  filter_upwards [small_scales hα hc C] with b h
  intro a he he' hl
  subst α c
  have hp := h a.C a.δ 1 a.threshold a.fixedBound a.commonBound
  constructor
  · rw [hl]
    exact hp.first
  · rw [hl]
    exact hp.later

set_option maxHeartbeats 900000 in
/-- Uniform assembly for every later strip. The physical estimates on
older strips are the inputs to spreading and the inactivity of the
assigned projection. No new trajectory hypotheses occur here. -/
theorem uniform {α c CH Aold : ℝ} (hα : 0 < α) (h1 : α < 1)
    (hc : 0 < c) (hCH : 0 ≤ CH) (hA : 0 ≤ Aold) (hr : HeatCutoff.Cutoff ρ Cρ)
    (hC : 1 ≤ C) (hγ : 0 < γ) (hγ' : γ ≤ 1/16) (hCw : 0 ≤ Cw)
    (hv : 0 ≤ CV) (hK : 0 ≤ K) (A : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ {a : Parameters}, a.α = α → a.c = c → StripData.Conclusions a →
      ∀ {j : ℕ} {M : a.space → ℝ → Mat} {F : ∀ x, Frame (b^40) (M x)}
        {G : Geometry F j C γ} {v : Family a (b^40)} {x : a.space} {q₀ : Field} {W : Path}
        (E : Exterior G v ρ CV Cw),
      E.Fixed x → Fixed a x b j (F x) q₀ → Strip E x q₀ W →
      SpreadPhysical.Hypotheses v x (F x) j b CH Aold →
      Nonempty (Inputs v x (F x) j C γ Cw A K ρ q₀ W (field E x W)) := by
  obtain ⟨K₁,hp⟩ := plane_bound hα h1 hr
  obtain ⟨_,_,hz⟩ := SpreadPhysical.spread_at_scales hα h1 hc hCH hA
  filter_upwards [hz, ComparisonScales.uniform hα h1 hc hγ hCw K C A,
    allowance_small hp hc hγ hv,small hα hc C] with b hsp hb he hm
  intro a ha hca hd j M F G v x q₀ W E hx hf s hin
  subst α c
  have hg := (hsp rfl rfl G.scales hd hin).1
  exact ⟨inputs hp hd hC hγ hγ' hCw hK (hm rfl rfl G.scales) hr hv (he j) (hb j) hx hf s hg⟩


/-- Direct adapter from S1 through S3. The assigned equation needs to be
tested only where the vertical derivative can be supported. The time
supremum bound is exactly the integral of the instantaneous maximum. -/
def of_operator (hα : 0 < a.α) (h1 : a.α < 1) (hc : HeatCutoff.Cutoff ρ Cρ)
    (hw : ContDiffOn ℝ 1 W.uncurry (Icc 0 (b^40) ×ˢ (univ : Set Point)))
    (hb : ∀ r ∈ Icc 0 (b^40), ∀ z, W r z ∈ Icc (0:ℝ) 1)
    (hp : ∀ r ∈ Icc 0 (b^40), ∀ z : Point, |z.2| ≤ 3/4 → W r z = 1)
    (hs : ∀ r ∈ Icc 0 (b^40), ∀ z : Point, 5/4 ≤ |z.2| → W r z = 0)
    (hg : ∀ r ∈ Icc 0 (b^40), ∀ z : Point, ‖fderiv ℝ (W r) z‖ ≤ Q b (j+1) ^ Cw)
    (he : ∀ t : Icc 0 (b^40), t.val ∈ Ioo 0 (b^40) → ∀ z : Point, |z.1| ≤ Widths.Rb a.α (L b j) / 2 →
      |z.2| ∈ Icc (3/4:ℝ) (5/4) →
      |fderiv ℝ W.uncurry (t.val,z) (1,(F x).drift t z + assigned E x W t z)| ≤
        exp (-2*depth b Cw j))
    (h₂ : (∫ r in (0:ℝ)..b^40, supRate (Widths.Rb a.α (L b j))
      (self a.α (F x) j ρ Cw W) r) ≤ γ/8)
    (h₃ : ∀ y : Point, |y.1| ≤ Widths.Rb a.α (L b j) / 2 * Widths.w (L b j) →
      |q₀ y - W 0 ((Widths.w (L b j))⁻¹ • y)| ≤ exp (-2*depth b Cw j)) :
    Strip E x q₀ W := by
  have ht : 0 ≤ b^40 := by positivity
  have h := supRate_control (U := self a.α (F x) j ρ Cw W) ht (self_cont (F x) hα h1 hc hw.continuousOn hb j Cw)
    (Widths.Rb a.α (L b j))
  refine ⟨0,left_mem_Icc.mpr ht,hw.continuousOn,hb,hp,hs,?_,?_,?_,_,h.1,h₂,h.2,h₃⟩
  · intro r hr _ z
    exact (hw.differentiableOn one_ne_zero (r,z) ⟨Ioo_subset_Icc_self hr,trivial⟩).differentiableAt
      (prod_mem_nhds (Icc_mem_nhds hr.1 hr.2) univ_mem)
  · intro r hr _ z hz hy
    let t : Icc 0 (b^40) := ⟨r,Ioo_subset_Icc_self hr⟩
    have h' := he t hr z hz hy
    rw [← field_eq] at h'
    exact h'
  · exact fun r hr _ z => hg _ (Ioo_subset_Icc_self hr) z

/-- Euclidean formulation of S1 as in the statement of st:S. For the
operator norm used in the recurrence one can enlarge the fixed exponent
before choosing the depth, which gives C_M = C_W + 6. -/
def of_S (hα : 0 < a.α) (h1 : a.α < 1) (hc : HeatCutoff.Cutoff ρ Cρ)
    (hQ : 2 ≤ Q b (j+1)) (hC : 2 ≤ Cw)
    (hw : ContDiffOn ℝ 1 W.uncurry (Icc 0 (b^40) ×ˢ (univ : Set Point)))
    (hb : ∀ r ∈ Icc 0 (b^40), ∀ z, W r z ∈ Icc (0:ℝ) 1)
    (hp : ∀ r ∈ Icc 0 (b^40), ∀ z : Point, |z.2| ≤ 3/4 → W r z = 1)
    (hs : ∀ r ∈ Icc 0 (b^40), ∀ z : Point, 5/4 ≤ |z.2| → W r z = 0)
    (hg : ∀ r ∈ Icc 0 (b^40), ∀ z : Point, gradSize (W r) z ≤ Q b (j+1))
    (he : ∀ t : Icc 0 (b^40), ∀ z : Point, |z.1| ≤ Widths.Rb a.α (L b j) / 2 →
      |z.2| ∈ Icc (3/4:ℝ) (5/4) →
      |fderiv ℝ W.uncurry (t.val,z) (1,(F x).drift t z + assigned E x W t z)| ≤
        exp (-2*depth b Cw j))
    (h₂ : (∫ r in (0:ℝ)..b^40, supRate (Widths.Rb a.α (L b j))
      (self a.α (F x) j ρ Cw W) r) ≤ γ/8)
    (h₃ : ∀ y : Point, |y.1| ≤ Widths.Rb a.α (L b j) / 2 * Widths.w (L b j) →
      |q₀ y - W 0 ((Widths.w (L b j))⁻¹ • y)| ≤ exp (-2*depth b Cw j)) :
    Strip E x q₀ W :=
  of_operator hα h1 hc hw hb hp hs (fun r hr z => gradient_bound hQ hC (hg r hr z)) (fun t _ => he t) h₂ h₃

/-- For a statement of S1 using one-sided derivatives at the endpoints,
restrict to interior times before evaluating the material derivative. -/
def of_closed (hα : 0 < a.α) (h1 : a.α < 1) (hc : HeatCutoff.Cutoff ρ Cρ)
    (hQ : 2 ≤ Q b (j+1)) (hC : 2 ≤ Cw)
    (hw : ContDiffOn ℝ 1 W.uncurry (Icc 0 (b^40) ×ˢ (univ : Set Point)))
    (hb : ∀ r ∈ Icc 0 (b^40), ∀ z, W r z ∈ Icc (0:ℝ) 1)
    (hp : ∀ r ∈ Icc 0 (b^40), ∀ z : Point, |z.2| ≤ 3/4 → W r z = 1)
    (hs : ∀ r ∈ Icc 0 (b^40), ∀ z : Point, 5/4 ≤ |z.2| → W r z = 0)
    (hg : ∀ r ∈ Icc 0 (b^40), ∀ z : Point, gradSize (W r) z ≤ Q b (j+1))
    (he : ∀ t : Icc 0 (b^40), ∀ z : Point, |z.1| ≤ Widths.Rb a.α (L b j) / 2 →
      |z.2| ∈ Icc (3/4:ℝ) (5/4) →
      |fderivWithin ℝ W.uncurry (Icc 0 (b^40) ×ˢ (univ : Set Point)) (t.val,z) (1,(F x).drift t z + assigned E x W t z)| ≤
        exp (-2*depth b Cw j))
    (h₂ : (∫ r in (0:ℝ)..b^40, supRate (Widths.Rb a.α (L b j))
      (self a.α (F x) j ρ Cw W) r) ≤ γ/8)
    (h₃ : ∀ y : Point, |y.1| ≤ Widths.Rb a.α (L b j) / 2 * Widths.w (L b j) →
      |q₀ y - W 0 ((Widths.w (L b j))⁻¹ • y)| ≤ exp (-2*depth b Cw j)) :
    Strip E x q₀ W := by
  refine of_operator hα h1 hc hw hb hp hs
    (fun r hr z => gradient_bound hQ hC (hg r hr z)) ?_ h₂ h₃
  intro t ht z hz hy
  have h := he t z hz hy
  rw [fderivWithin_of_mem_nhds (prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) univ_mem)] at h
  exact h

end Gsqg.ComparisonAssembly

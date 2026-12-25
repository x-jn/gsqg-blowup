module

public import Gsqg.LateExteriorBounds
public import Gsqg.ComparisonExterior
public import Gsqg.LateSourceExterior
public import Gsqg.LateSlowPiece

@[expose] public section

/-!
# One exterior field for the estimates, path limit and physical equation

The full strip contraction and its continuity argument both use the
projected potential of the assigned velocity and the same rough source.
The first construction reads the data only on the late interval. The
second reads it on the fixed physical interval and pulls it back by the
extended inverse time. Here we identify the two evaluations on the
original slab, including the reciprocal speed in the source.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Gsqg.GraphFront Gsqg.CompositionCauchy
namespace Gsqg.LateExteriorIdentity

open StripSpace (Parameters)
open StripSource (Family)
open MovingFrame (Frame Mat)
open ComparisonAssembly (Exterior cutoffLength)
open ComparisonScales (depth)
open ComparisonExterior (Assignment Ready)
open ExteriorPotential (projectedReal projected constant)
open ExteriorSmooth (sharp order bandwidth)
open StripSourceSix (LateData)
open LateExteriorSpectrum (Model)
open ClockContinuity (lam vel)
open TimeChange (Late transverse)
open Scales (L D Q)
open StripTimes (exponent)
open Weighted (Front both)
open LateSpace (Params)
open LateExteriorLimit (Space eval)

set_option maxHeartbeats 700000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 90000

variable {a : Parameters} {b γ C CV Cw : ℝ} {j : ℕ}
    {N : a.space → ℝ → Mat} {fr : ∀ x, Frame (b^40) (N x)}
    {G : AssignedExterior.Geometry fr j C γ} {v : Family a (b^40)}
    (u : Assignment v G) (E : Exterior G v GevreyBump.ρ CV Cw)
    (hα : 0 < a.α) (h₁ : a.α < 1) (hγ : γ ≤ 1/16) (hC : 1 ≤ CV)
    (ready : Ready a.α b CV Cw j (Widths.Rb a.α (a.L j)))
    (cut : 2*bandwidth (constant CV) (depth b Cw j) (D a.α b j) ≤ 1)

theorem bandwidth_eventually {α : ℝ} (ha : 0 < α) (h₁ : α < 1) (CV : ℝ)
    (hw : 2 ≤ Cw) :
    ∀ᶠ b : ℝ in atTop, ∀ j, 2*bandwidth (constant CV) (depth b Cw j) (D α b j) ≤ 1 := by
  filter_upwards [ExteriorPotential.scale_choices ha h₁
    (show 1 ≤ Cw + 6 by linarith) CV] with b h j
  exact (h j).2.2.2.2.2.2

local instance firstCountable (a : Parameters) : FirstCountableTopology a.space := by
  let : TopologicalSpace.MetrizableSpace a.space := a.metrizable
  infer_instance

/-- The path-valued exterior potential on all physical times. -/
def model : Model a.space (Icc 0 (b^40)) a.α :=
  let scales := ExteriorSmooth.scales_of_choice ready.order
    (zero_lt_one.trans_le (ExteriorPotential.const_ge hC)) ready.scale cut
  Model.ofRough hα h₁
    (ExteriorPotential.family E.V.continuous ready.radius ready.cutoff ready.size
      ready.scale hC (ExteriorSmooth.order_bounds ready.order).1)
    scales (ExteriorSmooth.window_cut scales.pos) u.src.continuous hγ
    ((by norm_num : (0:ℝ) ≤ 2).trans ready.radius) u.rough

def extend {T τ : ℝ} (h : 0 ≤ τ) (s : Icc τ T) : Icc 0 T :=
  ⟨s,h.trans s.property.1,s.property.2⟩

variable {H f lo K S : ℝ} {t₀ : a.space → ℝ} {b₀ : a.space → ℝ → ℝ}
    (ht : ∀ x, 0 ≤ t₀ x)
    (hj : ∀ x, lam f fr x (t₀ x) = Q b (j+1) ^ exponent a.α)
    (hc : ∀ x, Late (t₀ x) (b^40) a.α K (L b j) (Q b (j+1)) S f (fr x).g (b₀ x)
      (transverse (fr x)) (vel a.α H fr x))
    (hf : lo ≤ f)

/-- Restrict the very same assignment for the estimates of r₆, r₇ and T₆.
The degree and cutoff are those in the single-strip data. -/
def localData (x : a.space) :
    LateData a.α (constant CV) (a.c/2) lo (Cw+6) (L b j) where
  t₀ := t₀ x
  T := b^40
  f := f
  H := H
  S := S
  C' := K
  γ := γ
  g := (fr x).g
  b := b₀ x
  bstar := transverse (fr x)
  floor := hf
  thin := hγ
  late := hc x
  join := hj x
  φ t := ExteriorPotential.potential (E.V (x,extend (ht x) t))
  θ t := u.src (x,extend (ht x) t)
  smooth t := by
    have hg := ExteriorPotential.gevrey (E.V (x,extend (ht x) t)) ready.radius
      ready.cutoff ready.size ready.scale hC
    have aux {R R' : ℝ} (φ : Gsqg.Field) (h : R = R')
        (hp : ExteriorSmooth.Potential (constant CV) (R*D a.α b j ^ (-a.α/2))
          (cutoffLength a.α b Cw j) R φ) :
        ExteriorSmooth.Potential (constant CV) (R'*D a.α b j ^ (-a.α/2))
          (cutoffLength a.α b Cw j) R' φ := h ▸ hp
    exact aux _ (congrArg (Widths.Rb a.α) (congrFun G.scales j)) hg
  rough t := by
    have hr := u.rough (x,extend (ht x) t)
    have aux {R R' : ℝ} (θ : ExteriorGaussian.Source) (h : R = R')
        (hp : ExteriorGaussian.Rough R γ (a.c/2) (L b (j+1)) θ) :
        ExteriorGaussian.Rough R' γ (a.c/2) (L b (j+1)) θ := h ▸ hp
    exact aux _ (congrArg (Widths.Rb a.α) (congrFun G.scales j)) hr


/-- The stream used on the slow background. -/
def stream (x : a.space) :=
  LateSlowPiece.stream (depth b Cw j) (fun t => E.V (x,t))

/-- Physical form of the exterior difference, before eliminating the
output constant. The two heights can be arbitrary real numbers. -/
def graphValue (t : Icc 0 (b^40)) (x : a.space) (ν r y z w : ℝ) : ℂ :=
  ν⁻¹ • (projected (E.V (x,t)) (depth b Cw j) r (y+z : ℝ) +
    (ExteriorJets.potential a.α (u.src (x,t)) (r,y+z) : ℂ) -
    projected (E.V (x,t)) (depth b Cw j) r (y+w : ℝ))

theorem graphValue_re (t : Icc 0 (b^40)) (x : a.space) (ν r y z w : ℝ) :
    (graphValue u E t x ν r y z w).re =
      (ComparisonExterior.potential u E x t (r,y+z) - stream E x t (r,y+w)) / ν := by
  unfold stream LateSlowPiece.stream ComparisonExterior.potential
  rw [EarlyTransport.read_at,EarlyTransport.read_at]
  simp only [graphValue,projectedReal,Complex.real_smul,Complex.mul_re,Complex.sub_re,
    Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,div_eq_mul_inv]
  rw [mul_comm]
  rfl

open ClockCoefficients (Window inverseTime)
open ClockContinuity (Coefficients first)
open LateExteriorSpectrum (exterior)

variable {q : ℝ} (h : Coefficients a.α H f q fr b₀ t₀)

theorem at_window (x : a.space) (s : Window q) (r y z w : ℝ) :
    let t := inverseTime h ht (x,s)
    exterior (model u E hα h₁ hγ hC ready cut) h ht x s r y z w =
      graphValue u E t x (vel a.α H fr x t) (r / lam f fr x t) y z w := by
  rfl

theorem inverse_eq (x : a.space) (s : Window q)
    (hs : first (b^40) (vel a.α H fr) t₀ x ≤ (s:ℝ)) :
    (inverseTime h ht (x,s):ℝ) =
      TimeChange.physical (t₀ x) (b^40) (vel a.α H fr x) s := by
  change TimeChange.physical (t₀ x) (b^40) (vel a.α H fr x)
    (max s.val (first (b^40) (vel a.α H fr) t₀ x)) = _
  rw [max_eq_left hs]

theorem exterior_re (x : a.space) (s : Window q) (r y z w : ℝ)
    (hs : first (b^40) (vel a.α H fr) t₀ x ≤ (s:ℝ)) :
    let t := TimeChange.physical (t₀ x) (b^40) (vel a.α H fr x) s
    let X := r / lam f fr x t
    (exterior (model u E hα h₁ hγ hC ready cut) h ht x s r y z w).re =
      (ComparisonExterior.potential u E x t (X,y+z) - stream E x t (X,y+w)) /
        vel a.α H fr x t := by
  dsimp only
  rw [at_window,graphValue_re,inverse_eq ht h x s hs]


open StripSourceSix (Input)
open StripSourceResidual (start back)
open StripSourceTransfer (Coeff Span shift RealValued align row displaced)
open StripSourceAverage (value)
open ModeLeibniz (profile)

variable {p : Params} {F : Front} (hm : 0 ≤ Cw+6) (hlo : 0 < lo)

/-- The data for the pointwise estimates, with the actual bandwidth and
polynomial degree of the assigned smooth projection. -/
def input (x : a.space) : Input (Icc (t₀ x) (b^40)) :=
  (localData u E hγ hC ready ht hj hc hf x).input hα h₁
    (zero_lt_one.trans_le (ExteriorPotential.const_ge hC)) hm hlo cut

theorem point (x : a.space) (t : Icc (t₀ x) (b^40)) (r y z w : ℝ) :
    let d := input u E hα h₁ hγ hC ready cut ht hj hc hf hm hlo x
    d.physical t r (y+z) -
      StripSourceResidual.potential d t r ((y:ℂ) + (w:ℂ)) =
      graphValue u E (extend (ht x) t) x (vel a.α H fr x t) (r / lam f fr x t) y z w := by
  dsimp only
  rw [← Complex.ofReal_add,graphValue,smul_sub]
  rfl

variable (hp : Coefficients a.α H f p.Q fr b₀ t₀) (x : a.space)
    (hs : p.a = first (b^40) (vel a.α H fr) t₀ x)

theorem clamp_val (t : Span p) : (p.clamp t).val = t := by
  simp only [LateSpace.Params.clamp,min_eq_left t.property.2,max_eq_right t.property.1]

include hs in
theorem clamp_ge (t : Span p) :
    first (b^40) (vel a.α H fr) t₀ x ≤ (p.clamp t).val := by
  rw [clamp_val,← hs]
  exact t.property.1

theorem inverse_back (t : Span p) :
    inverseTime hp ht (x,p.clamp t) =
      extend (ht x) (back (localData u E hγ hC ready ht hj hc hf x) (align hs t)) := by
  apply Subtype.ext
  rw [inverse_eq ht hp x _ (clamp_ge x hs t),clamp_val]
  rfl

def face (y : both F) : profile F.ε :=
  ⟨y,by rw [← KernelProfile.both_eq F]; exact y.property⟩

variable (B Z : Span p → Coeff F) (z : LateSpace.Space F p)

/-- The function supplied to the pointwise exterior estimate, in the
order of the two closed vertical bands used by the evolution. -/
def aligned : LateSourceScale.Field F p :=
  let τ := back (localData u E hγ hC ready ht hj hc hf x) ∘ align hs
  let d := input u E hα h₁ hγ hC ready cut ht hj hc hf hm hlo x
  LateSourceExterior.full d τ B Z z

def displace (t : Span p) (r : ℝ) (y : both F) :=
  shift (F := F) (Z t) r (face y) + shift (F := F) (row z t) r (face y)

def slow (t : Span p) (r : ℝ) (y : both F) := shift (F := F) (B t) r (face y)

variable (hB : ∀ t, RealValued (F := F) (B t))

include hB in
theorem aligned_eq (t : Span p) (r : ℝ) (y : both F) :
    aligned u E hα h₁ hγ hC ready cut ht hj hc hf hm hlo x hs B Z z t r y =
      exterior (model u E hα h₁ hγ hC ready cut) hp ht x (p.clamp t) r y
        (displace Z z t r y) (slow B t r y) := by
  dsimp only [aligned,LateSourceExterior.full,LateSourcePhysical.read]
  rw [hB t r,at_window,
    inverse_back u E hγ hC ready ht hj hc hf hp x hs t]
  exact point u E hα h₁ hγ hC ready cut ht hj hc hf hm hlo x
    (back (localData u E hγ hC ready ht hj hc hf x) (align hs t)) r y
    (displace Z z t r y) (slow B t r y)


theorem theta_continuous :
    Continuous (localData u E hγ hC ready ht hj hc hf x).θ := by
  have h : Continuous (fun t : Icc (t₀ x) (b^40) => (x,extend (ht x) t)) :=
    continuous_const.prodMk (continuous_subtypeVal.subtype_mk _)
  exact u.src.continuous.comp h

theorem jets_measurable (n : ℕ)
    (hn : n ≤ order (StripSourceSix.count (Cw+6) (L b j))) :
    let d := localData u E hγ hC ready ht hj hc hf x
    Measurable (fun p : Icc d.t₀ d.T × ℝ => ExteriorSmooth.evalJets (d.φ p.1) n p.2) := by
  have h : Continuous (fun t : Icc (t₀ x) (b^40) => (x,extend (ht x) t)) :=
    continuous_const.prodMk (continuous_subtypeVal.subtype_mk _)
  have a := ExteriorPotential.family (E.V.continuous.comp h) ready.radius ready.cutoff
    ready.size ready.scale hC (ExteriorSmooth.order_bounds ready.order).1
  exact measurable_uncurry_of_continuous_of_measurable
    (u := fun t : Icc (t₀ x) (b^40) =>
      ExteriorSmooth.evalJets (ExteriorPotential.potential (E.V (x,extend (ht x) t))) n)
    (a.cont n hn) (fun t => ((a.data t).slice n hn).smooth.continuous.measurable)

theorem rate :
    let d := localData u E hγ hC ready ht hj hc hf x
    ContinuousOn (TimeChange.speed a.α d.H d.T d.g) (Icc d.t₀ d.T) := by
  have h : ContinuousOn (fr x).g (Icc 0 (b^40)) := fun r hr =>
    ((fr x).dg r hr).continuousWithinAt
  have hT := (fr x).positive (b^40) ⟨by positivity,le_rfl⟩
  have hp : ContinuousOn (TimeChange.speed a.α H (b^40) (fr x).g) (Icc 0 (b^40)) :=
    continuousOn_const.mul ((h.div_const _).rpow_const
      (fun r hr => Or.inl (div_pos ((fr x).positive r hr) hT).ne'))
  exact hp.mono (Icc_subset_Icc (ht x) le_rfl)

include hB hp in
theorem aligned_re (t : Span p) (r : ℝ) (y : both F) :
    let T := TimeChange.physical (t₀ x) (b^40) (vel a.α H fr x) t
    let X := r / lam f fr x T
    (aligned u E hα h₁ hγ hC ready cut ht hj hc hf hm hlo x hs B Z z t r y).re =
      (ComparisonExterior.potential u E x T (X,y.val+displace Z z t r y) -
        stream E x T (X,y.val+slow B t r y)) / vel a.α H fr x T := by
  dsimp only
  rw [aligned_eq u E hα h₁ hγ hC ready cut ht hj hc hf hm hlo hp x hs B Z z hB,
    exterior_re u E hα h₁ hγ hC ready cut ht hp x _ _ _ _ _ (clamp_ge x hs t),clamp_val]

open LateExteriorSpectrum (late late_physical)

variable (hj' : ∀ x, lam f fr x (t₀ x) = p.Q ^ exponent a.α)
    (hc' : ∀ x, Late (t₀ x) (b^40) a.α K (L b j) p.Q S f (fr x).g (b₀ x)
      (transverse (fr x)) (vel a.α H fr x))

include hB in
/-- Synthesis of the full spectral exterior on the original closed clock
interval. Removing the output zero does not alter any differences in x. -/
theorem aligned_realizes (he : F.ε ≤ 1/10)
    (V W : Space p.I (both F)) (hV : ‖V‖ ≤ 1/32) (hW : ‖W‖ ≤ 1/32)
    (hv : ∀ t : Span p, ∀ (r : ℝ) (y : both F), eval r (p.clamp t) y V = (displace Z z t r y : ℂ))
    (hw : ∀ t : Span p, ∀ (r : ℝ) (y : both F), eval r (p.clamp t) y W = (slow B t r y : ℂ)) :
    let d := model u E hα h₁ hγ hC ready cut
    let P := late d.smooth hp (hlo.trans_le hf) ht hj' hc' x
    let R := late d hp (hlo.trans_le hf) ht hj' hc' x
    LateSourceScale.Realizes p (LateExteriorBounds.term p he P R V W)
      (aligned u E hα h₁ hγ hC ready cut ht hj hc hf hm hlo x hs B Z z) := by
  intro d P R
  have h := LateExteriorBounds.realizes he P R V W hV hW
  have hu (t : Span p) (r : ℝ) (y : both F) :
      aligned u E hα h₁ hγ hC ready cut ht hj hc hf hm hlo x hs B Z z t r y =
        LateExteriorLimit.physical P R V W r (p.clamp t) y :=
    (aligned_eq u E hα h₁ hγ hC ready cut ht hj hc hf hm hlo hp x hs B Z z hB t r y).trans
      (late_physical d hp (hlo.trans_le hf) ht hj' hc' he x _ r y hV hW
        (hv t r y) (hw t r y)).symm
  refine ⟨h.joint,h.integrable,fun t r y => ?_⟩
  rw [hu,hu]
  exact h.values t r y

end Gsqg.LateExteriorIdentity

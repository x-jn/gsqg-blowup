module

public import Gsqg.EarlySpectral
public import Gsqg.ComparisonStability
public import Gsqg.OuterResponse
public import Gsqg.StripVelocityEarly

@[expose] public section

/-!
# Dependence of both outputs on the outer input, (S5)

The matched family uses the same rough representative and the same
projected jet field at every occurrence. The initial mollification
and the matrix are evaluated from the assigned early and late
solutions. The limits are taken before any outer fixed point.
-/

noncomputable section
namespace Gsqg.EarlyUniform

open Set Filter MeasureTheory StripSpace StripSpace.Parameters StripSource
  StripMap FirstStretch MovingFrame EarlyKernel ComparisonAssembly Scales
  Outer ComparisonStability
open scoped Topology
open EarlySpectral (Fourier Primed Represents Scale ordinate)
open TimeChange (clock)
open Mixed (mixed)
open ComparisonExterior (Fields V₀ V₁)

set_option maxRecDepth 16000

variable {a : Parameters} {γ c C τ c₀ β cA CA lo hi CV Cw : ℝ}
  {v : Family a.enlarge (time (a.L 0))}
  {ha : 0 < a.α} {hu : a.α < 1} {hd : StripData.Conclusions a.enlarge}
  {n m : ℕ} {s : Stage (a := a) v ha hu hd c C τ n}
  {I : Inputs s γ GevreyBump.ρ CV Cw}
  {P : Weighted.Front} {he : P.ε ≤ 1/10}
  {k : ComparisonGeneral.Constants}
  {p : Profiles I P k m c₀ lo hi}
  {w : p.Section}

abbrev Spectrum (_p : Profiles I P k m c₀ lo hi) :=
  a.enlarge.space → Fourier (Q (a.L 0) (n+1)) P.ε

variable {U : Spectrum p}

def rate (s : Stage (a := a) v ha hu hd c C τ n) :=
  ClockContinuity.vel a.α (H (a.L 0) (n+1)) s.frame

/-- The constant extension is a statement for each frequency outside
one null set. It is needed only at and before the first rescaled time. -/
structure Part (p : Profiles I P k m c₀ lo hi) (U : Spectrum p) : Prop where
  integrable : ∀ x, Integrable (U x) mixed
  extension : ∀ x, ∀ᵐ k ∂mixed, ∀ r t : Scale (Q (a.L 0) (n+1)),
    r.val ≤ t.val → t.val = clock (time (a.L 0)) (rate s x) (p.clock.joining x) →
      U x k r = U x k t
  limit : ∀ (u : ℕ → a.enlarge.space) x, Tendsto u atTop (𝓝 x) → Primed U x u

structure Spectral (p : Profiles I P k m c₀ lo hi) (U : Spectrum p) : Prop extends Part p U where
  original : ∀ x, ∀ r ∈ Icc (p.clock.joining x) (time (a.L 0)),
    ∀ t : Scale (Q (a.L 0) (n+1)), t.val = clock (time (a.L 0)) (rate s x) r →
    ∀ a, ∀ y ∈ LevelGraph.bands P.ε, p.Z x ((r,a),y) = ordinate (U x) t a y

theorem Part.add {V : Spectrum p} (h : Part p U) (g : Part p V) :
    Part p (U + V) where
  integrable x := (h.integrable x).add (g.integrable x)
  extension x := by
    filter_upwards [h.extension x,g.extension x] with k hk hk' r t hrt ht
    simp only [Pi.add_apply,add_apply,hk r t hrt ht,hk' r t hrt ht]
  limit u x hu := Primed.add h.integrable g.integrable (h.limit u x hu) (g.limit u x hu)

theorem Part.ordinate_add {V : Spectrum p} (h : Part p U) (g : Part p V) (x : a.enlarge.space)
    (t : Scale (Q (a.L 0) (n+1))) (z y : ℝ) :
    ordinate ((U+V) x) t z y = ordinate (U x) t z y + ordinate (V x) t z y := by
  have hu := EarlySpectral.evaluated (h.integrable x) t
  have hv := EarlySpectral.evaluated (g.integrable x) t
  have he : StarProduct.synth mixed (fun k => (U+V) x k t) z =
      StarProduct.synth mixed (fun k => U x k t) z +
      StarProduct.synth mixed (fun k => V x k t) z := by
    simp only [StarProduct.synth,Pi.add_apply,add_apply,smul_add]
    exact integral_add (Push.integrable_phase hu measurable_id z)
      (Push.integrable_phase hv measurable_id z)
  unfold ordinate
  rw [he]
  simp only [GraphIncrement.profile,map_add,VerticalJet.rep_add,Pi.add_apply,Complex.add_re]

/-- The four terms of the late graph have different sources of
convergence but are synthesized together before comparing levels. -/
theorem Spectral.of_parts {fb ell tail corr : Spectrum p}
    (h₀ : Part p fb) (h₁ : Part p ell) (h₂ : Part p tail) (h₃ : Part p corr)
    (hz : ∀ x, ∀ r ∈ Icc (p.clock.joining x) (time (a.L 0)),
      ∀ t : Scale (Q (a.L 0) (n+1)), t.val = clock (time (a.L 0)) (rate s x) r →
      ∀ z, ∀ y ∈ LevelGraph.bands P.ε, p.Z x ((r,z),y) =
        ordinate (fb x) t z y + ordinate (ell x) t z y +
        ordinate (tail x) t z y + ordinate (corr x) t z y) :
    Spectral p (fb+ell+tail+corr) := by
  refine ⟨((h₀.add h₁).add h₂).add h₃,?_⟩
  intro x r hr t ht z y hy
  rw [((h₀.add h₁).add h₂).ordinate_add h₃,(h₀.add h₁).ordinate_add h₂,
    h₀.ordinate_add h₁]
  exact hz _ _ hr _ ht _ _ hy

theorem Spectral.represents (h : Spectral p U) :
    Represents (time (a.L 0)) (Q (a.L 0) (n+1)) P.ε p.clock.joining (rate s) p.Z U :=
  Represents.of_original h.integrable (fun x => (p.clock.join x).late.rescale)
    (fun x => (abs_le.mp (p.clock.join x).late.coefficients.length).1) h.extension h.original

theorem matched (d : Fields I)
    (h₀ : p.V₀ = V₀ I.E) (h₁ : p.V₁ = V₁ d.u) (hw : p.resolved he w) :
    Matched P he k m I.E d.u p.clock.joining (ComparisonClock.reference s)
      (FirstScale.duration c₀ p.f (L (a.L 0) (n+1))) p.f p.Z p.Y w := by
  constructor
  · intro x
    rw [← h₀,← h₁]
    exact p.data x
  · intro x
    rw [← h₀,← h₁]
    exact hw x

theorem initial_eq (p : Profiles I P k m c₀ lo hi) (w : p.Section) (x : a.enlarge.space) :
    p.q w x = EarlyData.initial (Widths.Rb a.α (a.L n))
      (Real.exp (-4 * ComparisonScales.depth (a.L 0) Cw n)) (Widths.w (L (a.L 0) n)) w x := by
  rw [show a.L n = L (a.L 0) n from congrFun I.G.scales n]
  rfl

set_option maxHeartbeats 900000 in
/-- The two continuity fields of Profiles.Control, together with the
all-order uniform convergence of the derivatives of the initial data. -/
theorem outputs (d : Fields I)
    (h₀ : p.V₀ = V₀ I.E) (h₁ : p.V₁ = V₁ d.u) (hw : p.resolved he w)
    (hx : Extra P k a.α m (L (a.L 0) n)) (hlo : 0 < lo)
    (h : Spectral p U) :
    (∀ z, Continuous fun x => p.q w x z) ∧
    (∀ j, Continuous fun x => UniformFun.ofFun (iteratedFDeriv ℝ j (p.q w x))) ∧
    Continuous fun x => UniformFun.ofFun
      (fun t : Icc 0 (time (a.L 0)) => p.A w x t) := by
  let : TopologicalSpace.MetrizableSpace a.enlarge.space := a.enlarge.metrizable
  have hv := matched d h₀ h₁ hw
  obtain ⟨_,hs⟩ := hv.solved hx
  have hg := hv.graphs hx d.ready.cutoff (hlo.trans_le p.clock.frequency.1)
  have hext := ComparisonExterior.input d.u I.E ha hu d.gap d.constant d.ready
  have hε := Real.exp_pos (-4 * ComparisonScales.depth (a.L 0) Cw n)
  have hh := EarlySpectral.outputs hg hs hext p.clock.coefficients
    (fun x => (p.clock.join x).late.rescale) h.represents h.limit hε (Widths.w_pos (L (a.L 0) n))
  simp_rw [initial_eq p w]
  exact hh

/-- Uniform convergence on the entire plane at the two different
joining times, using the common threshold of the assigned clocks. -/
theorem join (d : Fields I)
    (h₀ : p.V₀ = V₀ I.E) (h₁ : p.V₁ = V₁ d.u) (hw : p.resolved he w)
    (hx : Extra P k a.α m (L (a.L 0) n)) (hlo : 0 < lo)
    (h : Spectral p U) {x : a.enlarge.space} {u : ℕ → a.enlarge.space}
    (hu : Tendsto u atTop (𝓝 x)) :
    TendstoUniformly (fun j => p.path w (u j) (p.clock.joining (u j)))
      (p.path w x (p.clock.joining x)) atTop := by
  have hg := (matched d h₀ h₁ hw).graphs hx d.ready.cutoff (hlo.trans_le p.clock.frequency.1)
  exact EarlySpectral.join hg h.represents (fun y => (p.clock.join y).boundary) (h.limit u x hu)

theorem pointwise (d : Fields I) (hw : p.resolved he w) (x : a.enlarge.space) :
    (Continuous fun t : Icc 0 (time (a.L 0)) => p.A w x t) ∧
      ∀ t ∈ Icc 0 (time (a.L 0)), traceless (p.A w x t) := by
  have hh := StripVelocityEarly.continuous_trace hu d.ready.cutoff
    (hw x).comparison.smooth.continuousOn (hw x).comparison.profile
  exact ⟨continuousOn_iff_continuous_domRestrict.mp hh.1,hh.2⟩

/-- The only remaining pointwise S4 data for this step are the
quantitative entry estimates. -/
theorem control (d : Fields I)
    (h₀ : p.V₀ = V₀ I.E) (h₁ : p.V₁ = V₁ d.u) (hw : p.resolved he w)
    (hx : Extra P k a.α m (L (a.L 0) n)) (hlo : 0 < lo)
    (h : Spectral p U)
    (he' : ∀ x, let l := L (a.L 0) (n+1)
      AssignedStretch.Entries (time (a.L 0)) (Q (a.L 0) (n+1)) l
        (FirstScale.duration c₀ p.f l) β cA CA p.f τ (rate s x) (p.A w x)) :
    p.Control w cA CA β := by
  have hh := outputs d h₀ h₁ hw hx hlo h
  exact ⟨hh.1,fun x => (pointwise d hw x).1,hh.2.2,fun x => (pointwise d hw x).2,he'⟩

end Gsqg.EarlyUniform

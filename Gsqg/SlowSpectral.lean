module

public import Gsqg.EarlyUniform
public import Gsqg.SlowRetime
public import Gsqg.SlowProjection
public import Gsqg.SlowFixedContinuous

@[expose] public section

/-!
# The slow graph in the late Fourier decomposition (§5.11)

We use the physical graph of the slow solution in the actual strip family.
The same clock is used in the moving interval, its constant extension and
the comparison of the four summands. Lowering the vertical order to one
does not change the physical graph.
-/

noncomputable section
namespace Gsqg.SlowSpectral

open Set Filter MeasureTheory StripSpace StripSpace.Parameters StripSource
  StripMap FirstStretch MovingFrame EarlyKernel ComparisonAssembly Scales Outer
open EarlyUniform (Part Spectrum Spectral rate)
open EarlySpectral (Scale ordinate)
open TimeChange (clock)
open SlowRetime (Slow)
open SlowFixedContinuous (retime)
open SlowStrip.Scales (Symbol)
open VerticalJet (domain Jet)
open SlowProjection (project lower output_project)

set_option maxRecDepth 16000

variable {a : Parameters} {γ c C τ c₀ lo hi CV Cw : ℝ}
  {v : Family a.enlarge (time (a.L 0))}
  {ha : 0 < a.α} {hu : a.α < 1} {hd : StripData.Conclusions a.enlarge}
  {n m j : ℕ} {s : Stage (a := a) v ha hu hd c C τ n}
  {I : Inputs s γ GevreyBump.ρ CV Cw}
  {P : Weighted.Front} {k : ComparisonGeneral.Constants}
  {p : Profiles I P k m c₀ lo hi}

/-- The continuous density on the common rescaled time interval. -/
def fb (p : Profiles I P k m c₀ lo hi) (U : a.enlarge.space → Slow (time (a.L 0)) P.ε) :
    Spectrum p :=
  fun x => SlowRetime.pull (U x) (SlowRetime.path p.clock.coefficients.change
    (fun y => (p.clock.join y).start.le) x)

/-- The zeroth Fourier atom vanishes along with all other integer atoms.
The physical value is read only where the late clock is defined. -/
structure Result (p : Profiles I P k m c₀ lo hi)
    (G : a.enlarge.space → LevelGraph.Point → ℝ) (Y : Spectrum p) : Prop extends Part p Y where
  atoms : ∀ x, ∀ z : ℤ, Y x z = 0
  original : ∀ x, ∀ r ∈ Icc (p.clock.joining x) (time (a.L 0)),
    ∀ t : Scale (Q (a.L 0) (n+1)), t.val = clock (time (a.L 0)) (rate s x) r →
    ∀ z, ∀ y ∈ LevelGraph.bands P.ε, G x ((r,z),y) = ordinate (Y x) t z y

variable {U : a.enlarge.space → Slow (time (a.L 0)) P.ε}
    {F : a.enlarge.space → {r : SlowStrip.Scales // r.T = time (a.L 0)}}

theorem of_raw (p : Profiles I P k m c₀ lo hi)
    (F : a.enlarge.space → {r : SlowStrip.Scales // r.T = time (a.L 0)})
    (u : ∀ x, (retime (F x)).Fourier (domain P.ε) 1)
    (he : ∀ x, ∀ᵐ ξ : ℝ, ∀ t : (retime (F x)).I, U x ξ t = Symbol.raw (u x) ξ t)
    (hc : Continuous U) :
    Result p (fun x => SlowProfile.output (u x)) (fb p U) := by
  obtain ⟨hr,ha,hl,hm,_⟩ := SlowRetime.step_two F u he hc p.clock.coefficients.change
    (fun x => (p.clock.join x).start.le)
    (fun x => (p.clock.join x).late.rescale)
    (fun x => (abs_le.mp (p.clock.join x).late.coefficients.length).1)
  refine ⟨⟨hr.member,hl,fun w x => hm x w⟩,ha,?_⟩
  intro x r ht t hs
  refine hr.graph x r ht t ?_
  rw [hs]
  have h := (p.clock.join x).late.rescale
  exact max_eq_left (h.strict.monotoneOn (left_mem_Icc.mpr h.start) ht ht.1)

theorem of_high (p : Profiles I P k m c₀ lo hi) (hj : 1 ≤ j)
    (F : a.enlarge.space → {r : SlowStrip.Scales // r.T = time (a.L 0)})
    (u : ∀ x, (retime (F x)).Fourier (domain P.ε) j)
    (he : ∀ x, ∀ᵐ ξ : ℝ, ∀ t : (retime (F x)).I,
      U x ξ t = Symbol.raw (project hj (u x)) ξ t)
    (hc : Continuous U) :
    Result p (fun x => SlowProfile.output (u x)) (fb p U) := by
  simpa only [output_project] using of_raw p F (fun x => project hj (u x)) he hc

/-- Only the remaining three terms need to be synthesized separately.
The first term is the physical slow graph supplied to the early problem. -/
theorem Result.spectral {Y ell tail corr : Spectrum p}
    {G : a.enlarge.space → LevelGraph.Point → ℝ} (h : Result p G Y)
    (h₁ : Part p ell) (h₂ : Part p tail) (h₃ : Part p corr)
    (hz : ∀ x, ∀ r ∈ Icc (p.clock.joining x) (time (a.L 0)),
      ∀ t : Scale (Q (a.L 0) (n+1)), t.val = clock (time (a.L 0)) (rate s x) r →
      ∀ z, ∀ y ∈ LevelGraph.bands P.ε, p.Z x ((r,z),y) =
        G x ((r,z),y) + ordinate (ell x) t z y +
          ordinate (tail x) t z y + ordinate (corr x) t z y) :
    Spectral p (Y + ell + tail + corr) := by
  apply Spectral.of_parts h.toPart h₁ h₂ h₃
  intro x r hr t ht z y hy
  rw [hz x r hr t ht z y hy,h.original x r hr t ht z y hy]


section Joint
open scoped Topology
open SlowStrip (running running_continuous running_spec)
open TimeChange (longitudinal transverse speed freq)

variable {X : Type*} [TopologicalSpace X] {T : ℝ} {f : X → ℝ → ℝ}

/-- A strict uniform error for the frequencies propagates to their
running minima, independently of the location of either minimum. -/
theorem running_dist {u w : ℝ → ℝ} {t ε : ℝ} (hu : ContinuousOn u (Icc 0 T))
    (hw : ContinuousOn w (Icc 0 T)) (ht : t ∈ Icc 0 T)
    (he : ∀ t ∈ Icc 0 T, dist (u t) (w t) < ε) :
    dist (running u t) (running w t) < ε := by
  obtain ⟨r,hr,hr'⟩ := (running_spec hu ht).1
  obtain ⟨s,hs,hs'⟩ := (running_spec hw ht).1
  have h₁ := he r (Icc_subset_Icc_right ht.2 hr)
  have h₂ := he s (Icc_subset_Icc_right ht.2 hs)
  rw [Real.dist_eq,abs_lt] at h₁ h₂ ⊢
  constructor
  · linarith only [h₁.1,hr',(running_spec hw ht).2 r hr]
  · linarith only [h₂.2,hs',(running_spec hu ht).2 s hs]

theorem running_joint (h : Continuous (fun z : X × Icc (0:ℝ) T => f z.1 z.2)) :
    Continuous (fun z : X × Icc (0:ℝ) T => running (f z.1) z.2) := by
  have h₁ (x : X) : ContinuousOn (f x) (Icc 0 T) :=
    continuousOn_iff_continuous_domRestrict.mpr
      (h.comp ((continuous_const (y := x)).prodMk continuous_id))
  apply continuous_iff_continuousAt.mpr
  intro z
  have hu := ClockContinuity.uniform_time h (continuous_fst.tendsto z)
  have hm : Continuous (fun y : X × Icc (0:ℝ) T => running (f z.1) y.2) :=
    (continuousOn_iff_continuous_domRestrict.mp (running_continuous (h₁ z.1))).comp
      continuous_snd
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu _ (half_pos hε),
    Metric.tendsto_nhds.mp (hm.tendsto z) _ (half_pos hε)] with y hy hy'
  have hr := running_dist (h₁ z.1) (h₁ y.1) y.2.property hy
  exact (dist_triangle _ (running (f z.1) y.2) _).trans_lt
    ((add_lt_add ((dist_comm _ _).trans_lt hr) hy').trans_eq (add_halves ε))

/-- All clock inputs of the slow equation vary jointly in the datum and
physical time. No continuous choice of a minimizing time is needed. -/
theorem frame_joint {A : X → ℝ → Mat} (R : ∀ x, Frame T (A x)) (α H f : ℝ)
    (hT : 0 ≤ T) (h : Continuous (fun z : X × Icc (0:ℝ) T => A z.1 z.2)) :
    (Continuous fun z : X × Icc 0 T => longitudinal (R z.1) z.2) ∧
    (Continuous fun z : X × Icc 0 T => transverse (R z.1) z.2) ∧
    (Continuous fun z : X × Icc 0 T => speed α H T (R z.1).g z.2) ∧
    (Continuous fun z : X × Icc 0 T => freq f T (R z.1).g z.2) ∧
    (Continuous fun z : X × Icc 0 T => running (freq f T (R z.1).g) z.2) := by
  have h₀ : ClockContinuity.Fields α H f R := ClockContinuity.fields hT h
  exact ⟨h₀.frame.chi,h₀.frame.shear,h₀.speed,h₀.frequency,running_joint h₀.frequency⟩

end Joint

section Weighted
open SlowFixedContinuous (Time Space forget forget_eq forget_continuous)
open SlowStrip (running)
open TimeChange (freq)

/-- Projection is a single bounded linear map for every weighted density
in the common physical space. The analytic weights have not yet been removed. -/
theorem project_joint {X : Type*} [TopologicalSpace X] {T e : ℝ}
    (R : X → {r : SlowStrip.Scales // r.T = T}) (hj : 1 ≤ j)
    {u : X → Space T (Jet (domain e) j)} (h : Continuous u) :
    Continuous (Y := Slow T e) (fun x =>
      project (p := retime (R x)) hj (u x)) := by
  let L := (lower (D := domain e) hj).compLeftContinuous ℂ (Time T)
  exact (L.compLpL 1 volume).continuous.comp h

/-- Extract the unweighted C¹ Fourier representative from a solution of
arbitrary order on the common physical interval. -/
def density {X : Type*} {T e : ℝ} (R : X → {r : SlowStrip.Scales // r.T = T})
    (hj : 1 ≤ j) (u : X → Space T (Jet (domain e) j)) : X → Slow T e :=
  fun x => forget (p := retime (R x)) (project (p := retime (R x)) hj (u x))

theorem density_joint {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {T e d : ℝ} (R : X → {r : SlowStrip.Scales // r.T = T}) (hj : 1 ≤ j)
    (hbar : Continuous (fun z : X × Time T => (retime (R z.1)).bar z.2))
    (hd : ∀ x, (retime (R x)).c = d)
    {u : X → Space T (Jet (domain e) j)} (h : Continuous u) :
    Continuous (density R hj u) :=
  forget_continuous hbar hd (project_joint R hj h)

/-- Specialization to the actual minimum in Lemma 5.5. The continuity
input concerns only the weighted solution in its fixed-point space. -/
theorem of_weighted (p : Profiles I P k m c₀ lo hi) (hj : 1 ≤ j)
    (F : a.enlarge.space → {r : SlowStrip.Scales // r.T = time (a.L 0)})
    {d : ℝ} (hconstant : ∀ x, (F x).val.c = d)
    (hbar : ∀ x, ∀ t ∈ Icc 0 (time (a.L 0)),
      (F x).val.bar t = running (freq p.f (time (a.L 0)) (s.frame x).g) t)
    {u : a.enlarge.space → Space (time (a.L 0)) (Jet (domain P.ε) j)}
    (h : Continuous u) :
    Result p (fun x => SlowProfile.output (p := retime (F x)) (u x))
      (fb p (density F hj u)) := by
  let : TopologicalSpace.MetrizableSpace a.enlarge.space := a.enlarge.metrizable
  have hm : Continuous (fun z : a.enlarge.space × Time (time (a.L 0)) =>
      (retime (F z.1)).bar z.2) :=
    (running_joint p.clock.coefficients.physical.frequency).congr
      (fun z => (hbar z.1 _ z.2.property).symm)
  refine of_high p hj F (fun x => u x) ?_ (density_joint F hj hm hconstant h)
  exact fun x => forget_eq (p := retime (F x)) (project (p := retime (F x)) hj (u x))

end Weighted
end Gsqg.SlowSpectral

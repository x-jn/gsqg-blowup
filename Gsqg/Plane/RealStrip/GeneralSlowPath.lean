module

public import Gsqg.Plane.RealStrip.GeneralClock
public import Gsqg.Plane.RealStrip.GeneralSlow
public import Gsqg.LateRadiusParts

@[expose] public section

/-!
# One simultaneous slow selection for all real strip data

Use the actual frame of the given matrix and the full space of real exterior fields.
One weighted path per datum gives the early comparison graph, the
late physical force, and the continuous part of the initial spectral
background, including its value at each moving joining time.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.GeneralSlowPath
open Set Filter Real MeasureTheory
open scoped Topology
open Weighted (Front)
open GeneralInputs (Params)
open Gsqg.Plane.RealStrip.GeneralClock (Clock rate)
open Gsqg.Plane.RealStrip.GeneralSlow (Witness Local Limit)
open Gsqg.GeneralSlow (WeightedSpace Spectrum)
open TimeChange (freq longitudinal transverse)
open SlowFixedContinuous (Time retime)
open SlowRetime (Slow path pull lifted)
open EarlySpectral (Scale Fourier Primed)
open StripTimes (epsilon)
open SourceShearWindows (inverseClock)
open Mixed (mixed)

set_option maxRecDepth 16000
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

variable {P : Front} {m : ℕ} {s : Params} {lo hi f K : ℝ}
  {b : Clock s lo hi f} {x : Datum s} {Y : Datum s → LevelGraph.Point → ℝ}

/-- The horizontal frequency for the frame in the supplied datum. -/
abbrev lam (f : ℝ) (x : Datum s) := freq f s.T x.frame.g

abbrev Solves (P : Front) (m : ℕ) (K : ℝ) (_b : Clock s lo hi f) (x : Datum s)
    (G : LevelGraph.Point → ℝ) (p : GeneralSlow.Clock s.T) (u : WeightedSpace P m s.T) :=
  Witness (M := s.M) P m s.l s.CM K (lam f x) (rate x)
    (longitudinal x.frame) (transverse x.frame) x.p G p u

def Selection (P : Front) (m : ℕ) (K : ℝ) (b : Clock s lo hi f) (x : Datum s)
    (G : LevelGraph.Point → ℝ) : Prop :=
  ∃ p u, Solves P m K b x G p u

theorem Selection.slow {G : LevelGraph.Point → ℝ} (h : Selection P m K b x G) :
    EarlyGraph.Slow m P s.l (m+2).factorial s.I G (lam f x) (rate x)
      (longitudinal x.frame) (transverse x.frame)
      (VelocityPhysical.cutoff s.α GevreyBump.ρ s.d)
      (fun z : EarlyKernel.Domain (b.joining x) =>
        ExteriorPotential.velocity (x.p (Gsqg.EarlyStability.incl (b.join x).stop.le z.1)) s.M z.2) := by
  obtain ⟨p,u,hu⟩ := h
  exact Witness.slow hu (b.join x).stop.le

theorem Selection.piece {G : LevelGraph.Point → ℝ} (h : Selection P m K b x G)
    (hl : epsilon s.l ^ 3 ≤ 1/128) :
    LateClock.Piece P (b.joining x) s.T (lam f x) G
      (LateSlowPiece.force P s.α s.d (lam f x) (rate x) (transverse x.frame) G
        (LateSlowPiece.stream s.M x.p)) (1/128) := by
  obtain ⟨p,u,hu⟩ := h
  exact Witness.piece hu hl (b.join x).start.le

/-- No dependence on the other three paths enters through the H3
argument. The given path is used at every time in the slow equation. -/
theorem select (b : Clock s lo hi f)
    (h : Local P m s.α s.C s.CV s.CM lo hi s.l) :
    ∃ K ≥ (0:ℝ), ∃ Y : Datum s → LevelGraph.Point → ℝ,
      ∀ x, Selection P m K b x (Y x) := by
  obtain ⟨K,hK,hh⟩ := h.1
  have hs (x : Datum s) : ∃ G, Selection P m K b x G :=
    hh x.frame x.b₀ b.frequency b.valid.time (x.continuous b.valid) x.property.box x.data
      (b.estimates x) x.p x.p.continuous
  choose Y hY using hs
  exact ⟨K,hK,Y,hY⟩

/-- The scale record, the full jet path, and its dependence on all
input data. The field Y is fixed before continuity is established. -/
structure Family (P : Front) (m : ℕ) (K : ℝ) (b : Clock s lo hi f)
    (Y : Datum s → LevelGraph.Point → ℝ) where
  p : Datum s → GeneralSlow.Clock s.T
  u : Datum s → WeightedSpace P m s.T
  witness : ∀ x, Solves P m K b x (Y x) (p x) (u x)
  continuous : Continuous u

theorem realize (h : Limit P m s.α s.C s.CV s.CM lo hi s.l)
    (hs : ∀ x, Selection P m K b x (Y x)) :
    Nonempty (Family P m K b Y) := by
  choose p u hu using hs
  refine ⟨⟨p,u,hu,?_⟩⟩
  exact h f b.frequency (fun x : Datum s => x.frame) (fun x => x.b₀)
    (fun x => x.p) (continuous_M b.valid) (continuous_p s)
    (fun x => x.property.box) (fun x => x.data) Y p u hu

theorem family (b : Clock s lo hi f)
    (h : Local P m s.α s.C s.CV s.CM lo hi s.l) :
    ∃ K ≥ (0:ℝ), ∃ Y, Nonempty (Family P m K b Y) := by
  obtain ⟨K,hK,Y,hY⟩ := select b h
  exact ⟨K,hK,Y,realize h.2 hY⟩

namespace Family
variable (w : Family P m K b Y)
include w

theorem selection (x : Datum s) : Selection P m K b x (Y x) :=
  ⟨w.p x,w.u x,w.witness x⟩

theorem bar : Continuous (fun z : Datum s × Time s.T => (retime (w.p z.1)).bar z.2) :=
  (SlowSpectral.running_joint b.coefficients.physical.frequency).congr
    (fun z => ((w.witness z.1).scale _ z.2.property).2.symm)

def density : Datum s → Slow s.T P.ε :=
  SlowSpectral.density w.p (show 1 ≤ m+2 by omega) w.u

def fb (x : Datum s) : Fourier s.Q P.ε :=
  pull (w.density x) (path b.coefficients.change (fun y => (b.join y).start.le) x)

/-- Vanishing of the smooth exterior field forces the selected path
to vanish. The rough exterior field does not enter this equation. -/
theorem u_zero (x : Datum s) (h : ∀ t : s.I, (x.p t).val = 0) : w.u x = 0 :=
  (w.witness x).result.zero h

@[simp] theorem u_base (x : Datum s) (hs : GeneralInputs.Valid s) :
    w.u (ofSymmetric (x.base hs)) = 0 :=
  w.u_zero _ (fun _ => rfl)

theorem graph_zero (x : Datum s) (h : ∀ t : s.I, (x.p t).val = 0) : Y x = 0 := by
  rw [(w.witness x).graph,w.u_zero x h]
  exact SlowResult.output_zero (retime (w.p x)) (m+2) P.ε

theorem graph_base (x : Datum s) (hs : GeneralInputs.Valid s) :
    Y (ofSymmetric (x.base hs)) = 0 :=
  w.graph_zero _ (fun _ => rfl)

/-- The zeroth-order estimate has no factorial loss. -/
theorem graph_bound (x : Datum s) (t : s.I) (X : ℝ) {y : ℝ}
    (hy : y ∈ LevelGraph.bands P.ε) :
    |Y x ((t,X),y)| ≤ epsilon s.l ^ 3 := by
  let r := retime (w.p x)
  have hg : r.L ≤ r.c := by linarith [(w.witness x).result.gap,r.L_pos]
  rw [(w.witness x).graph]
  exact (SlowProfile.get_bound (SlowSynthesis.synthesis (p := r) 0 (w.u x) t X) 0
      (Gsqg.SlowSymmetry.mem hy)).trans
    ((SlowProfile.point_bound (p := r) (f := w.u x) hg t X).trans
      (w.witness x).result.solution.2.1)

/-- The comparison scalar is flat at every physical time. -/
theorem scalar_base (x : Datum s) (hs : GeneralInputs.Valid s) (t : ℝ) :
    LevelVelocity.slice (Gsqg.ComparisonGeneral.scalar P (ofSymmetric (x.base hs)).frame f
      (Y (ofSymmetric (x.base hs)))) t = LevelComparison.scalar (Weighted.p P) 0 := by
  rw [w.graph_base x hs]
  rfl

/-- Comparing the slow profiles directly avoids paying the slow error twice.
This estimate holds on the full physical clock before restriction to the join. -/
theorem scalar_compare (x : Datum s) (hs : GeneralInputs.Valid s) (t : s.I)
    (i j : ℕ) (hij : i+j ≤ m+2) (z : Point) :
    |Partials.mixed i j
      (LevelVelocity.slice (Gsqg.ComparisonGeneral.scalar P x.frame f (Y x)) t -
       LevelVelocity.slice (Gsqg.ComparisonGeneral.scalar P (ofSymmetric (x.base hs)).frame f
         (Y (ofSymmetric (x.base hs)))) t) z| ≤ epsilon s.l ^ 2 := by
  have ht : (retime (w.p x)).scale t = freq f s.T x.frame.g t :=
    ((w.witness x).scale t t.property).1
  rw [w.scalar_base x hs t,Gsqg.ComparisonGeneral.scalar,← LevelComparison.scalar_eq,
    ← ht,(w.witness x).graph]
  exact (w.witness x).result.bounds t i j hij z

theorem density_zero (x : Datum s) (h : ∀ t : s.I, (x.p t).val = 0) :
    w.density x = 0 :=
  GeneralSlow.density_zero (p := retime (w.p x)) (show 1 ≤ m+2 by omega) (w.u_zero x h)

@[simp] theorem density_base (x : Datum s) (hs : GeneralInputs.Valid s) :
    w.density (ofSymmetric (x.base hs)) = 0 :=
  w.density_zero _ (fun _ => rfl)

/-- The density contributes no atoms, including at frequency zero. -/
theorem fb_atom (x : Datum s) (n : ℤ) : w.fb x n = 0 :=
  SlowRetime.atoms (w.density x) (path b.coefficients.change (fun y => (b.join y).start.le) x) n

/-- In the mixed measure this includes every integer frequency. -/
theorem fb_zero (x : Datum s) (h : ∀ t : s.I, (x.p t).val = 0) :
    w.fb x =ᵐ[Mixed.mixed] 0 :=
  GeneralSlow.pull_zero (w.density_zero x h)
    (path b.coefficients.change (fun y => (b.join y).start.le) x)

theorem fb_base (x : Datum s) (hs : GeneralInputs.Valid s) :
    w.fb (ofSymmetric (x.base hs)) =ᵐ[Mixed.mixed] 0 :=
  w.fb_zero _ (fun _ => rfl)

theorem fb_base_toL1 (x : Datum s) (hs : GeneralInputs.Valid s)
    (hi : Integrable (w.fb (ofSymmetric (x.base hs))) Mixed.mixed) :
    hi.toL1 (w.fb (ofSymmetric (x.base hs))) = 0 :=
  GeneralSlow.path_zero (w.fb_base x hs) hi

/-- Vanishing in the time-dependent representation used by the nonlinear
source, simultaneously on both clock windows and their extensions. -/
theorem slow_base (x : Datum s) (hs : GeneralInputs.Valid s) :
    let y := ofSymmetric (x.base hs)
    ∀ᵐ k ∂mixed, ∀ t : ℝ,
      Gsqg.SourceCouplingSlow.path (p₀ := retime (w.p y)) P (show 1 ≤ m+2 by omega) (w.u y)
        (inverseClock (retime (w.p y)) (b.joining y) (rate y)) t k = 0 := by
  intro y
  exact GeneralSlow.source_zero (p := retime (w.p y)) P (show 1 ≤ m+2 by omega)
    (w.u_base x hs) (inverseClock (retime (w.p y)) (b.joining y) (rate y))

/-- Strong continuity of the C¹ Fourier paths before and after the
constant extension, with all integer atoms set to zero. -/
theorem spectral :
    Continuous w.density ∧ Spectrum P s.T s.Q b.joining rate Y w.fb ∧
      Continuous (fun x => lifted (w.density x)
        (path b.coefficients.change (fun y => (b.join y).start.le) x)) :=
  GeneralSlow.spectrum (P := P) (m := m) (p := w.p) (Y := Y) w.continuous w.bar
    (fun x => (w.witness x).fixed) (fun x => (w.witness x).graph) b.coefficients.change
    (fun x => (b.join x).start.le) (fun x => (b.join x).late.rescale)
    (fun x => (abs_le.mp (b.join x).late.coefficients.length).1)

theorem spectrum : Spectrum P s.T s.Q b.joining rate Y w.fb :=
  w.spectral.2.1

theorem along {u : ℕ → Datum s} (hu : Tendsto u atTop (𝓝 x)) :
    Primed w.fb x u ∧ EarlyLate.Converges b.joining s.T P.ε Y x u := by
  have h := w.spectrum
  have hp := h.primed x u hu
  exact ⟨hp,h.represents.converges (fun x => (b.join x).start.le)
    (fun x => (b.join x).late.rescale) hp (b.limits hu).clock⟩

/-- Synthesis at the common left endpoint recovers each datum's own
physical joining value, with no movement in the horizontal argument. -/
theorem trace (x : Datum s) (z : ℝ) {y : ℝ} (hy : y ∈ LevelGraph.bands P.ε) :
    Y x ((b.joining x,z),y) = EarlySpectral.ordinate (w.fb x)
      ⟨-(s.Q^2),left_mem_Icc.mpr (neg_nonpos.mpr (sq_nonneg _))⟩ z y :=
  w.spectrum.represents.trace (fun x => (b.join x).stop.le) x z hy

theorem joining {u : ℕ → Datum s} (hu : Tendsto u atTop (𝓝 x)) :
    ∀ δ > (0:ℝ), ∀ᶠ n in atTop, ∀ z, ∀ y ∈ LevelGraph.bands P.ε,
      dist (Y x ((b.joining x,z),y)) (Y (u n) ((b.joining (u n),z),y)) < δ := by
  intro δ hδ
  have hp := (w.along hu).1
  have hi := w.spectrum.represents.member
  unfold Primed at hp
  filter_upwards [hp.eventually (gt_mem_nhds hδ)] with n hn z y hy
  rw [w.trace x z hy,w.trace (u n) z hy]
  exact (EarlySpectral.same_time (hi x) (hi (u n)) _ z hy).trans_lt hn

theorem original (x : Datum s) (r : ℝ) (hr : r ∈ Icc (b.joining x) s.T)
    (t : Scale s.Q) (ht : t.val = TimeChange.clock s.T (rate x) r) :
    ∀ z, ∀ y ∈ LevelGraph.bands P.ε, Y x ((r,z),y) = EarlySpectral.ordinate (w.fb x) t z y := by
  refine w.spectrum.represents.graph x r hr t ?_
  rw [ht]
  have h := (b.join x).late.rescale
  exact max_eq_left (h.strict.monotoneOn (left_mem_Icc.mpr h.start) hr hr.1)

theorem physical :
    Continuous (fun x => GeneralSlow.raw P m (w.p x) (w.u x)) ∧
    ∀ x, ∀ u : ℕ → Datum s, Tendsto u atTop (𝓝 x) →
      ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ t ∈ s.I, ∀ z, ∀ y ∈ LevelGraph.bands P.ε,
        dist (Y x ((t,z),y)) (Y (u n) ((t,z),y)) < ε :=
  GeneralSlow.physical P m (p := w.p) (Y := Y) w.continuous w.bar
    (fun x => (w.witness x).fixed) (fun x => (w.witness x).graph)

/-- The terminal frequency fixes a uniform positive analytic radius.
The gap in the slow construction suffices on the full space of data
and avoids any compactness requirement on that space. -/
theorem radius (x : Datum s) :
    2*f + f/16 ≤ (retime (w.p x)).radius s.T := by
  let t : Time s.T := ⟨s.T,right_mem_Icc.mpr b.valid.time.le⟩
  have he : (retime (w.p x)).scale t = f :=
    ((w.witness x).scale _ t.property).1.trans (b.estimates x).terminal
  have h := (retime (w.p x)).late_radius (w.witness x).result.gap t he.ge
  rw [he] at h
  exact h

theorem analytic {ρ : ℝ} (hρ : ρ ≤ f/16) (x : Datum s)
    (h : Integrable (w.fb x) Mixed.mixed) :
    Gsqg.LateRadiusLimit.Analytic ρ (epsilon s.l ^ 3) (h.toL1 (w.fb x)) := by
  have hm : 1 ≤ m+2 := by omega
  let g := Gsqg.SlowProjection.project (p := retime (w.p x)) hm (w.u x)
  have hg : ‖g‖ ≤ epsilon s.l ^ 3 :=
    (Gsqg.SlowProjection.project_bound (p := retime (w.p x)) hm (w.u x)).trans
      (w.witness x).result.solution.2.1
  have hr : ρ ≤ (retime (w.p x)).radius s.T :=
    (hρ.trans (le_add_of_nonneg_left (mul_nonneg (by norm_num) b.pos.le))).trans (w.radius x)
  exact Gsqg.LateRadiusParts.relax
    (Gsqg.LateRadiusParts.slow (path b.coefficients.change (fun y => (b.join y).start.le) x)
      (SlowFixedContinuous.forget_eq (p := retime (w.p x)) g) hr) le_rfl hg

end Family

end Gsqg.Plane.RealStrip.GeneralSlowPath

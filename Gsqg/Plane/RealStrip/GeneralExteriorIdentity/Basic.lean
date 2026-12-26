module

public import Gsqg.Plane.RealStrip.ExteriorFields
public import Gsqg.Plane.RealStrip.GeneralClock
public import Gsqg.LateExteriorIdentity
public import Gsqg.Plane.RealStrip.LateSourceReality.Exterior

@[expose] public section

/-!
# Exterior path data for a real ordinary strip

The physical model keeps the projected primitive of the full smooth
field, including its affine part, and the entire rough potential. The
clamped inverse time agrees with the actual time change on the late
slab. Both paths are real and continuous in the integrated time norm.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Gsqg.GraphFront Gsqg.CompositionCauchy
namespace Gsqg.Plane.RealStrip.GeneralExteriorIdentity

open GeneralInputs (Params)
open Gsqg.Plane.RealStrip.GeneralExterior (Fields coarse src)
open Gsqg.Plane.RealStrip.GeneralClock (Clock rate)
open Gsqg.Plane.RealStrip.ExteriorPotential (constant)
open ExteriorSmooth (order)
open StripSourceSix (LateData Input)
open LateExteriorSpectrum (Model late)
open Gsqg.LateExteriorIdentity (extend clamp_val)
open ClockCoefficients (Window inverseTime)
open ClockContinuity (first Coefficients)
open TimeChange (transverse)
open Weighted (Front both)
open LateExteriorLimit (Space)

set_option maxHeartbeats 1100000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {s : Params} {lo hi f : ℝ} (h : Fields s) (b : Clock s lo hi f)

/-- Full physical-time model, using the very same cutoff and rough
representative that determine the early solution. -/
def model : Model (Datum s) s.I s.α :=
  let scales := ExteriorSmooth.scales_of_choice h.order
    (zero_lt_one.trans_le (ExteriorPotential.const_ge h.valid.hV)) h.scale h.cut
  Model.ofRough h.valid.alpha h.valid.upper
    (ExteriorPotential.family (coarse s).continuous h.radius h.cutoff h.size
      h.scale h.valid.hV (ExteriorSmooth.order_bounds h.order).1)
    scales (ExteriorSmooth.window_cut scales.pos) (src s).continuous h.valid.hg'
    s.R_pos.le (fun z => z.1.rough z.2)

theorem balanced : LateSourceReality.Balanced (model h) := by
  exact ⟨fun w x y => ExteriorPotential.projected_real (w.1.p w.2) h.radius
    h.valid.hV h.scale h.order x y⟩

/-- Both the smooth and the combined input are paths on the fixed
comparison clock. Their data converge in the integral of the uniform
time norm for every convergent sequence of physical inputs. -/
def path (J : Model (Datum s) s.I s.α) : Datum s → LateExteriorLimit.Path (Window s.Q) :=
  late J b.coefficients b.pos (fun x => (b.join x).start.le)
    (fun x => (b.join x).boundary) (fun x => (b.join x).late)

theorem path_continuous (J : Model (Datum s) s.I s.α) :
    Continuous fun x => (path b J x).data :=
  LateExteriorSpectrum.late_continuous J b.coefficients b.pos (fun x => (b.join x).start.le)
    (fun x => (b.join x).boundary) (fun x => (b.join x).late)

theorem convergence {r : ℕ → Datum s} {x : Datum s} (hr : Tendsto r atTop (𝓝 x)) :
    Tendsto (fun n => (path b (model h).smooth (r n)).data) atTop
        (𝓝 (path b (model h).smooth x).data) ∧
    Tendsto (fun n => (path b (model h) (r n)).data) atTop (𝓝 (path b (model h) x).data) :=
  ⟨((path_continuous b (model h).smooth).tendsto x).comp hr,
    ((path_continuous b (model h)).tendsto x).comp hr⟩

local instance window_nonempty (q : ℝ) : Nonempty (Window q) :=
  ⟨⟨0,neg_nonpos.mpr (sq_nonneg q),le_rfl⟩⟩

theorem real (x : Datum s) : LateSourceReality.RealPath (path b (model h) x) := by
  unfold path late
  exact (balanced h).path _ _ _ x

theorem real_smooth (x : Datum s) :
    LateSourceReality.RealPath (path b (model h).smooth x) := by
  unfold path late
  exact (balanced h).background.path _ _ _ x

/-- Restrict the physical fields and the identical clock for the local estimates. -/
def localData (x : Datum s) : LateData s.α (constant s.CV) s.c₁ lo s.CM s.l where
  t₀ := b.joining x
  T := s.T
  f := f
  H := s.H
  S := FirstScale.duration s.c₀ f s.L
  C' := s.C
  γ := s.γ
  g := x.frame.g
  b := x.b₀
  bstar := transverse x.frame
  floor := b.frequency.1
  thin := h.valid.hg'
  late := (b.join x).late
  join := (b.join x).boundary
  φ t := ExteriorPotential.potential (x.p (extend (b.mem x).1 t))
  θ t := x.θ (extend (b.mem x).1 t)
  smooth t := ExteriorPotential.gevrey (x.p (extend (b.mem x).1 t))
    h.radius h.cutoff h.size h.scale h.valid.hV
  rough t := x.rough (extend (b.mem x).1 t)

def input (x : Datum s) : Input (Icc (b.joining x) s.T) :=
  (localData h b x).input h.valid.alpha h.valid.upper
    (zero_lt_one.trans_le (ExteriorPotential.const_ge h.valid.hV))
    (zero_le_one.trans h.valid.hM) b.positive h.cut

theorem theta_continuous (x : Datum s) :
    Continuous (localData h b x).θ :=
  x.θ.continuous.comp (continuous_subtypeVal.subtype_mk _)

theorem jets_measurable (x : Datum s) (n : ℕ) (hn : n ≤ order s.M) :
    let d := localData h b x
    Measurable (fun p : Icc d.t₀ d.T × ℝ => ExteriorSmooth.evalJets (d.φ p.1) n p.2) := by
  have he : Continuous (extend (T := s.T) (b.mem x).1) :=
    continuous_subtypeVal.subtype_mk _
  have a := ExteriorPotential.family (x.p.continuous.comp he) h.radius h.cutoff
    h.size h.scale h.valid.hV (ExteriorSmooth.order_bounds h.order).1
  exact measurable_uncurry_of_continuous_of_measurable
    (u := fun t : Icc (b.joining x) s.T =>
      ExteriorSmooth.evalJets (ExteriorPotential.potential (x.p (extend (b.mem x).1 t))) n)
    (a.cont n hn) (fun t => ((a.data t).slice n hn).smooth.continuous.measurable)

theorem continuous_rate (x : Datum s) :
    let d := localData h b x
    ContinuousOn (TimeChange.speed s.α d.H d.T d.g) (Icc d.t₀ d.T) :=
  (b.join x).continuous

section Inverse

variable {q : ℝ}
    (hc : Coefficients s.α s.H f q (fun x : Datum s => x.frame) (fun x => x.b₀) b.joining)

theorem inverse_eq (x : Datum s) (σ : Window q) (hσ : first s.T rate b.joining x ≤ (σ:ℝ)) :
    (inverseTime hc (fun i => (b.mem i).1) (x,σ):ℝ) =
      TimeChange.physical (b.joining x) s.T (rate x) σ := by
  change TimeChange.physical (b.joining x) s.T (rate x)
    (max σ.val (first s.T rate b.joining x)) = _
  rw [max_eq_left hσ]

end Inverse

open StripSourceResidual (back)
open Gsqg.StripSourceTransfer (Span align)

variable {p : LateSpace.Params}
    (hp : Coefficients s.α s.H f p.Q (fun i : Datum s => i.frame) (fun i => i.b₀) b.joining)
    (x : Datum s) (hs : p.a = first s.T rate b.joining x)

include hs in
theorem clamp_ge (t : Span p) : first s.T rate b.joining x ≤ (p.clamp t).val := by
  rw [clamp_val,← hs]
  exact t.property.1

theorem inverse_back (t : Span p) :
    inverseTime hp (fun i => (b.mem i).1) (x,p.clamp t) =
      extend (b.mem x).1 (back (localData h b x) (align hs t)) := by
  apply Subtype.ext
  rw [inverse_eq b hp x _ (clamp_ge b x hs t),clamp_val]
  rfl

/-- The convergence survives nonlinear composition and subsequent removal
of the output atom, in the integrated uniform path norm. It suffices
that the limiting real shifts belong to the open convergence balls. -/
theorem source_tendsto {F : Front} (he : F.ε ≤ 1/10)
    {r : ℕ → Datum s} {x : Datum s} (hr : Tendsto r atTop (𝓝 x))
    {Z V : ℕ → Space (Window s.Q) (both F)} {z v : Space (Window s.Q) (both F)}
    (hZ : Tendsto Z atTop (𝓝 z)) (hV : Tendsto V atTop (𝓝 v))
    (hz : ‖z‖ < 1/32) (hv : ‖v‖ < 1/32) :
    let P := path b (model h).smooth
    let R := path b (model h)
    Tendsto (fun n => LateExteriorLimit.source he (P (r n)) (R (r n)) (Z n) (V n)) atTop
      (𝓝 (LateExteriorLimit.source he (P x) (R x) z v)) := by
  intro P R
  exact LateExteriorLimit.source_tendsto he (A := P ∘ r) (B := R ∘ r)
    (P₀ := P x) (R₀ := R x) (convergence h b hr).1 (convergence h b hr).2 hZ hV
    (hZ.norm.eventually (ge_mem_nhds hz)) (hV.norm.eventually (ge_mem_nhds hv))

end Gsqg.Plane.RealStrip.GeneralExteriorIdentity

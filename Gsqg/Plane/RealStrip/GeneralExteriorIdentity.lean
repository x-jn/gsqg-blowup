module

public import Gsqg.Plane.RealStrip.GeneralExteriorIdentity.Basic
public import Gsqg.Plane.RealStrip.LateSlowPieceBase
public import Gsqg.Plane.RealStrip.LateExteriorIdentity
public import Gsqg.Plane.RealStrip.LateSourceRealizes

@[expose] public section

/-!
# Identification of the spectral and physical exterior potentials

Recover the smooth and rough potentials at the full real displacement,
subtracting the projected primitive at the slow displacement. Both
evaluations use the same inverse clock, frequency and reciprocal speed.
The output projection takes place after these compositions.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Gsqg.GraphFront Gsqg.CompositionCauchy
namespace Gsqg.Plane.RealStrip.GeneralExteriorIdentity

open GeneralInputs (Params)
open Gsqg.Plane.RealStrip.GeneralExterior (Fields potential)
open Gsqg.Plane.RealStrip.GeneralClock (Clock rate)
open Gsqg.Plane.RealStrip.ExteriorPotential (projectedReal projected)
open LateExteriorSpectrum (exterior late late_physical)
open Gsqg.LateExteriorIdentity (extend clamp_val slow)
open Gsqg.Plane.RealStrip.LateExteriorIdentity (displace)
open ClockCoefficients (Window inverseTime)
open ClockContinuity (first Coefficients)
open StripTimes (exponent)
open TimeChange (transverse)
open Weighted (Front both)
open LateExteriorLimit (Space eval)

set_option maxHeartbeats 1100000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {s : Params} {lo hi f : ℝ} (h : Fields s) (b : Clock s lo hi f)

def stream (x : Datum s) := RealStrip.LateSlowPiece.stream s.M (fun t => x.p t)

def graphValue (t : s.I) (x : Datum s) (ν r y z w : ℝ) : ℂ :=
  ν⁻¹ • (projected (x.p t) s.M r (y+z : ℝ) +
    (ExteriorJets.potential s.α (x.θ t) (r,y+z) : ℂ) -
    projected (x.p t) s.M r (y+w : ℝ))

theorem graphValue_re (t : s.I) (x : Datum s) (ν r y z w : ℝ) :
    (graphValue t x ν r y z w).re =
      (potential x t (r,y+z) - stream x t (r,y+w)) / ν := by
  unfold stream RealStrip.LateSlowPiece.stream potential
  rw [EarlyTransport.read_at,EarlyTransport.read_at]
  simp only [graphValue,projectedReal,Complex.real_smul,Complex.mul_re,Complex.sub_re,
    Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,div_eq_mul_inv]
  rw [mul_comm]

theorem point (x : Datum s) (t : Icc (b.joining x) s.T) (r y z w : ℝ) :
    let d := input h b x
    d.physical t r (y+z) - StripSourceResidual.potential d t r ((y:ℂ) + (w:ℂ)) =
      graphValue (extend (b.mem x).1 t) x (rate x t) (r / TimeChange.freq f s.T x.frame.g t)
        y z w := by
  dsimp only
  rw [← Complex.ofReal_add,graphValue,smul_sub]
  rfl

section Inverse

variable {q : ℝ}
    (hc : Coefficients s.α s.H f q (fun x : Datum s => x.frame) (fun x => x.b₀) b.joining)

theorem at_window (x : Datum s) (σ : Window q) (r y z w : ℝ) :
    let t := inverseTime hc (fun i => (b.mem i).1) (x,σ)
    exterior (model h) hc (fun i => (b.mem i).1) x σ r y z w =
      graphValue t x (rate x t) (r / TimeChange.freq f s.T x.frame.g t) y z w := by
  rfl

theorem exterior_re (x : Datum s) (σ : Window q) (r y z w : ℝ)
    (hσ : first s.T rate b.joining x ≤ (σ:ℝ)) :
    let t := TimeChange.physical (b.joining x) s.T (rate x) σ
    let X := r / TimeChange.freq f s.T x.frame.g t
    (exterior (model h) hc (fun i => (b.mem i).1) x σ r y z w).re =
      (potential x t (X,y+z) - stream x t (X,y+w)) / rate x t := by
  dsimp only
  rw [at_window,graphValue_re,inverse_eq b hc x σ hσ]

end Inverse

open StripSourceResidual (back)
open Gsqg.StripSourceTransfer (Coeff Span RealValued align)

variable {p : LateSpace.Params} {F : Front}
    (hp : Coefficients s.α s.H f p.Q (fun i : Datum s => i.frame) (fun i => i.b₀) b.joining)
    (x : Datum s) (hs : p.a = first s.T rate b.joining x)

variable (B Z : Span p → Coeff F) (z : Correction.Space F p)

def aligned : Gsqg.LateSourceScale.Field F p :=
  let τ := back (localData h b x) ∘ align hs
  RealStrip.LateSourceExterior.full (input h b x) τ B Z z

variable (hB : ∀ t, RealValued (F := F) (B t))

include hB in
theorem aligned_eq (t : Span p) (r : ℝ) (y : both F) :
    aligned h b x hs B Z z t r y =
      exterior (model h) hp (fun i => (b.mem i).1) x (p.clamp t) r y
        (displace Z z t r y) (slow B t r y) := by
  dsimp only [aligned,RealStrip.LateSourceExterior.full,Gsqg.LateSourcePhysical.read]
  rw [hB t r,at_window,inverse_back h b hp x hs t]
  exact point h b x (back (localData h b x) (align hs t)) r y
    (displace Z z t r y) (slow B t r y)

include hB hp in
theorem aligned_re (t : Span p) (r : ℝ) (y : both F) :
    let T := TimeChange.physical (b.joining x) s.T (rate x) t
    let X := r / TimeChange.freq f s.T x.frame.g T
    (aligned h b x hs B Z z t r y).re =
      (potential x T (X,y.val+displace Z z t r y) -
        stream x T (X,y.val+slow B t r y)) / rate x T := by
  dsimp only
  rw [aligned_eq h b hp x hs B Z z hB,
    exterior_re h b hp x _ _ _ _ _ (clamp_ge b x hs t),clamp_val]

variable (hj : ∀ i : Datum s, TimeChange.freq f s.T i.frame.g (b.joining i) =
      p.Q ^ exponent s.α)
    (hc : ∀ i : Datum s, TimeChange.Late (b.joining i) s.T s.α s.C s.l p.Q
      (FirstScale.duration s.c₀ f s.L) f i.frame.g i.b₀ (transverse i.frame) (rate i))

include hB in
/-- On the true span the spectral source realizes the difference of the
physical potentials. This identity still includes the full horizontal
constant in the data before composition. -/
theorem aligned_realizes (he : F.ε ≤ 1/10)
    (V W : Space p.I (both F)) (hV : ‖V‖ ≤ 1/32) (hW : ‖W‖ ≤ 1/32)
    (hv : ∀ t : Span p, ∀ (r : ℝ) (y : both F), eval r (p.clamp t) y V = (displace Z z t r y : ℂ))
    (hw : ∀ t : Span p, ∀ (r : ℝ) (y : both F), eval r (p.clamp t) y W = (slow B t r y : ℂ)) :
    let d := model h
    let P := late d.smooth hp b.pos (fun i => (b.mem i).1) hj hc x
    let R := late d hp b.pos (fun i => (b.mem i).1) hj hc x
    Gsqg.LateSourceScale.Realizes p (LateExteriorBounds.term p he P R V W) (aligned h b x hs B Z z) := by
  intro d P R
  have h' := LateExteriorBounds.realizes he P R V W hV hW
  have hu (t : Span p) (r : ℝ) (y : both F) :
      aligned h b x hs B Z z t r y = LateExteriorLimit.physical P R V W r (p.clamp t) y :=
    (aligned_eq h b hp x hs B Z z hB t r y).trans
      (late_physical d hp b.pos (fun i => (b.mem i).1) hj hc he x _ r y hV hW
        (hv t r y) (hw t r y)).symm
  refine ⟨h'.joint,h'.integrable,fun t r y => ?_⟩
  rw [hu,hu]
  exact h'.values t r y

section Source

open Gsqg.LateSourceLimit (Wave Background AnalyticAt SmallAt graph backward_small)
open LateQuadraticLimit (backward)

variable {T Λ ℓ C D ρ : ℝ} (hd : 8 ≤ s.d)
  (w : Wave T p.Q Λ ℓ) (g : Background p.Q F)
  (hP : g.P = late (model h).smooth hp b.pos (fun i => (b.mem i).1) hj hc x)
  (hR : g.R = late (model h) hp b.pos (fun i => (b.mem i).1) hj hc x)
  (he : F.ε ≤ 1/10) (hρ : 0 < ρ) (ag : AnalyticAt ρ C g)
  (az : Gsqg.LateRadiusLimit.Analytic ρ D (RealStrip.LateSourceLimit.input z))
  (small : SmallAt w g (RealStrip.LateSourceLimit.input z))

include hP hR he hρ ag az small in
/-- Evaluate the actual exterior summand of the nonlinear source at any
pair of real synthesized graph heights, before the output projection. -/
theorem evaluation (t : Span p) (r : ℝ) (y : both F) {v u : ℝ}
    (hv : eval r (p.clamp t) y (backward (I := p.I) F (graph g (RealStrip.LateSourceLimit.input z))) = (v:ℂ))
    (hu : eval r (p.clamp t) y (backward (I := p.I) F g.slow) = (u:ℂ)) :
    (RealStrip.LateSourceRealizes.potential p h.valid.alpha h.valid.upper hd w g).exterior z t r y =
      exterior (model h) hp (fun i => (b.mem i).1) x (p.clamp t) r y v u := by
  have hw (σ : p.I) : 0 ≤ (LateSymbolLimit.clock w).val σ :=
    w.data.frequency.le.trans ((LateSymbolLimit.clock w).property σ)
  have h₁ := backward_small (F := F) hw hρ (ag.graph az) small.graph
  have h₂ := backward_small (F := F) hw hρ ag.slow small.slow
  dsimp only [RealStrip.LateSourceRealizes.potential]
  rw [hP,hR]
  exact late_physical (model h) hp b.pos (fun i => (b.mem i).1) hj hc he x (p.clamp t) r y
    (h₁.trans (by norm_num)) (h₂.trans (by norm_num)) hv hu

include hs hP hR he hρ ag az small in
theorem real_part (t : Span p) (r : ℝ) (y : both F) {v u : ℝ}
    (hv : eval r (p.clamp t) y (backward (I := p.I) F (graph g (RealStrip.LateSourceLimit.input z))) = (v:ℂ))
    (hu : eval r (p.clamp t) y (backward (I := p.I) F g.slow) = (u:ℂ)) :
    let T := TimeChange.physical (b.joining x) s.T (rate x) t
    let X := r / TimeChange.freq f s.T x.frame.g T
    ((RealStrip.LateSourceRealizes.potential p h.valid.alpha h.valid.upper hd w g).exterior z t r y).re =
      (potential x T (X,y.val+v) - stream x T (X,y.val+u)) / rate x T := by
  dsimp only
  rw [evaluation h b hp x z hj hc hd w g hP hR he hρ ag az small t r y hv hu,
    exterior_re h b hp x _ _ _ _ _ (clamp_ge b x hs t),clamp_val]

end Source

end Gsqg.Plane.RealStrip.GeneralExteriorIdentity

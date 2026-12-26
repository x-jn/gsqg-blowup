module

public import Gsqg.LateSourceRealizes
public import Gsqg.Plane.RealStrip.LateSourceLimit.Input
public import Gsqg.Plane.RealStrip.LateSourcePhysical

@[expose] public section

/-!
# Physical representation of the real mixed source

Graph products are formed before projecting away the zero output.
Each summand represents its potential modulo a horizontal constant.
-/
noncomputable section
namespace Gsqg.Plane.RealStrip.LateSourceRealizes

open Set Filter MeasureTheory
open scoped Gsqg.GraphFront
open Weighted (Front)
open Gsqg.LateSourceLimit (Wave Background graph frozenGraph linear AnalyticAt SmallAt
  residue backward_small)
open Gsqg.Plane.RealStrip.LateSourceLimit (input input_analytic)
open Gsqg.LateSourceScale (Realizes)
open Gsqg.Plane.RealStrip.LateSourcePhysical (Potential)
open Gsqg.Plane.RealStrip.LateSpectralLimit (Disc)
open LateSpace (Params)
open Correction (Space)
open LateSymbolLimit (background clock)
open LateQuadraticLimit (backward)
export Gsqg.LateSourceRealizes (add)

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000

variable {F : Front} {p : Params}
    {α d T Λ l C D ρ : ℝ}

variable (p) (he : F.ε ≤ 1/10) (ha : 0 < α) (h1 : α < 1) (hd : 8 ≤ d)
    (w : Wave T p.Q Λ l) (h : Background p.Q F)

def potential : Potential F p where
  linear := Gsqg.LateLinearPotential.field p (linear ha h1 hd w h)
  quadratic u t x y := LateQuadraticLimit.expression F α d w
    (graph h (input u)) h.slow (frozenGraph h) x (p.clamp t) y
  shear u t x y := LateShearLimit.joinedValue (background w) h.bhat
    (backward (I := p.I) F h.slow) (backward (I := p.I) F h.ell) (backward (I := p.I) F h.tail)
    (backward (I := p.I) F (input u)) x (p.clamp t) y
  exterior u t x y := LateExteriorLimit.physical h.P h.R
    (backward (I := p.I) F (graph h (input u))) (backward (I := p.I) F h.slow) x (p.clamp t) y

theorem realizes (u : Space F p) (hρ : 0 < ρ) (ah : AnalyticAt ρ C h)
    (au : Gsqg.LateRadiusLimit.Analytic ρ D (input u)) (hs : SmallAt w h (input u)) :
    Realizes p (Gsqg.LateSpectralInput.read (residue he ha h1 hd w h (input u)))
      ((potential p ha h1 hd w h).total u) := by
  have hp (t : p.I) : 0 ≤ (clock w).val t :=
    w.data.frequency.le.trans ((clock w).property t)
  have hg := backward_small (F := F) hp hρ (ah.graph au) hs.graph
  have hb := backward_small (F := F) hp hρ ah.slow hs.slow
  have hl := Gsqg.LateLinearPotential.realizes p (linear ha h1 hd w h)
  have hq := LateQuadraticLimit.realizes (p := p) he ha h1 d w
    (graph h (input u)) h.slow (frozenGraph h) hρ (ah.graph au) ah.slow
    (ah.first.add ah.tail) hs.graph hs.slow hs.frozen
  have hw := Gsqg.LateShearRealizes.realizes p (background w) h.bhat
    (backward (I := p.I) F h.slow) (backward (I := p.I) F h.ell) (backward (I := p.I) F h.tail)
    (backward (I := p.I) F (input u))
  have hx := LateExteriorBounds.realizes (p := p) he h.P h.R
    (backward (I := p.I) F (graph h (input u))) (backward (I := p.I) F h.slow) (hg.trans (by norm_num))
    (hb.trans (by norm_num))
  exact add (add (add hl hq) hw) hx

theorem realizes_disc (u : Disc F p) (hr : Gsqg.LateSynthesis.radiusOK p ρ)
    (ah : AnalyticAt ρ C h) (hs : SmallAt w h (input u.val)) :
    Realizes p (Gsqg.LateSpectralInput.read (residue he ha h1 hd w h (input u.val)))
      ((potential p ha h1 hd w h).total u.val) :=
  realizes p he ha h1 hd w h u.val hr.1 ah (input_analytic u hr) hs

end Gsqg.Plane.RealStrip.LateSourceRealizes

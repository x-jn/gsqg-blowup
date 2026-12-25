module

public import Gsqg.LateSourceLimit
public import Gsqg.LateLinearPotential
public import Gsqg.LateShearRealizes
public import Gsqg.LateSourcePhysical

@[expose] public section

/-!
# Physical value of the mixed residual (§5.11 Step 3b)

The field paired with the spectral construction is defined before
discarding the output constants. Each summand is recovered up to its
horizontal constant, with the same time variable and the same input.
-/
noncomputable section
namespace Gsqg.LateSourceRealizes

open Set Filter MeasureTheory
open scoped Gsqg.GraphFront
open Weighted (Front both)
open LateSourceLimit
open LateSourceScale (Realizes)
open LateSourcePhysical (Potential)
open LateExteriorBounds (sample sample_value sample_joint sample_integrable)
open LateSpectralLimit (Ambient Disc)
open LateSpace (Params Space)
open LateSymbolLimit (background clock)
open LateQuadraticLimit (backward)
open LateSourceParts (value)

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000

variable {F : Front} {p : Params}
    {α d T Λ l C D ρ : ℝ}

theorem add {u v : Ambient F p} {U V : LateSourceScale.Field F p}
    (h : Realizes p (sample p u) U) (k : Realizes p (sample p v) V) :
    Realizes p (sample p (u+v)) (U+V) := by
  refine ⟨sample_joint _,fun _ => sample_integrable _ _,?_⟩
  intro t x y
  have h₁ := h.values t x y
  have h₂ := k.values t x y
  simp only [sample_value,map_add,Pi.add_apply] at h₁ h₂ ⊢
  linear_combination h₁ + h₂

variable (p) (he : F.ε ≤ 1/10) (ha : 0 < α) (h1 : α < 1) (hd : 8 ≤ d)
    (w : Wave T p.Q Λ l) (h : Background p.Q F)

def potential : Potential F p where
  linear := LateLinearPotential.field p (linear ha h1 hd w h)
  quadratic u t x y := LateQuadraticLimit.expression F α d w
    (graph h (input u)) h.slow (frozenGraph h) x (p.clamp t) y
  shear u t x y := LateShearLimit.joinedValue (background w) h.bhat
    (backward (I := p.I) F h.slow) (backward (I := p.I) F h.ell) (backward (I := p.I) F h.tail)
    (backward (I := p.I) F (input u)) x (p.clamp t) y
  exterior u t x y := LateExteriorLimit.physical h.P h.R
    (backward (I := p.I) F (graph h (input u))) (backward (I := p.I) F h.slow) x (p.clamp t) y

theorem realizes (u : Space F p) (hρ : 0 < ρ) (ah : AnalyticAt ρ C h)
    (au : LateRadiusLimit.Analytic ρ D (input u)) (hs : SmallAt w h (input u)) :
    Realizes p (LateSpectralInput.read (residue he ha h1 hd w h (input u)))
      ((potential p ha h1 hd w h).total u) := by
  have hp (t : p.I) : 0 ≤ (clock w).val t :=
    w.data.frequency.le.trans ((clock w).property t)
  have hg := backward_small (F := F) hp hρ (ah.graph au) hs.graph
  have hb := backward_small (F := F) hp hρ ah.slow hs.slow
  have hl := LateLinearPotential.realizes p (linear ha h1 hd w h)
  have hq := LateQuadraticLimit.realizes (p := p) he ha h1 d w
    (graph h (input u)) h.slow (frozenGraph h) hρ (ah.graph au) ah.slow
    (ah.first.add ah.tail) hs.graph hs.slow hs.frozen
  have hw := LateShearRealizes.realizes p (background w) h.bhat
    (backward (I := p.I) F h.slow) (backward (I := p.I) F h.ell) (backward (I := p.I) F h.tail) (backward (I := p.I) F (input u))
  have hx := LateExteriorBounds.realizes (p := p) he h.P h.R
    (backward (I := p.I) F (graph h (input u))) (backward (I := p.I) F h.slow) (hg.trans (by norm_num))
    (hb.trans (by norm_num))
  exact add (add (add hl hq) hw) hx

theorem realizes_disc (u : Disc F p) (hr : LateSynthesis.radiusOK p ρ)
    (ah : AnalyticAt ρ C h) (hs : SmallAt w h (input u.val)) :
    Realizes p (LateSpectralInput.read (residue he ha h1 hd w h (input u.val)))
      ((potential p ha h1 hd w h).total u.val) :=
  realizes p he ha h1 hd w h u.val hr.1 ah (input_analytic u hr) hs

end Gsqg.LateSourceRealizes

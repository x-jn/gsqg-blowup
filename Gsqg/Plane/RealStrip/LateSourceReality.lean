module

public import Gsqg.Plane.RealStrip.LateSourceReality.Composition
public import Gsqg.Plane.RealStrip.LateSourceRealizes
public import Gsqg.Plane.RealStrip.LateSourceAssembly.Symmetry
public import Gsqg.Plane.RealStrip.LateQuadraticReality

@[expose] public section

/-!
# Reality of the full physical source

The correction and the slow path satisfy only the conjugate pairing.
The physical source uses all frequency components in each composition
before any restriction of the output spectrum.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ComplexConjugate Gsqg.GraphFront
namespace Gsqg.Plane.RealStrip.LateSourceReality

open Weighted (Front both)
open LateSpace (Params J)
open Correction (Space)
open Gsqg.Plane.RealStrip.LateLinearPotential (Paired)
open Mixed (mixed)

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {F : Front} {p : Params}

open LateQuadraticLimit (backward)
open Gsqg.LateSourceLimit (Background graph frozenGraph Wave SmallAt AnalyticAt backward_small)
open Gsqg.Plane.RealStrip.LateSourceLimit (input input_analytic)
open Gsqg.Plane.RealStrip.LateSourceAssembly (Symmetric)
open Gsqg.Plane.RealStrip.LateSourceRealizes (potential)
open LateSymbolLimit (background clock)
open Gsqg.Plane.RealStrip.LateSpectralLimit (Disc)

theorem input_paired (z : Space F p) : Paired (backward (I := p.I) F (input z)) := by
  have h : ∀ᵐ k ∂mixed, ∀ t : p.I, backward (I := p.I) F (input z) k t = Correction.rep z k t := by
    filter_upwards [LateQuadraticLimit.backward_ae (I := p.I) F (input z),
      (RealStrip.LateSynthesis.integrable z).coeFn_toL1] with k hb he
    intro t
    rw [hb,input,he]
    exact (Gsqg.SlowProjection.front F 1).symm_apply_apply _
  filter_upwards [h,LateSpace.ae_neg h] with k h₁ h₂
  intro s
  rw [h₂,h₁]
  exact (Correction.rep_valid z k).real s

variable {Q T Λ l α d C ρ : ℝ}

structure Laws (h : Background Q F) : Prop where
  slow : Paired (backward (I := Gsqg.EarlySpectral.Scale Q) F h.slow)
  ell : Paired (backward (I := Gsqg.EarlySpectral.Scale Q) F h.ell)
  tail : Paired (backward (I := Gsqg.EarlySpectral.Scale Q) F h.tail)
  first : Paired (backward (I := Gsqg.EarlySpectral.Scale Q) F h.first)
  P : RealPath h.P
  R : RealPath h.R

theorem Laws.total {h : Background p.Q F} (b : Laws h) (z : Space F p) :
    Paired (backward (I := p.I) F (graph h (input z))) := by
  rw [graph,map_add,map_add,map_add]
  exact Paired.add (Paired.add (Paired.add b.slow b.ell) b.tail) (input_paired z)

theorem Laws.frozen {h : Background Q F} (b : Laws h) :
    Paired (backward (I := Gsqg.EarlySpectral.Scale Q) F (frozenGraph h)) := by
  rw [frozenGraph,map_add]
  exact Paired.add b.first b.tail

theorem symmetric (he : F.ε ≤ 1/10) (ha : 0 < α) (h1 : α < 1) (hd : 8 ≤ d)
    (w : Wave T p.Q Λ l) {h : Background p.Q F}
    (b : Laws h) (u : Disc F p) (hr : Gsqg.LateSynthesis.radiusOK p ρ)
    (ah : AnalyticAt ρ C h) (hs : SmallAt w h (input u.val)) :
    Symmetric p ((potential p ha h1 hd w h).total u.val) := by
  have hp (t : p.I) : 0 ≤ (clock w).val t :=
    w.data.frequency.le.trans ((clock w).property t)
  have au := input_analytic u hr
  have hg := backward_small (F := F) hp hr.1 (ah.graph au) hs.graph
  have hb := backward_small (F := F) hp hr.1 ah.slow hs.slow
  let U := potential p ha h1 hd w h
  have Hl : Symmetric p U.linear := fun t x y =>
    RealStrip.LateLinearPotential.linear_symmetry ha h1 hd w.data.frequency le_rfl p (clock w)
      b.ell b.tail t x y
  have Hq : Symmetric p (U.quadratic u.val) := fun t x y =>
    RealStrip.LateQuadraticReality.symmetry α d w (b.total u.val) b.slow b.frozen x (p.clamp t) y
  have Hs : Symmetric p (U.shear u.val) := fun t x y =>
    shear (background w) h.bhat b.slow b.ell b.tail (input_paired u.val) x (p.clamp t) y
  have He : Symmetric p (U.exterior u.val) := fun t x y =>
    exterior he b.P b.R (b.total u.val) b.slow (hg.trans (by norm_num))
      (hb.trans (by norm_num)) x (p.clamp t) y
  exact ((Hl.add Hq).add Hs).add He

end Gsqg.Plane.RealStrip.LateSourceReality

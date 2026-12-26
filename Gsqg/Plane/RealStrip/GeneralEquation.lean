module

public import Gsqg.Plane.RealStrip.GeneralEvolution
public import Gsqg.Plane.RealStrip.GeneralExteriorActual.Evaluation
public import Gsqg.Plane.RealStrip.GeneralFrozenGraph
public import Gsqg.Plane.RealStrip.GeneralShearFamily
public import Gsqg.Plane.RealStrip.GeneralQuadratic
public import Gsqg.Plane.RealStrip.LateSourceEquation

@[expose] public section

/-!
# The source identity for every admissible ordinary strip (§5.9)

Use the actual field and the actual frame on the same datum. The
inverse physical time is taken on the full closed late interval.
The equality holds for every perturbation in the contraction ball.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Gsqg.GraphFront
namespace Gsqg.Plane.RealStrip.GeneralEquation

open Weighted (Front both)
open GeneralInputs (Params)
open Gsqg.Plane.RealStrip.GeneralClock (Clock rate)
open Gsqg.Plane.RealStrip.GeneralWaves (Waves params decomposition)
open Gsqg.Plane.RealStrip.GeneralSlowPath (Family)
open Gsqg.Plane.RealStrip.GeneralExterior (Fields potential)
open Gsqg.Plane.RealStrip.GeneralExteriorIdentity (path model)
open Gsqg.Plane.RealStrip.GeneralExteriorGraphs (current)
open Gsqg.Plane.RealStrip.GeneralForcingFamily (assigned)
open TimeChange (Change clock freq transverse)
open Gsqg.Plane.RealStrip.LateSourceLimit (input frozenGraph AnalyticAt SmallAt)
open Gsqg.LateQuadraticLimit (backward)
open Gsqg.Plane.RealStrip.LateSpectralLimit (Disc)
open Gsqg.Plane.RealStrip.LateSlowPiece (stream)
open Mixed (mixed assemble)

set_option maxRecDepth 16000
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 180000

variable {s : Params} {lo f U D V N R Z C' K : ℝ} {F : Front} {he : F.ε ≤ 1/10}
  {n₆ n₇ m : ℕ} {hf : CriticalBand.Thin s.α F} {b : Clock s lo U f}
  {Y : Datum s → LevelGraph.Point → ℝ}
  (A : GeneralScale.Data b.valid.alpha b.valid.upper hf he
    s.l f s.c₀ s.c s.C s.τ U D V N R Z C' lo s.c₁ s.CV s.CM n₆ n₇ m)
  (w : Waves F he b U D V N) (y : Family F m K b Y) (d : Fields s)
  (i : Datum s)

theorem follows : Gsqg.LateLinearPotential.Follows (params A.scale.prepared w i)
    (LateSymbolLimit.clock (w.trace i)) (w.trace i).κ := by
  intro σ
  let p := params A.scale.prepared w i
  change (w.trace i).κ (max p.a (p.clamp σ).val) = _
  rw [Gsqg.LateShearProfiles.clamped,max_eq_right σ.property.1]

theorem leading : Gsqg.LateLinearPotential.Matches (params A.scale.prepared w i)
    (backward (I := (params A.scale.prepared w i).I) F (assigned w y d i).ell) (w.z i) :=
  GeneralQuadratic.leading_coeff A.scale.prepared w i

theorem tail : Gsqg.LateFrozenPotential.Matches (params A.scale.prepared w i)
    (backward (I := (params A.scale.prepared w i).I) F (assigned w y d i).tail) w.tower :=
  GeneralQuadratic.tail_coeff A.scale.prepared w i

theorem frozen (σ : Icc (params A.scale.prepared w i).a 0) :
    ∀ᵐ k ∂mixed, frozenGraph (assigned w y d i) k ((params A.scale.prepared w i).clamp σ) =
      Gsqg.SlowProjection.front F 1 (assemble 0 (StripWaveEquation.input w.tower σ) k) :=
  (GeneralFrozenGraph.actual A.scale.prepared w y (path b (model d).smooth)
    (path b (model d)) i).mono fun _ hk => hk σ

theorem value (hd : 8 ≤ s.d) (z : Correction.Space F (params A.scale.prepared w i))
    {ρ M M' : ℝ} (hr : 0 < ρ) (hb : AnalyticAt ρ M' (assigned w y d i))
    (hz : LateRadiusLimit.Analytic ρ M (input z))
    (hm : SmallAt (w.trace i) (assigned w y d i) (input z))
    (σ : Icc (params A.scale.prepared w i).a 0)
    (hA : SourceTailPotential.Absolute w.tower σ) (x : ℝ) (u : both F) :
    ((LateSourceRealizes.potential (F := F) (params A.scale.prepared w i)
      b.valid.alpha b.valid.upper hd (w.trace i) (assigned w y d i)).total z σ x u).re =
      GeneralEvolution.actual w i (Y i) z σ x u := by
  have hc : Change (b.joining i) s.T (rate i) := (b.join i).late.rescale
  have hν := (hc.pos _ (hc.back σ.property)).ne'
  have hl : freq f s.T i.frame.g (current b i σ) = (w.trace i).κ σ := rfl
  refine LateSourceEquation.total (F := F) (u := w.tower)
    (p := params A.scale.prepared w i) (w := w.trace i) (b := assigned w y d i)
    (e := w.z i) (z := z) (s := σ) (t := current b i σ)
    (a := b.joining i) (T := s.T) (ν := rate i)
    (phys := freq f s.T i.frame.g)
    (G := fun p => decomposition w i (Y i) z p.1.1 p.1.2 p.2) (Y := Y i)
    (β := transverse i.frame)
    (Ψ := potential i) (Ψ₀ := stream s.M i.p)
    hd w.frozen A.scale.tail_bound.large
    (GeneralExteriorGraphs.late_clock (data := A.scale.prepared) w i σ) rfl hν
    (follows A w i) (leading A w y d i) (tail A w y d i)
    hl (GeneralShearFamily.background A.scale.prepared w i σ)
    (GeneralShearFamily.transverse A.scale.prepared w i σ)
    (GeneralExteriorGraphs.graph_synth (data := A.scale.prepared) w i y z σ)
    (GeneralExteriorGraphs.slow_synth (data := A.scale.prepared) w i y σ)
    hr hb hz hm hA (frozen A w y d i σ) x u ?_
    (GeneralExteriorActual.real_part (data := A.scale.prepared) d w i y z hd hr hb hz hm σ x u)
  have h := GeneralExteriorGraphs.leading_eq w i ((params A.scale.prepared w i).clamp σ)
    (le_max_left _ _) x u
  rw [Gsqg.LateShearProfiles.clamped] at h
  exact h

theorem identity (hd : 8 ≤ s.d)
    (hsmall : ∀ z : Disc F (params A.scale.prepared w i),
      SmallAt (w.trace i) (assigned w y d i) (input z.val))
    (hA : ∀ σ : Icc (params A.scale.prepared w i).a 0, SourceTailPotential.Absolute w.tower σ) :
    ∀ z : Disc F (params A.scale.prepared w i), ∀ σ x u,
      ((LateSourceRealizes.potential (F := F) (params A.scale.prepared w i)
        b.valid.alpha b.valid.upper hd (w.trace i) (assigned w y d i)).total z.val σ x u).re =
        GeneralEvolution.actual w i (Y i) z.val σ x u := by
  obtain ⟨ρ,hρ,hr,C₁,h₁⟩ := GeneralForcingFamily.analytic w y
    (path b (model d).smooth) (path b (model d))
  have hR : LateSynthesis.radiusOK (params A.scale.prepared w i) ρ :=
    ⟨hρ,fun t => hr.trans ((A.scale.prepared.radius_lower _).2 t)⟩
  intro z σ x u
  exact value A w y d i hd z.val hρ (h₁ i)
    (LateSourceLimit.input_analytic z hR) (hsmall z) σ (hA σ) x u

end Gsqg.Plane.RealStrip.GeneralEquation

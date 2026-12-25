module

public import Gsqg.LateExteriorActual
public import Gsqg.LateSourceEquation
public import Gsqg.ComparisonFrozenGraph
public import Gsqg.LateAssignedTransport
public import Gsqg.LateShearFamily
public import Gsqg.ComparisonForcingFamily

@[expose] public section

/-!
# The physical identity on the assigned clock

The selected graphs all use the same inverse rescaled clock on the
closed strip. In particular the frozen subtraction uses the first
coefficient of the tower with its sign as specified by the recursion.
-/

noncomputable section
namespace Gsqg.LateActualEquation
open Set Filter MeasureTheory
open scoped Gsqg.GraphFront
open Weighted (Front both)
open Mixed (mixed assemble)
open SlowProjection (front)
open ComparisonForcingParts (Selected Slow weighted)
open ComparisonForcingFamily (assigned)
open ComparisonSpectral (Clock WeightedSpace)
open ComparisonLateOn (Λ strip params)
open ComparisonTerminalAssembly (decomposition)
open ComparisonWaves (Waves)
open ComparisonExterior (Fields)
open ComparisonScales (depth)
open ComparisonAssembly (cutoffLength)
open LateExteriorSpectrum (Model)
open LateExteriorGraphs (current)
open LateSourceLimit (graph input frozenGraph SmallAt AnalyticAt)
open LateSourceRealizes (potential)
open LateQuadraticLimit (backward)
open StripSpace StripSource Outer FirstStretch Scales
open TimeChange (clock physical freq transverse)
open EarlyUniform (rate)

set_option maxRecDepth 16000
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 180000

variable {a : Parameters} {c C τ c₀ lo hi f U D V N γ CV Cw K : ℝ} {n m n₆ n₇ : ℕ}
  {v : Family a.enlarge (time (a.L 0))}
  {ha : 0 < a.α} {hu : a.α < 1} {hd : StripData.Conclusions a.enlarge}
  {s : Stage (a := a) v ha hu hd c C τ n}
  {I : Inputs s γ GevreyBump.ρ CV Cw} {d : Fields I}
  {P : Front} {he : P.ε ≤ 1/10} {hf : CriticalBand.Thin a.α P}
  {b : ComparisonClock.Clock s c₀ lo hi f}
  {R Z₀ C' A lo' B : ℝ}
  {r : LateParameters.Prepared ha hu hf R (L (a.L 0) n) f Z₀ C' A lo' c₀ (Λ a.α) B n₆ n₇}
variable {Y : a.enlarge.space → LevelGraph.Point → ℝ}
    {Z : a.enlarge.space → Clock (time (a.L 0))}
    {u : a.enlarge.space → WeightedSpace P m (time (a.L 0))}
    (w : Waves P he b U D V N) (hs : Slow (P := P) b Y (weighted Z u b))
    (J : Model a.enlarge.space (Icc 0 (time (a.L 0))) a.α) (i : a.enlarge.space)

theorem leading : LateLinearPotential.Matches (params r w i)
    (backward (I := (params r w i).I) P (assigned w hs J i).ell) (w.z i) :=
  LateShearFamily.leading_coeff r w i

theorem tail : LateFrozenPotential.Matches (params r w i)
    (backward (I := (params r w i).I) P (assigned w hs J i).tail) w.tower :=
  LateShearFamily.tail_coeff r w i

theorem frozen (σ : Icc (params r w i).a 0) :
    ∀ᵐ k ∂mixed, frozenGraph (assigned w hs J i) k ((params r w i).clamp σ) =
      front P 1 (assemble 0 (StripWaveEquation.input w.tower σ) k) :=
  (ComparisonFrozenGraph.actual r w hs (ComparisonForcingFamily.path w J.smooth)
    (ComparisonForcingFamily.path w J) i).mono fun _ hk => hk σ

theorem value (d : Fields I) (hy : Selected P m K I b Y Z u)
    (hd' : 8 ≤ cutoffLength a.α (a.L 0) Cw n)
    (z : LateSpace.Space P (params r w i))
    {ρ M M' : ℝ} (hr : 0 < ρ) (hb : AnalyticAt ρ M' (assigned w hs J i))
    (hz : LateRadiusLimit.Analytic ρ M (input z))
    (hm : SmallAt (strip w i) (assigned w hs J i) (input z))
    (σ : Icc (params r w i).a 0)
    (hA : SourceTailPotential.Absolute w.tower σ) (x : ℝ) (y : both P)
    (hX : let t := current b i σ
          let l := freq f (time (a.L 0)) (s.frame i).g t
          ((potential (params r w i) ha hu hd' (strip w i) (assigned w hs J i)).exterior z
            σ x y).re =
            (ComparisonExterior.potential d.u I.E i t
              (x/l,y + decomposition w i (Y i) z t x y) -
              LateSlowPiece.stream (depth (a.L 0) Cw n) (fun t => I.E.V (i,t)) t
                (x/l,y + Y i ((t,x),y))) / rate s i t) :
    ((potential (params r w i) ha hu hd' (strip w i) (assigned w hs J i)).total z σ x y).re =
      LateEvolution.actual d w i (Y i) z σ x y := by
  have hc : TimeChange.Change (b.joining i) (time (a.L 0)) (rate s i) :=
    (b.join i).late.rescale
  have hν := (hc.pos _ (hc.back σ.property)).ne'
  have hl : freq f (time (a.L 0)) (s.frame i).g (current b i σ) = (strip w i).κ σ := rfl
  refine LateSourceEquation.total
    (p := params r w i) (w := strip w i) (b := assigned w hs J i)
    (e := w.z i) (z := z) (s := σ) (t := current b i σ)
    (a := b.joining i) (T := time (a.L 0)) (ν := rate s i)
    (phys := freq f (time (a.L 0)) (s.frame i).g)
    (G := fun p => decomposition w i (Y i) z p.1.1 p.1.2 p.2) (Y := Y i)
    (β := transverse (s.frame i))
    (Ψ := ComparisonExterior.potential d.u I.E i)
    (Ψ₀ := LateSlowPiece.stream (depth (a.L 0) Cw n) (fun t => I.E.V (i,t)))
    hd' w.frozen (Real.one_le_rpow r.previous (by norm_num : (0:ℝ) ≤ 5/4)) (LateExteriorGraphs.late_clock w i σ) rfl hν
    (LateAssignedTransport.follows r w i) (leading (r := r) w hs J i) (tail (r := r) w hs J i)
    hl (LateShearFamily.background r w i σ) (LateShearFamily.transverse r w i σ)
    (LateExteriorGraphs.graph_synth w i hy hs z σ) (LateExteriorGraphs.slow_synth w i hy hs σ)
    hr hb hz hm hA (frozen w hs J i σ) x y ?_ hX
  have h := LateExteriorGraphs.leading_eq w i ((params r w i).clamp σ)
    (le_max_left _ _) x y
  rw [LateShearProfiles.clamped] at h
  exact h


open LateSpectralLimit (Disc)
open LateExteriorActual (model)
open ExteriorSmooth (bandwidth)
open ExteriorPotential (constant)

theorem identity (d : Fields I) (hy : Selected P m K I b Y Z u)
    (cut : 2 * bandwidth (constant CV) (depth (a.L 0) Cw n) (Scales.D a.α (a.L 0) n) ≤ 1)
    (hd' : 8 ≤ cutoffLength a.α (a.L 0) Cw n)
    (hsmall : ∀ z : Disc P (params r w i),
      SmallAt (strip w i) (assigned w hs (model d cut) i) (input z.val))
    (hA : ∀ σ : Icc (params r w i).a 0, SourceTailPotential.Absolute w.tower σ) :
    ∀ z : Disc P (params r w i), ∀ σ x y,
      ((potential (params r w i) ha hu hd' (strip w i)
        (assigned w hs (model d cut) i)).total z.val σ x y).re =
        LateEvolution.actual d w i (Y i) z.val σ x y := by
  let J := model d cut
  obtain ⟨ρ,hρ,hr,C₁,h₁⟩ := ComparisonForcingFamily.analytic w hy hs
    (ComparisonForcingFamily.path w J.smooth) (ComparisonForcingFamily.path w J)
  have hR : LateSynthesis.radiusOK (params r w i) ρ :=
    ⟨hρ,fun t => hr.trans ((r.radius_lower _).2 t)⟩
  intro z σ x y
  have hz := LateSourceLimit.input_analytic z hR
  exact value (r := r) w hs J i d hy hd' z.val hρ (h₁ i) hz (hsmall z) σ (hA σ) x y
    (LateExteriorActual.real_part d w i hy hs z.val cut hd' hρ (h₁ i) hz (hsmall z) σ x y)

end Gsqg.LateActualEquation

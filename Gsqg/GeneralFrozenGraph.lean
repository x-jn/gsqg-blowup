module

public import Gsqg.GeneralForcingFamily
public import Gsqg.ComparisonFrozenGraph

@[expose] public section

/-!
# Frozen input and its nonlinear potential for every admissible datum

The extended leading mode carries the sign prescribed for the frozen
tower. Addition takes place in L¹ of paths. Hence the exceptional set
in the recovered coefficient identity is independent of time.
-/

noncomputable section
namespace Gsqg.GeneralFrozenGraph
open Set MeasureTheory Filter
open scoped Gsqg.GraphFront
open Weighted (Front both)
open GeneralInputs (Params)
open GeneralClock (Clock)
open GeneralWaves (Waves params start)
open GeneralSlowPath (Family)
open GeneralForcingFamily (Paths family first first_part)
open ComparisonLateOn (Λ)
open LateSourceLimit (frozenGraph)
open LateQuadraticLimit (potential frozen)
open LateSymbolLimit (ratio)
open EarlySpectral (Scale)
open Mixed (mixed assemble)
open SlowProjection (front)
open StripWaveTail (coeff)
open SourceTailPotential (Absolute)

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000

variable {s : Params} {lo hi f U D V N R Z C' B K A lo' : ℝ}
    {F : Front} {he : F.ε ≤ 1/10} {hf : CriticalBand.Thin s.α F}
    {m n₆ n₇ : ℕ} {b : Clock s lo hi f}
    {Y : GeneralInputs.Datum s → LevelGraph.Point → ℝ}
    {ha : 0 < s.α} {hu : s.α < 1}
    (r : LateParameters.Prepared ha hu hf R s.l f Z C' A lo' s.c₀ (Λ s.α) B n₆ n₇)
    (w : Waves F he b U D V N) (y : Family F m K b Y)
    (V₀ V₁ : Paths s) (x : GeneralInputs.Datum s)

theorem first_at :
    ∀ᵐ k ∂mixed, ∀ t : Scale s.Q, (family w y V₀ V₁ x).first k t =
      front F 1 (WaveVarying.modes (LateQuadraticFrozen.first w.g)
        (max (start b x) (t:ℝ)) k) := by
  have heq : (family w y V₀ V₁ x).first =ᵐ[mixed] first w x :=
    ((first_part w).integrable x).coeFn_toL1
  filter_upwards [heq] with k hk
  intro t
  rw [hk]
  rfl

theorem tail_at :
    ∀ᵐ k ∂mixed, ∀ t : Scale s.Q, (family w y V₀ V₁ x).tail k t =
      front F 1 (StripWaveAssembly.mode s.L f (coeff w.tower)
        (max (start b x) (t:ℝ)) k) := by
  have heq : (family w y V₀ V₁ x).tail =ᵐ[mixed] w.tail x :=
    (w.tail_part.integrable x).coeFn_toL1
  filter_upwards [heq] with k hk
  intro t
  rw [hk,max_comm]
  rfl

theorem extended :
    ∀ᵐ k ∂mixed, ∀ t : Scale s.Q, frozenGraph (family w y V₀ V₁ x) k t =
      front F 1 (assemble 0 (StripWaveEquation.input w.tower (max (start b x) (t:ℝ))) k) :=
  LateQuadraticFrozen.on_path w.frozen (fun t : Scale s.Q => max (start b x) t.val)
    (first_at w y V₀ V₁ x) (tail_at w y V₀ V₁ x)

theorem actual :
    ∀ᵐ k ∂mixed, ∀ t : Icc (params r w x).a 0,
      frozenGraph (family w y V₀ V₁ x) k ((params r w x).clamp t) =
      front F 1 (assemble 0 (StripWaveEquation.input w.tower t) k) := by
  filter_upwards [extended w y V₀ V₁ x] with k hk
  intro t
  have h : start b x ≤ (t:ℝ) := t.property.1
  have ht : (((params r w x).clamp t) : ℝ) = t := LateQuadraticFrozen.clamped t
  refine (hk ((params r w x).clamp t)).trans ?_
  exact congrArg (fun u : ℝ => front F 1 (assemble 0 (StripWaveEquation.input w.tower u) k))
    ((congrArg (max (start b x)) ht).trans (max_eq_right h))

theorem frozen_eq (t : Icc (params r w x).a 0) (habs : Absolute w.tower t)
    (a₀ : ℝ) (v : both F) :
    (ratio (w.trace x) ((params r w x).clamp t) : ℂ) *
      potential F s.α (fun _ => 1) (frozen (params r w x).Q f)
        (frozenGraph (family w y V₀ V₁ x)) a₀ ((params r w x).clamp t) v =
      SourceCouplingPaid.frozen (params r w x) (w.trace x).κ w.tower t a₀ v :=
  LateQuadraticFrozen.frozen_eq (P := params r w x) (t := t) w.frozen habs (w.trace x) rfl
    ((actual r w y V₀ V₁ x).mono fun _ hk => hk t) a₀ v

end Gsqg.GeneralFrozenGraph

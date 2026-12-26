module

public import Gsqg.Plane.RealStrip.LateEvolution.Field
public import Gsqg.Plane.RealStrip.LateClockAssembly
public import Gsqg.Plane.RealStrip.LateSlowPieceBase
public import Gsqg.Plane.RealStrip.LateLeadingPiece
public import Gsqg.Plane.RealStrip.LateTailPiece

@[expose] public section

/-!
# Evolution of the four-term graph in physical time

The derivative is taken only after cancellation of the scalar
singularity. The finite-cutoff linear response of the correction then
combines with the regular source and the two wave potentials. The
inverse clock factor belongs to the full difference of brackets.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Gsqg.GraphFront
namespace Gsqg.Plane.RealStrip.LateEvolution

open Weighted (Front both)
open LevelGraph (bands bracket)
open LevelVelocity (Gd)
open Gsqg.Plane.RealStrip.LateClock (Piece curve velocity)
open Gsqg.Plane.RealStrip.LateTime (ordinate)
open Gsqg.LateSourceScale (Realizes)
open Gsqg.LateSourceAggregate (Source)
open Gsqg.Plane.RealStrip.LateSourceParts (discrepancy)
open LateSpace (Params)
open Correction (Space)
open Gsqg.Plane.RealStrip.LateCorrectionDerivative (linear)
open TimeChange (Change clock)

set_option maxRecDepth 14000
set_option maxHeartbeats 750000

variable {F : Front} {p : Params} {α d a T δ Λ f : ℝ} {lam B ν phys β : ℝ → ℝ}
    {ha : 0 < α} {h1 : α < 1} {hf : CriticalBand.Thin α F}
    {sl : EvolutionPhysical.Slab p.a p.T p.Q Λ f lam B}
    {Ψ Ψ₀ : ℝ → Point → ℝ} {Y L W V H : LevelGraph.Point → ℝ}
    {z : Space F p} {N g : Source F} {U : Gsqg.LateSourceScale.Field F p}

theorem assemble (he : F.ε ≤ 1/10) (hd : 8 ≤ d)
    (hτ : a < T) (c : Change a T ν)
    (hs : p.a = clock T ν a) (hl : ∀ t ∈ Icc a T, phys t = lam (clock T ν t))
    (hY : Piece F a T phys Y (LateSlowPiece.force F α d phys ν β Y Ψ₀) (1/128))
    (hL : Piece F a T phys L (wave ν (fun t => lam (clock T ν t)) V) (1/128))
    (hW : Piece F a T phys W (wave ν phys H) (1/128))
    (hZ : Piece F a T phys (curve z T ν) (velocity ha h1 lam B z N T ν) (1/128))
    (hψ : ∀ t ∈ Icc a T, LateSlowPiece.Regular (Ψ₀ t))
    (hV : ∀ t ∈ Icc a T, ∀ x, ∀ y ∈ bands F.ε,
      DifferentiableAt ℝ (fun u => V ((t,u),y)) x)
    (hH : ∀ t ∈ Icc a T, ∀ x, ∀ y ∈ bands F.ε,
      DifferentiableAt ℝ (fun u => H ((t,u),y)) x)
    (h : LateTime.Data ha h1 hf sl δ z N)
    (hu : Realizes p g U) (eq : N = discrepancy ha h1 hd lam z + g)
    (e : ∀ s x y, (U s x y).re = field α d a T lam B ν phys β Ψ Ψ₀
      (Y+L+W+curve z T ν) Y V H z s x y) :
    ComparisonProfiles.Late F T a α d phys ν β Ψ (Y+L+W+curve z T ν) := by
  refine LateClock.assemble hY hL hW hZ ?_
  intro t ht x y hy
  have hs' : clock T ν t ∈ Icc p.a 0 := by
    rw [hs]
    exact LateTailPiece.on_clock c ht
  let s : Icc p.a 0 := ⟨clock T ν t,hs'⟩
  let y' : both F := ⟨y,(LevelVelocity.both_eq F).ge hy⟩
  have hl' : phys t = lam s := hl t ht
  have hp : phys t ≠ 0 := hl'.trans_ne (LateTime.positive sl hs').ne'
  have h₀ := LateSlowPiece.bracket_differentiable hY he (by norm_num) hτ
    ha h1 (by linarith only [hd] : 0 < d) ht hp hy x (ν t) (β t) (hψ t ht).diff
  have h₁ := LateCorrectionDerivative.derivative he hd h hu eq s x y'
  rw [← hl'] at h₁
  have h₂ := balance hp (c.pos t ht).ne' h₀ (hV t ht x y hy) (hH t ht x y hy)
    (A := fun u => (linear α d lam z s u y').re)
    (R := fun u => B s * y * ordinate z s u y)
    (E := fun u => (U s u y').re) (G := bracket (Gd GevreyBump.ρ α d)
      (Weighted.p F) phys (Y+L+W+curve z T ν) (ν t) (β t) (Ψ t) t y)
    h₁ (fun u => by
      have h' := e s u y'
      dsimp only [field,s] at h'
      rw [c.left ht] at h'
      exact h')
  dsimp only [wave,LateSlowPiece.force]
  rw [← hl t ht]
  exact h₂

end Gsqg.Plane.RealStrip.LateEvolution

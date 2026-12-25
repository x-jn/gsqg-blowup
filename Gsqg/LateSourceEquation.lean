module

public import Gsqg.LateWaveEquation
public import Gsqg.LateSourceRealizes
public import Gsqg.LateExteriorGraphs

@[expose] public section

/-!
# Cancellation of the four regular sources in physical space (§5.9)

The linear potential is computed at the current pair of wave modes.
The nonlinear subtraction uses the frozen first mode and the same
tail, and its clock factor is identical to that of the frozen symbol.
All identities are for the unprojected potentials.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Gsqg.GraphFront ENNReal
namespace Gsqg.LateSourceEquation

open Weighted (Front both)
open VerticalJet (Jet domain)
open GraphIncrement (profile)
open LateSpace (Params Space J)
open LateSourceLimit (Background InputQ graph input frozenGraph Wave SmallAt AnalyticAt)
open LateQuadraticLimit (backward backward_ae)
open LateLinearPotential (Follows Matches)
open LateSourceRealizes (potential)
open LateExteriorGraphs (read read_eq)
open LateExpansion (Inverse)
open LateWaveEquation (D₁ D₂)
open SlowProjection (front)
open WaveVarying (modes ell)
open StripWaveAssembly (mode)
open StripWaveTail (coeff)
open StripWave (mu)
open WaveAssembly (seed)
open SourceTailInitial (output frozen)
open TimeChange (clock physical)
open StarProduct (synth)
open Mixed (mixed assemble)

set_option maxRecDepth 16000
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 180000

variable {F : Front} {p : Params} {α d L f N K D Λ S T a : ℝ}
  {ha : 0 < α} {h1 : α < 1} {he : F.ε ≤ 1/10} {hl : 0 ≤ f}
  {g : WaveCone.Frozen F ha h1 f (mu L) K D (WaveAssembly.pair F ha h1 f)}
  {u : WaveHigh.Series F he ha h1 f (mu L) hl (seed g 0)}
  {ν phys β : ℝ → ℝ} {Y G : LevelGraph.Point → ℝ}
  {w : Wave S p.Q Λ f} {b : Background p.Q F} {z : Space F p}
  {e : ℝ → J F} {s : Icc p.a 0} {t : ℝ}
  {Ψ Ψ₀ : ℝ → Point → ℝ}

theorem read_inverse {V : InputQ p.Q F}
    (hv : Inverse F t G (fun k => V k (p.clamp s))) (x : ℝ) (y : both F) :
    read F x (p.clamp s) y V = (G ((t,x),y) : ℂ) := by
  rw [read_eq]
  exact hv x y (LateExteriorGraphs.in_domain y)

theorem shear (ha : 0 < α) (h1 : α < 1) (hd : 8 ≤ d)
    (hB : LateSymbolLimit.background w (p.clamp s) = w.B s)
    (hb : b.bhat (p.clamp s) = β t / ν t)
    (hG : Inverse F t G (fun k => graph b (input z) k (p.clamp s)))
    (hY : Inverse F t Y (fun k => b.slow k (p.clamp s)))
    (x : ℝ) (y : both F)
    (hE : read F x (p.clamp s) y b.ell = ((ell e s x y).re : ℂ)) :
    ((potential p ha h1 hd w b).shear z s x y).re =
      w.B s * y * ((ell e s x y).re + LateTime.ordinate z s x y) -
        (β t / ν t)/2 * ((y + G ((t,x),y))^2 - (y + Y ((t,x),y))^2) := by
  have hc : read F x (p.clamp s) y (input z) = (LateTime.ordinate z s x y : ℂ) :=
    LateExteriorGraphs.correction z x s y
  have hg := read_inverse (p := p) (s := s) (V := graph b (input z)) hG x y
  have hy := read_inverse (p := p) (s := s) (V := b.slow) hY x y
  have hu : backward (I := p.I) F b.slow + backward (I := p.I) F b.ell + backward (I := p.I) F b.tail +
      backward (I := p.I) F (input z) = backward (I := p.I) F (graph b (input z)) := by
    simp only [graph,map_add]
  simp only [LateExteriorGraphs.read,ContinuousLinearMap.comp_apply] at hc hg hy hE
  simp only [potential,LateShearLimit.joinedValue,hB,hb,hE,hc,hu,hg,hy]
  norm_cast

theorem total (hd : 8 ≤ d) (h : StripWaveAssembly.Frozen u N)
    (hL : 1 ≤ L) (hc : clock T ν t = s)
    (hp' : physical a T ν s = t) (hν : ν t ≠ 0)
    (hκ : Follows p (LateSymbolLimit.clock w) w.κ)
    (he' : Matches p (backward (I := p.I) F b.ell) e)
    (ht' : LateFrozenPotential.Matches p (backward (I := p.I) F b.tail) u)
    (hp : phys t = w.κ s)
    (hB : LateSymbolLimit.background w (p.clamp s) = w.B s)
    (hβ : b.bhat (p.clamp s) = β t / ν t)
    (hG : Inverse F t G (fun k => graph b (input z) k (p.clamp s)))
    (hY : Inverse F t Y (fun k => b.slow k (p.clamp s)))
    {r C M : ℝ} (hr : 0 < r) (hb : AnalyticAt r C b)
    (hz : LateRadiusLimit.Analytic r M (input z))
    (hs : SmallAt w b (input z)) (hA : SourceTailPotential.Absolute u s)
    (hv : ∀ᵐ k ∂mixed, frozenGraph b k (p.clamp s) =
      front F 1 (assemble 0 (StripWaveEquation.input u s) k)) (x : ℝ) (y : both F)
    (hE : read F x (p.clamp s) y b.ell = ((ell e s x y).re : ℂ))
    (hX : ((potential p ha h1 hd w b).exterior z s x y).re =
      (Ψ t (x / phys t, y + G ((t,x),y)) -
        Ψ₀ t (x / phys t, y + Y ((t,x),y))) / ν t) :
    ((potential p ha h1 hd w b).total z s x y).re =
      LateEvolution.field α d a T w.κ w.B ν phys β Ψ Ψ₀ G Y
        (LateLeadingPiece.potential e α w.κ w.B T ν)
        (LateTailPiece.potential u T ν phys) z s x y := by
  have hh := LateFrozenPotential.potential_re h hL w.data.frequency s.property.2 hA hc hp x y
  rw [Complex.add_re] at hh
  exact LateExpansion.combine (α := α) (d := d) (a := a) (T := T)
    (lam := w.κ) (B := w.B) (ν := ν) (phys := phys) (β := β)
    (Ψ := Ψ) (Ψ₀ := Ψ₀) (G := G) (Y := Y) (z := z)
    (V := LateLeadingPiece.potential e α w.κ w.B T ν)
    (H := LateTailPiece.potential u T ν phys)
    (s := s) (x := x) (y := y)
    (D₁ := D₁ F α d w.κ e s x y) (D₂ := D₂ F α d L f w.κ (coeff u) s x y)
    (F₁ := (f/w.κ s) • output (frozen u s) x y)
    (F₂ := (f/w.κ s) • output (assemble 0 (StripWaveEquation.nonlinear u s)) x y)
    (e := (ell e s x y).re)
    hp' hν (LateWaveEquation.linear (E₀ := b.ell) (H₀ := b.tail) hd h hL hc hκ he' ht' x y) hh
    (LateWaveEquation.quadratic (E₀ := b.ell) (H₀ := b.tail) (A₀ := frozenGraph b)
      (Y₀ := b.slow) (z := z) hd h hL hc hκ he' ht' hp hG hY hr hb.slow (hb.graph hz)
      hs.slow hs.graph hA hv x y)
    (shear (b := b) (w := w) (ν := ν) (β := β) (s := s) (e := e) ha h1 hd hB hβ hG hY x y hE) hX

end Gsqg.LateSourceEquation

module

public import Gsqg.LateSlowPiece
public import Gsqg.LateLeadingPiece
public import Gsqg.LateTailPiece
public import Gsqg.LateCorrectionDerivative
public import Gsqg.ComparisonLateOn
public import Gsqg.LateSpectralLimit
public import Gsqg.LateSourcePhysical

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
namespace Gsqg.LateEvolution

open Weighted (Front both)
open LevelGraph (bands bracket)
open LevelVelocity (Gd)
open LateClock (Piece curve velocity)
open LateTime (ordinate dGraph)
open LateSourceScale (Realizes)
open LateSourceAggregate (Source)
open LateSourceParts (discrepancy)
open LateSpace (Params Space)
open LateCorrectionDerivative (linear)
open TimeChange (Change clock physical)
open VerticalJet (domain)

set_option maxRecDepth 14000
set_option maxHeartbeats 750000

theorem balance {a v c x : ℝ} {G H L W A R E : ℝ → ℝ}
    (ha : a ≠ 0) (hv : v ≠ 0)
    (hH : DifferentiableAt ℝ H x) (hL : DifferentiableAt ℝ L x)
    (hW : DifferentiableAt ℝ W x)
    (hd : HasDerivAt (fun u => A u - R u + E u) (a⁻¹*c) x)
    (he : ∀ u, E u = (G u - H u)/v - L u - W u - A u + R u) :
    a * deriv H x + v * a * deriv L x + v * a * deriv W x + v * c =
      a * deriv G x := by
  have h := hH.hasDerivAt.add (((hL.hasDerivAt.add hW.hasDerivAt).add hd).const_mul v)
  have hg : HasDerivAt G (deriv H x + v * (deriv L x + deriv W x + a⁻¹*c)) x := by
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
    simp only [Pi.add_apply]
    rw [he]
    field_simp
    ring
  rw [hg.deriv]
  field_simp
  ring

section Chain

variable {F : Front} {p : Params} {α d a T δ Λ f : ℝ} {lam B ν phys β : ℝ → ℝ}
    {ha : 0 < α} {h1 : α < 1} {hf : CriticalBand.Thin α F}
    {sl : EvolutionPhysical.Slab p.a p.T p.Q Λ f lam B}
    {Ψ Ψ₀ : ℝ → Point → ℝ} {Y L W V H : LevelGraph.Point → ℝ}
    {z : Space F p} {N g : Source F} {U : LateSourceScale.Field F p}

/-- The physical remainder after subtracting the slow potential,
the two wave potentials and the finite-cutoff response. -/
def field (α d a T : ℝ) (lam B ν phys β : ℝ → ℝ) (Ψ Ψ₀ : ℝ → Point → ℝ)
    (G Y V H : LevelGraph.Point → ℝ) (z : Space F p)
    (s : Icc p.a 0) (x : ℝ) (y : both F) :=
  let t := physical a T ν s
  (bracket (Gd GevreyBump.ρ α d) (Weighted.p F) phys G (ν t) (β t) (Ψ t) t y x -
    bracket (Gd GevreyBump.ρ α d) (Weighted.p F) phys Y (ν t) (β t) (Ψ₀ t) t y x) / ν t -
    V ((t,x),y) - H ((t,x),y) - (linear α d lam z s x y).re +
      B s * y * ordinate z s x y

def wave (ν phys : ℝ → ℝ) (V : LevelGraph.Point → ℝ) (u : LevelGraph.Point) :=
  ν u.1.1 * phys u.1.1 * deriv (fun x => V ((u.1.1,x),u.2)) u.1.2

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

end Chain

section Assigned
open StripSpace StripSource Outer FirstStretch Scales
open ComparisonScales (depth)
open ComparisonExterior (Fields)
open ComparisonAssembly (cutoffLength)
open ComparisonWaves (Waves)
open ComparisonTerminalAssembly (decomposition)
open ComparisonLateOn (Λ strip params)
open EarlyUniform (rate)
open TimeChange (freq transverse)
open StripTimes (q nextScale epsilon)
open LateSlowPiece (stream)

variable {a : Parameters} {c C τ c₀ lo hi f U D V N γ CV Cw K : ℝ} {n m n₆ n₇ : ℕ}
  {v : Family a.enlarge (time (a.L 0))}
  {ha : 0 < a.α} {hu : a.α < 1} {hd : StripData.Conclusions a.enlarge}
  {s : Stage (a := a) v ha hu hd c C τ n}
  {I : Inputs s γ GevreyBump.ρ CV Cw} {d : Fields I}
  {P : Front} {he : P.ε ≤ 1/10} {hf : CriticalBand.Thin a.α P}
  {b : ComparisonClock.Clock s c₀ lo hi f}
  {w : Waves P he b U D V N}
  {R Z₀ C' A lo' B : ℝ}
  {r : LateParameters.Prepared ha hu hf R (L (a.L 0) n) f Z₀ C' A lo' c₀ (Λ a.α) B n₆ n₇}

def actual {p : Params} (d : Fields I) (w : Waves P he b U D V N)
    (i : a.enlarge.space) (Y : LevelGraph.Point → ℝ) (z : Space P p) :=
  let T := time (a.L 0)
  let ν := rate s i
  let phys := freq f T (s.frame i).g
  let j := strip w i
  field a.α (cutoffLength a.α (a.L 0) Cw n) (b.joining i) T j.κ j.B ν phys
    (transverse (s.frame i)) (ComparisonExterior.potential d.u I.E i)
    (stream (depth (a.L 0) Cw n) (fun t => I.E.V (i,t)))
    (fun p => decomposition w i Y z p.1.1 p.1.2 p.2) Y
    (LateLeadingPiece.potential (w.z i) a.α j.κ j.B T ν)
    (LateTailPiece.potential w.tower T ν phys) z

variable {Y : LevelGraph.Point → ℝ} {source g : Source P}

theorem assigned (d : Fields I) (w : Waves P he b U D V N) (i : a.enlarge.space)
    {z : Space P (params r w i)} {E : LateSourceScale.Field P (params r w i)}
    (hd' : 8 ≤ cutoffLength a.α (a.L 0) Cw n)
    (hY : ComparisonSlow.Selection P m K I b i Y)
    (hs : epsilon (L (a.L 0) n) ^ 3 ≤ 1/128)
    (hl : LateLeadingPiece.Small (L (a.L 0) n) c₀ (Λ a.α) D U V)
    (hr : LateTailPiece.Ready ha hu P (L (a.L 0) n) f)
    (ht : LateTailPiece.Small (L (a.L 0) n) c₀ hi (Λ a.α) N)
    (hc : LateClock.Small (L (a.L 0) n) c₀ U (Λ a.α) n₆ n₇)
    (hf' : f ≤ U)
    (hz : ‖z‖ ≤ LateContraction.ball (q (L (a.L 0) n)))
    (h : LateTime.Data ha hu hf (strip w i).data
      (StripLinearLow.tiny (nextScale (L (a.L 0) n))) z source)
    (hg : Realizes (params r w i) g E)
    (eq : source = discrepancy ha hu hd' (strip w i).κ z + g)
    (e : ∀ t x y, (E t x y).re = actual d w i Y z t x y) :
    ComparisonProfiles.Late P (time (a.L 0)) (b.joining i) a.α
      (cutoffLength a.α (a.L 0) Cw n) (freq f (time (a.L 0)) (s.frame i).g)
      (rate s i) (transverse (s.frame i)) (ComparisonExterior.potential d.u I.E i)
      (fun p => decomposition w i Y z p.1.1 p.1.2 p.2) := by
  let T := time (a.L 0)
  let ν := rate s i
  let phys := freq f T (s.frame i).g
  let j := strip w i
  have ch : Change (b.joining i) T ν := (b.join i).late.rescale
  have hp : ∀ t ∈ Icc (b.joining i) T, phys t = j.κ (clock T ν t) :=
    fun _ hm => congrArg phys (ch.left hm).symm
  have hZ := LateClock.piece r j hc hf' ch (b.join i).continuous rfl hp hz h
  refine assemble (V := LateLeadingPiece.potential (w.z i) a.α j.κ j.B T ν)
    (H := LateTailPiece.potential w.tower T ν phys)
    (Ψ₀ := stream (depth (a.L 0) Cw n) (fun t => I.E.V (i,t)))
    he hd' (b.join i).stop ch rfl hp (LateSlowPiece.assigned hY hs)
    (LateLeadingPiece.assigned w i hl) (LateTailPiece.assigned w i hr ht)
    hZ ?_ ?_ ?_ h hg eq e
  · exact fun _ hm => LateSlowPiece.projected d i ⟨(b.join i).start.le.trans hm.1,hm.2⟩
  · exact fun t _ x y _ =>
      LateLeadingPiece.potential_diff (w.z i) a.α j.κ j.B T ν t x y
  · exact fun _ hm x _ hy => LateTailPiece.potential_diff w.frozen ch phys hm x hy

end Assigned
end Gsqg.LateEvolution

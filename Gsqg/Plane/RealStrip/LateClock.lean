module

public import Gsqg.LateClock
public import Gsqg.Plane.RealStrip.LateTime

@[expose] public section

/-!
# Summing real graphs on the physical clock

Only the Fourier representation, its first moment, and the time
derivative enter the sum. The independent leading mode and tail can
therefore retain their separate symmetry proofs.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Gsqg.GraphFront ENNReal Topology
namespace Gsqg.Plane.RealStrip.LateClock
open Weighted (Front)
open Mixed (mixed)
open LevelGraph (bands shape)
open TimeChange (Change clock)
open LateSpace (Params J)
open Correction (Space)
export Gsqg.LateClock (mass_add profile_add maps smooth_clock pull spectral_scale
  Small uniform physical)
open VerticalJet (Jet domain)
open Gsqg.Plane.RealStrip.LateTime (ordinate Data dGraph spectralCost)
open Gsqg.Plane.RealStrip.LateSynthesis (radiusOK row)
open EvolutionPhysical (Slab)
open StarProduct (synth)
open GraphIncrement (profile)
open AnalyticGraph (mass IsGraph)

set_option maxRecDepth 12000
set_option maxHeartbeats 500000

variable {F : Front} {p : Params} {τ T δ α Λ f : ℝ} {ν phys lam B : ℝ → ℝ}
    {ha : 0 < α} {h1 : α < 1} {hf : CriticalBand.Thin α F}
    {sl : Slab p.a p.T p.Q Λ f lam B}
    {z : Space F p} {N : ℝ → ℝ → J F}

/-- A time-dependent summand with its spectrum and time derivative. -/
structure Piece (F : Front) (τ T : ℝ) (phys : ℝ → ℝ)
    (Z V : LevelGraph.Point → ℝ) (K : ℝ) : Prop where
  pos : 0 ≤ K
  smooth : ContDiffOn ℝ 1 Z (shape (Icc τ T) (bands F.ε))
  spectrum : ∃ u : ℝ → ℝ → Jet (domain F.ε) 1,
    (∀ t ∈ Icc τ T, AEStronglyMeasurable (u t) mixed) ∧
    (∀ t ∈ Icc τ T, mass mixed 1 0 (phys t) (u t) ≤ ENNReal.ofReal K) ∧
    ∀ t ∈ Icc τ T, ∀ x, ∀ y ∈ bands F.ε,
      profile (synth mixed (u t) x) y = (Z ((t,x),y) : ℂ)
  derivative : ∀ t ∈ Icc τ T, ∀ x, ∀ y ∈ bands F.ε,
    HasDerivWithinAt (fun s => Z ((s,x),y)) (V ((t,x),y)) (Icc τ T) t

section Sum

variable {Z V Z' V' : LevelGraph.Point → ℝ} {K K' : ℝ}

/-- Retain the spectrum and evolution of either already constructed symmetric wave. -/
theorem Piece.of_odd (g : Gsqg.LateClock.Piece F τ T phys Z V K) :
    Piece F τ T phys Z V K :=
  ⟨g.pos, g.smooth, g.spectrum, g.derivative⟩

theorem Piece.add (g : Piece F τ T phys Z V K) (j : Piece F τ T phys Z' V' K') :
    Piece F τ T phys (Z+Z') (V+V') (K+K') := by
  refine ⟨add_nonneg g.pos j.pos,g.smooth.add j.smooth,?_,
    fun t ht x y hy => (g.derivative t ht x y hy).add (j.derivative t ht x y hy)⟩
  obtain ⟨u,hm,hu,he⟩ := g.spectrum
  obtain ⟨v,hn,hv,hf'⟩ := j.spectrum
  refine ⟨fun t => u t + v t,fun t ht => (hm t ht).add (hn t ht),?_,?_⟩
  · intro t ht
    rw [ENNReal.ofReal_add g.pos j.pos]
    exact (mass_add (hm _ ht) _).trans (add_le_add (hu _ ht) (hv _ ht))
  intro t ht x y hy
  have h₀ : IsGraph mixed 1 0 (phys t) (u t) :=
    ⟨hm t ht,(hu t ht).trans_lt ENNReal.ofReal_lt_top⟩
  have h₁ : IsGraph mixed 1 0 (phys t) (v t) :=
    ⟨hn t ht,(hv t ht).trans_lt ENNReal.ofReal_lt_top⟩
  rw [profile_add (h₀.integrable le_rfl) (h₁.integrable le_rfl) x hy,
    he t ht x y hy,hf' t ht x y hy,Pi.add_apply,Complex.ofReal_add]

end Sum

section Clock

def curve (z : Space F p) (T : ℝ) (ν : ℝ → ℝ) (u : LevelGraph.Point) :=
  ordinate z (clock T ν u.1.1) u.1.2 u.2

def velocity (ha : 0 < α) (h1 : α < 1) (lam B : ℝ → ℝ)
    (z : Space F p) (N : ℝ → ℝ → J F) (T : ℝ) (ν : ℝ → ℝ) (u : LevelGraph.Point) :=
  ν u.1.1 * SlowProfile.get (domain F.ε) 1 0 u.2
    (dGraph ha h1 lam B z N (clock T ν u.1.1) u.1.2)

theorem correction (g : Data ha h1 hf sl δ z N)
    (c : Change τ T ν) (hc : ContinuousOn ν (Icc τ T))
    (he : p.a = clock T ν τ) (hl : ∀ t ∈ Icc τ T, phys t = lam (clock T ν t))
    {r : ℝ} (hr : radiusOK p r) {K : ℝ} (hK : 0 ≤ K)
    (hk : ∀ s ∈ Icc p.a 0, spectralCost p s (lam s) * ‖z‖ ≤ K) :
    Piece F τ T phys (curve z T ν) (velocity ha h1 lam B z N T ν) K := by
  have ht : τ < T := c.start.lt_of_ne fun e => by
    have h := sl.start_neg
    rw [he,e,TimeChange.clock_final] at h
    exact lt_irrefl _ h
  refine ⟨hK,pull c ht hc he (g.smooth hr),?_,?_⟩
  · refine ⟨fun t => row z (clock T ν t),fun _ _ => (LateSynthesis.row_integrable ..).1,?_,?_⟩
    · intro t hu
      have hs := maps c he hu
      have hp : 0 ≤ lam (clock T ν t) := sl.final_pos.le.trans
        (sl.anti hs (right_mem_Icc.mpr sl.start_neg.le) hs.2)
      rw [hl t hu]
      exact (LateTime.spectral z hs hp).trans (ENNReal.ofReal_le_ofReal (hk _ hs))
    intro t _ x y hy
    rw [← LevelVelocity.domain_eq] at hy
    exact Complex.ext rfl ((LateSynthesis.real_graph z _ x y hy).trans (Complex.ofReal_im _).symm)
  intro t ht' x y _
  have hd := (g.point_deriv (maps c he ht') x y).scomp t (c.derivative t ht') (maps c he)
  exact hd

end Clock

section Bounds
open StripTimes (q)
open LateContraction (ball)
open LateParameters (Prepared)
open WaveTrace (Strip)

variable {x c₀ hi R Z C A b M : ℝ} {n₆ n₇ : ℕ}

variable (P : Prepared ha h1 hf R x f Z C A b c₀ Λ M n₆ n₇)
    (w : Strip (LateParameters.T x f c₀) (q x) Λ f)

theorem admissible (h : Small x c₀ hi Λ n₆ n₇) (hu : f ≤ hi)
    {u : Space F (P.params w)} (hz : ‖u‖ ≤ ball (q x)) :
    ∀ s ∈ Icc w.start 0, spectralCost (P.params w) s (w.κ s) * ‖u‖ ≤ 1/128 := by
  intro s hs
  have hpos : 0 ≤ w.κ s := w.data.final_pos.le.trans
    (w.data.anti hs (right_mem_Icc.mpr w.data.start_neg.le) hs.2)
  exact (mul_le_mul_of_nonneg_left hz (LateTime.spectralCost_nonneg _ _ hpos)).trans
    (h rfl hu (physical P w) s hs)

theorem piece (h : Small x c₀ hi Λ n₆ n₇) (hu : f ≤ hi)
    (c : Change τ T ν) (hc : ContinuousOn ν (Icc τ T))
    (he : w.start = clock T ν τ) (hl : ∀ t ∈ Icc τ T, phys t = w.κ (clock T ν t))
    {u : Space F (P.params w)} (hz : ‖u‖ ≤ ball (q x))
    (g : Data ha h1 hf w.data δ u N) :
    Piece F τ T phys (curve u T ν) (velocity ha h1 w.κ w.B u N T ν) (1/128) :=
  correction g c hc he hl (P.radius_lower w) (by norm_num) (admissible P w h hu hz)

end Bounds

end Gsqg.Plane.RealStrip.LateClock

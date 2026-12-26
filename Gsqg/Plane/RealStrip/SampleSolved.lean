module

public import Gsqg.Plane.RealStrip.Statement
public import Gsqg.Plane.RealStrip.Sample

@[expose] public section

/-!
# Central velocity estimates for the selected real strip

The bounds here depend only on the exponent and the fixed cutoff. The
data, clock, order schedule, scale and offset are all allowed to vary.
At a fixed scale the convergence statements use the full closed time
interval, including the joining time.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip

open Set Filter Topology
open scoped ContDiff
open LevelVelocity (Kd)
open GevreyBump (ρ)
open GeneralInputs (Params)
open StripVelocityCore (central)
open Weighted (Front)
open Gsqg.Plane.RealStrip.GeneralClock (Clock)

set_option maxRecDepth 12000
set_option maxHeartbeats 700000

namespace Sample

/-- A common sequence of constants, chosen before any of the strip data. -/
def jetBound (α : ℝ) : ℕ → ℝ :=
  if h : 0 < α ∧ α < 1 then
    (bounds GevreyBump.cutoff h.1 h.2).choose
  else fun _ => 1

theorem jetBound_pos (α : ℝ) (n : ℕ) : 0 < jetBound α n := by
  by_cases h : 0 < α ∧ α < 1
  · rw [jetBound,dite_eq_left h]
    exact (bounds GevreyBump.cutoff h.1 h.2).choose_spec.1 n
  · rw [jetBound,dite_eq_right h]
    exact zero_lt_one

end Sample

variable {s : Params} {F : Front} {he : F.ε ≤ 1/10} {lo hi f : ℝ}
  {b : Clock s lo hi f} {m : ℕ} {cA CA D : ℝ} {Cn : ℕ → ℝ}
  {W : Datum s → Path} {q₀ : Datum s → Field}

namespace GeneralStrip.Solved

variable (h : GeneralStrip.Solved F he b m cA CA D Cn W q₀)
include h

theorem plateau (x : Datum s) (t : ℝ) (ht : t ∈ s.I) (z : Point) (hz : |z.2| ≤ 17/20) :
    W x t z = 1 :=
  (h.scalar x).profile.plateau t ht z (by linarith)

theorem continuous_slice (x : Datum s) (t : s.I) : Continuous (W x t) :=
  h.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))

theorem core_smooth (x : Datum s) (t : s.I) (z : Point) (hz : |z.2| ≤ 1/2) :
    ContDiffAt ℝ ∞ (Kd ρ s.α s.d (W x t)) z :=
  Sample.smooth GevreyBump.cutoff b.valid.alpha b.valid.upper s.d_pos
    (h.continuous_slice x t) (h.plateau x t t.property) hz

theorem jet_bound (x : Datum s) (t : s.I) (z : Point) (hz : |z.2| ≤ 1/2) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (Kd ρ s.α s.d (W x t)) z‖ ≤ Sample.jetBound s.α n := by
  have hα : 0 < s.α ∧ s.α < 1 := ⟨b.valid.alpha,b.valid.upper⟩
  rw [Sample.jetBound,dite_eq_left hα]
  have hp := (h.scalar x).profile
  refine (Sample.bounds GevreyBump.cutoff hα.1 hα.2).choose_spec.2
    s.d_pos (h.continuous_slice x t) ?_ (h.plateau x t t.property) ?_ z hz n
  · intro u
    have hu := hp.range t t.property u
    exact (abs_of_nonneg hu.1).trans_le hu.2
  · intro u hu
    exact hp.support t t.property u (by linarith)

theorem velocity_continuous :
    Continuous (fun p : Datum s × s.I × Point => Kd ρ s.α s.d (W p.1 p.2.1) p.2.2) :=
  Sample.path_velocity b.valid.upper s.d_pos h.continuous

theorem jets_continuous (n : ℕ) :
    Continuous (fun p : Datum s × s.I × central =>
      iteratedFDeriv ℝ n (Kd ρ s.α s.d (W p.1 p.2.1)) p.2.2) :=
  Sample.path_jets b.valid.alpha b.valid.upper s.d_pos h.continuous h.plateau n

variable {ι : Type*} {L : Filter ι} {u : ι → Datum s} {x : Datum s}

theorem scalar_locally_uniform (hu : Tendsto u L (𝓝 x)) :
    TendstoLocallyUniformly (fun i (p : s.I × Point) => W (u i) p.1 p.2)
      (fun p => W x p.1 p.2) L := by
  let G : C(Datum s × s.I × Point,ℝ) := ⟨_,h.continuous⟩
  exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp
    ((G.curry.continuous.tendsto x).comp hu)

theorem velocity_locally_uniform (hu : Tendsto u L (𝓝 x)) :
    TendstoLocallyUniformly (fun i (p : s.I × Point) => Kd ρ s.α s.d (W (u i) p.1) p.2)
      (fun p => Kd ρ s.α s.d (W x p.1) p.2) L :=
  Sample.velocity_locally_uniform b.valid.upper s.d_pos h.continuous hu

theorem jets_locally_uniform (hu : Tendsto u L (𝓝 x)) (n : ℕ) :
    TendstoLocallyUniformly (fun i (p : s.I × central) =>
      iteratedFDeriv ℝ n (Kd ρ s.α s.d (W (u i) p.1)) p.2)
      (fun p => iteratedFDeriv ℝ n (Kd ρ s.α s.d (W x p.1)) p.2) L :=
  Sample.jets_locally_uniform b.valid.alpha b.valid.upper s.d_pos h.continuous h.plateau hu n

theorem readout_uniform {a : Offset s.T s.l} {a' : ι → Offset s.T s.l}
    (hu : Tendsto u L (𝓝 x)) (ha : Tendsto a' L (𝓝 a)) :
    TendstoUniformly (fun i (t : s.I) => sampleValue s.α s.d (W (u i)) (a' i) t)
      (fun t => sampleValue s.α s.d (W x) a t) L ∧
    TendstoUniformly (fun i (t : s.I) => sampleMatrix s.α s.d (W (u i)) (a' i) t)
      (fun t => sampleMatrix s.α s.d (W x) a t) L :=
  Sample.readout_uniform h.readout hu ha

end GeneralStrip.Solved

/-- Uniform over all solutions, including all scales and time intervals. -/
theorem Sample.solved_bounds (α : ℝ) :
    ∃ B : ℕ → ℝ, (∀ n, 0 < B n) ∧
    ∀ {s : Params} {F : Front} {he : F.ε ≤ 1/10} {lo hi f : ℝ}
      {b : Clock s lo hi f} {m : ℕ} {cA CA D : ℝ} {Cn : ℕ → ℝ}
      {W : Datum s → Path} {q₀ : Datum s → Field}, s.α = α →
      GeneralStrip.Solved F he b m cA CA D Cn W q₀ →
      ∀ (x : Datum s) (t : s.I) (z : Point), |z.2| ≤ 1/2 → ∀ n : ℕ,
      ‖iteratedFDeriv ℝ n (Kd ρ s.α s.d (W x t)) z‖ ≤ B n := by
  refine ⟨Sample.jetBound α,Sample.jetBound_pos α,?_⟩
  intro s F he lo hi f b m cA CA D Cn W q₀ e h
  subst α
  exact h.jet_bound

end Gsqg.Plane.RealStrip

module

public import Gsqg.Plane.RealStrip.GeneralOutputs
public import Gsqg.Plane.RealStrip.GeneralProfiles
public import Gsqg.Plane.RealStrip.GeneralEarlySolution
public import Gsqg.Plane.RealStrip.GeneralEarlyModes

@[expose] public section

/-!
# Real strip dependence on the four input paths

Use precisely the joining time of the independent clock, both exterior
velocities obtained from the prescribed paths and the transported scalar
of (S1)–(S3). The background bound is uniform at this scale. Uniformity
of the time-dependent coefficients is needed only along a convergent
sequence together with its limit.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.GeneralOutputsAssembly

open Set Filter
open scoped Topology
open GeneralInputs (Params)
open Gsqg.Plane.RealStrip.GeneralClock (Clock)
open Gsqg.Plane.RealStrip.GeneralExterior (Fields coarse src V₀ V₁ V₀_at V₁_at V₀_restrict V₁_restrict)
open Gsqg.Plane.RealStrip.ComparisonStability (Extra)
open Gsqg.ComparisonGeneral (Constants)
open EarlyKernel (Domain)
open Gsqg.EarlyLate (joined)
open Gsqg.Plane.RealStrip.EarlyLate (Graphs)
open Gsqg.EarlySpectral (Fourier)
open Gsqg.GeneralOutputs (S5)
open Gsqg.StripVelocityEarly (matrix)

set_option maxRecDepth 16000
set_option maxHeartbeats 900000

variable {s : Params} {lo hi S f : ℝ}
  {b : Clock s lo hi f} {P : Weighted.Front} {he : P.ε ≤ 1/10}
  {k : Constants} {m : ℕ}
  {Z Y : Datum s → LevelGraph.Point → ℝ}
  {w : ∀ x, Domain (b.joining x) → ℝ}
  {U : Datum s → Fourier s.Q P.ε}

abbrev field (x : Datum s) (t : s.I) := coord (x.p t) []

theorem smoothPart_eq (b : Clock s lo hi f) (x : Datum s) :
    EarlyData.smoothPart s.M (coarse s) b.mem x =
      Gsqg.ComparisonGeneral.restrict (b.joining x) (V₀ x) :=
  (funext (V₀_restrict x (b.mem x).2)).symm

theorem roughPart_eq (b : Clock s lo hi f) (x : Datum s) :
    Gsqg.EarlyData.roughPart s.α (src s) b.mem x =
      Gsqg.ComparisonGeneral.restrict (b.joining x) (V₁ x) :=
  (funext (V₁_restrict x (b.mem x).2)).symm

/-- The late and early constructions are matched on each admissible
datum. There is no dependence requirement on these choices. -/
structure Matched (P : Weighted.Front) (he : P.ε ≤ 1/10) (k : Constants)
    (m : ℕ) (b : Clock s lo hi f) (S : ℝ)
    (Z Y : Datum s → LevelGraph.Point → ℝ)
    (w : ∀ x, Domain (b.joining x) → ℝ) : Prop where
  data : ∀ x : Datum s, GeneralEarly.Data P k m x.frame s.α s.C s.CM s.l s.Hp
    (b.joining x) S f x.b₀ (field x) x.θ (Z x) (Y x) (V₀ x) (V₁ x)
  output : ∀ x : Datum s, GeneralEarly.Output P he k m x.frame s.α s.CM s.l s.Hp s.γ
    s.w (b.joining x) f (field x) x.θ (Z x) (Y x) (V₀ x) (V₁ x) (w x)

namespace Matched

variable (h : Matched P he k m b S Z Y w)
include h

theorem solved (hx : Extra P k s.α m s.l) :
    ∃ B, EarlyData.Solved m s.l k.c B k.K s.M s.H f GevreyBump.ρ
      (fun x : Datum s => x.frame) (coarse s) (src s) b.mem w := by
  obtain ⟨B,hB⟩ := hx.background
  refine ⟨B,hx.order,hx.nonneg,k.perturbation,fun x => (h.data x).join.early,
    ?_,?_⟩
  · intro x
    dsimp only [EarlyData.state]
    rw [smoothPart_eq,roughPart_eq]
    exact (h.output x).exterior
  · intro x
    rw [smoothPart_eq,roughPart_eq]
    exact ⟨_,_,hB (h.data x).slow,(h.output x).early⟩

theorem graphs (hx : Extra P k s.α m s.l) :
    Graphs (τ := b.joining) P (fun x : Datum s => x.frame) s.M s.H f s.Q
      (coarse s) (src s) Z w (fun x => V₀ x + V₁ x) := by
  refine ⟨fun x => ⟨(b.join x).start,(b.join x).stop⟩,
    fun x => x.continuous b.valid,b.pos,s.Q_pos.le,?_,?_,?_⟩
  · intro x
    exact hx.late s.d_pos b.pos (b.join x).start (b.join x).stop
      (x.continuous b.valid) (h.data x).graph
  · intro x
    exact Gsqg.ComparisonResidual.terminal (b.join x).start (h.output x).early
  · intro x r z
    rw [Pi.add_apply,Pi.add_apply,V₀_at,V₁_at,smul_add]
    rfl

/-- At each datum's own joining time the horizontal scale is fixed.
The joining values therefore depend continuously on the data in the
uniform topology over the whole plane. -/
theorem join_continuous (hx : Extra P k s.α m s.l)
    (hc : GeneralWaves.Spectral b Z U) :
    Continuous (fun x : Datum s => UniformFun.ofFun
      (joined P (fun y : Datum s => y.frame) f Z w x (b.joining x))) := by
  rw [continuous_iff_seqContinuous]
  intro u x hu
  exact UniformFun.tendsto_iff_tendstoUniformly.mpr
    (EarlySpectral.join (h.graphs hx) hc.represents (fun y => (b.join y).boundary)
      (hc.limit u x hu))

/-- (S5) on the four real input paths, with joint scalar continuity. The
spectral hypothesis concerns only the late graph in Step 3 of §5.11. -/
theorem outputs (d : Fields s) (hx : Extra P k s.α m s.l)
    (hc : GeneralWaves.Spectral b Z U) :
    S5 s.R s.w s.T
      (fun x => Gsqg.GeneralEarly.initial s.α s.CM s.l s.w (b.joining x) (w x))
      (fun x => matrix s.α s.d (joined P (fun x : Datum s => x.frame) f Z w x)) ∧
    Continuous (fun p : Datum s × s.I × Point =>
      joined P (fun x : Datum s => x.frame) f Z w p.1 p.2.1 p.2.2) := by
  obtain ⟨B,hs⟩ := h.solved hx
  exact GeneralOutputs.of_spectral (h.graphs hx) hs d.input b.coefficients
    (fun x => (b.join x).late.rescale) hc.represents hc.limit
    (Real.exp_pos (-4*s.M)) d.valid.hw
    (fun x => (h.output x).comparison.initial)
    (fun x => (h.output x).comparison.smooth.continuousOn)
    (fun x => (h.output x).comparison.profile)

end Matched


open Gsqg.Plane.RealStrip.GeneralProfiles (Traces)
open Gsqg.GeneralProfiles (constants)
open Gsqg.ComparisonProfiles (Rates)

variable {r : Rates s.c₁ s.C lo hi} {d : Fields s}

/-- The same pair of level traces as the profile construction suffices.
There is no auxiliary datum selected for continuity. -/
theorem outputs (h : Traces P r m d b Z Y)
    (ho : ∀ x : Datum s, GeneralEarly.Output P he (constants s r m) m x.frame
      s.α s.CM s.l s.Hp s.γ s.w (b.joining x) f (field x) x.θ (Z x) (Y x)
      (V₀ x) (V₁ x) (w x))
    (hx : Extra P (constants s r m) s.α m s.l)
    (hc : GeneralWaves.Spectral b Z U) :
    S5 s.R s.w s.T
      (fun x => Gsqg.GeneralEarly.initial s.α s.CM s.l s.w (b.joining x) (w x))
      (fun x => matrix s.α s.d (joined P (fun x : Datum s => x.frame) f Z w x)) ∧
    Continuous (fun p : Datum s × s.I × Point =>
      joined P (fun x : Datum s => x.frame) f Z w p.1 p.2.1 p.2.2) :=
  Matched.outputs (S := FirstScale.duration s.c₀ f s.L) (Y := Y) (he := he) ⟨h.data,ho⟩ d hx hc


def Local (P : Weighted.Front) (he : P.ε ≤ 1/10) (k : Constants)
    (α γ CM : ℝ) (m : ℕ) (l : ℝ) : Prop :=
  GeneralEarly.Local P he k α γ CM m l ∧ Extra P k α m l

/-- Both the construction and its stability hold at the same threshold,
independently of the parent height, time horizon and initial width. -/
theorem uniform (P : Weighted.Front) (he : P.ε ≤ 1/10) (k : Constants) (n : ℕ)
    {α γ CM : ℝ} (hα : 0 < α) (h1 : α < 1) (hγ : 0 < γ) (hCM : 1 ≤ CM) :
    ∀ᶠ l : ℝ in atTop, Local P he k α γ CM (n+2) l :=
  (GeneralEarly.uniform P he k n hα h1 hγ hCM).and
    (ComparisonStability.extra P he k hα h1 (by omega : 2 ≤ n+2))

/-- Select the early witnesses once for the entire space. The estimates of
(S1)–(S3), the two outputs and the scalar use this same choice. -/
theorem select (h : Traces P r m d b Z Y)
    (hl : Local P he (constants s r m) s.α s.γ s.CM m s.l)
    (hc : GeneralWaves.Spectral b Z U) :
    ∃ w : ∀ x, Domain (b.joining x) → ℝ,
      (∀ x : Datum s, GeneralEarly.Output P he (constants s r m) m x.frame
        s.α s.CM s.l s.Hp s.γ s.w (b.joining x) f (field x) x.θ (Z x) (Y x)
        (V₀ x) (V₁ x) (w x)) ∧
      S5 s.R s.w s.T
        (fun x => Gsqg.GeneralEarly.initial s.α s.CM s.l s.w (b.joining x) (w x))
        (fun x => matrix s.α s.d (joined P (fun x : Datum s => x.frame) f Z w x)) ∧
      Continuous (fun p : Datum s × s.I × Point =>
        joined P (fun x : Datum s => x.frame) f Z w p.1 p.2.1 p.2.2) := by
  choose w ho using fun x => hl.1 d.valid.hw (h.data x)
  exact ⟨w,ho,outputs h ho hl.2 hc⟩


end Gsqg.Plane.RealStrip.GeneralOutputsAssembly

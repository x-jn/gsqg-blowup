module

public import Gsqg.GeneralOutputs
public import Gsqg.GeneralProfiles
public import Gsqg.GeneralEarlySolution
public import Gsqg.GeneralEarlyModes

@[expose] public section

/-!
# Ordinary-strip dependence on the four input paths

Use precisely the joining time of the independent clock, both exterior
velocities obtained from the prescribed paths and the transported scalar
of (S1)–(S3). The background bound is uniform at this scale. Uniformity
of the time-dependent coefficients is needed only along a convergent
sequence together with its limit.
-/

noncomputable section
namespace Gsqg.GeneralOutputsAssembly

open Set Filter
open scoped Topology
open GeneralInputs (Params)
open GeneralClock (Clock)
open GeneralExterior (Fields coarse src V₀ V₁ V₀_at V₁_at V₀_restrict V₁_restrict)
open ComparisonStability (Extra)
open ComparisonGeneral (Constants)
open EarlyKernel (Domain)
open EarlyLate (joined Graphs)
open EarlySpectral (Fourier)
open GeneralOutputs (S5)
open StripVelocityEarly (matrix)

set_option maxRecDepth 16000
set_option maxHeartbeats 900000

variable {s : Params} {lo hi S f : ℝ}
  {b : Clock s lo hi f} {P : Weighted.Front} {he : P.ε ≤ 1/10}
  {k : Constants} {m : ℕ}
  {Z Y : GeneralInputs.Datum s → LevelGraph.Point → ℝ}
  {w : ∀ x, Domain (b.joining x) → ℝ}
  {U : GeneralInputs.Datum s → Fourier s.Q P.ε}

abbrev field (x : GeneralInputs.Datum s) (t : s.I) := StripProjection.coord (x.p t) []

theorem smoothPart_eq (b : Clock s lo hi f) (x : GeneralInputs.Datum s) :
    EarlyData.smoothPart s.M (coarse s) b.mem x =
      ComparisonGeneral.restrict (b.joining x) (V₀ x) :=
  (funext (V₀_restrict x (b.mem x).2)).symm

theorem roughPart_eq (b : Clock s lo hi f) (x : GeneralInputs.Datum s) :
    EarlyData.roughPart s.α (src s) b.mem x =
      ComparisonGeneral.restrict (b.joining x) (V₁ x) :=
  (funext (V₁_restrict x (b.mem x).2)).symm

/-- The late and early constructions are matched on each admissible
datum. There is no dependence requirement on these choices. -/
structure Matched (P : Weighted.Front) (he : P.ε ≤ 1/10) (k : Constants)
    (m : ℕ) (b : Clock s lo hi f) (S : ℝ)
    (Z Y : GeneralInputs.Datum s → LevelGraph.Point → ℝ)
    (w : ∀ x, Domain (b.joining x) → ℝ) : Prop where
  data : ∀ x : GeneralInputs.Datum s, GeneralEarly.Data P k m x.frame s.α s.C s.CM s.l s.Hp
    (b.joining x) S f x.b₀ (field x) x.θ (Z x) (Y x) (V₀ x) (V₁ x)
  output : ∀ x : GeneralInputs.Datum s, GeneralEarly.Output P he k m x.frame s.α s.CM s.l s.Hp s.γ
    s.w (b.joining x) f (field x) x.θ (Z x) (Y x) (V₀ x) (V₁ x) (w x)

namespace Matched

variable (h : Matched P he k m b S Z Y w)
include h

theorem solved (hx : Extra P k s.α m s.l) :
    ∃ B, EarlyData.Solved m s.l k.c B k.K s.M s.H f GevreyBump.ρ
      (fun x : GeneralInputs.Datum s => x.frame) (coarse s) (src s) b.mem w := by
  obtain ⟨B,hB⟩ := hx.background
  refine ⟨B,hx.order,hx.nonneg,k.perturbation,fun x => (h.data x).join.early,
    ?_,?_,fun x => (h.output x).even⟩
  · intro x
    dsimp only [EarlyData.state]
    rw [smoothPart_eq,roughPart_eq]
    exact (h.output x).exterior
  · intro x
    rw [smoothPart_eq,roughPart_eq]
    exact ⟨_,_,hB (h.data x).slow,(h.output x).early⟩

theorem graphs (hx : Extra P k s.α m s.l) :
    Graphs (τ := b.joining) P (fun x : GeneralInputs.Datum s => x.frame) s.M s.H f s.Q
      (coarse s) (src s) Z w (fun x => V₀ x + V₁ x) := by
  refine ⟨fun x => ⟨(b.join x).start,(b.join x).stop⟩,
    fun x => x.continuous,b.pos,s.Q_pos.le,?_,?_,?_⟩
  · intro x
    exact hx.late s.d_pos b.pos (b.join x).start (b.join x).stop
      x.continuous (h.data x).graph
  · intro x
    exact ComparisonResidual.terminal (b.join x).start (h.output x).early
  · intro x r z
    rw [Pi.add_apply,Pi.add_apply,V₀_at,V₁_at,smul_add]
    rfl

/-- Proposition 5.1, (S5) for the original four-path input space. The
spectral hypothesis concerns only the late graph in Step 3 of §5.11. -/
theorem outputs (d : Fields s) (hx : Extra P k s.α m s.l)
    (hc : GeneralWaves.Spectral b Z U) :
    S5 s.R s.w s.T
      (fun x => GeneralEarly.initial s.α s.CM s.l s.w (b.joining x) (w x))
      (fun x => matrix s.α s.d (joined P (fun x : GeneralInputs.Datum s => x.frame) f Z w x)) := by
  obtain ⟨B,hs⟩ := h.solved hx
  exact GeneralOutputs.of_spectral (h.graphs hx) hs d.input b.coefficients
    (fun x => (b.join x).late.rescale) hc.represents hc.limit
    (Real.exp_pos (-4*s.M)) d.valid.hw
    (fun x => (h.output x).comparison.initial)
    (fun x => (h.output x).comparison.smooth.continuousOn)
    (fun x => (h.output x).comparison.profile)

end Matched


open GeneralProfiles (Traces constants)
open ComparisonProfiles (Rates)

variable {r : Rates s.c₁ s.C lo hi} {d : Fields s}

/-- The same pair of level traces as the profile construction suffices.
There is no auxiliary datum selected for continuity. -/
theorem outputs (h : Traces P r m d b Z Y)
    (ho : ∀ x : GeneralInputs.Datum s, GeneralEarly.Output P he (constants s r m) m x.frame
      s.α s.CM s.l s.Hp s.γ s.w (b.joining x) f (field x) x.θ (Z x) (Y x)
      (V₀ x) (V₁ x) (w x))
    (hx : Extra P (constants s r m) s.α m s.l)
    (hc : GeneralWaves.Spectral b Z U) :
    S5 s.R s.w s.T
      (fun x => GeneralEarly.initial s.α s.CM s.l s.w (b.joining x) (w x))
      (fun x => matrix s.α s.d (joined P (fun x : GeneralInputs.Datum s => x.frame) f Z w x)) :=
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
(S1)–(S3) and both continuous outputs refer to this same choice. -/
theorem select (h : Traces P r m d b Z Y)
    (hl : Local P he (constants s r m) s.α s.γ s.CM m s.l)
    (hc : GeneralWaves.Spectral b Z U) :
    ∃ w : ∀ x, Domain (b.joining x) → ℝ,
      (∀ x : GeneralInputs.Datum s, GeneralEarly.Output P he (constants s r m) m x.frame
        s.α s.CM s.l s.Hp s.γ s.w (b.joining x) f (field x) x.θ (Z x) (Y x)
        (V₀ x) (V₁ x) (w x)) ∧
      S5 s.R s.w s.T
        (fun x => GeneralEarly.initial s.α s.CM s.l s.w (b.joining x) (w x))
        (fun x => matrix s.α s.d (joined P (fun x : GeneralInputs.Datum s => x.frame) f Z w x)) := by
  choose w ho using fun x => hl.1 d.valid.hw (h.data x)
  exact ⟨w,ho,outputs h ho hl.2 hc⟩


end Gsqg.GeneralOutputsAssembly

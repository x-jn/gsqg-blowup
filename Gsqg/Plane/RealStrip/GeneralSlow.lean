module

public import Gsqg.Plane.RealStrip.SlowStep
public import Gsqg.Plane.RealStrip.LateSlowPiece
public import Gsqg.Plane.RealStrip.GeneralSlowZero

@[expose] public section

/-!
# The slow graph of an ordinary real strip

The exponent of M is the prescribed real number C_M, which need only
be at least one. The threshold is chosen before the duration, frame,
field and parameter space. One solution of order m+2 supplies the
physical profile, its lower jets and the entire Fourier path.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.GeneralSlow

open Set Filter Real MeasureTheory
open scoped Topology Gsqg.GraphFront
open Weighted (Front)
open MovingFrame (Mat Frame)
open TimeChange (Data Estimates freq speed transverse longitudinal)
open StripTimes (q nextScale)
open SlowFixedContinuous (Time retime)
open SlowProfile (output)

set_option maxRecDepth 14000
set_option maxHeartbeats 900000

variable {m : ℕ} {P : Front} {α T D M R CV CM c C τ l S f lo hi K : ℝ}

export Gsqg.GeneralSlow (Clock WeightedSpace Spectrum spectrum raw distance physical)

structure Witness (P : Weighted.Front) (m : ℕ) (l CM K : ℝ) (lam ν χ β : ℝ → ℝ)
    (V : Icc 0 T → Class α D CV (D/(100*M)) R) (Y : LevelGraph.Point → ℝ)
    (p : Clock T) (u : WeightedSpace P m T) : Prop where
  fixed : (retime p).c = q l ^ (-(3*CM+1)) * D
  ratio : (retime p).L = l^2
  scale : ∀ t ∈ Icc 0 T,
    (retime p).scale t = lam t ∧ (retime p).bar t = SlowStrip.running lam t
  result : SlowResult.Result (p := retime p) P (D/(100*M)) l K ν χ β V u
  graph : Y = output (p := retime p) u

theorem Witness.slow {a K : ℝ} {Y : LevelGraph.Point → ℝ} {lam ν χ β : ℝ → ℝ}
    {V : Icc 0 T → Class α D CV (D/(100*M)) R}
    {p : Clock T} {u : WeightedSpace P m T}
    (h : Witness P m l CM K lam ν χ β V Y p u) (ht : a ≤ T) :
    EarlyGraph.Slow m P l (m+2).factorial (Icc 0 T) Y lam ν χ β
      (VelocityPhysical.cutoff α GevreyBump.ρ (D/(100*M)))
      (fun z : EarlyKernel.Domain a =>
        ExteriorPotential.velocity (V (Gsqg.EarlyStability.incl ht z.1)) M z.2) := by
  rw [h.graph]
  exact ComparisonSlow.change_scale (h.result.early (Icc_subset_Icc_right ht))
    fun _ h' => (h.scale _ h').1

/-- Uniform over the frequency range and all continuous H3 paths. -/
def ExistsAt (P : Weighted.Front) (m : ℕ) (α C CV CM lo hi K l : ℝ) : Prop :=
  let Q := q l
  let D := exp (α/100 * √l)
  let M := Q^CM
  ∀ {f T P₀ c τ S : ℝ} {A : ℝ → Mat} (F : Frame T A) (b : ℝ → ℝ),
      f ∈ Icc lo hi → 0 < T → ContinuousOn A (Icc 0 T) →
      (∀ t ∈ Icc 0 T, FirstStretch.Box (A t) (C*P₀)) →
      Data T P₀ c C τ l (nextScale l) Q F b →
      Estimates T P₀ α c C τ l Q S lo hi f F b →
      ∀ V : Icc 0 T → Class α D CV (D/(100*M)) (D*Q^1000), Continuous V →
        ∃ Y p u, Witness P m l CM K (freq f T F.g)
          (speed α (Q*P₀) T F.g) (longitudinal F) (transverse F) V Y p u

/-- The continuity assertion applies on noncompact first countable spaces. -/
def Limit (P : Weighted.Front) (m : ℕ) (α C CV CM lo hi l : ℝ) :=
  let Q := q l
  let D := exp (α/100 * √l)
  let M := Q^CM
  ∀ {X : Type} [TopologicalSpace X] [FirstCountableTopology X],
    ∀ f ∈ Icc lo hi, ∀ {T P₀ c τ K : ℝ} {A : X → ℝ → MovingFrame.Mat}
    (F : ∀ x, MovingFrame.Frame T (A x)) (b : X → ℝ → ℝ)
    (V : X → Time T → Class α D CV (D/(100*M)) (D*Q^1000)),
    Continuous (fun z : X × Time T => A z.1 z.2) →
    Continuous (Function.uncurry V) →
    (∀ x, ∀ t ∈ Icc 0 T, FirstStretch.Box (A x t) (C*P₀)) →
    (∀ x, TimeChange.Data T P₀ c C τ l (nextScale l) Q (F x) (b x)) →
    ∀ (Y : X → LevelGraph.Point → ℝ) (p : X → Clock T) (u : X → WeightedSpace P m T),
      (∀ x, Witness P m l CM K (freq f T (F x).g) (speed α (Q*P₀) T (F x).g)
        (longitudinal (F x)) (transverse (F x)) (V x) (Y x) (p x) (u x)) →
      Continuous u

def Local (P : Front) (m : ℕ) (α C CV CM lo hi l : ℝ) : Prop :=
  (∃ K ≥ (0:ℝ), ExistsAt P m α C CV CM lo hi K l) ∧ Limit P m α C CV CM lo hi l

theorem uniform (P : Front) (he : P.ε ≤ 1/10) (m : ℕ)
    (hα : 0 < α) (h₁ : α < 1) (hC : 1 ≤ C) (hV : 1 ≤ CV) (hw : 1 ≤ CM)
    (hlo : 0 < lo) (hlh : lo ≤ hi) :
    ∃ K ≥ (0:ℝ), ∀ᶠ l : ℝ in atTop,
      ExistsAt P m α C CV CM lo hi K l ∧ Limit P m α C CV CM lo hi l := by
  obtain ⟨K,hK,hs⟩ := SlowResult.at_scales P he (m+2) (by omega) hα h₁ hw hC hV hlo hlh
  refine ⟨K,hK,?_⟩
  filter_upwards [hs,SlowStep.st_slow_limit P he (m+2) (by omega) hα h₁ hw hC hV hlo hlh,
    eventually_gt_atTop 0] with l h ht hl
  constructor
  · intro f T P₀ c τ S A F b hf hp hA hb hd hc V hV'
    have hQ := StripTimes.q_pos l
    obtain ⟨p,rfl,hd',hL,hscale⟩ := SlowStrip.of_clock hc hp hl
      (show 0 < q l ^ (-(3*CM+1)) * exp (α/100 * √l) by positivity)
    obtain ⟨u,hu⟩ := h f hf p hd' hL P₀ c τ S F b hA hb hd hc
      (fun t => (hscale t t.property).1) V hV'
    exact ⟨output u,⟨p,rfl⟩,u,hd',hL,hscale,hu,rfl⟩
  intro X _ _ f hf T P₀ c τ K A F b V hA hV' hb hd Y p u hw'
  exact ht f hf T P₀ c τ A F b V hA hV' hb hd p
    (fun x => (hw' x).fixed) (fun x => (hw' x).ratio)
    (fun x => (hw' x).scale) u (fun x => (hw' x).result.solution)

theorem local_bounds (P : Front) (he : P.ε ≤ 1/10) (m : ℕ)
    (hα : 0 < α) (h₁ : α < 1) (hC : 1 ≤ C) (hV : 1 ≤ CV) (hw : 1 ≤ CM)
    (hlo : 0 < lo) (hlh : lo ≤ hi) :
    ∀ᶠ l : ℝ in atTop, Local P m α C CV CM lo hi l := by
  obtain ⟨K,hK,h⟩ := uniform P he m hα h₁ hC hV hw hlo hlh
  exact h.mono fun _ hh => ⟨⟨K,hK,hh.1⟩,hh.2⟩

/-- Algebraic change of label for the existing slow graph equation.
The parameter in `Spectral` occurs only through the sum with six.
No outer width restriction is imposed on this parameter. -/
theorem Witness.spectral {Y : LevelGraph.Point → ℝ} {lam ν χ β : ℝ → ℝ}
    {V : Icc 0 T → Class α D CV (D/(100*M)) R}
    {p : Clock T} {u : WeightedSpace P m T}
    (h : Witness P m l CM K lam ν χ β V Y p u) :
    ComparisonSlow.Spectral P m l (CM-6) K lam ν χ β V Y := by
  refine ⟨retime p,rfl,u,?_,h.ratio,h.scale,h.result,h.graph⟩
  rw [sub_add_cancel]
  exact h.fixed

theorem Witness.piece {Y : LevelGraph.Point → ℝ} {lam ν χ β : ℝ → ℝ}
    {V : Icc 0 T → Class α D CV (D/(100*M)) R}
    {p : Clock T} {u : WeightedSpace P m T}
    (h : Witness P m l CM K lam ν χ β V Y p u)
    (hl : StripTimes.epsilon l ^ 3 ≤ 1/128) (hτ : 0 ≤ τ) :
    LateClock.Piece P τ T lam Y
      (LateSlowPiece.force P α (D/(100*M)) lam ν β Y (LateSlowPiece.stream M V)) (1/128) :=
  LateSlowPiece.piece h.spectral hl hτ

end Gsqg.Plane.RealStrip.GeneralSlow

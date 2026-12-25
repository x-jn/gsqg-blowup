module

public import Gsqg.ComparisonSlow
public import Gsqg.SlowSpectral

@[expose] public section

/-!
# Realizing the slow summand in the mixed spectral space

Keep the physical solution of the slow equation, with the same
frequency, frame, and input field at every point of the outer domain.
Only its duration field is identified with the common final time.
-/

noncomputable section
namespace Gsqg.ComparisonSpectral

open Set Filter Real StripSpace StripSource StripProjection FirstStretch Scales
open Outer ComparisonAssembly
open ComparisonResidual (weight)
open TimeChange (freq speed transverse longitudinal)
open StripTimes (q nextScale)
open SlowFixedContinuous (Space Time retime)
open VerticalJet (Jet domain)
open SlowProfile (output)
open EarlyUniform (Spectrum)
open scoped Topology ContDiff

set_option maxRecDepth 16000

variable {m : ℕ} {P : Weighted.Front} {α T D M R CV Cw c C τ l S f lo hi K : ℝ}

abbrev Clock (T : ℝ) := {p : SlowStrip.Scales // p.T = T}

abbrev WeightedSpace (P : Weighted.Front) (m : ℕ) (T : ℝ) :=
  Space T (Jet (domain P.ε) (m+2))

structure Witness (P : Weighted.Front) (m : ℕ) (l Cw K : ℝ) (lam ν χ β : ℝ → ℝ)
    (V : Icc 0 T → Class α D CV (D/(100*M)) R) (Y : LevelGraph.Point → ℝ)
    (p : Clock T) (u : WeightedSpace P m T) : Prop where
  fixed : (retime p).c = q l ^ (-(3*(Cw+6)+1)) * D
  ratio : (retime p).L = l^2
  scale : ∀ t ∈ Icc 0 T,
    (retime p).scale t = lam t ∧ (retime p).bar t = SlowStrip.running lam t
  result : SlowResult.Result (p := retime p) P (D/(100*M)) l K ν χ β V u
  graph : Y = output (p := retime p) u

theorem witness {Y : LevelGraph.Point → ℝ} {lam ν χ β : ℝ → ℝ}
    {V : Icc 0 T → Class α D CV (D/(100*M)) R}
    (h : ComparisonSlow.Spectral P m l Cw K lam ν χ β V Y) :
    ∃ p u, Witness P m l Cw K lam ν χ β V Y p u := by
  obtain ⟨p,rfl,u,hc,hL,hs,hr,hy⟩ := h
  exact ⟨⟨p,rfl⟩,u,hc,hL,hs,hr,hy⟩

/-- The threshold precedes the choice of the domain, the duration
and the order-dependent family of projected exterior potentials. -/
def Local (P : Weighted.Front) (m : ℕ) (α C CV Cw lo hi l : ℝ) :=
  let Q := q l
  let D := exp (α/100 * √l)
  let M := Q^(Cw+6)
  ∀ {X : Type} [TopologicalSpace X] [FirstCountableTopology X],
    ∀ f ∈ Icc lo hi, ∀ {T P₀ c τ R K : ℝ} {A : X → ℝ → MovingFrame.Mat}
    (F : ∀ x, MovingFrame.Frame T (A x)) (b : X → ℝ → ℝ)
    (V : X → Time T → Class α D CV (D/(100*M)) R),
    R = Widths.Rb α l →
    Continuous (fun z : X × Time T => A z.1 z.2) →
    Continuous (Function.uncurry V) →
    (∀ x, ∀ t ∈ Icc 0 T, FirstStretch.Box (A x t) (C*P₀)) →
    (∀ x, TimeChange.Data T P₀ c C τ l (nextScale l) Q (F x) (b x)) →
    ∀ (Y : X → LevelGraph.Point → ℝ) (p : X → Clock T) (u : X → WeightedSpace P m T),
      (∀ x, Witness P m l Cw K (freq f T (F x).g) (speed α (Q*P₀) T (F x).g)
        (longitudinal (F x)) (transverse (F x)) (V x) (Y x) (p x) (u x)) →
      Continuous u

variable {a : Parameters} {γ c₀ : ℝ} {n : ℕ}
  {v : Family a.enlarge (time (a.L 0))}
  {ha : 0 < a.α} {hu : a.α < 1} {hd : StripData.Conclusions a.enlarge}
  {s : Stage (a := a) v ha hu hd c C τ n}
  {I : Inputs s γ GevreyBump.ρ CV Cw}
  {k : ComparisonGeneral.Constants}

set_option maxHeartbeats 650000 in
/-- Pass from pointwise selection in the physical space to one mixed
Fourier summand with continuous dependence in the integrated supremum
norm. The inserted integer atoms, including the zeroth, all vanish. -/
theorem realize (p : Profiles I P k m c₀ lo hi)
    (hb : 2 ≤ a.L 0) (hlog : 8 ≤ log (a.L 0)) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1)
    (h : Local P m a.α C CV Cw lo hi (L (a.L 0) n))
    (hs : ∀ x, ComparisonSlow.Selection P m K I p.clock x (p.Y x)) :
    ∃ U : Spectrum p, SlowSpectral.Result p p.Y U := by
  let : TopologicalSpace.MetrizableSpace a.enlarge.space := a.enlarge.metrizable
  choose Z u hu' using fun x => witness (hs x)
  have hr : Widths.Rb a.α (a.L n) = Widths.Rb a.α (L (a.L 0) n) :=
    congrArg _ (congrFun I.G.scales n)
  have hc : Continuous u :=
    h p.f p.clock.frequency s.frame (ComparisonClock.reference s)
      (fun x t => I.E.V (x,t)) hr (s.p.joint v n ha hu hd) I.E.V.continuous
      (fun x t ht => EarlyStretch.box_of_norm ((s.valid x).size t ht))
      (ComparisonClock.data s hb hlog hτ hτ') p.Y Z u hu'
  have he := SlowSpectral.of_weighted p (show 1 ≤ m+2 by omega) Z
    (fun x => (hu' x).fixed) (fun x t ht => ((hu' x).scale t ht).2) hc
  rw [funext (fun x => (hu' x).graph)]
  exact ⟨_,he⟩

end Gsqg.ComparisonSpectral

module

public import Gsqg.RealizedStages
public import Gsqg.ComparisonTests

@[expose] public section

/-! The fixed-input induction for the actual sequence of assigned strips. -/
noncomputable section
namespace Gsqg.Outer

open Set Filter StripSpace StripSpace.Parameters StripSource StripMatrix StripMap
  MovingFrame FirstStretch Stretch PredictionWidths OldWidths

set_option maxRecDepth 12000

variable {a : Parameters} {γ c C f τ cA CA c₀ β lo hi CV Cw : ℝ} {ρ : ℝ → ℝ}
  {v : Family a.enlarge (time (a.L 0))}
  {ha : 0 < a.α} {hu : a.α < 1} {hd : StripData.Conclusions a.enlarge}

structure Realized {n : ℕ} (s : Stage (a := a) v ha hu hd c C τ n)
    (γ c₀ β cA CA lo hi : ℝ) (ρ : ℝ → ℝ) (CV Cw : ℝ) where
  packet : Packet s c₀ β cA CA lo hi
  geometry : AssignedExterior.Geometry (b := a.L 0) (a := a.enlarge)
    (s.p.frame v n ha hu hd (Prediction.nonnegative _)) n C γ
  exterior : ComparisonAssembly.Exterior geometry v ρ CV Cw
  W : a.enlarge.space → Path
  strip : ∀ x, ComparisonAssembly.Strip exterior x (packet.q x) (W x)
  matrix : ∀ x, ∀ t : Icc 0 (time (a.L 0)), packet.A (x,t) =
    fderiv ℝ (Kernel.convolve
      (VelocityPhysical.cutoff a.α ρ (ComparisonAssembly.cutoffLength a.α (a.L 0) Cw n))
      (W x t)) 0

variable (R : Regime a γ c C cA CA c₀ β lo hi τ)

def assemble (z : FirstStage a v γ cA CA f τ) (hf : f ∈ Icc lo hi)
    (h : ∀ n (s : Stage (a := a) v ha hu hd c C τ n), Realized s γ c₀ β cA CA lo hi ρ CV Cw) :
    Construction (a := a) v ha hu hd γ c C τ :=
  z.run R hf ha hu hd fun n s => (h n s).packet.advance R

include R in
theorem Construction.radii (d : Construction (a := a) v ha hu hd γ c C τ)
    (x : a.enlarge.space) (i : ℕ) (t : Icc 0 (time (a.L 0))) :
    (d.stage i).p.radius.val (x,t) =
      γ * physicalWidth (fun k => (d.stage k).frame x) a.δ t i := by
  cases i with
  | zero => exact d.radius x t
  | succ i =>
    apply ((d.advance i).radius x t).trans
    have hw : a.width i = Widths.w (Scales.L (a.L 0) i) :=
      congrArg Widths.w (congrFun R.scales i)
    exact congrArg (fun w => γ * ((d.stage i).frame x).δ w t) hw

set_option maxHeartbeats 1800000 in
theorem realized_comparisons {α Cρ : ℝ} (hα : 0 < α) (h1 : α < 1)
    (hc : HeatCutoff.Cutoff ρ Cρ) (heven : ∀ t, ρ (-t) = ρ t)
    (hγ : 0 < γ) (hγ' : γ ≤ 1/16) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ {CV d c C ζ Cw τ CA cA lo hi β c₀ : ℝ},
    C₀ ≤ CV → 0 < d → 1 ≤ C → 0 < ζ → 0 ≤ Cw →
    ∀ CN : ℝ, 0 < CA → 0 < τ → τ ≤ 1/2 →
      ∀ᶠ b : ℝ in atTop, ∀ {a : Parameters}, a.L 0 = b → a.α = α → a.c = ζ →
    ∀ {N lam : ℝ}, 0 < N → N ≤ b ^ CN → d ≤ lam → a.δ = lam/N →
    ∀ (R : Regime a γ c C cA CA c₀ β lo hi τ) (_ : Ready a c C)
      {v : Family a.enlarge (time (a.L 0))}
      {ha : 0 < a.α} {hu : a.α < 1} {hd : StripData.Conclusions a.enlarge}
      {f : ℝ} (z : FirstStage a v γ cA CA f τ) (hf : f ∈ Icc lo hi)
      (h : ∀ n (s : Stage (a := a) v ha hu hd c C τ n), Realized s γ c₀ β cA CA lo hi ρ CV Cw),
    (assemble R z hf h).Follows R.scale := by
  obtain ⟨K,hK,hstep⟩ := ComparisonTests.successor hα h1 hc heven hγ hγ'
  refine ⟨K,hK,?_⟩
  intro CV d c C ζ Cw τ CA cA lo hi β c₀ hv hd' hC hζ hw CN hCA hτ hτ'
  filter_upwards [hstep (c := c) hv hd' hC hζ hw CN (PredictionRate.bound_nonneg hCA.le)
    hτ.le (show τ ≤ 1 by linarith)] with b hb
  intro a eb he ec N lam hN hN' hL hδ R hr v ha hu hd f z hf h x hm n hold
  subst b
  let D := assemble R z hf h
  let p := h n (D.stage n)
  exact (hb R.log R.pos he ec R.scales hN hN' hL hδ hr hm
    (fun i => (D.stage i).p) ha hu hd (Prediction.nonnegative _)
    (fun i => (D.stage i).bounds x) (fun i => D.ratio i x) (fun _ => rfl)
    n (fun i _ => D.radii R x i) hold p.packet.A p.packet.trace
    (Packet.cut R (D.stage n)) (p.packet.U x) rfl (p.packet.restrict x)
    (fun _ => rfl) (p.packet.transition R x).2.2
    p.exterior (p.strip x) (p.matrix x)).1

end Gsqg.Outer

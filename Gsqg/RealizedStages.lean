module

public import Gsqg.FirstStage
public import Gsqg.OuterIteration
public import Gsqg.AssignedStretch
public import Gsqg.AssignedRadius

@[expose] public section

/-! Physical construction of the first stage and one successor of the
outer iteration, at a fixed exponent and a fixed family of passive scalars. -/
noncomputable section
namespace Gsqg.Outer

open Set Filter StripSpace StripSpace.Parameters StripSource StripMatrix StripMap
  MovingFrame FirstStretch Stretch PredictionWidths

variable {a : Parameters} {γ c C f τ cA CA c₀ β lo hi : ℝ}
  {v : Family a.enlarge (time (a.L 0))}
  {ha : 0 < a.α} {hu : a.α < 1} {hd : StripData.Conclusions a.enlarge}

/-- The two estimates are used with the same bounds for the matrix class. -/
structure Regime (a : Parameters) (γ c C cA CA c₀ β lo hi τ : ℝ) : Prop where
  large : 1 < a.L 0
  log : 8 ≤ Real.log (a.L 0)
  scales : a.L = Scales.L (a.L 0)
  tau : 0 < τ
  half : τ ≤ 1 / 2
  positive : 0 < γ
  small : γ ≤ 1 / 16
  delta : a.δ ≤ 1
  initial : FirstPlateau.Small a.enlarge (time (a.L 0)) γ
  bound : 0 < CA
  cap : 2 * CA ≤ a.L 0
  first : ∀ f ∈ Icc lo hi, ∀ A R : ℝ → Mat,
      FirstStretch.Data cA CA f τ (a.L 0) A R →
      Nonempty (Frame (time (a.L 0)) (A+R)) ∧
      ∀ G : Frame (time (a.L 0)) (A+R),
        LaterStretch.Member c C τ (a.L 0) 1 (Scales.p (a.L 0) 0) G (b₀ A G)
  later : ∀ n, LaterStretch.Transition a.α τ c₀ β cA CA lo hi c C (Scales.L (a.L 0) n)

variable (R : Regime a γ c C cA CA c₀ β lo hi τ)

namespace Regime
include R

theorem pos : 0 < a.L 0 := zero_lt_one.trans R.large

theorem tau_le : τ ≤ 1 := R.half.trans (by norm_num)

theorem gamma_le : γ ≤ 1 := R.small.trans (by norm_num)

theorem scale (n : ℕ) : a.L (n+1) = a.L n ^ (5/4 : ℝ) := by
  rw [congrFun R.scales (n+1),congrFun R.scales n,Scales.L_succ]

end Regime

namespace FirstStage

def assigned (s : FirstStage a v γ cA CA f τ) (hf : f ∈ Icc lo hi)
    (ha : 0 < a.α) (hu : a.α < 1) (hd : StripData.Conclusions a.enlarge) :
    Stage (a := a) v ha hu hd c C τ 0 where
  p := s.prediction R.initial R.delta R.tau R.half
  valid x := AssignedStretch.first R.first R.pos R.tau R.half hf v ha hu hd
    (Prediction.nonnegative _) x s.A s.traceless_A (cutoff R.initial R.delta)
    (s.input R.initial R.delta R.tau R.half x)

def run (s : FirstStage a v γ cA CA f τ) (hf : f ∈ Icc lo hi)
    (ha : 0 < a.α) (hu : a.α < 1) (hd : StripData.Conclusions a.enlarge)
    (step : ∀ n (r : Stage (a := a) v ha hu hd c C τ n), Advance r γ) :
    Construction (a := a) v ha hu hd γ c C τ where
  first := s.assigned R hf ha hu hd
  start x := s.W x 0
  initial := s.initial
  continuous := s.continuous
  radius _ _ := rfl
  tests := s.tests R.initial R.delta R.tau R.half ha hu hd R.large R.scale R.bound R.cap
  step := step

end FirstStage

variable {n : ℕ} (s : Stage (a := a) v ha hu hd c C τ n)

/-- These are data on the entire compact domain. No relation between
the input profiles and the proposed profiles is assumed. -/
structure Packet (s : Stage (a := a) v ha hu hd c C τ n) (c₀ β cA CA lo hi : ℝ) where
  f : ℝ
  range : f ∈ Icc lo hi
  q : a.enlarge.space → Field
  shape : ∀ x, PlaneResult a n (q x)
  continuous : ∀ z, Continuous fun x => q x z
  A : C(a.enlarge.space × Icc 0 (time (a.L 0)),Mat)
  trace : ∀ z, traceless (A z)
  U : a.enlarge.space → ℝ → Mat
  restrict : ∀ x, ∀ t : Icc 0 (time (a.L 0)), U x t = A (x,t)
  entries : ∀ x,
    let L := Scales.L (a.L 0) (n+1)
    let H := Scales.H (a.L 0) (n+1)
    let ν := TimeChange.speed a.α H (time (a.L 0)) (s.frame x).g
    AssignedStretch.Entries (time (a.L 0)) (Scales.Q (a.L 0) (n+1)) L
      (FirstScale.duration c₀ f L) β cA CA f τ ν (U x)

variable {s} (p : Packet s c₀ β cA CA lo hi)
namespace Packet

def cut (s : Stage (a := a) v ha hu hd c C τ n) : Radius a.enlarge (time (a.L 0)) :=
  AssignedRadius.radius s.p v n ha hu hd (Prediction.nonnegative _) R.scales R.positive
    R.gamma_le R.log R.pos s.bounds

def predicted : Prediction a.enlarge (time (a.L 0)) :=
  s.p.successor v n ha hu hd (Prediction.nonnegative _) (Scales.H (a.L 0) (n+1))
    p.A p.trace (cut R s)
    (PredictionWidths.start (a.L 0) τ R.log R.pos R.tau.le R.tau_le (n+1))
    (tolerance (a.L 0) (n+1)) (budget (a.L 0) (n+1))

theorem transition (x : a.enlarge.space) :
    let b := a.L 0
    let H := Scales.H b (n+1)
    let L := Scales.L b (n+1)
    let q := p.predicted R
    let G := q.frame v (n+1) ha hu hd (Prediction.nonnegative _) x
    let ν := TimeChange.speed a.α H (time b) (s.frame x).g
    let B := PredictionRate.predicted (s.frame x) ν (p.U x)
    LaterStretch.Member c C τ L H (Scales.p b (n+1)) G (b₀ (q.base x) G) ∧
      (∀ z ∈ Icc 0 (time b), (s.frame x).g z/2 ≤ G.g z) ∧
      (∀ z ∈ Scales.window b τ (n+1), ∀ w ∈ Scales.window b τ (n+1),
        ‖B z-B w‖ ≤ PredictionRate.bound CA*H^2*(L⁻¹)^78*|z-w|) :=
  AssignedStretch.step (a := a.enlarge) (n := n) (b := a.L 0) (R.later n)
    R.log R.pos R.tau.le R.tau_le p.range s.p (p.predicted R) v ha hu hd
    (Prediction.nonnegative _) x p.A p.trace (cut R s) (p.U x) rfl (p.restrict x)
    (s.valid x) (p.entries x)

def advance : Advance s γ where
  next := ⟨p.predicted R, fun x => (p.transition R x).1⟩
  profile := p.q
  shape := p.shape
  continuous := p.continuous
  ratio x := (p.transition R x).2.1
  radius _ _ := rfl

end Packet
end Gsqg.Outer

module

public import Gsqg.LaterStretch
public import Gsqg.OldWidths
public import Gsqg.FirstPlateau

@[expose] public section

noncomputable section
namespace Gsqg.Outer
open Set StripSpace StripSpace.Parameters StripSource StripMatrix StripMap
  MovingFrame FirstStretch OldWidths

variable {a : Parameters} {γ c C τ : ℝ}

structure Stage {a : Parameters} (v : Family a.enlarge (time (a.L 0)))
    (ha : 0 < a.α) (hu : a.α < 1) (hd : StripData.Conclusions a.enlarge)
    (c C τ : ℝ) (n : ℕ) where
  p : Prediction a.enlarge (time (a.L 0))
  valid : ∀ x, LaterStretch.Member c C τ (Scales.L (a.L 0) n) (Scales.H (a.L 0) n)
    (Scales.p (a.L 0) n) (p.frame v n ha hu hd (Prediction.nonnegative _) x)
    (b₀ (p.base x) (p.frame v n ha hu hd (Prediction.nonnegative _) x))

variable {v : Family a.enlarge (time (a.L 0))} {ha : 0 < a.α} {hu : a.α < 1}
  {hd : StripData.Conclusions a.enlarge} {n : ℕ}

namespace Stage
variable (s : Stage (a := a) v ha hu hd c C τ n)

def frame (x : a.enlarge.space) :=
  s.p.frame v n ha hu hd (Prediction.nonnegative _) x

theorem bounds (x : a.enlarge.space) : M1 c C (a.L 0) n (s.frame x) :=
  ⟨(s.valid x).cont, (s.valid x).size, (s.valid x).grow, (s.valid x).ratio⟩

def stretch : C(a.enlarge.space, ℝ) :=
  s.p.stretch v n ha hu hd (Prediction.nonnegative _)

theorem final (x : a.enlarge.space) :
    c * Scales.H (a.L 0) n ≤
      ‖operator (s.p.projected v n ha hu hd x) (endpoint (v.solves x))‖ := by
  have h := (s.valid x).final
  have e := s.p.coefficient_on v n ha hu hd x (endpoint (v.solves x))
  exact h.trans_eq (congrArg norm e)

end Stage

structure Advance (s : Stage (a := a) v ha hu hd c C τ n) (γ : ℝ) where
  next : Stage (a := a) v ha hu hd c C τ (n+1)
  profile : a.enlarge.space → Field
  shape : ∀ x, PlaneResult a n (profile x)
  continuous : ∀ z, Continuous fun x => profile x z
  ratio : ∀ x t, t ∈ Icc 0 (time (a.L 0)) → (s.frame x).g t / 2 ≤ (next.frame x).g t
  radius : ∀ x t, next.p.radius.val (x,t) = γ * (s.frame x).δ (a.width n) t

structure Construction {a : Parameters} (v : Family a.enlarge (time (a.L 0)))
    (ha : 0 < a.α) (hu : a.α < 1) (hd : StripData.Conclusions a.enlarge)
    (γ c C τ : ℝ) where
  first : Stage (a := a) v ha hu hd c C τ 0
  start : a.enlarge.space → Field
  initial : ∀ x, FirstResult a (start x)
  continuous : ∀ z, Continuous fun x => start x z
  radius : ∀ x t, first.p.radius.val (x,t) = γ * a.δ
  tests : ∀ x : a.enlarge.space, profile x 0 = start x → first.p.Tests v 0 ha hu hd x
  step : ∀ n (s : Stage (a := a) v ha hu hd c C τ n), Advance s γ

namespace Construction
variable (d : Construction (a := a) v ha hu hd γ c C τ)

def stage : ∀ i : ℕ, Stage (a := a) v ha hu hd c C τ i
  | 0 => d.first
  | i + 1 => (d.step i (stage i)).next

def advance (i : ℕ) := d.step i (d.stage i)

theorem step_eq (i : ℕ) : d.stage (i+1) = (d.advance i).next := rfl

theorem ratio (i : ℕ) (x : a.enlarge.space) (t : ℝ) (ht : t ∈ Icc 0 (time (a.L 0))) :
    ((d.stage i).frame x).g t / 2 ≤ ((d.stage (i+1)).frame x).g t :=
  (d.advance i).ratio x t ht

theorem level (hstep : ∀ i, a.L (i+1) = a.L i ^ (5 / 4 : ℝ)) (i : ℕ) :
    Scales.L (a.L 0) i = a.L i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Scales.L_succ, ih, hstep]

def outputs (hstep : ∀ i, a.L (i+1) = a.L i ^ (5 / 4 : ℝ)) : Outputs a c C where
  first := d.start
  later x i := (d.advance i).profile x
  stretch x i := (d.stage i).stretch x
  first_spec := d.initial
  later_spec x i := (d.advance i).shape x
  stretch_spec x i := by
    have h := ((d.stage i).bounds x).grow
    rw [level hstep i] at h
    exact h
  first_cont := d.continuous
  later_cont i := (d.advance i).continuous
  stretch_cont i := (d.stage i).stretch.continuous

theorem matches_first (hstep : ∀ i, a.L (i+1) = a.L i ^ (5 / 4 : ℝ))
    (x : a.enlarge.space) (hm : Matches (d.outputs hstep) x) :
    (d.stage 0).p.Tests v 0 ha hu hd x :=
  d.tests x hm.1

def Follows (hstep : ∀ i, a.L (i+1) = a.L i ^ (5 / 4 : ℝ)) : Prop :=
  ∀ x, Matches (d.outputs hstep) x → ∀ n,
    (∀ i ≤ n, (d.stage i).p.Tests v i ha hu hd x) →
    (d.stage (n+1)).p.Tests v (n+1) ha hu hd x

theorem witness (hα : 0 < a.α) (h1 : a.α < 1)
    (hdata : StripData.Conclusions a.enlarge) (hr : Ready a c C)
    (hc : 0 < a.c) (hL : 1 < a.L 0)
    (hstep : ∀ i, a.L (i+1) = a.L i ^ (5 / 4 : ℝ)) (hk : 0 < c)
    (build : ∀ u : Family a.enlarge (time (a.L 0)),
      Construction (a := a) u hα h1 hdata γ c C τ)
    (hnext : ∀ u, (build u).Follows hstep) :
    ∃ x : a.enlarge.space, ∃ t : ℝ, t ≤ time (a.L 0) ∧
      BlowupAt a.α t (fun z => a.enlarge.series univ x z - mean (a.enlarge.series univ x)) := by
  have hp := zero_lt_one.trans hL
  exact witness_of_matrix_tests hdata hr hα h1 hc hL hstep (by unfold time; positivity)
    hk (fun u => (build u).outputs hstep) (fun u i => ((build u).stage i).p)
    (fun u x i => ((build u).stage i).final x)
    (fun u => (build u).matches_first hstep) hnext

end Construction
end Gsqg.Outer

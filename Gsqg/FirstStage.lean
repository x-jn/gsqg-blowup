module

public import Gsqg.FirstPlateau
public import Gsqg.OldWidths

@[expose] public section

noncomputable section
namespace Gsqg.Outer
open Set Filter StripSpace StripSpace.Parameters StripSource StripMatrix StripMap
  MovingFrame FirstStretch Stretch Synthesis

variable {a : Parameters} {γ c C f τ cH CH : ℝ}

def firstMatrix {T : ℝ} (_v : Family a T) (W : a.space → Path) (x : a.space) (t : ℝ) : Mat :=
  if t ∈ Icc 0 T then a.amplitude x 0 • fderiv ℝ (velocity a.α (W x t)) 0 else 0

structure FirstStage (a : Parameters) (v : Family a.enlarge (time (a.L 0)))
    (γ c C f τ : ℝ) where
  W : a.enlarge.space → Path
  solution : ∀ x, FirstPlateau.FirstSolution v x γ (W x)
  initial : ∀ x, FirstResult a (W x 0)
  continuous : ∀ z, Continuous fun x => W x 0 z
  matrix : Continuous fun z : a.enlarge.space × Icc 0 (time (a.L 0)) =>
    firstMatrix v W z.1 z.2
  trace : ∀ x t, t ∈ full (a.L 0) → traceless (firstMatrix v W x t)
  entries : ∀ x, Prediction.FirstEntries c C f τ (a.L 0) (firstMatrix v W x)

namespace FirstStage
variable {v : Family a.enlarge (time (a.L 0))} (s : FirstStage a v γ c C f τ)

def A : C(a.enlarge.space × Icc 0 (time (a.L 0)), Mat) := ⟨_, s.matrix⟩

theorem actual (x : a.enlarge.space) (t : Icc 0 (time (a.L 0))) :
    s.A (x,t) = a.enlarge.amplitude x 0 • fderiv ℝ (velocity a.α (s.W x t)) 0 :=
  ite_eq_left t.property

theorem traceless_A (z) : traceless (s.A z) := s.trace z.1 z.2 z.2.property

variable (hs : FirstPlateau.Small a.enlarge (time (a.L 0)) γ) (hδ : a.δ ≤ 1)
  (hτ : 0 < τ) (hu : τ ≤ 1/2)

def cutoff :
    Radius a.enlarge (time (a.L 0)) where
  val _ := γ * a.δ
  continuous := continuous_const
  pos _ := hs.radius
  upper _ := hs.inner.trans (by change a.δ / 2 ≤ 1; linarith only [hδ])

def prediction : Prediction a.enlarge (time (a.L 0)) :=
  Prediction.first _ τ hτ hu (cutoff hs hδ) s.A s.traceless_A

theorem base_eq (x : a.enlarge.space) :
    (s.prediction hs hδ hτ hu).base x = firstMatrix v s.W x := by
  funext t
  by_cases ht : t ∈ Icc 0 (time (a.L 0))
  · exact Prediction.first_base hτ hu (cutoff hs hδ) s.A s.traceless_A x ⟨t,ht⟩
  · simp only [Prediction.base, firstMatrix, dite_eq_right ht, ite_eq_right ht]

theorem input (x : a.enlarge.space) :
    Prediction.FirstEntries c C f τ (a.L 0) ((s.prediction hs hδ hτ hu).base x) := by
  rw [s.base_eq hs hδ hτ hu x]
  exact s.entries x

variable (hα : 0 < a.α) (h1 : a.α < 1) (hd : StripData.Conclusions a.enlarge)

theorem tests (hL : 1 < a.L 0) (hstep : ∀ n, a.L (n+1) = a.L n ^ (5 / 4 : ℝ))
    (hC : 0 < C) (hCL : 2 * C ≤ a.L 0)
    (x : a.enlarge.space) (hi : profile x 0 = s.W x 0) :
    (s.prediction hs hδ hτ hu).Tests v 0 hα h1 hd x :=
  FirstPlateau.tests_first_assignment v x hα h1 hd hs (s.solution x) hi hL hstep
    hτ hu (cutoff hs hδ) (fun _ => rfl) s.A s.traceless_A (s.actual x)
    hC hCL (s.input hs hδ hτ hu x)

def frame (x : a.enlarge.space) :=
  (s.prediction hs hδ hτ hu).frame v 0 hα h1 hd (Prediction.nonnegative _) x

def RegularStage (cH CH : ℝ) : Prop :=
  ∀ x, Member cH CH τ (a.L 0) (s.frame hs hδ hτ hu hα h1 hd x)
    (b₀ ((s.prediction hs hδ hτ hu).base x) (s.frame hs hδ hτ hu hα h1 hd x))

theorem uniform {f₀ f₁ : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hf₀ : 0 < f₀) (hf₁ : 0 < f₁) :
    ∃ u U : ℝ, 0 < u ∧ u ≤ 1 ∧ 1 ≤ U ∧
    ∀ᶠ L : ℝ in atTop, ∀ a : Parameters, a.L 0 = L →
      ∀ (v : Family a.enlarge (time (a.L 0))) (γ f τ : ℝ)
        (s : FirstStage a v γ c C f τ)
        (hs : FirstPlateau.Small a.enlarge (time (a.L 0)) γ) (hδ : a.δ ≤ 1)
        (hτ : 0 < τ) (hw : τ ≤ window f₁)
        (hα : 0 < a.α) (h1 : a.α < 1) (hd : StripData.Conclusions a.enlarge),
        f₀ ≤ f → f ≤ f₁ → ∀ cH CH, cH ≤ u → U ≤ CH →
        s.RegularStage hs hδ hτ (hw.trans (min_le_left _ _)) hα h1 hd cH CH := by
  obtain ⟨u,U,hu,hu',hU,h⟩ := Prediction.first_class hc hC hf₀ hf₁
  refine ⟨u,U,hu,hu',hU,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with L hL hpos
  intro a ha
  subst L
  intro v γ f τ s hs hδ hτ hw hα h1 hd hf hf' cH CH hl hr x
  have ht : τ ≤ 1/2 := hw.trans (min_le_left _ _)
  have r := hL f τ hf hf' hτ hw a.enlarge v hα h1 hd (cutoff hs hδ) s.A
    s.traceless_A x (s.input hs hδ hτ ht x)
  exact r.weaken _ hpos hl hr

end FirstStage
end Gsqg.Outer

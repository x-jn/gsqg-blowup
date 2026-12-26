module

public import Gsqg.ComparisonResidual

@[expose] public section

noncomputable section
namespace Gsqg.Plane.RealStrip.ComparisonResidual

open Set EarlyKernel
open EarlyTransport (read read_at)
open LevelVelocity (slice)
open Gsqg.ComparisonResidual (splice before gradient_of_operator)

variable {T τ : ℝ} {W U : Path} {I : Set ℝ}

/-- The margins from the early construction extend over the late
interval, which gives the support needed for (S4). -/
structure Profile (I : Set ℝ) (Q : ℝ) (W : Path) : Prop where
  range : ∀ t ∈ I, ∀ z, W t z ∈ Icc (0:ℝ) 1
  plateau : ∀ t ∈ I, ∀ z : Point, |z.2| ≤ 85/100 → W t z = 1
  support : ∀ t ∈ I, ∀ z : Point, 115/100 ≤ |z.2| → W t z = 0
  gradient : ∀ t ∈ I, ∀ z, gradSize (W t) z ≤ Q

variable {q : ℝ}

theorem Profile.paste (h₁ : Profile (Icc 0 τ) q U) (h₂ : Profile (Icc τ T) q W) :
    Profile (Icc 0 T) q (splice τ U W) := by
  have hp (P : Field → Prop) (hU : ∀ t ∈ Icc 0 τ, P (U t)) (hW : ∀ t ∈ Icc τ T, P (W t)) :
      ∀ t ∈ Icc 0 T, P (splice τ U W t) := by
    intro t ht
    by_cases h : t ≤ τ
    · rw [before _ _ h]
      exact hU _ ⟨ht.1,h⟩
    · rw [splice,ite_eq_right h]
      exact hW _ ⟨le_of_not_ge h,ht.2⟩
  exact ⟨hp (fun f => ∀ z, f z ∈ Icc (0:ℝ) 1) h₁.range h₂.range,
    hp (fun f => ∀ z : Point, |z.2| ≤ 85/100 → f z = 1) h₁.plateau h₂.plateau,
    hp (fun f => ∀ z : Point, 115/100 ≤ |z.2| → f z = 0) h₁.support h₂.support,
    hp (fun f => ∀ z, gradSize f z ≤ q) h₁.gradient h₂.gradient⟩

theorem Profile.of_early {w : Domain τ → ℝ}
    (h : ∀ t, EarlyVertical.Profile w t (85/100) (115/100))
    (hg : ∀ t : Icc 0 τ, ∀ z, gradSize (fun y => w (t,y)) z ≤ q) :
    Profile (Icc 0 τ) q (read w) := by
  have hs (r : ℝ) (hr : r ∈ Icc 0 τ) : read w r = fun y => w (⟨r,hr⟩,y) :=
    funext (read_at w ⟨r,hr⟩)
  constructor <;> intro r hr <;> rw [hs r hr]
  · exact fun z => (h _ z).1
  · exact fun z => (h _ z).2.1
  · exact fun z => (h _ z).2.2
  · exact hg _

theorem Profile.of_late {w : LevelGraph.Point → ℝ}
    (h : ∀ t ∈ I, ∀ X Y : ℝ, w ((t,X),Y) ∈ Icc (0:ℝ) 1 ∧ (|Y| ≤ 86/100 → w ((t,X),Y) = 1) ∧
      (114/100 ≤ |Y| → w ((t,X),Y) = 0))
    (hg : ∀ t ∈ I, ∀ z : Point, ‖fderiv ℝ (slice w t) z‖ ≤ q/2) :
    Profile I q (slice w) :=
  ⟨fun _ ht z => (h _ ht z.1 z.2).1,
    fun _ ht z hz => (h _ ht z.1 z.2).2.1 (by linarith),
    fun _ ht z hz => (h _ ht z.1 z.2).2.2 (by linarith),
    fun _ ht z => gradient_of_operator (hg _ ht z)⟩

end Gsqg.Plane.RealStrip.ComparisonResidual

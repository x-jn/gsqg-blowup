module

public import Gsqg.Plane.Torus.Basic

/-!
# Localizing the gradient blowup on the torus

The ball is defined through all lattice translates, so it can cross the
boundary of the period cell. A uniform bound on its complement gives a
finite contribution to the time integral. Once the global supremum
exceeds that bound, it equals the supremum over the ball.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace Gsqg.Plane.Torus

def InBall (c : Point) (r : ℝ) (x : Point) : Prop :=
  ∃ k : Mode, ‖Local.L (x-c-lattice k)‖ < r

def gradInside (c : Point) (r : ℝ) (f : Field) : ℝ≥0∞ :=
  ⨆ x ∈ cell, ⨆ (_ : InBall c r x), ENNReal.ofReal (Gsqg.gradSize f x)

variable {θ : Path} {c : Point} {r T M : ℝ} {f : Field}

theorem gradInside_le (c : Point) (r : ℝ) (f : Field) :
    gradInside c r f ≤ Gsqg.gradSup f :=
  iSup₂_le fun _ hx => iSup_le fun _ => Gradient.gradSize_le f hx

theorem gradSup_le_max_inside
    (hb : ∀ x : Point, ¬ InBall c r x → Gsqg.gradSize f x ≤ M) :
    Gsqg.gradSup f ≤ max (ENNReal.ofReal M) (gradInside c r f) := by
  refine iSup₂_le fun x hx => ?_
  by_cases hi : InBall c r x
  · have hl : ENNReal.ofReal (Gsqg.gradSize f x) ≤ gradInside c r f :=
      le_iSup₂_of_le x hx (le_iSup_of_le hi le_rfl)
    exact hl.trans (le_max_right _ _)
  · exact (ENNReal.ofReal_le_ofReal (hb x hi)).trans (le_max_left _ _)

theorem localized_divergence (h : Gsqg.Diverges θ T)
    (hb : ∀ t ∈ Ico 0 T, ∀ x : Point, ¬ InBall c r x → Gsqg.gradSize (θ t) x ≤ M) :
    (∫⁻ t in Ico 0 T, gradInside c r (θ t)) = ⊤ := by
  by_contra hn
  have hl : (∫⁻ t in Ico 0 T, Gsqg.gradSup (θ t)) ≤
      ∫⁻ t in Ico 0 T, ENNReal.ofReal M + gradInside c r (θ t) := by
    refine setLIntegral_mono' measurableSet_Ico fun t ht => ?_
    exact (gradSup_le_max_inside (hb t ht)).trans (max_le
      (le_add_of_nonneg_right zero_le) (le_add_of_nonneg_left zero_le))
  unfold Gsqg.Diverges at h
  rw [h, lintegral_add_left measurable_const, setLIntegral_const] at hl
  exact (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    measure_Ico_lt_top, lt_of_le_of_ne le_top hn⟩).not_ge hl

theorem localized_tendsto (hT : 0 < T)
    (h : Tendsto (fun t => Gsqg.gradSup (θ t)) (𝓝[<] T) (𝓝 ⊤))
    (hb : ∀ t ∈ Ico 0 T, ∀ x : Point, ¬ InBall c r x → Gsqg.gradSize (θ t) x ≤ M) :
    Tendsto (fun t => gradInside c r (θ t)) (𝓝[<] T) (𝓝 ⊤) := by
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hT, h.eventually_const_lt
    (show ENNReal.ofReal M < ⊤ from ENNReal.ofReal_lt_top)] with t ht hg
  exact le_antisymm ((le_max_iff.mp
    (gradSup_le_max_inside (hb t ⟨ht.1.le,ht.2⟩))).resolve_left hg.not_ge)
    (gradInside_le c r (θ t))

end Gsqg.Plane.Torus

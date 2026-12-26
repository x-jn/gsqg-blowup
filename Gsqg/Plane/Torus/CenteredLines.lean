module

public import Gsqg.Plane.Torus.LineInterface
public import Gsqg.Plane.Torus.Translate

/-!
# Insertion at a prescribed point with whole Fourier lines fixed
-/

@[expose] public section
noncomputable section

open scoped Real ENNReal

namespace Gsqg.Plane.Torus

def CenteredLineStatement (e : Bool) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∀ f : Field, SmoothPeriodic f → ∀ c : Point,
    (e = true → ∀ z, f (c-z) = f (c+z)) →
    ∀ s : ℝ, s < 1 + α → ∀ ε τ r : ℝ, 0 < ε → 0 < τ → 0 < r → ∀ F : Finset Mode,
      ∃ b : Field, SmoothPeriodic b ∧ (e = true → ∀ z, b (c-z) = b (c+z)) ∧
        (∀ x ∈ tsupport b, ∃ k : Mode, ‖x - c - lattice k‖ < r) ∧
        LineGap F b ∧ (∀ x, ‖b x‖ < ε) ∧
        Summable (Replica.energy s b) ∧ (2 * π)^2 * (∑' k, Replica.energy s b k) < ε^2 ∧
        0 < Gsqg.lifetime α (f+b) ∧ Gsqg.lifetime α (f+b) < ENNReal.ofReal τ

theorem LineGap.translate {F : Finset Mode} {b : Field}
    (h : LineGap F b) (hb : SmoothPeriodic b) (c : Point) :
    LineGap F (fun x => b (c+x)) := by
  intro k hk j t ht
  rw [Translation.fourier hb c j, h k hk j t ht, zero_mul]

theorem translate_lines {α s ε τ r : ℝ} {e : Bool} {f g : Field} {F : Finset Mode}
    (c : Point) (hr : 0 < r) (hg : SmoothPeriodic g) (hp : Symmetry e g)
    (hball : ∀ x ∈ cell, r/2 ≤ ‖x‖ → g x = 0) (hzero : LineGap F g)
    (hamp : ∀ x, ‖g x‖ < ε) (hsm : Summable (Replica.energy s g))
    (hb : (2 * π)^2 * (∑' k, Replica.energy s g k) < ε^2)
    (hlo : 0 < Gsqg.lifetime α ((fun x => f (c+x)) + g))
    (hhi : Gsqg.lifetime α ((fun x => f (c+x)) + g) < ENNReal.ofReal τ) :
    let b := fun x => g (-c+x)
    SmoothPeriodic b ∧ (e = true → ∀ z, b (c-z) = b (c+z)) ∧
      (∀ x ∈ tsupport b, ∃ k : Mode, ‖x - c - lattice k‖ < r) ∧
      LineGap F b ∧ (∀ x, ‖b x‖ < ε) ∧
      Summable (Replica.energy s b) ∧ (2 * π)^2 * (∑' k, Replica.energy s b k) < ε^2 ∧
      0 < Gsqg.lifetime α (f+b) ∧ Gsqg.lifetime α (f+b) < ENNReal.ofReal τ := by
  intro b
  have hener : Replica.energy s b = Replica.energy s g := Translation.energy hg (-c) s
  have heq : f + b = fun x => ((fun z => f (c+z)) + g) (-c+x) := by
    funext x
    simp only [Pi.add_apply,b,add_neg_cancel_left]
  refine ⟨Translation.regular hg (-c),?_,Translation.support hg.2 hr hball c,
    hzero.translate hg (-c),fun x => hamp _,hener.symm ▸ hsm,?_,?_⟩
  · intro he z
    simpa only [b,sub_eq_add_neg,neg_add_cancel_left] using hp he z
  · rwa [hener]
  · rw [heq,Translation.lifetime]
    exact ⟨hlo,hhi⟩

theorem centered_of_lines {e : Bool} (h : LineStatement e) : CenteredLineStatement e := by
  intro α ha hu f hf c hs s hreg ε τ r he ht hr F
  have hsym : Symmetry e (fun x => f (c+x)) := fun hp z => hs hp z
  obtain ⟨g,hg,hp,hball,hzero,hamp,hsm,hb,hlo,hhi⟩ :=
    h α ha hu _ (Translation.regular hf c) hsym s hreg ε τ (r/2) he ht (half_pos hr) F
  exact ⟨_,translate_lines (f := f) c hr hg hp hball hzero hamp hsm hb hlo hhi⟩

end Gsqg.Plane.Torus

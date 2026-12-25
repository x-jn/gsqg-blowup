module

public import Gsqg.Main

/-!
# Solution for the finite lifetime and prescribed lifetime statements

The public import makes the original theorems available under their
original names. These checks also spell out the outer quantifiers.
-/

public section

example : ∀ α : ℝ, 0 < α → α < 1 →
    ∃ (f : Gsqg.Field) (T : ℝ), Gsqg.BlowupAt α T f :=
  Gsqg.main

example : ∀ α : ℝ, 0 < α → α < 1 →
    ∀ T : ℝ, 0 < T → ∃ f : Gsqg.Field, Gsqg.BlowupAt α T f :=
  Gsqg.prescribed

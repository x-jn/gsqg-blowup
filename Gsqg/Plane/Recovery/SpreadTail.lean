module

public import Gsqg.Plane.Recovery.Field
public import Gsqg.Plane.Recovery.FarSplit

@[expose] public section

/-!
# The part of the younger scalar outside the exclusion rectangle

The indicator preserves evenness, compact support and the unit range.
The small relative amplitude pays for the entire growth of the speed.
-/

noncomputable section
open Set Filter MeasureTheory Real
namespace Gsqg.Plane.Recovery
open MovingFrame

variable {α c : ℝ}

/-- No smoothness across the faces of the exclusion rectangle is needed. -/
theorem masked_regular {g : Field} (γ R : ℝ) (hg : Continuous g) (hc : HasCompactSupport g)
    (hu : ∀ y, g y ∈ Icc (0:ℝ) 1) (he : ∀ y, g (-y) = g y) :
    let f := (StripSource.region γ R)ᶜ.indicator g
    Measurable f ∧ HasCompactSupport f ∧ (∀ y, f y ∈ Icc (0:ℝ) 1) ∧
      (∀ y, f (-y) = f y) := by
  exact ⟨hg.measurable.indicator (StripSource.region_compact γ R).measurableSet.compl,
    Far.indicator_compact hc _, Far.indicator_unit hu _,
    Far.indicator_even he (fun y => not_congr (StripSource.region_symm γ R y))⟩

/-- This bound is uniform over the observation interval and the
generation. The exponent is fixed before the first scale. -/
theorem eventually_late (ha : 0 < α) (hc : 0 < c) :
    ∀ᶠ b : ℝ in atTop, ∀ {p : Core.Plan} {a : StripSpace.Parameters}
      {d : Core.Scene p a} {n : ℕ} {x : a.enlarge.space} {F : Frame p.T (d.M n x)},
      a.α = α → p.c = c → p.b = b → p.Ready a → ∀ t : p.I,
      |speed d x F t| ≤ 2 * Scales.H p.b (n+1) →
      |late d x F t| ≤ exp (-(α*c/8) * Scales.L b (n+1)) := by
  have hη : 0 < α*c/8 := by positivity
  filter_upwards [Scales.all_strips
    (Scales.Q_subpower (N := 4) hη (by norm_num : (0:ℝ) < 5/4)),
    Scales.transport_scales 0] with b hpow htime
  intro p a d n x F hα hpc hpb hr t hs
  subst b
  have hq : 2 ≤ Scales.Q p.b (n+1) :=
    (show 2 ≤ exp 1 by linarith [add_one_le_exp 1]).trans (htime n).1
  have hH : 2 * Scales.H p.b (n+1) ≤ exp (α*c/8 * Scales.L p.b (n+1)) := by
    calc
      _ ≤ Scales.Q p.b (n+1) * Scales.Q p.b (n+1)^3 :=
        mul_le_mul hq (Scales.interface_bounds hr.large.le n).2.2.1
          (Scales.H_pos _ _).le (Scales.Q_pos _ _).le
      _ = Scales.Q p.b (n+1)^4 := (pow_succ' _ 3).symm
      _ ≤ _ := by
        have hh : Scales.Q p.b (n+1) ^ (4:ℝ) ≤ exp (α*c/8 * Scales.L p.b (n+1)) := hpow n
        norm_num at hh
        exact hh
  have hrel := hr.box.relative_mass x n
  rw [hr.lower,hα,hpc,hr.scale] at hrel
  rw [late_eq d x F t hr.box,abs_mul,abs_of_nonneg hrel.1]
  refine (mul_le_mul (hs.trans hH) hrel.2 hrel.1 (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

end Gsqg.Plane.Recovery

module

public import Gsqg.Plane.RealStrip.GeneralEarly
public import Gsqg.Plane.RealStrip.Comparison
public import Gsqg.GeneralEarlySolution
public import Gsqg.StripVelocityEarly

@[expose] public section

/-!
# The reference centre on the early interval

The stationary profile is the level scalar of the zero graph. Its centre
velocity vanishes. Apply the uniform zeroth-order estimate to the
difference between the early scalar and that fixed profile, including
the physical joining time. No symmetry of the transported scalar is used.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.GeneralEarly

open Set Filter
open EarlyKernel (Domain)
open EarlyNumerics (target)
open LevelVelocity (slice Kd)
open Gsqg.ComparisonGeneral (Constants scalar)
open Gsqg.ComparisonResidual (joined joined_before)
open Gsqg.GeneralEarly (length length_pos)
open Gsqg.StripVelocityEarly (zero_graph sizes)
open StripVelocityCore (background)
open ExteriorGaussian (Source)
open MovingFrame (Mat Frame)
open StripTimes (epsilon)

variable {P : Weighted.Front} {he : P.ε ≤ 1/10} {k : Constants} {m : ℕ}
  {T τ α CM l Hp f γ w₀ : ℝ} {M : ℝ → Mat} {F : Frame T M}
  {V : Icc 0 T → Point → Point} {θ : Icc 0 T → Source}
  {V₀ V₁ : Velocity} {Z Y : LevelGraph.Point → ℝ} {w : Domain τ → ℝ}

set_option maxRecDepth 10000
set_option maxHeartbeats 600000

theorem early_small {c : ℝ} (hc : 0 < c) :
    ∀ᶠ l : ℝ in atTop, target l c ≤ epsilon l ^ 2 :=
  (sizes zero_lt_one hc 1).mono fun _ h => h.2.2.1

/-- The early comparison with the stationary front, including the join. -/
theorem Output.early_background
    (o : Output P he k m F α CM l Hp γ w₀ τ f V θ Z Y V₀ V₁ w)
    (hsmall : target l k.c ≤ epsilon l ^ 2)
    (t : ℝ) (ht : t ∈ Icc 0 τ) (z : Point) :
    |joined w (scalar P F f Z) t z - background (Weighted.p P) z| ≤ 2 * epsilon l ^ 2 := by
  let a : Icc 0 τ := ⟨t,ht⟩
  have hb := o.bound a z
  rw [zero_graph] at hb
  rw [show joined w (scalar P F f Z) t = _ from joined_before w _ a]
  exact hb.trans (by linarith only [hsmall])

/-- Evenness here concerns only the zero graph of the fixed front. -/
theorem background_center (P : Weighted.Front) (he : P.ε ≤ 1/10) (α d : ℝ) :
    Kd GevreyBump.ρ α d (background (Weighted.p P)) 0 = 0 := by
  have ha : LevelGraph.Admissible P.ε univ (Weighted.p P) (fun _ => 0) := by
    refine ⟨P.small.1,he,(LevelVelocity.smooth_p P).continuous,Weighted.p_odd P,
      LevelVelocity.support_p P,contDiffOn_const,?_,?_⟩
    · intro x _
      norm_num
    · intro x _
      rw [fderivWithin_const_apply]
      norm_num
  have hs (x : Point) :
      slice (LevelGraph.W (Weighted.p P) (fun _ => 1) (fun _ => 0)) 0 x =
        background (Weighted.p P) x :=
    (Gsqg.EarlyGraph.initial_slice (lam := fun _ => 1) ha (fun _ _ _ => rfl) x).trans (zero_graph _ _)
  have hb (x : Point) : background (Weighted.p P) (-x) = background (Weighted.p P) x := by
    rw [← hs,← hs]
    exact ha.W_even (lam := fun _ => 1) uniqueDiffOn_univ (mem_univ 0) x.1 x.2 (fun _ _ _ => neg_zero.symm)
  have hz := Gsqg.EarlyFinal.mirror_conv
    (Kernel.velocity_odd α (HeatKernel.coefficient α) GevreyBump.even d⁻¹)
    (background (Weighted.p P)) 0
  rw [funext hb,neg_zero] at hz
  exact Prod.ext (eq_zero_of_neg_eq (congrArg Prod.fst hz.symm))
    (eq_zero_of_neg_eq (congrArg Prod.snd hz.symm))

/-- The scale is selected independently of the order, physical height,
width, clocks and real exterior data. -/
theorem early_center_budget (hα : 0 < α) (h1 : α < 1) :
    ∀ᶠ l : ℝ in atTop,
    ∀ {P : Weighted.Front} {he : P.ε ≤ 1/10} {k : Constants} {m : ℕ}
      {T τ CM Hp f γ w₀ : ℝ} {M : ℝ → Mat} {F : Frame T M}
      {V : Icc 0 T → Point → Point} {θ : Icc 0 T → Source}
      {V₀ V₁ : Velocity} {Z Y : LevelGraph.Point → ℝ} {w : Domain τ → ℝ},
    Output P he k m F α CM l Hp γ w₀ τ f V θ Z Y V₀ V₁ w →
    target l k.c ≤ epsilon l ^ 2 → ∀ t ∈ Icc 0 τ,
      ‖Kd GevreyBump.ρ α (length α CM l) (joined w (scalar P F f Z) t) 0‖ ≤
        epsilon l ^ (5/4:ℝ) := by
  obtain ⟨K,_,hK⟩ := StripVelocityJets.st_vel_jets GevreyBump.cutoff hα h1 0
  filter_upwards [absorb_power (K*2) 0 (by norm_num : (5/4:ℝ) < 2)] with l hl
  rw [Real.rpow_zero,mul_one,Real.rpow_two,mul_assoc] at hl
  intro P he k m T τ CM Hp f γ w₀ M F V θ V₀ V₁ Z Y w o hsmall t ht
  let a : Icc 0 τ := ⟨t,ht⟩
  let W : Field := fun z => w (a,z)
  have hd := length_pos α CM l
  have hp := KernelProfile.Signed.front P he
  obtain ⟨_,hw⟩ := o.early.bounded
  have hu : Continuous W := (hw.slice a).continuous
  have hb := o.early_background hsmall t ht
  rw [show joined w (scalar P F f Z) t = W from joined_before w _ a] at hb ⊢
  have h := (hK hd hp hu.aestronglyMeasurable (fun z => (o.early.profile a z).1)
    (fun z => (o.early.profile a z).2.1) (fun z => (o.early.profile a z).2.2)
    hb).2 0 (by norm_num)
  rw [norm_iteratedFDeriv_zero,Pi.sub_apply,← StripVelocityCore.shear GevreyBump.cutoff
    hα h1 hd hp,background_center P he,sub_zero] at h
  exact h.trans hl

end Gsqg.Plane.RealStrip.GeneralEarly

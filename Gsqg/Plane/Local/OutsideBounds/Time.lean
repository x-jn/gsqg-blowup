module

public import Gsqg.Plane.Local.OutsideBounds.Induction

/-!
# Time Lipschitz estimates for the localized transport equation

The full differentiated product has at least one spatial derivative on
the scalar, even for an empty derivative word. The same flat region as
in the commutator argument thus removes the uncontrolled velocity jets.
-/

@[expose] public section
noncomputable section

open Set Gsqg.MixedDeriv
open scoped ContDiff

namespace Gsqg.Plane.Local.Outside

variable {S s t A L D : ℝ} {k m : ℕ} {b : Path} {v : Velocity}
    {f : Field} {z : Point → Point}

/-- The order `m` time estimate spends one extra spatial derivative on
the transported scalar but no extra derivative on the velocity. -/
theorem adv_bound (hf : ContDiff ℝ ∞ f) (hz : ContDiff ℝ ∞ z)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (ha : AtMost k (m+1) f A) (htest : Test m L f z) :
    AtMost k m (PicardJets.adv f z) (2^(m+1) * (A * L)) := by
  intro p hp x
  have hw := W_pos k x
  have hq := div_nonneg (mul_nonneg hA hL) hw.le
  have he := PicardJets.adv_estimate hf hz p false x hq (by
    intro i j hij hi _
    apply (le_div_iff₀' hw).2
    rw [← mul_assoc]
    rcases htest x with hflat | hvel
    · rw [hflat i hi, abs_zero, mul_zero, zero_mul]
      exact mul_nonneg hA hL
    exact mul_le_mul (ha i (by omega) x) (hvel j (by omega)) (norm_nonneg _) hA)
  simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at he
  apply (le_div_iff₀' hw).1
  rw [mul_div_assoc]
  exact he.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (by omega)) hq)

/-- A fixed observation point, including one-sided derivatives on the
two faces of a closed time interval. -/
theorem fixed_deriv (h : Passive S f b v) (p : Word) (ht : t ∈ Icc 0 S) (x : Point) :
    HasDerivWithinAt (fun r => J p b r x)
      (-(jet p (PicardJets.adv (b t) (v t)) x)) (Icc 0 S) t := by
  have hX : Transport.Trajectory S (fun _ _ => 0) (fun _ => x) :=
    fun s _ => hasDerivWithinAt_const s _ x
  simpa only [PicardJets.adv, map_zero, add_zero] using h.jet_along p hX ht

/-- Conversion of a uniform bound on the transport product to a weighted
time-difference bound. -/
theorem time_bound (h : Passive S f b v)
    (hd : ∀ t ∈ Icc 0 S, AtMost k m (PicardJets.adv (b t) (v t)) D)
    (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 S) :
    AtMost k m (b s - b t) (D * |s-t|) := by
  have hb {t : ℝ} (ht : t ∈ Icc 0 S) : ContDiff ℝ ∞ (b t) :=
    h.smooth.comp_contDiff ((contDiff_const (c := t)).prodMk contDiff_id)
      (fun _ => ⟨ht,trivial⟩)
  intro p hp x
  have he (r : ℝ) (hr : r ∈ Icc 0 S) := (fixed_deriv h p hr x).const_mul (W k x)
  have hm (r : ℝ) (hr : r ∈ Icc 0 S) :
      ‖W k x * -(jet p (PicardJets.adv (b r) (v r)) x)‖ ≤ D := by
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (W_nonneg _ _)]
    exact hd r hr p hp x
  have hh := (convex_Icc (0 : ℝ) S).norm_image_sub_le_of_norm_hasDerivWithin_le he hm ht hs
  rw [Dependence.jet_sub (hb hs) (hb ht), Pi.sub_apply]
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (W_nonneg _ _),
    Real.norm_eq_abs] at hh
  exact hh

end Gsqg.Plane.Local.Outside

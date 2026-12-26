module

public import Gsqg.Plane.Recovery.FarCentered

@[expose] public section

/-!
# Exact cancellation at a displaced reference point

This is the spatial identity in the moving-center comparison. It allows a
general linear drift and arbitrary older velocity. The two occurrences of
the correction are at the observation point and at the true center.
The translation equation is recorded separately as a derivative identity.
-/

noncomputable section
open Set MeasureTheory
namespace Gsqg.Plane.Recovery.Far.Displaced

open MovingFrame
open HeatAnalytic (plane)
open VelocityPhysical (cutoff)

variable {α C d : ℝ} {ρ : ℝ → ℝ} {q p W : Field} {s : Set Point}

/-- The exterior profile in the true coordinates, with a fixed set in the
reference coordinates. -/
def outside (s : Set Point) (a : Point) (p : Field) : Field :=
  (shiftedMask s a)ᶜ.indicator p

/-- The cutoff field of the entire scalar discrepancy. -/
def correction (k : Point → Point) (ν ε : ℝ) (a : Point) (s : Set Point)
    (q p W : Field) : Point → Point :=
  ν • Kernel.convolve k ((q - fun y => W (y+a)) + ε • outside s a p)

/-- Reference velocity, with the older term supplied as U in
true coordinates and the singular younger part in reference coordinates. -/
def reference (α : ℝ) (ρ : ℝ → ℝ) (d ν ε : ℝ) (A : Mat) (U : Point → Point)
    (a : Point) (s : Set Point) (q p W : Field) (Z : Point) : Point :=
  A Z + ν • Kernel.convolve (cutoff α ρ d) W Z + U (Z-a) +
    shifted (field α ρ d ν q) a Z +
    shifted (field α ρ d (ν*ε) (outside s a p)) a Z +
    (ν*ε) • Kernel.convolve (plane α) (s.indicator (fun y => p (y-a))) Z

theorem translate_convolve (k : Point → Point) (f : Field) (a z : Point) :
    Kernel.convolve k (fun y => f (y+a)) z = Kernel.convolve k f (z+a) := by
  unfold Kernel.convolve
  apply integral_congr_ae
  filter_upwards with y
  rw [show z-y+a = z+a-y by abel]

theorem translate_mask (k : Point → Point) (f : Field) (s : Set Point) (a z : Point) :
    Kernel.convolve k ((shiftedMask s a).indicator f) z =
      Kernel.convolve k (s.indicator (fun y => f (y-a))) (z+a) := by
  rw [← translate_convolve]
  apply congrArg (fun f : Field => Kernel.convolve k f z)
  funext y
  by_cases h : y+a ∈ s
  · rw [indicator_of_mem (show y ∈ shiftedMask s a from h),indicator_of_mem h,add_sub_cancel_right]
  · rw [indicator_of_notMem (show y ∉ shiftedMask s a from h),indicator_of_notMem h]

private theorem integrable_cut {k : Point → Point} (hk : Integrable k) {f : Field}
    (hf : Measurable f) (hu : ∀ y, f y ∈ Icc (0:ℝ) 1) (z : Point) :
    Integrable (fun y => f (z-y) • k y) :=
  hk.bdd_smul 1 (hf.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    (.of_forall fun y => by
      change ‖f (z-y)‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_nonneg (hu _).1]
      exact (hu _).2)

theorem correction_eq {k : Point → Point} (hk : Integrable k)
    (hq : Measurable q) (hu : ∀ y, q y ∈ Icc (0:ℝ) 1)
    (hp : Measurable p) (hv : ∀ y, p y ∈ Icc (0:ℝ) 1)
    (hw : Measurable W) (hb : ∀ y, W y ∈ Icc (0:ℝ) 1)
    (hs : MeasurableSet s) (ν ε : ℝ) (a z : Point) :
    correction k ν ε a s q p W z =
      ν • (Kernel.convolve k q z - Kernel.convolve k W (z+a) +
        ε • Kernel.convolve k (outside s a p) z) := by
  have hm : Measurable (outside s a p) := hp.indicator (shiftedMask_measurable hs a).compl
  have hw' : Measurable (fun y => W (y+a)) := hw.comp (measurable_id.add measurable_const)
  have hi := integrable_cut hk hq hu z
  have hj := integrable_cut hk hw' (fun y => hb (y+a)) z
  have he := integrable_cut hk hm (indicator_unit hv _) z
  rw [correction,Pi.smul_apply,← translate_convolve]
  apply congrArg (fun x : Point => ν • x)
  unfold Kernel.convolve
  rw [← integral_sub hi hj,← integral_smul]
  erw [← integral_add (hi.sub hj) (he.smul ε)]
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,sub_smul,add_smul,smul_assoc]

private theorem algebra (x a old v₁ v₂ c₁ c₂ kq kw hi ho : Point) (ν ε : ℝ) :
    x + old + ν • (v₁+kq) + (ν*ε) • (hi+v₂+ho) =
      (x+a + ν • kw + old + (ν • v₁-c₁) + ((ν*ε)•v₂-c₂) + (ν*ε)•hi) +
      ν • (kq-kw+ ε • ho) + (c₁+c₂-a) := by
  simp only [smul_add,smul_sub,smul_smul]
  abel


variable (hα : 0 < α) (h1 : α < 1) (hc : HeatCutoff.Cutoff ρ C) (hd : 0 < d)
    (hq : Measurable q) (hqk : HasCompactSupport q) (hu : ∀ y, q y ∈ Icc (0:ℝ) 1)
    (hp : Measurable p) (hpk : HasCompactSupport p) (hv : ∀ y, p y ∈ Icc (0:ℝ) 1)
    (hw : Measurable W) (hb : ∀ y, W y ∈ Icc (0:ℝ) 1) (hs : MeasurableSet s)
include hα h1 hc hd hq hqk hu hp hpk hv hw hb hs

private theorem translated_raw (ν ε : ℝ) (A : Mat) (U : Point → Point) (a z : Point) :
    A z + U z + ν • Local.K α q z + (ν*ε) • Local.K α p z =
      reference α ρ d ν ε A U a s q p W (z+a) + correction (cutoff α ρ d) ν ε a s q p W z +
      (field α ρ d ν q 0 + field α ρ d (ν*ε) (outside s a p) 0 - A a) := by
  have hi : Integrable (cutoff α ρ d) :=
    Kernel.velocity_integrable α _ hα h1 (hc.smooth.of_le (by simp))
      (fun _ hr => hc.support _ hr.le) (inv_pos.mpr hd)
  rw [K_eq,K_eq,Far.split hα h1 hc hd hq hqk hu z,
    Far.split_late hα h1 hc hd hp hpk hv (shiftedMask_measurable hs a) z,
    translate_mask, correction_eq hi hq hu hp hv hw hb hs,reference,shifted,shifted,
    map_add,add_sub_cancel_right]
  simp only [field,Pi.smul_apply,outside]
  exact algebra _ _ _ _ _ _ _ _ _ _ _ _ _


/-- The centering constants of all smooth fields disappear on taking
differences based at the true center. The value of the correction there
survives even when the wave is flat near that point. -/
theorem centered_formula (ν ε : ℝ) (A : Mat) (U : Point → Point) (a z : Point) :
    A z + (U z-U 0) + ν • (Local.K α q z - Local.K α q 0) +
        (ν*ε) • (Local.K α p z - Local.K α p 0) =
      reference α ρ d ν ε A U a s q p W (z+a) - reference α ρ d ν ε A U a s q p W a +
      correction (cutoff α ρ d) ν ε a s q p W z - correction (cutoff α ρ d) ν ε a s q p W 0 := by
  have hr := translated_raw hα h1 hc hd hq hqk hu hp hpk hv hw hb hs ν ε A U a
  calc
    _ = (A z + U z + ν • Local.K α q z + (ν*ε) • Local.K α p z) -
        (A 0 + U 0 + ν • Local.K α q 0 + (ν*ε) • Local.K α p 0) := by
      simp only [map_zero,smul_sub]
      abel
    _ = _ := by rw [hr z,hr 0,zero_add]; abel

omit hα h1 hc hd hq hqk hu hp hpk hv hw hb hs in
/-- Adding the displacement equation produces the reference motion with
the centered error. This statement also applies to one-sided derivatives. -/
theorem trajectory {I : Set ℝ} {t : ℝ} {ζ a : ℝ → Point} {B G : Point → Point}
    (hζ : HasDerivWithinAt ζ (B (ζ t + a t) - B (a t) + G (ζ t) - G 0) I t)
    (ha : HasDerivWithinAt a (B (a t)) I t) :
    HasDerivWithinAt (fun r => ζ r + a r) (B (ζ t + a t) + G (ζ t) - G 0) I t := by
  have h := hζ.add ha
  rw [show B (ζ t + a t) - B (a t) + G (ζ t) - G 0 + B (a t) =
    B (ζ t + a t) + G (ζ t) - G 0 by abel] at h
  exact h

end Gsqg.Plane.Recovery.Far.Displaced

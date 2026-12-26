module

public import Gsqg.StripSelf
public import Gsqg.StripLate

@[expose] public section

/-!
# Whole-plane mass bounds

The spreading estimate is in strip coordinates. A compact support fits
inside a sufficiently large square, so one may apply the existing dyadic
integral estimate on that square. Its auxiliary dilation cancels exactly
from the coefficient. For the tail the full radial integral suffices.
-/

noncomputable section
open Set Filter Metric Real MeasureTheory
open scoped Topology

namespace Gsqg.Plane.Recovery.Far

open StripRegions (Rect)
open StripEstimate (weight_nonneg weight_continuous)
open Spread (height count)

variable {α d A c CM ν : ℝ} {f : Field}

def mass (α d : ℝ) (f : Field) (x : Point) :=
  ∫ y, ‖f y‖ * StripEstimate.weight α d (x-y)

theorem mass_nonneg (α : ℝ) (hd : 0 < d) (f : Field) (x : Point) :
    0 ≤ mass α d f x :=
  integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (weight_nonneg α hd _)

private theorem norm_le (hu : ∀ y, f y ∈ Icc (0:ℝ) 1) (y : Point) : ‖f y‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (hu y).1]
  exact (hu y).2

theorem mass_integrable (α : ℝ) (hd : 0 < d) (hf : Measurable f)
    (hk : HasCompactSupport f) (hu : ∀ y, f y ∈ Icc (0:ℝ) 1) (x : Point) :
    Integrable (fun y => ‖f y‖ * StripEstimate.weight α d (x-y)) := by
  have hw : Continuous (fun y => StripEstimate.weight α d (x-y)) :=
    (weight_continuous α hd).comp (continuous_const.sub continuous_id)
  have h : IntegrableOn (fun y => ‖f y‖ * StripEstimate.weight α d (x-y)) (tsupport f) :=
    (hw.continuousOn.integrableOn_compact (show IsCompact (tsupport f) from hk)).integrable.bdd_mul
      (c := 1) hf.norm.aestronglyMeasurable (.of_forall fun y => by
        rw [norm_norm]; exact norm_le hu y)
  exact h.integrable_of_forall_notMem_eq_zero fun y hy => by
    rw [image_eq_zero_of_notMem_tsupport hy,norm_zero,zero_mul]

/-- Only the integration domain is rescaled. -/
private theorem large_square (hk : HasCompactSupport f) :
    ∃ N : Rect Unit, ∀ y, f y ≠ 0 → N.forward () y ∈ cell := by
  obtain ⟨B,hB⟩ := (show IsCompact (tsupport f) from hk).exists_bound_of_continuousOn
    (continuous_id.continuousOn)
  let N : Rect Unit :=
    { δ := fun _ => (|B|+1)⁻¹
      e := fun _ => (1,0)
      r := fun _ => 1
      s := fun _ => 1
      pos := fun _ => by positivity
      unit := fun _ => by norm_num [MovingFrame.dot]
      width_cont := continuous_const
      axis_cont := continuous_const
      r_cont := continuous_const
      s_cont := continuous_const }
  refine ⟨N,fun y hy => ?_⟩
  have h : ‖y‖ ≤ |B|+1 :=
    (hB _ (by_contra fun hn => hy (image_eq_zero_of_notMem_tsupport hn))).trans
      ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one))
  rw [TorusKernel.cell_eq,mem_closedBall_zero_iff]
  refine (N.forward_norm () y).2.trans ?_
  rw [mul_assoc]
  have h' : N.δ () * ‖y‖ ≤ 1 :=
    (inv_mul_le_iff₀ (by positivity : 0 < |B|+1)).mpr (by simpa using h)
  exact (mul_le_of_le_one_right (by norm_num) h').trans Real.two_le_pi

private theorem square_identity {N : Rect Unit} (h : ∀ y, f y ≠ 0 → N.forward () y ∈ cell)
    (α d : ℝ) (x : Point) :
    StripEstimate.mass N () cell (f ∘ N.inverse ()) α d x = mass α d f x := by
  simp only [StripEstimate.mass,Function.comp_apply,N.inverse_forward,mass]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have hz : f y = 0 := by_contra fun hn => hy (h y hn)
  rw [hz,norm_zero,zero_mul]

theorem mass_le (hα : 0 < α) (hd : 0 < d) (hk : HasCompactSupport f)
    (hu : ∀ y, f y ∈ Icc (0:ℝ) 1) (x : Point) :
    mass α d f x ≤ (8+8/α)*d^(-α) := by
  obtain ⟨N,hN⟩ := large_square hk
  rw [← square_identity hN]
  simpa only [one_mul] using StripLate.mass_le N () cell hα hd zero_le_one
    (f := f ∘ N.inverse ()) (fun y => norm_le hu _) x

/-- Mass budget for a spread self source, uniform in the compact support. -/
theorem self_small (hα : 0 < α) (h1 : α < 1) (hA : 0 < A) (hCM : 0 ≤ CM) :
    ∀ᶠ b : ℝ in atTop, ∀ n : ℕ,
      let q := Scales.Q b (n+1)
      let D := Scales.D α b n
      let L := SpreadPhysical.maxRadius b n
      let d := D/(100*q^CM)
      let R := D*q^1000
      ∀ {f : Field} {ν : ℝ} {U : Set Point}, Continuous f → HasCompactSupport f →
        (∀ y, f y ∈ Icc (0:ℝ) 1) → |ν| ≤ 2 * Scales.H b (n+1) →
        0 ∈ U → (∀ y, f y ≠ 0 → y ∈ U) →
        (∀ z, 1 ≤ z → z ≤ L → height U z ≤ q^(10/α + 8*count α) * (z^(α/4) + z*L^(-α))) →
        ∀ x : Point, ‖x‖ ≤ 2*R →
        (1 + 8*R*A/d) * (2 * (|ν| * d * mass α d f x)) ≤ (1/3) * D^(-α/2) := by
  filter_upwards [StripSelf.mass_small hα h1 hA hCM (by norm_num : (0:ℝ) < 1/3)] with b h n
  intro q D L d R f ν U hf hk hu hν h0 hsup hY x hx
  obtain ⟨N,hN⟩ := large_square hk
  let a := ν / (N.δ () ^ (-α))
  have hp := N.pos ()
  have he : |a| * N.δ () ^ (-α) = |ν| := by
    unfold a
    rw [abs_div,abs_of_pos (by positivity : 0 < N.δ () ^ (-α)),div_mul_cancel₀ _ (by positivity)]
  have hs := h n N () (f ∘ N.inverse ()) a U (hf.comp (N.inverse ()).continuous)
    (fun y => norm_le hu _) (fun y _ hy => hsup y (by simpa only [Function.comp_apply,
      N.inverse_forward] using hy)) h0 hY (he.le.trans hν) x hx
  rw [he,square_identity hN] at hs
  exact hs

private theorem cutoff_large (hα : 0 < α) (CM : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ n : ℕ, 1 ≤ Scales.D α b n / (100 * Scales.Q b (n+1)^CM) := by
  filter_upwards [Scales.Q_le_D hα (by norm_num : (0:ℝ) < 1) (CM+1),
    Scales.transport_scales 100] with b h hq n
  let q := Scales.Q b (n+1)
  have hq1 : 1 ≤ q := Scales.one_le_Q _ _
  have hq0 := zero_lt_one.trans_le hq1
  have hq2 : 100 ≤ q := (hq n).2.2.2.trans (Real.rpow_le_self_of_one_le hq1 (by norm_num))
  have hb := h n
  rw [Real.rpow_one,Real.rpow_add_one (Scales.Q_pos b (n+1)).ne'] at hb
  refine (one_le_div (by positivity : 0 < 100 * q^CM)).mpr ?_
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hq2 (by positivity : 0 ≤ q^CM)).trans hb

private theorem late_fixed {R : ℝ} (hα : 0 < α) (hA : 0 < A) (hd : 1 ≤ d) (hr : d ≤ R)
    (hk : HasCompactSupport f) (hu : ∀ y, f y ∈ Icc (0:ℝ) 1) (ν : ℝ) (x : Point) :
    (1 + 8*R*A/d) * (2 * (|ν| * d * mass α d f x)) ≤ StripLate.loss α A 0 * R * |ν| := by
  have hd0 := zero_lt_one.trans_le hd
  have hR := hd0.trans_le hr
  have hm : mass α d f x ≤ 8+8/α :=
    (mass_le hα hd0 hk hu x).trans (mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos hd (neg_nonpos.mpr hα.le)))
  calc
    _ ≤ (1 + 8*R*A/d) * (2 * (|ν| * d * (8+8/α))) := by gcongr
    _ = 2 * (8+8/α) * (d + 8*R*A) * |ν| := by field_simp
    _ ≤ 2 * (8+8/α) * (R + 8*R*A) * |ν| := by gcongr
    _ = _ := by unfold StripLate.loss; ring

/-- A later source requires no support-height estimate. The exponential
bound already includes its normalization by the true width. -/
theorem late_small (hα : 0 < α) (h1 : α < 1) (hA : 0 < A) (hCM : 0 ≤ CM) (hc : 0 < c) :
    ∀ᶠ b : ℝ in atTop, ∀ n : ℕ,
      let q := Scales.Q b (n+1)
      let D := Scales.D α b n
      let d := D/(100*q^CM)
      let R := D*q^1000
      ∀ {f : Field} {ν : ℝ}, HasCompactSupport f → (∀ y, f y ∈ Icc (0:ℝ) 1) →
        |ν| ≤ exp (-c * Scales.L b (n+1)) → ∀ x : Point,
        (1 + 8*R*A/d) * (2 * (|ν| * d * mass α d f x)) ≤ (1/3) * D^(-α/2) := by
  filter_upwards [cutoff_large hα CM,Scales.all_strips
    (StripLate.small_all hα h1 hc hA (le_refl 0) 0)] with b hd hb n
  intro q D d R f ν hk hu hν x
  have hq : 1 ≤ q := Scales.one_le_Q _ _
  have hD : 0 < D := exp_pos _
  have hR : 0 < R := mul_pos hD (pow_pos (zero_lt_one.trans_le hq) _)
  have hr : d ≤ R :=
    (div_le_self hD.le (one_le_mul_of_one_le_of_one_le (by norm_num)
      (Real.one_le_rpow hq hCM))).trans (le_mul_of_one_le_right hD.le (one_le_pow₀ hq))
  have h := hb n 1 (by simp)
  rw [Real.one_rpow,one_mul] at h
  have ht : |ν| ≤ 2 * exp (-c * Scales.L b (n+1)) :=
    hν.trans (le_mul_of_one_le_left (exp_pos _).le (by norm_num))
  exact (late_fixed hα hA (hd n) hr hk hu ν x).trans
    ((mul_le_mul_of_nonneg_left ht
      (mul_nonneg (StripLate.loss_pos hα hA (le_refl 0)).le hR.le)).trans
      (h.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))))

end Gsqg.Plane.Recovery.Far

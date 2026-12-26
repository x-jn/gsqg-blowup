module

public import Gsqg.Plane.Recovery.Far
public import Gsqg.Plane.Recovery.FarShift

@[expose] public section

/-!
# Centered far terms without parity

A shift by at most one cutoff length costs at most 27 in the weighted
mass, independently of the derivative order. To estimate order zero,
integrate the derivative on the segment from the true center to the
translated observation point. Each point on that segment is within one
cutoff length of a point of the original box.
-/

noncomputable section
open Set Filter Metric Real Module MeasureTheory
open scoped Topology ContDiff

namespace Gsqg.Plane.Recovery.Far

open MovingFrame MixedDeriv StripGevrey Compactness
open Spread (height count)

variable {α d C A D R : ℝ} {ρ : ℝ → ℝ} {f : Field} {x z : Point}

private theorem weight_shift (hα : 0 < α) (h1 : α < 1) (hd : 0 < d)
    (hz : ‖x-z‖ ≤ d) : StripEstimate.weight α d z ≤ 27 * StripEstimate.weight α d x := by
  have hx := add_pos_of_pos_of_nonneg hd ((norm_nonneg x).trans (Kernel.norm_le_radius x))
  have hr := (norm_nonneg z).trans (Kernel.norm_le_radius z)
  have htri : Kernel.radius x ≤ Kernel.radius (x-z) + Kernel.radius z := by
    simp only [radius_eq,map_sub]
    exact norm_le_norm_sub_add _ _
  have h : (d+Kernel.radius x)/3 ≤ d+Kernel.radius z := by
    linarith [Kernel.radius_le (x-z)]
  have hs := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (d+Kernel.radius x)/3)
    h (by linarith : -2-α ≤ 0)
  rw [Real.div_rpow hx.le (by norm_num),div_eq_mul_inv,← Real.rpow_neg (by norm_num : (0:ℝ)≤3),
    mul_comm] at hs
  refine hs.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx.le _))
  calc
    (3:ℝ)^(-(-2-α)) ≤ 3^((3:ℕ):ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num; linarith)
    _ = 27 := by rw [Real.rpow_natCast]; norm_num

theorem mass_shift (hα : 0 < α) (h1 : α < 1) (hd : 0 < d) (hf : Measurable f)
    (hk : HasCompactSupport f) (hu : ∀ y, f y ∈ Icc (0:ℝ) 1)
    (hz : ‖x-z‖ ≤ d) : mass α d f z ≤ 27 * mass α d f x := by
  rw [mass,mass,← integral_const_mul]
  apply integral_mono (mass_integrable α hd hf hk hu z)
    ((mass_integrable α hd hf hk hu x).const_mul 27)
  intro y
  have h := weight_shift hα h1 hd (x := x-y) (z := z-y)
    (by simpa only [sub_sub_sub_cancel_right] using hz)
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg (f y))).trans_eq (by ring)

private theorem nearby_bound (hα : 0 < α) (h1 : α < 1) (hc : HeatCutoff.Cutoff ρ C) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {d : ℝ}, 0 < d →
      ∀ {f : Field}, Measurable f → HasCompactSupport f → (∀ y, f y ∈ Icc (0:ℝ) 1) →
      ∀ (ν : ℝ) {x z : Point}, ‖x-z‖ ≤ d → ∀ (w : List (Fin 2)), 1 ≤ w.length →
        Kernel.radius (jet w (field α ρ d ν f) z) ≤
          2 * (|ν| * d * mass α d f x) * A^(w.length+1) *
            (w.length.factorial:ℝ)^2 / d^w.length := by
  obtain ⟨A,hA,ha⟩ := positive_bound hα h1 hc
  refine ⟨27*A,by linarith,?_⟩
  intro d hd f hf hk hu ν x z hz w hw
  have hm := mass_shift hα h1 hd hf hk hu hz
  have hp := mass_nonneg α hd f x
  have hpow : (27:ℝ) ≤ 27^(w.length+1) := le_self_pow₀ (by norm_num) (by omega)
  refine (ha hd hf hk hu ν z w hw).trans ?_
  rw [mul_pow]
  calc
    _ ≤ 2*(|ν| * d * (27 * mass α d f x)) * A^(w.length+1) *
        (w.length.factorial:ℝ)^2 / d^w.length := by gcongr
    _ = 2*(|ν| * d * mass α d f x) * (27*A^(w.length+1)) *
        (w.length.factorial:ℝ)^2 / d^w.length := by ring
    _ ≤ _ := by gcongr

private theorem matrix_bound (M : Mat) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ i : Fin 2, Kernel.radius (M (Basis.finTwoProd ℝ i)) ≤ L) :
    ‖M‖ ≤ 2 * L := by
  apply M.opNorm_le_bound (by positivity)
  intro y
  have ha : ‖M (1,0)‖ ≤ L := by
    simpa only [Basis.finTwoProd_zero] using (Kernel.norm_le_radius _).trans (h 0)
  have hb : ‖M (0,1)‖ ≤ L := by
    simpa only [Basis.finTwoProd_one] using (Kernel.norm_le_radius _).trans (h 1)
  have he : M y = y.1 • M (1,0) + y.2 • M (0,1) := by
    rw [← map_smul,← map_smul,← map_add]
    congr 1
    ext <;> simp
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul]
  refine (add_le_add (mul_le_mul (norm_fst_le y) ha (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul (norm_snd_le y) hb (norm_nonneg _) (norm_nonneg _))).trans_eq ?_
  ring

private theorem zero_order {F : Point → Point} {b : Point → ℝ}
    (hD : 0 < D) (hd : 0 < d) (hr : d ≤ R) (hA : 0 < A) (hf : ContDiff ℝ ∞ F)
    (hsmall : ∀ y ∈ box R, (1+8*R*A/d) * b y ≤ (1/3)*D^(-α/2)) (hb : ∀ y, 0 ≤ b y)
    (hj : ∀ {y v : Point}, ‖y-v‖ ≤ d → ∀ i : Fin 2,
      Kernel.radius (jet [i] F v) ≤ b y * A^2 / d)
    {a : Point} (ha : ‖a‖ ≤ d) (hx : x ∈ box R) :
    Kernel.radius (shifted F a x) ≤ (1/3) * fieldBounds α D (2*A) d 0 := by
  have hr0 := hd.trans_le hr
  let L := (1/3) * D^(-α/2) * A / (8*R)
  have hL : 0 ≤ L := by unfold L; positivity
  have hg {y v : Point} (hy : y ∈ box R) (hv : ‖y-v‖ ≤ d) :
      ‖fderiv ℝ F v‖ ≤ 2*L := by
    apply matrix_bound _ hL
    intro i
    refine (hj hv i).trans ?_
    have hs : 8*R*A/d * b y ≤ (1/3)*D^(-α/2) :=
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (hb y)).trans (hsmall y hy)
    unfold L
    rw [le_div_iff₀ (by positivity : (0:ℝ)<8*R)]
    exact (show b y * A^2 / d * (8*R) = 8*R*A/d * b y * A by ring).le.trans
      (mul_le_mul_of_nonneg_right hs hA.le)
  have hg' : ∀ y ∈ segment ℝ 0 (x-a), ‖fderiv ℝ F y‖ ≤ 2*L := by
    rintro _ ⟨u,t,hu,ht,hut,rfl⟩
    have ht1 : t ≤ 1 := by linarith
    rw [smul_zero,zero_add]
    refine hg (y := t • x) ?_ ?_
    · rw [mem_closedBall_zero_iff,norm_smul_of_nonneg ht]
      exact (mul_le_of_le_one_left (norm_nonneg x) ht1).trans (mem_closedBall_zero_iff.mp hx)
    · rw [smul_sub,sub_sub_cancel,norm_smul_of_nonneg ht]
      exact (mul_le_of_le_one_left (norm_nonneg a) ht1).trans ha
  have hv := (convex_segment (0 : Point) (x-a)).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hf.differentiable (by simp) y) hg' (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  rw [sub_zero] at hv
  have hz : ‖x-a‖ ≤ 4*R := by
    linarith [norm_sub_le x a,mem_closedBall_zero_iff.mp hx]
  refine (Kernel.radius_le _).trans (mul_le_mul_of_nonneg_left
    (hv.trans (mul_le_mul_of_nonneg_left hz (by positivity))) (by norm_num) |>.trans_eq ?_)
  simp only [fieldBounds,Nat.zero_add,Nat.factorial_zero,Nat.cast_one,pow_one,one_pow,pow_zero,
    mul_one,div_one]
  unfold L
  field_simp
  ring

/-- The mass estimate is only needed in the original box. The translated
field can be evaluated at all shifts up to the cutoff length. -/
theorem centered_criterion (hα : 0 < α) (h1 : α < 1) (hc : HeatCutoff.Cutoff ρ C) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {D d R : ℝ}, 0 < D → 0 < d → d ≤ R →
      ∀ {f : Field} {ν : ℝ}, Measurable f → HasCompactSupport f →
      (∀ y, f y ∈ Icc (0:ℝ) 1) →
      (∀ x ∈ box R, (1 + 8*R*A/d) * (2 * (|ν| * d * mass α d f x)) ≤ (1/3) * D^(-α/2)) →
      ∀ a : Point, ‖a‖ ≤ d → Third α D (2*A) d R (shifted (field α ρ d ν f) a) := by
  obtain ⟨A,hA,hh⟩ := nearby_bound hα h1 hc
  refine ⟨A,hA,?_⟩
  intro D d R hD hd hr f ν hf hk hu hsmall a ha
  have hs := smooth hc hd α ν hf hk hu
  have hA0 := zero_lt_one.trans_le hA
  have hb (y : Point) : 0 ≤ 2 * (|ν| * d * mass α d f y) := by
    have := mass_nonneg α hd f y
    positivity
  refine ⟨fun _ _ => (shifted_smooth hs a).contDiffAt,?_⟩
  intro w x hx
  cases w with
  | nil =>
    refine zero_order hD hd hr hA0 hs hsmall hb ?_ ha hx
    intro y v hv i
    simpa only [List.length_cons,List.length_nil,Nat.zero_add,Nat.factorial_one,Nat.cast_one,
      pow_one,one_pow,mul_one] using hh hd hf hk hu ν hv [i] (by simp)
  | cons i w =>
    rw [jet_shifted]
    have hv : ‖x-(x-a)‖ ≤ d := by rwa [sub_sub_cancel]
    refine (hh hd hf hk hu ν hv (i::w) (by simp)).trans ?_
    have hm : 2 * (|ν| * d * mass α d f x) ≤ (1/3) * D^(-α/2) :=
      (le_mul_of_one_le_left (hb x) (le_add_of_nonneg_right
        (by have := hd.trans_le hr; positivity))).trans (hsmall x hx)
    unfold fieldBounds
    conv_rhs => rw [← mul_div_assoc,← mul_assoc,← mul_assoc]
    have : A ≤ 2*A := by linarith
    gcongr ?_ * ?_^_ * _ / _

/-- Both smooth remainders for a displaced reference frame. The source of
the second term may already include the indicator of the moving exterior.
The constant is chosen before the rate, cutoff exponent and displacement. -/
theorem centered_thirds (hα : 0 < α) (h1 : α < 1) (hc : HeatCutoff.Cutoff ρ C) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {CM c : ℝ}, 0 ≤ CM → 0 < c →
      ∀ᶠ b : ℝ in atTop, ∀ n : ℕ,
        let q := Scales.Q b (n+1)
        let D := Scales.D α b n
        let d := D/(100*q^CM)
        let R := D*q^1000
        (∀ {f : Field} {ν : ℝ} {U : Set Point}, Continuous f → HasCompactSupport f →
          (∀ y, f y ∈ Icc (0:ℝ) 1) → |ν| ≤ 2 * Scales.H b (n+1) →
          0 ∈ U → (∀ y, f y ≠ 0 → y ∈ U) →
          (∀ z, 1 ≤ z → z ≤ SpreadPhysical.maxRadius b n →
            height U z ≤ q^(10/α + 8*count α) *
              (z^(α/4) + z*(SpreadPhysical.maxRadius b n)^(-α))) →
          ∀ a : Point, ‖a‖ ≤ d → Third α D A d R (shifted (field α ρ d ν f) a)) ∧
        (∀ {f : Field} {ν : ℝ}, Measurable f → HasCompactSupport f →
          (∀ y, f y ∈ Icc (0:ℝ) 1) → |ν| ≤ exp (-c * Scales.L b (n+1)) →
          ∀ a : Point, ‖a‖ ≤ d → Third α D A d R (shifted (field α ρ d ν f) a)) := by
  obtain ⟨A,hA,ha⟩ := centered_criterion hα h1 hc
  have hA0 := zero_lt_one.trans_le hA
  refine ⟨2*A,by linarith,?_⟩
  intro CM c hCM hc'
  filter_upwards [self_small hα h1 hA0 hCM,late_small hα h1 hA0 hCM hc'] with b hs hl n
  intro q D d R
  have hD : 0 < D := exp_pos _
  have hq : 1 ≤ q := Scales.one_le_Q _ _
  have hd : 0 < d := by unfold d; positivity
  have hr : d ≤ R :=
    (div_le_self hD.le (one_le_mul_of_one_le_of_one_le (by norm_num)
      (Real.one_le_rpow hq hCM))).trans (le_mul_of_one_le_right hD.le (one_le_pow₀ hq))
  constructor
  · intro f ν U hf hk hu hν h0 hsup hY
    exact ha hD hd hr hf.measurable hk hu
      (fun x hx => hs n hf hk hu hν h0 hsup hY x (mem_closedBall_zero_iff.mp hx))
  · intro f ν hf hk hu hν
    exact ha hD hd hr hf hk hu (fun x _ => hl n hk hu hν x)

end Gsqg.Plane.Recovery.Far

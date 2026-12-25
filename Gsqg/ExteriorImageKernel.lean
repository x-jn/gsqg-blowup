module

public import Gsqg.ExteriorImages
public import Gsqg.FrozenKernel

@[expose] public section

/-!
# Real slice of the first-strip exterior images

The Gaussian parameter τ of Lemma 5.4(c) is 1/(4t) in the heat
parameter t of Lemma 2.1. The angular density of the plane transform
contributes 2π before taking the horizontal average over the cell.
-/

noncomputable section
open Set Real MeasureTheory
namespace Gsqg.ExteriorImageKernel

open ExteriorGaussian ExteriorImages

variable {α ξ t P Y : ℝ}

/-- Scalar part of the kernel in the Gaussian parameter τ. -/
def profile (α ξ v τ : ℝ) := τ^((α-3)/2) * exp (-(ξ^2/(4*τ)) - τ*v^2)

theorem transform (ht : 0 < t) (α ξ v : ℝ) :
    (1/4:ℝ) * ((|(-1:ℝ)| * t ^ ((-1:ℝ)-1)) • profile α ξ v (1/4 * t^(-1:ℝ))) =
      4 ^ FrozenKernel.s α * FrozenKernel.density α |ξ| v t := by
  have hE : -(ξ^2/(4 * (1/4 * t^(-1:ℝ)))) - 1/4 * t^(-1:ℝ)*v^2 =
      -(|ξ|^2*t) + (-(v^2/4/t)) := by
    rw [sq_abs,Real.rpow_neg_one]
    field_simp
    ring
  have h₁ : (1/4:ℝ) * (1/4:ℝ)^((α-3)/2) = 4 ^ FrozenKernel.s α := by
    rw [mul_comm,← Real.rpow_add_one (by norm_num : (1/4:ℝ) ≠ 0),one_div,
      Real.inv_rpow (by norm_num : (0:ℝ) ≤ 4),← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4)]
    congr 1
    unfold FrozenKernel.s
    ring
  have h₂ : t ^ ((-1:ℝ)-1) * (t^(-1:ℝ))^((α-3)/2) = t^(FrozenKernel.s α-1) := by
    rw [← Real.rpow_mul ht.le,← Real.rpow_add ht]
    congr 1
    unfold FrozenKernel.s
    ring
  rw [profile,abs_neg,abs_one,one_mul,smul_eq_mul,hE,exp_add,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/4) (by positivity),
    FrozenKernel.density,FrozenKernel.D,FrozenKernel.F,← h₁,← h₂]
  ring


theorem transform_integral (α ξ v : ℝ) :
    (∫ τ in Ioi 0, profile α ξ v τ) =
      4 ^ FrozenKernel.s α * ∫ t in Ioi 0, FrozenKernel.density α |ξ| v t := by
  have hd := integral_comp_mul_left_Ioi' (profile α ξ v) 0 (by norm_num : (0:ℝ) < 1/4)
  rw [mul_zero,smul_eq_mul] at hd
  rw [← hd,← integral_comp_rpow_Ioi _ (by norm_num : (-1:ℝ) ≠ 0),
    ← integral_const_mul,← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ ht => transform ht α ξ v

/-- Conversion of the angular density to the horizontal kernel. -/
theorem angular_factor (hα : 0 < α) (ha : α < 1) :
    2*π * normalization α * 4 ^ FrozenKernel.s α = FrozenKernel.A α := by
  have hsqrt : √(4:ℝ) = 2 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  have hs : (4:ℝ)^(α/2-1) * 4^FrozenKernel.s α = 2⁻¹ := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 4),
      show α/2-1 + FrozenKernel.s α = -(1/2) by unfold FrozenKernel.s; ring,
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4),← Real.sqrt_eq_rpow,hsqrt]
  have hg : 0 < Gamma (α/2) := by positivity
  have h' : 0 < 1 - α/2 := by linarith
  have hg' : 0 < Gamma (1-α/2) := by positivity
  unfold normalization HeatKernel.coefficient FrozenKernel.A
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),hsqrt]
  generalize Gamma (α/2) = a at hg ⊢
  generalize Gamma (1-α/2) = b at hg' ⊢
  generalize (4:ℝ)^(α/2-1) = u at hs ⊢
  generalize (4:ℝ)^FrozenKernel.s α = v at hs ⊢
  field_simp
  linarith

theorem frozen (hα : 0 < α) (ha : α < 1) (hk : ξ ≠ 0) (v : ℝ) :
    2*π * normalization α * (∫ τ in Ioi 0, profile α ξ v τ) = FrozenKernel.G α |ξ| v := by
  rw [transform_integral,← mul_assoc,angular_factor hα ha,FrozenKernel.G_eq (abs_pos.mpr hk)]

theorem profile_integrable (ha : α < 1) (hk : ξ ≠ 0) (v : ℝ) :
    IntegrableOn (profile α ξ v) (Ioi 0) := by
  by_contra h
  have hi := transform_integral α ξ v
  rw [integral_undef h] at hi
  have hpos := FrozenKernel.G_pos ha (abs_pos.mpr hk) v
  rw [FrozenKernel.G_eq (abs_pos.mpr hk)] at hpos
  rcases mul_eq_zero.mp hi.symm with h' | h'
  · exact (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 4) _).ne' h'
  · rw [h',mul_zero] at hpos
    exact lt_irrefl _ hpos

def source (ξ : ℝ) (θ : Source) (p : Point) : ℂ :=
  θ p * Complex.exp (-((ξ * p.1 : ℝ) : ℂ) * Complex.I)

theorem norm_source (ξ : ℝ) (θ : Source) (p : Point) : ‖source ξ θ p‖ = ‖θ p‖ := by
  simp [source,Complex.norm_exp]

theorem phase_real (ξ Y d t : ℝ) (p : Point) :
    phase ξ ((Y:ℂ) + d) (t,p) =
      ((-(ξ^2/(4*t)) - t*(Y-p.2+d)^2 : ℝ) : ℂ) + -((ξ * p.1 : ℝ) : ℂ) * Complex.I := by
  unfold phase
  push_cast
  ring

theorem sample_real (α ξ Y d t : ℝ) (θ : Source) (p : Point) :
    sample α ξ θ ((Y:ℂ)+d) (t,p) = (profile α ξ (Y-p.2+d) t : ℂ) * source ξ θ p := by
  simp only [sample,kernel,phase_real,Complex.exp_add,Complex.real_smul,
    profile,Complex.ofReal_mul,Complex.ofReal_exp,source]
  ring

theorem sample_integral (hα : 0 < α) (ha : α < 1) (hk : ξ ≠ 0)
    (Y d : ℝ) (θ : Source) (p : Point) :
    ((2*π * normalization α : ℝ) : ℂ) *
      (∫ t in Ioi 0, sample α ξ θ ((Y:ℂ)+d) (t,p)) =
      (FrozenKernel.G α |ξ| (Y-p.2+d) : ℂ) * source ξ θ p := by
  simp_rw [sample_real]
  rw [integral_mul_const,integral_complex_ofReal,← mul_assoc,← Complex.ofReal_mul,
    frozen hα ha hk]

theorem row_real (hα : 0 < α) (ha : α < 1) (hP : 16 ≤ P) (hk : 1 ≤ |ξ| * P)
    (hz : (Y:ℂ) ∈ region) (θ : Source) (n : ℤ) :
    ((2*π * normalization α : ℝ) : ℂ) * row α ξ P θ n Y =
      ∫ p in slab, (FrozenKernel.G α |ξ| (Y-p.2+shift P n) : ℂ) * source ξ θ p := by
  have hi := sample_integrable_all ha hP hk hz θ n
  unfold ExteriorGaussian.measure at hi
  rw [row,density,ExteriorGaussian.measure,integral_prod_symm _ hi,← integral_const_mul]
  exact setIntegral_congr_fun measurable_slab fun p _ =>
    sample_integral hα ha (xi_ne hk) Y (shift P n) θ p

theorem profile_bound (hP : 16 ≤ P) (hk : 1 ≤ |ξ| * P) (hz : (Y:ℂ) ∈ region)
    {p : Point} (hp : p ∈ slab) (ht : 0 < t) (α : ℝ) (n : ℤ) :
    ‖profile α ξ (Y-p.2+shift P n) t‖ ≤ major α (ξ^2/8) t * exp (-|ξ|/8) * decay n := by
  have h := phase_bound_all hP hk hz hp ht n
  rw [phase_real] at h
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.neg_im,Complex.I_re,
    Complex.I_im,Complex.ofReal_im,neg_zero,mul_zero,zero_mul,sub_zero,add_zero] at h
  have he := Real.exp_le_exp.mpr (h.trans (show
      -(ξ^2/8/t) + -|ξ|/8 + -(t/20) + -|(n:ℝ)|/8 ≤
        -(ξ^2/8/t) + -|ξ|/8 + -|(n:ℝ)|/8 by linarith))
  rw [Real.exp_add,Real.exp_add] at he
  rw [profile,Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left he (Real.rpow_nonneg ht.le ((α-3)/2))).trans_eq
    (by unfold major decay; ring)

def bound (α ξ : ℝ) := |2*π*normalization α| * envelope α ξ

/-- Uniform summable estimate for the translated real kernels. -/
theorem G_bound (hα : 0 < α) (ha : α < 1) (hP : 16 ≤ P) (hk : 1 ≤ |ξ| * P)
    (hz : (Y:ℂ) ∈ region) {p : Point} (hp : p ∈ slab) (n : ℤ) :
    ‖FrozenKernel.G α |ξ| (Y-p.2+shift P n)‖ ≤ bound α ξ * decay n := by
  have hk' := xi_ne hk
  rw [← frozen hα ha hk',norm_mul,Real.norm_eq_abs (2*π*normalization α),
    bound,mul_assoc |2*π*normalization α|]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hi := ((major_integrable (α := α) ha (by positivity : 0 < ξ^2/8)).mul_const
    (exp (-|ξ|/8))).mul_const (decay n)
  refine (norm_integral_le_of_norm_le hi ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using
      profile_bound hP hk hz hp ht α n
  · rw [integral_mul_const,integral_mul_const,major_mass ha hk']
    rfl

def image (α ξ P Y : ℝ) (θ : Source) (n : ℤ) (p : Point) :=
  (FrozenKernel.G α |ξ| (Y-p.2+shift P n) : ℂ) * source ξ θ p

theorem image_norm (hα : 0 < α) (ha : α < 1) (hP : 16 ≤ P) (hk : 1 ≤ |ξ| * P)
    (hz : (Y:ℂ) ∈ region) (θ : Source) (n : ℤ) :
    ∀ᵐ p ∂volume.restrict slab, ‖image α ξ P Y θ n p‖ ≤ (bound α ξ * decay n) * ‖θ p‖ := by
  filter_upwards [ae_restrict_mem measurable_slab] with p hp
  rw [image,norm_mul,Complex.norm_real,norm_source]
  exact mul_le_mul_of_nonneg_right (G_bound hα ha hP hk hz hp n) (norm_nonneg _)

/-- Absolute convergence before the source integral and the sum of
vertical translates are interchanged. -/
theorem image_absolute (hα : 0 < α) (ha : α < 1) (hP : 16 ≤ P) (hk : 1 ≤ |ξ| * P)
    (hz : (Y:ℂ) ∈ region) (θ : Source) :
    (∀ n, IntegrableOn (image α ξ P Y θ n) slab) ∧
      Summable fun n => ∫ p in slab, ‖image α ξ P Y θ n p‖ := by
  have ht := (memLp_one_iff_integrable.mp (Lp.memLp θ)).norm.integrableOn (s := slab)
  have hm (n : ℤ) : Measurable (image α ξ P Y θ n) := by
    have h := (Lp.stronglyMeasurable θ).measurable
    have hc := FrozenKernel.G_continuous hα ha (abs_nonneg ξ)
    unfold image source
    fun_prop
  have hi (n : ℤ) := (ht.const_mul (bound α ξ * decay n)).mono'
    (hm n).aestronglyMeasurable (image_norm hα ha hP hk hz θ n)
  refine ⟨hi,?_⟩
  apply ((summable_decay.mul_left (bound α ξ)).mul_right (∫ p in slab, ‖θ p‖)).of_nonneg_of_le
    (fun _ => integral_nonneg fun _ => norm_nonneg _)
  intro n
  rw [← integral_const_mul]
  exact integral_mono_ae (hi n).norm (ht.const_mul _) (image_norm hα ha hP hk hz θ n)

/-- The vertical periodization of G_κ in the notation of Lemma 2.1. -/
def periodized (α ξ P v : ℝ) := ∑' n : ℤ, FrozenKernel.G α |ξ| (v+shift P n)

theorem periodized_summable (hα : 0 < α) (ha : α < 1) (hP : 16 ≤ P) (hk : 1 ≤ |ξ| * P)
    (hz : (Y:ℂ) ∈ region) {p : Point} (hp : p ∈ slab) :
    Summable fun n : ℤ => FrozenKernel.G α |ξ| (Y-p.2+shift P n) :=
  (summable_decay.mul_left (bound α ξ)).of_norm_bounded (G_bound hα ha hP hk hz hp)

/-- The real slice of the holomorphic series is exactly the
horizontal Fourier average of the periodized frozen kernel against
the source. This identity uses physical area dp and the factor 1/P. -/
theorem coefficient_real (hα : 0 < α) (ha : α < 1) (hP : 16 ≤ P) (hk : 1 ≤ |ξ| * P)
    (hz : (Y:ℂ) ∈ region) (δ : ℝ) (θ : Source) :
    coefficient α δ P ξ θ Y = ((δ^(-α)/P:ℝ) : ℂ) *
      ∫ p in slab, (periodized α ξ P (Y-p.2) : ℂ) * source ξ θ p := by
  obtain ⟨hi,hs⟩ := image_absolute hα ha hP hk hz θ
  have he (p : Point) :
      (periodized α ξ P (Y-p.2) : ℂ) * source ξ θ p = ∑' n, image α ξ P Y θ n p := by
    unfold periodized image
    rw [Complex.ofReal_tsum,tsum_mul_right]
  simp_rw [he]
  rw [← integral_tsum_of_summable_integral_norm hi hs]
  have h (n : ℤ) : (∫ p in slab, image α ξ P Y θ n p) =
      ((2*π * normalization α : ℝ) : ℂ) * row α ξ P θ n Y :=
    (row_real hα ha hP hk hz θ n).symm
  simp_rw [h]
  rw [coefficient,series,tsum_mul_left,← mul_assoc,← Complex.ofReal_mul]
  congr 2
  ring

end Gsqg.ExteriorImageKernel

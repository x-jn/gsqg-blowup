module

public import Gsqg.Shift
public import Gsqg.Quotient
public import Gsqg.Kernel
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-!
# Heat representation and Fourier normalization

In §§2.1 and 6.2 the plane heat kernel has unit mass with respect to ordinary
area. The zero frequency of the torus potential must be subtracted also in
the small-time part of the heat representation. The scaling in these formulas
is that of the integer angular frequencies on the torus of period 2π.
-/

noncomputable section
open MeasureTheory Set Real
open scoped Real

namespace Gsqg.HeatKernel

variable {α r t : ℝ}

/-- Laplace transform in the time parameter, with absolute convergence. -/
theorem laplace {s : ℝ} (hs : 0 < s) (hr : 0 < r) :
    IntegrableOn (fun u : ℝ ↦ u ^ (s-1) * exp (-(r*u))) (Ioi 0) ∧
    (∫ u : ℝ in Ioi 0, u ^ (s-1) * exp (-(r*u))) = r ^ (-s) * Gamma s := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi hs hr
  rw [one_div, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le] at h
  refine ⟨?_,h⟩
  by_contra hbad
  rw [integral_undef hbad] at h
  exact (show 0 < r ^ (-s) * Gamma s by positivity).ne h

/-- Invert time. The power in front includes the two-dimensional heat
kernel factor t⁻¹ and the Jacobian of the inversion. -/
theorem inverted_laplace {s : ℝ} (hs : 0 < s) (hr : 0 < r) :
    IntegrableOn (fun u : ℝ ↦ u ^ (-s-1) * exp (-(r/u))) (Ioi 0) ∧
    (∫ u : ℝ in Ioi 0, u ^ (-s-1) * exp (-(r/u))) = r ^ (-s) * Gamma s := by
  have h := (laplace hs hr).2
  rw [← integral_comp_rpow_Ioi _ (show (-1:ℝ) ≠ 0 by norm_num)] at h
  have h' : (∫ u : ℝ in Ioi 0, u ^ (-s-1) * exp (-(r/u))) = r ^ (-s) * Gamma s := by
    refine Eq.trans ?_ h
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro u hu
    have hu' : 0 < u := hu
    dsimp only
    rw [abs_neg, abs_one, one_mul, smul_eq_mul, ← mul_assoc,
      ← Real.rpow_mul hu'.le, ← Real.rpow_add hu',
      show -1 - 1 + -1 * (s-1) = -s-1 by ring, Real.rpow_neg_one, div_eq_mul_inv]
  refine ⟨?_,h'⟩
  by_contra hbad
  rw [integral_undef hbad] at h'
  exact (show 0 < r ^ (-s) * Gamma s by positivity).ne h'

/-- The scalar power of the Laplacian in §2.1. -/
theorem fractional_power (h1 : α < 1) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-α/2) * exp (-(r*t))) (Ioi 0) ∧
    (Gamma (1-α/2))⁻¹ * (∫ t : ℝ in Ioi 0, t ^ (-α/2) * exp (-(r*t))) =
      r ^ (-1 + α/2) := by
  have hs : 0 < 1 - α/2 := by linarith
  obtain ⟨hi,h⟩ := laplace hs hr
  rw [show 1 - α/2 - 1 = -α/2 by ring] at hi h
  refine ⟨hi, ?_⟩
  rw [h, show -(1-α/2) = -1 + α/2 by ring, mul_comm _ (Gamma _),
    inv_mul_cancel_left₀ (Gamma_pos_of_pos hs).ne']

/-- The ordinary planar heat kernel of §6.2(a). -/
def heat (t : ℝ) (z : Point) : ℝ :=
  (4 * π * t)⁻¹ * exp (-(Kernel.radius z ^ 2 / (4*t)))

theorem radius_sq (z : Point) : Kernel.radius z ^ 2 = z.1^2 + z.2^2 :=
  Real.sq_sqrt (by positivity)

theorem heat_mass (ht : 0 < t) : Integrable (heat t) ∧ (∫ z, heat t z) = 1 := by
  let g := fun x : ℝ ↦ exp (-((4*t)⁻¹) * x^2)
  have he : heat t = fun z : Point ↦ (4 * π * t)⁻¹ * (g z.1 * g z.2) := by
    funext z
    unfold heat g
    rw [radius_sq, ← Real.exp_add]
    congr 2
    ring
  have h : (∫ z, heat t z) = 1 := by
    rw [he, integral_const_mul, Measure.volume_eq_prod ℝ ℝ, integral_prod_mul g g,
      ← sq, show (∫ x, g x) = _ from integral_gaussian ((4*t)⁻¹),
      Real.sq_sqrt (by positivity), div_inv_eq_mul, show π * (4*t) = 4 * π * t by ring,
      inv_mul_cancel₀ (by positivity)]
  refine ⟨?_, h⟩
  by_contra hbad
  rw [integral_undef hbad] at h
  exact zero_ne_one h

/-- The exact coefficient of the planar Riesz potential, §2.1 and §6.2(a). -/
def coefficient (α : ℝ) : ℝ :=
  4 ^ (α/2 - 1) * Gamma (α/2) / (π * Gamma (1-α/2))

theorem coefficient_pos (hα : 0 < α) (h1 : α < 1) : 0 < coefficient α := by
  have : 0 < 1 - α/2 := by linarith
  unfold coefficient
  positivity

theorem planar_potential (hα : 0 < α) {z : Point} (hz : z ≠ 0) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-α/2) * heat t z) (Ioi 0) ∧
    (Gamma (1-α/2))⁻¹ * (∫ t : ℝ in Ioi 0, t ^ (-α/2) * heat t z) =
      coefficient α * Kernel.radius z ^ (-α) := by
  have hr := Kernel.radius_pos hz
  have hR : 0 < Kernel.radius z ^ 2 / 4 := by positivity
  have hi := inverted_laplace (show 0 < α/2 by positivity) hR
  have h : (∫ t : ℝ in Ioi 0, t ^ (-α/2) * heat t z) =
      (4*π)⁻¹ * ((Kernel.radius z ^ 2 / 4) ^ (-(α/2)) * Gamma (α/2)) := by
    rw [← hi.2, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro t ht
    have ht' : 0 < t := ht
    dsimp only
    rw [heat, Real.rpow_sub_one ht'.ne', neg_div,
      show Kernel.radius z ^ 2 / 4 / t = Kernel.radius z ^ 2 / (4*t) by ring]
    ring
  refine ⟨?_, ?_⟩
  · by_contra hbad
    rw [integral_undef hbad] at h
    have hp : 0 < (4*π)⁻¹ * ((Kernel.radius z ^ 2 / 4) ^ (-(α/2)) * Gamma (α/2)) := by
      positivity
    exact hp.ne h
  · rw [h, Real.div_rpow (sq_nonneg _) (by norm_num),
      ← Real.rpow_natCast_mul hr.le, Nat.cast_ofNat,
      show 2 * -(α/2) = -α by ring,
      Real.rpow_neg (show (0:ℝ) ≤ 4 by norm_num),
      div_inv_eq_mul, coefficient, Real.rpow_sub_one (by norm_num : (4:ℝ) ≠ 0)]
    ring

/-- The constant that must be removed from the small-time potential on
the torus before dividing by Γ(1 − α/2). -/
theorem small_time_constant (h1 : α < 1) :
    (∫ t : ℝ in Ioo 0 1, t ^ (-α/2) * ((2*π)^2)⁻¹) =
      ((2*π)^2)⁻¹ / (1-α/2) := by
  rw [integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by linarith)),
    Real.one_rpow, Real.zero_rpow (by linarith), sub_zero, show -α/2 + 1 = 1-α/2 by ring]
  ring


/-- The integer mode k corresponds to the angular frequency k, with no
further factor of 2π in its eigenvalue. -/
def energy (k : Mode) : ℝ := (k.1 : ℝ)^2 + (k.2 : ℝ)^2

theorem energy_pos {k : Mode} (hk : k ≠ 0) : 0 < energy k := by
  rcases eq_or_ne k.1 0 with hx|hx
  · have hy : k.2 ≠ 0 := by intro h; exact hk (Prod.ext hx h)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (by exact_mod_cast hy))
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (by exact_mod_cast hx)) (sq_nonneg _)

/-- Fourier response after removing the constant heat mode. -/
def response (k : Mode) (t : ℝ) : ℝ := if k = 0 then 0 else exp (-(energy k*t))

theorem symbol_eq (h1 : α < 1) (k : Mode) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-α/2) * response k t) (Ioi 0) ∧
    (Gamma (1-α/2))⁻¹ * (∫ t : ℝ in Ioi 0, t ^ (-α/2) * response k t) = symbol α k := by
  by_cases hk : k = 0
  · simp [hk, response, symbol]
  · simpa only [response, symbol, ite_eq_right hk, energy] using fractional_power h1 (energy_pos hk)

theorem phase_periodic (k : Mode) : Periodic (Shift.phase k) := by
  intro z j
  unfold Shift.phase
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨-(k.1*j.1+k.2*j.2), ?_⟩
  simp only [lattice, Prod.fst_add, Prod.snd_add]
  push_cast
  ring

/-- Gaussian transform at the angular frequencies of in:eq, with ordinary
area on the plane. The factor (2π)⁻² only enters on passing to cell coefficients. -/
theorem heat_transform (ht : 0 < t) (k : Mode) :
    Integrable (fun z ↦ (heat t z : ℂ) * Shift.phase k z) ∧
    (∫ z, (heat t z : ℂ) * Shift.phase k z) = (exp (-(energy k * t)) : ℂ) := by
  let b : ℂ := ↑((4*t)⁻¹)
  have hb : 0 < b.re := by simp [b]; positivity
  have hbn : b ≠ 0 := by intro he; rw [he, Complex.zero_re] at hb; exact lt_irrefl _ hb
  let g := fun (n : ℤ) (x : ℝ) ↦ Complex.exp (Complex.I * (-n) * x) *
    Complex.exp (-b * x ^ 2)
  have he : (fun z ↦ (heat t z : ℂ) * Shift.phase k z) =
      (fun z : Point ↦ (↑(4*π*t : ℝ) : ℂ)⁻¹ * (g k.1 z.1 * g k.2 z.2)) := by
    funext z
    simp only [heat, radius_sq, Shift.phase, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_exp, g, b]
    rw [mul_assoc, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have heq : (∫ z, (heat t z : ℂ) * Shift.phase k z) = (exp (-(energy k * t)) : ℂ) := by
    rw [he, integral_const_mul, Measure.volume_eq_prod ℝ ℝ, integral_prod_mul (g k.1) (g k.2)]
    unfold g
    rw [fourierIntegral_gaussian hb, fourierIntegral_gaussian hb,
      mul_mul_mul_comm, ← Complex.cpow_add _ _ (div_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hbn),
      show (1:ℂ)/2 + 1/2 = 1 by norm_num, Complex.cpow_one,
      ← Complex.exp_add, ← mul_assoc]
    have hfac : (↑(4*π*t : ℝ) : ℂ)⁻¹ * ((π : ℂ) / b) = 1 := by
      unfold b
      rw [Complex.ofReal_inv, div_inv_eq_mul, ← Complex.ofReal_mul,
        show π * (4*t) = 4*π*t by ring, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity))]
    rw [hfac, one_mul, Complex.ofReal_exp]
    congr 1
    unfold energy b
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  refine ⟨?_,heq⟩
  by_contra hh
  rw [integral_undef hh] at heq
  exact (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') heq.symm

section Periodization

local instance planeHaar : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  infer_instance

local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

private def base : Set Point := Ico (-π) π ×ˢ Ico (-π) π

private def tile (j : Mode) : Set Point := (· + lattice j) '' base

private theorem base_measurable : MeasurableSet base := measurableSet_Ico.prod measurableSet_Ico

private theorem base_eq : base =ᵐ[volume] cell := by
  rw [cell, Icc_prod_eq, Measure.volume_eq_prod ℝ ℝ]
  exact Measure.set_prod_ae_eq Ico_ae_eq_Icc Ico_ae_eq_Icc

private theorem tile_measurable (j : Mode) : MeasurableSet (tile j) :=
  (measurableEmbedding_addRight _).measurableSet_image' base_measurable

private theorem tile_cover : ⋃ j, tile j = univ := by
  apply eq_univ_of_forall
  intro x
  let w := Gsqg.Quotient.project x
  let y := Gsqg.Quotient.rep w
  have hy : y ∈ base := by
    have hb (a : Gsqg.Quotient.Circle) :
        (AddCircle.equivIco (2 * π) (-π) a).val ∈ Ico (-π) π := by
      simpa only [show -π + 2 * π = π by ring] using
        (AddCircle.equivIco (2 * π) (-π) a).property
    exact ⟨hb w.1, hb w.2⟩
  have he : Gsqg.Quotient.project x = Gsqg.Quotient.project y :=
    (Gsqg.Quotient.project_rep w).symm
  obtain ⟨j,hj⟩ := (Gsqg.Quotient.project_eq_iff x y).mp he
  exact mem_iUnion.mpr ⟨j,y,hy,(sub_eq_iff_eq_add'.mp hj.symm).symm⟩

private theorem disjoint_tiles : Pairwise (Function.onFun Disjoint tile) := by
  intro j l hne
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  have hp := congrArg Gsqg.Quotient.project he
  simp only [map_add, Gsqg.Quotient.project_lattice, add_zero] at hp
  have hi {a b : ℝ} (ha : a ∈ Ico (-π) π) (hb : b ∈ Ico (-π) π)
      (h : (a : Gsqg.Quotient.Circle) = (b : Gsqg.Quotient.Circle)) : a = b := by
    have hb' : -π + 2*π = π := by ring
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := 2*π) (a := -π)
      (by rwa [hb']) (by rwa [hb'])).mp h
  have hxy : y = x := Prod.ext (hi hy.1 hx.1 (congrArg Prod.fst hp))
    (hi hy.2 hx.2 (congrArg Prod.snd hp))
  rw [hxy] at he
  have heq := add_left_cancel he
  apply hne
  have hc {n m : ℤ} (h : 2 * π * n = 2 * π * m) : m = n := by
    exact_mod_cast (mul_left_cancel₀ Real.two_pi_pos.ne' h).symm
  exact Prod.ext (hc (congrArg Prod.fst heq)) (hc (congrArg Prod.snd heq))

private theorem tile_sum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Point → V}
    (hg : Integrable g) :
    HasSum (fun j : Mode ↦ ∫ z in cell, g (z + lattice j)) (∫ z, g z) := by
  have h := hasSum_integral_iUnion tile_measurable disjoint_tiles hg.integrableOn
  rw [tile_cover, setIntegral_univ] at h
  have he (j : Mode) : (∫ z in tile j, g z) = ∫ z in cell, g (z + lattice j) := by
    rw [tile, (measurePreserving_add_right volume (lattice j)).setIntegral_image_emb
      (measurableEmbedding_addRight _) g base, setIntegral_congr_set base_eq]
  simpa only [he] using h

/-- Unfolding a periodized integral, including the absolute summability
needed to interchange integration and the image sum. -/
theorem unfold_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : Point → E} (hF : Integrable F) :
    Summable (fun j : Mode ↦ ∫ z in cell, ‖F (z + lattice j)‖) ∧
    (∫ z in cell, ∑' j : Mode, F (z + lattice j)) = ∫ z, F z := by
  have hs := (tile_sum hF.norm).summable
  exact ⟨hs, ((integral_tsum_of_summable_integral_norm
    (fun j ↦ (hF.comp_add_right (lattice j)).integrableOn) hs).symm.trans (tile_sum hF).tsum_eq)⟩

/-- Periodization before subtracting the zero mode. -/
def torusHeat (t : ℝ) (z : Point) : ℝ := ∑' j, heat t (z + lattice j)

theorem torusHeat_periodic (t : ℝ) : Periodic (torusHeat t) := by
  intro x j
  have he (l : Mode) : lattice (j + l) = lattice j + lattice l := by
    ext <;> simp [lattice, mul_add]
  unfold torusHeat
  simpa only [Equiv.coe_addLeft, he, add_assoc] using
    (Equiv.addLeft j).tsum_eq (fun l ↦ heat t (x + lattice l))

theorem torusHeat_mass (ht : 0 < t) :
    IntegrableOn (torusHeat t) cell ∧ (∫ z in cell, torusHeat t z) = 1 := by
  have h := (unfold_integral (heat_mass ht).1).2.trans (heat_mass ht).2
  refine ⟨?_,h⟩
  by_contra hbad
  exact zero_ne_one ((integral_undef hbad).symm.trans h)

/-- The torus heat coefficients are normalized by area. -/
theorem torusHeat_fourier (ht : 0 < t) (k : Mode) :
    fourier (torusHeat t) k =
      (((2*π)^2)⁻¹ : ℝ) • (exp (-(energy k * t)) : ℂ) := by
  obtain ⟨hi,htf⟩ := heat_transform ht k
  have h := (unfold_integral hi).2.trans htf
  have he (z : Point) : (∑' j : Mode, (heat t (z + lattice j) : ℂ) *
      Shift.phase k (z + lattice j)) = (torusHeat t z : ℂ) * Shift.phase k z := by
    simp_rw [phase_periodic k z]
    rw [tsum_mul_right, torusHeat, Complex.ofReal_tsum]
  simp_rw [he] at h
  exact congrArg (fun b : ℂ ↦ (((2*π)^2)⁻¹ : ℝ) • b) h

theorem phase_norm (k : Mode) (z : Point) : ‖Shift.phase k z‖ = 1 := by
  rw [Shift.phase, Complex.norm_exp]
  simp

/-- A constant subtracted from the heat kernel removes exactly its zero mode. -/
def centered (t : ℝ) (z : Point) : ℝ := torusHeat t z - ((2*π)^2)⁻¹

theorem centered_fourier (ht : 0 < t) (k : Mode) :
    fourier (centered t) k = (((2*π)^2)⁻¹ : ℝ) • (response k t : ℂ) := by
  let c := ((2*π)^2)⁻¹
  have h₁ : IntegrableOn (fun z ↦ (torusHeat t z : ℂ) * Shift.phase k z) cell := by
    refine (torusHeat_mass ht).1.norm.mono' ?_ (.of_forall fun z ↦ ?_)
    · exact (torusHeat_mass ht).1.ofReal.aestronglyMeasurable.mul
        (Shift.continuous_phase k).aestronglyMeasurable
    · simp [phase_norm]
  have h₂ : IntegrableOn (fun z ↦ (c : ℂ) * Shift.phase k z) cell :=
    (continuous_const.mul (Shift.continuous_phase k)).continuousOn.integrableOn_compact isCompact_Icc
  have htf := torusHeat_fourier ht k
  change c • (∫ z in cell, (torusHeat t z : ℂ) * Shift.phase k z) = _ at htf
  change c • (∫ z in cell, ((torusHeat t z - c : ℝ) : ℂ) * Shift.phase k z) = _
  simp_rw [Complex.ofReal_sub, sub_mul]
  rw [integral_sub h₁ h₂, integral_const_mul, smul_sub, htf]
  by_cases hk : k = 0
  · have hm : volume.real cell = (2 * π) ^ 2 := by
      rw [cell, Icc_prod_eq, Measure.volume_eq_prod, measureReal_def, Measure.prod_prod,
        ENNReal.toReal_mul, ← measureReal_def, Real.volume_real_Icc, max_eq_left
          (by linarith [Real.pi_pos])]
      ring
    have he : ∫ z in cell, Shift.phase 0 z = ((2 * π : ℝ) ^ 2 : ℝ) := by
      simp only [Shift.phase, Prod.fst_zero, Prod.snd_zero, Int.cast_zero, zero_mul, add_zero,
        Complex.ofReal_zero, mul_zero, Complex.exp_zero, setIntegral_const, hm]
      simp
    rw [hk, he, show energy 0 = 0 by simp [energy], response]
    simp [c, Real.pi_ne_zero]
  · rw [Shift.integral_phase hk, mul_zero, smul_zero, sub_zero, response, ite_eq_right hk]

end Periodization

end Gsqg.HeatKernel

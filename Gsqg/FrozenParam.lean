module

public import Gsqg.FrozenProjection
public import Gsqg.FrozenAnalytic
public import Gsqg.Dispersion
public import Mathlib.Analysis.Analytic.Constructions

@[expose] public section

/-!
# Dependence of the frozen operators on frequency and shear

Section 2.4(iii). The shear parameter extends over the entire real line.
For nonnegative normalized test vectors a lower bound on the overlap with
the profile turns pointwise estimates for the differentiated kernel into
lower bounds for the quadratic form of the operator derivative.
-/

noncomputable section
open MeasureTheory Set Filter Gsqg.Weighted Gsqg.WeightedBlock
open scoped InnerProductSpace ComplexConjugate Topology ContDiff BoundedContinuousFunction

namespace Gsqg.FrozenParam

variable (F : Front) {α κ ρ : ℝ}

def coordinate : Weighted.Field F where
  value := id
  measurable := measurable_id
  C := 5/4
  nonneg := by norm_num
  bound := fun x hx => by
    change |x| ≤ _
    rw [abs_of_nonneg (by linarith [(slab F hx).1] : 0 ≤ x)]
    exact (slab F hx).2

def shear : H F →L[ℂ] H F := mult F (coordinate F)

theorem shear_bounds (f : H F) (hn : ‖f‖ = 1) :
    3/4 ≤ Coercivity.form (shear F) f ∧ Coercivity.form (shear F) f ≤ 5/4 := by
  have hh (a : ℝ) : (∫ x, a * ‖f x‖ ^ 2 ∂μ F) = a := by
    rw [integral_const_mul, ← norm_sq_integral, hn, one_pow, mul_one]
  constructor
  · simpa [hn, shear] using mult_lower F (coordinate F)
      (c := 3/4) (fun _ hx => (slab F hx).1) f
  · rw [shear, mult_form, ← hh (5/4)]
    apply integral_mono_ae (mult_integrable F _ f) ((sq_integrable F f).const_mul _)
    filter_upwards [ae_plus F] with x hx
    exact mul_le_mul_of_nonneg_right (slab F hx).2 (sq_nonneg _)

theorem mult_decomposition (G : Kernel) (B : ℝ) :
    mult F (field F G B) = mult F (field F G 0) + B • shear F := by
  apply ContinuousLinearMap.ext
  intro f
  change mult F (field F G B) f = mult F (field F G 0) f + B • mult F (coordinate F) f
  apply Lp.ext
  filter_upwards [mult_ae F (field F G B) f, mult_ae F (field F G 0) f,
    mult_ae F (coordinate F) f, Lp.coeFn_smul B (mult F (coordinate F) f),
    Lp.coeFn_add (mult F (field F G 0) f) (B • mult F (coordinate F) f)] with x h h₀ hc hs ha
  rw [ha, Pi.add_apply, hs, Pi.smul_apply, h, h₀, hc, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  simp only [field, coordinate, id_eq, smul_eq_mul, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_zero]
  ring

/-- The real part of the weighted integral is exactly the real overlap. -/
theorem overlap (v : H F) :
    (⟪profile F, v⟫_ℂ).re = ∫ x, (mulProfile F v x).re ∂μ F := by
  change RCLike.re ⟪profile F, v⟫_ℂ = _
  rw [L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) (profile F) v)]
  apply integral_congr_ae
  filter_upwards [profile_ae F] with x hx
  simp [RCLike.inner_apply, hx, mulProfile, mul_comm]

theorem form_comparison (A : BoundedKernel F) {c C : ℝ}
    (h : ∀ x ∈ plus F, ∀ y ∈ plus F, c ≤ (A.M (x,y)).re ∧ (A.M (x,y)).re ≤ C)
    (v : H F) (hv : Nonnegative F v) :
    c * (⟪profile F, v⟫_ℂ).re ^ 2 ≤ Coercivity.form (operator F A) v ∧
    Coercivity.form (operator F A) v ≤ C * (⟪profile F, v⟫_ℂ).re ^ 2 := by
  let a := fun x => (mulProfile F v x).re
  let w := fun z : ℝ × ℝ => a z.1 * a z.2
  have ha : Integrable a (μ F) := (weighted_L1 F v).re
  have hw : Integrable w ((μ F).prod (μ F)) := ha.mul_prod ha
  have hφ : ∀ᵐ x ∂μ F, 0 ≤ a x ∧ (mulProfile F v x).im = 0 := by
    filter_upwards [hv, ae_pos F] with x hx hp
    simp only [a, mulProfile, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      hx.2, mul_zero, zero_mul, sub_zero, add_zero]
    exact ⟨mul_nonneg hp.2.le hx.1, trivial⟩
  have hsq : (⟪profile F, v⟫_ℂ).re ^ 2 = ∫ z, w z ∂(μ F).prod (μ F) := by
    rw [overlap, sq]
    exact (integral_prod_mul a a).symm
  have hb : ∀ᵐ z ∂(μ F).prod (μ F),
      c * w z ≤ (pairing F A v v z).re ∧ (pairing F A v v z).re ≤ C * w z := by
    filter_upwards [ae_square F, Measure.quasiMeasurePreserving_fst.ae hφ,
      Measure.quasiMeasurePreserving_snd.ae hφ] with z hz hx hy
    have hn : 0 ≤ w z := mul_nonneg hx.1 hy.1
    have he : (pairing F A v v z).re = (A.M z).re * w z := by
      simp only [pairing, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        hx.2, hy.2, w, a]
      ring
    rw [he]
    exact ⟨mul_le_mul_of_nonneg_right (h _ hz.1 _ hz.2).1 hn,
      mul_le_mul_of_nonneg_right (h _ hz.1 _ hz.2).2 hn⟩
  change _ ≤ RCLike.re ⟪v, operator F A v⟫_ℂ ∧ RCLike.re ⟪v, operator F A v⟫_ℂ ≤ _
  rw [hsq, ← integral_const_mul, ← integral_const_mul, operator_pairing,
    ← integral_re (pairing_integrable F A v v)]
  exact ⟨integral_mono_ae (hw.const_mul c) (pairing_integrable F A v v).re
    (hb.mono fun _ h => h.1), integral_mono_ae (pairing_integrable F A v v).re
      (hw.const_mul C) (hb.mono fun _ h => h.2)⟩

def slope (α κ : ℝ) : ℝ →ᵇ ℝ := -deriv (FrozenKernel.Gmap α) κ

theorem slope_apply (h1 : α < 1) (hk : 0 < κ) (v : ℝ) :
    slope α κ v = -deriv (fun k => FrozenKernel.G α k v) κ := by
  let L := BoundedContinuousFunction.evalCLM ℝ (α := ℝ) (β := ℝ) v
  have hd := ((FrozenKernel.Gmap_smooth h1).contDiffAt (Ioi_mem_nhds hk)).differentiableAt
    (by simp)
  have he : (fun k => FrozenKernel.G α k v) =ᶠ[𝓝 κ] L ∘ FrozenKernel.Gmap α := by
    filter_upwards [Ioi_mem_nhds hk] with k hk' using (FrozenKernel.Gmap_apply h1 hk' v).symm
  rw [he.deriv_eq, (L.hasFDerivAt.comp_hasDerivAt κ hd.hasDerivAt).deriv]
  rfl

theorem slope_bounds (h1 : α < 1) (hk : 0 < κ) (hr : κ ≤ ρ) {x y : ℝ}
    (hx : x ∈ plus F) (hy : y ∈ plus F) :
    2 * (FrozenKernel.frequencyConstant α (3*ρ) * κ ^ (α-2)) ≤
      slope α κ (x-y) + slope α κ (x+y) ∧
    slope α κ (x-y) + slope α κ (x+y) ≤
      2 * (FrozenKernel.frequencyConstant α 0 * κ ^ (α-2)) := by
  have hs := separation F hx hy
  have hbd (v : ℝ) (h : |v| ≤ 3) : κ*|v| ≤ 3*ρ := by
    linarith [mul_le_mul_of_nonneg_left h hk.le]
  rw [slope_apply h1 hk, slope_apply h1 hk, two_mul, two_mul]
  refine ⟨add_le_add (FrozenKernel.G_frequency_lower h1 hk (hbd _ (by linarith [hs.1])))
    (FrozenKernel.G_frequency_lower h1 hk (hbd _ ?_)),
    add_le_add (FrozenKernel.G_frequency_upper h1 hk _).2
      (FrozenKernel.G_frequency_upper h1 hk _).2⟩
  rw [abs_of_nonneg (by linarith [hs.2.1] : 0 ≤ x+y)]
  linarith [hs.2.2]

open Dispersion

variable (ha : 0 < α) (h1 : α < 1)

def zeroKernel (ha : 0 < α) (h1 : α < 1) : Kernel :=
  ⟨FrozenKernel.G α 0, FrozenKernel.G_continuous ha h1 le_rfl, FrozenKernel.G_even α 0⟩

/-- The physical K and D are the cases s = −1 and s = 1. The input is
(κ,B), with the extension in B used at the zero-shear boundary. -/
def family (ha : 0 < α) (h1 : α < 1) (s : ℝ) (p : ℝ × ℝ) : H F →L[ℂ] H F :=
  mult F (field F (zeroKernel ha h1) 0) + p.2 • shear F -
    kernelMap F s (FrozenKernel.Gmap α p.1)

theorem family_physical (r : Regime) (s : ℝ) :
    family F r.hα r.h1 s (r.κ, r.B) =
      difference F (U F (physical r)) (kernel F (physical r).G s) := by
  have hi : input r.hα r.h1 r.hB r.κ = physical r := by
    unfold input
    congr 1
    simp [regime, r.hk]
  rw [family, kernelMap_physical (ha := r.hα) (h1 := r.h1) (hb := r.hB) F s r.hk, hi,
    ← mult_decomposition]
  rfl

theorem family_analytic (s : ℝ) {p : ℝ × ℝ} (hk : 0 < p.1) :
    AnalyticAt ℝ (family F ha h1 s) p := by
  have hg : AnalyticAt ℝ (fun p : ℝ × ℝ => FrozenKernel.Gmap α p.1) p :=
    (FrozenKernel.Gmap_analytic h1 p.1 hk).comp analyticAt_fst
  exact (analyticAt_const.add (analyticAt_snd.smul analyticAt_const)).sub
    (((kernelMap F s).analyticAt _).comp hg)

theorem family_deriv_shear (s κ B : ℝ) :
    HasDerivAt (fun b => family F ha h1 s (κ,b)) (shear F) B := by
  have he := (((hasDerivAt_id' B).smul_const (shear F)).const_add
    (mult F (field F (zeroKernel ha h1) 0))).sub_const (kernelMap F s (FrozenKernel.Gmap α κ))
  rw [one_smul] at he
  exact he

theorem family_deriv_freq (s B : ℝ) (hk : 0 < κ) :
    HasDerivAt (fun k => family F ha h1 s (k,B)) (kernelMap F s (slope α κ)) κ := by
  have hd := (FrozenKernel.Gmap_analytic h1 κ hk).differentiableAt.hasDerivAt
  have he := ((kernelMap F s).hasFDerivAt.comp_hasDerivAt κ hd).const_sub
    (mult F (field F (zeroKernel ha h1) 0) + B • shear F)
  rw [slope, map_neg]
  exact he

theorem shear_form_deriv (s κ B : ℝ) (v : H F) (hn : ‖v‖ = 1) :
    3/4 ≤ Coercivity.form (deriv (fun b => family F ha h1 s (κ,b)) B) v ∧
    Coercivity.form (deriv (fun b => family F ha h1 s (κ,b)) B) v ≤ 5/4 := by
  rw [(family_deriv_shear F ha h1 s κ B).deriv]
  exact shear_bounds F v hn

/-- The two-sided frequency slope estimate in (fr:D)(iii), in operator
form before substitution into the simple-eigenvalue derivative law. -/
theorem frequency_form_deriv (B : ℝ) (hk : 0 < κ) (hr : κ ≤ ρ)
    (v : H F) (hn : ‖v‖ = 1) (hv : Nonnegative F v) (ho : 1/2 ≤ (⟪profile F, v⟫_ℂ).re) :
    FrozenKernel.frequencyConstant α (3*ρ) / 2 * κ ^ (α-2) ≤
      Coercivity.form (deriv (fun k => family F ha h1 1 (k,B)) κ) v ∧
    Coercivity.form (deriv (fun k => family F ha h1 1 (k,B)) κ) v ≤
      2 * FrozenKernel.frequencyConstant α 0 * κ ^ (α-2) := by
  rw [(family_deriv_freq F ha h1 1 B hk).deriv, kernelMap_apply]
  have h := form_comparison F (liftKernel F 1 (slope α κ))
    (c := 2 * (FrozenKernel.frequencyConstant α (3*ρ) * κ ^ (α-2)))
    (C := 2 * (FrozenKernel.frequencyConstant α 0 * κ ^ (α-2)))
    (fun x hx y hy => by
      simpa only [liftKernel, Complex.ofReal_re, one_mul] using slope_bounds F h1 hk hr hx hy) v hv
  have hu : (⟪profile F, v⟫_ℂ).re ≤ 1 := by
    have he := re_inner_le_norm (𝕜 := ℂ) (profile F) v
    rwa [unit, hn, one_mul] at he
  have hp : 0 ≤ κ ^ (α-2) := Real.rpow_nonneg hk.le _
  constructor
  · apply le_trans _ h.1
    have hc := FrozenKernel.frequencyConstant_pos h1 (3*ρ)
    have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) ho 2)
      (show 0 ≤ 2 * (FrozenKernel.frequencyConstant α (3*ρ) * κ ^ (α-2)) by positivity)
    linarith only [he]
  · apply h.2.trans
    have hc := FrozenKernel.frequencyConstant_pos h1 0
    rw [mul_assoc 2 (FrozenKernel.frequencyConstant α 0)]
    exact mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by linarith only [ho]) hu)

end Gsqg.FrozenParam

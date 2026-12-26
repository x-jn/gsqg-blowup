module

public import Gsqg.Parseval
public import Gsqg.Plane.PeriodicReplica
public import Gsqg.Plane.Exterior.Coordinates

/-!
# Concentration of compact profiles on the periodic cell

The angular Fourier multiplier of the operator b ↦ b − δ² Δb is
1 + δ² |k|². Parseval for this single field controls the inhomogeneous
Sobolev energy for all orders s ≤ 2. The physical support contributes
a factor δ² to the integral, uniformly over the trial family.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Real Topology

namespace Gsqg.Plane.Torus

namespace Sobolev

variable {δ s : ℝ} {b : Field}

/-- Second directional derivative in the angular chart. -/
def second (b : Field) (v : Point) : Field :=
  fun x => fderiv ℝ (fun y => fderiv ℝ b y v) x v

theorem second_smooth (hb : SmoothPeriodic b) (v : Point) :
    SmoothPeriodic (second b v) :=
  Decay.smooth_periodic_deriv (Decay.smooth_periodic_deriv hb v) v

theorem second_value (hb : SmoothPeriodic b) (v x : Point) :
    second b v x = iteratedFDeriv ℝ 2 b x (fun _ => v) := by
  have hd := hb.1.differentiable_iteratedFDeriv (m := 1) (by simp) x
  rw [hd.iteratedFDeriv_succ_apply_left']
  simp only [iteratedFDeriv_one_apply, second]
  rfl

def modified (δ : ℝ) (b : Field) : Field :=
  fun x => b x - (δ^2 • (fun y => second b (1,0) y + second b (0,1) y)) x

theorem modified_continuous (hb : SmoothPeriodic b) (δ : ℝ) :
    Continuous (modified δ b) :=
  hb.1.continuous.sub (((second_smooth hb (1,0)).1.continuous.add
    (second_smooth hb (0,1)).1.continuous).const_smul (δ ^ 2))

theorem modified_fourier (hb : SmoothPeriodic b) (δ : ℝ) (k : Mode) :
    Gsqg.fourier (modified δ b) k =
      ((1 + δ^2 * ((k.1 : ℝ)^2 + (k.2 : ℝ)^2) : ℝ) : ℂ) * Gsqg.fourier b k := by
  have hx := (second_smooth hb (1,0)).1.continuous
  have hy := (second_smooth hb (0,1)).1.continuous
  have hf := Decay.smooth_periodic_deriv hb (1,0)
  have hg := Decay.smooth_periodic_deriv hb (0,1)
  have hp : Continuous ((δ^2) • (fun y => second b (1,0) y + second b (0,1) y)) :=
    (hx.add hy).const_smul (δ^2)
  unfold modified
  rw [Parseval.fourier_sub hb.1.continuous hp,
    Rescale.fourier_smul, FourierDeriv.fourier_add hx hy]
  unfold second
  rw [FourierDeriv.fourier_fst (hf.1.of_le (by simp)) hf.2,
    FourierDeriv.fourier_snd (hg.1.of_le (by simp)) hg.2,
    FourierDeriv.fourier_fst (hb.1.of_le (by simp)) hb.2,
    FourierDeriv.fourier_snd (hb.1.of_le (by simp)) hb.2]
  have hi (x z : ℂ) : Complex.I * x * (Complex.I * x * z) = -(x^2) * z := by
    rw [show Complex.I * x * (Complex.I * x * z) = Complex.I^2 * (x^2) * z by ring,
      Complex.I_sq]
    ring
  rw [hi, hi]
  push_cast
  ring

theorem weight_bound (hs : s ≤ 2) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) :
    (1 + r)^s ≤ (δ ^ (max s 0))⁻¹ ^ 2 * (1 + δ^2 * r)^2 := by
  have hp : max s 0 ≤ 2 := max_le hs (by norm_num)
  have h : δ^2 * (1 + r) ≤ 1 + δ^2 * r := by nlinarith
  have h₁ := Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right hr) (le_max_left s 0)
  have h₂ := Real.rpow_le_rpow (by positivity) h (le_max_right s 0)
  have h₃ := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 1 + δ^2 * r by
    exact le_add_of_nonneg_right (by positivity)) hp
  rw [Real.mul_rpow (sq_nonneg _) (by positivity), ← Real.rpow_natCast_mul hδ.le,
    mul_comm (↑(2:ℕ) : ℝ), Real.rpow_mul_natCast hδ.le] at h₂
  rw [Real.rpow_two] at h₃
  rw [inv_pow, le_inv_mul_iff₀ (by positivity : 0 < (δ ^ max s 0)^2)]
  exact (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans (h₂.trans h₃)

theorem energy_bound (hb : SmoothPeriodic b) (hs : s ≤ 2) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    Summable (Replica.energy s b) ∧
      (2 * π)^2 * (∑' k, Replica.energy s b k) ≤
        (δ ^ (max s 0))⁻¹ ^ 2 * ∫ x in cell, modified δ b x ^ 2 := by
  have hsum := (Parseval.parseval (modified_continuous hb δ)).mul_left
    ((δ ^ (max s 0))⁻¹ ^ 2)
  have hle (k : Mode) : Replica.energy s b k ≤
      (δ ^ (max s 0))⁻¹ ^ 2 * ‖Gsqg.fourier (modified δ b) k‖ ^ 2 := by
    rw [Replica.energy, add_assoc, modified_fourier hb, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (weight_bound hs hδ hδ₁ (by positivity)) (sq_nonneg _)
  have he : Summable (Replica.energy s b) := hsum.summable.of_nonneg_of_le
    (fun k => by unfold Replica.energy; positivity) hle
  refine ⟨he, (mul_le_mul_of_nonneg_left (hasSum_le hle he.hasSum hsum)
    (sq_nonneg _)).trans_eq ?_⟩
  field_simp

variable {S B A : ℝ} {q : Data}

theorem cell_unique : UniqueDiffOn ℝ cell := by
  rw [cell, ← Icc_prod_Icc]
  have hu := uniqueDiffOn_Icc (neg_lt_self Real.pi_pos)
  exact hu.prod hu

def chart (δ : ℝ) : Point →L[ℝ] E := δ⁻¹ • Local.L.toContinuousLinearMap

theorem second_bound (hb : SmoothPeriodic b) (hA : 0 < A)
    (hf : ∀ x ∈ cell, b x = A * q (δ⁻¹ • Local.L x))
    (hδ : 0 < δ) {x : Point} (hx : x ∈ cell) {v : Point} (hv : ‖v‖ = 1) :
    δ^2 * ‖second b v x‖ ≤
      4 * A * ‖iteratedFDeriv ℝ 2 (q : E → ℝ) (δ⁻¹ • Local.L x)‖ := by
  let g := (q : E → ℝ) ∘ chart δ
  have he : EqOn b (A • g) cell := fun y hy => hf y hy
  have hg : ContDiff ℝ 2 g := (q.smooth 2).comp (chart δ).contDiff
  have hd : ContDiffAt ℝ ((2 : ℕ) : WithTop ℕ∞) b x :=
    (hb.1.of_le (by simp)).contDiffAt
  have hga : ContDiffAt ℝ ((2 : ℕ) : WithTop ℕ∞) (A • g) x :=
    (hg.const_smul A).contDiffAt
  have heq := iteratedFDerivWithin_congr (𝕜 := ℝ) he hx 2
  rw [iteratedFDerivWithin_eq_iteratedFDeriv cell_unique hd hx,
    iteratedFDerivWithin_eq_iteratedFDeriv cell_unique hga hx,
    iteratedFDeriv_const_smul_apply (i := 2) hg.contDiffAt] at heq
  have hlin : ‖chart δ v‖ ≤ 2 * δ⁻¹ := by
    change ‖δ⁻¹ • Local.L v‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (Exterior.norm_L_upper v)
      (by positivity : 0 ≤ δ⁻¹)).trans_eq (by rw [hv]; ring)
  rw [second_value hb, heq]
  unfold g
  rw [(chart δ).iteratedFDeriv_comp_right (q.smooth 2) x (i := 2) (by simp)]
  simp only [smul_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, norm_smul,
    Real.norm_of_nonneg hA.le]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((iteratedFDeriv ℝ 2 (q : E → ℝ) (chart δ x)).le_opNorm (fun _ => chart δ v))
    hA.le) (sq_nonneg δ)).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hlin 2) (norm_nonneg _))
    hA.le) (sq_nonneg δ)).trans_eq ?_
  change δ ^ 2 * (A * (‖iteratedFDeriv ℝ 2 (q : E → ℝ) (δ⁻¹ • Local.L x)‖ *
    (2 * δ⁻¹) ^ 2)) = _
  field_simp
  ring

theorem pointwise (hb : SmoothPeriodic b) (hA : 0 < A)
    (hf : ∀ x ∈ cell, b x = A * q (δ⁻¹ • Local.L x))
    (hδ : 0 < δ) {x : Point} (hx : x ∈ cell) :
    ‖modified δ b x‖ ≤ A * ‖q (δ⁻¹ • Local.L x)‖ +
      8 * A * ‖iteratedFDeriv ℝ 2 (q : E → ℝ) (δ⁻¹ • Local.L x)‖ := by
  have h₁ := second_bound hb hA hf hδ hx (v := (1,0)) (by simp [Prod.norm_def])
  have h₂ := second_bound hb hA hf hδ hx (v := (0,1)) (by simp [Prod.norm_def])
  rw [modified, Pi.smul_apply]
  refine (norm_sub_le _ _).trans ?_
  rw [hf x hx, norm_mul, norm_smul, Real.norm_of_nonneg hA.le, Real.norm_of_nonneg (sq_nonneg δ)]
  refine add_le_add_right ((mul_le_mul_of_nonneg_left (norm_add_le _ _) (sq_nonneg δ)).trans ?_) _
  rw [mul_add]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem vanishes (hb : SmoothPeriodic b) (hA : 0 < A)
    (hf : ∀ x ∈ cell, b x = A * q (δ⁻¹ • Local.L x))
    (hδ : 0 < δ) (hq : ∀ y : E, S < ‖y‖ → q y = 0)
    {x : Point} (hx : x ∈ cell) (hx' : δ*S < ‖x‖) : modified δ b x = 0 := by
  have hy : S < ‖δ⁻¹ • Local.L x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), lt_inv_mul_iff₀ hδ]
    exact hx'.trans_le (Exterior.norm_L_lower x)
  have hz : (q : E → ℝ) =ᶠ[𝓝 (δ⁻¹ • Local.L x)] (fun _ : E => (0 : ℝ)) := by
    filter_upwards [(continuous_norm.tendsto (δ⁻¹ • Local.L x)).eventually_const_lt hy] with y h
    exact hq y h
  have hd := (hz.iteratedFDeriv ℝ 2).eq_of_nhds
  rw [iteratedFDeriv_const_of_ne (by decide : 2 ≠ 0)] at hd
  have he := pointwise hb hA hf hδ hx
  rw [hq _ hy, hd, Pi.zero_apply, norm_zero, norm_zero, mul_zero, mul_zero, add_zero] at he
  exact norm_le_zero_iff.mp he

theorem integral_bound (hb : SmoothPeriodic b) (hA : 0 < A)
    (hf : ∀ x ∈ cell, b x = A * q (δ⁻¹ • Local.L x))
    (hδ : 0 < δ) (hS : 0 < S) (hr : δ*S ≤ π)
    (hq : ∀ y : E, S < ‖y‖ → q y = 0)
    (hj : ∀ i : ℕ, i ≤ 2 → SchwartzMap.seminorm ℝ 0 i q ≤ B) :
    (∫ x in cell, modified δ b x ^ 2) ≤ (2 * (δ*S))^2 * (9 * A * B)^2 := by
  let r := δ*S
  let U := Icc ((-r,-r) : Point) (r,r)
  have hu : MeasurableSet U := measurableSet_Icc
  have hc : IsCompact U := isCompact_Icc
  have hr₀ : 0 < r := mul_pos hδ hS
  have hsub : U ⊆ cell := Icc_subset_Icc ⟨neg_le_neg hr, neg_le_neg hr⟩ ⟨hr,hr⟩
  have hzero (x : Point) (hx : x ∈ cell \ U) : modified δ b x ^ 2 = 0 := by
    have hout : δ*S < ‖x‖ := by
      by_contra! h
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff, abs_le, abs_le] at h
      exact hx.2 ⟨⟨h.1.1,h.2.1⟩,⟨h.1.2,h.2.2⟩⟩
    rw [vanishes hb hA hf hδ hq hx.1 hout, zero_pow (by decide : 2 ≠ 0)]
  have hvol : volume.real U = (2 * (δ*S))^2 := by
    rw [measureReal_def, show U = Icc (-r) r ×ˢ Icc (-r) r from (Icc_prod_Icc _ _ _ _).symm,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (neg_le_self hr₀.le))]
    unfold r
    ring
  have hi : IntegrableOn (fun x => modified δ b x ^ 2) U :=
    ((modified_continuous hb δ).pow 2).continuousOn.integrableOn_compact hc
  have hj' : IntegrableOn (fun _ : Point => (9 * A * B)^2) U :=
    continuous_const.continuousOn.integrableOn_compact hc
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Gradient.cell_compact.measurableSet
    hsub hzero, ← hvol, ← smul_eq_mul, ← setIntegral_const]
  apply setIntegral_mono_on hi hj' hu
  intro x hx
  have hu₀ := (SchwartzMap.norm_le_seminorm ℝ q (δ⁻¹ • Local.L x)).trans (hj 0 (by decide))
  have hu₂ := (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ q 2
    (δ⁻¹ • Local.L x)).trans (hj 2 le_rfl)
  have hle : ‖modified δ b x‖ ≤ 9*A*B := (pointwise hb hA hf hδ (hsub hx)).trans
    ((add_le_add (mul_le_mul_of_nonneg_left hu₀ hA.le)
      (mul_le_mul_of_nonneg_left hu₂ (by positivity))).trans_eq (by ring))
  rw [← sq_abs, ← Real.norm_eq_abs]
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

end Sobolev

/-- Exact area gain from placing any uniformly bounded profile inside one
period cell. The estimate includes the critical order s = 1 + α. -/
theorem sobolev_bound {α s N S B δ : ℝ} (hs : s ≤ 2) (hN : 0 < N) (hS : 0 < S)
    (hδ : 0 < δ) (hd : δ ≤ 1) (hr : δ*S ≤ π)
    (q : Data) (b : Field)
    (hq : ∀ y : E, S < ‖y‖ → q y = 0)
    (hj : ∀ i : ℕ, i ≤ 2 → SchwartzMap.seminorm ℝ 0 i q ≤ B)
    (hb : SmoothPeriodic b) (hf : ∀ x ∈ cell, b x = N * δ^α * q (δ⁻¹ • Local.L x)) :
    Summable (Replica.energy s b) ∧
      (2 * π)^2 * (∑' k, Replica.energy s b k) ≤
        (18 * N * S * B * δ^(1 + α - max s 0))^2 := by
  obtain ⟨h, hbound⟩ := Sobolev.energy_bound hb hs hδ hd
  have hi := Sobolev.integral_bound hb (by positivity : 0 < N * δ^α) hf hδ hS hr hq hj
  refine ⟨h, hbound.trans ((mul_le_mul_of_nonneg_left hi (sq_nonneg _)).trans_eq ?_)⟩
  rw [Real.rpow_sub hδ, Real.rpow_add hδ, Real.rpow_one]
  ring

/-- The radius S and jet bound B precede the choice of length δ. In
particular δ works simultaneously for every member of a trial family. -/
theorem sobolev_small {α s N S B ε : ℝ} (ha : 0 < α) (hu : α < 1)
    (hs : s < 1+α) (hN : 0 < N) (hS : 0 < S) (hB : 0 < B) (he : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ (q : Data) (b : Field),
      (∀ y : E, S < ‖y‖ → q y = 0) →
      (∀ i : ℕ, i ≤ 2 → SchwartzMap.seminorm ℝ 0 i q ≤ B) →
      SmoothPeriodic b → (∀ x ∈ cell, b x = N * δ^α * q (δ⁻¹ • Local.L x)) →
      Summable (Replica.energy s b) ∧ (2 * Real.pi)^2 * (∑' k, Replica.energy s b k) < ε^2 := by
  have hp : 0 < 1 + α - max s 0 := sub_pos.mpr (max_lt hs (by positivity))
  have hlim : Tendsto (fun δ : ℝ => 18 * N * S * B * δ^(1 + α - max s 0)) (𝓝 0) (𝓝 0) := by
    have hpow := (Real.continuousAt_rpow_const 0 _ (Or.inr hp.le)).tendsto
    simpa only [Real.zero_rpow hp.ne', mul_zero] using hpow.const_mul (18 * N * S * B)
  filter_upwards [eventually_mem_nhdsWithin,
    (eventually_le_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds,
    (eventually_le_nhds (div_pos Real.pi_pos hS)).filter_mono nhdsWithin_le_nhds,
    (hlim.eventually_lt_const he).filter_mono nhdsWithin_le_nhds] with δ hd hd₁ hr hl
  have hδ : 0 < δ := hd
  intro q b hq hj hb hf
  obtain ⟨h, hu'⟩ := sobolev_bound (by linarith : s ≤ 2) hN hS hδ hd₁
    ((le_div_iff₀ hS).mp hr) q b hq hj hb hf
  have hc : 0 < 18 * N * S * B * δ^(1 + α - max s 0) := by positivity
  exact ⟨h, hu'.trans_lt ((sq_lt_sq₀ hc.le he.le).mpr hl)⟩

end Gsqg.Plane.Torus

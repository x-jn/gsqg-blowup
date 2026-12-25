module

public import Gsqg.Dispersion
public import Gsqg.FrozenGround
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

/-!
# The critical frequency in Lemma 2.4

The bottom of the spectrum can be compared using a fixed test function.
On the low spectral branch we take the ground state at one of the two
frequencies. In particular, comparison of the eigenvalues does not require
differentiability of a selected eigenbasis.
-/

noncomputable section
open scoped InnerProductSpace Topology BoundedContinuousFunction
open Filter Set InnerProductSpace Gsqg.Coercivity Gsqg.Dispersion

namespace Gsqg.CriticalBand

section Rayleigh

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {D T : E →L[ℂ] E} {u : E} {b : ℝ}

theorem spectrum_nonempty (hu : ‖u‖ = 1) (hs : IsSelfAdjoint D) :
    (spectrum ℝ D).Nonempty := by
  have hun : u ≠ 0 := by intro h; simp [h] at hu
  let _ : Nontrivial E := ⟨u,0,hun⟩
  exact ContinuousFunctionalCalculus.spectrum_nonempty D hs

/-- Variational characterization valid even when the bottom of the real
spectrum is not an eigenvalue. -/
theorem le_inf_iff (hu : ‖u‖ = 1) (hs : IsSelfAdjoint D) :
    b ≤ sInf (spectrum ℝ D) ↔ ∀ x, b * ‖x‖^2 ≤ form D x := by
  have hn := spectrum_nonempty hu hs
  have hs' : b ≤ sInf (spectrum ℝ D) ↔ algebraMap ℝ (E →L[ℂ] E) b ≤ D := by
    rw [algebraMap_le_iff_le_spectrum hs]
    exact ⟨fun hb _ hx => hb.trans (csInf_le (spectrum.isCompact ℝ D).bddBelow hx),
      le_csInf hn⟩
  let S := D - algebraMap ℝ (E →L[ℂ] E) b
  have hS : IsSelfAdjoint S := hs.sub (by rw [Algebra.algebraMap_eq_smul_one]; simp [IsSelfAdjoint])
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hS
  have hform (x : E) : form S x = form D x - b * ‖x‖ ^ 2 := by
    rw [form, show S x = D x - (b : ℂ) • x by
      unfold S
      rw [Algebra.algebraMap_eq_smul_one, ← algebraMap_smul ℂ b (1 : E →L[ℂ] E)]
      rfl, inner_sub_right, inner_smul_right, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, norm_sq_eq_re_inner (𝕜 := ℂ)]
    rfl
  rw [hs', ContinuousLinearMap.le_def]
  change S.IsPositive ↔ _
  constructor
  · intro h x
    have hx : 0 ≤ form S x := h.re_inner_nonneg_right x
    rw [hform] at hx
    exact sub_nonneg.mp hx
  · intro h
    apply (ContinuousLinearMap.isPositive_iff_complex S).mpr
    intro x
    refine ⟨hsym.coe_re_inner_apply_self x,?_⟩
    rw [hsym.apply_clm]
    change 0 ≤ form S x
    rw [hform]
    exact sub_nonneg.mpr (h x)

theorem inf_form (hu : ‖u‖ = 1) (hs : IsSelfAdjoint D) (x : E) :
    sInf (spectrum ℝ D) * ‖x‖ ^ 2 ≤ form D x :=
  (le_inf_iff hu hs).mp le_rfl x

theorem inf_variation (hu : ‖u‖ = 1) (hs : IsSelfAdjoint D) (ht : IsSelfAdjoint T) :
    |sInf (spectrum ℝ D) - sInf (spectrum ℝ T)| ≤ ‖D-T‖ := by
  have h {A B : E →L[ℂ] E} (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B) :
      sInf (spectrum ℝ A) - sInf (spectrum ℝ B) ≤ ‖A-B‖ := by
    rw [sub_le_comm, le_inf_iff hu hb]
    intro x
    linarith only [variation A B x, inf_form hu ha x]
  exact abs_sub_le_iff.mpr ⟨h hs ht, by rw [norm_sub_rev]; exact h ht hs⟩

omit [CompleteSpace E] in
/-- Differentiating a fixed quadratic test only needs the derivative
of the operator in norm. -/
theorem form_derivative {k : ℝ → E →L[ℂ] E} {a : ℝ}
    (hk : DifferentiableAt ℝ k a) (v : E) :
    HasDerivAt (fun x => form (k x) v) (form (deriv k a) v) a := by
  let L := Complex.reCLM ∘L (innerSL ℂ v).restrictScalars ℝ ∘L
    (ContinuousLinearMap.apply ℂ E v).restrictScalars ℝ
  exact L.hasFDerivAt.comp_hasDerivAt a hk.hasDerivAt

theorem inf_test_aux (hu : ‖u‖ = 1) (hs : IsSelfAdjoint D) :
    sInf (spectrum ℝ D) ≤ form D u := by
  simpa only [hu, one_pow, mul_one] using inf_form hu hs u

theorem zero_iff_aux (hu : ‖u‖ = 1) (hs : IsSelfAdjoint D) {g : ℝ}
    (hg : 0 < g) (ht : Gap D (innerSL ℂ u) g) :
    0 ∈ spectrum ℂ D ↔ sInf (spectrum ℝ D) = 0 := by
  have hm : ((sInf (spectrum ℝ D) : ℝ) : ℂ) ∈ spectrum ℂ D :=
    spectrum.algebraMap_mem ℂ ((spectrum.isCompact ℝ _).sInf_mem (spectrum_nonempty hu hs))
  constructor
  · intro hz
    have hmem : 0 ∈ spectrum ℝ D := by
      by_contra hi
      rw [spectrum.zero_notMem_iff] at hi
      exact (spectrum.zero_notMem_iff ℂ).mpr hi hz
    have hl := csInf_le (spectrum.isCompact ℝ _).bddBelow hmem
    exact ht.unique (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hs)
      (hl.trans_lt hg) hm hg (by simpa using hz)
  · intro hz
    rw [hz, Complex.ofReal_zero] at hm
    exact hm

end Rayleigh

open Weighted WeightedBlock FrozenParam FrozenKernel

variable {α B x y ρ : ℝ} {F : Front} (ha : 0 < α) (h1 : α < 1) (hb : 0 ≤ B)

/-- Continuity at all positive frequencies, including the region where
the simple mode has ceased to exist. -/
theorem m_continuous (F : Front) :
    ContinuousOn (fun t => m F (input ha h1 hb t)) (Ioi 0) := by
  intro t ht
  have hc := (physical_analytic ha h1 hb F).2 t ht
  apply ContinuousAt.continuousWithinAt
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) ?_
    (tendsto_iff_norm_sub_tendsto_zero.mp hc.continuousAt.tendsto)
  intro z
  rw [Real.norm_eq_abs]
  exact inf_variation (unit F) (D_sa F _) (D_sa F _)

/-- The kernel norm at high frequency tends to zero. -/
theorem signed_norm (F : Front) (hx : 0 < x) :
    ‖T F (input ha h1 hb x) 1‖ ≤ 2 * (g α * x ^ (α-1)) := by
  rw [← kernelMap_physical ha h1 hb F 1 hx]
  have hg : ‖Gmap α x‖ ≤ g α * x ^ (α-1) := by
    apply (BoundedContinuousFunction.norm_le (mul_pos (g_pos h1) (Real.rpow_pos_of_pos hx _)).le).mpr
    intro v
    rw [Gmap_apply h1 hx, Real.norm_eq_abs]
    exact G_high ha h1 hx v
  refine ((kernelMap F 1).le_opNorm _).trans (mul_le_mul ?_ hg (norm_nonneg _) (by norm_num))
  simpa only [abs_one, one_add_one_eq_two] using kernelMap_bound F 1

theorem m_lower (F : Front) (he : error α F.ε ≤ d₀ α) (hx : 0 < x) :
    4*d₀ α*(1+B) - 2 * (g α * x ^ (α-1)) ≤ m F (input ha h1 hb x) := by
  obtain ⟨_,_,_,_,hu⟩ := uniform_bounds ha h1
  let P := input ha h1 hb x
  have hl : ∀ v, 4*d₀ α*(1+B)*‖v‖^2 ≤ form (mult F (U F P)) v :=
    mult_lower F _ (U_lower F P (hu F he (regime ha h1 hb x) rfl))
  apply (le_inf_iff (unit F) (D_sa F P)).mpr
  intro v
  have ht : form (T F P 1) v ≤ (2 * (g α * x ^ (α-1))) * ‖v‖^2 := by
    have h := variation (T F P 1) 0 v
    rw [sub_zero, show form 0 v = 0 by simp [form], sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right (signed_norm ha h1 hb F hx) (sq_nonneg _))
  change _ ≤ (⟪v,mult F (U F P) v - T F P 1 v⟫_ℂ).re
  rw [inner_sub_right, Complex.sub_re, sub_mul]
  exact sub_le_sub (hl v) ht

theorem high_scale (ha : 0 < α) (h1 : α < 1) :
    ∃ R : ℝ, 0 < R ∧ ∀ t ≥ R, 2 * (g α * t ^ (α-1)) < 4*d₀ α := by
  have h := tendsto_rpow_neg_atTop (sub_pos.mpr h1)
  rw [show -(1-α) = α-1 by ring] at h
  have h' : Tendsto (fun t : ℝ => 2 * (g α * t ^ (α-1))) atTop (𝓝 0) := by
    simpa using (h.const_mul (g α)).const_mul 2
  have ht := h'.eventually (gt_mem_nhds (mul_pos (by norm_num : (0:ℝ) < 4) (d₀_pos ha h1)))
  obtain ⟨R,hR⟩ := eventually_atTop.1 ht
  exact ⟨max 1 R, zero_lt_one.trans_le (le_max_left ..),
    fun t ht => hR _ ((le_max_right ..).trans ht)⟩

theorem m_high (F : Front) (he : error α F.ε ≤ d₀ α) (hx : 0 < x)
    (hx' : 2 * (g α * x ^ (α-1)) < 4*d₀ α) :
    0 < m F (input ha h1 hb x) := by
  apply lt_of_lt_of_le _ (m_lower ha h1 hb F he hx)
  have hp := mul_nonneg (d₀_pos ha h1).le hb
  linarith

theorem m_low (F : Front) : ∀ᶠ t in 𝓝[>] 0, m F (input ha h1 hb t) < 0 := by
  filter_upwards [low_frequency (B := B) ha h1, self_mem_nhdsWithin] with t ht ht'
  apply m_negative
  simpa only [regime, ite_eq_left (show 0 < t from ht')] using ht

/-- A zero occurs at a frequency bounded above independently of B and F. -/
theorem first_zero (F : Front) (he : error α F.ε ≤ d₀ α) (hr : 0 < ρ)
    (hr' : 2 * (g α * ρ ^ (α-1)) < 4*d₀ α) :
    ∃ L ∈ Ioc 0 ρ, m F (input ha h1 hb L) = 0 := by
  obtain ⟨t,ht,ht'⟩ := ((m_low ha h1 hb F).and (Ioo_mem_nhdsGT hr)).exists
  have hh := m_high ha h1 hb F he hr hr'
  have hc := (m_continuous ha h1 hb F).mono
    (show Icc t ρ ⊆ Ioi 0 from fun _ hx => ht'.1.trans_le hx.1)
  obtain ⟨L,hL,hz⟩ := intermediate_value_Icc ht'.2.le hc (show (0 : ℝ) ∈ Icc _ _ from
    ⟨ht.le,hh.le⟩)
  exact ⟨L,⟨ht'.1.trans_le hL.1,hL.2⟩,hz⟩

/-- Integrated lower slope estimate with the singular power retained.
This will be applied twice, to a test function and to its negative. -/
theorem power_slope {f : ℝ → ℝ} {k : ℝ} (h1 : α < 1) (hx : 0 < x) (hxy : x ≤ y)
    (hf : ∀ t ∈ Icc x y, DifferentiableAt ℝ f t)
    (hd : ∀ t ∈ Icc x y, k * t ^ (α-2) ≤ deriv f t) :
    k / (1-α) * (x ^ (α-1) - y ^ (α-1)) ≤ f y - f x := by
  let p := fun t => f t + k / (1-α) * t ^ (α-1)
  have hp (t : ℝ) (ht : t ∈ Icc x y) :
      HasDerivAt p (deriv f t - k * t ^ (α-2)) t := by
    have ht' := hx.trans_le ht.1
    have h := (hf t ht).hasDerivAt.add
      ((Real.hasDerivAt_rpow_const (p := α-1) (Or.inl ht'.ne')).const_mul (k/(1-α)))
    rw [show α-1-1 = α-2 by ring, ← mul_assoc, show k / (1-α) * (α-1) = -k by
      rw [show α-1 = -(1-α) by ring, mul_neg, div_mul_cancel₀ _ (sub_pos.mpr h1).ne'],
      neg_mul, ← sub_eq_add_neg] at h
    exact h
  have hmono : MonotoneOn p (Icc x y) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc x y)
    · exact fun t ht => (hp t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hp t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hp t (interior_subset ht)).deriv]
      exact sub_nonneg.mpr (hd t (interior_subset ht))
  have hh := hmono (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy
  unfold p at hh
  linarith only [hh]

def lower (α ρ : ℝ) := frequencyConstant α (3*ρ) / 2 / (1-α)
def upper (α : ℝ) := 2 * frequencyConstant α 0 / (1-α)

theorem lower_pos (h1 : α < 1) (ρ : ℝ) : 0 < lower α ρ :=
  div_pos (div_pos (frequencyConstant_pos h1 _) zero_lt_two) (sub_pos.mpr h1)

theorem upper_pos (h1 : α < 1) : 0 < upper α :=
  div_pos (mul_pos zero_lt_two (frequencyConstant_pos h1 _)) (sub_pos.mpr h1)

theorem D_eq_family (F : Front) (hx : 0 < x) :
    D F (input ha h1 hb x) = family F ha h1 1 (x,B) := by
  have he : input ha h1 hb x = physical ⟨α,x,B,ha,h1,hx,hb⟩ := by
    unfold input
    congr 1
    simp [regime, hx]
  rw [he]
  exact (family_physical F ⟨α,x,B,ha,h1,hx,hb⟩ 1).symm

/-- Variation on a fixed, nonnegative, normalized test vector. Its overlap
with the profile, not a pointwise lower bound, gives the lower slope. -/
theorem test_comparison (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ ρ)
    (v : H F) (hn : ‖v‖ = 1) (hv : Nonnegative F v)
    (ho : 1/2 ≤ (⟪profile F, v⟫_ℂ).re) :
    lower α ρ * (x ^ (α-1) - y ^ (α-1)) ≤
        form (D F (input ha h1 hb y)) v - form (D F (input ha h1 hb x)) v ∧
    form (D F (input ha h1 hb y)) v - form (D F (input ha h1 hb x)) v ≤
        upper α * (x ^ (α-1) - y ^ (α-1)) := by
  let f := fun t => form (family F ha h1 1 (t,B)) v
  have hd (t : ℝ) (ht : t ∈ Icc x y) :
      HasDerivAt f (form (deriv (fun k => family F ha h1 1 (k,B)) t) v) t :=
    form_derivative (family_deriv_freq F ha h1 1 B (hx.trans_le ht.1)).differentiableAt v
  have hf (t : ℝ) (ht : t ∈ Icc x y) : DifferentiableAt ℝ f t := (hd t ht).differentiableAt
  have hs (t : ℝ) (ht : t ∈ Icc x y) :=
    frequency_form_deriv F ha h1 B (hx.trans_le ht.1) (ht.2.trans hy) v hn hv ho
  rw [D_eq_family ha h1 hb F hx, D_eq_family ha h1 hb F (hx.trans_le hxy)]
  constructor
  · apply power_slope h1 hx hxy hf
    intro t ht
    rw [(hd t ht).deriv]
    exact (hs t ht).1
  · have hl := power_slope (f := -f) (k := -(2 * frequencyConstant α 0)) h1 hx hxy
      (fun t ht => (hf t ht).neg) (by
        intro t ht
        rw [(hd t ht).neg.deriv, neg_mul]
        exact neg_le_neg (hs t ht).2)
    rw [neg_div, neg_mul, Pi.neg_apply, Pi.neg_apply] at hl
    change f y - f x ≤ 2 * frequencyConstant α 0 / (1-α) * _
    linarith only [hl]

/-- Elementary comparison used in 2.4(v), including equality at the
right endpoint. -/
theorem power_window (ha : 0 < α) (h1 : α < 1) (hx : 0 < x) (hxy : x ≤ y) :
    (1-α) * (x ^ (-(1-α)) * (1 - x/y)) ≤ x ^ (α-1) - y ^ (α-1) ∧
      x ^ (α-1) - y ^ (α-1) ≤ x ^ (-(1-α)) * (1 - x/y) := by
  have hy := hx.trans_le hxy
  have hr := div_pos hx hy
  have hr' := (div_le_one hy).mpr hxy
  have h₁ := rpow_one_add_le_one_add_mul_self
    (show -(1:ℝ) ≤ x/y-1 by linarith) (sub_pos.mpr h1).le (by linarith : 1-α ≤ 1)
  rw [add_sub_cancel] at h₁
  have h₂ := Real.self_le_rpow_of_le_one hr.le hr' (by linarith : 1-α ≤ 1)
  have hp := Real.rpow_pos_of_pos hx (α-1)
  have he : x ^ (α-1) - y ^ (α-1) = x ^ (α-1) * (1 - (x/y) ^ (1-α)) := by
    rw [mul_sub, mul_one, Real.div_rpow hx.le hy.le, ← mul_div_assoc, ← Real.rpow_add hx,
      show α-1+(1-α) = 0 by ring, Real.rpow_zero, show 1-α = -(α-1) by ring,
      Real.rpow_neg hy.le, one_div, inv_inv]
  rw [he, show -(1-α) = α-1 by ring, mul_left_comm (1-α)]
  exact ⟨mul_le_mul_of_nonneg_left (by linarith only [h₁]) hp.le,
    mul_le_mul_of_nonneg_left (by linarith only [h₂]) hp.le⟩

/-- A convenient canonical smallness condition for all shears. -/
def Thin (α : ℝ) (F : Front) : Prop := 8 * error α F.ε ≤ d₀ α

theorem Thin.small (h : Thin α F) (ha : 0 < α) (h1 : α < 1) : error α F.ε ≤ d₀ α := by
  unfold Thin at h
  linarith [d₀_pos ha h1]

theorem thin_front (ha : 0 < α) (h1 : α < 1) : ∃ F, Thin α F := by
  have hc : Continuous (error α) := continuous_id.add
    (continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr (sub_nonneg.mpr h1.le))))
  have h0 : error α 0 = 0 := by simp [error, Real.zero_rpow (sub_pos.mpr h1).ne']
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), error α t < d₀ α / 8 :=
    (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by rw [h0]; exact div_pos (d₀_pos ha h1) (by norm_num)))
  obtain ⟨t,ht,ht'⟩ := (ht.and (Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/4))).exists
  obtain ⟨F,hF⟩ := front_exists t ht'.1 ht'.2.le
  refine ⟨F,?_⟩
  rw [Thin,hF]
  linarith

theorem inf_test (F : Front) (P : Data) {v : H F} (hn : ‖v‖ = 1) :
    m F P ≤ form (D F P) v := by
  exact inf_test_aux hn (D_sa F P)

theorem inf_eigen (F : Front) (P : Data) {v : H F} (hn : ‖v‖ = 1)
    (he : D F P v = (m F P : ℂ) • v) : form (D F P) v = m F P := by
  rw [form_eigen he, hn, one_pow, mul_one]

/-- The constants in the critical-frequency bounds are independent of
the thickness and of the shear. -/
def critLow (α : ℝ) := (4*d₀ α) / (2*g α)
def critHigh (α : ℝ) := (5/4 + |D₀ α| + 2 * C α * (3:ℝ) ^ (1-α)) / (2*g α)

theorem critLow_pos (ha : 0 < α) (h1 : α < 1) : 0 < critLow α :=
  div_pos (mul_pos (by norm_num) (d₀_pos ha h1)) (mul_pos zero_lt_two (g_pos h1))

theorem critHigh_pos (ha : 0 < α) (h1 : α < 1) : 0 < critHigh α := by
  have := C_pos ha h1
  have := g_pos h1
  unfold critHigh
  positivity

theorem critical_power (h : Thin α F) (hx : 0 < x) (hm : m F (input ha h1 hb x) = 0) :
    critLow α * (1+B) ≤ x ^ (α-1) ∧ x ^ (α-1) ≤ critHigh α * (1+B) := by
  have hg := mul_pos zero_lt_two (g_pos h1)
  have hl := m_lower ha h1 hb F (h.small ha h1) hx
  rw [hm] at hl
  have hu : 2 * G α x 3 ≤ 5/4*B + D₀ α := by
    by_contra! hh
    have ht : m F (input ha h1 hb x) < 0 := by
      apply m_negative
      simpa only [regime, ite_eq_left hx] using hh
    exact ht.ne hm
  have hu' := (abs_le.mp (G_holder ha h1 hx.le 3 0)).1
  rw [G_zero h1 hx, sub_zero, abs_of_pos (by norm_num : (0:ℝ) < 3)] at hu'
  have hp : 0 ≤ 2 * C α * (3:ℝ) ^ (1-α) := by have := C_pos ha h1; positivity
  rw [critLow, critHigh, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hg, le_div_iff₀ hg]
  constructor
  · linarith only [hl]
  · linarith only [hu, hu', le_abs_self (D₀ α), mul_nonneg (abs_nonneg (D₀ α)) hb,
      mul_nonneg hp hb, show (0:ℝ) < 5/4 by norm_num]

theorem zero_iff (h : Thin α F) (x : ℝ) :
    0 ∈ spectrum ℂ (D F (input ha h1 hb x)) ↔ m F (input ha h1 hb x) = 0 := by
  let P := input ha h1 hb x
  obtain ⟨_,_,_,_,hU⟩ := uniform_bounds ha h1
  have ht := D_gap F P (hU F (h.small ha h1) (regime ha h1 hb x) rfl)
  have hg : 0 < 3*d₀ α*(1+P.B) := by have := d₀_pos ha h1; have := P.hB; positivity
  exact zero_iff_aux (unit F) (D_sa F P) hg ht

theorem ground_test (h : Thin α F) (x : ℝ)
    (hm : m F (input ha h1 hb x) < 2*d₀ α*(1+B)) :
    ∃ v : H F, ‖v‖ = 1 ∧ Nonnegative F v ∧ 1/2 ≤ (⟪profile F,v⟫_ℂ).re ∧
      form (D F (input ha h1 hb x)) v = m F (input ha h1 hb x) := by
  obtain ⟨_,_,_,_,hU⟩ := uniform_bounds ha h1
  let r := regime ha h1 hb x
  obtain ⟨v,hn,hv,ho,he⟩ := FrozenGround.ground F r (hU F (h.small ha h1) r rfl) hm h
  exact ⟨v,hn,hv,ho,inf_eigen F _ hn he⟩

/-- For the lower bound only the higher frequency needs to belong to Ω.
The same estimate below the threshold also shows that the lower frequency
belongs to Ω. -/
theorem m_increase (h : Thin α F) (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ ρ)
    (hm : m F (input ha h1 hb y) < 2*d₀ α*(1+B)) :
    lower α ρ * (x ^ (α-1) - y ^ (α-1)) ≤
      m F (input ha h1 hb y) - m F (input ha h1 hb x) := by
  obtain ⟨v,hn,hv,ho,he⟩ := ground_test ha h1 hb h y hm
  have ht := (test_comparison ha h1 hb hx hxy hy v hn hv ho).1
  rw [he] at ht
  exact ht.trans (sub_le_sub_left (inf_test F _ hn) _)

/-- For the upper bound we use the ground state at the lower frequency. -/
theorem m_growth (h : Thin α F) (hx : 0 < x) (hxy : x ≤ y)
    (hm : m F (input ha h1 hb x) < 2*d₀ α*(1+B)) :
    m F (input ha h1 hb y) - m F (input ha h1 hb x) ≤
      upper α * (x ^ (α-1) - y ^ (α-1)) := by
  obtain ⟨v,hn,hv,ho,he⟩ := ground_test ha h1 hb h x hm
  have ht := (test_comparison ha h1 hb hx hxy le_rfl v hn hv ho).2
  rw [he] at ht
  exact (sub_le_sub_right (inf_test F _ hn) _).trans ht

variable {L : ℝ}

/-- A threshold with its exact sign pattern. -/
structure Crossing (F : Front) {α B : ℝ} (ha : 0 < α) (h1 : α < 1) (hb : 0 ≤ B)
    (L : ℝ) : Prop where
  thin : Thin α F
  pos : 0 < L
  zero : m F (input ha h1 hb L) = 0
  left : ∀ x ∈ Ioo 0 L, m F (input ha h1 hb x) < 0
  right : ∀ y > L, 0 < m F (input ha h1 hb y)

theorem make_crossing (h : Thin α F) (hl : 0 < L) (hz : m F (input ha h1 hb L) = 0) :
    Crossing F ha h1 hb L := by
  have hp : 0 < 2*d₀ α*(1+B) := by have := d₀_pos ha h1; positivity
  refine ⟨h,hl,hz,?_,?_⟩
  · intro x hx
    have ht := m_increase ha h1 hb h hx.1 hx.2.le le_rfl (hz.trans_lt hp)
    have hs := mul_pos (lower_pos h1 L)
      (sub_pos.mpr (Real.rpow_lt_rpow_of_neg hx.1 hx.2 (sub_neg.mpr h1)))
    exact (sub_pos.mp (hs.trans_le ht)).trans_eq hz
  · intro y hy
    by_contra! hle
    have ht := m_increase ha h1 hb h hl hy.le le_rfl (hle.trans_lt hp)
    have hs := mul_pos (lower_pos h1 y)
      (sub_pos.mpr (Real.rpow_lt_rpow_of_neg hl hy (sub_neg.mpr h1)))
    exact (hz.symm.trans_lt (sub_pos.mp (hs.trans_le ht))).not_ge hle

theorem threshold (h : Thin α F) : ∃ L, Crossing F ha h1 hb L := by
  obtain ⟨R,hR,hhi⟩ := high_scale ha h1
  obtain ⟨L,hL,hz⟩ := first_zero ha h1 hb F (h.small ha h1) hR (hhi R le_rfl)
  exact ⟨L,make_crossing ha h1 hb h hL.1 hz⟩

variable {ha h1 hb}

theorem Crossing.unique (h : Crossing F ha h1 hb L) (hx : 0 < x) :
    0 ∈ spectrum ℂ (D F (input ha h1 hb x)) ↔ x = L := by
  rw [zero_iff ha h1 hb h.thin]
  constructor
  · intro hz
    exact le_antisymm (le_of_not_gt fun hgt => (h.right x hgt).ne' hz)
      (le_of_not_gt fun hlt => (h.left x ⟨hx,hlt⟩).ne hz)
  · rintro rfl
    exact h.zero

theorem Crossing.powers (h : Crossing F ha h1 hb L) :
    critLow α * (1+B) ≤ L ^ (α-1) ∧ L ^ (α-1) ≤ critHigh α * (1+B) :=
  critical_power ha h1 hb h.thin h.pos h.zero

/-- First equivalence of 2.4(v). -/
theorem Crossing.left_difference (h : Crossing F ha h1 hb L) (hl : L ≤ ρ)
    (hx : 0 < x) (hxl : x ≤ L) :
    lower α ρ * (x ^ (α-1) - L ^ (α-1)) ≤ |m F (input ha h1 hb x)| ∧
      |m F (input ha h1 hb x)| ≤ upper α * (x ^ (α-1) - L ^ (α-1)) := by
  have hp : 0 < 2*d₀ α*(1+B) := by have := d₀_pos ha h1; positivity
  have hm : m F (input ha h1 hb x) ≤ 0 := by
    rcases hxl.eq_or_lt with rfl | h'
    · exact h.zero.le
    · exact (h.left x ⟨hx,h'⟩).le
  have ht := m_increase ha h1 hb h.thin hx hxl hl (h.zero.trans_lt hp)
  have hu := m_growth ha h1 hb h.thin hx hxl (hm.trans_lt hp)
  rw [h.zero, zero_sub] at ht hu
  rw [abs_of_nonpos hm]
  exact ⟨ht,hu⟩

/-- Second equivalence of 2.4(v), in exactly the input format for
the dispersion branch. -/
theorem Crossing.bottom (h : Crossing F ha h1 hb L) (hl : L ≤ ρ) :
    Bottom F ha h1 hb L (lower α ρ * (1-α)) (upper α) := by
  refine ⟨h.pos,mul_pos (lower_pos h1 ρ) (sub_pos.mpr h1),upper_pos h1,h.zero,h.left,?_⟩
  intro x hx
  have hw := power_window ha h1 hx.1 hx.2.le
  have ht := h.left_difference hl hx.1 hx.2.le
  rw [mul_assoc (lower α ρ)]
  exact ⟨(mul_le_mul_of_nonneg_left hw.1 (lower_pos h1 ρ).le).trans ht.1,
    ht.2.trans (mul_le_mul_of_nonneg_left hw.2 (upper_pos h1).le)⟩

/-- All nonnegative shears share a single upper endpoint bound. This
keeps the comparison constants in 2.4(v) independent of the shear. -/
theorem uniform_bottom (ha : 0 < α) (h1 : α < 1) :
    ∃ R : ℝ, 0 < R ∧ ∀ F, Thin α F → ∀ B, ∀ hb : 0 ≤ B,
      ∃ L ≤ R, Crossing F ha h1 hb L ∧
        Bottom F ha h1 hb L (lower α R * (1-α)) (upper α) := by
  obtain ⟨R,hR,hhi⟩ := high_scale ha h1
  refine ⟨R,hR,?_⟩
  intro F he B hb
  obtain ⟨L,hL,hz⟩ := first_zero ha h1 hb F (he.small ha h1) hR (hhi R le_rfl)
  have hc := make_crossing ha h1 hb he hL.1 hz
  exact ⟨L,hL.2,hc,hc.bottom hL.2⟩

/-- Unconditional zero-shear frequency data for each fixed sufficiently
thin front. The profile can be chosen by thin_front. -/
theorem physical_selectors (ha : 0 < α) (h1 : α < 1) (h : Thin α F) :
    ∃ L κ₂ c C, Crossing F ha h1 (le_refl 0) L ∧
      SpectralBounds.RateData α κ₂ L c C (Band.rate L (physicalSquare ha h1 (le_refl 0) F)) := by
  obtain ⟨L,hL⟩ := threshold ha h1 (le_refl 0) h
  obtain ⟨κ₂,c,C,hs⟩ := (hL.bottom le_rfl).selectors (h.small ha h1)
  exact ⟨L,κ₂,c,C,hL,hs⟩

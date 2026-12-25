module

public import Gsqg.KernelAssembly
public import Gsqg.TruncatedGeneral

@[expose] public section

/-!
# Real shears in the complex graph expansion

The vertical cutoff primitive exists on every oriented interval, even on
the singular line. We identify the two product integrals in Proposition
3.9 with the iterated real shears of Lemma 3.5 before comparing derivatives
in Proposition 3.16(a).
-/

noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace Gsqg.KernelIdentification

open KernelExpansion KernelAssembly
open KernelInfinity (coeff offset)
open VerticalJet (domain)
open KernelProfile (Signed)
open TruncatedDrift (Window U Ud)

variable {α ε d c y : ℝ} {p ρ : ℝ → ℝ}

/-- The integrability of the product cutoff uses only a measurable
bounded window. Neither the height nor its sign is restricted. -/
theorem cutoff_integrable (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hm : Measurable ρ) (hb : ∀ t, |ρ t| ≤ 1) (d r a b : ℝ) :
    IntervalIntegrable (CauchyKernel.cutoff ρ d α c r) volume a b := by
  apply (CauchyKernel.potential_integrable r a b h₀ h₁ hc).mono_fun
  · unfold CauchyKernel.cutoff CauchyKernel.potential
    fun_prop
  filter_upwards with v
  rw [CauchyKernel.cutoff, norm_mul, Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (abs_nonneg _) (hb _)).trans (hb _))

theorem primitive_integrable (h₀ : 0 < α) (h₁ : α < 1) (hρ : Window ρ)
    (d r v : ℝ) :
    IntervalIntegrable (CauchyKernel.cutoff ρ d α (coeff α) r) volume 0 v :=
  cutoff_integrable h₀ h₁ (HeatKernel.coefficient_pos h₀ h₁).le hρ.measurable hρ.bound d r 0 v

theorem finite_shear (h₀ : 0 < α) (h₁ : α < 1) (hp : Signed ε p)
    (hρ : Window ρ) (hd : 8 ≤ d) (hy : |y| < 3/2) :
    finiteShear ρ d α (coeff α) (fun t => (p t : ℂ)) (domain ε) y =
      (Ud ρ α ε d p y : ℂ) := by
  have hi := (TruncatedDrift.cutoff_formula h₀ h₁ hp hρ hd hy).1
  rw [finiteShear, show domain ε = ModeLeibniz.profile ε from union_comm _ _]
  simp_rw [← Complex.ofReal_mul]
  rw [integral_complex_ofReal]
  exact congrArg Complex.ofReal (integral_prod _ hi)

theorem infinite_shear (h₀ : 0 < α) (h₁ : α < 1) (hp : Signed ε p) (y : ℝ) :
    shear α (coeff α) (fun _ => 1) (offset α) (fun t => (p t : ℂ)) (domain ε) y =
      (U α ε p y : ℂ) := by
  have hi := TruncatedDrift.U_integrable h₀ h₁ hp y
  rw [shear, show domain ε = ModeLeibniz.profile ε from union_comm _ _]
  simp_rw [← Complex.ofReal_mul, G, one_mul]
  rw [integral_complex_ofReal]
  exact congrArg Complex.ofReal (integral_prod _ hi)

/-- The exact discrepancy between the finite and full zero-graph terms. -/
def zeroError (ρ : ℝ → ℝ) (d α ε : ℝ) (p : ℝ → ℝ) (y : ℝ) :=
  (∫ z, row (finitePrimitive ρ d α (coeff α)) (fun t => (p t : ℂ)) y z ∂slab (domain ε)) -
    zeroTerm α (fun t => (p t : ℂ)) (domain ε) y

theorem zeroError_derivative (h₀ : 0 < α) (h₁ : α < 1) (hp : Signed ε p)
    (hρ : Window ρ) (hd : 8 ≤ d) (hy : y ∈ domain ε) :
    HasDerivAt (zeroError ρ d α ε p) (-((Ud ρ α ε d p y - U α ε p y : ℝ) : ℂ)) y := by
  have hc := (HeatKernel.coefficient_pos h₀ h₁).le
  have H := KernelSeries.of_signed hp h₀ h₁ hc (le_refl 0)
    (χ := fun _ => 1) measurable_const (by simp)
  have hC := finite_controlled h₀ h₁ hc hρ.measurable hρ.bound hρ.support hd
  have h := (zero_derivative_finite h₀ h₁ hc hC hρ.plateau hd H.regular.continuous
    H.profile_bound H.support H.upper hy).sub
      (zero_derivative_infinite h₀ h₁ H.regular.continuous H.profile_bound H.support H.upper hy)
  have hY : |y| < 3/2 := by linarith [GraphIncrement.abs_vertical hp.small.2 hy]
  rw [finite_shear h₀ h₁ hp hρ hd hY, infinite_shear h₀ h₁ hp, neg_sub_neg] at h
  rw [Complex.ofReal_sub, neg_sub]
  exact h

/-- Iterated derivatives commute with the signed real inclusion on a
union of closed intervals, including endpoints. -/
theorem negative_real_jets {S : Set ℝ} {f : ℝ → ℝ} {F : ℝ → ℂ}
    (hu : UniqueDiffOn ℝ S) (hf : ContDiffOn ℝ ∞ f S)
    (he : EqOn F (fun u => -(f u : ℂ)) S) (n : ℕ) :
    EqOn (iteratedDerivWithin n F S)
      (fun u => -((iteratedDerivWithin n f S u : ℝ) : ℂ)) S := by
  induction n with
  | zero => simpa only [iteratedDerivWithin_zero] using he
  | succ n ih =>
    intro u hu'
    rw [iteratedDerivWithin_succ, derivWithin_congr ih (ih hu'), iteratedDerivWithin_succ]
    have h := hf.differentiableOn_iteratedDerivWithin (m := n) (by simp) hu u hu'
    exact (h.hasDerivWithinAt.ofReal_comp.neg).derivWithin (hu u hu')

/-- The same sum norm as in the real shear estimate, now on the
complex-valued zero-graph derivative. -/
def complexCm (ε : ℝ) (m : ℕ) (F : ℝ → ℂ) :=
  ∑ n ∈ Finset.range (m+1), sSup ((fun u =>
    ‖iteratedDerivWithin n F (domain ε) u‖) '' domain ε)

theorem zeroError_cm_eq (h₀ : 0 < α) (h₁ : α < 1) (hp : Signed ε p)
    (hρ : Window ρ) (hd : 8 ≤ d) (m : ℕ) :
    complexCm ε m (deriv (zeroError ρ d α ε p)) =
      TruncatedDrift.cm ε m (Ud ρ α ε d p - U α ε p) := by
  have hE : domain ε = ModeLeibniz.profile ε := union_comm _ _
  have hf : ContDiffOn ℝ ∞ (Ud ρ α ε d p - U α ε p) (ModeLeibniz.profile ε) :=
    (TruncatedDrift.Ud_smooth h₀ h₁ hp hρ hd).sub (TruncatedDrift.U_smooth h₀ h₁ hp).contDiffOn
  have he : EqOn (deriv (zeroError ρ d α ε p))
      (fun u => -(((Ud ρ α ε d p - U α ε p) u : ℝ) : ℂ)) (ModeLeibniz.profile ε) :=
    fun _ hu => (zeroError_derivative h₀ h₁ hp hρ hd (hE.symm ▸ hu)).deriv
  rw [complexCm, hE, TruncatedDrift.cm]
  apply Finset.sum_congr rfl
  intro n _
  apply congrArg sSup
  apply Set.EqOn.image_eq
  intro u hu
  dsimp only
  rw [negative_real_jets (ModeLeibniz.unique hp.small.1) hf he n hu, norm_neg, Complex.norm_real]

/-- Proposition 3.16(a), derivative estimate with a constant uniform in
the cutoff scale and in the window. -/
theorem zeroError_cm_bound (h₀ : 0 < α) (h₁ : α < 1) (hp : Signed ε p) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℝ → ℝ, Window ρ → ∀ d : ℝ, 8 ≤ d →
      complexCm ε m (deriv (zeroError ρ d α ε p)) ≤ C * d ^ (-1-α) := by
  obtain ⟨C, hC, h⟩ := TruncatedDrift.Ud_bound h₀ h₁ hp m
  refine ⟨C, hC, fun ρ hρ d hd => ?_⟩
  rw [zeroError_cm_eq h₀ h₁ hp hρ hd m]
  exact h ρ hρ d hd

open Multilinear (strip)
open TruncatedGeneral (gamma)
open KernelInfinity (domain_compact)

/-- Horizontal subtraction at the zero graph. The sign is determined by
the minus sign in the definition of the graph operator. -/
def moment (ε : ℝ) (p : ℝ → ℝ) := ∫ t in domain ε, p t * t

def constantKernel (ρ : ℝ → ℝ) (d α r v : ℝ) := ρ (r/d) * offset α r * v

theorem constant_pair (h₀ : 0 < α) (h₁ : α < 1) (hp : Signed ε p)
    (hρ : Window ρ) (hd : 8 ≤ d) (hy : y ∈ domain ε) :
    let A := pair (constantKernel ρ d α) (fun t => (p t : ℂ)) y
    Integrable A strip ∧ (∫ z, A z ∂strip) = ↑(moment ε p * gamma ρ α d 0) := by
  intro A
  have H := KernelSeries.of_signed hp h₀ h₁ (HeatKernel.coefficient_pos h₀ h₁).le
    (le_refl 0) (χ := fun _ => 1) measurable_const (by simp)
  have hK : Integrable (Function.uncurry (constantKernel ρ d α)) strip :=
    (TruncatedDrift.offset_integrable h₀ h₁ hρ hd).mul_prod
      (continuous_id.integrableOn_Icc (a := (-3:ℝ)) (b := 3))
  have hi := integrable_pair hK H.regular.continuous H.profile_bound y
  have hγ : gamma ρ α d 0 = ∫ r : ℝ, ρ (r/d) * offset α r := by
    simp only [gamma, TruncatedGeneral.finite, zero_mul, Real.cos_zero, one_mul,
      CauchyKernel.cutoff, zero_div, hρ.plateau 0 (by norm_num), mul_one]
    rfl
  refine ⟨hi, ?_⟩
  unfold A
  rw [horizontal_pair hi H.support (domain_diameter hp.small.2 hy)]
  have he : (∫ t in domain ε, (p t : ℂ)) = 0 := by
    rw [integral_complex_ofReal, show domain ε = ModeLeibniz.profile ε from union_comm _ _,
      hp.zero_mean, Complex.ofReal_zero]
  have hc : Continuous (fun t => (p t : ℂ)) := H.regular.continuous
  have hA : Integrable (fun t => (p t : ℂ) * t) (volume.restrict (domain ε)) :=
    (hc.mul Complex.continuous_ofReal).continuousOn.integrableOn_compact (domain_compact ε)
  have hB : Integrable (fun t => (p t : ℂ) * y) (volume.restrict (domain ε)) :=
    (hc.continuousOn.integrableOn_compact (domain_compact ε)).integrable.mul_const (y:ℂ)
  have hM : (∫ t in domain ε, (p t : ℂ) * t - (p t : ℂ) * y) = (moment ε p : ℂ) := by
    rw [integral_sub hA hB, integral_mul_const, he, zero_mul, sub_zero,
      moment, ← integral_complex_ofReal]
    simp only [Complex.ofReal_mul]
  rw [Complex.ofReal_mul, ← hM, ← integral_mul_const, hγ]
  refine setIntegral_congr_fun (domain_compact ε).measurableSet fun t _ => ?_
  simp only [constantKernel, integral_mul_const, Complex.ofReal_mul, Complex.ofReal_sub]
  ring

/-- The uncut subtracted primitive has two extra powers of horizontal
decay. A height bound of three suffices independently of its sign. -/
theorem primitive_tail (h₀ : 0 < α) (h₁ : α < 1) {r v : ℝ}
    (hr : 4 ≤ |r|) (hv : |v| ≤ 3) :
    ‖P α (coeff α) (fun _ => 1) (offset α) r v‖ ≤
      27 * coeff α * |r| ^ (-α-2) := by
  have hc := (HeatKernel.coefficient_pos h₀ h₁).le
  rw [P_eq h₀ h₁ hc]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := 9 * coeff α * |r| ^ (-α-2)) ?_).trans ?_
  · intro t ht
    have ht' := uIcc_subset_Icc (by norm_num : (0:ℝ) ∈ Icc (-3:ℝ) 3) (abs_le.mp hv)
      (uIoc_subset_uIcc ht)
    rw [G, one_mul, Real.norm_eq_abs]
    exact CauchyKernel.difference_far h₀ h₁ hc hr (abs_le.mpr ht')
  · rw [sub_zero]
    have h : 0 ≤ 9 * coeff α * |r| ^ (-α-2) := by unfold KernelInfinity.coeff; positivity
    exact (mul_le_mul_of_nonneg_left hv h).trans_eq (by ring)

theorem discrepancy_pair {q : ℝ → ℂ} {Q : ℝ}
    (h₀ : 0 < α) (h₁ : α < 1) (hρ : Window ρ) (hd : 8 ≤ d)
    (hb : ∀ t, ‖q t‖ ≤ Q) (y : ℝ) (z : ℝ × ℝ) (hz : |z.2| ≤ 3) :
    let A := pair (P α (coeff α) (fun r => ρ (r/d)) (fun _ => 0)) q y
    let B := pair (P α (coeff α) (fun _ => 1) (offset α)) q y
    let C := pair (constantKernel ρ d α) q y
    ‖A z - B z - C z‖ ≤ Q * (27 * coeff α) * Schur.tail α d z := by
  intro A B C
  have he : A z - B z - C z = (↑(ρ (z.1/d)-1) : ℂ) * B z := by
    simp only [A, B, C, pair, constantKernel, P, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_zero, Complex.ofReal_one]
    ring
  rw [he, norm_mul, Complex.norm_real]
  have hQ : 0 ≤ Q := (norm_nonneg _).trans (hb 0)
  have hα : 0 ≤ coeff α := (HeatKernel.coefficient_pos h₀ h₁).le
  rcases le_or_gt |z.1| (d/2) with hr|hr
  · have hr' : |z.1/d| ≤ 1/2 := by
      have hd' : 0 < d := by linarith
      rw [abs_div, abs_of_pos hd', div_le_iff₀ hd']
      linarith
    rw [hρ.plateau _ hr', sub_self, norm_zero, zero_mul]
    exact mul_nonneg (by positivity) (Schur.tail_nonneg α hd z)
  refine (mul_le_of_le_one_left (norm_nonneg _) (hρ.error _)).trans ?_
  unfold B pair
  rw [norm_mul, norm_neg, Complex.norm_real, Schur.tail_on hd hr, mul_assoc Q]
  exact mul_le_mul (hb _) (primitive_tail h₀ h₁ (by linarith) hz) (norm_nonneg _) hQ

/-- Proposition 3.16(a), the uniform bound for the centered zero graph.
The only removed term is the product of the first moment with γ_d(0). -/
theorem zeroError_centered (h₀ : 0 < α) (h₁ : α < 1) (hp : Signed ε p) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℝ → ℝ, Window ρ → ∀ d : ℝ, 8 ≤ d →
      ∀ y ∈ domain ε, ‖zeroError ρ d α ε p y - ↑(moment ε p * gamma ρ α d 0)‖ ≤
        C * d ^ (-1-α) := by
  have hc : 0 < coeff α := HeatKernel.coefficient_pos h₀ h₁
  let q := fun t => (p t : ℂ)
  have H := KernelSeries.of_signed hp h₀ h₁ hc.le (le_refl 0)
    (χ := fun _ => 1) measurable_const (by simp)
  obtain ⟨Q,hQ,hb⟩ := Signed.global_bound hp.regular.continuous hp.supported
  have hq : ∀ t, ‖q t‖ ≤ Q := by simpa only [q, Complex.norm_real, Real.norm_eq_abs] using hb
  let D := Q * (27 * coeff α)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D * (12 * 2 ^ (α+1) / (α+1)), by positivity, ?_⟩
  intro ρ hρ d hd y hy
  have hdiam := domain_diameter hp.small.2 hy
  have hC := finite_controlled h₀ h₁ hc.le hρ.measurable hρ.bound hρ.support hd
  have ha := integrable_pair (hC.integrable_P h₀ h₁ hc.le) H.regular.continuous hq y
  have hi : Integrable (pair (P α (coeff α) (fun _ => 1) (offset α)) q y) strip :=
    integrable_pair ((infinite_controlled h₀ h₁).integrable_P h₀ h₁ hc.le)
      H.regular.continuous hq y
  obtain ⟨hj,hconst⟩ := constant_pair h₀ h₁ hp hρ hd hy
  have hzero : (∫ z, pair (P α (coeff α) (fun _ => 1) (offset α)) q y z ∂strip) =
      zeroTerm α q (domain ε) y :=
    nl_N0_zero_infinite h₀ h₁ H.regular.continuous hq H.support (domain_compact ε).measurableSet hdiam
  unfold zeroError
  rw [← finite_zero_eq h₀ h₁ hc.le hC hρ.plateau hd H.regular.continuous hq H.support hdiam,
    ← hzero, ← hconst, ← integral_sub' ha hi, ← integral_sub' (ha.sub hi) hj,
    mul_assoc D, ← (Schur.tail_mass h₀ hd).2, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((Schur.tail_mass h₀ hd).1.const_mul D) ?_
  filter_upwards [slab_ae] with z hz
  exact discrepancy_pair h₀ h₁ hρ hd hq y z hz

/-- Both conclusions of Proposition 3.16(a). The scalar subtraction
bound is fixed before choosing a derivative order. -/
theorem nl_N5_a (h₀ : 0 < α) (h₁ : α < 1) (hp : Signed ε p) :
    ∃ B : ℝ, 0 < B ∧ ∀ m : ℕ, ∃ A : ℝ, 0 < A ∧
      ∀ ρ : ℝ → ℝ, Window ρ → ∀ d : ℝ, 8 ≤ d →
        let f := zeroError ρ d α ε p
        let s := TruncatedDrift.cm ε m (Ud ρ α ε d p - U α ε p)
        complexCm ε m (deriv f) = s ∧ s ≤ A * d ^ (-1-α) ∧
        complexCm ε 0 (fun y => f y - ↑(moment ε p * gamma ρ α d 0)) ≤ B * d ^ (-1-α) := by
  obtain ⟨B,hB,hb⟩ := zeroError_centered h₀ h₁ hp
  refine ⟨B,hB,fun m => ?_⟩
  obtain ⟨A,hA,ha⟩ := TruncatedDrift.Ud_bound h₀ h₁ hp m
  refine ⟨A,hA,fun ρ hρ d hd => ⟨zeroError_cm_eq h₀ h₁ hp hρ hd m,ha ρ hρ d hd,?_⟩⟩
  have hn : (domain ε).Nonempty := ⟨1, Or.inr ⟨by linarith [hp.small.1], by linarith [hp.small.1]⟩⟩
  simp only [complexCm, Nat.zero_add, Finset.range_one, Finset.sum_singleton,
    iteratedDerivWithin_zero]
  refine csSup_le (hn.image _) ?_
  rintro _ ⟨y,hy,rfl⟩
  exact hb ρ hρ d hd y hy

end Gsqg.KernelIdentification

module

public import Gsqg.KernelDomain
public import Gsqg.KernelIdentification
public import Gsqg.KernelJetCutoff
public import Gsqg.VerticalProduct

@[expose] public section

/-! # Proposition 3.16, the cutoff in the linear symbol

The rank-one term has a different rate from the regular kernel. We keep
its scalar factor separate until multiplying by the horizontal frequency.
The norm estimate after differentiation includes a possible atom at zero.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
noncomputable section

namespace Gsqg.KernelLinearCutoff

open VerticalJet AnalyticGraph KernelInfinity GraphIncrement
open TruncatedDrift (Window Ud U)
open TruncatedGeneral (finite gamma)
open FrozenKernel (G)
open KernelAssembly (finiteSymbol near_diameter)
open Multilinear (phase)
open Compactness (rep_of_mem)

variable {α ε d κ L y : ℝ} {p ρ : ℝ → ℝ} {m : ℕ}

def scalar (ρ : ℝ → ℝ) (α d κ : ℝ) := gamma ρ α d κ - G α |κ| 0

theorem rate_le (hd : 8 ≤ d) (α : ℝ) :
    d ^ (-1-α) ≤ d ^ (-α) :=
  Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

theorem high_scalar (hρ : Window ρ) (hs : ContDiff ℝ ∞ ρ)
    (hen : ∀ x, ρ (-x) = ρ x) (h₀ : 0 < α) (h₁ : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ d κ : ℝ, 8 ≤ d → Real.sqrt d ≤ |κ| * d →
      |scalar ρ α d κ| ≤ C * d ^ (-1-α) := by
  obtain ⟨C,hC,h⟩ := TruncatedGeneral.gdiff hρ hs hen h₀ h₁ 4
  refine ⟨C,hC,fun d κ hd hk => ?_⟩
  have hd' : 0 < d := by linarith
  have h1 : 1 ≤ |κ| * d :=
    (Real.one_le_sqrt.mpr (show 1 ≤ d by linarith)).trans hk
  have hk' : d⁻¹ ≤ |κ| := by
    rw [← one_div, div_le_iff₀ hd']
    exact h1
  have hx := (inv_pos.mpr hd').trans_le hk'
  have h2 : |κ| ^ (α-1) ≤ d ^ (1-α) := by
    convert Real.rpow_le_rpow_of_nonpos (inv_pos.mpr hd') hk' (sub_nonpos.mpr h₁.le) using 1
    rw [Real.inv_rpow hd'.le, ← Real.rpow_neg hd'.le, neg_sub]
  have h4 : d^2 ≤ (1+|κ| * d)^4 := by
    convert pow_le_pow_left₀ (Real.sqrt_nonneg d) (show Real.sqrt d ≤ 1+|κ| * d by linarith) 4 using 1
    rw [show 4 = 2*2 from rfl, pow_mul, Real.sq_sqrt hd'.le]
  refine (h d κ hd' (abs_pos.mp hx)).trans ?_
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left h2 hC.le).trans ?_
  have he : C * d ^ (1-α) = C * d ^ (-1-α) * d^2 := by
    rw [mul_assoc, ← Real.rpow_natCast d 2, ← Real.rpow_add hd']
    rw [show -1-α+↑(2:ℕ) = 1-α by push_cast; ring]
  rw [he]
  exact mul_le_mul_of_nonneg_left h4 (by positivity)

theorem dx_scalar (hρ : Window ρ) (hs : ContDiff ℝ ∞ ρ)
    (hen : ∀ x, ρ (-x) = ρ x) (h₀ : 0 < α) (h₁ : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ d κ : ℝ, 8 ≤ d →
      |κ| * |scalar ρ α d κ| ≤ C * min (|κ| ^ α) (d ^ (-α)) := by
  obtain ⟨C,hC,h⟩ := TruncatedGeneral.gdiff hρ hs hen h₀ h₁ 1
  refine ⟨C,hC,fun d κ hd => ?_⟩
  have hd' : 0 < d := by linarith
  by_cases hk : κ = 0
  · rw [hk, abs_zero, zero_mul]
    exact mul_nonneg hC.le (le_min (by positivity) (by positivity))
  have hx := abs_pos.mpr hk
  refine (mul_le_mul_of_nonneg_left (h d κ hd' hk) hx.le).trans ?_
  have he : |κ| * |κ| ^ (α-1) = |κ| ^ α := by
    nth_rw 1 [← Real.rpow_one |κ|]
    rw [← Real.rpow_add hx, show (1:ℝ)+(α-1) = α by ring]
  rw [pow_one, ← mul_assoc, mul_left_comm |κ| C, he, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [← div_eq_mul_inv]
  refine le_min (div_le_self (by positivity) (by linarith [mul_pos hx hd'])) ?_
  rw [div_le_iff₀ (by positivity), Real.rpow_neg hd'.le, ← div_eq_inv_mul,
    le_div_iff₀ (by positivity), ← Real.mul_rpow hx.le hd'.le]
  rcases le_total (|κ| * d) 1 with hl|hl
  · exact (Real.rpow_le_one (by positivity) hl h₀.le).trans (by linarith [mul_pos hx hd'])
  · exact (Real.rpow_le_self_of_one_le hl h₁.le).trans (by linarith)

def weight (p : ℝ → ℝ) (t : ℝ) : ℂ := p t

def diff (ρ : ℝ → ℝ) (α d κ v : ℝ) :=
  finite ρ α d κ v - G α |κ| v - gamma ρ α d κ + G α |κ| 0

def residual (ρ : ℝ → ℝ) (α d κ : ℝ) (p : ℝ → ℝ) (u : Jet (domain ε) m) (y : ℝ) : ℂ :=
  -((Ud ρ α ε d p y - U α ε p y : ℝ) : ℂ) * profile u y +
    ∫ t in domain ε, (diff ρ α d κ (y-t) : ℂ) * weight p t * profile u t

def changeSymbol (ρ : ℝ → ℝ) (α d κ : ℝ) (p : ℝ → ℝ) (u : Jet (domain ε) m) (y : ℝ) :=
  finiteSymbol ρ d α (coeff α) (weight p) (domain ε) κ y (profile u) -
    full α (weight p) κ y u

def dx (ρ : ℝ → ℝ) (α d κ : ℝ) (p : ℝ → ℝ) (u : Jet (domain ε) m) (y : ℝ) :=
  (↑κ * Complex.I) * changeSymbol ρ α d κ p u y

@[simp] theorem dx_zero (ρ : ℝ → ℝ) (α d : ℝ) (p : ℝ → ℝ) (u : Jet (domain ε) m) (y : ℝ) :
    dx ρ α d 0 p u y = 0 := by simp [dx]

theorem weight_continuous (hp : KernelProfile.Signed ε p) : Continuous (weight p) :=
  Complex.continuous_ofReal.comp hp.regular.continuous

theorem weight_bound (hp : KernelProfile.Signed ε p) (t : ℝ) :
    ‖weight p t‖ ≤ KernelCutoff.profileBound p := by
  unfold weight KernelCutoff.profileBound GraphTame.profileSize
  simp only [iteratedDeriv_zero]
  apply le_csSup _ (Set.mem_range_self t)
  obtain ⟨B,_,hb⟩ := KernelProfile.Signed.global_bound hp.regular.continuous hp.supported
  refine ⟨B,?_⟩
  rintro _ ⟨x,rfl⟩
  simpa only [Complex.norm_real,Real.norm_eq_abs] using hb x

/-- The algebraic splitting remains valid at zero for the formal choice
of the full kernel made in §2. The differentiated coefficient is zero there. -/
theorem nl_N5lin (hp : KernelProfile.Signed ε p) (hρ : Window ρ)
    (hen : ∀ x, ρ (-x) = ρ x) (h₀ : 0 < α) (h₁ : α < 1) (hd : 8 ≤ d)
    (κ : ℝ) (u : Jet (domain ε) m) (hy : y ∈ domain ε) :
    changeSymbol ρ α d κ p u y =
      (scalar ρ α d κ : ℂ) * pairing (weight p) u + residual ρ α d κ p u y := by
  have hq := weight_continuous hp
  have hv : |y| < 3/2 := by linarith [abs_vertical hp.small.2 hy]
  have hg := FrozenKernel.G_continuous h₀ h₁ (abs_nonneg κ)
  have hs : ContinuousOn (fun t => (finite ρ α d κ (y-t) : ℂ)) (domain ε) := by
    intro t ht
    exact (Complex.continuous_ofReal.continuousAt.comp
      ((TruncatedGeneral.finite_continuousAt hρ h₀ h₁ hd κ
        (show |y-t| < 4 by linarith [(near_diameter hp.small.2 hy).1 t ht])).comp
          (continuousAt_const.sub continuousAt_id))).continuousWithinAt
  have hf : IntegrableOn (fun t => (finite ρ α d κ (y-t) : ℂ) * weight p t * profile u t)
      (domain ε) := ((hs.mul hq.continuousOn).mul (profile_on u)).integrableOn_compact (μ := volume) (domain_compact ε)
  have hi : IntegrableOn (fun t => (G α |κ| (y-t) : ℂ) * weight p t * profile u t)
      (domain ε) := ((show Continuous (fun t => (G α |κ| (y-t) : ℂ) * weight p t) by
    fun_prop).continuousOn.mul (profile_on u)).integrableOn_compact (μ := volume) (domain_compact ε)
  have hm : IntegrableOn (fun t => (scalar ρ α d κ : ℂ) * (weight p t * profile u t))
      (domain ε) := ((hq.continuousOn.mul (profile_on u)).integrableOn_compact (μ := volume)
    (domain_compact ε)).const_mul (scalar ρ α d κ : ℂ)
  have he : (∫ t in domain ε, (diff ρ α d κ (y-t) : ℂ) * weight p t * profile u t) =
      (∫ t in domain ε, (finite ρ α d κ (y-t) : ℂ) * weight p t * profile u t) -
      (∫ t in domain ε, (G α |κ| (y-t) : ℂ) * weight p t * profile u t) -
      (scalar ρ α d κ : ℂ) * pairing (weight p) u := by
    have hfi : IntegrableOn (fun t => (finite ρ α d κ (y-t) : ℂ) * weight p t * profile u t -
        (G α |κ| (y-t) : ℂ) * weight p t * profile u t) (domain ε) := hf.sub hi
    rw [pairing, ← integral_const_mul, ← integral_sub hf hi, ← integral_sub hfi hm]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [diff, scalar, Complex.ofReal_add, Complex.ofReal_sub]
    ring
  rw [changeSymbol, finiteSymbol, full, residual, he]
  simp_rw [coeff, TruncatedGeneral.finite_transform hρ hen h₀ h₁ (show 0 < d by linarith)]
  unfold weight
  rw [KernelIdentification.finite_shear h₀ h₁ hp hρ hd hv,
    KernelIdentification.infinite_shear h₀ h₁ hp, Complex.ofReal_sub]
  ring

def volumeFactor (ε : ℝ) (p : ℝ → ℝ) :=
  KernelCutoff.profileBound p * volume.real (domain ε)

theorem volumeFactor_nonneg (hp : KernelProfile.Signed ε p) : 0 ≤ volumeFactor ε p :=
  mul_nonneg ((norm_nonneg _).trans (weight_bound hp 0)) measureReal_nonneg

theorem weight_pairing (hp : KernelProfile.Signed ε p) (u : Jet (domain ε) m) :
    ‖pairing (weight p) u‖ ≤ volumeFactor ε p * ‖coord (domain ε) m 0 u‖ :=
  (pairing_bound (weight_bound hp) u).trans_eq (mul_right_comm ..)

theorem diff_bound (hρ : Window ρ) (h₀ : 0 < α) (h₁ : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ d κ v : ℝ, 8 ≤ d → |v| ≤ 3 →
      |diff ρ α d κ v| ≤ C * d ^ (-1-α) := by
  simpa only [diff, iteratedDeriv_zero] using TruncatedGeneral.Gdiff hρ h₀ h₁ 0

theorem drift_bound (hp : KernelProfile.Signed ε p) (hρ : Window ρ)
    (h₀ : 0 < α) (h₁ : α < 1) (hd : 8 ≤ d) (hy : y ∈ domain ε) :
    |Ud ρ α ε d p y - U α ε p y| ≤ TruncatedDrift.errorConst α p 0 * d ^ (-1-α) := by
  rw [show domain ε = ModeLeibniz.profile ε from union_comm _ _] at hy
  simpa only [iteratedDerivWithin_zero, Pi.sub_apply, Real.norm_eq_abs] using
    TruncatedDrift.error_bound h₀ h₁ hp hρ hd hy 0

theorem integrand_bound (hp : KernelProfile.Signed ε p) (u : Jet (domain ε) m)
    {C : ℝ} (hy : y ∈ domain ε)
    (hb : ∀ v, |v| ≤ 3 → |diff ρ α d κ v| ≤ C * d ^ (-1-α)) (t : ℝ) (ht : t ∈ domain ε) :
    ‖(diff ρ α d κ (y-t) : ℂ) * weight p t * profile u t‖ ≤
      C * d ^ (-1-α) * KernelCutoff.profileBound p * ‖coord (domain ε) m 0 u‖ := by
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, profile, rep_of_mem _ ht]
  have h := hb (y-t) (by linarith [(near_diameter hp.small.2 hy).1 t ht])
  have hp' := weight_bound hp t
  have hu := (coord (domain ε) m 0 u).norm_coe_le_norm ⟨t,ht⟩
  exact mul_le_mul (mul_le_mul h hp' (norm_nonneg _) ((abs_nonneg _).trans h)) hu
    (norm_nonneg _) (mul_nonneg ((abs_nonneg _).trans h) ((norm_nonneg _).trans hp'))

theorem residual_bound (hp : KernelProfile.Signed ε p) (hρ : Window ρ)
    (h₀ : 0 < α) (h₁ : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ d κ : ℝ, 8 ≤ d → ∀ (m : ℕ) (u : Jet (domain ε) m),
      ∀ y ∈ domain ε, ‖residual ρ α d κ p u y‖ ≤
        C * d ^ (-1-α) * ‖coord (domain ε) m 0 u‖ := by
  obtain ⟨C,hC,h⟩ := diff_bound hρ h₀ h₁
  let A := TruncatedDrift.errorConst α p 0
  have hV := volumeFactor_nonneg hp
  refine ⟨max 1 A + C * volumeFactor ε p, by positivity, fun d κ hd m u y hy => ?_⟩
  have hd' : 0 < d := by linarith
  have hs : ‖-((Ud ρ α ε d p y - U α ε p y : ℝ) : ℂ) * profile u y‖ ≤
      max 1 A * d ^ (-1-α) * ‖coord (domain ε) m 0 u‖ := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, profile, rep_of_mem _ hy]
    exact mul_le_mul ((drift_bound hp hρ h₀ h₁ hd hy).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
      ((coord (domain ε) m 0 u).norm_coe_le_norm ⟨y,hy⟩) (norm_nonneg _) (by positivity)
  have hi := norm_setIntegral_le_of_norm_le_const (μ := volume) (domain_compact ε).measure_lt_top
    (integrand_bound hp u hy (fun v => h d κ v hd))
  refine (norm_add_le ..).trans ((add_le_add hs hi).trans_eq ?_)
  unfold volumeFactor
  ring

theorem residual_continuous (hp : KernelProfile.Signed ε p) (hρ : Window ρ)
    (h₀ : 0 < α) (h₁ : α < 1) (hd : 8 ≤ d) (κ : ℝ) (u : Jet (domain ε) m) :
    ContinuousOn (residual ρ α d κ p u) (domain ε) := by
  obtain ⟨C,_,h⟩ := diff_bound hρ h₀ h₁
  have hs : ContinuousOn (Ud ρ α ε d p - U α ε p) (domain ε) := by
    rw [show domain ε = ModeLeibniz.profile ε from union_comm _ _]
    exact (TruncatedDrift.Ud_smooth h₀ h₁ hp hρ hd).continuousOn.sub
      (TruncatedDrift.U_smooth h₀ h₁ hp).continuous.continuousOn
  have hv : ContinuousOn (fun v => (diff ρ α d κ v : ℂ)) {v | |v| < 4} :=
    Complex.continuous_ofReal.comp_continuousOn
      (TruncatedGeneral.Gdiff_smooth hρ h₀ h₁ hd κ).continuousOn
  have ht : ∀ y ∈ domain ε, ∀ t ∈ domain ε, |y-t| < 4 := fun y hy t ht =>
    by linarith [(near_diameter hp.small.2 hy).1 t ht]
  refine ContinuousOn.add ((Complex.continuous_ofReal.comp_continuousOn hs).neg.mul
    (profile_on u)) ?_
  refine continuousOn_of_dominated
    (F := fun y t => (diff ρ α d κ (y-t) : ℂ) * weight p t * profile u t)
    (bound := fun _ => C * d ^ (-1-α) * KernelCutoff.profileBound p *
      ‖coord (domain ε) m 0 u‖) ?_ ?_ (integrableOn_const (domain_compact ε).measure_lt_top.ne) ?_
  · intro y hy
    have HC := hv.comp (f := fun t => y-t) (by fun_prop) (ht y hy)
    exact (((HC.mul (weight_continuous hp).continuousOn).mul (profile_on u)).integrableOn_compact
      (domain_compact ε)).1
  · intro y hy
    filter_upwards [ae_restrict_mem (domain_compact ε).measurableSet] with t ht'
      using integrand_bound hp u hy (fun v => h d κ v hd) t ht'
  · filter_upwards [ae_restrict_mem (domain_compact ε).measurableSet] with t ht'
    have HC := hv.comp (f := fun y => y-t) (by fun_prop)
      (show MapsTo (fun y => y-t) (domain ε) {v | |v| < 4} from fun y hy => ht y hy t ht')
    exact (HC.mul continuousOn_const).mul continuousOn_const

theorem dx_continuous (hp : KernelProfile.Signed ε p) (hρ : Window ρ)
    (hen : ∀ x, ρ (-x) = ρ x) (h₀ : 0 < α) (h₁ : α < 1) (hd : 8 ≤ d)
    (κ : ℝ) (u : Jet (domain ε) m) :
    ContinuousOn (dx ρ α d κ p u) (domain ε) := by
  have hh : ContinuousOn (fun y => (↑κ * Complex.I) *
      ((scalar ρ α d κ : ℂ) * pairing (weight p) u + residual ρ α d κ p u y)) (domain ε) :=
    continuousOn_const.mul (continuousOn_const.add (residual_continuous hp hρ h₀ h₁ hd κ u))
  refine hh.congr ?_
  intro y hy
  exact congrArg ((↑κ * Complex.I) * ·) (nl_N5lin hp hρ hen h₀ h₁ hd κ u hy)

theorem nl_N5high_sup (hp : KernelProfile.Signed ε p) (hρ : Window ρ) (hs : ContDiff ℝ ∞ ρ)
    (hen : ∀ x, ρ (-x) = ρ x) (h₀ : 0 < α) (h₁ : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ d κ : ℝ, 8 ≤ d → Real.sqrt d ≤ |κ| * d →
      ∀ (m : ℕ) (u : Jet (domain ε) m), ∀ y ∈ domain ε,
      ‖changeSymbol ρ α d κ p u y‖ ≤ C * d ^ (-1-α) * ‖coord (domain ε) m 0 u‖ := by
  obtain ⟨A,hA,ha⟩ := high_scalar hρ hs hen h₀ h₁
  obtain ⟨B,hB,hb⟩ := residual_bound hp hρ h₀ h₁
  have hV := volumeFactor_nonneg hp
  refine ⟨A * volumeFactor ε p + B, by positivity, fun d κ hd hk m u y hy => ?_⟩
  have hd' : 0 < d := by linarith
  rw [nl_N5lin hp hρ hen h₀ h₁ hd κ u hy]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine (add_le_add (mul_le_mul (ha d κ hd hk) (weight_pairing hp u) (norm_nonneg _)
    (by positivity)) (hb d κ hd m u y hy)).trans_eq ?_
  ring

theorem nl_N5all_sup (hp : KernelProfile.Signed ε p) (hρ : Window ρ) (hs : ContDiff ℝ ∞ ρ)
    (hen : ∀ x, ρ (-x) = ρ x) (h₀ : 0 < α) (h₁ : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ d κ : ℝ, 8 ≤ d →
      ∀ (m : ℕ) (u : Jet (domain ε) m), ∀ y ∈ domain ε,
      ‖dx ρ α d κ p u y‖ ≤ C * (min (|κ| ^ α) (d ^ (-α)) + |κ| * d ^ (-1-α)) *
        ‖coord (domain ε) m 0 u‖ := by
  obtain ⟨A,hA,ha⟩ := dx_scalar hρ hs hen h₀ h₁
  obtain ⟨B,hB,hb⟩ := residual_bound hp hρ h₀ h₁
  have hV := volumeFactor_nonneg hp
  refine ⟨A * volumeFactor ε p + B, by positivity, fun d κ hd m u y hy => ?_⟩
  have hd' : 0 < d := by linarith
  rw [dx, nl_N5lin hp hρ hen h₀ h₁ hd κ u hy, norm_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (abs_nonneg κ)).trans ?_
  rw [mul_add, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
  have hmin : 0 ≤ min (|κ| ^ α) (d ^ (-α)) := le_min (by positivity) (by positivity)
  refine (add_le_add (mul_le_mul (ha d κ hd) (weight_pairing hp u) (norm_nonneg _)
    (by positivity)) (mul_le_mul_of_nonneg_left (hb d κ hd m u y hy) (abs_nonneg κ))).trans ?_
  have hn : 0 ≤ A * volumeFactor ε p * (|κ| * d ^ (-1-α)) * ‖coord (domain ε) m 0 u‖ +
      B * min (|κ| ^ α) (d ^ (-α)) * ‖coord (domain ε) m 0 u‖ := by positivity
  linarith only [hn]

section Synthesis

open GraphFrequency (StripMeasure)
open StarProduct (synth synth_map)

variable {μ : Measure ℝ} {f : ℝ → Jet (domain ε) 1}
    {H : ℝ → C(domain ε,ℂ)}

/-- Coordinatewise measurability is enough even if each evaluation was
first obtained as a separate a.e. identity. Use the completed σ-algebra,
not an intersection indexed by all vertical coordinates. -/
theorem measurable_of_eval (h : ∀ y : domain ε, AEStronglyMeasurable (fun k => H k y) μ) :
    AEStronglyMeasurable H μ := by
  refine (NullMeasurable.aemeasurable ?_).aestronglyMeasurable
  change Measurable (show NullMeasurableSpace ℝ μ → C(domain ε,ℂ) from H)
  exact ContinuousMap.measurable_iff_eval.mpr
    (fun y => (h y).aemeasurable.nullMeasurable.measurable')

theorem linear_mass_of_bound {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (μ : Measure ℝ) (L : ℝ) (hL : 0 ≤ L) {C : ℝ} (hC : 0 ≤ C)
    (f : ℝ → X) (g : ℝ → Y)
    (h : ∀ k : ℝ, ‖g k‖ ≤ C * (‖f k‖ * (1 + L * |k|))) :
    mass μ 0 0 L g ≤ ENNReal.ofReal C * mass μ 1 0 L f := by
  rw [mass_zero, mass, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro k
  have hb := ENNReal.ofReal_le_ofReal (h k)
  rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_mul (norm_nonneg _),
    ENNReal.ofReal_add zero_le_one (by positivity), ofReal_norm, ofReal_norm,
    ENNReal.ofReal_one] at hb
  simp only [Wiener.joint, Wiener.horizontal, Wiener.analytic, zero_mul, Real.exp_zero,
    ENNReal.ofReal_one, one_mul, pow_one]
  exact hb

theorem linear_mass (hp : KernelProfile.Signed ε p) (hρ : Window ρ) (hs : ContDiff ℝ ∞ ρ)
    (hen : ∀ x, ρ (-x) = ρ x) (h₀ : 0 < α) (h₁ : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 8 ≤ d → ∀ L : ℝ, 0 ≤ L →
      ∀ (f : ℝ → Jet (domain ε) 1) (H : ℝ → C(domain ε,ℂ)),
      (∀ k (y : domain ε), H k y = dx ρ α d (L*k) p (f k) y) →
      mass μ 0 0 L H ≤ ENNReal.ofReal (C * d ^ (-α)) * mass μ 1 0 L f := by
  obtain ⟨C,hC,h⟩ := nl_N5all_sup hp hρ hs hen h₀ h₁
  refine ⟨C,hC,fun d hd L hL f H hH => ?_⟩
  have hd' : 0 < d := by linarith
  refine linear_mass_of_bound μ L hL (by positivity) f H ?_
  intro k
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun y => ?_
  rw [hH]
  refine (h d (L*k) hd 1 (f k) y y.2).trans ?_
  rw [abs_mul, abs_of_nonneg hL]
  have hu := norm_coord_le (domain ε) 1 0 (f k)
  calc
    _ ≤ C * (d ^ (-α) + L * |k| * d ^ (-α)) * ‖f k‖ := by
      have hr := rate_le hd α
      exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add (min_le_right _ _)
        (mul_le_mul_of_nonneg_left hr (by positivity))) hC.le) hu (norm_nonneg _)
        (by positivity)
    _ = _ := by ring

theorem linear_graph (hp : KernelProfile.Signed ε p) (hρ : Window ρ) (hs : ContDiff ℝ ∞ ρ)
    (hen : ∀ x, ρ (-x) = ρ x) (h₀ : 0 < α) (h₁ : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 8 ≤ d → ∀ L : ℝ, 0 < L →
      ∀ (f : ℝ → Jet (domain ε) 1), IsGraph μ 1 0 L f →
      (∀ y : domain ε, Integrable (fun k => finiteSymbol ρ d α (coeff α) (weight p)
        (domain ε) (L*k) y (profile (f k))) μ) →
      (∀ y : domain ε, Integrable (KernelAssembly.linearDx α (weight p) L 0 y f) μ) →
      ∃ H : ℝ → C(domain ε,ℂ),
        (∀ k (y : domain ε), H k y = dx ρ α d (L*k) p (f k) y) ∧
        IsGraph μ 0 0 L H ∧
        mass μ 0 0 L H ≤ ENNReal.ofReal (C * d ^ (-α)) * mass μ 1 0 L f := by
  obtain ⟨C,hC,h⟩ := linear_mass (μ := μ) hp hρ hs hen h₀ h₁
  refine ⟨C,hC,fun d hd L hL f hf hi hj => ?_⟩
  let H : ℝ → C(domain ε,ℂ) := fun k =>
    ⟨_,continuousOn_iff_continuous_domRestrict.mp
      (dx_continuous hp hρ hen h₀ h₁ hd (L*k) (f k))⟩
  have hb := h d hd L hL.le f H (fun _ _ => rfl)
  refine ⟨H,fun _ _ => rfl,⟨measurable_of_eval ?_,hb.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.finite)⟩,hb⟩
  intro y
  have hm : Measurable (fun k : ℝ => (↑(k*L) * Complex.I)) := by fun_prop
  refine ((hm.aestronglyMeasurable.mul (hi y).1).sub (hj y).1).congr
    (.of_forall fun k => ?_)
  change _ = dx ρ α d (L*k) p (f k) y
  simp [KernelAssembly.linearDx, dx, changeSymbol, phase, mul_sub, mul_comm (k : ℂ) (L : ℂ)]

theorem evaluate (h : Integrable H μ) (x : ℝ) (y : domain ε) :
    synth μ H x y = ∫ k, phase (k*x) * H k y ∂μ := by
  let T := ContinuousMap.evalCLM ℂ (M := ℂ) y
  change T (synth μ H x) = _
  rw [← synth_map T h]
  simp [synth, phase, T, mul_comm Complex.I]

theorem synth_add {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {A B : ℝ → X} (ha : Integrable A μ) (hb : Integrable B μ) (x : ℝ) :
    synth μ (fun k => A k + B k) x = synth μ A x + synth μ B x := by
  simp only [synth, smul_add]
  exact integral_add (Push.integrable_phase ha measurable_id x)
    (Push.integrable_phase hb measurable_id x)

theorem synth_sub {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {A B : ℝ → X} (ha : Integrable A μ) (hb : Integrable B μ) (x : ℝ) :
    synth μ (fun k => A k - B k) x = synth μ A x - synth μ B x := by
  simp only [synth, smul_sub]
  exact integral_sub (Push.integrable_phase ha measurable_id x)
    (Push.integrable_phase hb measurable_id x)

theorem mass_add_bound {X : Type*} [NormedAddCommGroup X] {A B : ℝ → X}
    (ha : AEStronglyMeasurable A μ) (L : ℝ) :
    mass μ 0 0 L (fun k => A k + B k) ≤ mass μ 0 0 L A + mass μ 0 0 L B := by
  rw [mass_zero, mass_zero, mass_zero, ← lintegral_add_left' ha.eNorm]
  exact lintegral_mono fun _ => eNorm_add_le ..

def finitePart (ρ : ℝ → ℝ) (α d L : ℝ) (p : ℝ → ℝ)
    (f : ℝ → Jet (domain ε) 1) (y k : ℝ) :=
  finiteSymbol ρ d α (coeff α) (weight p) (domain ε) (L*k) y (profile (f k))

theorem finite_deriv (hH : ∀ k (y : domain ε), H k y = dx ρ α d (L*k) p (f k) y)
    (hh : Integrable H μ) (x : ℝ) (y : domain ε)
    (hi : Integrable (finitePart ρ α d L p f y) μ)
    (hj : Integrable (KernelAssembly.linearDx α (weight p) L 0 y f) μ) :
    HasDerivAt
      (fun s => ∫ k, phase (k*(x+L*s)) * finitePart ρ α d L p f y k ∂μ)
      ((∫ k, KernelAssembly.linearDx α (weight p) L x y f k ∂μ) + synth μ H x y) 0 := by
  let b := fun k : ℝ => (↑(k*L) * Complex.I) * full α (weight p) (L*k) y (f k)
  have hb : Integrable b μ := by
    unfold KernelAssembly.linearDx at hj
    simpa [b, phase] using hj
  have ht : Integrable (fun k => H k y) μ :=
    (ContinuousMap.evalCLM ℂ (M := ℂ) y).integrable_comp hh
  have he (k : ℝ) : b k + H k y = (↑(k*L) * Complex.I) * finitePart ρ α d L p f y k := by
    rw [hH, dx, changeSymbol, mul_comm L k]
    unfold b finitePart
    rw [mul_comm L k]
    ring
  have hu : Integrable (fun k => b k + H k y) μ := hb.add ht
  have h := KernelAssembly.phase_deriv hi hu he x
  simp_rw [mul_add (phase _)] at h
  rw [integral_add (KernelAssembly.phase_times hb x) (KernelAssembly.phase_times ht x),
    ← evaluate hh] at h
  exact h

variable {F G' : ℕ → ℝ → Jet (domain ε) 1}

theorem series_graph (hF : Wiener.Absolute μ (Wiener.joint 1 0 L) F)
    (hL : 0 ≤ L) :
    IsGraph μ 0 0 L (dX L (fun k => ∑' j, F j k)) :=
  ((KernelSeries.sum_graph hF le_rfl).dx hL).1

theorem series_synth (hF : Wiener.Absolute μ (Wiener.joint 1 0 L) F)
    (hL : 0 ≤ L) (x : ℝ) :
    synth μ (dX L (fun k => ∑' j, F j k)) x =
      ∑' j, synth μ (dX L (F j)) x := by
  have h := (KernelSeries.sum_graph hF le_rfl).synth_deriv le_rfl hL x 0
  have h' := KernelSeries.derivative_series hF le_rfl hL x 0
  simpa only [mul_zero, add_zero] using h.unique h'

theorem nonlinear_synth (hF : Wiener.Absolute μ (Wiener.joint 1 0 L) F)
    (hG : Wiener.Absolute μ (Wiener.joint 1 0 L) G') (hL : 0 ≤ L) (x : ℝ) :
    synth μ (dX L (KernelCutoff.nonlinear F G')) x =
      coord (domain ε) 1 0 (∑' j, synth μ (dX L (F j)) x) -
      coord (domain ε) 1 0 (∑' j, synth μ (dX L (G' j)) x) := by
  let T := coord (domain ε) 1 0
  have ha := (series_graph hF hL).integrable le_rfl
  have hb := (series_graph hG hL).integrable le_rfl
  have he : dX L (KernelCutoff.nonlinear F G') = (fun k => T
      (dX L (fun t => ∑' j, F j t) k - dX L (fun t => ∑' j, G' j t) k)) := by
    funext k
    simp only [dX, KernelCutoff.nonlinear, component_eq _ _ (by decide : 0 ≤ 1),
      ← smul_sub, map_smul]
    rfl
  have hab : Integrable (fun k => dX L (fun t => ∑' j, F j t) k -
      dX L (fun t => ∑' j, G' j t) k) μ := ha.sub hb
  rw [he, synth_map T hab, synth_sub ha hb, map_sub, series_synth hF hL,
    series_synth hG hL]

def extra (α : ℝ) (p : ℝ → ℝ) :=
  coeff α * KernelCutoff.profileBound p * (12 * 2 ^ (α+1) / (α+1)) * 128

theorem extra_nonneg (hp : KernelProfile.Signed ε p) (h₀ : 0 < α) (h₁ : α < 1) :
    0 ≤ extra α p := by
  have hq := (norm_nonneg _).trans (weight_bound hp 0)
  have hc : 0 < coeff α := HeatKernel.coefficient_pos h₀ h₁
  unfold extra
  positivity

theorem assemble_rate (hp : KernelProfile.Signed ε p) (h₀ : 0 < α) (h₁ : α < 1)
    (hd : 8 ≤ d) {C : ℝ} (hC : 0 < C)
    {M : ℝ≥0∞} (hM : M ≤ ENNReal.ofReal (1/32)) :
    ENNReal.ofReal (C * d ^ (-α)) * M +
      ENNReal.ofReal (coeff α * KernelCutoff.profileBound p * KernelCutoff.tail α d) *
        128 * M^2 ≤ ENNReal.ofReal ((C + extra α p) * d ^ (-α)) * M := by
  have hd' : 0 < d := by linarith
  have hc : 0 < coeff α := HeatKernel.coefficient_pos h₀ h₁
  have hq := (norm_nonneg _).trans (weight_bound hp 0)
  have hu := extra_nonneg hp h₀ h₁
  have h2 : M^2 ≤ M := by
    rw [sq]
    exact mul_le_of_le_one_right' (hM.trans (ENNReal.ofReal_le_one.mpr (by norm_num)))
  rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  refine add_le_add le_rfl (mul_le_mul' ?_ h2)
  have he : (128 : ℝ≥0∞) = ENNReal.ofReal 128 := by norm_num
  rw [he, ← ENNReal.ofReal_mul (by unfold KernelCutoff.tail; positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [KernelCutoff.tail, show coeff α * KernelCutoff.profileBound p *
    (12 * 2^(α+1) / (α+1) * d ^ (-1-α)) * 128 = extra α p * d ^ (-1-α) by
      unfold extra; ring]
  exact mul_le_mul_of_nonneg_left (rate_le hd α) hu

open KernelExpansion (slab)

/-- The derivative is along x+λs, and the infinite operator is the one
defined by the regularized integral. No low-frequency moment is assumed. -/
def RepresentsError (μ : Measure ℝ) (ρ : ℝ → ℝ) (α d L : ℝ) (p : ℝ → ℝ)
    (f : ℝ → Jet (domain ε) 1) (H : ℝ → C(domain ε,ℂ)) : Prop :=
  IsGraph μ 0 0 L H ∧ ∀ x (y : domain ε),
    Integrable (KernelDomain.finiteOriginal μ ρ d α (weight p) L x y f) (slab (domain ε)) ∧
    HasDerivAt (fun s => ∫ z, KernelDomain.finiteOriginal μ ρ d α (weight p) L (x+L*s) y f z
        ∂slab (domain ε))
      (KernelDomain.operatorDx μ α (weight p) L x y f + synth μ H x y) 0

theorem integral_assembly
    (hH : ∀ k (y : domain ε), H k y = dx ρ α d (L*k) p (f k) y)
    (hh : Integrable H μ) (x : ℝ) (y : domain ε) (hL : 0 ≤ L)
    (hF : Wiener.Absolute μ (Wiener.joint 1 0 L) F)
    (hG : Wiener.Absolute μ (Wiener.joint 1 0 L) G')
    (hn : Integrable (dX L (KernelCutoff.nonlinear F G')) μ)
    (hi : Integrable (finitePart ρ α d L p f y) μ)
    (hj : Integrable (KernelAssembly.linearDx α (weight p) L 0 y f) μ)
    {Z : ℂ} (he : ∀ t, (∫ z, KernelDomain.finiteOriginal μ ρ d α (weight p) L t y f z
        ∂slab (domain ε)) = Z + (∫ k, phase (k*t) * finitePart ρ α d L p f y k ∂μ) +
          coord (domain ε) 1 0 (synth μ (fun k => ∑' j, F j k) t) y)
    (he' : KernelAssembly.operatorDx μ α (weight p) L x y f =
        (∫ k, KernelAssembly.linearDx α (weight p) L x y f k ∂μ) +
        coord (domain ε) 1 0 (∑' j, synth μ (dX L (G' j)) x) y) :
    HasDerivAt (fun s => ∫ z, KernelDomain.finiteOriginal μ ρ d α (weight p) L (x+L*s) y f z
        ∂slab (domain ε)) (KernelDomain.operatorDx μ α (weight p) L x y f +
          synth μ (fun k => H k + dX L (KernelCutoff.nonlinear F G') k) x y) 0 := by
  have hlin := finite_deriv hH hh x y hi hj
  let T := (coordCLM (domain ε) 1 0 y).restrictScalars ℝ
  have h := KernelSeries.derivative_series hF le_rfl hL x 0
  simp only [mul_zero, add_zero] at h
  have hm := T.hasFDerivAt.comp_hasDerivAt (0:ℝ) h
  simp_rw [he]
  rw [KernelDomain.operatorDx_one, he', synth_add hh hn,
    nonlinear_synth hF hG hL, add_apply, sub_apply]
  convert (hlin.const_add Z).add hm using 1
  · rfl
  change _ = _ + coord (domain ε) 1 0 _ y
  abel

variable [SigmaFinite μ]

set_option maxHeartbeats 600000 in
/-- Proposition 3.16(d) in the (0,0) norm. A single coefficient works
for all x and y and for the entire frequency measure, including k=0.
The constant is independent of the graph, the dilation and the cutoff scale. -/
theorem nl_N5_d (hp : KernelProfile.Signed ε p) (hρ : Window ρ) (hs : ContDiff ℝ ∞ ρ)
    (hen : ∀ x, ρ (-x) = ρ x) (h₀ : 0 < α) (h₁ : α < 1) (hm : StripMeasure μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 8 ≤ d → ∀ L : ℝ, 0 < L →
      ∀ (f : ℝ → Jet (domain ε) 1), IsGraph μ 1 0 L f →
      mass μ 1 0 L f ≤ ENNReal.ofReal (1/32) → RealGraph μ f →
      ∃ H : ℝ → C(domain ε,ℂ), RepresentsError μ ρ α d L p f H ∧
        mass μ 0 0 L H ≤ ENNReal.ofReal (C * d ^ (-α)) * mass μ 1 0 L f := by
  obtain ⟨C,hC,h⟩ := linear_graph (μ := μ) hp hρ hs hen h₀ h₁
  have hc : 0 ≤ coeff α := (HeatKernel.coefficient_pos h₀ h₁).le
  refine ⟨C + extra α p, add_pos_of_pos_of_nonneg hC (extra_nonneg hp h₀ h₁),
    fun d hd L hL f hf hsmall hr => ?_⟩
  obtain ⟨F,hF,_,hfin⟩ := KernelAssembly.proposition_finite hp h₀ h₁ hc
    hρ.plateau hρ.measurable hρ.bound hρ.support hd hm hf hL hsmall hr
  obtain ⟨G',hG,_,_,hinf⟩ := KernelAssembly.proposition_infinite hp h₀ h₁ hm hf hL hsmall hr
  have hi (y : domain ε) : Integrable (finitePart ρ α d L p f y) μ := by
    unfold finitePart weight
    simpa [phase] using (hfin 0 y).2.2.1
  have hj (y : domain ε) := (hinf 0 y).2.2.2.1
  obtain ⟨H,hH,hg,hb⟩ := h d hd L hL f hf hi hj
  have ha := (KernelCutoff.nl_N5_d_nonlinear hm hp h₀ h₁ hc hL.le hd hρ.measurable
    hρ.range hρ.plateau hf hsmall hF hG).2
  have hz : AEStronglyMeasurable (KernelCutoff.nonlinear F G') μ :=
    (component (domain ε) 1 0).continuous.comp_aestronglyMeasurable
      ((hF.graph le_rfl).measurable.sub (hG.graph le_rfl).measurable)
  have hn : IsGraph μ 0 0 L (dX L (KernelCutoff.nonlinear F G')) := by
    refine ⟨measurable_dX hz _,ha.trans_lt ?_⟩
    have htop := hf.finite
    finiteness
  have ht := (mass_add_bound (B := dX L (KernelCutoff.nonlinear F G')) hg.measurable L).trans
    ((add_le_add hb ha).trans (assemble_rate hp h₀ h₁ hd hC hsmall))
  refine ⟨_,⟨⟨hg.measurable.add hn.measurable,ht.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.finite)⟩,fun x y => ?_⟩,ht⟩
  exact ⟨(hfin x y).2.1, integral_assembly hH (hg.integrable le_rfl) x y hL.le
    hF.summable hG.summable (hn.integrable le_rfl) (hi y) (hj y)
    (fun t => (hfin t y).2.2.2) (hinf x y).2.2.2.2.1⟩

/-- Convergence in the Fourier norm. Each member of the family
represents the difference of the actual scaled derivatives. -/
theorem nl_N5_d_limit (hp : KernelProfile.Signed ε p) (hρ : Window ρ) (hs : ContDiff ℝ ∞ ρ)
    (hen : ∀ x, ρ (-x) = ρ x) (h₀ : 0 < α) (h₁ : α < 1) (hm : StripMeasure μ)
    (hL : 0 < L) (hf : IsGraph μ 1 0 L f)
    (hsmall : mass μ 1 0 L f ≤ ENNReal.ofReal (1/32)) (hr : RealGraph μ f) :
    ∃ H : ℝ → ℝ → C(domain ε,ℂ),
      (∀ d : ℝ, 8 ≤ d → RepresentsError μ ρ α d L p f (H d)) ∧
      Tendsto (fun d => mass μ 0 0 L (H d)) atTop (𝓝 0) := by
  obtain ⟨C,_,h⟩ := nl_N5_d hp hρ hs hen h₀ h₁ hm
  choose! H hH using fun d hd => h d hd L hL f hf hsmall hr
  refine ⟨H,fun d hd => (hH d hd).1,?_⟩
  have ht := ENNReal.Tendsto.mul_const
    (ENNReal.tendsto_ofReal ((tendsto_rpow_neg_atTop h₀).const_mul C)) (.inr hf.finite.ne)
  rw [mul_zero, ENNReal.ofReal_zero, zero_mul] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds ht (.of_forall fun _ => zero_le)
    ((eventually_ge_atTop 8).mono fun d hd => (hH d hd).2)

end Synthesis

section Energy

/-- The square of the weight in the diamond norm is |p|. -/
def energy (ε : ℝ) (p : ℝ → ℝ) (g : ℝ → ℂ) :=
  Real.sqrt (∫ t in domain ε, |p t| * ‖g t‖^2)

theorem energy_eq {F : C(domain ε,ℂ)} {g : ℝ → ℂ}
    (hg : ∀ y : domain ε, F y = g y) :
    energy ε p g = ModeContinuity.weighted (fun y => Real.sqrt |p y|) F := by
  unfold energy ModeContinuity.weighted
  congr 1
  refine setIntegral_congr_fun (domain_compact ε).measurableSet fun y hy => ?_
  rw [ModeContinuity.ext_apply _ hy, hg, mul_pow, Real.sq_sqrt (abs_nonneg _)]

theorem energy_profile (u : Jet (domain ε) m) :
    energy ε p (profile u) =
      ModeContinuity.weighted (fun y => Real.sqrt |p y|) (coord (domain ε) m 0 u) :=
  energy_eq fun y => (rep_of_mem _ y.property).symm

theorem mass_abs (hp : KernelProfile.Signed ε p) :
    (∫ y in domain ε, |p y|) = 2 := by
  rw [show domain ε = ModeLeibniz.profile ε from union_comm _ _]
  simpa only [Real.sq_sqrt (abs_nonneg _)] using hp.normalization

theorem energy_sq (ε : ℝ) (p : ℝ → ℝ) (g : ℝ → ℂ) :
    (energy ε p g)^2 = ∫ t in domain ε, |p t| * ‖g t‖^2 :=
  Real.sq_sqrt (integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))

theorem energy_nonneg (ε : ℝ) (p : ℝ → ℝ) (g : ℝ → ℂ) : 0 ≤ energy ε p g :=
  Real.sqrt_nonneg _

/-- Cauchy-Schwarz with the exact mass 2, by completing the square.
The pairing is insensitive to values on the zero set of the profile. -/
theorem weighted_integral (hp : KernelProfile.Signed ε p) {g : ℝ → ℂ}
    (hg : ContinuousOn g (domain ε)) :
    (∫ y in domain ε, |p y| * ‖g y‖) ≤ Real.sqrt 2 * energy ε p g := by
  let b := ∫ y in domain ε, |p y| * ‖g y‖
  have hc := hp.regular.continuous.abs
  have hi : IntegrableOn (fun y => |p y| * ‖g y‖^2) (domain ε) :=
    (hc.continuousOn.mul (hg.norm.pow 2)).integrableOn_compact (domain_compact ε)
  have hj : IntegrableOn (fun y => |p y| * ‖g y‖) (domain ε) :=
    (hc.continuousOn.mul hg.norm).integrableOn_compact (domain_compact ε)
  have hk := hc.continuousOn.integrableOn_compact (μ := volume) (domain_compact ε)
  have hn : 0 ≤ ∫ t in domain ε, (|p t| * ‖g t‖^2 + (b^2/4) * |p t|) -
      b * (|p t| * ‖g t‖) := by
    refine integral_nonneg fun t => ?_
    change 0 ≤ _
    nlinarith only [mul_nonneg (abs_nonneg (p t)) (sq_nonneg (‖g t‖ - b/2))]
  have hi' : IntegrableOn (fun t => |p t| * ‖g t‖^2 + (b^2/4) * |p t|) (domain ε) :=
    hi.add (hk.const_mul _)
  rw [integral_sub hi' (hj.const_mul b), integral_add hi (hk.const_mul _),
    integral_const_mul, integral_const_mul, mass_abs hp, ← energy_sq] at hn
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (energy_nonneg ..))
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  unfold b at hn
  nlinarith only [hn]

def sourceSize (ε : ℝ) (p : ℝ → ℝ) (g : ℝ → ℂ) :=
  ∫ y in domain ε, |p y| * ‖g y‖

theorem source_nonneg (ε : ℝ) (p : ℝ → ℝ) (g : ℝ → ℂ) : 0 ≤ sourceSize ε p g :=
  integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)

theorem energy_bound (hp : KernelProfile.Signed ε p) {g h : ℝ → ℂ}
    (hg : ContinuousOn g (domain ε)) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ y ∈ domain ε, ‖h y‖ ≤ K * (‖g y‖ + sourceSize ε p g)) :
    energy ε p h ≤ 4*K * energy ε p g := by
  let E := energy ε p g
  have hE : 0 ≤ E := energy_nonneg ..
  have hs : (sourceSize ε p g)^2 ≤ 2*E^2 := by
    have h := pow_le_pow_left₀ (source_nonneg ε p g) (weighted_integral hp hg) 2
    rwa [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at h
  have hc := hp.regular.continuous.abs
  have hi : IntegrableOn (fun y => |p y| * ‖g y‖^2) (domain ε) :=
    (hc.continuousOn.mul (hg.norm.pow 2)).integrableOn_compact (domain_compact ε)
  have hj : IntegrableOn (fun y => (2*E^2) * |p y|) (domain ε) :=
    (hc.continuousOn.integrableOn_compact (μ := volume) (domain_compact ε)).const_mul _
  have ht : IntegrableOn (fun y => |p y| * ‖g y‖^2 + (2*E^2) * |p y|) (domain ε) := hi.add hj
  have hle : ∫ y in domain ε, |p y| * ‖h y‖^2 ≤
      ∫ y in domain ε, (2*K^2) * (|p y| * ‖g y‖^2 + (2*E^2) * |p y|) := by
    refine integral_mono_of_nonneg (.of_forall fun y =>
      mul_nonneg (abs_nonneg _) (sq_nonneg _)) (ht.const_mul _) ?_
    filter_upwards [ae_restrict_mem (domain_compact ε).measurableSet] with y hy
    have ht' : (‖g y‖ + sourceSize ε p g)^2 ≤ 2*(‖g y‖^2 + 2*E^2) := by
      nlinarith only [hs, sq_nonneg (‖g y‖ - sourceSize ε p g)]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb y hy) 2)
      (abs_nonneg (p y))).trans ?_
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht' (sq_nonneg K))
      (abs_nonneg (p y))).trans_eq ?_
    ring
  rw [integral_const_mul,integral_add hi hj,integral_const_mul,mass_abs hp,← energy_sq ε p g] at hle
  apply le_of_sq_le_sq _ (by have := energy_nonneg ε p g; positivity)
  rw [energy_sq]
  refine hle.trans ?_
  unfold E
  nlinarith only [mul_nonneg (sq_nonneg K) (sq_nonneg (energy ε p g))]

theorem pairing_source (p : ℝ → ℝ) (u : Jet (domain ε) m) :
    ‖pairing (weight p) u‖ ≤ sourceSize ε p (profile u) := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [sourceSize, weight, norm_mul, Complex.norm_real, Real.norm_eq_abs]

theorem residual_source (hp : KernelProfile.Signed ε p) (hρ : Window ρ)
    (h₀ : 0 < α) (h₁ : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ d κ : ℝ, 8 ≤ d → ∀ (m : ℕ) (u : Jet (domain ε) m),
      ∀ y ∈ domain ε, ‖residual ρ α d κ p u y‖ ≤
        C * d ^ (-1-α) * (‖profile u y‖ + sourceSize ε p (profile u)) := by
  obtain ⟨C,hC,h⟩ := diff_bound hρ h₀ h₁
  let K := max (TruncatedDrift.errorConst α p 0) C
  have hK : 0 < K := hC.trans_le (le_max_right _ _)
  refine ⟨K,hK,fun d κ hd m u y hy => ?_⟩
  have hd' : 0 < d := by linarith
  rw [residual, mul_add]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((drift_bound hp hρ h₀ h₁ hd hy).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) (norm_nonneg _)
  have hi : IntegrableOn (fun t => |p t| * ‖profile u t‖) (domain ε) :=
    (hp.regular.continuous.abs.continuousOn.mul (profile_on u).norm).integrableOn_compact
      (domain_compact ε)
  rw [sourceSize, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul _) ?_
  filter_upwards [ae_restrict_mem (domain_compact ε).measurableSet] with t ht
  simp only [norm_mul, weight, Complex.norm_real, Real.norm_eq_abs]
  rw [mul_assoc |diff ρ α d κ (y-t)|]
  exact mul_le_mul_of_nonneg_right ((h d κ (y-t) hd (by
    linarith [(near_diameter hp.small.2 hy).1 t ht])).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
      (mul_nonneg (abs_nonneg _) (norm_nonneg _))

/-- Residual, high-frequency and differentiated estimates for the
weighted L² seminorm, allowing the profile to vanish. -/
theorem nl_N5_energy (hp : KernelProfile.Signed ε p) (hρ : Window ρ)
    (hs : ContDiff ℝ ∞ ρ) (hen : ∀ x, ρ (-x) = ρ x) (h₀ : 0 < α) (h₁ : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ d κ : ℝ, 8 ≤ d → ∀ (m : ℕ) (u : Jet (domain ε) m),
      let E := energy ε p (profile u)
      energy ε p (residual ρ α d κ p u) ≤ C * d ^ (-1-α) * E ∧
      (Real.sqrt d ≤ |κ| * d → energy ε p (changeSymbol ρ α d κ p u) ≤
        C * d ^ (-1-α) * E) ∧
      energy ε p (dx ρ α d κ p u) ≤
        C * (d ^ (-α) + |κ| * d ^ (-1-α)) * E := by
  obtain ⟨A,hA,ha⟩ := high_scalar hρ hs hen h₀ h₁
  obtain ⟨B,hB,hb⟩ := dx_scalar hρ hs hen h₀ h₁
  obtain ⟨R,hR,hr⟩ := residual_source hp hρ h₀ h₁
  let C := A+B+R
  have hC : 0 < C := by unfold C; positivity
  refine ⟨4*C,by positivity,fun d κ hd m u => ?_⟩
  intro E
  have hd' : 0 < d := by linarith
  let M := fun y => ‖profile u y‖ + sourceSize ε p (profile u)
  have hm (y : ℝ) : 0 ≤ M y := add_nonneg (norm_nonneg _) (source_nonneg ..)
  have hp' (y : ℝ) : ‖pairing (weight p) u‖ ≤ M y :=
    (pairing_source p u).trans (le_add_of_nonneg_left (norm_nonneg _))
  have ha' (y) (hy : y ∈ domain ε) : ‖changeSymbol ρ α d κ p u y‖ ≤
      (|scalar ρ α d κ| + R * d ^ (-1-α)) * M y := by
    rw [nl_N5lin hp hρ hen h₀ h₁ hd κ u hy, add_mul]
    refine (norm_add_le ..).trans (add_le_add ?_ (hr d κ hd m u y hy))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hp' y) (abs_nonneg _)
  constructor
  · rw [mul_assoc 4 C]
    refine energy_bound hp (profile_on u) (by positivity) fun y hy => ?_
    exact (hr d κ hd m u y hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by unfold C; linarith) (by positivity)) (hm _))
  constructor
  · intro hk
    rw [mul_assoc 4 C]
    refine energy_bound hp (profile_on u) (by positivity) fun y hy =>
      (ha' y hy).trans (mul_le_mul_of_nonneg_right ?_ (hm _))
    refine (add_le_add (ha d κ hd hk) le_rfl).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by unfold C; linarith) (by positivity)
  · rw [mul_assoc 4 C]
    refine energy_bound hp (profile_on u) (by positivity) fun y hy => ?_
    rw [dx,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (ha' y hy) (abs_nonneg _)).trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (hm y)
    rw [mul_add,mul_add C,mul_left_comm |κ| R]
    have he := (hb d κ hd).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hB.le)
    exact add_le_add (he.trans (mul_le_mul_of_nonneg_right (by unfold C; linarith)
      (by positivity))) (mul_le_mul_of_nonneg_right (by unfold C; linarith) (by positivity))

end Energy

section Jets

/-- A bound in the genuine sum norm, with all vertical derivative
coordinates realized by one jet on both closed components. -/
def Controlled (ε : ℝ) (m : ℕ) (F : ℝ → ℂ) (B : ℝ) : Prop :=
  ∃ u : Jet (domain ε) m, (∀ y : domain ε, coord (domain ε) m 0 u y = F y) ∧ ‖u‖ ≤ B

variable {a b : ℝ} {F W : ℝ → ℂ}

theorem Controlled.smooth (h : Controlled ε m F a) (hp : KernelProfile.Signed ε p) :
    ContDiffOn ℝ m F (domain ε) := by
  obtain ⟨u,hu,_⟩ := h
  obtain ⟨hl,hd⟩ := domain_geometry hp.small.1 hp.small.2
  refine (contDiffOn_rep _ _ hl hd u).congr ?_
  intro y hy
  rw [rep_of_mem _ hy]
  exact (hu ⟨y,hy⟩).symm

theorem Controlled.mono (h : Controlled ε m F a) (hab : a ≤ b) : Controlled ε m F b := by
  obtain ⟨u,hu,hb⟩ := h
  exact ⟨u,hu,hb.trans hab⟩

theorem Controlled.congr (h : Controlled ε m F a) (he : EqOn F W (domain ε)) :
    Controlled ε m W a := by
  obtain ⟨u,hu,hb⟩ := h
  exact ⟨u,fun y => (hu y).trans (he y.2),hb⟩

theorem Controlled.add (h : Controlled ε m F a) (h' : Controlled ε m W b) :
    Controlled ε m (fun y => F y + W y) (a+b) := by
  obtain ⟨u,hu,hb⟩ := h
  obtain ⟨v,hv,hc⟩ := h'
  refine ⟨u+v,fun y => ?_,(norm_add_le ..).trans (add_le_add hb hc)⟩
  rw [map_add, add_apply, hu, hv]

theorem Controlled.scale (h : Controlled ε m F a) (c : ℂ) :
    Controlled ε m (fun y => c * F y) (‖c‖ * a) := by
  obtain ⟨u,hu,hb⟩ := h
  refine ⟨c • u,fun y => ?_,?_⟩
  · rw [map_smul, smul_apply, hu, smul_eq_mul]
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)

theorem Controlled.mul_profile (h : Controlled ε m F a) (u : Jet (domain ε) m) :
    Controlled ε m (fun y => F y * profile u y) (2^(m+1) * a * ‖u‖) := by
  obtain ⟨v,hv,hb⟩ := h
  refine ⟨prodCLM (domain ε) m v u,fun y => ?_,(norm_prodCLM_le ..).trans ?_⟩
  · simp only [coord_zero_prod, mul_apply, hv, profile, rep_of_mem _ y.2]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hb (norm_nonneg _)
    (by positivity)) (norm_nonneg _)

theorem controlled_of_bounds (hp : KernelProfile.Signed ε p)
    (hf : ContDiffOn ℝ m F (domain ε)) (ha : 0 ≤ a)
    (hb : ∀ j ≤ m, ∀ y ∈ domain ε, ‖iteratedDerivWithin j F (domain ε) y‖ ≤ a) :
    Controlled ε m F ((m+1:ℝ) * a) := by
  have hu := (domain_geometry hp.small.1 hp.small.2).2
  let u := ofContDiffOn (domain ε) m hu F hf
  refine ⟨u,fun y => ?_,?_⟩
  · simp [u]
  rw [norm_eq_sum]
  calc
    _ ≤ ∑ _i : Fin (m+1), a := by
      refine Finset.sum_le_sum fun i _ => (ContinuousMap.norm_le _ ha).mpr fun y => ?_
      rw [show u = ofContDiffOn (domain ε) m hu F hf from rfl,coord_ofContDiffOn]
      exact hb i (Nat.le_of_lt_succ i.isLt) y y.2
    _ = _ := by simp

theorem controlled_const (hp : KernelProfile.Signed ε p) (m : ℕ) (c : ℂ) :
    Controlled ε m (fun _ => c) ((m+1:ℝ) * ‖c‖) := by
  refine controlled_of_bounds hp contDiffOn_const (norm_nonneg _) ?_
  intro i _ y _
  rw [iteratedDerivWithin_const]
  split <;> simp

theorem controlled_drift (hp : KernelProfile.Signed ε p) {V : ℝ → ℝ}
    (hv : ContDiffOn ℝ ∞ V (domain ε)) (ha : 0 ≤ a)
    (hb : ∀ j ≤ m, ∀ y ∈ domain ε, ‖iteratedDerivWithin j V (domain ε) y‖ ≤ a) :
    Controlled ε m (fun y => -(V y : ℂ)) ((m+1:ℝ) * a) := by
  have hu := (domain_geometry hp.small.1 hp.small.2).2
  have hh : ContDiffOn ℝ ∞ (fun t => -(V t : ℂ)) (domain ε) :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hv).neg
  refine controlled_of_bounds hp (hh.of_le (by simp)) ha fun i hi y hy => ?_
  rw [KernelIdentification.negative_real_jets hu hv
      (F := fun y => -(V y : ℂ)) (fun _ _ => rfl) i hy,
    norm_neg,Complex.norm_real]
  exact hb i hi y hy

theorem drift_jet (hp : KernelProfile.Signed ε p) (hρ : Window ρ)
    (h₀ : 0 < α) (h₁ : α < 1) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 8 ≤ d →
      Controlled ε m (fun y => -((Ud ρ α ε d p y - U α ε p y : ℝ) : ℂ)) (C*d^(-1-α)) := by
  let A := fun j => ‖TruncatedDrift.errorConst α p j‖
  let B := 1 + ∑ j ∈ Finset.range (m+1), A j
  have hb : 0 < B := by unfold B A; positivity
  refine ⟨(m+1:ℝ)*B,by positivity,fun d hd => ?_⟩
  have hd' : 0 < d := by linarith
  have he : domain ε = ModeLeibniz.profile ε := union_comm _ _
  have hD : ContDiffOn ℝ ∞ (Ud ρ α ε d p - U α ε p) (domain ε) := by
    rw [he]
    exact (TruncatedDrift.Ud_smooth h₀ h₁ hp hρ hd).sub (TruncatedDrift.U_smooth h₀ h₁ hp).contDiffOn
  rw [mul_assoc]
  refine controlled_drift hp hD (by positivity) fun j hj y hy => ?_
  rw [he] at hy ⊢
  refine (TruncatedDrift.error_bound h₀ h₁ hp hρ hd hy j).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact (le_abs_self _).trans ((Finset.single_le_sum (f := A) (fun i _ => norm_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans (le_add_of_nonneg_left zero_le_one))

theorem full_drift_jet (hp : KernelProfile.Signed ε p) (h₀ : 0 < α)
    (h₁ : α < 1) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ Controlled ε m (fun y => -(U α ε p y : ℂ)) C := by
  have h : ContDiffOn ℝ m (fun y => -(U α ε p y : ℂ)) (domain ε) :=
    (Complex.ofRealCLM.contDiff.comp
      ((TruncatedDrift.U_smooth h₀ h₁ hp).of_le (by simp))).neg.contDiffOn
  obtain ⟨u,hu,_⟩ := (domain_iff_unique_jet m hp.small.1 hp.small.2 _).mp h
  exact ⟨1+‖u‖, by positivity,u,hu,le_add_of_nonneg_left zero_le_one⟩

/-- Smoothness of p times the graph amplitude on the whole line.
The graph itself need only be Cᵐ on the two closed strips. -/
theorem source_smooth (hp : KernelProfile.Signed ε p) (u : Jet (domain ε) m) :
    ContDiff ℝ m (weight p * profile u) := by
  obtain ⟨hl,hu⟩ := domain_geometry hp.small.1 hp.small.2
  have hg : ContDiffOn ℝ m (profile u) (domain ε) := contDiffOn_rep _ _ hl hu u
  have hs : tsupport p ⊆ domain ε := by
    rw [show domain ε = ModeLeibniz.profile ε from union_comm _ _]
    exact TruncatedDrift.profile_support hp
  have hr := FrontGainBounds.smooth_product (domain_compact ε).isClosed hu hp.regular hs
    (Complex.reCLM.contDiff.comp_contDiffOn hg)
  have hi := FrontGainBounds.smooth_product (domain_compact ε).isClosed hu hp.regular hs
    (Complex.imCLM.contDiff.comp_contDiffOn hg)
  have he : weight p * profile u = fun y =>
      (↑((p * (Complex.reCLM ∘ profile u)) y) : ℂ) +
      ↑((p * (Complex.imCLM ∘ profile u)) y) * Complex.I := by
    funext y
    simp only [weight, Pi.mul_apply, Function.comp_apply, Complex.reCLM_apply,
      Complex.imCLM_apply, Complex.ofReal_mul, mul_assoc, ← mul_add, Complex.re_add_im]
  rw [he]
  exact (Complex.ofRealCLM.contDiff.comp hr).add
    ((Complex.ofRealCLM.contDiff.comp hi).mul contDiff_const)

theorem source_support (hp : KernelProfile.Signed ε p) (u : Jet (domain ε) m) :
    tsupport (weight p * profile u) ⊆ domain ε := by
  refine closure_minimal (fun t ht => by_contra fun h => ht ?_) (domain_compact ε).isClosed
  rw [show domain ε = ModeLeibniz.profile ε from union_comm _ _] at h
  simp [weight,hp.supported t h]

theorem source_bound (hp : KernelProfile.Signed ε p) (m : ℕ) :
    ∃ P : ℝ, 0 < P ∧ ∀ (u : Jet (domain ε) m) (n : ℕ), n ≤ m →
      ∀ y ∈ domain ε, ‖iteratedDeriv n (weight p * profile u) y‖ ≤ P * ‖u‖ := by
  let A := 1 + ∑ j ∈ Finset.range (m+1), hp.supNorm (domain ε) j
  have ha : 0 < A := by unfold A KernelProfile.Signed.supNorm; positivity
  have he : domain ε = ModeLeibniz.profile ε := union_comm _ _
  obtain ⟨hl,hu⟩ := domain_geometry hp.small.1 hp.small.2
  refine ⟨2^m * A,by positivity,fun u n hn y hy => ?_⟩
  have hp' : ContDiff ℝ n (weight p) :=
    Complex.ofRealCLM.contDiff.comp (hp.regular.of_le (by simp))
  have hu' : ContDiffOn ℝ n (profile u) (domain ε) :=
    (contDiffOn_rep _ _ hl hu u).of_le (by exact_mod_cast hn)
  have hd : ContDiff ℝ n (weight p * profile u) :=
    (source_smooth hp u).of_le (by exact_mod_cast hn)
  rw [← iteratedDerivWithin_eq_iteratedDeriv hu hd.contDiffAt hy,
    iteratedDerivWithin_mul hy hu (hp'.contDiffOn y hy) (hu' y hy)]
  calc
    _ ≤ ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * A * ‖u‖ := by
      refine norm_sum_le_of_le _ fun j hj => ?_
      have hj' := (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hn
      have h1 : ‖iteratedDeriv j (weight p) y‖ ≤ A :=
        (hp.sup_le he j y).trans ((Finset.single_le_sum (f := hp.supNorm (domain ε))
          (fun i _ => norm_nonneg _)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hj'))).trans (le_add_of_nonneg_left zero_le_one))
      have hpj : ContDiff ℝ j (weight p) := hp'.of_le
        (by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      have hjn := (Nat.sub_le n j).trans hn
      have hjet : iteratedDerivWithin (n-j) (profile u) (domain ε) y =
          Compactness.rep (component (domain ε) m (n-j) u) y :=
        component_eq_deriv _ _ hl hu u hjn hy
      rw [iteratedDerivWithin_eq_iteratedDeriv hu hpj.contDiffAt hy, norm_mul, norm_mul,
        Complex.norm_natCast, hjet, rep_of_mem _ hy]
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))
        ((((component (domain ε) m (n-j) u).norm_coe_le_norm ⟨y,hy⟩)).trans
          (norm_component_le ..)) (norm_nonneg _) (by positivity)
    _ = 2^n * A * ‖u‖ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      push_cast
      rfl
    _ ≤ _ := by gcongr; norm_num

theorem support_derivative (n : ℕ) (g : ℝ → ℂ) :
    tsupport (iteratedDeriv n g) ⊆ tsupport g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans ih

theorem convolution_jet {K g : ℝ → ℂ} (hk : Continuous K) (hg : ContDiff ℝ m g)
    (hc : HasCompactSupport g) :
    iteratedDeriv m (fun x => ∫ t, K t * g (x-t)) =
      fun x => ∫ t, K t * iteratedDeriv m g (x-t) := by
  induction m with
  | zero => simp
  | succ n ih =>
    obtain ⟨hf,hd⟩ := contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp hg
    rw [iteratedDeriv_succ, ih hf, iteratedDeriv_succ]
    have h : HasCompactSupport (iteratedDeriv n g) :=
      IsCompact.of_isClosed_subset hc isClosed_closure (support_derivative n g)
    exact funext fun x =>
      (h.hasDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℂ)
        hk.locallyIntegrable hd x).deriv

def action (K : ℝ → ℝ) (p : ℝ → ℝ) (u : Jet (domain ε) m) (y : ℝ) : ℂ :=
  ∫ t in domain ε, (K (y-t) : ℂ) * weight p t * profile u t

/-- Clamp the kernel only beyond the diameter of the two vertical
intervals. Transfer all derivatives onto the zero extension of p·u.
The argument also applies to the full kernel at its cusp. -/
theorem action_bound (hp : KernelProfile.Signed ε p) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℝ → ℝ) (A : ℝ), 0 ≤ A →
      ContinuousOn K (Icc (-3) 3) → (∀ v, |v| ≤ 3 → |K v| ≤ A) →
      ∀ u : Jet (domain ε) m, Controlled ε m (action K p u) (C * A * ‖u‖) := by
  obtain ⟨P,hP,hb⟩ := source_bound hp m
  let C := (m+1:ℝ) * P * volume.real (domain ε)
  refine ⟨1+C,by unfold C; positivity,fun K A hA hk hka u => ?_⟩
  let clamp := fun v : ℝ => max (-3) (min 3 v)
  have hc (v : ℝ) : |clamp v| ≤ 3 :=
    abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  let B := fun v => (K (clamp v) : ℂ)
  have hB : Continuous B :=
    Complex.continuous_ofReal.comp (hk.comp_continuous (f := clamp) (by unfold clamp; fun_prop)
      (fun v => abs_le.mp (hc v)))
  let g := weight p * profile u
  have hs : tsupport g ⊆ domain ε := source_support hp u
  have hgs : HasCompactSupport g := (domain_compact ε).of_isClosed_subset isClosed_closure hs
  have hg : ContDiff ℝ m g := source_smooth hp u
  let W := fun x => ∫ t, B t * g (x-t)
  have hW : ContDiff ℝ m W :=
    hgs.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ) hB.locallyIntegrable hg
  have hid (n : ℕ) (hn : n ≤ m) (y : ℝ) (hy : y ∈ domain ε) :
      iteratedDerivWithin n W (domain ε) y =
        ∫ t in domain ε, (K (y-t) : ℂ) * iteratedDeriv n g t := by
    have hn' : (n : WithTop ENat) ≤ m := by exact_mod_cast hn
    have hs' := (support_derivative n g).trans hs
    rw [iteratedDerivWithin_eq_iteratedDeriv (domain_geometry hp.small.1 hp.small.2).2
        (hW.of_le hn').contDiffAt hy]
    unfold W
    rw [convolution_jet hB (hg.of_le hn') hgs]
    refine (convolution_mul_swap (f := B) (g := iteratedDeriv n g) (μ := volume) (x := y)).trans ?_
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := domain ε)
      (f := fun t => B (y-t) * iteratedDeriv n g t) (fun t ht => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => ht (hs' h)),mul_zero])]
    refine setIntegral_congr_fun (domain_compact ε).measurableSet fun t ht => ?_
    have h : |y-t| ≤ 3 := by linarith [(near_diameter hp.small.2 hy).1 t ht]
    unfold B clamp
    rw [min_eq_right (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]
  have he : EqOn W (action K p u) (domain ε) := by
    intro y hy
    have h := hid 0 (Nat.zero_le _) y hy
    simpa only [action,g,iteratedDeriv_zero,iteratedDerivWithin_zero,Pi.mul_apply,mul_assoc] using h
  have hn : Controlled ε m W ((m+1:ℝ) * (A * (P * ‖u‖) * volume.real (domain ε))) := by
    refine controlled_of_bounds hp hW.contDiffOn (by positivity) fun n hn y hy => ?_
    rw [hid n hn y hy]
    refine norm_setIntegral_le_of_norm_le_const (domain_compact ε).measure_lt_top fun t ht => ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (hka (y-t) (by linarith [(near_diameter hp.small.2 hy).1 t ht]))
      (hb u n hn t ht) (norm_nonneg _) hA
  refine (hn.congr he).mono ?_
  unfold C
  linarith only [mul_nonneg hA (norm_nonneg u)]

theorem residual_jet (hp : KernelProfile.Signed ε p) (hρ : Window ρ)
    (h₀ : 0 < α) (h₁ : α < 1) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ d κ : ℝ, 8 ≤ d → ∀ u : Jet (domain ε) m,
      Controlled ε m (residual ρ α d κ p u) (C*d^(-1-α)*‖u‖) := by
  obtain ⟨A,hA,ha⟩ := drift_jet hp hρ h₀ h₁ m
  obtain ⟨B,hB,hb⟩ := action_bound hp m
  obtain ⟨R,hR,hr⟩ := diff_bound hρ h₀ h₁
  refine ⟨2^(m+1)*A + B*R,by positivity,fun d κ hd u => ?_⟩
  have hd' : 0 < d := by linarith
  have hv : ContinuousOn (diff ρ α d κ) (Icc (-3) 3) :=
    (TruncatedGeneral.Gdiff_smooth hρ h₀ h₁ hd κ).continuousOn.mono
      (fun v hv => show |v| < 4 from (abs_le.mpr hv).trans_lt (by norm_num))
  have ht := hb _ (R*d^(-1-α)) (by positivity) hv (fun v => hr d κ v hd) u
  refine (((ha d hd).mul_profile u).add ht).mono ?_
  exact le_of_eq (by ring)

theorem rank_jet (hp : KernelProfile.Signed ε p) (hρ : Window ρ)
    (hen : ∀ x, ρ (-x) = ρ x) (h₀ : 0 < α) (h₁ : α < 1) (hd : 8 ≤ d)
    (κ : ℝ) (u : Jet (domain ε) m) {R : ℝ}
    (hr : Controlled ε m (residual ρ α d κ p u) (R*‖u‖)) :
    Controlled ε m (changeSymbol ρ α d κ p u)
      (((m+1:ℝ) * volumeFactor ε p * |scalar ρ α d κ| + R)*‖u‖) := by
  have hc := controlled_const hp m ((scalar ρ α d κ : ℂ) * pairing (weight p) u)
  refine ((hc.add hr).congr fun _ hy => (nl_N5lin hp hρ hen h₀ h₁ hd κ u hy).symm).mono ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h := (weight_pairing hp u).trans (mul_le_mul_of_nonneg_left
    (norm_coord_le ..) (volumeFactor_nonneg hp))
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (abs_nonneg _)) (by positivity)) le_rfl).trans_eq ?_
  ring

theorem dx_jet (hp : KernelProfile.Signed ε p) (hρ : Window ρ)
    (hs : ContDiff ℝ ∞ ρ) (hen : ∀ x, ρ (-x) = ρ x) (h₀ : 0 < α) (h₁ : α < 1) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ d κ : ℝ, 8 ≤ d → ∀ u : Jet (domain ε) m,
      Controlled ε m (dx ρ α d κ p u)
        (C * (min (|κ| ^ α) (d ^ (-α)) + |κ| * d ^ (-1-α)) * ‖u‖) := by
  obtain ⟨R,hR,hr⟩ := residual_jet hp hρ h₀ h₁ m
  obtain ⟨B,hB,hb⟩ := dx_scalar hρ hs hen h₀ h₁
  let M := (m+1:ℝ) * volumeFactor ε p
  have hm : 0 ≤ M := mul_nonneg (by positivity) (volumeFactor_nonneg hp)
  let C := M * B + R
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,fun d κ hd u => ?_⟩
  have hd' : 0 < d := by linarith
  have h := rank_jet hp hρ hen h₀ h₁ hd κ u (hr d κ hd u)
  refine (h.scale (↑κ * Complex.I)).mono ?_
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  change |κ| * (M * _ + _) ≤ _
  rw [mul_add, mul_left_comm |κ| M, mul_left_comm |κ| R, mul_add C]
  apply add_le_add
  · refine (mul_le_mul_of_nonneg_left (hb d κ hd) hm).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hR.le)
      (le_min (by positivity) (by positivity))
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (mul_nonneg hm hB.le)) (by positivity)

/-- The three Cᵐ estimates in (nl:N5lin), (nl:N5high) and (nl:N5all). -/
theorem nl_N5_cm (hp : KernelProfile.Signed ε p) (hρ : Window ρ)
    (hs : ContDiff ℝ ∞ ρ) (hen : ∀ x, ρ (-x) = ρ x) (h₀ : 0 < α) (h₁ : α < 1) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ d κ : ℝ, 8 ≤ d → ∀ u : Jet (domain ε) m,
      Controlled ε m (residual ρ α d κ p u) (C*d^(-1-α)*‖u‖) ∧
      (Real.sqrt d ≤ |κ| * d →
        Controlled ε m (changeSymbol ρ α d κ p u) (C*d^(-1-α)*‖u‖)) ∧
      Controlled ε m (dx ρ α d κ p u) (C * (d ^ (-α) + |κ| * d ^ (-1-α)) * ‖u‖) := by
  obtain ⟨R,hR,hr⟩ := residual_jet hp hρ h₀ h₁ m
  obtain ⟨B,hB,hb⟩ := dx_jet hp hρ hs hen h₀ h₁ m
  obtain ⟨A,hA,ha⟩ := high_scalar hρ hs hen h₀ h₁
  let M := (m+1:ℝ) * volumeFactor ε p
  have hm : 0 ≤ M := mul_nonneg (by positivity) (volumeFactor_nonneg hp)
  let C := M*A+R+B
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,fun d κ hd u => ?_⟩
  have hd' : 0 < d := by linarith
  refine ⟨(hr d κ hd u).mono ?_,fun hk => ?_,(hb d κ hd u).mono ?_⟩
  · have : R ≤ C := by unfold C; nlinarith
    gcongr
  · refine (rank_jet hp hρ hen h₀ h₁ hd κ u (hr d κ hd u)).mono
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine (add_le_add (mul_le_mul_of_nonneg_left (ha d κ hd hk) hm) le_rfl).trans ?_
    rw [← mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB.le) (by positivity)
  · have hBC : B ≤ C := le_add_of_nonneg_left (by positivity)
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (add_le_add (min_le_right _ _) le_rfl) hB.le).trans
      (mul_le_mul_of_nonneg_right hBC (by positivity))) (norm_nonneg _)

end Jets

end Gsqg.KernelLinearCutoff

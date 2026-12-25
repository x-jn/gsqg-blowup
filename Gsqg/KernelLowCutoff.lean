module

public import Gsqg.KernelLinearCutoff

@[expose] public section

/-! # Individual low-frequency symbols and the sharp cutoff rate

The proof of (nl:N5low) uses the estimate for the difference and the
full multiplier acting on the smooth compact extension of p·u.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
noncomputable section

namespace Gsqg.KernelLinearCutoff

open VerticalJet KernelInfinity GraphIncrement
open TruncatedDrift (Window)
open TruncatedGeneral (gamma)
open FrozenKernel (G)
open KernelAssembly (finiteSymbol)
open Multilinear (phase)

variable {α ε d : ℝ} {p ρ : ℝ → ℝ} {m : ℕ} {F : ℝ → ℂ} {a : ℝ}

section Jets

theorem Controlled.bound (h : Controlled ε m F a) (hp : KernelProfile.Signed ε p)
    (u : Jet (domain ε) m) (hu : ∀ y : domain ε, coord (domain ε) m 0 u y = F y) : ‖u‖ ≤ a := by
  obtain ⟨v,hv,hb⟩ := h
  obtain ⟨hl,hd⟩ := domain_geometry hp.small.1 hp.small.2
  have he : u = v := coord_zero_injective _ _ hl hd
    (ContinuousMap.ext fun y => (hu y).trans (hv y).symm)
  rw [he]
  exact hb

def fullDx (α κ : ℝ) (p : ℝ → ℝ) (u : Jet (domain ε) m) (y : ℝ) :=
  (↑κ * Complex.I) * full α (weight p) κ y u

def finiteDx (ρ : ℝ → ℝ) (α d κ : ℝ) (p : ℝ → ℝ) (u : Jet (domain ε) m) (y : ℝ) :=
  (↑κ * Complex.I) * finiteSymbol ρ d α (coeff α) (weight p) (domain ε) κ y (profile u)

set_option maxHeartbeats 500000 in
theorem full_low (hp : KernelProfile.Signed ε p) (h₀ : 0 < α) (h₁ : α < 1) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ κ : ℝ, |κ| ≤ 1 → ∀ u : Jet (domain ε) m,
      Controlled ε m (fullDx α κ p u) (C * |κ| ^ α * ‖u‖) := by
  obtain ⟨A,hA,ha⟩ := full_drift_jet hp h₀ h₁ m
  obtain ⟨B,hB,hb⟩ := action_bound hp m
  have hg := FrozenKernel.g_pos h₁
  let C := 2^(m+1)*A + B*FrozenKernel.g α
  refine ⟨C,by unfold C; positivity,fun κ hk u => ?_⟩
  by_cases hz : κ = 0
  · have he : EqOn (fun _ => (0:ℂ)) (fullDx α κ p u) (domain ε) := by
      intro y _
      rw [fullDx, hz, Complex.ofReal_zero, zero_mul, zero_mul]
    refine ((controlled_const hp m (0:ℂ)).congr he).mono ?_
    rw [norm_zero, mul_zero, hz, abs_zero, Real.zero_rpow h₀.ne', mul_zero, zero_mul]
  have hx := abs_pos.mpr hz
  have ht := hb (G α |κ|) (FrozenKernel.g α * |κ| ^ (α-1)) (by positivity)
    (FrozenKernel.G_continuous h₀ h₁ hx.le).continuousOn
    (fun v _ => FrozenKernel.G_high h₀ h₁ hx v) u
  have he : Controlled ε m (fun y => full α (weight p) κ y u)
      (2^(m+1) * A * ‖u‖ + B * (FrozenKernel.g α * |κ| ^ (α-1)) * ‖u‖) := by
    refine ((ha.mul_profile u).add ht).congr ?_
    intro y _
    dsimp only [full, action, weight]
    rw [show weight p = (fun t => (p t : ℂ)) from rfl, KernelIdentification.infinite_shear h₀ h₁ hp]
  refine (he.scale (↑κ * Complex.I)).mono ?_
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  have ha' : |κ| * |κ| ^ (α-1) = |κ| ^ α := by
    nth_rw 1 [← Real.rpow_one |κ|]
    rw [← Real.rpow_add hx, show (1:ℝ)+(α-1) = α by ring]
  have ht' := mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_le_one hx.le hk h₁.le)
    (show 0 ≤ 2^(m+1) * A * ‖u‖ by positivity)
  calc
    _ = |κ| * (2^(m+1) * A * ‖u‖) +
        B * FrozenKernel.g α * (|κ| * |κ| ^ (α-1)) * ‖u‖ := by ring
    _ ≤ |κ| ^ α * (2^(m+1) * A * ‖u‖) + B * FrozenKernel.g α * |κ| ^ α * ‖u‖ := by
      rw [ha']
      exact add_le_add ht' le_rfl
    _ = _ := by unfold C; ring

/-- Both cutoffs individually at low frequency, with zero defined by the
differentiated symbol and with the same constant for all finite d and ∞. -/
theorem nl_N5low (hp : KernelProfile.Signed ε p) (hρ : Window ρ)
    (hs : ContDiff ℝ ∞ ρ) (hen : ∀ x, ρ (-x) = ρ x) (h₀ : 0 < α) (h₁ : α < 1) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ κ : ℝ, |κ| ≤ 1 → ∀ u : Jet (domain ε) m,
      Controlled ε m (fullDx α κ p u) (C * |κ| ^ α * ‖u‖) ∧
      ∀ d : ℝ, 8 ≤ d →
      Controlled ε m (finiteDx ρ α d κ p u) (C * |κ| ^ α * ‖u‖) := by
  obtain ⟨A,hA,ha⟩ := full_low hp h₀ h₁ m
  obtain ⟨B,hB,hb⟩ := dx_jet hp hρ hs hen h₀ h₁ m
  refine ⟨A+2*B,by positivity,fun κ hk u => ⟨(ha κ hk u).mono ?_,fun d hd => ?_⟩⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (by positivity)) (norm_nonneg _)
  have he : EqOn (fun y => fullDx α κ p u y + dx ρ α d κ p u y)
      (finiteDx ρ α d κ p u) (domain ε) := by
    intro y _
    unfold fullDx dx changeSymbol finiteDx
    ring
  refine (((ha κ hk u).add (hb d κ hd u)).congr he).mono ?_
  have hr : d ^ (-1-α) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have ht : min (|κ| ^ α) (d ^ (-α)) + |κ| * d ^ (-1-α) ≤ |κ| ^ α + |κ| ^ α :=
    add_le_add (min_le_left _ _) ((mul_le_of_le_one_right (abs_nonneg κ) hr).trans
      (Real.self_le_rpow_of_le_one (abs_nonneg _) hk h₁.le))
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hB.le)
    (norm_nonneg _))).trans_eq ?_
  ring

end Jets

section Sharpness

/-- Scaling of the differentiated rank-one factor in the paragraph
following Proposition 3.16. -/
theorem scalar_scaling (hρ : Window ρ) (h₁ : α < 1) (hd : 0 < d) (κ : ℝ) :
    κ * scalar ρ α d κ = d ^ (-α) * ((κ*d) * scalar ρ α 1 (κ*d)) := by
  by_cases hk : κ = 0
  · simp [hk]
  unfold scalar
  rw [TruncatedGeneral.gamma_scale hρ hd,
    TruncatedGeneral.G_scale h₁ hk hd, ← mul_sub,
    sub_eq_add_neg (1:ℝ) α, Real.rpow_add hd, Real.rpow_one]
  ring

/-- The normalized oscillatory integral defining χ. -/
theorem chi_integral (hρ : Window ρ) (hen : ∀ x, ρ (-x) = ρ x)
    (h₀ : 0 < α) (h₁ : α < 1) {t : ℝ} (ht : t ≠ 0) :
    (↑(t * scalar ρ α 1 t) : ℂ) = (t : ℂ) * ((coeff α : ℂ) *
      (∫ r : ℝ, phase (-(t*r)) * ↑(ρ r * |r| ^ (-α))) -
      ↑(FrozenKernel.g α * |t| ^ (α-1))) := by
  rw [Complex.ofReal_mul,scalar,Complex.ofReal_sub,FrozenKernel.G_zero h₁ (abs_pos.mpr ht),
    gamma,← TruncatedGeneral.finite_transform hρ hen h₀ h₁ zero_lt_one,
    KernelExpansion.transform,← integral_const_mul]
  congr 2
  refine integral_congr_ae (.of_forall fun r => ?_)
  dsimp only
  rw [TruncatedGeneral.cutoff_zero hρ, div_one, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_mul, coeff]
  ring

theorem scalar_nonzero (hρ : Window ρ) (h₀ : 0 < α) (h₁ : α < 1) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), t * scalar ρ α 1 t ≠ 0 := by
  have h := Tendsto.const_mul_atTop (FrozenKernel.g_pos h₁)
    (tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr h₁))
  filter_upwards [h.eventually (eventually_gt_atTop (TruncatedGeneral.unitMass ρ α)),
    self_mem_nhdsWithin] with t ht ht'
  have ht0 : 0 < t := ht'
  refine mul_ne_zero ht0.ne' (sub_ne_zero.mpr (ne_of_lt ?_))
  rw [abs_of_pos ht0,FrozenKernel.G_zero h₁ ht0]
  exact ((le_abs_self _).trans (TruncatedGeneral.gamma_unit hρ h₀ h₁ t)).trans_lt ht

/-- A matching lower bound at a fixed rescaled frequency. -/
theorem scalar_sharp (hρ : Window ρ) (h₀ : 0 < α) (h₁ : α < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ d : ℝ, 8 ≤ d → ∃ κ : ℝ, 0 < κ ∧
      |κ * scalar ρ α d κ| = c * d ^ (-α) := by
  obtain ⟨t,ht,ht'⟩ := ((scalar_nonzero hρ h₀ h₁).and self_mem_nhdsWithin).exists
  have ht0 : 0 < t := ht'
  refine ⟨_,abs_pos.mpr ht,fun d hd => ?_⟩
  have hd' : 0 < d := by linarith
  refine ⟨t/d,by positivity,?_⟩
  rw [scalar_scaling hρ h₁ hd',div_mul_cancel₀ _ hd'.ne',abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hd' _),mul_comm]

/-- Sharpness for the rank-one operator itself. One fixed input, the
vertical coordinate, works at every scale since its pairing is positive. -/
theorem rank_sharp (hp : KernelProfile.Signed ε p) (hρ : Window ρ)
    (h₀ : 0 < α) (h₁ : α < 1) (m : ℕ) :
    ∃ (u : Jet (domain ε) m) (c : ℝ), 0 < c ∧ ∀ d : ℝ, 8 ≤ d → ∃ κ : ℝ, 0 < κ ∧
      ‖(↑κ * Complex.I) * ((scalar ρ α d κ : ℂ) * pairing (weight p) u)‖ = c*d^(-α) := by
  obtain ⟨u,hu,_⟩ := (domain_iff_unique_jet m hp.small.1 hp.small.2 (fun y => (y : ℂ))).mp
    Complex.ofRealCLM.contDiff.contDiffOn
  have he : pairing (weight p) u = KernelDomain.moment ε (weight p) := by
    refine setIntegral_congr_fun (domain_compact ε).measurableSet fun t ht => ?_
    rw [profile,Compactness.rep_of_mem _ ht,hu]
  have hn : 0 < ‖pairing (weight p) u‖ := by
    rw [he]
    exact (KernelDomain.moment_pos hp).trans_le (Complex.re_le_norm _)
  obtain ⟨c,hc,h⟩ := scalar_sharp hρ h₀ h₁
  refine ⟨u,c*‖pairing (weight p) u‖,mul_pos hc hn,fun d hd => ?_⟩
  obtain ⟨κ,hk,heq⟩ := h d hd
  refine ⟨κ,hk,?_⟩
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  rw [← mul_assoc,← abs_mul,heq,mul_right_comm]

end Sharpness

end Gsqg.KernelLinearCutoff

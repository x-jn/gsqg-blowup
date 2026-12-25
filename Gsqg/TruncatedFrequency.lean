module

public import Gsqg.TruncatedGeneral

@[expose] public section

/-!
# Specialization of (nl:Gk) to the common Gevrey cutoff

The three main estimates and their normalization use the fixed cutoff
of §7. Their proofs for arbitrary smooth even cutoffs are in TruncatedGeneral.
-/

noncomputable section
open Set Real Filter MeasureTheory
open scoped Real Topology

namespace Gsqg.TruncatedFrequency
open CauchyKernel HeatKernel FrozenKernel
open GevreyBump (ρ)
open TruncatedDrift (gevrey_window)

variable {α d κ r v : ℝ}

def finite (α d κ v : ℝ) :=
  ∫ r : ℝ, cos (κ*r) * cutoff ρ d α (coefficient α) r v

def gamma (α d κ : ℝ) := finite α d κ 0

def tail (α d κ v : ℝ) := ∫ r : ℝ, cos (κ*r) * (1-ρ (r/d)) *
    (potential α (coefficient α) r v - potential α (coefficient α) r 0)

theorem potential_zero (α r : ℝ) :
    potential α (coefficient α) r 0 = coefficient α * |r| ^ (-α) :=
  TruncatedGeneral.potential_zero α r

theorem cutoff_zero (α d r : ℝ) :
    cutoff ρ d α (coefficient α) r 0 = ρ (r/d) * (coefficient α * |r| ^ (-α)) :=
  TruncatedGeneral.cutoff_zero gevrey_window α d r

theorem gamma_scale (hd : 0 < d) (α κ : ℝ) :
    gamma α d κ = d^(1-α) * gamma α 1 (κ*d) :=
  TruncatedGeneral.gamma_scale gevrey_window hd α κ

theorem G_scale (h1 : α < 1) (hk : κ ≠ 0) (hd : 0 < d) :
    G α |κ| 0 = d^(1-α) * G α |κ*d| 0 :=
  TruncatedGeneral.G_scale h1 hk hd

def subord (α κ v t : ℝ) :=
  t ^ ((α-3)/2) * exp (-(κ^2/(4*t))-t*v^2)

theorem subord_constant (hα : 0 < α) :
    A α * (1/4:ℝ) ^ (s α) = coefficient α / Gamma (α/2) * √π :=
  TruncatedGeneral.subord_constant hα

theorem subordination (hα : 0 < α) (h1 : α < 1) (hk : κ ≠ 0) (v : ℝ) :
    IntegrableOn (subord α κ v) (Ioi 0) ∧
    G α |κ| v = coefficient α / Gamma (α/2) * √π * ∫ t in Ioi 0, subord α κ v t :=
  TruncatedGeneral.subordination hα h1 hk v

theorem cos_abs (κ r : ℝ) : cos (|κ| * r) = cos (κ*r) :=
  TruncatedGeneral.cos_abs κ r

theorem finite_int (hα : 0 < α) (h1 : α < 1) (hd : 0 < d) (v : ℝ) :
    Integrable (fun r => cutoff ρ d α (coefficient α) r v) :=
  TruncatedGeneral.finite_int gevrey_window hα h1 hd v

theorem finite_cos_int (hα : 0 < α) (h1 : α < 1) (hd : 0 < d) (κ v : ℝ) :
    Integrable (fun r => cos (κ*r) * cutoff ρ d α (coefficient α) r v) :=
  TruncatedGeneral.finite_cos_int gevrey_window hα h1 hd κ v

theorem finite_transform (hα : 0 < α) (h1 : α < 1) (hd : 0 < d) (κ v : ℝ) :
    KernelExpansion.transform (cutoff ρ d α (coefficient α)) κ v = finite α d κ v :=
  TruncatedGeneral.finite_transform gevrey_window GevreyBump.even hα h1 hd κ v

theorem infinite_transform (hα : 0 < α) (h1 : α < 1) (hk : κ ≠ 0) (v : ℝ) :
    Tendsto (fun R => ∫ r in Icc (-R) R, Multilinear.phase (-(κ*r)) *
      (potential α (coefficient α) r v : ℂ)) atTop (𝓝 (↑(G α |κ| v) : ℂ)) :=
  TruncatedGeneral.infinite_transform hα h1 hk v

theorem infinite_mass (h1 : α < 1) (hk : κ ≠ 0) :
    Integrable (G α |κ|) ∧ (∫ v, G α |κ| v) = |κ|^(α-2) :=
  TruncatedGeneral.infinite_mass h1 hk

theorem finite_even (α d κ v : ℝ) : finite α d κ (-v) = finite α d κ v :=
  TruncatedGeneral.finite_even GevreyBump.even α d κ v

theorem finite_frequency_even (α d κ v : ℝ) : finite α d (-κ) v = finite α d κ v :=
  TruncatedGeneral.finite_frequency_even (ρ := ρ) α d κ v

theorem finite_difference (hα : 0 < α) (h1 : α < 1) (hd : 8 ≤ d) (κ : ℝ)
    (hv : |v| ≤ 4) :
    finite α d κ v - gamma α d κ =
      ∫ r, cos (κ*r) * ρ (r/d) * KernelInfinity.subtracted α r v :=
  TruncatedGeneral.finite_difference gevrey_window hα h1 hd κ hv

theorem tail_eq (hα : 0 < α) (h1 : α < 1) (hd : 8 ≤ d) (κ : ℝ) (hv : |v| ≤ 4) :
    finite α d κ v - G α |κ| v - gamma α d κ + G α |κ| 0 = -tail α d κ v :=
  TruncatedGeneral.tail_eq gevrey_window hα h1 hd κ hv

theorem finite_holder (hα : 0 < α) (h1 : α < 1) (hd : 8 ≤ d) (κ : ℝ)
    (hv : |v| ≤ 4) : |finite α d κ v - gamma α d κ| ≤ C α * |v| ^ (1-α) :=
  TruncatedGeneral.finite_holder gevrey_window hα h1 hd κ hv

def major (α d r : ℝ) := Schur.tail α d (r,0)

def cost (α : ℝ) := 2 * 2 ^ (α+1) / (α+1)

theorem major_mass (hα : 0 < α) (hd : 8 ≤ d) :
    Integrable (major α d) ∧ (∫ r, major α d r) = cost α * d ^ (-1-α) :=
  TruncatedGeneral.major_mass hα hd

def mask (d κ r : ℝ) := cos (κ*r) * (1-ρ (r/d))

theorem mask_le (d κ r : ℝ) : |mask d κ r| ≤ 1 :=
  TruncatedGeneral.mask_le gevrey_window d κ r

theorem mask_zero (hd : 8 ≤ d) (hr : |r| ≤ d/2) (κ : ℝ) : mask d κ r = 0 :=
  TruncatedGeneral.mask_zero gevrey_window hd hr κ

def row (α : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, v, r => KernelInfinity.subtracted α r v
  | n+1, v, r => iteratedDeriv (n+1) (potential α (coefficient α) r) v

def jet (α d κ : ℝ) (n : ℕ) (v r : ℝ) := mask d κ r * row α n v r

def jetCost (α : ℝ) (n : ℕ) := 9 * coefficient α + 2 * coefficient α * n.factorial * 4^n

theorem jetCost_pos (hα : 0 < α) (h1 : α < 1) (n : ℕ) : 0 < jetCost α n :=
  TruncatedGeneral.jetCost_pos hα h1 n

theorem jet_meas (α d κ : ℝ) (n : ℕ) (v : ℝ) : Measurable (jet α d κ n v) :=
  TruncatedGeneral.jet_meas gevrey_window α d κ n v

theorem jet_deriv (α d κ : ℝ) (n : ℕ) (v : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun u => jet α d κ n u r) (jet α d κ (n+1) v r) v :=
  TruncatedGeneral.jet_deriv (ρ := ρ) α d κ n v hr

theorem jet_bound_succ (hα : 0 < α) (h1 : α < 1) (hd : 8 ≤ d) (κ : ℝ)
    (n : ℕ) (hv : |v| ≤ 4) (r : ℝ) :
    ‖jet α d κ (n+1) v r‖ ≤ jetCost α (n+1) * major α d r :=
  TruncatedGeneral.jet_bound_succ gevrey_window hα h1 hd κ n hv r

theorem jet_bound (hα : 0 < α) (h1 : α < 1) (hd : 8 ≤ d) (κ : ℝ)
    (n : ℕ) (hv : |v| ≤ 3) (r : ℝ) :
    ‖jet α d κ n v r‖ ≤ jetCost α n * major α d r :=
  TruncatedGeneral.jet_bound gevrey_window hα h1 hd κ n hv r

theorem jet_int (hα : 0 < α) (h1 : α < 1) (hd : 8 ≤ d) (κ : ℝ)
    (n : ℕ) (hv : |v| ≤ 4) : Integrable (jet α d κ n v) :=
  TruncatedGeneral.jet_int gevrey_window hα h1 hd κ n hv

theorem integrate_jet_deriv (hα : 0 < α) (h1 : α < 1) (hd : 8 ≤ d) (κ : ℝ)
    (n : ℕ) (hv : |v| < 4) :
    HasDerivAt (fun u => ∫ r, jet α d κ n u r) (∫ r, jet α d κ (n+1) v r) v :=
  TruncatedGeneral.integrate_jet_deriv gevrey_window hα h1 hd κ n hv

theorem tail_jet (hα : 0 < α) (h1 : α < 1) (hd : 8 ≤ d) (κ : ℝ)
    (n : ℕ) (hv : |v| < 4) :
    iteratedDeriv n (tail α d κ) v = ∫ r, jet α d κ n v r :=
  TruncatedGeneral.tail_jet gevrey_window hα h1 hd κ n hv

theorem tail_bound (hα : 0 < α) (h1 : α < 1) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ d κ v : ℝ, 8 ≤ d → |v| ≤ 3 →
      |iteratedDeriv n (tail α d κ) v| ≤ C * d ^ (-1-α) :=
  TruncatedGeneral.tail_bound gevrey_window hα h1 n

theorem Gdiff (hα : 0 < α) (h1 : α < 1) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ d κ v : ℝ, 8 ≤ d → |v| ≤ 3 →
      |iteratedDeriv n (fun w => finite α d κ w - G α |κ| w - gamma α d κ + G α |κ| 0) v|
        ≤ C * d ^ (-1-α) :=
  TruncatedGeneral.Gdiff gevrey_window hα h1 n

theorem finite_deriv (hα : 0 < α) (h1 : α < 1) (hd : 8 ≤ d) (κ : ℝ)
    (hv : |v| < 4) (hv' : v ≠ 0) :
    HasDerivAt (finite α d κ) (deriv (G α |κ|) v - deriv (tail α d κ) v) v :=
  TruncatedGeneral.finite_deriv gevrey_window hα h1 hd κ hv hv'

theorem vertical_estimate (hα : 0 < α) (h1 : α < 1) :
    ∃ L : ℝ, 0 < L ∧ ∀ κ v : ℝ, |v| ≤ 3 →
      |G α |κ| v - G α |κ| 0| ≤ L * |v|^(1-α) ∧
      (v ≠ 0 → |deriv (G α |κ|) v| ≤ L * |v|^(-α)) ∧
      ∀ d : ℝ, 8 ≤ d → |finite α d κ v - gamma α d κ| ≤ L * |v|^(1-α) ∧
      (v ≠ 0 → |deriv (finite α d κ) v| ≤ L * |v|^(-α)) :=
  TruncatedGeneral.vertical_estimate gevrey_window hα h1

def unitMass (α : ℝ) :=
  ∫ r, ‖cutoff ρ 1 α (coefficient α) r 0‖

theorem unitMass_nonneg (α : ℝ) : 0 ≤ unitMass α :=
  TruncatedGeneral.unitMass_nonneg (ρ := ρ) α

theorem gamma_unit (hα : 0 < α) (h1 : α < 1) (κ : ℝ) :
    |gamma α 1 κ| ≤ unitMass α :=
  TruncatedGeneral.gamma_unit gevrey_window hα h1 κ

theorem gamma_small_unit (hα : 0 < α) (h1 : α < 1) (hk : κ ≠ 0) (hs : |κ| ≤ 1) :
    |κ|^(1-α) * |gamma α 1 κ - G α |κ| 0| ≤ unitMass α + g α :=
  TruncatedGeneral.gamma_small_unit gevrey_window hα h1 hk hs

theorem gamma_weighted_unit (hα : 0 < α) (h1 : α < 1) (N : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ κ : ℝ, κ ≠ 0 →
      (1+|κ|)^N * (|κ|^(1-α) * |gamma α 1 κ - G α |κ| 0|) ≤ L :=
  TruncatedGeneral.gamma_weighted_unit gevrey_window GevreyBump.cutoff.smooth GevreyBump.even hα h1 N

theorem gamma_weighted (hα : 0 < α) (h1 : α < 1) (N : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ d κ : ℝ, 0 < d → κ ≠ 0 →
      (1+|κ| * d)^N * (|κ|^(1-α) * |gamma α d κ - G α |κ| 0|) ≤ L :=
  TruncatedGeneral.gamma_weighted gevrey_window GevreyBump.cutoff.smooth GevreyBump.even hα h1 N

theorem gdiff (hα : 0 < α) (h1 : α < 1) (N : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ d κ : ℝ, 0 < d → κ ≠ 0 →
      |gamma α d κ - G α |κ| 0| ≤ L * |κ|^(α-1) * ((1+|κ| * d)^N)⁻¹ :=
  TruncatedGeneral.gdiff gevrey_window GevreyBump.cutoff.smooth GevreyBump.even hα h1 N

theorem infinite_properties (hα : 0 < α) (h1 : α < 1) (hk : κ ≠ 0) :
    Continuous (G α |κ|) ∧
    (∀ v, G α |-κ| v = G α |κ| v) ∧ (∀ v, G α |κ| (-v) = G α |κ| v) ∧
    (∀ v, 0 < G α |κ| v) ∧
    (∀ v w, |v| ≤ |w| → G α |κ| w ≤ G α |κ| v) ∧
    G α |κ| 0 = g α * |κ| ^ (α-1) ∧ (∫ v, G α |κ| v) = |κ| ^ (α-2) :=
  TruncatedGeneral.infinite_properties hα h1 hk

theorem finite_continuousAt (hα : 0 < α) (h1 : α < 1) (hd : 8 ≤ d) (κ : ℝ)
    (hv : |v| < 4) : ContinuousAt (finite α d κ) v :=
  TruncatedGeneral.finite_continuousAt gevrey_window hα h1 hd κ hv

end Gsqg.TruncatedFrequency

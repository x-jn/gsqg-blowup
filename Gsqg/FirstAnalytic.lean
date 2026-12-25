module

public import Gsqg.GraphDuhamel
public import Gsqg.StripWave

@[expose] public section

/-!
# The moving analytic radius in the first strip

The clock is s = t − T. Unlike the general strip there is a single affine
piece on [−T,0]. The exponential weight must be applied before taking
a supremum over time. The derivative gain below is valid at every real
frequency, in particular on the lattice with spacing 1/N.
-/

noncomputable section

namespace Gsqg.FirstAnalytic

open Set MeasureTheory
open Gsqg.StripWave (mu terminal amplitude)
open Gsqg.Weighted (Front both)
open Gsqg.VerticalJet (Jet)
open Gsqg.GraphFront (phi)
open Gsqg.GraphBounds (weightedNorm)
open scoped Gsqg.GraphFront

variable {l T s k M L : ℝ} {F : Front}

/-- The radius (5.37) with initial value ρ₀ = λ_f / 16. -/
def rho (l T s : ℝ) := l/16 * (1 - (s+T)/(2*T))

/-- The v-slot for k ≥ 0, or k = |ξ| for a signed mode ξ. -/
def fv (l T k r₀ : ℝ) (f : ℝ → Jet (both F) 1) :=
  ⨆ t : Icc (-T) (0:ℝ), Real.exp (rho l T t*k)*weightedNorm (phi F) (f t) / r₀

theorem continuous_rho (l T : ℝ) : Continuous (rho l T) := by
  unfold rho
  fun_prop

theorem slope (l T s t : ℝ) : rho l T t - rho l T s = l/(32*T) * (s-t) := by
  unfold rho
  ring

theorem antitone (hl : 0 < l) (hT : 0 < T) : Antitone (rho l T) := by
  intro s t hst
  rw [← sub_nonneg,slope]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr hst)

@[simp] theorem rho_initial (l T : ℝ) : rho l T (-T) = l/16 := by simp [rho]

theorem rho_terminal (l : ℝ) (hT : 0 < T) : rho l T 0 = l/16/2 := by
  unfold rho
  field_simp
  ring

theorem bounds (hl : 0 < l) (hT : 0 < T) (hs : s ∈ Icc (-T) 0) :
    rho l T s ∈ Icc (l/16/2) (l/16) := by
  have h := antitone hl hT
  exact ⟨(rho_terminal l hT).symm.trans_le (h hs.2),
    (h hs.1).trans_eq (rho_initial l T)⟩

theorem gain (hl : 0 < l) (hT : 0 < T) (s k : ℝ) :
    (∫ t in -T..s, l * k * Real.exp (-(rho l T t - rho l T s) * k)) ≤ 32*T := by
  have he (t : ℝ) : -(rho l T t - rho l T s) = l/(32*T)*(t-s) := by
    rw [slope]
    ring
  simp_rw [he, mul_assoc l k]
  rw [intervalIntegral.integral_const_mul]
  refine (mul_le_mul_of_nonneg_left
    (GraphDuhamel.exp_gain (-T) s k (by positivity : 0 < l/(32*T))) hl.le).trans_eq ?_
  field_simp

/-- A horizontal derivative of the forcing is absorbed by the actual
slope. No division by the frequency, including at k=0. -/
theorem absorb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hl : 0 < l) (_hk : 0 ≤ k) (hT : 0 < T) (hs : s ∈ Icc (-T) 0) (hM : 0 ≤ M)
    (hi : IntervalIntegrable f volume (-T) s)
    (hb : ∀ t ∈ Icc (-T) s, Real.exp (rho l T t*k) * ‖f t‖ ≤ M*l*k) :
    Real.exp (rho l T s*k) * ‖∫ t in -T..s, f t‖ ≤ 32*T*M := by
  have hc : Continuous (fun t =>
      l * k * Real.exp (-(rho l T t - rho l T s) * k) * M) := by
    have := continuous_rho l T
    fun_prop
  refine (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm hs.1)
    (Real.exp_pos (rho l T s*k)).le).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.integral_mono_on hs.1 (hi.norm.const_mul _)
    (hc.intervalIntegrable _ _) ?_).trans ?_
  · intro t ht
    have he : Real.exp (rho l T s*k) =
        Real.exp (-(rho l T t - rho l T s)*k) * Real.exp (rho l T t*k) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [he,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hb t ht) (Real.exp_pos _).le).trans_eq (by ring)
  rw [intervalIntegral.integral_mul_const]
  exact mul_le_mul_of_nonneg_right (gain hl hT s k) hM

/-- The physical interval embeds into the frozen interval for c₀=1. -/
theorem duration (hL : 0 < L) (hl : 0 < l) (hl' : l ≤ L) :
    L^40 ≤ FirstScale.duration 1 l L := by
  unfold FirstScale.duration
  rw [one_mul, le_div_iff₀ (show 0 < FirstScale.growth l L by
    unfold FirstScale.growth; positivity), mul_comm, FirstScale.growth_mul_time hL]
  exact hl'

theorem wave (hL : 0 < L) (hl : 0 < l) (hs : s ∈ Icc (-(L^40)) 0) :
    amplitude L l s ∈ Icc (terminal L * Real.exp (-l)) (terminal L) := by
  have h₀ : amplitude L l (-(L^40)) = terminal L * Real.exp (-l) := by
    rw [amplitude, mul_neg, FirstScale.growth_mul_time hL]
  exact ⟨h₀.symm.trans_le (StripWave.amplitude_mono hL hl hs.1),
    StripWave.amplitude_le hL hl hs.2⟩

/-- The denominator w Λᵢ in the first strip. -/
def slot (L : ℝ) (i : ℕ) := terminal L * (mu L ^ (3+2*i))⁻¹

theorem slot_pos (hL : 0 < L) (i : ℕ) : 0 < slot L i := by
  unfold slot terminal mu
  positivity

theorem slot_values (hL : 0 < L) : slot L 0 = L^42 ∧ slot L 1 = L^122 := by
  simp only [slot, terminal, mu, inv_pow, inv_inv]
  constructor <;> field_simp <;> rw [← pow_mul]

theorem slot_ratio (hL : 0 < L) : slot L 0 = mu L ^ 2 * slot L 1 := by
  rw [(slot_values hL).1,(slot_values hL).2,mu]
  field_simp

/-- The extra smallness available for the analytic composition estimate
in the closed ball of radius L⁻²⁵⁰. -/
theorem slot_ball (hL : 0 < L) : 2 * slot L 1 * (L^250)⁻¹ = 2 * (L^128)⁻¹ := by
  rw [(slot_values hL).2]
  field_simp

end Gsqg.FirstAnalytic

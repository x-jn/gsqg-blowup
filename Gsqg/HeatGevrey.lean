module

public import Gsqg.HeatCutoff

@[expose] public section

/-!
# Uniform Gevrey estimates for the rotated cutoff

Lemma 6.2(b). The order-n Leibniz sum is bounded before any point or scale
is chosen. The analytic plane estimates control the derivative falling on
the singular potential. The plateau and the vanishing of the cutoff give
the two comparisons between the cutoff length and the radial variable.
-/

noncomputable section

open Set Filter Metric Real
open scoped Topology ContDiff Real
namespace Gsqg.HeatGevrey
open HeatCutoff HeatAnalytic HeatRegularity HeatVelocity HeatKernel MovingFrame

variable {A B D M N L α ℓ C : ℝ} {z e : Point} {ρ : ℝ → ℝ}

public abbrev punctured := ({0}ᶜ : Set Point)
private theorem punctured_open : IsOpen punctured := isClosed_singleton.isOpen_compl

def LocalBound (f : Field) (z : Point) (A B L : ℝ) : Prop :=
  ∀ n : ℕ, ‖iteratedFDeriv ℝ n f z‖ ≤ A * (B*L)^n * (n.factorial:ℝ)^2

private theorem count (n : ℕ) : (n:ℝ)+1 ≤ 2^n := by
  exact_mod_cast (show n+1 ≤ 2^n from n.lt_two_pow_self)

private theorem choose_fact {i n : ℕ} (hi : i ≤ n) :
    n.choose i * (i.factorial:ℝ)^2 * ((n-i).factorial:ℝ)^2 ≤ (n.factorial:ℝ)^2 := by
  have hh : 1 ≤ (n.choose i:ℝ) := by exact_mod_cast Nat.choose_pos hi
  have he : (n.choose i:ℝ) * i.factorial * (n-i).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  rw [← he,mul_pow,mul_pow]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by nlinarith : (n.choose i:ℝ) ≤ (n.choose i:ℝ)^2)
      (by positivity)) (by positivity)

theorem LocalBound.mul {f g : Field} (hf : LocalBound f z A B L) (hg : LocalBound g z M N L)
    (hfc : ContDiffOn ℝ ∞ f punctured) (hgc : ContDiffOn ℝ ∞ g punctured)
    (hne : z ≠ 0) (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 0 ≤ M) (hN : 0 ≤ N) (hL : 0 ≤ L) :
    LocalBound (fun y ↦ f y * g y) z (A*M) (2 * max B N) L := by
  intro n
  have hx : z ∈ punctured := hne
  have h := norm_iteratedFDerivWithin_mul_le hfc hgc punctured_open.uniqueDiffOn hx
    (show (n : WithTop ℕ∞) ≤ ∞ by simp)
  simp_rw [iteratedFDerivWithin_of_isOpen _ punctured_open hx] at h
  let R := max B N * L
  have hR : 0 ≤ R := mul_nonneg (hB.trans (le_max_left _ _)) hL
  refine h.trans ?_
  calc
    _ ≤ ∑ _i ∈ Finset.range (n+1), A*M * R^n * (n.factorial:ℝ)^2 := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have h₁ := pow_le_pow_left₀ (mul_nonneg hB hL)
        (mul_le_mul_of_nonneg_right (le_max_left B N) hL) i
      have h₂ := pow_le_pow_left₀ (mul_nonneg hN hL)
        (mul_le_mul_of_nonneg_right (le_max_right B N) hL) (n-i)
      calc
        _ ≤ n.choose i * (A * (B*L)^i * (i.factorial:ℝ)^2) *
            (M * (N*L)^(n-i) * ((n-i).factorial:ℝ)^2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hf _) (by positivity)) (hg _)
            (norm_nonneg _) (by positivity)
        _ ≤ n.choose i * (A * R^i * (i.factorial:ℝ)^2) *
            (M * R^(n-i) * ((n-i).factorial:ℝ)^2) := by
          unfold R
          gcongr
        _ = A*M * (R^i * R^(n-i)) *
            (n.choose i * (i.factorial:ℝ)^2 * ((n-i).factorial:ℝ)^2) := by ring
        _ ≤ _ := by
          rw [← pow_add,Nat.add_sub_of_le hi']
          exact mul_le_mul_of_nonneg_left (choose_fact hi') (by positivity)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      refine (mul_le_mul_of_nonneg_right (count n) (by positivity :
        0 ≤ A*M * R^n * (n.factorial:ℝ)^2)).trans_eq ?_
      rw [mul_assoc 2 (max B N),mul_pow]
      ring

theorem projected_bound (hc : Cutoff ρ C) (L : Point →L[ℝ] ℝ)
    (hL : ‖L‖ ≤ 4 * (Kernel.radius z)⁻¹) (hne : z ≠ 0) :
    LocalBound (ρ ∘ L) z C (4*C) (Kernel.radius z)⁻¹ := by
  intro n
  have hr := Kernel.radius_pos hne
  have hC := hc.positive
  rw [L.iteratedFDeriv_comp_right hc.smooth z (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  refine (mul_le_mul (hc.gevrey n (L z)) (pow_le_pow_left₀ (norm_nonneg L) hL n)
    (by positivity) (by positivity)).trans_eq ?_
  rw [pow_succ,mul_pow,mul_pow,mul_pow]
  ring

def AnalyticSize (α D : ℝ) : Prop := ∀ z : Point, ‖z‖ ≤ 3*π/2 → ∀ n : ℕ,
    ‖iteratedFDeriv ℝ n (regular α) z‖ ≤ D^(n+1) * n.factorial ∧
    (z ≠ 0 → ‖iteratedFDeriv ℝ n (plane α) z‖ + ‖iteratedFDeriv ℝ n (kernel α) z‖ ≤
      D^(n+1) * n.factorial * Kernel.radius z ^ (-1-α-n))

private theorem factorial_sq (n : ℕ) : (n.factorial:ℝ) ≤ (n.factorial:ℝ)^2 := by
  have h : 1 ≤ (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  nlinarith

private theorem radial_pow (α : ℝ) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    r ^ (-1-α-n) = r ^ (-α) * r⁻¹ ^ (n+1) := by
  rw [show -1-α-n = -α - ((n+1:ℕ):ℝ) by push_cast; ring,
    Real.rpow_sub hr,Real.rpow_natCast,inv_pow,div_eq_mul_inv]

private theorem plane_smooth_at (α : ℝ) (hne : z ≠ 0) : ContDiffAt ℝ ∞ (plane α) z := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (planePotential α)) z :=
    (plane_smooth α hne).fderiv_right (by simp)
  exact (hd.clm_apply (contDiffAt_const (c := ((0,1):Point)))).neg.prodMk
    (hd.clm_apply (contDiffAt_const (c := ((1,0):Point))))

theorem potential_bound (hα : 0 < α) (h1 : α < 1) (hD : 0 < D) (ha : AnalyticSize α D)
    (hz : ‖z‖ ≤ 3*π/2) (hne : z ≠ 0) :
    LocalBound (planePotential α) z
      ((coefficient α + 2) * Kernel.radius z ^ (-α)) D (Kernel.radius z)⁻¹ := by
  intro n
  have hp := coefficient_pos hα h1
  have hr := Kernel.radius_pos hne
  cases n with
  | zero =>
    simp only [norm_iteratedFDeriv_zero,planePotential,Real.norm_of_nonneg (by positivity :
      0 ≤ coefficient α * Kernel.radius z ^ (-α)), pow_zero, mul_one,
      Nat.factorial_zero,Nat.cast_one,one_pow]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  | succ n =>
    have hb := ((le_add_of_nonneg_right (norm_nonneg _)).trans ((ha z hz n).2 hne))
    rw [radial_pow α hr n] at hb
    rw [← norm_iteratedFDeriv_fderiv,recover_eq,
      show Kernel.velocity (planePotential α) = plane α from rfl,
      recover.iteratedFDeriv_comp_left (plane_smooth_at α hne) (by simp)]
    refine (recover.norm_compContinuousMultilinearMap_le _).trans
      ((mul_le_mul recover_norm hb (norm_nonneg _) (by norm_num)).trans ?_)
    have hfac : (n.factorial:ℝ) ≤ ((n+1).factorial:ℝ)^2 :=
      le_trans (by exact_mod_cast Nat.factorial_le (Nat.le_succ n)) (factorial_sq _)
    rw [mul_pow]
    calc
      _ = 2 * Kernel.radius z ^ (-α) * (D^(n+1) * (Kernel.radius z)⁻¹ ^ (n+1)) *
          n.factorial := by ring
      _ ≤ _ := by gcongr; linarith


private def baseCost (C D : ℝ) := 2 * max (2 * max (4*C) (4*C)) D
private def ampCost (C α : ℝ) := C * C * (coefficient α + 2)

private theorem base_pos (hC : 0 < C) (_hD : 0 < D) : 0 < baseCost C D := by
  unfold baseCost
  positivity

private theorem amp_pos (hC : 0 < C) (hα : 0 < α) (h1 : α < 1) : 0 < ampCost C α := by
  have h := coefficient_pos hα h1
  unfold ampCost
  positivity

private theorem projection_norm (he : dot e e = 1) (hl : 0 < ℓ) (hne : z ≠ 0)
    (hr : Kernel.radius z ≤ 2*ℓ) (P : Point →L[ℝ] ℝ) (hp : ‖P‖ ≤ 1) :
    ‖ℓ⁻¹ • (P.comp (transpose e))‖ ≤ 4 * (Kernel.radius z)⁻¹ := by
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ℓ⁻¹)]
  refine (mul_le_mul_of_nonneg_left (P.opNorm_comp_le _)
    (by positivity : 0 ≤ ℓ⁻¹)).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul hp (transpose_norm he) (norm_nonneg _) zero_le_one)
    (by positivity : 0 ≤ ℓ⁻¹)).trans ?_
  rw [one_mul,← div_eq_mul_inv, inv_mul_le_iff₀ hl, ← mul_div_assoc,
    le_div_iff₀ (Kernel.radius_pos hne)]
  linarith

private theorem local_bound (hc : Cutoff ρ C) (hα : 0 < α) (h1 : α < 1)
    (hD : 0 < D) (ha : AnalyticSize α D) (he : dot e e = 1) (hl : 0 < ℓ)
    (hz : ‖z‖ ≤ 3*π/2) (hne : z ≠ 0) (hr : Kernel.radius z ≤ 2*ℓ) :
    LocalBound (localized α ρ ℓ e) z (ampCost C α * Kernel.radius z ^ (-α))
      (baseCost C D) (Kernel.radius z)⁻¹ := by
  let X := ℓ⁻¹ • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (transpose e)
  let Y := ℓ⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (transpose e)
  have hx := projected_bound hc X
    (projection_norm he hl hne hr _ (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ)) hne
  have hy := projected_bound hc Y
    (projection_norm he hl hne hr _ (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ)) hne
  have hC := hc.positive
  have hpos := Kernel.radius_pos hne
  have hpc := coefficient_pos hα h1
  have hcx := (hc.smooth.comp X.contDiff).contDiffOn (s := punctured)
  have hcy := (hc.smooth.comp Y.contDiff).contDiffOn (s := punctured)
  have hcp : ContDiffOn ℝ ∞ (planePotential α) punctured :=
    fun _ hy ↦ (plane_smooth α hy).contDiffWithinAt
  have hxy := hx.mul hy hcx hcy hne (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity)
  have hp := potential_bound hα h1 hD ha hz hne
  have h := hxy.mul hp (hcx.mul hcy) hcp hne (by positivity) (by positivity)
    (by positivity) hD.le (by positivity)
  rw [← mul_assoc (C*C)] at h
  exact h

private theorem radius_continuous : Continuous Kernel.radius := by unfold Kernel.radius; fun_prop

private theorem all_scales (hc : Cutoff ρ C) (hα : 0 < α) (h1 : α < 1)
    (hD : 0 < D) (ha : AnalyticSize α D) (he : dot e e = 1) (hl : 0 < ℓ)
    (hz : ‖z‖ ≤ 3*π/2) (hne : z ≠ 0) :
    LocalBound (localized α ρ ℓ e) z (ampCost C α * Kernel.radius z ^ (-α))
      (baseCost C D) (Kernel.radius z)⁻¹ := by
  by_cases hr : Kernel.radius z ≤ 2*ℓ
  · exact local_bound hc hα h1 hD ha he hl hz hne hr
  have heq : localized α ρ ℓ e =ᶠ[𝓝 z] fun _ ↦ 0 := by
    filter_upwards [radius_continuous.continuousAt.eventually
      (lt_mem_nhds (lt_of_not_ge hr))] with w hw
    exact localized_far hc he hl hw α
  have hA := amp_pos hc.positive hα h1
  have hB := base_pos hc.positive hD
  have hr' := Kernel.radius_pos hne
  intro n
  rw [(heq.iteratedFDeriv ℝ n).eq_of_nhds]
  cases n with
  | zero => rw [norm_iteratedFDeriv_zero,norm_zero]; positivity
  | succ n => rw [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]; positivity

private theorem factorial_step (n : ℕ) :
    ((n+1).factorial:ℝ)^2 ≤ (4:ℝ)^n * (n.factorial:ℝ)^2 := by
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (pow_le_pow_left₀ (by positivity) (count n) 2).trans_eq ?_
  rw [← pow_mul, mul_comm n, pow_mul]
  norm_num

private theorem local_velocity (hc : Cutoff ρ C) (hα : 0 < α) (h1 : α < 1)
    (hD : 0 < D) (ha : AnalyticSize α D) (he : dot e e = 1) (hl : 0 < ℓ)
    (hz : ‖z‖ ≤ 3*π/2) (hne : z ≠ 0) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (Kernel.velocity (localized α ρ ℓ e)) z‖ ≤
      ampCost C α * baseCost C D * (4 * baseCost C D)^n *
        (n.factorial:ℝ)^2 * Kernel.radius z ^ (-1-α-n) := by
  have hA := amp_pos hc.positive hα h1
  have hB := base_pos hc.positive hD
  have hr := Kernel.radius_pos hne
  refine (velocity_derivative _ (localized_smooth hc α ℓ e hne) n).trans ?_
  refine ((all_scales hc hα h1 hD ha he hl hz hne (n+1)).trans
    (mul_le_mul_of_nonneg_left (factorial_step n) (by positivity))).trans_eq ?_
  rw [radial_pow α hr n,mul_pow,mul_pow,pow_succ (baseCost C D)]
  ring


private theorem radius_transfer {r s : ℝ} (hα : 0 < α) (h1 : α < 1)
    (hs : 0 < s) (h : s ≤ 3*r) (n : ℕ) :
    r ^ (-1-α-n) ≤ (9:ℝ)^(n+1) * s ^ (-1-α-n) := by
  have he : -1-α-(n:ℝ) ≤ 0 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  refine (Real.rpow_le_rpow_of_nonpos (show 0 < s/3 by positivity)
    (show s/3 ≤ r by linarith) he).trans ?_
  rw [Real.div_rpow hs.le (by norm_num),div_eq_mul_inv,mul_comm,← Real.rpow_neg (by norm_num :
    (0:ℝ) ≤ 3),show (9:ℝ) = 3^2 by norm_num, ← pow_mul, ← Real.rpow_natCast]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  have := Nat.cast_nonneg (α := ℝ) n
  linarith

private theorem transfer {r s : ℝ} (hα : 0 < α) (h1 : α < 1)
    (hs : 0 < s) (h : s ≤ 3*r) (hM : 0 < M) (n : ℕ) :
    M^(n+1) * (n.factorial:ℝ)^2 * r ^ (-1-α-n) ≤
      (9*M)^(n+1) * (n.factorial:ℝ)^2 * s ^ (-1-α-n) := by
  refine (mul_le_mul_of_nonneg_left (radius_transfer hα h1 hs h n) (by positivity :
    0 ≤ M^(n+1) * (n.factorial:ℝ)^2)).trans_eq ?_
  rw [mul_pow]
  ring

private theorem near (hc : Cutoff ρ C) (hα : 0 < α) (h1 : α < 1)
    (he : dot e e = 1) (hl : 0 < ℓ) (hz : ‖z‖ ≤ 3*π/2) (hr : Kernel.radius z < ℓ/2) :
    error α ρ ℓ e =ᶠ[𝓝 z] regular α := by
  have h : localized α ρ ℓ e =ᶠ[𝓝 z] planePotential α := by
    filter_upwards [radius_continuous.continuousAt.eventually (gt_mem_nhds hr)] with w hw
    exact localized_near hc he hl hw α
  filter_upwards [isOpen_ball.mem_nhds (box_mem hz),h.fderiv (𝕜 := ℝ)] with w hw h'
  rw [error,Pi.sub_apply,Kernel.velocity,h',kernel_all hα h1 hw]
  exact add_sub_cancel_left _ _

private theorem error_raw (hc : Cutoff ρ C) (hα : 0 < α) (h1 : α < 1)
    (hD : 0 < D) (ha : AnalyticSize α D) (he : dot e e = 1) (hl : 0 < ℓ)
    (hz : ‖z‖ ≤ 3*π/2) (hne : z ≠ 0) (n : ℕ)
    (h₁ : D + ampCost C α * baseCost C D ≤ M)
    (h₂ : 4 * baseCost C D ≤ M) :
    ‖iteratedFDeriv ℝ n (error α ρ ℓ e) z‖ ≤
      M^(n+1) * (n.factorial:ℝ)^2 * Kernel.radius z ^ (-1-α-n) := by
  have hA := amp_pos hc.positive hα h1
  have hB := base_pos hc.positive hD
  have hr := Kernel.radius_pos hne
  have hdm : D ≤ M := le_trans (le_add_of_nonneg_right (by positivity)) h₁
  have hm := hD.trans_le hdm
  have hk : ContDiffAt ℝ ∞ (kernel α) z :=
    (component_smooth hα h1 (show HeatBound.UnitDirection (0,-1) by simp [HeatBound.UnitDirection])
      (box_mem hz) hne).prodMk
      (component_smooth hα h1 (show HeatBound.UnitDirection (1,0) by simp [HeatBound.UnitDirection])
        (box_mem hz) hne)
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (localized α ρ ℓ e)) z :=
    (localized_smooth hc α ℓ e hne).fderiv_right (by simp)
  have hv : ContDiffAt ℝ ∞ (Kernel.velocity (localized α ρ ℓ e)) z :=
    (hd.clm_apply (contDiffAt_const (c := ((0,1):Point)))).neg.prodMk
      (hd.clm_apply (contDiffAt_const (c := ((1,0):Point))))
  rw [error,iteratedFDeriv_sub_apply (hk.of_le (by simp)) (hv.of_le (by simp))]
  have hk' := (le_add_of_nonneg_left (norm_nonneg _)).trans ((ha z hz n).2 hne)
  refine (norm_sub_le _ _).trans ((add_le_add hk'
    (local_velocity hc hα h1 hD ha he hl hz hne n)).trans ?_)
  rw [pow_succ D,mul_comm (D^n),pow_succ M,mul_comm (M^n),← add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ ≤ D * M^n * (n.factorial:ℝ)^2 +
        ampCost C α * baseCost C D * M^n * (n.factorial:ℝ)^2 :=
      add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD.le hdm n) hD.le)
        (factorial_sq n) (by positivity) (by positivity))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) h₂ n) (by positivity)) (by positivity))
    _ ≤ _ := by
      rw [← add_mul,← add_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (by positivity))
        (by positivity)

/-- The constant is chosen before ℓ, the frame, the evaluation point and
the derivative order. The estimate holds at z = 0 as well. -/
theorem error_bound (hα : 0 < α) (h1 : α < 1) (hc : Cutoff ρ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ {ℓ : ℝ}, 0 < ℓ → ℓ ≤ 1 → ∀ {e}, dot e e = 1 →
      ∀ z : Point, ‖z‖ ≤ 3*π/2 → ∀ n : ℕ, ‖iteratedFDeriv ℝ n (error α ρ ℓ e) z‖ ≤
        D^(n+1) * (n.factorial:ℝ)^2 * (ℓ + Kernel.radius z)^(-1-α-n) := by
  obtain ⟨D,hD,ha⟩ := kernel_bounds hα h1
  have hA := amp_pos hc.positive hα h1
  have hB := base_pos hc.positive hD
  let M := max (D + ampCost C α * baseCost C D) (4 * baseCost C D)
  have h₁ : D + ampCost C α * baseCost C D ≤ M := le_max_left _ _
  have h₂ : 4 * baseCost C D ≤ M := le_max_right _ _
  have hdm := (le_add_of_nonneg_right (show 0 ≤ ampCost C α * baseCost C D by positivity)
    (a := D)).trans h₁
  have hm := hD.trans_le hdm
  refine ⟨9*M,by positivity,?_⟩
  intro ℓ hl hu e he z hz n
  have hs : 0 < ℓ + Kernel.radius z := add_pos_of_pos_of_nonneg hl (sqrt_nonneg _)
  by_cases hr : Kernel.radius z < ℓ/2
  · rw [((near hc hα h1 he hl hz hr).iteratedFDeriv ℝ n).eq_of_nhds]
    refine (ha z hz n).1.trans ?_
    refine le_trans ?_ (transfer hα h1 hs (show ℓ + Kernel.radius z ≤ 3*1 by linarith) hm n)
    rw [one_rpow,mul_one]
    exact mul_le_mul (pow_le_pow_left₀ hD.le hdm _) (factorial_sq _) (by positivity) (by positivity)
  have hne : z ≠ 0 := by
    intro h
    simp [h, Kernel.radius] at hr
    linarith
  exact (error_raw hc hα h1 hD ha he hl hz hne n h₁ h₂).trans
    (transfer hα h1 hs (by linarith) hm n)

end Gsqg.HeatGevrey

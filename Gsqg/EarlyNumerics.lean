module

public import Gsqg.StripTimes
public import Gsqg.EarlyMass

@[expose] public section

/-!
# Scale choices for the early commutators

In Lemma 5.10 all constants depending on the derivative order are
fixed before increasing l. We budget one third of Q⁻¹ each for the
shear, the linear exterior velocity and the integrated linear kernel.
-/

noncomputable section
open Filter Real Set
namespace Gsqg.EarlyNumerics
open StripTimes

variable {l Q T C c c₁ J B D E : ℝ} {m : ℕ}

def terminal (l c J : ℝ) := q l ^ J * exp (-(c*nextScale l))
def target (l c : ℝ) := exp (-(c*nextScale l)/2)
def outer (l c₁ : ℝ) := exp (-(c₁*nextScale l)/2)
def peak (l C : ℝ) := exp (C*l)
def mass (Q : ℝ) := (Q^1000)⁻¹

theorem terminal_pos (l c J : ℝ) : 0 < terminal l c J :=
  mul_pos (rpow_pos_of_pos (q_pos l) _) (exp_pos _)

theorem target_pos (l c : ℝ) : 0 < target l c := exp_pos _

/-- The external source coefficient Cₘ R_b exp(-c₁L) is at most
exp(-c₁L/2) eventually, uniformly in the data. -/
theorem exterior_loss (α : ℝ) (hc : 0 < c₁) (C : ℝ) :
    ∀ᶠ l : ℝ in atTop, C * (exp (α/100*√l)*q l^1000) * exp (-(c₁*nextScale l)) ≤ outer l c₁ := by
  have h := log_losses (log (max 1 C)) 1000 (α/100)
    (by norm_num : (0:ℝ) < 5/4) (by norm_num : (1:ℝ)/2 < 5/4) (half_pos hc)
  filter_upwards [h] with l h
  have hp := q_pos l
  have hC : 0 < max 1 C := zero_lt_one.trans_le (le_max_left _ _)
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) C) (by positivity)) (exp_pos _).le) ?_
  unfold outer
  rw [← Real.log_le_log_iff (by positivity) (exp_pos _),
    log_mul (by positivity) (exp_pos _).ne',log_mul hC.ne' (by positivity),
    log_mul (exp_pos _).ne' (by positivity),log_exp,log_pow,log_exp,log_exp,Real.sqrt_eq_rpow]
  unfold nextScale
  norm_num
  linarith

theorem exponential_budget (hc : 0 < c) (hcc : c < c₁/2) (J C : ℝ) (m : ℕ) :
    ∀ᶠ l : ℝ in atTop,
      q l * outer l c₁ ≤ terminal l c J ∧
      2 * terminal l c J * peak l C ≤ 1/16 ∧
      2 * (2 * terminal l c J) * (q l^5 * peak l C)^m ≤ target l c := by
  have h₁ := log_losses 0 (1-J) 0 (by norm_num : (0:ℝ) < 5/4)
    (by norm_num : (1:ℝ) < 5/4) (sub_pos.mpr hcc)
  have h₂ := log_losses (log 32) J C (by norm_num : (0:ℝ) < 5/4)
    (by norm_num : (1:ℝ) < 5/4) hc
  have h₃ := log_losses (log 4) (J+5*m) (C*m) (by norm_num : (0:ℝ) < 5/4)
    (by norm_num : (1:ℝ) < 5/4) (half_pos hc)
  filter_upwards [h₁,h₂,h₃] with l h₁ h₂ h₃
  rw [Real.rpow_one] at h₂ h₃
  have hq := q_pos l
  have hp := rpow_pos_of_pos hq J
  unfold terminal peak outer target nextScale
  refine ⟨?_,?_,?_⟩
  · rw [← Real.log_le_log_iff (by positivity) (by positivity),
      log_mul hq.ne' (exp_pos _).ne', log_mul hp.ne' (exp_pos _).ne',
      log_rpow hq,log_exp,log_exp]
    linarith
  · rw [le_div_iff₀ (by norm_num : (0:ℝ) < 16),
      show ∀ x y : ℝ, 2*x*y*16 = 32*x*y by intros; ring,
      ← Real.log_le_log_iff (by positivity) zero_lt_one,
      log_mul (by positivity) (exp_pos _).ne',log_mul (by norm_num) (by positivity),
      log_mul hp.ne' (exp_pos _).ne',log_exp,log_exp,log_rpow hq,log_one]
    linarith
  · rw [← mul_assoc,show (2:ℝ)*2 = 4 by norm_num,
      ← Real.log_le_log_iff (by positivity) (exp_pos _),
      log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
      log_mul hp.ne' (exp_pos _).ne', log_pow,
      log_mul (by positivity) (exp_pos _).ne', log_pow, log_rpow hq,
      log_exp,log_exp,log_exp]
    norm_num
    linarith

theorem mass_le (hQ : 1 ≤ Q) : mass Q ≤ (Q^7)⁻¹ :=
  inv_anti₀ (pow_pos (zero_lt_one.trans_le hQ) _) (pow_le_pow_right₀ hQ (by norm_num))

theorem shear_cost (hQ : 0 < Q) (h : 3*(m:ℝ)*T ≤ Q) :
    T*(m*Q^3*(Q^5)⁻¹) ≤ Q⁻¹/3 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 3)]
  calc
    _ = 3*(m:ℝ)*T*Q^3*(Q^5)⁻¹ := by ring
    _ ≤ Q*Q^3*(Q^5)⁻¹ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)
    _ = _ := by field_simp

theorem linear_cost (hQ : 0 < Q) (h : 3*C ≤ Q) (hE : 0 ≤ E) (he : E ≤ (Q^7)⁻¹) :
    C*Q^5*E ≤ Q⁻¹/3 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 3)]
  calc
    _ = 3*C*Q^5*E := by ring
    _ ≤ Q*Q^5*(Q^7)⁻¹ :=
      mul_le_mul (mul_le_mul_of_nonneg_right h (by positivity)) he hE (by positivity)
    _ = _ := by field_simp

theorem quadratic_cost (hQ : 1 ≤ Q) (h : 2^m*2*D ≤ Q) (hC : 0 ≤ C) :
    2^m*2*Q^5*C*D*mass Q ≤ C := by
  have hq := zero_lt_one.trans_le hQ
  have hz : 0 ≤ mass Q := by unfold mass; positivity
  calc
    _ = (2^m*2*D)*Q^5*mass Q*C := by ring
    _ ≤ Q*Q^5*(Q^7)⁻¹*C :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_right h (by positivity)) (mass_le hQ)
          hz (by positivity)) hC
    _ = Q⁻¹*C := by field_simp
    _ ≤ C := mul_le_of_le_one_left hC (inv_le_one_of_one_le₀ hQ)

theorem polynomial_loss (m : ℕ) (C : ℝ) :
    ∀ᶠ l : ℝ in atTop, C * l^50 * (l^2)^m ≤ q l := by
  have h := power_absorbed C ((50+2*m:ℕ) : ℝ) (by norm_num : (0:ℝ) < 1)
  filter_upwards [h] with l h
  rwa [rpow_one, Real.rpow_natCast,pow_add,pow_mul,← mul_assoc] at h

theorem epsilon_small : ∀ᶠ l : ℝ in atTop, epsilon l ≤ (q l^7)⁻¹ := by
  have h := log_losses 0 7 0 (by norm_num : (0:ℝ) < 1/12)
    (by norm_num : (0:ℝ) < 1/12) zero_lt_one
  filter_upwards [eventually_gt_atTop 0,h] with l hl h
  have hq := q_pos l
  rw [epsilon_eq hl,← Real.log_le_log_iff (exp_pos _) (by positivity), log_exp,log_inv,log_pow]
  norm_num
  linarith

theorem time_eq (hl : 0 ≤ l) : nextScale l ^ 40 = l ^ 50 := by
  unfold nextScale
  rw [← Real.rpow_mul_natCast hl,show (5/4:ℝ)*(↑(40:ℕ)) = ↑(50:ℕ) by norm_num,
    Real.rpow_natCast]

/-- The vertical displacement estimate uses the same ν-mass and
exterior coefficients as the commutator inequality. -/
theorem vertical (hQ : 1 ≤ Q) (hT : 0 ≤ T) (hD : 0 ≤ D)
    (h : 100*(D+T) ≤ Q) (he : E ≤ (Q^7)⁻¹) :
    mass Q*D + T*E ≤ 1/100 := by
  have hq := zero_lt_one.trans_le hQ
  calc
    _ ≤ (Q^7)⁻¹*D + T*(Q^7)⁻¹ :=
      add_le_add (mul_le_mul_of_nonneg_right (mass_le hQ) hD)
        (mul_le_mul_of_nonneg_left he hT)
    _ = (D+T)*(Q^7)⁻¹ := by ring
    _ ≤ 1/100 := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 100),mul_right_comm, mul_comm (D+T),
        ← div_eq_mul_inv,div_le_one (by positivity)]
      exact h.trans (le_self_pow₀ hQ (by norm_num))

theorem loss_time (m : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ l : ℝ in atTop, ∀ T : ℝ, T ≤ nextScale l^40 →
      C*T*(l^2)^m ≤ q l := by
  filter_upwards [eventually_ge_atTop 1,polynomial_loss m C] with l hl h
  intro T hT
  rw [time_eq (by linarith)] at hT
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT hC)
    (pow_nonneg (sq_nonneg _) _)).trans h

theorem loss_fixed (m : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ l : ℝ in atTop, C*(l^2)^m ≤ q l := by
  filter_upwards [eventually_ge_atTop 1,polynomial_loss m C] with l hl h
  exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC (one_le_pow₀ hl))
    (pow_nonneg (sq_nonneg _) _)).trans h

def base (m : ℕ) (l : ℝ) :=
  m*(q l)^3*((q l)^5)⁻¹ + 2^m*2*(q l)^5*(l^2)^m*epsilon l

def slope (m : ℕ) (l B D : ℝ) :=
  2^m*2*(q l)^5*(l^2)^m*(D*B) + 2^m*B*(l^2)^m*D

def rate (m : ℕ) (l C D : ℝ) := 2^m*2*(q l)^5*peak l C*D

def source (m : ℕ) (l B c₁ : ℝ) := 2^m*B*(l^2)^m*outer l c₁

theorem linear_total {Q T E Z B D l : ℝ} (hQ : Q = q l)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hZ : Z = mass Q) (he : E = epsilon l)
    (he' : E ≤ (Q^7)⁻¹) (hs : 3*(m:ℝ)*T ≤ Q)
    (hv : 3*(T*2^m*2*(l^2)^m) ≤ Q)
    (hk : 3*((2^m*2*(D*B)+2^m*B*D)*(l^2)^m) ≤ Q) :
    T*base m l + slope m l B D * Z ≤ Q⁻¹ := by
  have hq := q_pos l
  have hq' := q_ge_one l
  subst E
  subst Z
  subst Q
  have hv' := linear_cost hq hv (show 0 ≤ epsilon l from (exp_pos _).le) he'
  have hz : 0 ≤ mass (q l) := by unfold mass; positivity
  have hk' := linear_cost hq hk hz (mass_le hq')
  have hl : slope m l B D ≤ (2^m*2*(D*B)+2^m*B*D)*(l^2)^m*(q l)^5 := by
    have hb := le_mul_of_one_le_right
      (by positivity : 0 ≤ (2:ℝ)^m*B*(l^2)^m*D) (one_le_pow₀ (n := 5) hq')
    unfold slope
    linarith only [hb]
  have hl' := (mul_le_mul_of_nonneg_right hl hz).trans hk'
  unfold base
  linarith only [hv',hl',shear_cost hq hs]

/-- All scalar inequalities needed in the early construction, after fixing
the derivative order and constants. -/
theorem eventual_cost (m : ℕ) (hB : 0 ≤ B) (hD : 0 ≤ D) (hc : 0 < c)
    (hcc : c < c₁/2) (J C : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ T : ℝ, 0 ≤ T → T ≤ nextScale l^40 →
      4 ≤ q l ∧ T*base m l + slope m l B D * mass (q l) ≤ (q l)⁻¹ ∧
      rate m l C D * mass (q l) ≤ peak l C ∧
      terminal l c J + T*source m l B c₁ ≤ 2*terminal l c J ∧
      2*terminal l c J*peak l C ≤ 1/16 ∧
      2*(2*terminal l c J)*((q l)^5*peak l C)^m ≤ target l c ∧
      mass (q l)*D + T*epsilon l ≤ 1/100 := by
  filter_upwards [eventually_ge_atTop 1,tendsto_q.eventually_ge_atTop 4,
    tendsto_q.eventually_ge_atTop (2^m*2*D),epsilon_small,
    loss_time 0 (by positivity : 0 ≤ 3*(m:ℝ)),
    loss_time m (by positivity : 0 ≤ 3*(2:ℝ)^m*2),
    loss_fixed m (by positivity : 0 ≤ 3*(2^m*2*(D*B)+2^m*B*D)),
    loss_time m (by positivity : 0 ≤ 2^m*B),
    loss_time 0 (by norm_num : (0:ℝ) ≤ 200),
    tendsto_q.eventually_ge_atTop (200*D), exponential_budget hc hcc J C m]
    with l hl hq hD' he hs hv hk herr hh hh' hex
  intro T hT hT'
  have hs' := hs T hT'
  have hv' := hv T hT'
  have hh₀ := hh T hT'
  simp only [pow_zero,mul_one] at hs' hh₀
  refine ⟨hq, linear_total rfl hB hD rfl rfl he hs' (by linarith only [hv']) (by linarith only [hk]),
    quadratic_cost (q_ge_one l) hD' (exp_pos _).le,?_,hex.2.1,hex.2.2,
    vertical (q_ge_one l) hT hD (by linarith only [hh₀,hh']) he⟩
  have ho := (mul_le_mul_of_nonneg_right (herr T hT')
    (by unfold outer; positivity : 0 ≤ outer l c₁)).trans hex.1
  unfold source
  linarith only [ho]

open EarlyMass

/-- Concrete coefficients for the fixed order. The exponent C controls
the running maximum; D is the uniform strip mass constant. -/
def data (m : ℕ) (l B D C c₁ : ℝ) (hl : 1 ≤ l)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hC : 0 ≤ C) : Data where
  m := m
  N := q l ^ 5
  H := l ^ 2
  peak := peak l C
  shear := q l ^ 3
  bg := B
  strip := D
  ext := epsilon l
  source := outer l c₁
  hn := one_le_pow₀ (q_ge_one _)
  hh := one_le_pow₀ hl
  hp := Real.one_le_exp (mul_nonneg hC (zero_le_one.trans hl))
  hr := pow_nonneg (q_pos _).le _
  hb := hB
  hc := hD
  he := (exp_pos _).le
  hs := (exp_pos _).le

/-- Fixed-order strip scales give all numerical hypotheses in the weighted
bootstrap, uniformly in T, the stretch profile, ν and the shear coefficient. -/
theorem eventual_budget (m : ℕ) (hB : 0 ≤ B) (hD : 0 ≤ D) (hc : 0 < c)
    (hcc : c < c₁/2) (J : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ l : ℝ in atTop, ∃ hl : 1 ≤ l,
      ∀ T : ℝ, 0 ≤ T → T ≤ nextScale l^40 →
        mass (q l)*D + T*epsilon l ≤ 1/100 ∧
        ∀ ν r lam : ℝ → ℝ, ContinuousOn ν (Icc 0 T) →
          (∀ t ∈ Icc 0 T, 0 ≤ ν t) →
          (∫ t in (0:ℝ)..T, ν t) ≤ mass (q l) →
          (∀ t ∈ Icc 0 T, |r t| ≤ q l^3) →
          ContinuousOn lam (Icc 0 T) → (∀ t ∈ Icc 0 T, 0 < lam t) →
          (∀ t ∈ Icc 0 T, ∀ z ∈ Icc t T, lam z ≤ l^2*lam t) →
          (∀ t ∈ Icc 0 T, lam t / lam T ≤ peak l C) →
          Budget (data m l B D C c₁ hl hB hD hC) T (q l) (peak l C)
            (2*terminal l c J) (mass (q l)) (terminal l c J) (target l c)
            ν r (ratio lam T) (running lam T) := by
  filter_upwards [eventually_ge_atTop 1,eventual_cost m hB hD hc hcc J C] with l hl h
  refine ⟨hl,?_⟩
  intro T hT ht
  obtain ⟨hq,h₁,h₂,hj,hs,hg,hv⟩ := h T hT ht
  refine ⟨hv,?_⟩
  intro ν r lam hν hn hm hr hlam hp hinc hmax
  have hT' := hp T (right_mem_Icc.mpr hT)
  have hi := EarlyBootstrap.normalized_peak hlam hp (right_mem_Icc.mpr hT)
  exact ⟨hq,mul_pos (by norm_num) (terminal_pos l c J),hs,hν,hn,hm,hr,
    continuousOn_const.div hlam (fun t ht => (hp t ht).ne'), div_self hT'.ne',
    scale_from_lam (one_le_pow₀ (q_ge_one l)) (one_le_pow₀ hl) hlam hp hinc,
    running_le hmax,hi.1,h₁,h₂,hj,hg⟩

end Gsqg.EarlyNumerics

module

public import Gsqg.HyperplaneGrowth
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Gsqg.EvolutionContinuity
public import Gsqg.EvolutionFrozen

@[expose] public section

/-!
# Joining the early and final intervals in Proposition 4.5

Both time supremum bounds are essential bounds on the forcing. The
conclusion is pointwise on the closed intervals, including their join.
The polynomial exponent is uniform across the three selection rules.
-/

noncomputable section
open MeasureTheory Set
open Gsqg.Weighted (Front H Pair)
open Gsqg.GraphInitial (diagonal)
open Gsqg.Indefinite (bracket energy flat correction target)
open Gsqg.HyperplaneGrowth (power Terminal)
open Gsqg.EvolutionGrowth (Regime exponent)

namespace Gsqg.EvolutionEstimates

/-- A common exponent for EI and EJ. The integer q pays for the upper
bound on the frozen coefficient and the unsplit propagator, and d for the
frequency and drift bounds in the energy argument. -/
def cost (d q : ℕ) := exponent d + 3 + q + (power d + (q + 2) + 1)

/-- The two estimates (ev:EI) and (ev:EJ), with no division by the weight
at a time other than the joining time. -/
structure Bounds {E : Type*} [NormedAddCommGroup E] (Q a s b c I J : ℝ)
    (r : ℝ → ℝ) (n : ℕ) (X : ℝ → E) : Prop where
  early : ∀ t ∈ Icc a s, ‖X t‖ ≤ Q^n * (I + J * r s)
  final : ∀ t ∈ Icc s b, ‖X t‖ ≤ c * J * r t + Q^n * (J * r s + I * r t / r s)

/-- Data common to the three branches. The late source enters through
the star norm, which is used separately in the frozen argument. -/
structure Inputs {E : Type*} [NormedAddCommGroup E] (Q a s b c I J : ℝ)
    (r : ℝ → ℝ) (g : ℝ → E) : Prop where
  q : 2 ≤ Q
  join : s ∈ Icc a b
  length : b - a ≤ Q^2
  coeff : 0 ≤ c
  i : 0 ≤ I
  j : 0 ≤ J
  pos : 0 < r s
  mono : MonotoneOn r (Icc s b)
  source : IntervalIntegrable g volume a b
  first : ∀ᵐ t, t ∈ Icc a s → ‖g t‖ ≤ I

variable {E : Type*} [NormedAddCommGroup E] {Q a s b c I J : ℝ}
    {r : ℝ → ℝ} {d q : ℕ} {g X Z : ℝ → E}

namespace Inputs
variable (h : Inputs Q a s b c I J r g)
include h

theorem early_integral {t : ℝ} (ht : t ∈ Icc a s) :
    (∫ u in a..t, ‖g u‖) ≤ Q^2 * I := by
  have ht' : t ∈ Icc a b := ⟨ht.1,ht.2.trans h.join.2⟩
  have hg := h.source.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ht'))
  have hi : (fun u => ‖g u‖) ≤ᵐ[volume.restrict (Icc a t)] (fun _ => I) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae h.first] with u hu hf
    exact hf ⟨hu.1,hu.2.trans ht.2⟩
  have hle := intervalIntegral.integral_mono_ae_restrict ht.1 hg.norm
    (intervalIntegrable_const (c := I)) hi
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  exact hle.trans (mul_le_mul_of_nonneg_right ((sub_le_sub ht'.2 le_rfl).trans h.length) h.i)

theorem lower {t : ℝ} (ht : t ∈ Icc s b) : r s ≤ r t :=
  h.mono (left_mem_Icc.mpr h.join.2) ht ht.1

theorem final_sum {t : ℝ} (ht : t ∈ Icc s b) :
    I + J * r s ≤ J * r s + I * r t / r s := by
  rw [add_comm]
  exact add_le_add le_rfl ((le_div_iff₀ h.pos).mpr
    (mul_le_mul_of_nonneg_left (h.lower ht) h.i))

theorem first_cost {d q : ℕ} :
    Q^(power d + 2) ≤ Q^cost d q := by
  apply pow_le_pow_right₀ (one_le_two.trans h.q)
  unfold cost
  omega

/-- The split branch needs the full weight at time t only in the leading
term on the final slab. The cost of the homogeneous remainder uses just
the comparison solution at the join. -/
theorem split_bounds (hc : c ≤ Q^q)
    (hz : ∀ t ∈ Icc s b, ‖Z t‖ ≤ c/2 * J * r t)
    (hi : ∀ t ∈ Icc a s, ‖X t‖ ≤ Q ^ power d * (‖Z s‖ + ∫ u in a..s, ‖g u‖))
    (hj : ∀ t ∈ Icc s b, ‖X t‖ ≤ ‖Z t‖ + Q ^ (exponent d+3) * (‖X s‖ + ‖Z s‖)) :
    Bounds Q a s b c I J r (cost d q) X := by
  let n := power d + (q + 2)
  have hq := one_le_two.trans h.q
  have hq' := zero_lt_one.trans_le hq
  have hm := mul_nonneg h.j h.pos.le
  have hp := add_nonneg h.i hm
  have hs := right_mem_Icc.mpr h.join.1
  have hz₀ : ‖Z s‖ ≤ Q^(q + 2) * (J * r s) := by
    apply (hz _ (left_mem_Icc.mpr h.join.2)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (((half_le_self h.coeff).trans hc).trans
      (pow_le_pow_right₀ hq (Nat.le_add_right q 2))) hm
  have hi₀ : (∫ u in a..s, ‖g u‖) ≤ Q^(q + 2) * I :=
    (h.early_integral hs).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hq (Nat.le_add_left _ _)) h.i)
  have hx (t : ℝ) (ht : t ∈ Icc a s) : ‖X t‖ ≤ Q^n * (I + J * r s) := by
    apply (hi t ht).trans
    rw [show n = power d + (q + 2) from rfl, pow_add, mul_assoc, add_comm I, mul_add (Q^(q + 2))]
    exact mul_le_mul_of_nonneg_left (add_le_add hz₀ hi₀) (by positivity)
  have hz' : ‖Z s‖ ≤ Q^n * (I + J * r s) :=
    hz₀.trans (mul_le_mul (pow_le_pow_right₀ hq (Nat.le_add_left _ _))
      (le_add_of_nonneg_left h.i) hm (by positivity))
  have hn : n ≤ cost d q := by unfold cost n; omega
  refine ⟨fun t ht => (hx t ht).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hq hn) hp), ?_⟩
  intro t ht
  have hr := h.pos.le.trans (h.lower ht)
  refine (hj t ht).trans (add_le_add ((hz t ht).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (half_le_self h.coeff) h.j) hr)) ?_)
  calc
    _ ≤ Q^(exponent d+3) * (Q^n * (I + J * r s) + Q^n * (I + J * r s)) :=
      mul_le_mul_of_nonneg_left (add_le_add (hx s hs) hz') (by positivity)
    _ = Q^(exponent d+3+n) * (2 * (I + J * r s)) := by rw [pow_add]; ring
    _ ≤ Q^(exponent d+3+n) * (Q * (J * r s + I * r t / r s)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul h.q (h.final_sum ht) hp hq'.le) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc, ← pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq
        (by unfold cost n; omega)) (hp.trans (h.final_sum ht))

/-- The unsplit forward propagator acts on the early value alone. -/
theorem forward_bounds
    (hi : ∀ t ∈ Icc a s, ‖X t‖ ≤ Q ^ power d * ∫ u in a..s, ‖g u‖)
    (hj : ∀ t ∈ Icc s b, ‖X t‖ ≤ c * J * r t + 2 * Q^q * (‖X s‖ * r t / r s)) :
    Bounds Q a s b c I J r (cost d q) X := by
  have hq := one_le_two.trans h.q
  have hq' := zero_lt_one.trans_le hq
  have hs := right_mem_Icc.mpr h.join.1
  have hi' (t : ℝ) (ht : t ∈ Icc a s) : ‖X t‖ ≤ Q^(power d + 2) * I := by
    rw [pow_add, mul_assoc]
    exact (hi t ht).trans (mul_le_mul_of_nonneg_left (h.early_integral hs) (by positivity))
  have hm := mul_nonneg h.j h.pos.le
  refine ⟨fun t ht => (hi' t ht).trans (mul_le_mul h.first_cost
    (le_add_of_nonneg_right hm) h.i (by positivity)), ?_⟩
  intro t ht
  have hr := h.pos.le.trans (h.lower ht)
  refine (hj t ht).trans (add_le_add le_rfl ?_)
  calc
    _ ≤ Q * Q^q * ((Q^(power d + 2) * I) * r t / r s) :=
      mul_le_mul (mul_le_mul_of_nonneg_right h.q (by positivity))
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hi' s hs) hr) h.pos.le)
        (div_nonneg (mul_nonneg (norm_nonneg _) hr) h.pos.le) (by positivity)
    _ = Q^(q + 1 + (power d + 2)) * (I * r t / r s) := by
      rw [pow_add _ (q+1), pow_succ]; ring
    _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hq (by unfold cost; omega))
      (le_add_of_nonneg_left hm) (div_nonneg (mul_nonneg h.i hr) h.pos.le) (by positivity)

end Inputs

section Low
variable [NormedSpace ℝ E] [CompleteSpace E] {A : ℝ → E →L[ℝ] E}

/-- The very low frequency branch uses the zero initial value. A
coefficient bounded by the reciprocal of the full time budget gives a
uniform bound at every earlier time. -/
theorem small_interval (hQ : 0 < Q) (hab : a ≤ b) (hlen : b - a ≤ Q^2)
    (hA : ContinuousOn A (Icc a b))
    (hsmall : ∀ t ∈ Icc a b, ∀ v, ‖A t v‖ ≤ (Q^2)⁻¹ * ‖v‖)
    (hg : IntervalIntegrable g volume a b)
    (hX : GraphExistence.Solves A g a b a 0 X) (t : ℝ) (ht : t ∈ Icc a b) :
    ‖X t‖ ≤ 3 * ∫ u in a..t, ‖g u‖ := by
  have hm := (GraphExistence.solves_iff_mild hA hg (left_mem_Icc.mpr hab)).mp hX
  have hi := hg.norm.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ht))
  have hs : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
  have he := EvolutionContinuity.norm_from_integral
    (K := (Q^2)⁻¹) (by positivity) (hm.1.mono hs) (fun u hu => hm.2 u (hs hu))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp hi)
    (fun _ _ => norm_nonneg _)
    (Filter.Eventually.of_forall fun u hu => (norm_add_le _ _).trans
      (add_le_add (hsmall u (hs (Ioc_subset_Icc_self hu)) _) le_rfl))
    t (right_mem_Icc.mpr ht.1)
  rw [norm_zero,zero_add,mul_comm] at he
  have hx : (Q^2)⁻¹ * (t - a) ≤ 1 := by
    rw [inv_mul_le_iff₀ (by positivity : 0 < Q^2), mul_one]
    exact (sub_le_sub ht.2 le_rfl).trans hlen
  exact he.trans (mul_le_mul_of_nonneg_right
    ((Real.exp_le_exp.mpr hx).trans Real.exp_one_lt_three.le)
    (intervalIntegral.integral_nonneg ht.1 (fun _ _ => norm_nonneg _)))

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem Inputs.small_bounds (h : Inputs Q a s b c I J r g)
    (hc : 3 * (b - s) ≤ c)
    (hg : ∀ᵐ t, t ∈ Icc s b → ‖g t‖ ≤ J * r t)
    (hX : ∀ t ∈ Icc a b, ‖X t‖ ≤ 3 * ∫ u in a..t, ‖g u‖) :
    Bounds Q a s b c I J r (cost d q) X := by
  have hq := one_le_two.trans h.q
  have hq' := zero_lt_one.trans_le hq
  have hpow : 3 * Q^2 ≤ Q^cost d q := by
    have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h.q 2
    refine (mul_le_mul_of_nonneg_right (show 3 ≤ Q^2 by linarith) (sq_nonneg _)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ hq (by unfold cost; omega)
  have hi (t : ℝ) (ht : t ∈ Icc a s) :
      3 * (∫ u in a..t, ‖g u‖) ≤ Q^cost d q * (I + J * r s) := by
    apply (mul_le_mul_of_nonneg_left (h.early_integral ht) (by norm_num : (0:ℝ) ≤ 3)).trans
    rw [← mul_assoc]
    exact mul_le_mul hpow (le_add_of_nonneg_right (mul_nonneg h.j h.pos.le)) h.i (by positivity)
  refine ⟨fun t ht => (hX t ⟨ht.1,ht.2.trans h.join.2⟩).trans (hi t ht), ?_⟩
  intro t ht
  have hs := h.source.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc h.join))
  have ht' : t ∈ Icc a b := ⟨h.join.1.trans ht.1,ht.2⟩
  have hj := h.source.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc h.join) (Icc_subset_uIcc ht'))
  have hh : (fun u => ‖g u‖) ≤ᵐ[volume.restrict (Icc s t)] fun _ => J * r t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hg] with u hu hb
    have hu' : u ∈ Icc s b := ⟨hu.1,hu.2.trans ht.2⟩
    exact (hb hu').trans (mul_le_mul_of_nonneg_left (h.mono hu' ht hu.2) h.j)
  have hle := intervalIntegral.integral_mono_ae_restrict ht.1 hj.norm
    (intervalIntegrable_const (c := J * r t)) hh
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  apply (hX _ ht').trans
  rw [← intervalIntegral.integral_add_adjacent_intervals hs.norm hj.norm, mul_add, add_comm]
  refine add_le_add ?_ ((hi _ (right_mem_Icc.mpr h.join.1)).trans
    (mul_le_mul_of_nonneg_left (h.final_sum ht) (by positivity)))
  refine (mul_le_mul_of_nonneg_left hle (by norm_num : (0:ℝ) ≤ 3)).trans ?_
  rw [← mul_assoc, mul_assoc c]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
    (sub_le_sub ht.2 le_rfl) (by norm_num : (0:ℝ) ≤ 3)).trans hc)
    (mul_nonneg h.j (h.pos.le.trans (h.lower ht)))

end Low

section Frequency
variable {F : Front} {α CΛ C₁ k : ℝ}

/-- It suffices to take C₁ ≥ max(2CΛ+3,CΛ+3/α). The singular factor
in the kernel bound is multiplied by κ before taking a uniform supremum. -/
theorem small_generator (F : Front) (hα : 0 < α) (h1 : α < 1)
    (hQ : 1 ≤ Q) (hlarge : 5/4 + WeightedBlock.D₀ α + 2 * FrozenKernel.g α ≤ Q)
    (hΛ : 0 ≤ CΛ) (hC : 2*CΛ + 3 ≤ C₁) (hC' : CΛ + 3/α ≤ C₁)
    (hkp : 0 ≤ k) (hk : k ≤ Q^(-C₁)) {lam B : ℝ} (hl : 0 < lam * k)
    (hl' : lam ≤ Q^CΛ) (hB : 0 ≤ B) (hB' : B ≤ Q^CΛ) (x : Pair F) :
    ‖GraphEnergy.generator F hα h1 (lam*k) B x‖ ≤ (Q^2)⁻¹ * ‖x‖ := by
  have hq := zero_lt_one.trans_le hQ
  have hl₀ : lam*k ≤ Q^(CΛ-C₁) := by
    rw [sub_eq_add_neg, Real.rpow_add hq]
    exact mul_le_mul hl' hk hkp (by positivity)
  have hp : lam*k * B ≤ Q^(-3:ℝ) := by
    refine (mul_le_mul hl₀ hB' hB (by positivity)).trans ?_
    rw [← Real.rpow_add hq]
    exact Real.rpow_le_rpow_of_exponent_le hQ (by linarith)
  have hv : lam*k ≤ Q^(-3:ℝ) :=
    hl₀.trans (Real.rpow_le_rpow_of_exponent_le hQ (by linarith))
  have hw : (lam*k)^α ≤ Q^(-3:ℝ) := by
    refine (Real.rpow_le_rpow hl.le hl₀ hα.le).trans ?_
    rw [← Real.rpow_mul hq.le]
    apply Real.rpow_le_rpow_of_exponent_le hQ
    have hh := (div_le_iff₀ hα).mp (show 3/α ≤ C₁ - CΛ by linarith)
    linarith
  have hD : 0 ≤ WeightedBlock.D₀ α := by
    exact sub_nonneg.mpr (FrozenKernel.G_antitoneOn hα h1 le_rfl (mem_Ici.mpr le_rfl)
      (mem_Ici.mpr (by norm_num)) (by norm_num))
  have hg := FrozenKernel.g_pos h1
  refine (GraphDissipation.generator_bound F hα h1 hl hB x).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have hid : (lam*k)^(α-1) * (lam*k) = (lam*k)^α := by
    rw [← Real.rpow_add_one hl.ne', sub_add_cancel]
  calc
    _ = 5/4 * (lam*k*B) + WeightedBlock.D₀ α * (lam*k) +
        2 * FrozenKernel.g α * (lam*k)^α := by
      rw [GraphDissipation.bound, ← hid]
      ring
    _ ≤ 5/4 * Q^(-3:ℝ) + WeightedBlock.D₀ α * Q^(-3:ℝ) +
        2 * FrozenKernel.g α * Q^(-3:ℝ) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hp (by norm_num))
        (mul_le_mul_of_nonneg_left hv hD)) (mul_le_mul_of_nonneg_left hw (by positivity))
    _ ≤ Q * Q^(-3:ℝ) := by
      rw [← add_mul, ← add_mul]
      exact mul_le_mul_of_nonneg_right hlarge (by positivity)
    _ = _ := by
      rw [Real.rpow_neg hq.le, Real.rpow_ofNat]
      field_simp


variable {hα : 0 < α} {h1 : α < 1} {lam B κ : ℝ → ℝ} {g X Y Z : ℝ → Pair F}

open EvolutionFrozen (Source radius radius_pos)

/-- The k < k₁ branch of ev:E. The simple length bound suffices for J,
since the coefficient in (ev:ck) exceeds three times the late length. -/
theorem small {T h r₀ : ℝ} (hQ : 5/4 + WeightedBlock.D₀ α + 2 * FrozenKernel.g α ≤ Q)
    (hΛ : 0 ≤ CΛ) (hC : 2*CΛ + 3 ≤ C₁) (hC' : CΛ + 3/α ≤ C₁)
    (hkp : 0 < k) (hk : k < Q^(-C₁))
    (hl : ∀ t ∈ Icc a 0, 0 < lam t) (hB : ∀ t ∈ Icc a 0, 0 ≤ B t)
    (hlc : ContinuousOn lam (Icc a 0)) (hBc : ContinuousOn B (Icc a 0))
    (hub : ∀ t ∈ Icc a 0, lam t + B t ≤ Q^CΛ)
    (hdata : Inputs Q a (-T) 0 c I J (radius h r₀) g)
    (hc : 3 * T ≤ c) (hsrc : Source (lam 0*k) h r₀ T J g)
    (hX : GraphExistence.Solves (fun t => GraphEnergy.generator F hα h1 (lam t*k) (B t))
      g a 0 a 0 X) :
    Bounds Q a (-T) 0 c I J (radius h r₀) (cost d q) X := by
  have ha := hdata.join.1.trans hdata.join.2
  have hq := one_le_two.trans hdata.q
  have hp (t : ℝ) (ht : t ∈ Icc a 0) := mul_pos (hl t ht) hkp
  refine hdata.small_bounds (by simpa using hc) ?_ (small_interval
    (zero_lt_one.trans_le hq) ha hdata.length (GraphEnergy.generator_continuousOn F
      hα h1 hp (hlc.mul continuousOn_const) hB hBc) ?_ hdata.source hX)
  · filter_upwards [hsrc.bound] with t ht ht'
    exact (EvolutionFrozen.norm_le_starNorm (hp 0 (right_mem_Icc.mpr ha)) _).trans (ht ht')
  · intro t ht
    exact small_generator F hα h1 hq hQ hΛ hC hC' hkp.le hk.le (hp t ht)
      (by linarith [hub t ht, hB t ht]) (hB t ht) (by linarith [hub t ht, hl t ht])

/-- Neither unsplit selection incurs any dependence on the late source
in the early bound, even when the joining form is only semidefinite. -/
theorem unsplit_early (h : Regime α Q a b d κ B) (hs : s ∈ Icc a b)
    (hg : IntervalIntegrable g volume a b)
    (hX :
      ((∀ x, 0 ≤ energy (diagonal F hα h1 (κ s) (B s)) x) ∧
        GraphExistence.Solves (fun t => GraphEnergy.generator F hα h1 (κ t) (B t))
          g a b a 0 X) ∨
      (∃ Y, Indefinite.Solves (flat (H F)) κ (fun t => diagonal F hα h1 (κ t) (B t)) Y a s ∧
        Terminal F hα h1 (κ s) (B s) (Y s) ∧
        GraphExistence.Solves (fun t => GraphEnergy.generator F hα h1 (κ t) (B t))
          g a b a (correction (flat (H F)) (Y a) (target (flat (H F)) Y g s 0 a)) X)) :
    ∀ t ∈ Icc a s, ‖X t‖ ≤ Q^power d * ∫ u in a..s, ‖g u‖ := by
  rcases hX with ⟨ht,hv⟩|⟨Y,hY,ht,hv⟩
  · exact HyperplaneGrowth.full_until h hs ht hg hv
  · simpa only [norm_zero, zero_div, zero_add] using
      (HyperplaneGrowth.selected_until h hs hY ht hg hv).2

/-- Pass from the comparison solution X_J with vanishing growing
projection to the selected solution on both closed intervals. -/
theorem split (h : Regime α Q a b d κ B) (hd : Inputs Q a s b c I J r g)
    (hc : c ≤ Q^q)
    (hY : Indefinite.Solves (flat (H F)) κ (fun t => diagonal F hα h1 (κ t) (B t)) Y a b)
    (ht : Terminal F hα h1 (κ b) (B b) (Y b))
    (hX : GraphExistence.Solves (fun t => GraphEnergy.generator F hα h1 (κ t) (B t))
      g a b a (correction (flat (H F)) (Y a) (target (flat (H F)) Y g b 0 a)) X)
    {x : Pair F}
    (hZ : GraphExistence.Solves (fun t => GraphEnergy.generator F hα h1 (κ t) (B t))
      g s b s x Z)
    (hz : bracket (flat (H F)) (Y b) (Z b) = 0)
    (hzb : ∀ t ∈ Icc s b, ‖Z t‖ ≤ c/2 * J * r t) :
    Bounds Q a s b c I J r (cost d q) X := by
  obtain ⟨hi,hj⟩ := HyperplaneGrowth.split_control h hd.join hY ht hd.source hX hZ hz
  exact hd.split_bounds hc hzb hi hj

end Frequency

section Parameters
open EvolutionFrozen
variable {F : Front} {g : ℝ → Pair F} {T κ h r₀ μ L l C : ℝ}

/-- Construct the physical inputs with measurable sources. Integrability on
the entire interval follows from the two essential bounds. -/
theorem Inputs.of_source (hQ : 2 ≤ Q) (hs : -T ∈ Icc a 0) (hl : |a| ≤ Q^2)
    (hc : 0 ≤ c) (hi : 0 ≤ I) (hj : 0 ≤ J) (hk : 0 < κ) (hh : 0 ≤ h) (hr : 0 < r₀)
    (hm : AEStronglyMeasurable g (volume.restrict (Icc a 0)))
    (he : ∀ᵐ t, t ∈ Icc a (-T) → ‖g t‖ ≤ I) (hf : Source κ h r₀ T J g) :
    Inputs Q a (-T) 0 c I J (radius h r₀) g := by
  have ha := hs.1.trans hs.2
  have hmon : Monotone (radius h r₀) :=
    fun _ _ huv => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left huv hh)) hr.le
  refine ⟨hQ,hs,by rwa [zero_sub,← abs_of_nonpos ha],hc,hi,hj,radius_pos hr _ _,
    hmon.monotoneOn _,?_,he⟩
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mpr
  suffices IntegrableOn g (Icc a 0) from this.mono_set Ioc_subset_Icc_self
  apply Integrable.mono' (integrableOn_const (C := max I (J * radius h r₀ 0))
    (s := Icc a 0) (μ := volume) (by simp [Real.volume_Icc])) hm
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae he,
    ae_restrict_of_ae hf.bound] with t ht hi' hj'
  rcases le_total t (-T) with ht'|ht'
  · exact (hi' ⟨ht.1,ht'⟩).trans (le_max_left _ _)
  · exact (norm_le_starNorm hk _).trans ((hj' ⟨ht',ht.2⟩).trans
      ((mul_le_mul_of_nonneg_left (hmon ht.2) hj).trans (le_max_right _ _)))

/-- The larger coefficient in the resonant window and the smaller one
outside both dominate the time cost of the small-frequency estimate.
One common upper bound is enough for the powers of Q in the split case. -/
theorem budget_control (hμ : 0 < μ) (hμ' : μ ≤ 1) (hL : 1 ≤ L) (hl : 0 < l)
    (hT : 0 ≤ T) (hlt : T * (l * μ) ≤ L) (hC : 3 ≤ C * l)
    (k : ℝ) :
    3 * T ≤ budget C k μ L ∧ budget C k μ L ≤ C * L^2 / μ^2 := by
  have hC' : 0 < C := pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) hC) hl.le
  have hp : 3*T ≤ C*L/μ := by
    rw [le_div_iff₀ hμ]
    calc
      _ ≤ C*l*T*μ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hT) hμ.le
      _ = C*(T*(l*μ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlt hC'.le
  have hL' := zero_lt_one.trans_le hL
  have hm : μ ≤ Real.sqrt μ := Real.le_sqrt_of_sq_le (by nlinarith)
  have hm' : Real.sqrt μ ≤ 1 := Real.sqrt_le_one.mpr hμ'
  have hmp := Real.sqrt_pos_of_pos hμ
  have h₁ : C*L/μ ≤ C*L/(μ*Real.sqrt μ) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_of_le_one_right hμ.le hm')
  have h₂ : C*L/(μ*Real.sqrt μ) ≤ C*L^2/μ^2 :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (le_self_pow₀ hL (by norm_num)) hC'.le)
      (by positivity) (by rw [sq]; exact mul_le_mul_of_nonneg_left hm hμ.le)
  unfold budget
  split
  · exact ⟨(hp.trans h₁).trans h₂,le_rfl⟩
  · exact ⟨hp.trans h₁,h₂⟩

end Parameters
end Gsqg.EvolutionEstimates

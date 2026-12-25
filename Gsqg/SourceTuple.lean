module

public import Gsqg.WaveMultilinear
public import Gsqg.GevreyBump

@[expose] public section

/-!
# The C¹ source atom at a signed frequency tuple

Use the multiplier of (nl:M) with the horizontal factor χ(r) inside the
integral. This covers both ρ(r/d) and the full kernel. The input cost
keeps the frequency of each slot, including zero. No bound on λ enters
the arity-independent constant.
-/

noncomputable section
open MeasureTheory Filter Function
open scoped Gsqg.GraphFront

namespace Gsqg.SourceTuple

open Weighted (Front both)
open WaveResolvent (Space)
open VerticalJet (coord component)
open Multilinear (phase strip)

variable (F : Front) (he : F.ε ≤ 1/10) {α : ℝ} (ha : 0 < α) (h1 : α < 1)
  (l : ℝ) (hl : 0 ≤ l) (χ : ℝ → ℝ) (hχ : Measurable χ) (hb : ∀ r, |χ r| ≤ 1)
  {n : ℕ}

theorem cut_measurable {ρ : ℝ → ℝ} (d : ℝ) (hρ : Measurable ρ) :
    Measurable (fun r : ℝ => ρ (r/d)) := hρ.comp (measurable_id.div_const _)

theorem cut_bound {ρ : ℝ → ℝ} (d : ℝ) (hρ : ∀ t, ρ t ∈ Set.Icc (0:ℝ) 1) :
    ∀ r : ℝ, |ρ (r/d)| ≤ 1 :=
  fun r => (abs_of_nonneg (hρ (r/d)).1).trans_le (hρ (r/d)).2

/-- The same pointwise frequency family as for the wave, with the actual
horizontal cutoff in the Taylor coefficient. -/
def family (hn : 2 ≤ n) (a : Fin n → Space F 1) :
    ModeIntegral.Family (Fin n) (both F) 1 :=
  { WaveKernel.family F he ha h1 l hl 1 le_rfl hn a with
    χ := χ
    cutoff := hχ
    cutoff_bound := hb }

def matrix (hn : 2 ≤ n) (t : Fin n → ℤ) (a : Fin n → Space F 1) : Space F 1 :=
  (family F he ha h1 l hl χ hχ hb hn a).coefficientJet 0 (fun j => (t j : ℝ))

theorem kernel_eq (α : ℝ) (n : ℕ) (y : ℝ) (z : ℝ × ℝ) :
    CauchyKernel.coefficient (n-1) α (HeatKernel.coefficient α) χ (GraphFront.signed F) y z =
      (χ z.1 : ℂ) * WaveKernel.kernel F α n y z := by
  unfold WaveKernel.kernel CauchyKernel.coefficient
  by_cases hz : z = 0
  · simp [hz]
  simp only [ite_eq_right hz,Complex.ofReal_mul,Complex.ofReal_one]
  ring

theorem matrix_apply (hn : 2 ≤ n) (t : Fin n → ℤ) (a : Fin n → Space F 1) (y : both F) :
    coord (both F) 1 0 (matrix F he ha h1 l hl χ hχ hb hn t a) y =
      ∫ z : ℝ × ℝ, (χ z.1 : ℂ) * WaveKernel.integrand F l 1 α t a y z ∂strip := by
  let P := family F he ha h1 l hl χ hχ hb hn a
  have h₀ : component (both F) 1 0 = coord (both F) 1 0 :=
    VerticalJet.component_eq _ _ (Nat.zero_le _)
  rw [matrix,← h₀,P.coefficientJet_apply (Nat.zero_le _),
    iteratedDerivWithin_zero,mul_zero,show phase 0 = 1 by simp [phase],one_mul]
  change Multilinear.mode
    (CauchyKernel.coefficient (Fintype.card (Fin n)-1) α (HeatKernel.coefficient α)
      χ (GraphFront.signed F) y) l y
    (fun j _ => Compactness.rep (component (both F) 1 0 (a j)))
    (fun j => (t j : ℝ)) = _
  rw [Fintype.card_fin,h₀,Multilinear.mode]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  change CauchyKernel.coefficient (n-1) α (HeatKernel.coefficient α) χ (GraphFront.signed F) y z *
      (∏ i, WaveKernel.diff F l 1 (t i) (a i) y z) =
    (χ z.1 : ℂ) * (WaveKernel.kernel F α n y z * ∏ i, WaveKernel.diff F l 1 (t i) (a i) y z)
  rw [kernel_eq,mul_assoc]

include he ha h1 hl hχ hb in
theorem integrable (hn : 2 ≤ n) (t : Fin n → ℤ) (a : Fin n → Space F 1) (y : both F) :
    Integrable (fun z : ℝ × ℝ => (χ z.1 : ℂ) * WaveKernel.integrand F l 1 α t a y z) strip := by
  refine (WaveKernel.integrable F he ha h1 l hl 1 le_rfl hn t a y).bdd_mul (c := 1)
    (Complex.measurable_ofReal.comp (hχ.comp measurable_fst)).aestronglyMeasurable ?_
  exact Eventually.of_forall fun z => by simpa using hb z.1

theorem matrix_add (hn : 2 ≤ n) (t : Fin n → ℤ) (a : Fin n → Space F 1)
    (j : Fin n) (u v : Space F 1) :
    matrix F he ha h1 l hl χ hχ hb hn t (update a j (u+v)) =
      matrix F he ha h1 l hl χ hχ hb hn t (update a j u) +
      matrix F he ha h1 l hl χ hχ hb hn t (update a j v) := by
  apply VerticalJet.coord_zero_injective _ _ (GraphFront.both_local F) (GraphFront.unique_diff F)
  apply ContinuousMap.ext
  intro y
  simp only [map_add,add_apply,matrix_apply]
  rw [← integral_add (integrable F he ha h1 l hl χ hχ hb hn t (update a j u) y)
    (integrable F he ha h1 l hl χ hχ hb hn t (update a j v) y)]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    simp only [WaveKernel.integrand_update,WaveKernel.diff_add,mul_add]

theorem matrix_smul (hn : 2 ≤ n) (t : Fin n → ℤ) (a : Fin n → Space F 1)
    (j : Fin n) (c : ℂ) (v : Space F 1) :
    matrix F he ha h1 l hl χ hχ hb hn t (update a j (c • v)) =
      c • matrix F he ha h1 l hl χ hχ hb hn t (update a j v) := by
  apply VerticalJet.coord_zero_injective _ _ (GraphFront.both_local F) (GraphFront.unique_diff F)
  apply ContinuousMap.ext
  intro y
  simp only [map_smul,smul_apply,smul_eq_mul,matrix_apply]
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  simp only [WaveKernel.integrand_update,WaveKernel.diff_smul]
  ring

def linear (hn : 2 ≤ n) (t : Fin n → ℤ) :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin n => Space F 1) (Space F 1) :=
  MultilinearMap.mk' (matrix F he ha h1 l hl χ hχ hb hn t)
    (matrix_add F he ha h1 l hl χ hχ hb hn t)
    (matrix_smul F he ha h1 l hl χ hχ hb hn t)

/-- The cutoff leaves the first-order weighted estimate unchanged. -/
theorem weighted (hn : 2 ≤ n) (t : Fin n → ℤ) (a : Fin n → Space F 1) :
    WaveBootstrap.weight l (∑ i, t i) * ‖matrix F he ha h1 l hl χ hχ hb hn t a‖ ≤
      WaveKernel.atomCost F l α t * ∏ i, ‖a i‖ := by
  rw [WaveBootstrap.weight, Int.cast_sum, WaveKernel.atomCost, mul_assoc (_ * _),
    ← Finset.prod_mul_distrib]
  exact WaveTame.first_order (family F he ha h1 l hl χ hχ hb hn a)
    (fun i => (t i : ℝ)) 0

theorem linear_bound (hn : 2 ≤ n) (t : Fin n → ℤ) (a : Fin n → Space F 1) :
    ‖linear F he ha h1 l hl χ hχ hb hn t a‖ ≤ WaveKernel.atomCost F l α t * ∏ i, ‖a i‖ := by
  have h : 1 ≤ WaveBootstrap.weight l (∑ i, t i) := by
    unfold WaveBootstrap.weight
    exact le_add_of_nonneg_right (by positivity)
  exact (le_mul_of_one_le_left (norm_nonneg _) h).trans
    (weighted F he ha h1 l hl χ hχ hb hn t a)

def complexAtom (hn : 2 ≤ n) (t : Fin n → ℤ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => Space F 1) (Space F 1) :=
  (linear F he ha h1 l hl χ hχ hb hn t).mkContinuous (WaveKernel.atomCost F l α t)
    (linear_bound F he ha h1 l hl χ hχ hb hn t)

/-- The nonlinear series begins in degree two. The output at frequency
zero is retained in all positive nonlinear degrees. -/
def atom (n : ℕ) (t : Fin n → ℤ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => Space F 1) (Space F 1) :=
  if hn : 2 ≤ n then (complexAtom F he ha h1 l hl χ hχ hb hn t).restrictScalars ℝ else 0

theorem atom_eq (hn : 2 ≤ n) (t : Fin n → ℤ) (a : Fin n → Space F 1) :
    atom F he ha h1 l hl χ hχ hb n t a =
      (family F he ha h1 l hl χ hχ hb hn a).coefficientJet 0 (fun j => (t j : ℝ)) := by
  rw [atom,dite_eq_left hn]
  rfl

theorem atom_apply (hn : 2 ≤ n) (t : Fin n → ℤ) (a : Fin n → Space F 1) (y : both F) :
    coord (both F) 1 0 (atom F he ha h1 l hl χ hχ hb n t a) y =
      ∫ z : ℝ × ℝ, (χ z.1 : ℂ) * WaveKernel.integrand F l 1 α t a y z ∂strip := by
  rw [atom_eq F he ha h1 l hl χ hχ hb hn]
  exact matrix_apply F he ha h1 l hl χ hχ hb hn t a y

theorem full_eq (hn : 2 ≤ n) (t : Fin n → ℤ) :
    atom F he ha h1 l hl (fun _ => 1) measurable_const (fun _ => by simp) n t =
      WaveKernel.atomMap F he ha h1 l hl n hn t := by
  apply ContinuousMultilinearMap.ext
  intro a
  rw [atom_eq F he ha h1 l hl _ _ _ hn,WaveKernel.atomMap_apply,
    WaveKernel.matrix_eq F he ha h1 l hl 1 le_rfl hn]
  rfl

theorem sharp (hn : 2 ≤ n) (t : Fin n → ℤ) :
    ‖atom F he ha h1 l hl χ hχ hb n t‖ ≤ WaveKernel.atomCost F l α t := by
  have h : 0 ≤ WaveKernel.atomCost F l α t :=
    mul_nonneg (mul_nonneg (WaveTame.constant_nonneg F α) (by positivity))
      (Finset.prod_nonneg fun j _ => WaveBootstrap.weight_nonneg hl (t j))
  refine ContinuousMultilinearMap.opNorm_le_bound h fun a => ?_
  rw [atom_eq F he ha h1 l hl χ hχ hb hn]
  exact linear_bound F he ha h1 l hl χ hχ hb hn t a

/-- Absorb the arity and the first-order envelope into one exponential. -/
def constant (α : ℝ) := max 1 (WaveTame.constant F α) * 32

theorem one_le_constant (α : ℝ) : 1 ≤ constant F α :=
  one_le_mul_of_one_le_of_one_le (le_max_left ..) (by norm_num)

theorem cost_le (α : ℝ) (hn : 2 ≤ n) :
    WaveTame.constant F α * ((n : ℝ)^2 * 8^n) ≤ constant F α ^ n := by
  have hx : WaveTame.constant F α ≤ (max 1 (WaveTame.constant F α))^n :=
    (le_max_right ..).trans (le_self_pow₀ (le_max_left ..) (by omega))
  have hn' : (n : ℝ) ≤ 2^n := by exact_mod_cast n.lt_two_pow_self.le
  rw [constant,mul_pow]
  refine mul_le_mul hx ?_ (by positivity) (pow_nonneg (le_trans zero_le_one (le_max_left ..)) _)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg n) hn' 2)
    (by positivity : (0 : ℝ) ≤ 8^n)).trans_eq ?_
  rw [← pow_mul, Nat.mul_comm n 2, pow_mul, ← mul_pow]
  norm_num

include hl in
theorem prod_weight_le (t : Fin n → ℤ) :
    (∏ i, WaveBootstrap.weight l (t i)) ≤ (1+l)^n * ∏ i, (1+|(t i : ℝ)|) := by
  calc
    _ ≤ ∏ i, ((1+l) * (1+|(t i : ℝ)|)) := by
      apply Finset.prod_le_prod₀ (fun i _ => WaveBootstrap.weight_nonneg hl (t i))
      intro i _
      unfold WaveBootstrap.weight
      nlinarith [abs_nonneg (t i : ℝ)]
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem atom_norm_le (n : ℕ) (t : Fin n → ℤ) :
    ‖atom F he ha h1 l hl χ hχ hb n t‖ ≤
      (constant F α * (1+l))^n * ∏ i, (1+|(t i : ℝ)|) := by
  have hC := zero_le_one.trans (one_le_constant F α)
  by_cases hn : 2 ≤ n
  · apply (sharp F he ha h1 l hl χ hχ hb hn t).trans
    rw [WaveKernel.atomCost,mul_pow (constant F α),mul_assoc (constant F α ^ n)]
    exact mul_le_mul (cost_le F α hn) (prod_weight_le l hl t)
      (Finset.prod_nonneg fun i _ => WaveBootstrap.weight_nonneg hl (t i))
      (pow_nonneg hC _)
  rw [atom,dite_eq_right hn,ContinuousMultilinearMap.opNorm_zero]
  exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by positivity)

/-- A common exponential bound at all scales in a bounded frequency range. -/
theorem bounded (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ l : ℝ, ∀ hl : 0 ≤ l, l ≤ Λ →
      ∀ χ : ℝ → ℝ, ∀ hχ : Measurable χ, ∀ hb : ∀ r, |χ r| ≤ 1,
      ∀ n : ℕ, ∀ t : Fin n → ℤ,
      ‖atom F he ha h1 l hl χ hχ hb n t‖ ≤ C^n * ∏ i, (1+|(t i : ℝ)|) := by
  have hC := zero_le_one.trans (one_le_constant F α)
  refine ⟨constant F α * (1+Λ),one_le_mul_of_one_le_of_one_le (one_le_constant F α)
    (le_add_of_nonneg_right hΛ),?_⟩
  intro l hl hl' χ hχ hb n t
  exact (atom_norm_le F he ha h1 l hl χ hχ hb n t).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (add_le_add_right hl' _) hC) n)
      (Finset.prod_nonneg fun _ _ => by positivity))

/-- The finite-strip operator with the common Gevrey cutoff of §7. -/
def atScale (d : ℝ) (n : ℕ) (t : Fin n → ℤ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => Space F 1) (Space F 1) :=
  atom F he ha h1 l hl (fun r => GevreyBump.ρ (r/d))
    (cut_measurable d GevreyBump.measurable) (cut_bound d GevreyBump.range) n t

theorem atScale_apply (d : ℝ) (hn : 2 ≤ n) (t : Fin n → ℤ)
    (a : Fin n → Space F 1) (y : both F) :
    coord (both F) 1 0 (atScale F he ha h1 l hl d n t a) y =
      ∫ z : ℝ × ℝ, (GevreyBump.ρ (z.1/d) : ℂ) * WaveKernel.integrand F l 1 α t a y z ∂strip :=
  atom_apply F he ha h1 l hl (fun r => GevreyBump.ρ (r/d))
    (cut_measurable d GevreyBump.measurable) (cut_bound d GevreyBump.range) hn t a y

theorem atScale_norm_le (d : ℝ) (n : ℕ) (t : Fin n → ℤ) :
    ‖atScale F he ha h1 l hl d n t‖ ≤
      (constant F α * (1+l))^n * ∏ i, (1+|(t i : ℝ)|) :=
  atom_norm_le F he ha h1 l hl (fun r => GevreyBump.ρ (r/d))
    (cut_measurable d GevreyBump.measurable) (cut_bound d GevreyBump.range) n t

end Gsqg.SourceTuple

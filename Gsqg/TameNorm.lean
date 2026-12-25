module

public import Gsqg.KernelSeries
public import Gsqg.GraphCoupling

@[expose] public section

/-!
# Quadratic differences and frequency norms

Propositions 3.10(d) and 3.11 use a telescoping identity with a fixed
slot. We use it twice in (nl:teles), keeping the difference and one
perturbation in known positions for the convolution estimates.
-/

noncomputable section
namespace Gsqg.TameNorm

open Function Finset MeasureTheory Filter
open scoped ENNReal
open Wiener (bracket sandwich envelope analytic joint horizontal)
open AnalyticGraph (mass)

section Telescoping

variable {n : ℕ} {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- Replace the first r entries of w by those of v. -/
def cut (v w : Fin n → X) (r : ℕ) (i : Fin n) : X :=
  if i.val < r then v i else w i

/-- The i-th step has one entry equal to the difference. -/
def step (v w : Fin n → X) (i : Fin n) :=
  update (cut v w i.val) i (v i - w i)

variable (v w : Fin n → X)

@[simp] theorem step_self (i : Fin n) : step v w i i = v i - w i := by
  simp [step]

theorem step_ne {i j : Fin n} (hne : j ≠ i) :
    step v w i j = if j.val < i.val then v j else w j := by
  rw [step,update_of_ne hne]
  rfl

theorem step_other {i j : Fin n} (hne : j ≠ i) :
    step v w i j = v j ∨ step v w i j = w j := by
  rw [step_ne v w hne]
  split <;> simp

omit [AddCommGroup X] in
@[simp] theorem cut_zero : cut v w 0 = w := by
  ext
  simp [cut]

omit [AddCommGroup X] in
@[simp] theorem cut_end : cut v w n = v := by
  funext i
  exact ite_eq_left i.isLt

omit [AddCommGroup X] in
theorem cut_succ (i : Fin n) : cut v w (i.val+1) = update (cut v w i.val) i (v i) := by
  funext j
  by_cases hj : j = i
  · simp [hj,cut]
  · rw [update_of_ne hj]
    simp only [cut]
    split_ifs <;> first | rfl | omega

omit [AddCommGroup X] in
theorem cut_prev (i : Fin n) : cut v w i.val = update (cut v w i.val) i (w i) := by
  rw [← show cut v w i.val i = w i from ite_eq_right (lt_irrefl _),update_eq_self]

/-- Local additivity only at admissible inputs suffices. -/
theorem telescope (D : (Fin n → X) → Y)
    (h : ∀ i : Fin n, D (cut v w (i.val+1)) - D (cut v w i.val) = D (step v w i)) :
    D v - D w = ∑ i, D (step v w i) := by
  have he := sum_range_sub (fun r => D (cut v w r)) n
  rw [← Fin.sum_univ_eq_sum_range,cut_zero,cut_end] at he
  exact he.symm.trans (Finset.sum_congr rfl (fun i _ => h i))

/-- A telescope through all but the first slot, for (nl:N1)(d). -/
theorem telescope_tail (v w : Fin (n+1) → X) (D : (Fin (n+1) → X) → Y)
    (h0 : v 0 = w 0)
    (h : ∀ i : Fin n, D (cut v w (i.succ.val+1)) - D (cut v w i.succ.val) =
      D (step v w i.succ)) :
    D v - D w = ∑ i : Fin n, D (step v w i.succ) := by
  have he := sum_range_sub (fun r => D (cut v w r)) (n+1)
  have ho : cut v w 1 = w := by
    simpa only [Fin.val_zero,cut_zero,h0,update_eq_self] using cut_succ v w 0
  rw [← Fin.sum_univ_eq_sum_range,cut_zero,cut_end,Fin.sum_univ_succ] at he
  simp only [Fin.val_zero,cut_zero,ho,sub_self,zero_add] at he
  exact he.symm.trans (Finset.sum_congr rfl (fun i _ => h i))

variable {R : Type*} [Ring R] [Module R X] [Module R Y]

theorem step_map (D : MultilinearMap (RingHom.id R) (fun _ : Fin n => X) Y) (i : Fin n) :
    D (cut v w (i.val+1)) - D (cut v w i.val) = D (step v w i) := by
  rw [step,D.map_update_sub,← cut_succ,← cut_prev]

theorem map_tail (v w : Fin (n+1) → X) (D : MultilinearMap (RingHom.id R) (fun _ : Fin (n+1) => X) Y)
    (h0 : v 0 = w 0) : D v - D w = ∑ i : Fin n, D (step v w i.succ) :=
  telescope_tail v w D h0 (fun i => step_map v w D i.succ)

end Telescoping
section Remainder

variable {n : ℕ} {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- Insert the distinguished difference in slot zero. -/
def initial (x z : X) : Fin (n+1) → X :=
  update (fun _ => x) 0 z

/-- Move the first differing slot to zero, so that the next telescope
holds that slot fixed. -/
def pivot (x z₁ z₂ : X) (i : Fin (n+1)) : Fin (n+1) → X :=
  step (fun _ => x+z₁) (fun _ => x+z₂) i ∘ Equiv.swap i 0

/-- The ordered list of inputs in (nl:teles). -/
def remainderInputs (x z₁ z₂ : X) (i : Fin (n+1)) (j : Fin n) :=
  step (pivot x z₁ z₂ i) (initial x (z₁-z₂)) j.succ

variable (x z₁ z₂ : X) (i : Fin (n+1)) (j : Fin n)

@[simp] theorem pivot_zero : pivot x z₁ z₂ i 0 = z₁-z₂ := by
  simp [pivot]

theorem pivot_other {k : Fin (n+1)} (hk : k ≠ 0) :
    pivot x z₁ z₂ i k = x+z₁ ∨ pivot x z₁ z₂ i k = x+z₂ := by
  have h : Equiv.swap i 0 k ≠ i :=
    fun he => hk ((Equiv.swap i 0).injective (he.trans (Equiv.swap_apply_right _ _).symm))
  exact step_other _ _ h

@[simp] theorem remainder_zero : remainderInputs x z₁ z₂ i j 0 = z₁-z₂ := by
  exact (step_other _ _ (Fin.succ_ne_zero j).symm).elim
    (fun h => h.trans (pivot_zero x z₁ z₂ i)) (fun h => h.trans (by simp [initial]))

theorem remainder_perturbation :
    remainderInputs x z₁ z₂ i j j.succ = z₁ ∨ remainderInputs x z₁ z₂ i j j.succ = z₂ := by
  rw [remainderInputs,step_self,initial,update_of_ne (Fin.succ_ne_zero j)]
  rcases pivot_other x z₁ z₂ i (Fin.succ_ne_zero j) with h|h <;> simp [h]

theorem remainder_other {k : Fin (n+1)} (hk : k ≠ 0) (hk' : k ≠ j.succ) :
    remainderInputs x z₁ z₂ i j k = x+z₁ ∨ remainderInputs x z₁ z₂ i j k = x+z₂ ∨
    remainderInputs x z₁ z₂ i j k = x := by
  unfold remainderInputs
  rcases step_other (pivot x z₁ z₂ i) (initial x (z₁-z₂)) hk' with h|h
  · rw [h]
    exact (pivot_other x z₁ z₂ i hk).imp_right Or.inl
  · exact Or.inr (Or.inr (h.trans (update_of_ne hk _ _)))

variable {R : Type*} [Ring R] [Module R X] [Module R Y]

/-- The n(n−1) terms of (nl:teles), with no binomial loss. -/
theorem difference (D : MultilinearMap (RingHom.id R) (fun _ : Fin (n+1) => X) Y)
    (hs : ∀ v (e : Equiv.Perm (Fin (n+1))), D (v ∘ e) = D v) :
    D (fun _ => x+z₁) - D (fun _ => x+z₂) - (n+1) • D (initial x (z₁-z₂)) =
      ∑ i : Fin (n+1), ∑ j : Fin n, D (remainderInputs x z₁ z₂ i j) := by
  have he : (n+1) • D (initial x (z₁-z₂)) =
      ∑ _ : Fin (n+1), D (initial x (z₁-z₂)) := by simp
  rw [telescope _ _ D (step_map _ _ D),he,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hs _ (Equiv.swap i 0)]
  exact map_tail (pivot x z₁ z₂ i) (initial x (z₁-z₂)) D (by simp [initial])

end Remainder

section Weights

variable {n : ℕ} {L a : ℝ}

/-- Nonnegative real horizontal powers in Remark 3.12. -/
def weight (L a k : ℝ) : ℝ≥0∞ := (1 + horizontal L k)^a

theorem measurable_weight (L a : ℝ) : Measurable (weight L a) :=
  (measurable_const.add (Wiener.measurable_horizontal L)).pow_const a

theorem weight_sum (hn : 0 < n) (hL : 0 ≤ L) (ha : 0 ≤ a) (k : Fin n → ℝ) :
    weight L a (∑ i, k i) ≤ (n : ℝ≥0∞)^a * ∑ i, weight L a (k i) := by
  have he : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0,hn⟩,Finset.mem_univ _⟩
  obtain ⟨i,hi,h⟩ := exists_max_image _ (fun j => |k j|) he
  have hs : |∑ j, k j| ≤ (n:ℝ) * |k i| := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    simpa using (Finset.sum_le_sum h)
  have hr : (1:ℝ) + L * |∑ j, k j| ≤ (n:ℝ) * (1 + L * |k i|) := by
    nlinarith [mul_le_mul_of_nonneg_left hs hL, show (1:ℝ) ≤ ↑n by exact_mod_cast hn]
  have hb := ENNReal.ofReal_le_ofReal hr
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity : 0 ≤ (n:ℝ)),ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_one,ENNReal.ofReal_natCast] at hb
  refine (ENNReal.rpow_le_rpow hb ha).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ ha]
  exact mul_le_mul_right (single_le_sum (f := fun j => weight L a (k j)) (fun _ _ => zero_le) hi) _

def weightedSlot (g : Fin n → ℝ → ℝ≥0∞) (L a : ℝ) (i j : Fin n) (t : ℝ) : ℝ≥0∞ :=
  g j t * if j = i then weight L a t else 1

theorem prod_weightedSlot (g : Fin n → ℝ → ℝ≥0∞) (i : Fin n) (k : Fin n → ℝ) :
    ∏ j, weightedSlot g L a i j (k j) = (∏ j, g j (k j)) * weight L a (k i) := by
  unfold weightedSlot
  rw [Finset.prod_mul_distrib]
  simp

/-- The n-fold convolution version of Remark 3.12. The estimate retains
all mass at the integer atoms, including frequency zero. -/
theorem weight_star {μ : Measure ℝ} [SigmaFinite μ] (hm : Push.FrequencyMeasure μ)
    (hn : 0 < n) (hL : 0 ≤ L) (ha : 0 ≤ a)
    {g : Fin n → ℝ → ℝ≥0∞} (hg : ∀ i, Measurable (g i)) :
    ∀ᵐ k ∂μ, Push.star μ g k * weight L a k ≤
      (n : ℝ≥0∞)^a * ∑ i, Push.star μ (weightedSlot g L a i) k := by
  have hstar : Measurable (Push.star μ g) := Measure.measurable_rnDeriv _ _
  have hw := measurable_weight L a
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (hstar.fun_mul hw) ?_
  intro s hs _
  have hS : Measurable (fun k : Fin n → ℝ => ∑ i, k i) := by fun_prop
  have hprod : Measurable (fun k : Fin n → ℝ => ∏ i, g i (k i)) := by fun_prop
  have hwg (i : Fin n) : Measurable (Push.star μ (weightedSlot g L a i)) :=
    Measure.measurable_rnDeriv _ _
  change (∫⁻ x in s, (Push.star μ g * weight L a) x ∂μ) ≤ _
  rw [← setLIntegral_withDensity_eq_setLIntegral_mul _ hstar hw hs, hm.star_spec,
    setLIntegral_map hs hw hS, setLIntegral_withDensity_eq_setLIntegral_mul _ hprod
      (show Measurable (fun k : Fin n → ℝ => weight L a (∑ i, k i)) from hw.comp hS) (hS hs),
    lintegral_const_mul _ (Finset.measurable_fun_sum _ (fun i _ => hwg i)),
    lintegral_finsetSum _ (fun i _ => hwg i)]
  simp_rw [hm.setLIntegral_star _ hs, prod_weightedSlot]
  have hwi (i : Fin n) : Measurable (fun k : Fin n → ℝ =>
      (∏ j, g j (k j)) * weight L a (k i)) := hprod.fun_mul (hw.comp (measurable_pi_apply i))
  rw [← lintegral_finsetSum _ (fun i _ => hwi i),
    ← lintegral_const_mul _ (Finset.measurable_fun_sum _ (fun i _ => hwi i))]
  apply lintegral_mono
  intro k
  dsimp only [Pi.mul_apply]
  rw [← Finset.mul_sum, mul_left_comm]
  exact mul_le_mul_right (weight_sum hn hL ha k) _

end Weights

section Scale

variable {μ : Measure ℝ} {X : Type*} [NormedAddCommGroup X] {L R ρ M : ℝ}

/-- Scale comparison before and after integration. The codomain can be
an arbitrary vertical jet, or the weighted energy space. -/
theorem compare_mass (hL : 0 ≤ L) (hR : 0 ≤ R) (hM : 1 ≤ M) (h : L ≤ M*R)
    (f : ℝ → X) :
    mass μ 1 ρ L f ≤ ENNReal.ofReal M * mass μ 1 ρ R f := by
  unfold mass
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro k
  simp only [joint,horizontal,pow_one]
  rw [mul_left_comm (ENNReal.ofReal M),mul_left_comm (ENNReal.ofReal M)]
  apply mul_le_mul_right
  apply mul_le_mul_right
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by linarith)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_le_mul_of_nonneg_right h (abs_nonneg k)])

theorem lower_mass (hL : 0 ≤ L) (f : ℝ → X) :
    ENNReal.ofReal (min 1 L) * mass μ 1 ρ 1 f ≤ mass μ 1 ρ L f := by
  unfold mass
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro k
  simp only [joint,horizontal,pow_one,one_mul]
  rw [mul_left_comm (ENNReal.ofReal (min 1 L)),mul_left_comm (ENNReal.ofReal (min 1 L))]
  apply mul_le_mul_right
  apply mul_le_mul_right
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by
    nlinarith [min_le_left (1:ℝ) L, mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) L) (abs_nonneg k)])

theorem upper_mass (hL : 0 ≤ L) (f : ℝ → X) :
    mass μ 1 ρ L f ≤ ENNReal.ofReal (max 1 L) * mass μ 1 ρ 1 f :=
  compare_mass hL zero_le_one (le_max_left _ _) (by rw [mul_one]; exact le_max_right _ _) f

theorem inverse_mass (hL : 0 < L) (f : ℝ → X) :
    mass μ 1 ρ 1 f ≤ ENNReal.ofReal (max 1 L⁻¹) * mass μ 1 ρ L f :=
  compare_mass zero_le_one hL.le (le_max_left _ _) (by
    rw [← inv_mul_cancel₀ hL.ne']
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hL.le) f

/-- The alternative norm in Remark 3.12. -/
theorem alternative_quadratic (hL : 0 < L) {N z : ℝ → X} {C : ℝ≥0∞}
    (hb : mass μ 1 ρ L N ≤ C * mass μ 1 ρ L z ^ 2) :
    mass μ 1 ρ 1 N ≤ C * ENNReal.ofReal (max 1 L⁻¹) * ENNReal.ofReal (max 1 L)^2 *
      mass μ 1 ρ 1 z ^ 2 := by
  refine (inverse_mass hL N).trans ?_
  refine (mul_le_mul_right (hb.trans (mul_le_mul_right
    (pow_le_pow_left₀ zero_le (upper_mass hL.le z) 2) _)) _).trans_eq ?_
  rw [mul_pow]
  ac_rfl

end Scale
section Integration

variable {μ : Measure ℝ} {ρ : ℝ} {X : Type*} [NormedAddCommGroup X] {L : ℝ}

theorem bracket_ae {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f μ) :
    bracket μ ρ f = ∫⁻ k, f k * analytic ρ k ∂μ :=
  lintegral_withDensity_eq_lintegral_mul₀ hf (Wiener.measurable_analytic ρ).aemeasurable

theorem bracket_add {f g : ℝ → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    bracket μ ρ (f+g) = bracket μ ρ f + bracket μ ρ g := by
  rw [bracket_ae (hf.add hg), bracket_ae hf, bracket_ae hg]
  simp only [Pi.add_apply,add_mul]
  exact lintegral_add_left' (hf.fun_mul (Wiener.measurable_analytic _).aemeasurable) _

theorem bracket_sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ≥0∞}
    (hF : ∀ i, Measurable (F i)) :
    bracket μ ρ (fun k => ∑ i ∈ s, F i k) = ∑ i ∈ s, bracket μ ρ (F i) := by
  rw [Wiener.bracket_eq (Finset.measurable_fun_sum s (fun i _ => hF i))]
  simp_rw [Finset.sum_mul, Wiener.bracket_eq (hF _)]
  exact lintegral_finsetSum s (fun i _ => (hF i).fun_mul (Wiener.measurable_analytic _))

theorem density_add {f g : ℝ → X} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) :
    bracket μ ρ (KernelSeries.density L f + KernelSeries.density L g) =
      mass μ 1 ρ L f + mass μ 1 ρ L g := by
  have hw : AEMeasurable (fun t => 1 + horizontal L t) μ :=
    (measurable_const.add (Wiener.measurable_horizontal L)).aemeasurable
  rw [← KernelSeries.bracket_density hf,← KernelSeries.bracket_density hg]
  exact bracket_add (hf.eNorm.fun_mul hw) (hg.eNorm.fun_mul hw)

/-- Smallness of the common majorant in the residual estimates follows
from the three input norms. -/
theorem small_sum {x u v : ℝ → X} (hx : AEStronglyMeasurable x μ)
    (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ)
    (hs : mass μ 1 ρ L x + mass μ 1 ρ L u + mass μ 1 ρ L v ≤ 1/32) :
    bracket μ ρ (KernelSeries.density L x + KernelSeries.density L u +
      KernelSeries.density L v) ≤ 1/32 := by
  have hd (f : ℝ → X) (h : AEStronglyMeasurable f μ) :
      AEMeasurable (KernelSeries.density L f) μ :=
    h.eNorm.fun_mul (measurable_const.add (Wiener.measurable_horizontal L)).aemeasurable
  rw [bracket_add ((hd x hx).add (hd u hu)) (hd v hv),density_add hx hu,
    KernelSeries.bracket_density hv]
  exact hs

variable [SigmaFinite μ] {C : ℝ≥0∞} {g σ z f : ℝ → ℝ≥0∞}

theorem remainder_norm (hm : GraphFrequency.StripMeasure μ) (hρ : 0 ≤ ρ)
    (hg : bracket μ ρ g ≤ 1/32)
    (h : ∀ᵐ k ∂μ, f k ≤ C * sandwich μ σ (envelope μ g) z k) :
    bracket μ ρ f ≤ (2*C) * bracket μ ρ σ * bracket μ ρ z := by
  have he := Wiener.bracket_mono h ρ
  rw [Wiener.bracket_smul (Wiener.measurable_sandwich _ _ _ _) ρ C] at he
  refine he.trans ((mul_le_mul_right (Wiener.bracket_sandwich
    (GraphCoupling.conv hm) (GraphCoupling.zero hm) hρ hg σ z) C).trans_eq ?_)
  ac_rfl

/-- The weighted energy estimate of (nl:N2lip) with arbitrary exterior
densities. Neither energy nor sup norms carry a horizontal weight here. -/
theorem remainder_lip (hm : GraphFrequency.StripMeasure μ) (hρ : 0 ≤ ρ)
    (hg : bracket μ ρ g ≤ 1/32) {u v : ℝ → ℝ≥0∞}
    (hu : AEMeasurable u μ) (hv : AEMeasurable v μ)
    (h : ∀ᵐ k ∂μ, f k ≤ C * sandwich μ (u+v) (envelope μ g) z k) :
    bracket μ ρ f ≤ (2*C) * (bracket μ ρ u + bracket μ ρ v) * bracket μ ρ z := by
  rw [← bracket_add hu hv]
  exact remainder_norm hm hρ hg h

/-- Conversion of a frequency-wise bound with arbitrary vertical order
to the corresponding graph norm. -/
theorem graph_lip (hm : GraphFrequency.StripMeasure μ) (hρ : 0 ≤ ρ)
    (hg : bracket μ ρ g ≤ 1/32) {u v Z F : ℝ → X}
    (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ)
    (hz : AEStronglyMeasurable Z μ) (hF : AEStronglyMeasurable F μ)
    (h : ∀ᵐ k ∂μ, KernelSeries.density L F k ≤ C * sandwich μ
      (KernelSeries.density L u + KernelSeries.density L v)
      (envelope μ g) (KernelSeries.density L Z) k) :
    mass μ 1 ρ L F ≤ (2*C) * (mass μ 1 ρ L u + mass μ 1 ρ L v) * mass μ 1 ρ L Z := by
  rw [← KernelSeries.bracket_density hF, ← KernelSeries.bracket_density hz, ← density_add hu hv]
  exact remainder_norm hm hρ hg h

theorem graph_quadratic (hm : GraphFrequency.StripMeasure μ) (hρ : 0 ≤ ρ)
    (hg : bracket μ ρ g ≤ 1/32) {Z F : ℝ → X}
    (hz : AEStronglyMeasurable Z μ) (hF : AEStronglyMeasurable F μ)
    (h : ∀ᵐ k ∂μ, KernelSeries.density L F k ≤ C * sandwich μ
      (KernelSeries.density L Z) (envelope μ g) (KernelSeries.density L Z) k) :
    mass μ 1 ρ L F ≤ (2*C) * mass μ 1 ρ L Z ^ 2 := by
  rw [← KernelSeries.bracket_density hF,← KernelSeries.bracket_density hz,sq,← mul_assoc]
  exact remainder_norm hm hρ hg h

end Integration

section Aggregate

variable {μ : Measure ℝ} [SigmaFinite μ] {ρ : ℝ} {n : ℕ} {ι : Type*}

theorem bracket_products (hm : Push.FrequencyMeasure μ) (hρ : 0 ≤ ρ) (s : Finset ι)
    {g : ι → Fin n → ℝ → ℝ≥0∞} (hg : ∀ j i, Measurable (g j i)) :
    bracket μ ρ (fun k => ∑ j ∈ s, Push.star μ (g j) k) ≤
      ∑ j ∈ s, ∏ i, bracket μ ρ (g j i) := by
  rw [bracket_sum s (fun j => GraphCoupling.measurable_push (g j))]
  exact Finset.sum_le_sum fun j _ => KernelSeries.bracket_tuple hm hρ (hg j)

theorem two_sums (hm : Push.FrequencyMeasure μ) (hρ : 0 ≤ ρ) (s : Finset ι)
    {C D : ℝ≥0∞} {p : ℝ → ℝ≥0∞}
    {f : Fin n → Fin n → ℝ → ℝ≥0∞} {g : ι → Fin n → ℝ → ℝ≥0∞}
    (hf : ∀ j i, Measurable (f j i)) (hg : ∀ j i, Measurable (g j i))
    (h : ∀ᵐ k ∂μ, p k ≤ C * (∑ j, Push.star μ (f j) k) +
      D * (∑ j ∈ s, Push.star μ (g j) k)) :
    bracket μ ρ p ≤ C * (∑ j, ∏ i, bracket μ ρ (f j i)) +
      D * (∑ j ∈ s, ∏ i, bracket μ ρ (g j i)) := by
  have hf' := Finset.measurable_fun_sum Finset.univ
    (fun j _ => GraphCoupling.measurable_push (μ := μ) (f j))
  have hg' := Finset.measurable_fun_sum s
    (fun j _ => GraphCoupling.measurable_push (μ := μ) (g j))
  let F := fun k => C * (∑ j, Push.star μ (f j) k)
  let G := fun k => D * (∑ j ∈ s, Push.star μ (g j) k)
  have hb : bracket μ ρ p ≤ bracket μ ρ (F+G) := Wiener.bracket_mono h ρ
  have hF : Measurable F := measurable_const.fun_mul hf'
  have hG : Measurable G := measurable_const.fun_mul hg'
  rw [bracket_add hF.aemeasurable hG.aemeasurable] at hb
  unfold F G at hb
  rw [Wiener.bracket_smul hf',Wiener.bracket_smul hg'] at hb
  exact hb.trans (add_le_add (mul_le_mul_right (bracket_products hm hρ univ hf) C)
    (mul_le_mul_right (bracket_products hm hρ s hg) D))

open ModeCount VerticalJet

variable {E : Set ℝ} [CompactSpace E] {m : ℕ} {L : ℝ}
    {A : Fin n → ℝ → Jet E m}

/-- For lower orders the factors are the truncated jet densities. -/
def slot (A : Fin n → ℝ → Jet E m) (L : ℝ) (r : Fin n → ℕ) (i : Fin n) (k : ℝ) :=
  ENNReal.ofReal (ell A L i (r i) k)

omit [SigmaFinite μ] in
theorem measurable_slot (h : ∀ i, StronglyMeasurable (A i)) (r : Fin n → ℕ) (i : Fin n) :
    Measurable (slot A L r i) := by
  have hv (j : ℕ) : Measurable (value A i j) :=
    ((component E m j).continuous.comp_stronglyMeasurable (h i)).norm.measurable
  exact (Measurable.fun_mul (by fun_prop : Measurable (fun k : ℝ => 1+L*|k|))
    (Finset.measurable_fun_sum _ (fun j _ => hv j))).ennreal_ofReal

/-- Full graph-norm estimate at every vertical order m ≥ 2, retaining
the support sum in (nl:tame)(c) for the later nonlinear estimates. -/
theorem graph_high (hm : Push.FrequencyMeasure μ) (hρ : 0 ≤ ρ)
    (hA : ∀ i, StronglyMeasurable (A i))
    {C D : ℝ≥0∞} {F : ℝ → Jet E m} (hF : AEStronglyMeasurable F μ)
    (h : ∀ᵐ k ∂μ, KernelSeries.density L F k ≤ C * (∑ j,
      ModeCount.product μ A L (highOrder m j) k) + D * (∑ S ∈ supports (Fin n) m,
      ModeCount.product μ A L (lowOrder m S) k)) :
    mass μ 1 ρ L F ≤ C * (∑ j, ∏ i, bracket μ ρ (slot A L (highOrder m j) i)) +
      D * (∑ S ∈ supports (Fin n) m, ∏ i, bracket μ ρ (slot A L (lowOrder m S) i)) := by
  rw [← KernelSeries.bracket_density hF]
  exact two_sums hm hρ _ (fun j => measurable_slot hA (highOrder m j))
    (fun S => measurable_slot hA (lowOrder m S)) h

end Aggregate
end Gsqg.TameNorm

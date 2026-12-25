module

public import Gsqg.SlowProduct
public import Gsqg.Multilinear

@[expose] public section

/-!
# Pushing an internal mode through addition in the slow norm

At fixed time the input bound uses λ, while the output trajectory norm
uses the running minimum. The analytic weight is placed on the tuple
*before* taking the supremum. The pushforward uses the Lebesgue coefficient
space with a positive number of slots, so it does not require an atom at zero.
-/

noncomputable section
open Set Filter MeasureTheory Function
open scoped Real Topology

namespace Gsqg.SlowPush

open SlowStrip SlowStrip.Scales SlowSynthesis SlowProduct
open Multilinear (frequencies)

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {p : Scales}

abbrev tuples (n : ℕ) := frequencies (Fin n) volume

theorem sum_ac (hn : 0 < n) :
    (tuples n).map (fun k => ∑ i, k i) ≪ volume := by
  cases n with
  | zero => omega
  | succ n =>
    refine Measure.AbsolutelyContinuous.mk fun s hs hz => ?_
    have e := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (n+1) => (volume : Measure ℝ)) 0).symm
    let S := fun k : Fin (n+1) → ℝ => ∑ i, k i
    have hS : Measurable S := by unfold S; fun_prop
    unfold tuples frequencies
    rw [Measure.map_apply hS hs, ← e.map_eq,Measure.map_apply e.measurable (hS hs),
      Measure.prod_apply_symm (e.measurable (hS hs))]
    refine (lintegral_congr_ae (ae_of_all _ fun k => ?_)).trans lintegral_zero_fun
    have h := (quasiMeasurePreserving_add_right volume (∑ i, k i)).preimage_null hz
    simpa [S,MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, preimage,
      Fin.sum_univ_succ, Fin.insertNth_zero] using h

theorem measurable_tuple {X : Type*} [NormedAddCommGroup X]
    {f : Fin n → ℝ → X} (hf : ∀ i, AEStronglyMeasurable (f i) volume) :
    AEStronglyMeasurable (fun k : Fin n → ℝ => fun i => f i (k i)) (tuples n) := by
  let g := fun i : Fin n => fun x : X => fun j : Fin n => if i = j then x else 0
  have hc (i : Fin n) : Continuous (g i) := by
    apply continuous_pi
    intro j
    by_cases h : i = j <;> simp [g,h,continuous_id',continuous_const]
  have he (k : Fin n → ℝ) : (fun i => f i (k i)) = ∑ i, g i (f i (k i)) := by
    ext j
    simp [Finset.sum_apply,g]
  rw [funext he]
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    (hc i).comp_aestronglyMeasurable ((hf i).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure ℝ)) i))

theorem tuple_major {Y : Type*} [NormedAddCommGroup Y] (C : ℝ)
    {f : Fin n → ℝ → ℝ} (hf : ∀ i, Integrable (f i) volume)
    {u : (Fin n → ℝ) → Y} (hu : AEStronglyMeasurable u (tuples n))
    (hb : ∀ k, ‖u k‖ ≤ C * ∏ i, f i (k i)) :
    Integrable u (tuples n) ∧ (∫ k, ‖u k‖ ∂tuples n) ≤ C * ∏ i, ∫ l, f i l := by
  have hi := (Integrable.fintype_prod hf).const_mul C
  have hm := hi.mono' hu (ae_of_all _ hb)
  refine ⟨hm,(integral_mono hm.norm hi hb).trans_eq ?_⟩
  rw [integral_const_mul,integral_fintype_prod_eq_prod (E := fun _ => ℝ)
    (μ := fun _ : Fin n => volume) f]

theorem tuple_meas {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (T : (Fin n → ℝ) × (Fin n → X) → Y) (hc : Continuous T)
    {f : Fin n → ℝ → X} (hf : ∀ i, AEStronglyMeasurable (f i) volume) :
    AEStronglyMeasurable (fun k => T (k,fun i => f i (k i))) (tuples n) :=
  hc.comp_aestronglyMeasurable
    (continuous_id.aestronglyMeasurable.prodMk (measurable_tuple hf))

theorem tuple_bound {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (T : (Fin n → ℝ) × (Fin n → X) → Y) (hc : Continuous T) (C : ℝ)
    (hb : ∀ k u, ‖T (k,u)‖ ≤ C * ∏ i, ‖u i‖)
    (f : Fin n → ℝ →₁[volume] X) :
    Integrable (fun k => T (k,fun i => f i (k i))) (tuples n) ∧
    (∫ k, ‖T (k,fun i => f i (k i))‖ ∂tuples n) ≤ C * ∏ i, ‖f i‖ := by
  simp_rw [L1.norm_eq_integral_norm]
  exact tuple_major C (fun i => (L1.integrable_coeFn (f i)).norm)
    (tuple_meas T hc (fun i => Lp.aestronglyMeasurable (f i))) (fun k => hb _ _)

theorem exp_le (p : Scales) (t : p.I) (k : Fin n → ℝ) :
    Real.exp (p.exponent (∑ i, k i) t) ≤ ∏ i, Real.exp (p.exponent (k i) t) := by
  rw [← Real.exp_sum]
  apply Real.exp_monotone
  unfold Scales.exponent
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
    (mul_nonneg (zero_le_one.trans (p.time_factor t.property)) (p.radius_pos t).le)

theorem slot_le (p : Scales) (t : p.I) (k : ℝ) :
    1 + p.scale t * |k| ≤ p.L * (1 + p.bar t * |k|) := by
  have hl := le_of_mul_le_mul_right
    (show 1 * p.bar t ≤ p.L * p.bar t by
      rw [one_mul]; exact (p.lower _ t.property).trans (p.upper _ t.property)) (p.bar_pos _)
  rw [mul_add,mul_one,← mul_assoc]
  exact add_le_add hl (mul_le_mul_of_nonneg_right (p.upper _ t.property) (abs_nonneg _))

theorem slot_bound (p : Scales) (t : p.I) (k : ℝ) (u : C(p.I,E)) :
    Real.exp (p.exponent k t) *
      ((1 + p.scale t * |k|) * ‖(p.weight k t)⁻¹ • u t‖) ≤ p.L * ‖u‖ := by
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (slot_le p t k) (norm_nonneg _)) (Real.exp_pos _).le).trans ?_
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (p.weight_pos k t).le)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (u.norm_coe_le_norm t) p.L_pos.le)
  calc
    _ = p.L * (p.weight k t * ((p.weight k t)⁻¹ * ‖u t‖)) := by unfold Scales.weight; ring
    _ ≤ _ := by rw [mul_inv_cancel_left₀ (p.weight_pos k t).ne']

/-- A mode at fixed frequency tuple and time. The bound is the one obtained
before Fourier pushforward, including the output horizontal derivative. -/
structure Kernel (p : Scales) (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  arity : 0 < n
  value : (Fin n → ℝ) → p.I → MultilinearMap (RingHom.id ℂ) (fun _ : Fin n => E) E
  continuous : Continuous (fun z : (Fin n → ℝ) × p.I × (Fin n → E) => value z.1 z.2.1 z.2.2)
  C : ℝ
  nonneg : 0 ≤ C
  bound : ∀ k (t : p.I) u, (1 + p.scale t * |∑ i, k i|) * ‖value k t u‖ ≤
    C * ∏ i, ((1 + p.scale t * |k i|) * ‖u i‖)

namespace Kernel

variable (a : Kernel p n E)

def cost := a.C * p.L^n

theorem cost_nonneg : 0 ≤ a.cost := mul_nonneg a.nonneg (pow_nonneg p.L_pos.le _)

def fiber (k : Fin n → ℝ) (u : Fin n → C(p.I,E)) : C(p.I,E) :=
  ⟨fun t => p.weight (∑ i, k i) t • a.value k t
    (fun i => (p.weight (k i) t)⁻¹ • u i t),by
    have hw (l : ℝ) : Continuous (fun t : p.I => p.weight l t) :=
      by unfold Scales.weight Scales.exponent Scales.radius; fun_prop
    exact (hw _).smul (a.continuous.comp (continuous_const.prodMk
      (continuous_id.prodMk (continuous_pi fun i =>
        ((hw _).inv₀ (fun _ => (p.weight_pos _ _).ne')).smul (u i).continuous))))⟩

set_option maxHeartbeats 400000 in
theorem continuous_fiber :
    Continuous (fun z : (Fin n → ℝ) × (Fin n → C(p.I,E)) => a.fiber z.1 z.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hw (l : (Fin n → ℝ) → ℝ) (hl : Continuous l) :
      Continuous (fun z : ((Fin n → ℝ) × (Fin n → C(p.I,E))) × p.I =>
        p.weight (l z.1.1) z.2) :=
    by unfold Scales.weight Scales.exponent Scales.radius; fun_prop
  exact (hw (fun k => ∑ i, k i) (by fun_prop)).smul
    (a.continuous.comp (continuous_fst.fst.prodMk (continuous_snd.prodMk
      (continuous_pi fun i => ((hw _ (continuous_apply i)).inv₀
        (fun _ => (p.weight_pos _ _).ne')).smul
        (((continuous_apply i).comp continuous_fst.snd).eval continuous_snd)))))

theorem fiber_bound (k : Fin n → ℝ) (u : Fin n → C(p.I,E)) :
    ‖a.fiber k u‖ ≤ a.cost * ∏ i, ‖u i‖ := by
  have hC := a.nonneg
  have hl := p.L_pos
  refine (ContinuousMap.norm_le _ (mul_nonneg a.cost_nonneg (by positivity))).mpr (fun t => ?_)
  let v := fun i => (p.weight (k i) t)⁻¹ • u i t
  change ‖p.weight _ t • a.value k t v‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg (p.weight_pos _ _).le,Scales.weight,mul_comm
    (1 + p.bar _ * _),mul_assoc]
  have hv : (1+p.bar t * |∑ i, k i|) * ‖a.value k t v‖ ≤
      a.C * ∏ i, ((1+p.scale t * |k i|) * ‖v i‖) :=
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (p.lower _ t.property) (abs_nonneg _))) (norm_nonneg _)).trans
      (a.bound k t v)
  have ht := p.bar_pos t
  refine (mul_le_mul (exp_le p t k) hv (by positivity) (by positivity)).trans ?_
  rw [mul_left_comm,← Finset.prod_mul_distrib]
  refine (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ ?_ (fun i _ => slot_bound p t (k i) (u i)))
    hC).trans_eq ?_
  · intro i _
    have hs := (p.bar_pos t).trans_le (p.lower _ t.property)
    positivity
  · rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,cost,mul_assoc]

def input (f : Fin n → p.Space E) (k : Fin n → ℝ) : C(p.I,E) :=
  a.fiber k (fun i => f i (k i))

theorem integrable (f : Fin n → p.Space E) : Integrable (a.input f) (tuples n) :=
  (tuple_bound _ a.continuous_fiber a.cost a.fiber_bound f).1

theorem integral_bound (f : Fin n → p.Space E) :
    (∫ k, ‖a.input f k‖ ∂tuples n) ≤ a.cost * ∏ i, ‖f i‖ :=
  (tuple_bound _ a.continuous_fiber a.cost a.fiber_bound f).2

def mode (f : Fin n → p.Space E) (t : p.I) (x : ℝ) (k : Fin n → ℝ) : E :=
  factor 0 x (∑ i, k i) • a.value k t (fun i => Symbol.raw (f i) (k i) t)

theorem test_eq (f : Fin n → p.Space E) (t : p.I) (x : ℝ) (k : Fin n → ℝ) :
    Product.test t x (∑ i, k i) • a.input f k t = a.mode f t x k := by
  simp only [Product.test,input,fiber,ContinuousMap.coe_mk,mul_smul,Complex.coe_smul,
    inv_smul_smul₀ (p.weight_pos _ _).ne',mode,Symbol.raw]

theorem integrable_mode (f : Fin n → p.Space E) (t : p.I) (x : ℝ) :
    Integrable (a.mode f t x) (tuples n) := by
  have hi := (ContinuousMap.evalCLM ℂ t).integrable_comp (a.integrable f)
  have hS : Measurable (fun k : Fin n → ℝ => ∑ i, k i) := by fun_prop
  refine (hi.bdd_smul 1 ((Product.test_meas t x).comp hS).aestronglyMeasurable
    (ae_of_all _ fun k => Product.test_bound t x _)).congr ?_
  exact ae_of_all _ (a.test_eq f t x)

variable [CompleteSpace E]

set_option maxHeartbeats 600000 in
theorem exists_output (f : Fin n → p.Space E) :
    ∃ g : p.Space E, ‖g‖ ≤ a.cost * ∏ i, ‖f i‖ ∧
      ∀ t : p.I, ∀ x, synthesis 0 g t x = ∫ k, a.mode f t x k ∂tuples n := by
  let S := fun k : Fin n → ℝ => ∑ i, k i
  have hS : Measurable S := by unfold S; fun_prop
  have hi := a.integrable f
  obtain ⟨H,hH,ht,hp⟩ := Push.push hS (sum_ac a.arity) hi
  refine ⟨hH.toL1 H,?_,?_⟩
  · have hh := hp (normSeminorm ℝ _) continuous_norm univ MeasurableSet.univ
    simp only [preimage_univ,setIntegral_univ,coe_normSeminorm] at hh
    rw [L1.norm_eq_integral_norm]
    refine (integral_congr_ae ?_).trans_le (hh.trans (a.integral_bound f))
    filter_upwards [hH.coeFn_toL1] with k hk
    exact congrArg norm hk
  intro t x
  have hm := Product.test_meas t x
  have hb := Product.test_bound t x
  have hh := (Product.eval_integral hH hm hb t).symm.trans
    ((congrArg (fun u : C(p.I,E) => u t) (ht _ hm hb).symm).trans
      (Product.eval_integral hi (hm.comp hS) (fun k => hb (S k)) t))
  refine Eq.trans ?_ (hh.trans ?_)
  · apply integral_congr_ae
    filter_upwards [hH.coeFn_toL1] with k hk
    simp only [wave,Product.test,Symbol.raw,hk,p.clamp_eq,mul_smul,Complex.coe_smul]
  · exact integral_congr_ae (ae_of_all _ (a.test_eq f t x))

def output (f : Fin n → p.Space E) := (a.exists_output f).choose

theorem output_bound (f : Fin n → p.Space E) :
    ‖a.output f‖ ≤ a.cost * ∏ i, ‖f i‖ := (a.exists_output f).choose_spec.1

theorem inverse (f : Fin n → p.Space E) (t : p.I) (x : ℝ) :
    synthesis 0 (a.output f) t x = ∫ k, a.mode f t x k ∂tuples n :=
  (a.exists_output f).choose_spec.2 t x

omit [CompleteSpace E] in
theorem raw_update (f : Fin n → p.Space E) (i : Fin n) (u : p.Space E)
    (k : Fin n → ℝ) (t : p.I) :
    (fun j => Symbol.raw (update f i u j) (k j) t) =
      update (fun j => Symbol.raw (f j) (k j) t) i (Symbol.raw u (k i) t) := by
  ext j
  by_cases h : j = i <;> simp [h]

theorem add (f : Fin n → p.Space E) (i : Fin n) (u v : p.Space E) :
    a.output (update f i (u+v)) = a.output (update f i u) + a.output (update f i v) := by
  apply synthesis_injective
  intro t x
  rw [Product.synthesis_add,a.inverse,a.inverse,a.inverse,
    ← integral_add (a.integrable_mode _ t x) (a.integrable_mode _ t x)]
  apply integral_congr_ae
  filter_upwards [(Measure.quasiMeasurePreserving_eval
    (fun _ : Fin n => (volume : Measure ℝ)) i).ae (SlowLinear.LinearPart.raw_add u v)] with k hk
  simp only [mode,raw_update,hk t,MultilinearMap.map_update_add,smul_add]

theorem smul (f : Fin n → p.Space E) (i : Fin n) (c : ℂ) (u : p.Space E) :
    a.output (update f i (c • u)) = c • a.output (update f i u) := by
  apply synthesis_injective
  intro t x
  rw [Product.synthesis_smul,a.inverse,a.inverse,← integral_smul]
  apply integral_congr_ae
  filter_upwards [(Measure.quasiMeasurePreserving_eval
    (fun _ : Fin n => (volume : Measure ℝ)) i).ae (Lp.coeFn_smul c u)] with k hk
  have h : Symbol.raw (c • u) (k i) t = c • Symbol.raw u (k i) t := by
    simp only [Symbol.raw,hk,Pi.smul_apply,smul_apply]
    rw [smul_comm]
  simp only [mode,raw_update,h,MultilinearMap.map_update_smul,RingHom.id_apply]
  rw [smul_comm]

def multilinear : MultilinearMap (RingHom.id ℂ) (fun _ : Fin n => p.Space E) (p.Space E) :=
  MultilinearMap.mk' a.output a.add a.smul

def op : ContinuousMultilinearMap ℂ (fun _ : Fin n => p.Space E) (p.Space E) :=
  a.multilinear.mkContinuous a.cost a.output_bound

theorem op_norm : ‖a.op‖ ≤ a.cost :=
  ContinuousMultilinearMap.opNorm_le_bound a.cost_nonneg a.output_bound

theorem op_apply (f : Fin n → p.Space E) (t : p.I) (x : ℝ) :
    synthesis 0 (a.op f) t x = ∫ k, a.mode f t x k ∂tuples n :=
  a.inverse f t x

end Kernel

section Series

open scoped ENNReal

/-- The constant in the polynomial absorption estimate does not depend on
the physical scales or on the degree of the current term. -/
def polynomial (d : ℕ) : ℝ := (Wiener.coefficient_bound d).choose.toReal

theorem polynomial_nonneg (d : ℕ) : 0 ≤ polynomial d := ENNReal.toReal_nonneg

theorem polynomial_le (d j : ℕ) :
    ((j+2 : ℕ) : ℝ)^d * 8^(j+2) ≤ polynomial d * 16^j := by
  have h := (Wiener.coefficient_bound d).choose_spec
  have hfin := h.1
  have hle := ENNReal.toReal_mono (by finiteness) (h.2 j)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_pow,
    ENNReal.toReal_pow,ENNReal.toReal_add (by finiteness) (by finiteness)] at hle
  simpa [polynomial] using hle

variable [CompleteSpace E] (a : ∀ j : ℕ, Kernel p (j+2) E)

def series : SlowStrip.Series (p.Space E) := fun j => (a j).op

/-- The two factors of L come from the two inputs retained in the
quadratic estimate. Every additional L is paid by a factor of the radius. -/
theorem series_major {d : ℕ} {A R : ℝ} (hA : 0 ≤ A)
    (ha : ∀ j, (a j).C ≤ A * ((j+2 : ℕ) : ℝ)^d * 8^(j+2))
    (hR : 0 ≤ R) (hs : p.L * R ≤ 1/32) (j : ℕ) :
    (series a).major R j ≤ A * polynomial (d+1) * p.L^2 * (1/2 : ℝ)^j := by
  have hl := p.L_pos
  have hp := polynomial_nonneg (d+1)
  have hb := (a j).op_norm.trans (mul_le_mul_of_nonneg_right (ha j) (pow_nonneg hl.le _))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb
    (Nat.cast_nonneg (α := ℝ) (j+2))) (pow_nonneg hR j)).trans ?_
  calc
    _ = A * (((j+2 : ℕ) : ℝ)^(d+1) * 8^(j+2)) * p.L^2 * (p.L * R)^j := by
      rw [pow_succ _ d,pow_add p.L,mul_pow]
      ring
    _ ≤ A * (polynomial (d+1) * 16^j) * p.L^2 * (1/32 : ℝ)^j := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (polynomial_le _ _) hA) (by positivity))
        (pow_le_pow_left₀ (mul_nonneg hl.le hR) hs _) (by positivity) (by positivity)
    _ = _ := by
      rw [show (1/2 : ℝ) = 16 * (1/32) by norm_num,mul_pow]
      ring

theorem inverse_sum {R : ℝ} (h : Summable ((series a).major R))
    {f : p.Space E} (hf : ‖f‖ ≤ R) (t : p.I) (x : ℝ) :
    HasSum (fun j => ∫ k, (a j).mode (fun _ => f) t x k ∂tuples (j+2))
      (synthesis 0 ((series a).sum f) t x) := by
  let T := Product.evalSpace E t x
  have hs := (series a).summable h hf
  have ht := (hs.mapL T).hasSum
  rw [← T.map_tsum hs] at ht
  exact (funext fun j => (a j).op_apply (fun _ => f) t x) ▸ ht

theorem diagonal {d : ℕ} {A R : ℝ} (hA : 0 ≤ A)
    (ha : ∀ j, (a j).C ≤ A * ((j+2 : ℕ) : ℝ)^d * 8^(j+2))
    (hs : p.L * R ≤ 1/32) {f : p.Space E} (hf : ‖f‖ ≤ R) (t : p.I) (x : ℝ) :
    HasSum (fun j => ∫ k, (a j).mode (fun _ => f) t x k ∂tuples (j+2))
      (synthesis 0 ((series a).sum f) t x) :=
  let hR := (norm_nonneg _).trans hf
  inverse_sum a (summable_major _ hR (series_major a hA ha hR hs)) hf t x

end Series

end Gsqg.SlowPush

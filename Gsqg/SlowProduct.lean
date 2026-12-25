module

public import Gsqg.SlowSynthesis
public import Gsqg.SlowLinear
public import Gsqg.Push
public import Gsqg.CompositionSeries
public import Gsqg.VerticalProduct
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

/-!
# Products in the slow strip space

Push the weighted product in the trajectory space through addition of
Lebesgue frequencies. Testing with the phase divided by the output weight
recovers the pointwise product simultaneously at every time. There is no
zero-frequency atom.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology

namespace Gsqg.SlowProduct
open SlowStrip SlowStrip.Scales SlowSynthesis

variable {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] {p : Scales}

structure Product (p : Scales) (E F G : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G] where
  B : p.I → E →L[ℂ] F →L[ℂ] G
  continuous : Continuous (fun z : p.I × E × F => B z.1 z.2.1 z.2.2)
  C : ℝ
  nonneg : 0 ≤ C
  bound : ∀ t u v, ‖B t u v‖ ≤ C * ‖u‖ * ‖v‖

namespace Product

variable (b : Product p E F G)

def fiber (z : ℝ × ℝ) (u : C(p.I,E)) (v : C(p.I,F)) : C(p.I,G) :=
  ⟨fun t => p.weight (z.1 + z.2) t • b.B t
    ((p.weight z.1 t)⁻¹ • u t) ((p.weight z.2 t)⁻¹ • v t),by
    have hw (k : ℝ) : Continuous (fun t : p.I => p.weight k t) :=
      by unfold Scales.weight Scales.exponent Scales.radius; fun_prop
    exact (hw _).smul (b.continuous.comp (continuous_id.prodMk
      ((((hw z.1).inv₀ (fun t => (p.weight_pos _ _).ne')).smul u.continuous).prodMk
        (((hw z.2).inv₀ (fun t => (p.weight_pos _ _).ne')).smul v.continuous))))⟩

set_option maxHeartbeats 450000 in
theorem fiber_cont :
    Continuous (fun z : (ℝ × ℝ) × C(p.I,E) × C(p.I,F) => b.fiber z.1 z.2.1 z.2.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hw (k : ((ℝ × ℝ) × C(p.I,E) × C(p.I,F)) × p.I → ℝ) (hk : Continuous k) :
      Continuous (fun z => p.weight (k z) z.2) :=
    by unfold Scales.weight Scales.exponent Scales.radius; fun_prop
  exact (hw _ (continuous_fst.fst.fst.add continuous_fst.fst.snd)).smul
    (b.continuous.comp (continuous_snd.prodMk
      ((((hw _ continuous_fst.fst.fst).inv₀ (fun z => (p.weight_pos _ _).ne')).smul
        (continuous_fst.snd.fst.eval continuous_snd)).prodMk
       (((hw _ continuous_fst.fst.snd).inv₀ (fun z => (p.weight_pos _ _).ne')).smul
        (continuous_fst.snd.snd.eval continuous_snd)))))

theorem fiber_bound (z : ℝ × ℝ) (u : C(p.I,E)) (v : C(p.I,F)) :
    ‖b.fiber z u v‖ ≤ b.C * ‖u‖ * ‖v‖ := by
  have hc := b.nonneg
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
  simp only [fiber,ContinuousMap.coe_mk,norm_smul,Real.norm_of_nonneg (p.weight_pos _ _).le]
  refine (mul_le_mul (p.weight_add t.property z.1 z.2) (b.bound _ _ _)
    (norm_nonneg _) (mul_nonneg (p.weight_pos _ _).le (p.weight_pos _ _).le)).trans ?_
  simp only [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (p.weight_pos _ _).le)]
  have h₁ := (p.weight_pos z.1 t).ne'
  have h₂ := (p.weight_pos z.2 t).ne'
  refine le_trans ?_ (mul_le_mul (mul_le_mul_of_nonneg_left (u.norm_coe_le_norm t) hc)
    (v.norm_coe_le_norm t) (norm_nonneg _) (by positivity))
  exact le_of_eq (by field_simp)

def M (f : p.Space E) (g : p.Space F) (z : ℝ × ℝ) := b.fiber z (f z.1) (g z.2)

theorem integrable_pairs {X Y Z : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedAddCommGroup Z] (a : (ℝ × ℝ) × X × Y → Z) (hc : Continuous a) (K : ℝ)
    (hb : ∀ z x y, ‖a (z,x,y)‖ ≤ K * ‖x‖ * ‖y‖)
    {f : ℝ → X} {g : ℝ → Y} (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun z : ℝ × ℝ => a (z, f z.1, g z.2)) (volume.prod volume) := by
  have hi := (hf.norm.const_mul K).mul_prod hg.norm
  have hm : AEStronglyMeasurable (fun z : ℝ × ℝ => (z,f z.1,g z.2)) (volume.prod volume) :=
    continuous_id.aestronglyMeasurable.prodMk
      (hf.1.comp_fst.prodMk hg.1.comp_snd)
  exact hi.mono' (hc.comp_aestronglyMeasurable hm) (Eventually.of_forall fun z => hb _ _ _)

theorem integrable (f : p.Space E) (g : p.Space F) :
    Integrable (b.M f g) (volume.prod volume) :=
  integrable_pairs _ b.fiber_cont b.C b.fiber_bound
    (L1.integrable_coeFn f) (L1.integrable_coeFn g)

theorem integral_bound (f : p.Space E) (g : p.Space F) :
    (∫ z, ‖b.M f g z‖ ∂volume.prod volume) ≤ b.C * ‖f‖ * ‖g‖ := by
  have hi := ((L1.integrable_coeFn f).norm.const_mul b.C).mul_prod (L1.integrable_coeFn g).norm
  refine (integral_mono (b.integrable f g).norm hi (fun z => b.fiber_bound _ _ _)).trans_eq ?_
  rw [integral_prod_mul (fun k => b.C * ‖f k‖) (fun k => ‖g k‖),integral_const_mul,
    L1.norm_eq_integral_norm f,L1.norm_eq_integral_norm g]

def test (t : p.I) (x k : ℝ) : ℂ := factor 0 x k * ((p.weight k t)⁻¹ : ℝ)

theorem test_meas (t : p.I) (x : ℝ) : Measurable (test t x) := by
  unfold test factor Scales.weight Scales.exponent Scales.radius
  fun_prop

theorem test_bound (t : p.I) (x k : ℝ) : ‖test t x k‖ ≤ 1 := by
  rw [test,norm_mul,factor_norm,pow_zero,one_mul,Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (p.weight_pos k t).le)]
  exact inv_le_one_of_one_le₀ (p.weight_ge_one k t.property)

theorem test_eq (f : p.Space E) (g : p.Space F) (t : p.I) (x : ℝ) (z : ℝ × ℝ) :
    test t x (z.1 + z.2) • b.M f g z t =
      b.B t (wave 0 f t x z.1) (wave 0 g t x z.2) := by
  simp only [test,M,fiber,ContinuousMap.coe_mk,mul_smul,Complex.coe_smul,
    inv_smul_smul₀ (p.weight_pos _ _).ne',wave,Symbol.raw,p.clamp_eq,
    factor,pow_zero,mul_one,add_mul,Complex.ofReal_add,Complex.exp_add,map_smul,smul_apply]
  rw [smul_comm]

theorem integrable_wave (f : p.Space E) (t : p.I) (x : ℝ) : Integrable (wave 0 f t x) := by
  unfold wave
  simpa only [factor,pow_zero,mul_one,p.clamp_eq,id_eq] using
    Push.integrable_phase (S := id) (raw_integrable f t) measurable_id x

variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]

theorem push_sum {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {A : ℝ × ℝ → X} (hi : Integrable A (volume.prod volume)) :
    ∃ H : ℝ → X, Integrable H ∧ (∫ k, ‖H k‖) ≤ (∫ z, ‖A z‖ ∂volume.prod volume) ∧
      (∀ φ : ℝ → ℂ, Measurable φ → (∀ k, ‖φ k‖ ≤ 1) →
        (∫ z, φ (z.1+z.2) • A z ∂volume.prod volume) = ∫ k, φ k • H k) := by
  obtain ⟨H,hH,ht,hp⟩ := Push.push (S := fun z : ℝ × ℝ => z.1+z.2) measurable_add
    (quasiMeasurePreserving_add volume volume).absolutelyContinuous hi
  refine ⟨H,hH,?_,ht⟩
  simpa only [preimage_univ,setIntegral_univ,coe_normSeminorm] using
    hp (normSeminorm ℝ _) continuous_norm univ MeasurableSet.univ

set_option maxHeartbeats 500000 in
theorem eval_integral {J : Type*} [TopologicalSpace J] [CompactSpace J]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {U : X → C(J,G)}
    (hU : Integrable U μ) {φ : X → ℂ} (hm : Measurable φ) (hb : ∀ k, ‖φ k‖ ≤ 1) (t : J) :
    (∫ k, φ k • U k ∂μ) t = ∫ k, φ k • U k t ∂μ := by
  have hi : Integrable (fun k => φ k • U k) μ :=
    hU.bdd_smul 1 hm.aestronglyMeasurable (Eventually.of_forall hb)
  exact ContinuousMap.integral_apply hi t

theorem push_apply {J : Type*} [TopologicalSpace J] [CompactSpace J]
    {A : ℝ × ℝ → C(J,G)} {H : ℝ → C(J,G)} (hi : Integrable A (volume.prod volume))
    (hH : Integrable H) (φ : ℝ → ℂ) (hm : Measurable φ) (hb : ∀ k, ‖φ k‖ ≤ 1)
    (ht : (∫ z, φ (z.1+z.2) • A z ∂volume.prod volume) = ∫ k, φ k • H k) (t : J) :
    (∫ k, φ k • H k t) = (∫ z, φ (z.1+z.2) • A z t ∂volume.prod volume) :=
  (eval_integral hH hm hb t).symm.trans ((congrArg (fun u : C(J,G) => u t) ht.symm).trans
    (eval_integral hi (hm.comp measurable_add) (fun z => hb (z.1 + z.2)) t))

set_option maxHeartbeats 600000 in
theorem exists_product (f : p.Space E) (g : p.Space F) :
    ∃ u : p.Space G, ‖u‖ ≤ b.C * ‖f‖ * ‖g‖ ∧
      ∀ t : p.I, ∀ x, synthesis 0 u t x = b.B t (synthesis 0 f t x) (synthesis 0 g t x) := by
  have hi := b.integrable f g
  obtain ⟨H,hH,hp,ht⟩ := push_sum hi
  refine ⟨hH.toL1 H,?_,?_⟩
  · rw [L1.norm_eq_integral_norm]
    refine (integral_congr_ae ?_).trans_le (hp.trans (b.integral_bound f g))
    filter_upwards [hH.coeFn_toL1] with k hk
    exact congrArg norm hk
  intro t x
  have hh := push_apply hi hH _ (test_meas t x) (test_bound t x)
    (ht _ (test_meas t x) (test_bound t x)) t
  refine Eq.trans ?_ (hh.trans ?_)
  · apply integral_congr_ae
    filter_upwards [hH.coeFn_toL1] with k hk
    simp only [wave, test,Symbol.raw,hk,p.clamp_eq,mul_smul,Complex.coe_smul]
  · refine Eq.trans ?_ (integral_prod_bilin (b.B t) (integrable_wave f t x) (integrable_wave g t x))
    exact integral_congr_ae (Eventually.of_forall fun z => b.test_eq f g t x z)

def mul (f : p.Space E) (g : p.Space F) : p.Space G := (b.exists_product f g).choose

theorem mul_bound (f : p.Space E) (g : p.Space F) : ‖b.mul f g‖ ≤ b.C * ‖f‖ * ‖g‖ :=
  (b.exists_product f g).choose_spec.1

theorem mul_eq (f : p.Space E) (g : p.Space F) (t : p.I) (x : ℝ) :
    synthesis 0 (b.mul f g) t x = b.B t (synthesis 0 f t x) (synthesis 0 g t x) :=
  (b.exists_product f g).choose_spec.2 t x

omit [CompleteSpace E] in
theorem synthesis_add (f g : p.Space E) (t : p.I) (x : ℝ) :
    synthesis 0 (f+g) t x = synthesis 0 f t x + synthesis 0 g t x := by
  unfold synthesis
  rw [← integral_add (integrable_wave f t x) (integrable_wave g t x)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add f g] with k hk
  simp only [wave,Symbol.raw,hk,Pi.add_apply,add_apply,smul_add]

omit [CompleteSpace E] in
theorem synthesis_smul (c : ℂ) (f : p.Space E) (t : p.I) (x : ℝ) :
    synthesis 0 (c • f) t x = c • synthesis 0 f t x := by
  unfold synthesis
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c f] with k hk
  simp only [wave,Symbol.raw,hk,Pi.smul_apply,smul_apply]
  rw [smul_comm (_:ℝ) c,smul_comm _ c]

def linear : p.Space E →ₗ[ℂ] p.Space F →ₗ[ℂ] p.Space G where
  toFun f := {
    toFun := b.mul f
    map_add' := fun g h => synthesis_injective fun t x => by
      rw [b.mul_eq,synthesis_add,synthesis_add,b.mul_eq,b.mul_eq,map_add]
    map_smul' := fun c g => synthesis_injective fun t x => by
      rw [RingHom.id_apply,b.mul_eq,synthesis_smul,synthesis_smul,b.mul_eq,map_smul] }
  map_add' f h := by
    apply LinearMap.ext
    intro g
    change b.mul (f+h) g = b.mul f g + b.mul h g
    apply synthesis_injective
    intro t x
    rw [b.mul_eq,synthesis_add,synthesis_add,b.mul_eq,b.mul_eq,map_add,add_apply]
  map_smul' c f := by
    apply LinearMap.ext
    intro g
    change b.mul (c • f) g = c • b.mul f g
    apply synthesis_injective
    intro t x
    rw [b.mul_eq,synthesis_smul,synthesis_smul,b.mul_eq,map_smul,smul_apply]

def op : p.Space E →L[ℂ] p.Space F →L[ℂ] p.Space G :=
  b.linear.mkContinuous₂ b.C b.mul_bound

theorem op_apply (f : p.Space E) (g : p.Space F) (t : p.I) (x : ℝ) :
    synthesis 0 (b.op f g) t x = b.B t (synthesis 0 f t x) (synthesis 0 g t x) :=
  b.mul_eq f g t x

theorem norm_op (f : p.Space E) : ‖b.op f‖ ≤ b.C * ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg b.nonneg (norm_nonneg _)) (b.mul_bound f)

theorem norm_op_bound : ‖b.op‖ ≤ b.C :=
  ContinuousLinearMap.opNorm_le_bound _ b.nonneg b.norm_op

theorem small {R : ℝ} (hR : 0 ≤ R) (h : b.C * (8/3) * R ≤ 1/4) :
    ‖b.op‖ * (8/3) * R ≤ 1/4 :=
  (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right b.norm_op_bound (by norm_num)) hR).trans h

omit [CompleteSpace E] in
theorem norm_synthesis (f : p.Space E) (t : p.I) (x : ℝ) :
    ‖synthesis 0 f t x‖ ≤ ‖f‖ := by
  rw [synthesis,L1.norm_eq_integral_norm f]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (integrable_wave f t x).norm (L1.integrable_coeFn f).norm ?_)
  intro k
  change ‖wave 0 f t x k‖ ≤ ‖f k‖
  rw [wave_norm,pow_zero,one_mul,p.clamp_eq]
  exact (le_mul_of_one_le_left (norm_nonneg _) (p.weight_ge_one k t.property)).trans
    (Symbol.weight_raw f k t)

omit [CompleteSpace E] in
def evalSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (t : p.I) (x : ℝ) :
    p.Space E →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := fun f => synthesis 0 f t x
      map_add' := fun f g => synthesis_add f g t x
      map_smul' := fun c f => synthesis_smul c f t x }
    1 (fun f => by rw [one_mul]; exact norm_synthesis f t x)

end Product

open VerticalJet

/-- Multiplication of vertical Cᵐ profiles, with time-dependent scalar
coefficient as in the exterior shear term. -/
def profiles (D : Set ℝ) [CompactSpace D] (m : ℕ) (c : C(p.I,ℂ)) :
    Product p (Jet D m) (Jet D m) (Jet D m) where
  B t := c t • prodCLM D m
  continuous := (c.continuous.comp continuous_fst).smul
    (((prodCLM D m).continuous.comp continuous_snd.fst).clm_apply continuous_snd.snd)
  C := ‖c‖ * (2^(m+1)-1)
  nonneg := mul_nonneg (norm_nonneg _) (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
  bound t u v := by
    change ‖c t • prodCLM D m u v‖ ≤ _
    rw [norm_smul,mul_assoc ‖c‖,mul_assoc ‖c‖]
    exact mul_le_mul (c.norm_coe_le_norm _) (norm_prodCLM_le D m u v)
      (norm_nonneg _) (norm_nonneg _)

section Taylor

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (B : X →L[ℂ] X →L[ℂ] X)

/-- In the pure Lebesgue algebra there is no multiplicative unit.
Start the recursion with the given exterior coefficient. -/
def seeded (a : X) : ∀ n : ℕ, ContinuousMultilinearMap ℂ (fun _ : Fin n => X) X
  | 0 => ContinuousMultilinearMap.constOfIsEmpty ℂ (fun _ : Fin 0 => X) a
  | n+1 => ContinuousMultilinearMap.uncurryRight (Ei := fun _ : Fin (n+1) => X)
      (B.compContinuousMultilinearMap (seeded a n))

theorem seeded_zero (a x : X) : seeded B a 0 (fun _ => x) = a := rfl

theorem seeded_succ (a x : X) (n : ℕ) :
    seeded B a (n+1) (fun _ => x) = B (seeded B a n (fun _ => x)) x := rfl

theorem seeded_bound (a : X) (n : ℕ) : ‖seeded B a n‖ ≤ ‖B‖^n * ‖a‖ := by
  induction n with
  | zero => simp [seeded]
  | succ n ih =>
    rw [seeded,ContinuousMultilinearMap.uncurryRight_norm,pow_succ',mul_assoc]
    exact (B.norm_compContinuousMultilinearMap_le _).trans
      (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

/-- The separate quadratic shear term is already a bounded bilinear map. -/
def quadratic : ContinuousMultilinearMap ℂ (fun _ : Fin 2 => X) X :=
  ContinuousMultilinearMap.uncurryRight (Ei := fun _ : Fin 2 => X)
    ((continuousMultilinearCurryFin1 ℂ X (X →L[ℂ] X)).symm B)

theorem quadratic_eq (x : X) : quadratic B (fun _ => x) = B x x := rfl

theorem norm_quadratic : ‖quadratic B‖ = ‖B‖ := by
  rw [quadratic,ContinuousMultilinearMap.uncurryRight_norm,LinearIsometryEquiv.norm_map]

/-- Terms of degree ≥ 2 in the exterior composition. The degree one
term is B (a 1), acting as P in SlowLinear.LinearPart.flux. -/
def series (a : ℕ → X) : Series X := fun n => seeded B (a (n+2)) (n+2)

theorem degree_bound (n : ℕ) : ((n+2 : ℕ) : ℝ) ≤ 2 * 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    push_cast at *
    rw [pow_succ]
    linarith [(one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n))]

theorem series_bound {A K R : ℝ} (a : ℕ → X) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hR : 0 ≤ R) (ha : ∀ n : ℕ, ‖a (n+2)‖ ≤ A * K^n) (hs : ‖B‖ * K * R ≤ 1/4)
    (n : ℕ) : (series B a).major R n ≤ (2*A*‖B‖^2) * (1/2 : ℝ)^n := by
  unfold Series.major series
  refine (mul_le_mul_of_nonneg_right (mul_le_mul
    ((seeded_bound B _ _).trans (mul_le_mul_of_nonneg_left (ha n) (by positivity)))
    (degree_bound n) (by positivity) (by positivity)) (pow_nonneg hR n)).trans ?_
  calc
    _ = (2*A*‖B‖^2) * (2 * (‖B‖ * K * R))^n := by
      simp only [mul_pow,pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)

/-- The coefficient of f^(q+1) after integration in θ of the Taylor
expansion of ∂Y Ψ. No constant term is included. -/
def normalized (P : ℕ → X) : ℕ → X
  | 0 => 0
  | q+1 => ((q+1).factorial : ℂ)⁻¹ • P q

/-- A convenient choice of the m-dependent factor in the Cauchy bound. -/
def prefactor (m : ℕ) (A : ℝ) := A * 2^m * m.factorial

theorem factorial_le (m q : ℕ) :
    ((q+m).factorial : ℝ) ≤ 2^(q+m) * (q+1).factorial * m.factorial := by
  have h : (q+m).factorial ≤ 2^(q+m) * (q+1).factorial * m.factorial := by
    rw [← Nat.add_choose_mul_factorial_mul_factorial q m]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.choose_le_two_pow _ _)
      (Nat.factorial_le (Nat.le_succ _)))
  exact_mod_cast h

theorem normalized_le {m : ℕ} {A : ℝ} {P : ℕ → X} (hA : 0 ≤ A)
    (hP : ∀ q : ℕ, ‖P q‖ ≤ A * (q+m).factorial * (4/3 : ℝ)^q) (q : ℕ) :
    ‖normalized P (q+1)‖ ≤ prefactor m A * (8/3 : ℝ)^q := by
  rw [normalized,norm_smul,norm_inv,Complex.norm_natCast]
  have hq : 0 < ((q+1).factorial : ℝ) := by positivity
  rw [inv_mul_le_iff₀ hq]
  refine (hP q).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (factorial_le m q) hA) (by positivity)).trans_eq ?_)
  unfold prefactor
  rw [pow_add,show (8/3 : ℝ) = 2*(4/3) by norm_num,mul_pow]
  ring

/-- Cauchy growth on the radius 3/4 discs suffices for the geometric
smallness test in Flux.small_geometric. This isolates the degree-one term. -/
theorem cauchy_bound {m : ℕ} {A R : ℝ} {P : ℕ → X} (hA : 0 ≤ A)
    (hP : ∀ q : ℕ, ‖P q‖ ≤ A * (q+m).factorial * (4/3 : ℝ)^q)
    (hR : 0 ≤ R) (hs : ‖B‖ * (8/3) * R ≤ 1/4) (n : ℕ) :
    (series B (normalized P)).major R n ≤
      (2*(prefactor m A*(8/3))*‖B‖^2) * (1/2 : ℝ)^n := by
  refine series_bound B _ (by unfold prefactor; positivity) (by norm_num) hR ?_ hs n
  intro q
  refine (normalized_le hA hP (q+1)).trans_eq ?_
  rw [pow_succ',mul_assoc]

/-- Concentrate the shear term in the degree two component. -/
def shear : Series X
  | 0 => quadratic B
  | _+1 => 0

theorem shear_sum (x : X) : (shear B).sum x = B x x := by
  rw [Series.sum,tsum_eq_single 0]
  · exact quadratic_eq B x
  · rintro (_|n) h
    · contradiction
    · exact rfl

theorem shear_bound (R : ℝ) (n : ℕ) :
    (shear B).major R n ≤ 2*‖B‖ * (1/2 : ℝ)^n := by
  cases n with
  | zero => simp [Series.major,shear,norm_quadratic,mul_comm]
  | succ n =>
    simp only [Series.major,shear,norm_zero,zero_mul]
    positivity

variable (Q Q' : Series X)

theorem major_add {R K K' : ℝ} (hR : 0 ≤ R)
    (h : ∀ n, Q.major R n ≤ K * (1/2 : ℝ)^n)
    (h' : ∀ n, Q'.major R n ≤ K' * (1/2 : ℝ)^n) (n : ℕ) :
    (Q + Q').major R n ≤ (K+K') * (1/2 : ℝ)^n := by
  rw [add_mul]
  refine le_trans ?_ (add_le_add (h n) (h' n))
  simp only [Series.major, Pi.add_apply, ← add_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)) (by positivity)

theorem summable_major {R K : ℝ} (hR : 0 ≤ R)
    (h : ∀ n, Q.major R n ≤ K * (1/2 : ℝ)^n) : Summable (Q.major R) :=
  ((hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num)).mul_left K).summable.of_nonneg_of_le
      (fun n => by unfold Series.major; positivity) h

theorem sum_add [CompleteSpace X] {R : ℝ} {x : X}
    (h : Summable (Q.major R)) (h' : Summable (Q'.major R)) (hx : ‖x‖ ≤ R) :
    (Q + Q').sum x = Q.sum x + Q'.sum x :=
  (Q.summable h hx).tsum_add (Q'.summable h' hx)

variable (S : X →L[ℂ] X →L[ℂ] X) (P : ℕ → X)

/-- The internal nonlinear kernel Q, the shear S and the exterior field.
The bare horizontal derivative and the exterior linear term are separate. -/
def assemble : Series X := Q + shear S + series B (normalized P)

def budget (m : ℕ) (K A : ℝ) := K + 2*‖S‖ + 2*(prefactor m A*(8/3))*‖B‖^2

theorem assemble_bound {m : ℕ} {K A R : ℝ} (hR : 0 ≤ R)
    (hQ : ∀ n, Q.major R n ≤ K * (1/2 : ℝ)^n)
    (hA : 0 ≤ A) (hP : ∀ q : ℕ, ‖P q‖ ≤ A * (q+m).factorial * (4/3 : ℝ)^q)
    (hs : ‖B‖ * (8/3) * R ≤ 1/4) (n : ℕ) :
    (assemble B Q S P).major R n ≤ budget B S m K A * (1/2 : ℝ)^n :=
  major_add _ _ hR (major_add _ _ hR hQ (shear_bound S R))
    (cauchy_bound B hA hP hR hs) n

theorem assemble_sum [CompleteSpace X] {m : ℕ} {K A R : ℝ}
    (hQ : ∀ n, Q.major R n ≤ K * (1/2 : ℝ)^n)
    (hA : 0 ≤ A) (hP : ∀ q : ℕ, ‖P q‖ ≤ A * (q+m).factorial * (4/3 : ℝ)^q)
    (hs : ‖B‖ * (8/3) * R ≤ 1/4) {f : X} (hf : ‖f‖ ≤ R) :
    (assemble B Q S P).sum f = Q.sum f + S f f + (series B (normalized P)).sum f := by
  have hR := (norm_nonneg _).trans hf
  rw [assemble,sum_add _ _ (summable_major _ hR (major_add _ _ hR hQ (shear_bound S R)))
    (summable_major _ hR (cauchy_bound B hA hP hR hs)) hf,
    sum_add _ _ (summable_major _ hR hQ) (summable_major _ hR (shear_bound S R)) hf,shear_sum]

end Taylor

section ProductPowers

variable (D : Set ℝ) [CompactSpace D] (m : ℕ)

def jetProduct (p : Scales) := profiles (p := p) D m 1

theorem jet_eq (f g : p.Fourier D m) (t : p.I) (x : ℝ) :
    synthesis 0 ((jetProduct D m p).op f g) t x =
      prodCLM D m (synthesis 0 f t x) (synthesis 0 g t x) := by
  rw [Product.op_apply]
  change ((1 : ℂ) • prodCLM D m) _ _ = _
  rw [one_smul]

theorem seeded_coord (a f : p.Fourier D m) (n : ℕ) (t : p.I) (x : ℝ) :
    coord D m 0 (synthesis 0 (seeded (jetProduct D m p).op a n (fun _ => f)) t x) =
      coord D m 0 (synthesis 0 a t x) * coord D m 0 (synthesis 0 f t x) ^ n := by
  induction n with
  | zero => rw [seeded_zero,pow_zero,mul_one]
  | succ n ih => rw [seeded_succ,jet_eq,coord_zero_prod,ih,pow_succ,mul_assoc]

/-- The Banach-space sum represents the actual pointwise series at each
time and horizontal position, with values in continuous vertical profiles. -/
theorem sum_coord (a : ℕ → p.Fourier D m) (f : p.Fourier D m) {R : ℝ}
    (h : Summable ((series (jetProduct D m p).op a).major R)) (hf : ‖f‖ ≤ R)
    (t : p.I) (x : ℝ) :
    HasSum (fun n : ℕ => coord D m 0 (synthesis 0 (a (n+2)) t x) *
      coord D m 0 (synthesis 0 f t x)^(n+2))
      (coord D m 0 (synthesis 0 ((series (jetProduct D m p).op a).sum f) t x)) := by
  let T := (coord D m 0).comp (Product.evalSpace (Jet D m) t x)
  have hs := (series (jetProduct D m p).op a).summable h hf
  have ht := (hs.mapL T).hasSum
  rw [← T.map_tsum hs] at ht
  exact (funext (fun n => seeded_coord D m (a (n+2)) f (n+2) t x)) ▸ ht

/-- Include the degree-one term and restore the factorial coefficients.
This uses the same P as the norm bound, not new physical Taylor data. -/
theorem exterior_sum (P : ℕ → p.Fourier D m) (f : p.Fourier D m) {R : ℝ}
    (h : Summable ((series (jetProduct D m p).op (normalized P)).major R))
    (hf : ‖f‖ ≤ R) (t : p.I) (x : ℝ) :
    HasSum (fun q : ℕ => (((q+1).factorial : ℂ)⁻¹ • coord D m 0 (synthesis 0 (P q) t x)) *
      coord D m 0 (synthesis 0 f t x)^(q+1))
      (coord D m 0 (synthesis 0 ((jetProduct D m p).op (P 0) f +
        (series (jetProduct D m p).op (normalized P)).sum f) t x)) := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.sum_range_one,Product.synthesis_add,map_add,jet_eq,coord_zero_prod,
    zero_add,Nat.factorial_one,Nat.cast_one,inv_one,one_smul,pow_one,add_sub_cancel_left]
  have hh := sum_coord D m (normalized P) f h hf t x
  simpa only [normalized,Product.synthesis_smul,map_smul] using hh

set_option maxHeartbeats 600000 in
/-- Pointwise identity for the whole nonlinear flux after taking away
the given internal kernel and the quadratic shear. -/
theorem assemble_profile (Q : Series (p.Fourier D m)) (c : C(p.I,ℂ))
    (P : ℕ → p.Fourier D m) {K A R : ℝ}
    (hQ : ∀ n, Q.major R n ≤ K * (1/2 : ℝ)^n)
    (hA : 0 ≤ A) (hP : ∀ q : ℕ, ‖P q‖ ≤ A * (q+m).factorial * (4/3 : ℝ)^q)
    (hC : (jetProduct D m p).C * (8/3) * R ≤ 1/4)
    {f : p.Fourier D m} (hf : ‖f‖ ≤ R) (t : p.I) (x : ℝ) :
    let Z := fun g : p.Fourier D m => coord D m 0 (synthesis 0 g t x)
    let B := (jetProduct D m p).op
    let S := (profiles D m c).op
    HasSum (fun q : ℕ => (((q+1).factorial : ℂ)⁻¹ • Z (P q)) * Z f^(q+1))
      (Z (B (P 0) f + (assemble B Q S P).sum f) - (Z (Q.sum f) + c t • (Z f ^ 2))) := by
  have hR := (norm_nonneg _).trans hf
  have hs := (jetProduct D m p).small hR hC
  have he := exterior_sum D m P f
    (summable_major _ hR (cauchy_bound _ hA hP hR hs)) hf t x
  have hS : coord D m 0 (synthesis 0 ((profiles D m c).op f f) t x) =
      c t • (coord D m 0 (synthesis 0 f t x) ^ 2) := by
    rw [Product.op_apply]
    simp only [profiles,smul_apply,map_smul,coord_zero_prod,pow_two]
  dsimp only
  rw [assemble_sum _ _ _ _ hQ hA hP hs hf, add_left_comm,
    Product.synthesis_add,map_add,Product.synthesis_add _ ((profiles D m c).op f f),
    map_add,hS,add_sub_cancel_left]
  exact he

end ProductPowers

section Solver

open SlowLinear

variable {α C r : ℝ} [CompleteSpace E]

omit [CompleteSpace E] in
/-- Combine the differentiated linear symbol with the bounded product,
the shear, and the Cauchy-controlled exterior coefficients. The only
multilinear estimate left as input here is for the internal kernel Q. -/
theorem small (a : LinearPart p E α C)
    (B S : p.Space E →L[ℂ] p.Space E →L[ℂ] p.Space E)
    (Q : Series (p.Space E)) (P : ℕ → p.Space E) (g : p.Space E)
    {m : ℕ} {K A R : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hR : 0 ≤ R)
    (hQ : ∀ n, Q.major R n ≤ K * (1/2 : ℝ)^n)
    (hA : 0 ≤ A) (hP : ∀ q : ℕ, ‖P q‖ ≤ A * (q+m).factorial * (4/3 : ℝ)^q)
    (hs : ‖B‖ * (8/3) * R ≤ 1/4)
    (hg : p.T * ‖g‖ ≤ R / 4)
    (hl : p.T * (2*C*r^α) ≤ 1/4)
    (hh : p.T * (p.L / p.c) * ((2*C*r^(α-1) + ‖B‖ * (A * m.factorial)) +
      2 * budget B S m K A * R) ≤ 1/4) :
    (a.flux hr hr₁ ((B (P 0)).restrictScalars ℝ) (assemble B Q S P) g).Small R := by
  refine a.small hr hr₁ _ _ _ hR (assemble_bound B Q S P hR hQ hA hP hs) hg hl ?_
  have h₀ : ‖P 0‖ ≤ A * m.factorial := by simpa using hP 0
  have hc : 0 ≤ p.T * (p.L / p.c) :=
    mul_nonneg p.time_pos.le (div_nonneg p.L_pos.le p.c_pos.le)
  rw [ContinuousLinearMap.norm_restrictScalars]
  exact (mul_le_mul_of_nonneg_left (add_le_add_left
    (add_le_add_right ((B.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left h₀ (norm_nonneg _))) _) _) hc).trans hh

/-- Specializing B to jetProduct and S to profiles (−b*/2) needs
only the multiplier bounds in the original vertical space. -/
theorem small_products (a : LinearPart p E α C) (B S : Product p E E E)
    (Q : Series (p.Space E)) (P : ℕ → p.Space E) (g : p.Space E)
    {m : ℕ} {K A R : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hR : 0 ≤ R)
    (hQ : ∀ n, Q.major R n ≤ K * (1/2 : ℝ)^n)
    (hA : 0 ≤ A) (hP : ∀ q : ℕ, ‖P q‖ ≤ A * (q+m).factorial * (4/3 : ℝ)^q)
    (hs : B.C * (8/3) * R ≤ 1/4)
    (hg : p.T * ‖g‖ ≤ R / 4)
    (hl : p.T * (2*C*r^α) ≤ 1/4)
    (hh : p.T * (p.L / p.c) * ((2*C*r^(α-1) + B.C * (A * m.factorial)) +
      2 * (K + 2*S.C + 2*(prefactor m A*(8/3))*B.C^2) * R) ≤ 1/4) :
    (a.flux hr hr₁ ((B.op (P 0)).restrictScalars ℝ) (assemble B.op Q S.op P) g).Small R := by
  refine small a B.op S.op Q P g hr hr₁ hR hQ hA hP (B.small hR hs) hg hl (le_trans ?_ hh)
  have hc : 0 ≤ p.T * (p.L / p.c) :=
    mul_nonneg p.time_pos.le (div_nonneg p.L_pos.le p.c_pos.le)
  have hp : 0 ≤ prefactor m A := by unfold prefactor; positivity
  exact mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right B.norm_op_bound (by positivity)))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left S.norm_op_bound (by norm_num)))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg B.op) B.norm_op_bound 2)
        (by positivity))) (by norm_num)) hR)) hc

theorem solve_products (a : LinearPart p E α C) (B S : Product p E E E)
    (Q : Series (p.Space E)) (P : ℕ → p.Space E) (g : p.Space E)
    {m : ℕ} {K A R : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hR : 0 ≤ R)
    (hQ : ∀ n, Q.major R n ≤ K * (1/2 : ℝ)^n)
    (hA : 0 ≤ A) (hP : ∀ q : ℕ, ‖P q‖ ≤ A * (q+m).factorial * (4/3 : ℝ)^q)
    (hs : B.C * (8/3) * R ≤ 1/4)
    (hg : p.T * ‖g‖ ≤ R / 4)
    (hl : p.T * (2*C*r^α) ≤ 1/4)
    (hh : p.T * (p.L / p.c) * ((2*C*r^(α-1) + B.C * (A * m.factorial)) +
      2 * (K + 2*S.C + 2*(prefactor m A*(8/3))*B.C^2) * R) ≤ 1/4) :
    ∃! f : p.Space E, ‖f‖ ≤ R ∧
      a.Equation ((B.op (P 0)).restrictScalars ℝ) (assemble B.op Q S.op P) g f := by
  exact a.solve hr hr₁ _ _ _ (small_products a B S Q P g hr hr₁ hR hQ hA hP hs hg hl hh)

end Solver

section Mixed

open Mixed StarProduct
open scoped ENNReal

variable (D : Set ℝ) [CompactSpace D] (m : ℕ)

def slice (a : p.Fourier D m) (t : p.I) :=
  ofDensity (fun k => coord D m 0 (Symbol.raw a k t))

@[simp] theorem slice_integer (a : p.Fourier D m) (t : p.I) (n : ℤ) :
    slice D m a t n = 0 := ofDensity_int _ n

theorem integrable_slice (a : p.Fourier D m) (t : p.I) :
    Integrable (slice D m a t) mixed :=
  integrable_ofDensity_iff.mpr ((coord D m 0).integrable_comp (raw_integrable a t))

theorem slice_synth (a : p.Fourier D m) (t : p.I) (x : ℝ) :
    synth mixed (slice D m a t) x = coord D m 0 (synthesis 0 a t x) := by
  have hi := Push.integrable_phase (S := fun k => k) (integrable_slice D m a t) measurable_id x
  have hs : synthesis 0 a t x = synth volume (fun k => Symbol.raw a k t) x := by
    simp only [synthesis,synth,wave,factor,pow_zero,mul_one,p.clamp_eq]
  rw [hs,← synth_map _ (raw_integrable _ _) _,synth,integral_mixed hi]
  simp only [slice_integer,smul_zero,tsum_zero,add_zero,synth]
  apply integral_congr_ae
  have he : slice D m a t =ᵐ[volume] fun k => coord D m 0 (Symbol.raw a k t) :=
    assemble_ae _ _
  filter_upwards [he] with k hk
  rw [hk]

/-- Compatibility with the coefficient returned by CompositionSeries.product.
Only the common zeroth-jet product identity and integrability are needed. -/
theorem mixed_product (a f : p.Fourier D m) (t : p.I)
    {H : ℝ → C(D,ℂ)} (hi : Integrable H mixed)
    (hh : ∀ x, synth mixed H x = synth mixed (slice D m a t) x * synth mixed (slice D m f t) x) :
    slice D m ((jetProduct D m p).op a f) t =ᵐ[mixed] H := by
  refine synth_injective_ae (integrable_slice D m _ _) hi (funext fun x => ?_)
  rw [hh,slice_synth,slice_synth,slice_synth,jet_eq,coord_zero_prod]

theorem mixed_bound (a f : p.Fourier D m) (t : p.I) {u v : ℝ → ℝ≥0∞}
    (hu : ∀ᵐ k ∂mixed, ‖slice D m a t k‖ₑ ≤ u k)
    (hv : ∀ᵐ k ∂mixed, ‖slice D m f t k‖ₑ ≤ v k) :
    ∀ᵐ k ∂mixed, ‖slice D m ((jetProduct D m p).op a f) t k‖ₑ ≤ Wiener.star mixed u v k := by
  obtain ⟨H,hH,he,hb⟩ := CompositionSeries.product Wiener.mixed_conv_ac
    (integrable_slice D m a t) (integrable_slice D m f t) hu hv
  filter_upwards [mixed_product D m a f t hH he,hb] with k hk hb'
  rw [hk]
  exact hb'

/-- Integer atoms are absent from the slow products, even when the comparison
power of degree zero has a unit mass. -/
theorem mixed_power (a f : p.Fourier D m) (n : ℕ) (t : p.I) {u v : ℝ → ℝ≥0∞}
    (hu : ∀ᵐ k ∂mixed, ‖slice D m a t k‖ₑ ≤ u k)
    (hv : ∀ᵐ k ∂mixed, ‖slice D m f t k‖ₑ ≤ v k) :
    ∀ᵐ k ∂mixed, ‖slice D m (seeded (jetProduct D m p).op a n (fun _ => f)) t k‖ₑ ≤
      Wiener.star mixed u (Wiener.starPow mixed v n) k := by
  obtain ⟨F,hF,hx,hv'⟩ := CompositionSeries.power Wiener.mixed_conv_ac mixed_zero
    (integrable_slice D m f t) hv n
  obtain ⟨H,hH,he,hb⟩ := CompositionSeries.product Wiener.mixed_conv_ac
    (integrable_slice D m a t) hF hu hv'
  have hh : slice D m (seeded (jetProduct D m p).op a n (fun _ => f)) t =ᵐ[mixed] H := by
    refine synth_injective_ae (integrable_slice D m _ _) hH (funext fun x => ?_)
    rw [he,hx,slice_synth,slice_synth,slice_synth,seeded_coord]
  filter_upwards [hh,hb] with k hk hb'
  rw [hk]
  exact hb'

end Mixed

end Gsqg.SlowProduct

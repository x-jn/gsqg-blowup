module

public import Gsqg.TimeChange
public import Gsqg.StripLinearSplit
public import Gsqg.StripWaveTail
public import Gsqg.WaveVarying
public import Gsqg.CompositionFirst
public import Gsqg.SlowProduct

@[expose] public section

/-!
# The shear terms of Lemma 5.8

The Fourier coefficient is a continuous time path with both weights already
applied. Its norm takes the time supremum before the mixed frequency integral.
The two time intervals may share their endpoint.
-/

noncomputable section
open Set Filter MeasureTheory
namespace Gsqg.SourceShear
open VerticalJet Mixed StripLinearLow EvolutionFrozen
open scoped Gsqg.GraphFront

variable {I : Type*} [TopologicalSpace I] [CompactSpace I]
  {E : Set ℝ} [CompactSpace E]

abbrev Curve (I : Type*) (E : Set ℝ) [TopologicalSpace I] [CompactSpace E] :=
  C(I, Jet E 1)
abbrev Signal (I : Type*) (E : Set ℝ) [CompactSpace E] := I → ℝ → Jet E 1

def W (r k : ℝ) := (1 + |k|) * Real.exp (r * |k|)

theorem W_pos (r k : ℝ) : 0 < W r k := by unfold W; positivity

theorem W_ge {r : ℝ} (hr : 0 ≤ r) (k : ℝ) : 1 ≤ W r k :=
  one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (abs_nonneg _))
    (Real.one_le_exp (by positivity))

theorem W_add {r : ℝ} (hr : 0 ≤ r) (x y : ℝ) : W r (x+y) ≤ W r x * W r y := by
  unfold W
  rw [mul_mul_mul_comm (1+|x|), ← Real.exp_add, ← mul_add]
  exact mul_le_mul (by nlinarith [abs_add_le x y,mul_nonneg (abs_nonneg x) (abs_nonneg y)])
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_add_le x y) hr)) (by positivity)
    (by positivity)

def osc (r x k : ℝ) : ℂ := Complex.exp (↑(k*x) * Complex.I) * ((W r k)⁻¹ : ℝ)

theorem osc_meas (r x : ℝ) : Measurable (osc r x) := by unfold osc W; fun_prop

theorem osc_bound {r : ℝ} (hr : 0 ≤ r) (x k : ℝ) : ‖osc r x k‖ ≤ 1 := by
  rw [osc,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (W_pos _ _).le)]
  exact inv_le_one_of_one_le₀ (W_ge hr k)

def inv (r : I → ℝ) (q : ℝ → Curve I E) (t : I) (x : ℝ) : Jet E 1 :=
  ∫ k, osc (r t) x k • q k t ∂mixed

def Size (r w : I → ℝ) (f : Signal I E) (M : ℝ) : Prop :=
  ∃ q : ℝ → Curve I E, Integrable q mixed ∧ (∫ k, ‖q k‖ ∂mixed) ≤ M ∧
    ∀ t x, f t x = w t • inv r q t x

variable {r w z : I → ℝ} {f g : Signal I E} {M N : ℝ}

theorem eval_int {X : Type*} [NormedAddCommGroup X]
    {q : ℝ → C(I,X)} (hq : Integrable q mixed) (t : I) :
    Integrable (fun k => q k t) mixed :=
  hq.norm.mono' ((show Continuous (fun p : C(I,X) => p t) by fun_prop).comp_aestronglyMeasurable hq.1)
    (ae_of_all _ fun k => (q k).norm_coe_le_norm t)

theorem osc_int {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {q : ℝ → C(I,X)} (hq : Integrable q mixed)
    (hr : ∀ t, 0 ≤ r t) (t : I) (x : ℝ) :
    Integrable (fun k => osc (r t) x k • q k t) mixed :=
  (eval_int hq t).bdd_smul (φ := osc (r t) x) 1
    (osc_meas _ _).aestronglyMeasurable (ae_of_all _ (osc_bound (hr t) x))

theorem Size.mono (h : Size r w f M) (hm : M ≤ N) : Size r w f N := by
  obtain ⟨q,hq,hb,he⟩ := h
  exact ⟨q,hq,hb.trans hm,he⟩

theorem Size.add (h : Size r w f M) (k : Size r w g N) (hr : ∀ t, 0 ≤ r t) :
    Size r w (f+g) (M+N) := by
  obtain ⟨q,hq,hb,he⟩ := h
  obtain ⟨p,hp,hc,hd⟩ := k
  refine ⟨q+p,hq.add hp,?_,?_⟩
  · refine (integral_mono (hq.add hp).norm (hq.norm.add hp.norm) (fun a =>
      norm_add_le (q a) (p a))).trans ?_
    simp only [Pi.add_apply, integral_add hq.norm hp.norm]
    exact add_le_add hb hc
  intro t x
  simp only [Pi.add_apply,he,hd,inv,add_apply,smul_add,
    integral_add (osc_int hq hr t x) (osc_int hp hr t x)]

def dilate (a : C(I,ℝ)) (q : Curve I E) : Curve I E :=
  ⟨fun t => a t • q t, by fun_prop⟩

theorem Size.reweight (h : Size r w f M) {a : I → ℝ} (ha : Continuous a)
    (hw : Continuous w) (hz : Continuous z) (hz' : ∀ t, 0 < z t)
    (hN : 0 ≤ N) (hc : ∀ t, |a t * w t| ≤ N * z t) :
    Size r z (fun t x => a t • f t x) (N*M) := by
  obtain ⟨q,hq,hb,he⟩ := h
  let b : C(I,ℝ) := ⟨fun t => a t * w t / z t,(ha.mul hw).div hz (fun t => (hz' t).ne')⟩
  have hbc : Continuous (dilate (E := E) b) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (b.continuous.comp continuous_snd).smul (continuous_fst.eval continuous_snd)
  have hbd (k : ℝ) : ‖dilate b (q k)‖ ≤ N * ‖q k‖ := by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
    simp only [dilate,b,ContinuousMap.coe_mk,norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos (hz' t)]
    exact mul_le_mul ((div_le_iff₀ (hz' t)).mpr (hc t)) ((q k).norm_coe_le_norm t)
      (norm_nonneg _) hN
  have hi := (hq.norm.const_mul N).mono' (hbc.comp_aestronglyMeasurable hq.1)
    (ae_of_all mixed hbd)
  refine ⟨_,hi,(integral_mono hi.norm (hq.norm.const_mul N) hbd).trans ?_,?_⟩
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hb hN
  intro t x
  simp only [he,inv,dilate,b,ContinuousMap.coe_mk,smul_comm (_ : ℂ) (_ : ℝ),
    integral_smul,← mul_smul,mul_div_cancel₀ _ (hz' t).ne']

theorem Size.weaken (h : Size r w f M) (hw : Continuous w) (hp : ∀ t, 0 ≤ w t)
    (hz : Continuous z) (hz' : ∀ t, 0 < z t)
    (hN : 0 ≤ N) (hc : ∀ t, w t ≤ N * z t) : Size r z f (N*M) := by
  simpa only [one_smul] using h.reweight (a := fun _ => 1) continuous_const hw hz hz' hN
    (fun t => by simpa only [one_mul,abs_of_nonneg (hp t)] using hc t)

def times (f g : Signal I E) : Signal I E :=
  fun t x => prodCLM E 1 (f t x) (g t x)

theorem prod_one (a b : Jet E 1) : ‖prodCLM E 1 a b‖ ≤ ‖a‖ * ‖b‖ := by
  rw [norm_eq_sum, Fin.sum_univ_two,norm_eq_sum E 1 a,Fin.sum_univ_two,
    norm_eq_sum E 1 b, Fin.sum_univ_two, coord_zero_prod,CompositionFirst.coord_one]
  refine (add_le_add (norm_mul_le _ _) ((norm_add_le _ _).trans
    (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)))).trans ?_
  rw [add_mul,mul_add,mul_add]
  linarith only [mul_nonneg (norm_nonneg (coord E 1 1 a)) (norm_nonneg (coord E 1 1 b))]

variable (ρ : C(I,ℝ))

def fiber (k l : ℝ) (a b : Curve I E) : Curve I E :=
  ⟨fun t => W (ρ t) (k+l) • prodCLM E 1
    ((W (ρ t) k)⁻¹ • a t) ((W (ρ t) l)⁻¹ • b t), by
      have hc (x : ℝ) : Continuous fun t => W (ρ t) x := by unfold W; fun_prop
      have hd (x : ℝ) := (hc x).inv₀ (fun t => (W_pos _ _).ne')
      exact (hc _).smul (((prodCLM E 1).continuous.comp ((hd k).smul a.continuous)).clm_apply
        ((hd l).smul b.continuous))⟩

omit [CompactSpace I] in
theorem fiber_apply (k l : ℝ) (a b : Curve I E) (t : I) :
    fiber ρ k l a b t = W (ρ t) (k+l) • prodCLM E 1
      ((W (ρ t) k)⁻¹ • a t) ((W (ρ t) l)⁻¹ • b t) := rfl

theorem fiber_bound (hr : ∀ t, 0 ≤ ρ t) (k l : ℝ) (a b : Curve I E) :
    ‖fiber ρ k l a b‖ ≤ ‖a‖ * ‖b‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
  simp only [fiber_apply,norm_smul,Real.norm_of_nonneg (W_pos _ _).le]
  refine (mul_le_mul (W_add (hr t) k l) (prod_one (E:=E) _ _) (norm_nonneg _) (by unfold W; positivity)).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (W_pos _ _).le),
    Real.norm_of_nonneg (inv_nonneg.mpr (W_pos _ _).le)]
  refine le_trans ?_ (mul_le_mul (a.norm_coe_le_norm t) (b.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg _))
  have hk := (W_pos (ρ t) k).ne'
  have hl := (W_pos (ρ t) l).ne'
  exact le_of_eq (by rw [mul_mul_mul_comm,mul_inv_cancel_left₀ hk,mul_inv_cancel_left₀ hl])

set_option maxHeartbeats 600000 in
theorem fiber_cont :
    Continuous (fun z : (ℝ × ℝ) × Curve I E × Curve I E =>
      fiber ρ z.1.1 z.1.2 z.2.1 z.2.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hc (x : ((ℝ × ℝ) × Curve I E × Curve I E) × I → ℝ) (hx : Continuous x) :
      Continuous fun z => W (ρ z.2) (x z) := by unfold W; fun_prop
  have h₁ := hc _ continuous_fst.fst.fst
  have h₂ := hc _ continuous_fst.fst.snd
  have a := (h₁.inv₀ (fun z => (W_pos _ _).ne')).smul (continuous_fst.snd.fst.eval continuous_snd)
  have b := (h₂.inv₀ (fun z => (W_pos _ _).ne')).smul (continuous_fst.snd.snd.eval continuous_snd)
  exact (hc _ (continuous_fst.fst.fst.add continuous_fst.fst.snd)).smul
    (((prodCLM E 1).continuous.comp a).clm_apply b)

omit [CompactSpace I] in
theorem fiber_test (t : I) (k l x : ℝ) (a b : Curve I E) :
    osc (ρ t) x (k+l) • fiber ρ k l a b t =
    prodCLM E 1 (osc (ρ t) x k • a t) (osc (ρ t) x l • b t) := by
  simp only [osc,fiber_apply,mul_smul,Complex.coe_smul,
    inv_smul_smul₀ (W_pos _ _).ne',add_mul,Complex.ofReal_add,Complex.exp_add,map_smul,
    smul_apply]
  rw [smul_comm]

theorem mixed_push {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {A : ℝ × ℝ → C(I,X)} (ha : Integrable A (mixed.prod mixed)) (hr : ∀ t, 0 ≤ ρ t) :
    ∃ H : ℝ → C(I,X), Integrable H mixed ∧
      (∫ k, ‖H k‖ ∂mixed) ≤ (∫ u, ‖A u‖ ∂mixed.prod mixed) ∧
      ∀ t x, (∫ k, osc (ρ t) x k • H k t ∂mixed) =
        (∫ u : ℝ × ℝ, osc (ρ t) x (u.1+u.2) • A u t ∂mixed.prod mixed) := by
  obtain ⟨H,hH,ht,hP⟩ := Push.push (μ := mixed.prod mixed) (ν := mixed)
    (S := fun u : ℝ × ℝ => u.1+u.2) measurable_add Wiener.mixed_conv_ac ha
  refine ⟨H,hH,?_,?_⟩
  · simpa only [preimage_univ,setIntegral_univ,coe_normSeminorm] using
      hP (normSeminorm ℝ _) continuous_norm univ MeasurableSet.univ
  intro t x
  have hb := osc_bound (hr t) x
  have hm := osc_meas (ρ t) x
  exact (SlowProduct.Product.eval_integral hH hm hb t).symm.trans
    ((congrArg (fun a : C(I,X) => a t) (ht _ hm hb).symm).trans
      (SlowProduct.Product.eval_integral ha (hm.comp measurable_add)
        (fun u => hb (u.1+u.2)) t))

theorem fiber_product {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X]
    (B : X →L[ℂ] X →L[ℂ] X) (U : ℝ → ℝ → C(I,X) → C(I,X) → C(I,X))
    (hu : Continuous (fun z : (ℝ × ℝ) × C(I,X) × C(I,X) => U z.1.1 z.1.2 z.2.1 z.2.2))
    (hbnd : ∀ k l a b, ‖U k l a b‖ ≤ ‖a‖ * ‖b‖)
    (htest : ∀ t k l x a b, osc (ρ t) x (k+l) • U k l a b t =
      B (osc (ρ t) x k • a t) (osc (ρ t) x l • b t))
    {q p : ℝ → C(I,X)} (hq : Integrable q mixed) (hp : Integrable p mixed)
    (hb : (∫ k, ‖q k‖ ∂mixed) ≤ M) (hc : (∫ k, ‖p k‖ ∂mixed) ≤ N)
    (hr : ∀ t, 0 ≤ ρ t) :
    ∃ H : ℝ → C(I,X), Integrable H mixed ∧ (∫ k, ‖H k‖ ∂mixed) ≤ M*N ∧
      ∀ t x, (∫ k, osc (ρ t) x k • H k t ∂mixed) =
        B (∫ k, osc (ρ t) x k • q k t ∂mixed) (∫ k, osc (ρ t) x k • p k t ∂mixed) := by
  let A := fun u : ℝ × ℝ => U u.1 u.2 (q u.1) (p u.2)
  have hm : AEStronglyMeasurable (fun u : ℝ × ℝ => (u,q u.1,p u.2)) (mixed.prod mixed) :=
    continuous_id.aestronglyMeasurable.prodMk (hq.1.comp_fst.prodMk hp.1.comp_snd)
  have ha : Integrable A (mixed.prod mixed) :=
    (hq.norm.mul_prod hp.norm).mono' (hu.comp_aestronglyMeasurable hm)
      (ae_of_all _ fun u => hbnd u.1 u.2 (q u.1) (p u.2))
  have hA : (∫ u, ‖A u‖ ∂mixed.prod mixed) ≤ M*N := by
    refine (integral_mono ha.norm (hq.norm.mul_prod hp.norm)
      (fun u => hbnd u.1 u.2 (q u.1) (p u.2))).trans ?_
    change (∫ u : ℝ × ℝ, ‖q u.1‖ * ‖p u.2‖ ∂mixed.prod mixed) ≤ M*N
    rw [integral_prod_mul (fun u => ‖q u‖) (fun u => ‖p u‖)]
    exact mul_le_mul hb hc (integral_nonneg fun _ => norm_nonneg _)
      ((integral_nonneg fun _ => norm_nonneg _).trans hb)
  obtain ⟨H,hH,hH',ht⟩ := mixed_push ρ ha hr
  refine ⟨H,hH,hH'.trans hA,?_⟩
  intro t x
  refine (ht t x).trans (Eq.trans ?_ (integral_prod_bilin B
    (osc_int hq hr t x) (osc_int hp hr t x)))
  exact integral_congr_ae (ae_of_all _ fun u => htest t u.1 u.2 x (q u.1) (p u.2))

set_option maxHeartbeats 800000 in
theorem Size.product (h : Size ρ w f M) (k : Size ρ z g N) (hr : ∀ t, 0 ≤ ρ t) :
    Size ρ (w*z) (times f g) (M*N) := by
  obtain ⟨q,hq,hb,he⟩ := h
  obtain ⟨p,hp,hc,hd⟩ := k
  obtain ⟨H,hH,hH',ht⟩ := fiber_product ρ (prodCLM E 1) (fiber ρ) (fiber_cont ρ)
    (fiber_bound ρ hr) (fiber_test ρ) hq hp hb hc hr
  refine ⟨H,hH,hH',?_⟩
  intro t x
  have eq : inv ρ H t x = prodCLM E 1 (inv ρ q t x) (inv ρ p t x) := ht t x
  simp only [times,he,hd,eq,Pi.mul_apply,mul_smul,← Complex.coe_smul,map_smul,smul_apply]
  exact smul_comm _ _ _

theorem Size.mul (h : Size r w f M) (k : Size r z g N) (hc : Continuous r)
    (hr : ∀ t, 0 ≤ r t) : Size r (w*z) (times f g) (M*N) :=
  Size.product ⟨r,hc⟩ h k hr

theorem Size.const (a : Jet E 1) :
    Size r 1 (fun _ _ => a) ‖a‖ := by
  let A : Curve I E := ContinuousMap.const I a
  refine ⟨spike A,integrable_spike mixed_zero _,?_,?_⟩
  · have hn : (fun k => ‖spike A k‖) = spike ‖A‖ := by
      funext k
      by_cases h : k = 0
      · simp [h]
      simp [spike_ne _ h]
    rw [hn,integral_spike mixed_zero]
    exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun _ => le_rfl
  intro t x
  rw [Pi.one_apply,one_smul,inv]
  refine Eq.trans (integral_spike mixed_zero a).symm ?_
  apply integral_congr_ae
  refine ae_of_all _ fun k => ?_
  by_cases h : k = 0
  · simp [h,osc,W,A]
  simp [spike_ne _ h]

theorem unweight_int {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {q : ℝ → C(I,X)} (hq : Integrable q mixed) (t : I) (d : ℝ) (hr : ∀ t, 0 ≤ r t) :
    Integrable (fun k => d • ((W (r t) k)⁻¹ • q k t)) mixed := by
  have hm : AEStronglyMeasurable (fun k => (W (r t) k)⁻¹) mixed := by
    apply Measurable.aestronglyMeasurable
    unfold W
    fun_prop
  exact ((eval_int hq t).bdd_smul 1 hm (ae_of_all _ fun k => by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (W_pos _ _).le)]
    exact inv_le_one_of_one_le₀ (W_ge (hr t) k))).smul d

set_option maxHeartbeats 800000 in
/-- Convert the normalized coefficients to the common time-supremum
bound on the mixed Fourier transform. The zero atom can be suppressed
after taking the products. -/
theorem Size.major (h : Size r w f M) (hr : ∀ t, 0 ≤ r t) (hw : ∀ t, 0 ≤ w t) :
    ∃ (F : I → ℝ → Jet E 1) (G : ℝ → ℝ), Integrable G mixed ∧
      (∫ k, G k ∂mixed) ≤ M ∧ (∀ k, 0 ≤ G k) ∧
      (∀ t, Integrable (F t) mixed ∧ StarProduct.synth mixed (F t) = f t) ∧
      (∀ k t, W (r t) k * ‖F t k‖ ≤ w t * G k) ∧
      (∀ k t, W (r t) k * ‖nonzero (F t) k‖ ≤ w t * G k) := by
  obtain ⟨q,hq,hb,he⟩ := h
  let F : I → ℝ → Jet E 1 := fun t k => w t • ((W (r t) k)⁻¹ • q k t)
  have bnd (k t) : W (r t) k * ‖F t k‖ ≤ w t * ‖q k‖ := by
    have hp := W_pos (r t) k
    simp only [F,norm_smul,Real.norm_of_nonneg (hw t),Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
    rw [mul_left_comm,mul_inv_cancel_left₀ hp.ne']
    exact mul_le_mul_of_nonneg_left ((q k).norm_coe_le_norm t) (hw t)
  refine ⟨F,_,hq.norm,hb,fun k => norm_nonneg _,?_,bnd,?_⟩
  · intro t
    refine ⟨unweight_int hq t (w t) hr,?_⟩
    funext x
    rw [he,inv,StarProduct.synth,← integral_smul]
    exact integral_congr_ae (ae_of_all _ fun k => by
      simp only [F,osc,mul_smul,Complex.coe_smul,smul_comm (_ : ℂ) (_ : ℝ)])
  intro k t
  by_cases hk : k = 0
  · simp only [hk,nonzero_zero,norm_zero,mul_zero]
    exact mul_nonneg (hw t) (norm_nonneg _)
  rw [nonzero_apply _ hk]
  exact bnd k t

variable {e a b v p u : I → ℝ} {A B Y : ℝ}
variable {slow wave tail z₁ z₂ ζ : Signal I E}

def scale (a : I → ℝ) (f : Signal I E) : Signal I E := fun t x => a t • f t x
def half (f : Signal I E) := scale (fun _ => 1/2) f

theorem Size.half (h : Size r w f M) (hw : Continuous w) (hp : ∀ t, 0 < w t) :
    Size r w (SourceShear.half f) (1/2*M) := by
  refine h.reweight continuous_const hw hw hp (by norm_num) ?_
  intro t
  rw [abs_of_nonneg (mul_nonneg (by norm_num) (hp t).le)]

/-- Here wave is the sum of the fundamental pair and the frozen tail.
The profile y will be GraphFront.axis. -/
def fourth (e : I → ℝ) (y : Jet E 1) (ζ : Signal I E) :=
  scale e (times (fun _ _ => y) ζ)

def fifth (b : I → ℝ) (slow wave z₁ z₂ ζ : Signal I E) :=
  scale (-b) (times (slow + (wave + half (z₁ + z₂))) ζ)

def residual (b : I → ℝ) (y : Jet E 1) (slow wave tail : Signal I E) :=
  scale (-b) (times (fun _ _ => y) tail + times (slow + half wave) wave)

omit [TopologicalSpace I] [CompactSpace I] in
theorem residual_eq (b : I → ℝ) (y : Jet E 1) (slow wave tail : Signal I E)
    (t : I) (x : ℝ) (s : E) :
    coord E 1 0 (residual b y slow wave tail t x) s =
      let l := coord E 1 0 (slow t x) s
      let a := coord E 1 0 (wave t x) s;
      -(b t : ℂ) * coord E 1 0 y s * coord E 1 0 (tail t x) s -
        (b t : ℂ)/2 * ((l+a)^2-l^2) := by
  simp only [residual,scale,times,half,Pi.add_apply,Pi.neg_apply,← Complex.coe_smul,
    map_smul,map_add,coord_zero_prod,smul_apply,add_apply,
    mul_apply,smul_eq_mul,Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_ofNat]
  ring

omit [TopologicalSpace I] [CompactSpace I] in
theorem difference_eq (e b : I → ℝ) (y : Jet E 1) (slow wave z₁ z₂ : Signal I E)
    (t : I) (x : ℝ) (s : E) :
    coord E 1 0 ((fourth e y (z₁-z₂) + fifth b slow wave z₁ z₂ (z₁-z₂)) t x) s =
      let p := coord E 1 0 (slow t x) s + coord E 1 0 (wave t x) s
      let a := coord E 1 0 (z₁ t x) s
      let d := coord E 1 0 (z₂ t x) s;
      (e t : ℂ) * coord E 1 0 y s * (a-d) - (b t : ℂ)/2 * ((p+a)^2-(p+d)^2) := by
  simp only [fourth,fifth,scale,times,half,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,
    ← Complex.coe_smul,map_smul,map_add,map_sub,coord_zero_prod,smul_apply,add_apply,
    sub_apply,mul_apply,smul_eq_mul,Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_ofNat]
  ring

/-- Conditions on the temporal weights allowing the same product estimates
on either of the two windows, including the common endpoint. -/
structure Rates (r e b a w v p u : I → ℝ) (P D R : ℝ) : Prop where
  rad : Continuous r
  rad_pos : ∀ t, 0 ≤ r t
  error : Continuous e
  shear : Continuous b
  back : Continuous a
  back_pos : ∀ t, 0 ≤ a t
  main : Continuous w
  main_pos : ∀ t, 0 < w t
  tail : Continuous v
  tail_pos : ∀ t, 0 ≤ v t
  perturb : Continuous p
  perturb_pos : ∀ t, 0 < p t
  output : Continuous u
  output_pos : ∀ t, 0 < u t
  dominate : ∀ t, w t ≤ p t
  mismatch : ∀ t, |e t * p t| ≤ P * u t
  difference : ∀ t, |b t * ((a t+p t)*p t)| ≤ D * u t
  linear : ∀ t, |b t * v t| ≤ R * u t
  quadratic : ∀ t, |b t * ((a t+w t)*w t)| ≤ R * u t
  pos : 0 ≤ P ∧ 0 ≤ D ∧ 0 ≤ R

theorem Size.split (h : Size r w f M) (hw : Continuous w) (hp : ∀ t, 0 ≤ w t)
    (hz : Continuous z) (hz' : ∀ t, 0 < z t) (hl : ∀ t, w t ≤ z t) :
    Size r z f M := by
  simpa only [one_mul] using h.weaken hw hp hz hz' zero_le_one
    (fun t => by rw [one_mul]; exact hl t)

variable {P D R : ℝ}

theorem Rates.fourth (h : Rates r e b a w v p u P D R)
    (y : Jet E 1) (hd : Size r p ζ N) :
    Size r u (SourceShear.fourth e y ζ) (P*(‖y‖*N)) := by
  have H := (Size.const y).mul hd h.rad h.rad_pos
  rw [one_mul] at H
  exact H.reweight h.error h.perturb h.output h.output_pos h.pos.1 h.mismatch

theorem Rates.fifth (h : Rates r e b a w v p u P D R)
    (hs : Size r a slow A) (hw : Size r w wave M)
    (h₁ : Size r p z₁ B) (h₂ : Size r p z₂ B) (hd : Size r p ζ N) :
    Size r u (SourceShear.fifth b slow wave z₁ z₂ ζ) (D * ((A+(M+B))*N)) := by
  have hz := (h₁.add h₂ h.rad_pos).half h.perturb h.perturb_pos
  rw [show (1:ℝ)/2*(B+B) = B by ring] at hz
  have hl := hw.split h.main (fun t => (h.main_pos t).le) h.perturb h.perturb_pos h.dominate
  have hc := h.back.add h.perturb
  have hp : ∀ t, 0 < (a+p) t := fun t => add_pos_of_nonneg_of_pos (h.back_pos t) (h.perturb_pos t)
  have hgap := hs.split h.back h.back_pos hc hp (fun t => le_add_of_nonneg_right (h.perturb_pos t).le)
  have hsum := (hl.add hz h.rad_pos).split h.perturb (fun t => (h.perturb_pos t).le)
    hc hp (fun t => le_add_of_nonneg_left (h.back_pos t))
  have H := (hgap.add hsum h.rad_pos).mul hd h.rad h.rad_pos
  exact H.reweight h.shear.neg (hc.mul h.perturb) h.output h.output_pos h.pos.2.1
    (fun t => by simpa only [Pi.mul_apply,Pi.add_apply,Pi.neg_apply,neg_mul,abs_neg] using
      h.difference t)

theorem Rates.residual (h : Rates r e b a w v p u P D R)
    (y : Jet E 1) (hs : Size r a slow A) (hw : Size r w wave M) (ht : Size r v tail B) :
    Size r u (SourceShear.residual b y slow wave tail) (R*(‖y‖*B)+R*((A+1/2*M)*M)) := by
  have hl := (Size.const y).mul ht h.rad h.rad_pos
  rw [one_mul] at hl
  have h₁ := hl.reweight h.shear.neg h.tail h.output h.output_pos h.pos.2.2
    (fun t => by simpa only [Pi.neg_apply,neg_mul,abs_neg] using h.linear t)
  have hc := h.back.add h.main
  have hp : ∀ t, 0 < (a+w) t := fun t => add_pos_of_nonneg_of_pos (h.back_pos t) (h.main_pos t)
  have hgap := hs.split h.back h.back_pos hc hp (fun t => le_add_of_nonneg_right (h.main_pos t).le)
  have hsum := (hw.half h.main h.main_pos).split h.main (fun t => (h.main_pos t).le)
    hc hp (fun t => le_add_of_nonneg_left (h.back_pos t))
  have H := (hgap.add hsum h.rad_pos).mul hw h.rad h.rad_pos
  have h₂ := H.reweight h.shear.neg (hc.mul h.main) h.output h.output_pos h.pos.2.2
    (fun t => by simpa only [Pi.mul_apply,Pi.add_apply,Pi.neg_apply,neg_mul,abs_neg] using
      h.quadratic t)
  have Hsum := h₁.add h₂ h.rad_pos
  convert Hsum using 1
  funext t x
  exact smul_add _ _ _

section Early
variable {K ω ε : ℝ}

omit [CompactSpace I] in
theorem early (hr : Continuous r) (hr' : ∀ t, 0 ≤ r t)
    (he : Continuous e) (hb : Continuous b) (hε : 0 < ε) (hK : 1 ≤ K)
    (hk : 2*K^3*ε ≤ 1) (hω : 0 < ω) (hw : ω ≤ ε^3)
    (hd : ∀ t, |e t| ≤ ε^2) (hs : ∀ t, |b t| ≤ K) :
    Rates r e b (fun _ => ε^3) (fun _ => ω) (fun _ => ε*ω) (fun _ => K*ω) (fun _ => ω)
      (K*ε^2) (ε^2) (2*K*ε) := by
  have hkp := zero_lt_one.trans_le hK
  have hu : 1 ≤ K^3 := one_le_pow₀ hK
  have hl : ε ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hu hε.le]
  have hs' : ε^3 ≤ ε := pow_le_of_le_one hε.le hl (by norm_num)
  refine ⟨hr,hr',he,hb,continuous_const,fun _ => by positivity,continuous_const,fun _ => hω,
    continuous_const,fun _ => by positivity,continuous_const,fun _ => by positivity,
    continuous_const,fun _ => hω,fun _ => le_mul_of_one_le_left hω.le hK,?_,?_,?_,?_,
    by exact ⟨by positivity,by positivity,by positivity⟩⟩
  · intro t
    rw [abs_mul,abs_of_pos (mul_pos hkp hω)]
    exact (mul_le_mul_of_nonneg_right (hd t) (by positivity : 0 ≤ K*ω)).trans_eq (by ring)
  · intro t
    have ht : ε^3 + K*ω ≤ 2*K*ε^3 := by
      nlinarith [mul_le_mul_of_nonneg_left hw hkp.le,le_mul_of_one_le_left
        (by positivity : 0 ≤ ε^3) hK]
    calc
      _ = |b t| * ((ε^3+K*ω)*(K*ω)) := by rw [abs_mul,abs_of_pos (by positivity : 0 < (ε^3+K*ω)*(K*ω))]
      _ ≤ K * ((2*K*ε^3)*(K*ω)) :=
        mul_le_mul (hs t) (mul_le_mul_of_nonneg_right ht (by positivity)) (by positivity) hkp.le
      _ = (2*K^3*ε) * (ε^2 * ω) := by ring
      _ ≤ ε^2 * ω := mul_le_of_le_one_left (by positivity) hk
  · intro t
    rw [abs_mul,abs_of_pos (mul_pos hε hω)]
    calc
      _ ≤ K*(ε*ω) := mul_le_mul_of_nonneg_right (hs t) (by positivity)
      _ ≤ 2*K*ε*ω := by nlinarith [show 0 < K*ε*ω by positivity]
  · intro t
    rw [abs_mul,abs_of_pos (by positivity : 0 < (ε^3+ω)*ω)]
    refine (mul_le_mul (hs t) (mul_le_mul_of_nonneg_right
      (by linarith : ε^3+ω ≤ 2*ε) hω.le) (by positivity) hkp.le).trans_eq (by ring)
end Early

section Late
variable {K H L ε δ : ℝ}

omit [CompactSpace I] in
theorem late (hr : Continuous r) (hr' : ∀ t, 0 ≤ r t)
    (he : Continuous e) (hb : Continuous b) (hε : 0 < ε) (hu : ε ≤ 1)
    (hδ : 0 < δ) (hδ' : δ^2 = ε)
    (hL : 1 ≤ L) (hH : 0 ≤ H) (hk : K*δ ≤ 1)
    (hw : Continuous w) (hw' : ∀ t, 0 < w t) (hp : Continuous p)
    (ha : ∀ t, w t ≤ p t) (hp' : ∀ t, p t ≤ K*w t)
    (hsq : ∀ t, p t ^ 2 ≤ 2*L^400*(w t ^ 2 + δ*w t))
    (hd : ∀ t, |e t| ≤ ε^2) (hs : ∀ t, |b t| ≤ H) :
    Rates r e b (fun _ => ε^3) w (fun t => L^2*w t^2) p (fun t => w t^2+δ*w t)
      ε (3*L^400*H) (2*L^2*H) := by
  let u := fun t => w t^2 + δ*w t
  have hwp (t) := (hw' t).trans_le (ha t)
  have hdu (t) : δ*w t ≤ u t := le_add_of_nonneg_left (sq_nonneg _)
  have hdu' (t) : w t ^ 2 ≤ u t := le_add_of_nonneg_right (mul_nonneg hδ.le (hw' t).le)
  have hu' (t) := (mul_pos hδ (hw' t)).trans_le (hdu t)
  have hpl (t) : ε * p t ≤ u t := by
    calc
      _ ≤ ε * (K*w t) := mul_le_mul_of_nonneg_left (hp' t) hε.le
      _ = (K*δ)*(δ*w t) := by rw [← hδ']; ring
      _ ≤ δ*w t := mul_le_of_le_one_left (mul_nonneg hδ.le (hw' t).le) hk
      _ ≤ _ := hdu t
  have hδ₁ : δ ≤ 1 := by nlinarith
  have hε' : ε^3 ≤ ε := pow_le_of_le_one hε.le hu (by norm_num)
  have hε'' : ε ≤ δ := by nlinarith
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have h400 : 1 ≤ L^400 := one_le_pow₀ hL
  have h2 : 1 ≤ L^2 := one_le_pow₀ hL
  refine ⟨hr,hr',he,hb,continuous_const,fun _ => by positivity,hw,hw',
    by fun_prop,fun _ => by positivity,hp,hwp,by fun_prop,hu',ha,?_,?_,?_,?_,
    ⟨hε.le,by positivity,by positivity⟩⟩
  · intro t
    rw [abs_mul,abs_of_pos (hwp t)]
    calc
      _ ≤ ε^2 * p t := mul_le_mul_of_nonneg_right (hd t) (hwp t).le
      _ = ε * (ε*p t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hpl t) hε.le
  · intro t
    have h₁ : ε^3 * p t ≤ L^400*u t :=
      ((mul_le_mul_of_nonneg_right hε' (hwp t).le).trans (hpl t)).trans
        (le_mul_of_one_le_left (hu' t).le h400)
    have h₂ : (ε^3 + p t) * p t ≤ 3*L^400*u t := by
      have hz : p t ^ 2 ≤ 2*L^400*u t := hsq t
      linarith only [h₁,hz]
    rw [abs_mul,abs_of_pos (mul_pos (add_pos (pow_pos hε 3) (hwp t)) (hwp t))]
    exact (mul_le_mul (hs t) h₂ (by have := hwp t; positivity) hH).trans_eq
      (by dsimp [u]; ring)
  · intro t
    have hpow := mul_le_mul_of_nonneg_left (hdu' t) (sq_nonneg L)
    rw [abs_mul,abs_of_nonneg (mul_nonneg (sq_nonneg L) (sq_nonneg (w t)))]
    refine (mul_le_mul (hs t) hpow (by positivity) hH).trans ?_
    change H*(L^2*u t) ≤ 2*L^2*H*u t
    linarith only [mul_nonneg hH (mul_nonneg (sq_nonneg L) (hu' t).le)]
  · intro t
    have h₁ : ε^3*w t ≤ L^2*u t :=
      ((mul_le_mul_of_nonneg_right (hε'.trans hε'') (hw' t).le).trans (hdu t)).trans
        (le_mul_of_one_le_left (hu' t).le h2)
    have h₂ : (ε^3 + w t) * w t ≤ 2*L^2*u t := by
      linarith only [h₁,(hdu' t).trans (le_mul_of_one_le_left (hu' t).le h2)]
    rw [abs_mul,abs_of_pos (mul_pos (add_pos (pow_pos hε 3) (hw' t)) (hw' t))]
    exact (mul_le_mul (hs t) h₂ (by have := hw' t; positivity) hH).trans_eq
      (by dsimp [u]; ring)

end Late

section PhysicalWeights
open StripTimes
variable {K Q L T h r₀ ω δ A : ℝ} {n₆ n₇ : ℕ}

def lateFactor (L Q T h r₀ : ℝ) (n₇ : ℕ) (s : ℝ) :=
  slot Q (L^40)⁻¹ T h r₀ n₇ 1 s

theorem lateFactor_eq (L Q T h r₀ : ℝ) (n₇ : ℕ) (s : ℝ) :
    lateFactor L Q T h r₀ n₇ s =
      L^200 + Q^(2*n₇) * radius h r₀ (-T) / radius h r₀ s := by
  simp only [lateFactor,slot,inv_pow,inv_inv,← pow_mul]

set_option maxRecDepth 4096 in
/-- The join term in Λ₁ is kept until after multiplying by the time
weight. The estimate on its square uses only the exponentially small
joining amplitude, without an extra polynomial loss in Q. -/
theorem slot_square (hQ : 1 ≤ Q) (hL : 1 ≤ L) (hh : 0 ≤ h)
    (hr : 0 < r₀) (hω : ω = Q^n₆ * radius h r₀ (-T))
    (hk : L^200 + Q^(2*n₇) ≤ K) (hd : 4*(Q^(2*n₇))^2 * ω ≤ δ)
    (s : ℝ) (hs : -T ≤ s) :
    let w := weight T h r₀ ω s
    let p := w * lateFactor L Q T h r₀ n₇ s
    w ≤ p ∧ p ≤ K*w ∧ p^2 ≤ 2*L^400*second T h r₀ ω δ s := by
  intro w p
  have hq := zero_lt_one.trans_le hQ
  have he := radius_pos hr h (-T)
  have ht := radius_pos hr h s
  have hω' : radius h r₀ (-T) ≤ ω := by
    rw [hω]
    exact le_mul_of_one_le_left he.le (one_le_pow₀ hQ)
  have hw' := he.trans_le hω'
  have hws : w = radius h r₀ s + ω := ite_eq_right (not_lt.mpr hs)
  have hwp : ω ≤ w := (le_add_of_nonneg_left ht.le).trans_eq hws.symm
  have hw := hw'.trans_le hwp
  have ht' : radius h r₀ (-T) ≤ radius h r₀ s :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs hh)) hr.le
  let m := Q^(2*n₇)
  let j := m * radius h r₀ (-T) / radius h r₀ s
  have hm : 0 < m := pow_pos hq _
  have hj : 0 < j := div_pos (mul_pos hm he) ht
  have hle : j ≤ m := (div_le_iff₀ ht).mpr (mul_le_mul_of_nonneg_left ht' hm.le)
  have hp : p = w*(L^200+j) := by unfold p; rw [lateFactor_eq]
  rw [hp]
  refine ⟨le_mul_of_one_le_right hw.le ((one_le_pow₀ hL).trans
    (le_add_of_nonneg_right hj.le)),?_,?_⟩
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((add_le_add le_rfl hle).trans hk) hw.le
  have hjω : w*j ≤ 2*m*ω := by
    rw [hws,add_mul]
    have heq : radius h r₀ s*j = m*radius h r₀ (-T) := mul_div_cancel₀ _ ht.ne'
    rw [heq]
    nlinarith only [mul_le_mul_of_nonneg_left hω' hm.le,mul_le_mul_of_nonneg_left hle hw'.le]
  have hj₂ : (w*j)^2 ≤ L^400*(δ*w) := by
    calc
      _ ≤ (2*m*ω)^2 := pow_le_pow_left₀ (by positivity) hjω _
      _ = (4*m^2*ω)*ω := by ring
      _ ≤ δ*w := mul_le_mul hd hwp hw'.le (le_trans (by positivity : 0 ≤ 4*m^2*ω) hd)
      _ ≤ _ := le_mul_of_one_le_left
        (mul_nonneg (le_trans (by positivity : 0 ≤ 4*m^2*ω) hd) hw.le) (one_le_pow₀ hL)
  change _ ≤ 2*L^400*(w^2+δ*w)
  have hx : (w*L^200)^2 = L^400*w^2 := by rw [mul_pow,← pow_mul,mul_comm]
  rw [mul_add]
  have H : (w*L^200+w*j)^2 ≤ 2*(w*L^200)^2+2*(w*j)^2 := by
    nlinarith only [sq_nonneg (w*L^200-w*j)]
  rw [hx] at H
  linarith only [H,hj₂]

theorem actual_late (hQ : 1 ≤ Q) (hL : 1 ≤ L) (hh : 0 ≤ h)
    (hR : 0 < r₀) (hω : ω = Q^n₆ * radius h r₀ (-T))
    (hk : L^200 + Q^(2*n₇) ≤ K) (hd : 4*(Q^(2*n₇))^2 * ω ≤ δ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hk' : K * δ ≤ 1)
    (r e b : Icc (-T) 0 → ℝ)
    (hr : Continuous r) (hr' : ∀ t, 0 ≤ r t)
    (he : Continuous e) (hb : Continuous b)
    (hA : 0 ≤ A) (hD : ∀ t, |e t| ≤ (δ^2)^2) (hs : ∀ t, |b t| ≤ A) :
    Rates r e b (fun _ => (δ^2)^3) (fun t => weight T h r₀ ω t)
      (fun t => L^2 * weight T h r₀ ω t ^ 2)
      (fun t => StripLinearSplit.denom Q (L^40)⁻¹ T h r₀ ω n₇ 1 t)
      (fun t => second T h r₀ ω δ t)
      (δ^2) (3*L^400*A) (2*L^2*A) := by
  have de (t : Icc (-T) 0) : StripLinearSplit.denom Q (L^40)⁻¹ T h r₀ ω n₇ 1 t =
      weight T h r₀ ω t * lateFactor L Q T h r₀ n₇ t := by
    rw [StripLinearSplit.denom,ite_eq_right (not_lt.mpr t.property.1)]
    rfl
  have hw : Continuous fun t : Icc (-T) 0 => weight T h r₀ ω t := by
    have hEq : (fun t : Icc (-T) 0 => weight T h r₀ ω t) =
        (fun t : Icc (-T) 0 => radius h r₀ t + ω) :=
      funext fun t => ite_eq_right (not_lt.mpr t.property.1)
    rw [hEq]
    unfold radius
    fun_prop
  simp_rw [de]
  have wp : 0 < ω := by
    rw [hω]
    exact mul_pos (pow_pos (zero_lt_one.trans_le hQ) n₆) (radius_pos hR h (-T))
  have H (t : Icc (-T) 0) := slot_square hQ hL hh hR hω hk hd t t.property.1
  exact late hr hr' he hb (sq_pos_of_pos hδ) (pow_le_one₀ hδ.le hδ') hδ rfl
    hL hA hk' hw (fun _ => weight_pos hR wp _ _ _)
    (hw.mul ((slot_continuous Q _ T h hR n₇ 1).comp continuous_subtypeVal))
    (fun t => (H t).1) (fun t => (H t).2.1) (fun t => (H t).2.2) hD hs

open Real

theorem join_exponential {c₀ : ℝ} (hc : 0 < c₀) (n₆ : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ f > 0,
      q l^n₆ * StripWave.amplitude (nextScale l) f (-FirstScale.duration c₀ f (nextScale l)) ≤
      epsilon l^3 := by
  have ht : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num : (0:ℝ)<5/4)
  filter_upwards [ht.eventually_ge_atTop 1,
    ht.eventually (subpower n₆ (half_pos hc) (by norm_num : (0:ℝ)<1)),
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<14/15)).comp ht).eventually_ge_atTop (6/c₀)]
    with l hl hf hg
  intro f h
  let L := nextScale l
  have hp : 0 < L := zero_lt_one.trans_le hl
  change q l^n₆ ≤ Real.exp (c₀/2 * L^(1:ℝ)) at hf
  rw [Real.rpow_one] at hf
  change 6/c₀ ≤ L^(14/15:ℝ) at hg
  have hL : 6 * L^(1/15:ℝ) ≤ c₀*L := by
    have H := mul_le_mul_of_nonneg_right ((div_le_iff₀' hc).mp hg)
      (Real.rpow_pos_of_pos hp (1/15)).le
    rw [mul_assoc,← Real.rpow_add hp,show (14/15:ℝ)+1/15 = 1 by norm_num,Real.rpow_one] at H
    exact H
  have ha : StripWave.terminal L ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hl)
  rw [StripWave.amplitude_at_join hp h]
  calc
    _ ≤ exp (c₀/2*L)*exp (-(c₀*L)) :=
      mul_le_mul hf (mul_le_of_le_one_left (by positivity) ha)
        (mul_nonneg (by exact inv_nonneg.mpr (pow_nonneg hp.le _)) (exp_pos _).le) (exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add,epsilon,← Real.exp_natCast_mul,Real.exp_le_exp]
      push_cast
      change _ ≤ 3 * -(L^(1/15:ℝ))
      linarith

set_option maxRecDepth 4096 in
/-- One fixed power of Q dominates both late slots and the early costs.
The comparison is uniform in the final frequency and in the data. -/
theorem threshold {c₀ : ℝ} (hc : 0 < c₀) (n₆ n₇ m : ℕ) (hm : max 2 (2*n₇+1) ≤ m) :
    ∀ᶠ l : ℝ in atTop, ∀ f > 0,
      let L := nextScale l
      let Q := q l
      let K := Q^m
      let ω := Q^n₆ * StripWave.amplitude L f (-FirstScale.duration c₀ f L)
      1 ≤ L ∧ 1 ≤ K ∧ L^200+Q^(2*n₇) ≤ K ∧ K * tiny L ≤ 1 ∧
        2*K^3*epsilon l ≤ 1 ∧ ω ≤ epsilon l^3 ∧ 4*(Q^(2*n₇))^2*ω ≤ tiny L := by
  have ht : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num : (0:ℝ)<5/4)
  filter_upwards [join_exponential hc n₆,ht.eventually_ge_atTop 1,tendsto_q.eventually_ge_atTop 4,
    ht.eventually (subpower m (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)<1/15)),
    ht.eventually (subpower (3*m+1) (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1/15)),
    power_absorbed 1 ((5/4 : ℝ)*200) (by norm_num : (0:ℝ)<1),
    eventually_gt_atTop (0:ℝ)] with l hw hl hQ hk he hp hpos
  intro f h L Q K ω
  change 4 ≤ Q at hQ
  have hq : 1 ≤ Q := by linarith
  have hqp := zero_lt_one.trans_le hq
  have hkg : 1 ≤ K := one_le_pow₀ hq
  have hkv : Q^(2*n₇+1) ≤ K := pow_le_pow_right₀ hq ((le_max_right _ _).trans hm)
  have hpow : L^200 ≤ Q := by
    rw [one_mul,rpow_one,rpow_mul hpos.le,show (200:ℝ) = ((200:ℕ):ℝ) by norm_num,rpow_natCast] at hp
    exact hp
  have hsum : L^200+Q^(2*n₇) ≤ K := by
    by_cases hzero : 2*n₇ = 0
    · have hh : 2 ≤ m := by omega
      have hbig : Q^2 ≤ K := pow_le_pow_right₀ hq hh
      rw [hzero,pow_zero]
      nlinarith
    have hi : Q ≤ Q^(2*n₇) := le_self_pow₀ hq hzero
    rw [pow_succ] at hkv
    nlinarith [mul_le_mul_of_nonneg_right (show 2 ≤ Q by linarith) (pow_nonneg hqp.le (2*n₇))]
  have hδ : K * tiny L ≤ 1 := by
    rw [tiny,show -(L^(1/15:ℝ))/2 = -(1/2 * L^(1/15:ℝ)) by ring,
      exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul]
    exact hk
  have he' : 2*K^3*epsilon l ≤ 1 := by
    rw [epsilon,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul]
    change Q^(3*m+1) ≤ exp (1*L^(1/15:ℝ)) at he
    rw [one_mul,pow_succ,mul_comm 3 m,pow_mul] at he
    rw [mul_comm 2]
    exact (mul_le_mul_of_nonneg_left (by linarith : 2 ≤ Q)
      (pow_nonneg (zero_le_one.trans hkg) 3)).trans he
  refine ⟨hl,hkg,hsum,hδ,he',hw f h,?_⟩
  have hmax : 2*Q^(2*n₇) ≤ K := by
    rw [pow_succ,mul_comm] at hkv
    exact (mul_le_mul_of_nonneg_right (by linarith : 2 ≤ Q) (by positivity)).trans hkv
  have heq : (tiny L)^2 = epsilon l := by
    rw [tiny_eq_sqrt,sq_sqrt (exp_pos _).le]
    rfl
  have hδp : 0 < tiny L := exp_pos _
  have hδu : tiny L ≤ 1 := (le_mul_of_one_le_left hδp.le hkg).trans hδ
  calc
    _ ≤ (2*Q^(2*n₇))^2 * (tiny L)^6 := by
      rw [mul_pow,show (6:ℕ) = 2*3 by norm_num,pow_mul (tiny L),heq]
      norm_num
      exact mul_le_mul_of_nonneg_left (hw f h) (by positivity)
    _ ≤ K^2 * (tiny L)^6 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hmax _) (by positivity)
    _ = (K*tiny L)^2 * (tiny L)^4 := by ring
    _ ≤ tiny L := (mul_le_of_le_one_left (by positivity)
      (pow_le_one₀ (by positivity) hδ)).trans (pow_le_of_le_one hδp.le hδu (by norm_num))

theorem late_absorb (D : ℝ) :
    ∀ᶠ l : ℝ in atTop,
      D * (nextScale l)^400 * q l ^ (-(1/2):ℝ) ≤ q l ^ (-(1/3):ℝ) := by
  filter_upwards [power_absorbed D ((5/4:ℝ)*400) (by norm_num : (0:ℝ)<1/6),
    eventually_gt_atTop (0:ℝ)] with l h hl
  rw [Real.rpow_mul hl.le,show (400:ℝ) = ((400:ℕ):ℝ) by norm_num,rpow_natCast] at h
  refine (mul_le_mul_of_nonneg_right h (Real.rpow_pos_of_pos (q_pos l) (-(1/2))).le).trans_eq ?_
  rw [← Real.rpow_add (q_pos l)]
  norm_num

/-- Uniformly absorb a fixed polynomial in Q into ε. Taking c=2/3
pays for the initial residual and c=1/2 pays for the source difference. -/
theorem early_absorb (D : ℝ) (m : ℕ) {c : ℝ} (hc : c < 1) :
    ∀ᶠ l : ℝ in atTop, D * q l^m * epsilon l ≤ epsilon l ^ c := by
  have ht : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num : (0:ℝ)<5/4)
  filter_upwards [tendsto_q.eventually_ge_atTop D,
    ht.eventually (subpower (m+1) (sub_pos.mpr hc) (by norm_num : (0:ℝ)<1/15))]
    with l hd he
  change q l^(m+1) ≤ Real.exp ((1-c)*nextScale l^(1/15:ℝ)) at he
  have hb : D * q l^m ≤ q l^(m+1) := by
    rw [pow_succ,mul_comm D]
    exact mul_le_mul_of_nonneg_left hd (pow_nonneg (q_pos l).le _)
  rw [epsilon,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
  refine (mul_le_mul_of_nonneg_right (hb.trans he) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

end PhysicalWeights

/-- Import the coefficient estimates of (st:masses), without exchanging
the frequency integral with the time supremum. -/
theorem Size.of_common [Nonempty I] (hr : Continuous r) (hw : Continuous w) (hp : ∀ t, 0 < w t)
    (F : ℝ → Curve I E) (hm : AEStronglyMeasurable F mixed)
    (he : ∀ t, StarProduct.synth mixed (fun k => F k t) = f t)
    (G : ℝ → ℝ) (hg : Integrable G mixed) (hb : (∫ k, G k ∂mixed) ≤ M)
    (hc : ∀ᵐ k ∂mixed, ∀ t, W (r t) k * ‖F k t‖ ≤ w t * G k) :
    Size r w f M := by
  let U : ℝ × Curve I E → Curve I E := fun z =>
    ⟨fun t => (W (r t) z.1 / w t) • z.2 t, by
      have hW : Continuous fun t => W (r t) z.1 := by unfold W; fun_prop
      exact (hW.div hw (fun t => (hp t).ne')).smul z.2.continuous⟩
  have hU : Continuous U := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    have hW : Continuous fun z : (ℝ × Curve I E) × I => W (r z.2) z.1.1 := by unfold W; fun_prop
    exact (hW.div (hw.comp continuous_snd) (fun z => (hp z.2).ne')).smul
      (continuous_fst.snd.eval continuous_snd)
  let q : ℝ → Curve I E := fun k => U (k,F k)
  have hq : AEStronglyMeasurable q mixed :=
    hU.comp_aestronglyMeasurable (continuous_id.aestronglyMeasurable.prodMk hm)
  have hu : ∀ᵐ k ∂mixed, ‖q k‖ ≤ G k := by
    filter_upwards [hc] with k hk
    · obtain ⟨s⟩ := (inferInstance : Nonempty I)
      have hG := nonneg_of_mul_nonneg_right
        ((mul_nonneg (W_pos _ _).le (norm_nonneg _)).trans (hk s)) (hp s)
      refine (ContinuousMap.norm_le _ hG).mpr fun t => ?_
      change ‖(W (r t) k / w t) • F k t‖ ≤ G k
      rw [norm_smul,Real.norm_of_nonneg (div_nonneg (W_pos _ _).le (hp t).le),
        div_mul_eq_mul_div,div_le_iff₀' (hp t)]
      exact hk t
  have hi := hg.mono' hq hu
  refine ⟨q,hi,(integral_mono_ae hi.norm hg hu).trans hb,?_⟩
  intro t x
  rw [← he,StarProduct.synth,inv,← integral_smul]
  apply integral_congr_ae
  refine ae_of_all _ fun k => ?_
  change _ = w t • osc (r t) x k • (W (r t) k / w t) • F k t
  rw [osc,mul_smul,Complex.coe_smul,smul_comm (w t) (_:ℂ),← mul_smul,
    ← mul_smul,mul_assoc,mul_left_comm,mul_div_cancel₀ _ (hp t).ne',inv_mul_cancel₀ (W_pos _ _).ne',
    one_smul]

set_option maxRecDepth 4096

section Clock
open StripTimes TimeChange

def shear (a T : ℝ) (v b : ℝ → ℝ) (s : ℝ) := b (physical a T v s) / v (physical a T v s)

variable {d T α C l Q S freq0 : ℝ} {g b bstar v : ℝ → ℝ}

theorem from_clock (hc : Late d T α C l Q S freq0 g b bstar v)
    (hv : ContinuousOn v (Icc d T)) (hs : ContinuousOn bstar (Icc d T))
    (hb : ∀ x ∈ Icc d T, bstar x ∈ Icc 0 A) (hS : 0 ≤ S) :
    ContinuousOn (shear d T v b) (span d T v) ∧
    ContinuousOn (shear d T v bstar) (span d T v) ∧
    (∀ t ∈ span d T v, |shear d T v b t - shear d T v bstar t| ≤ epsilon l ^ 2) ∧
    (∀ t ∈ span d T v, |shear d T v bstar t| ≤ A * Q ^ StripTimes.exponent α) ∧
    (∀ t ∈ Icc (-S) 0, |shear d T v bstar t| ≤ 4*C/Q) := by
  obtain ⟨_,_,_,hB⟩ := hc.coefficients.lip
  obtain ⟨_,hu⟩ := hc.rescale.lipschitz
  have hn (t : ℝ) (ht : t ∈ span d T v) : 0 ≤ shear d T v bstar t :=
    div_nonneg (hb _ (hc.rescale.back ht)).1 (hc.rescale.pos _ (hc.rescale.back ht)).le
  refine ⟨hB.continuousOn,(hs.div hv (fun t ht => (hc.rescale.pos t ht).ne')).comp
    hu.continuousOn hc.rescale.back,?_,?_,?_⟩
  · intro t ht
    rw [abs_sub_comm]
    exact (hc.control t ht).1
  · intro t ht
    rw [abs_of_nonneg (hn t ht),shear,div_eq_mul_inv]
    have h₁ := hb _ (hc.rescale.back ht)
    exact mul_le_mul h₁.2 (hc.control t ht).2
      (inv_nonneg.mpr (hc.rescale.pos _ (hc.rescale.back ht)).le) (h₁.1.trans h₁.2)
  intro t ht
  have ht' : t ∈ Icc (-2*S) 0 := ⟨by linarith [ht.1],ht.2⟩
  have ht'' : t ∈ span d T v := ⟨hc.coefficients.start.le.trans ht'.1,ht.2⟩
  rw [abs_of_nonneg (hn t ht'')]
  exact hc.near t ht'

set_option maxHeartbeats 600000 in
/-- Both windows use the same two shears, with numerators b and bstar
and the same inverse clock. The slot jump uses the late value at −S. -/
theorem clock_rates {K L h ω r₀ δ : ℝ} {n₆ n₇ : ℕ} (hc : Late d T α C l Q S freq0 g b bstar v)
    (hv : ContinuousOn v (Icc d T)) (hs : ContinuousOn bstar (Icc d T))
    (hb : ∀ x ∈ Icc d T, bstar x ∈ Icc 0 A) (hS : 0 < S) (hf : 0 < freq0)
    (hQ : 1 ≤ Q) (hL : 1 ≤ L) (hh : 0 ≤ h) (hR : 0 < r₀)
    (hω : ω = Q^n₆ * radius h r₀ (-S))
    (hk : L^200 + Q^(2*n₇) ≤ K) (hd : 4*(Q^(2*n₇))^2 * ω ≤ δ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hδ'' : δ^2 = epsilon l) (hk' : K * δ ≤ 1)
    (hke : 2*K^3*epsilon l ≤ 1) (hω' : ω ≤ epsilon l^3)
    (hA : A * Q ^ StripTimes.exponent α ≤ K) (hC : 4*C/Q ≤ Q ^ (-(1/2):ℝ)) :
    let r := StripLinearHigh.analytic Q S freq0
    let e := fun t => shear d T v b t - shear d T v bstar t
    let β := shear d T v bstar
    Rates (fun t : Icc (clock T v d) (-S) => r t) (fun t => e t) (fun t => β t)
      (fun _ => epsilon l^3) (fun _ => ω) (fun _ => epsilon l*ω) (fun _ => K*ω) (fun _ => ω)
      (K*epsilon l^2) (epsilon l^2) (2*K*epsilon l) ∧
    Rates (fun t : Icc (-S) 0 => r t) (fun t => e t) (fun t => β t)
      (fun _ => epsilon l^3) (fun t => weight S h r₀ ω t)
      (fun t => L^2 * weight S h r₀ ω t ^ 2)
      (fun t => StripLinearSplit.denom Q (L^40)⁻¹ S h r₀ ω n₇ 1 t)
      (fun t => second S h r₀ ω δ t)
      (epsilon l) (3*L^400*Q^(-(1/2):ℝ)) (2*L^2*Q^(-(1/2):ℝ)) := by
  intro r e β
  have hq := zero_lt_one.trans_le hQ
  obtain ⟨ha,hβ,hdiff,hall,hnear⟩ := from_clock hc hv hs hb hS.le
  have he : ContinuousOn e (span d T v) := ha.sub hβ
  have hr : Continuous r := by unfold r StripLinearHigh.analytic; fun_prop
  have hstart := hc.coefficients.start
  have hleft := (abs_le.mp hc.coefficients.length).1
  have hpos (t : ℝ) (ht : t ∈ span d T v) : 0 ≤ r t :=
    (show (0:ℝ) ≤ freq0/16/2 by positivity).trans
      (StripLinearHigh.analytic_bounds hq hS (by linarith) hf
        ⟨hleft.trans ht.1,ht.2⟩).1
  have hue (t : Icc (clock T v d) (-S)) : t.val ∈ span d T v :=
    ⟨t.property.1,t.property.2.trans (neg_nonpos.mpr hS.le)⟩
  have hul (t : Icc (-S) 0) : t.val ∈ span d T v :=
    ⟨(show clock T v d ≤ -S by linarith).trans t.property.1,t.property.2⟩
  constructor
  · have hkp : 1 ≤ K := (one_le_pow₀ (n := 200) hL).trans ((le_add_of_nonneg_right
      (pow_nonneg hq.le _)).trans hk)
    have hwp : 0 < ω := by rw [hω]; exact mul_pos (pow_pos hq n₆) (radius_pos hR h (-S))
    exact early (hr.comp continuous_subtypeVal) (fun t => hpos _ (hue t))
      (he.comp_continuous continuous_subtypeVal hue)
      (hβ.comp_continuous continuous_subtypeVal hue) (show 0 < epsilon l from Real.exp_pos _) hkp hke hwp hω'
      (fun t => hdiff _ (hue t)) (fun t => (hall _ (hue t)).trans hA)
  have hx := actual_late hQ hL hh hR hω hk hd hδ hδ' hk'
    (fun t => r t) (fun t => e t) (fun t => β t)
    (hr.comp continuous_subtypeVal) (fun t => hpos _ (hul t))
    (he.comp_continuous continuous_subtypeVal hul)
    (hβ.comp_continuous continuous_subtypeVal hul)
    (Real.rpow_pos_of_pos hq (-(1/2))).le
    (fun t => by rw [hδ'']; exact hdiff _ (hul t))
    (fun t => (hnear _ t.property).trans hC)
  rw [hδ''] at hx
  exact hx

end Clock

section ActualWave
open StripWave (amplitude waveMode terminal)
open StripWaveTail (Estimate weighted upper)

theorem atomic_meas (F : ℝ → Curve I E) (hf : ∀ k ∉ range integers, F k = 0) :
    AEStronglyMeasurable F mixed := by
  have hc : ContinuousOn F (range integers)ᶜ :=
    (continuousOn_const (c := (0 : Curve I E))).congr (fun k hk => hf k hk)
  exact (hc.stronglyMeasurable_of_countable_compl
    (by rw [compl_compl]; exact countable_range _)).aestronglyMeasurable

set_option maxHeartbeats 500000 in
/-- The actual nonlinear tail of the strip wave. The second jet is
projected to the first jet before it is multiplied by the other profiles.
Choose v=L²w² on the terminal interval and v=εω on the early interval. -/
theorem Size.waveTail [Nonempty I] {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X]
    {L f : ℝ} {Z : ℕ → ℤ → X} (hL : 0 < L) (h : Estimate L f D Z)
    (J : X → Jet E 1) (hJ : Continuous J) (hJ' : ∀ x, ‖J x‖ ≤ ‖x‖)
    (s : I → ℝ) (hs : Continuous s) (hs' : ∀ t, s t ≤ 0)
    (hr : Continuous r) (hr' : ∀ t, r t ≤ f/16)
    (hv : Continuous v) (hv' : ∀ t, 0 < v t) (hx : ∀ t, L^2 * amplitude L f (s t)^2 ≤ v t) :
    Size r v (fun t => StarProduct.synth mixed
      (fun k => J (waveMode Z (amplitude L f (s t)) k))) D := by
  let F : ℝ → Curve I E := fun k =>
    ⟨fun t => J (waveMode Z (amplitude L f (s t)) k),
      hJ.comp ((h.continuous k).comp_continuous hs hs')⟩
  have hm : AEStronglyMeasurable F mixed := by
    refine atomic_meas _ fun k hk => ?_
    have h0 : J 0 = 0 := norm_le_zero_iff.mp ((hJ' 0).trans_eq norm_zero)
    ext t : 1
    simp only [F,waveMode,assemble,dite_eq_right hk,Pi.zero_apply,h0,
      ContinuousMap.coe_mk,zero_apply]
  let G := upper (f/16) (terminal L) Z
  refine Size.of_common hr hv hv' F hm (fun _ => rfl)
    (fun k => (L^2)⁻¹ * G k) (h.major_integrable.const_mul _) ?_ ?_
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left h.major_cost (by positivity : 0 ≤ (L^2)⁻¹)).trans_eq
      (by rw [mul_comm D,inv_mul_cancel_left₀ (by positivity : L^2 ≠ 0)])
  refine ae_of_all _ fun k t => ?_
  let a := amplitude L f (s t)
  let z := waveMode Z a k
  have ha : 0 < a := StripWave.amplitude_pos hL f (s t)
  have hb : W (r t) k ≤ (1+|k|)^2 * Real.exp (f/16*|k|) :=
    mul_le_mul (le_self_pow₀ (le_add_of_nonneg_right (abs_nonneg k)) (by decide : 2 ≠ 0))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hr' t) (abs_nonneg k)))
      (Real.exp_pos _).le (sq_nonneg _)
  have hz : a^2 ≤ v t * (L^2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀' (by positivity : 0 < L^2)]
    exact hx t
  calc
    _ ≤ (1+|k|)^2 * Real.exp (f/16*|k|) * ‖z‖ :=
      mul_le_mul hb (hJ' z) (norm_nonneg _) (by positivity)
    _ = a^2 * weighted L f Z (s t) k := by
      unfold weighted
      change _ = a^2 * (_ * ((a^2)⁻¹ * ‖z‖))
      rw [mul_left_comm (a^2),mul_inv_cancel_left₀ (by positivity : a^2 ≠ 0)]
    _ ≤ a^2 * G k := mul_le_mul_of_nonneg_left (h.dominates _ (hs' t) k) (sq_nonneg _)
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hz (h.major_nonneg k)

open Weighted (Front both)

set_option maxHeartbeats 650000 in
/-- The two atoms of the varying mode with the same normalization as in
WaveVarying.Graph.early and WaveVarying.Graph.late_size. -/
theorem Size.pair [Nonempty I] {F : Front} {z : ℝ → Jet (both F) 1} {R : ℝ}
    (s : I → ℝ) (hz : Continuous (z ∘ s))
    (hr : Continuous r) (hr' : ∀ t, r t ≤ R)
    (hw : Continuous w) (hw' : ∀ t, 0 < w t) (hx : ∀ t, ‖z (s t)‖ ≤ D * w t) :
    Size r w (fun t => StarProduct.synth mixed (WaveVarying.modes z (s t)))
      (4 * Real.exp R * D) := by
  let H : ℝ → Curve I (both F) := fun k =>
    ⟨fun t => WaveVarying.modes z (s t) k, by
      by_cases hk : k = 1
      · simp only [WaveVarying.modes,ite_eq_left hk]; exact hz
      by_cases hl : k = -1
      · simp only [WaveVarying.modes,ite_eq_right hk,ite_eq_left hl]
        exact (GraphNegative.jet (both F) 1).continuous.comp hz
      simp only [WaveVarying.modes,ite_eq_right hk,ite_eq_right hl]
      exact continuous_const⟩
  have hm : AEStronglyMeasurable H mixed := by
    refine atomic_meas _ fun k hk => ?_
    have h1 : k ≠ 1 := fun e => hk ⟨1,by simp [e]⟩
    have h2 : k ≠ -1 := fun e => hk ⟨-1,by simp [e]⟩
    ext t : 1
    simp only [H,WaveVarying.modes,ite_eq_right h1,ite_eq_right h2,ContinuousMap.coe_mk,zero_apply]
  let U := fun _ : ℝ => 2 * Real.exp R * D
  have hu (a : ℝ) (ha : mixed {a} = 1) :
      Integrable (({a} : Set ℝ).indicator U) mixed := by
    apply IntegrableOn.integrable_indicator _ (measurableSet_singleton a)
    exact integrableOn_singleton (by simp) (by simp [ha])
  have ha : mixed {1} = 1 := by simpa using mixed_singleton 1
  have hb : mixed {-1} = 1 := by simpa using mixed_singleton (-1)
  have h1 := hu 1 ha
  have h2 := hu (-1) hb
  refine Size.of_common hr hw hw' H hm (fun _ => rfl) _ (h1.add h2) ?_ ?_
  · rw [integral_add' h1 h2,integral_indicator (measurableSet_singleton _),
      integral_indicator (measurableSet_singleton _),integral_singleton,integral_singleton]
    simp only [U,measureReal_def,ha,hb,ENNReal.toReal_one,one_smul]
    exact le_of_eq (by ring)
  refine ae_of_all _ fun k t => ?_
  have hh : (1+1)*Real.exp (r t) * ‖z (s t)‖ ≤ w t * (2 * Real.exp R * D) := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hr' t))
      (by norm_num : (0:ℝ) ≤ 1+1)) (hx t) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  change W (r t) k * ‖WaveVarying.modes z (s t) k‖ ≤ w t *
    (({1} : Set ℝ).indicator U k + ({-1} : Set ℝ).indicator U k)
  by_cases e : k = 1
  · subst k
    rw [W,abs_one,mul_one,WaveVarying.modes,ite_eq_left rfl,
      indicator_of_mem (mem_singleton (1:ℝ)),indicator_of_notMem (by norm_num : (1:ℝ) ∉ ({-1} : Set ℝ)),
      add_zero]
    exact hh
  by_cases e' : k = -1
  · subst k
    rw [W,abs_neg,abs_one,mul_one,WaveVarying.modes,ite_eq_right e,ite_eq_left rfl,
      GraphNegative.jet_norm,
      indicator_of_notMem (by norm_num : (-1:ℝ) ∉ ({1} : Set ℝ)),
      indicator_of_mem (mem_singleton (-1:ℝ)),zero_add]
    exact hh
  rw [WaveVarying.modes,ite_eq_right e,ite_eq_right e',norm_zero,mul_zero,
    indicator_of_notMem (show k ∉ ({1} : Set ℝ) from e),
    indicator_of_notMem (show k ∉ ({-1} : Set ℝ) from e'),add_zero,mul_zero]

end ActualWave

section Slow
open SlowStrip SlowStrip.Scales

/-- One full horizontal moment survives the restriction to the physical
clock. No absolute constant is needed uniformly in the endpoint frequency. -/
theorem transfer_weight {p : Scales} {C f₀ r : ℝ} (hc : 3*p.L ≤ p.c)
    (hC : 1 ≤ C) (hf : 1 ≤ C*f₀) (t : p.I)
    (h : f₀ ≤ p.scale t) (hr : r ≤ f₀/16) (k : ℝ) :
    W r k ≤ C * p.weight k t := by
  have hC' := zero_lt_one.trans_le hC
  have hs := (p.bar_pos t).le.trans (p.lower _ t.property)
  have h₁ := hf.trans (mul_le_mul_of_nonneg_left h hC'.le)
  have h₂ : 1+|k| ≤ C*(1+p.scale t*|k|) := by
    rw [mul_add,mul_one,← mul_assoc]
    exact add_le_add hC (le_mul_of_one_le_left (abs_nonneg k) h₁)
  have h₃ : 1+p.scale t*|k| ≤ (1+p.scale t*|k|)^2 :=
    le_self_pow₀ (le_add_of_nonneg_right (by positivity)) (by decide : 2 ≠ 0)
  have h₄ : 2*p.scale t+r ≤ p.radius t :=
    (add_le_add le_rfl hr).trans (p.late_radius hc t h)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (p.late_weight t k h₄) hC'.le)
  rw [W,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h₂.trans (mul_le_mul_of_nonneg_left h₃ hC'.le))
    (Real.exp_pos _).le

set_option maxHeartbeats 950000 in
/-- Embed the continuous Fourier solution of Lemma 5.5 into the mixed
algebra at the times s(t), clearing every integer representative. The
linear map J can restrict and lower the slow graph to its first jet. -/
theorem Size.slowGraph {p : Scales} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {C f₀ : ℝ} (f : p.Space X) (J : X →L[ℂ] Jet E 1)
    (hJ : ∀ x, ‖J x‖ ≤ ‖x‖) (s : I → p.I) (hs : Continuous s)
    (hc : 3*p.L ≤ p.c) (hC : 1 ≤ C) (hf : 1 ≤ C*f₀) (h : ∀ t, f₀ ≤ p.scale (s t))
    (hr : Continuous r) (hr' : ∀ t, 0 ≤ r t) (hr'' : ∀ t, r t ≤ f₀/16) :
    Size r 1 (fun t => StarProduct.synth volume (fun k => J (Symbol.raw f k (s t))))
      (C * ‖f‖) := by
  let U : ℝ × C(p.I,X) → Curve I E := fun z =>
    ⟨fun t => W (r t) z.1 • J ((p.weight z.1 (s t))⁻¹ • z.2 (s t)), by
      have h₁ : Continuous fun t => W (r t) z.1 := by unfold W; fun_prop
      have h₂ : Continuous fun t => p.weight z.1 (s t) :=
        by unfold Scales.weight Scales.exponent Scales.radius; fun_prop
      exact h₁.smul (J.continuous.comp ((h₂.inv₀ (fun t => (p.weight_pos _ _).ne')).smul
        (z.2.continuous.comp hs)))⟩
  have hU : Continuous U := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    have h₁ : Continuous fun z : (ℝ × C(p.I,X)) × I => W (r z.2) z.1.1 := by
      unfold W
      fun_prop
    have h₂ : Continuous fun z : (ℝ × C(p.I,X)) × I => p.weight z.1.1 (s z.2) :=
      by unfold Scales.weight Scales.exponent Scales.radius; fun_prop
    exact h₁.smul (J.continuous.comp ((h₂.inv₀ (fun z => (p.weight_pos _ _).ne')).smul
      (continuous_fst.snd.eval (hs.comp continuous_snd))))
  let q : ℝ → Curve I E := fun k => U (k,f k)
  have hm : AEStronglyMeasurable q volume :=
    hU.comp_aestronglyMeasurable (continuous_id.aestronglyMeasurable.prodMk
      (Lp.aestronglyMeasurable f))
  have hC' := zero_lt_one.trans_le hC
  have hb (k : ℝ) : ‖q k‖ ≤ C * ‖f k‖ := by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
    change ‖W (r t) k • J (Symbol.raw f k (s t))‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (W_pos _ _).le]
    have ht := transfer_weight hc hC hf (s t) (h t) (hr'' t) k
    refine (mul_le_mul ht (hJ _) (norm_nonneg _) ((W_pos _ _).le.trans ht)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (Symbol.weight_raw f k (s t)) hC'.le
  have hi := (L1.integrable_coeFn f).norm.const_mul C
  have hq : Integrable q volume := hi.mono' hm (ae_of_all _ hb)
  have hq' : Integrable (ofDensity q) mixed := integrable_ofDensity_iff.mpr hq
  refine ⟨_,hq',?_,?_⟩
  · rw [integral_mixed hq'.norm]
    simp only [ofDensity_int,norm_zero,tsum_zero,add_zero]
    have heq : ofDensity q =ᵐ[volume] q := assemble_ae q 0
    have heqn : (fun k => ‖ofDensity q k‖) =ᵐ[volume] (fun k => ‖q k‖) :=
      heq.mono (fun k hk => congrArg norm hk)
    rw [integral_congr_ae heqn]
    refine (integral_mono hq.norm hi hb).trans_eq ?_
    rw [integral_const_mul,L1.norm_eq_integral_norm]
  intro t x
  rw [Pi.one_apply,one_smul,inv,integral_mixed (osc_int hq' hr' t x)]
  simp only [ofDensity_int,zero_apply,smul_zero,tsum_zero,add_zero]
  unfold StarProduct.synth
  refine integral_congr_ae ?_
  filter_upwards [assemble_ae q 0] with k hk
  change ofDensity q k = q k at hk
  rw [hk]
  simp only [osc,q,U,Symbol.raw,ContinuousMap.coe_mk,mul_smul,Complex.coe_smul,
    inv_smul_smul₀ (W_pos _ _).ne']

theorem Size.normalize {c : ℝ} (h : Size r 1 f M) (hc : 0 < c)
    (hb : M ≤ c * N) : Size r (fun _ => c) f N := by
  have h₁ := h.weaken continuous_const (fun _ => zero_le_one)
    continuous_const (fun _ => hc) (inv_pos.mpr hc).le (fun _ => by
      simp only [inv_mul_cancel₀ hc.ne',Pi.one_apply,le_refl])
  exact h₁.mono ((inv_mul_le_iff₀ hc).mpr hb)

end Slow

/-- Use the two C⁰ and C¹ slots separately. The denominator of slot
zero is allowed to be smaller than the one of slot one. -/
theorem Size.of_slots [Nonempty I] (hr : Continuous r) (hp : Continuous p) (hp' : ∀ t, 0 < p t)
    (F : ℝ → Curve I E) (hm : AEStronglyMeasurable F mixed)
    (d : I → ℝ) (hd : ∀ t, d t ≤ p t)
    (G H : ℝ → ℝ) (hg : Integrable (fun k => (1+|k|)*(G k+H k)) mixed)
    (hb : (∫ k, (1+|k|)*(G k+H k) ∂mixed) ≤ M)
    (hc : ∀ᵐ k ∂mixed, 0 ≤ G k ∧ ∀ t,
      Real.exp (r t*|k|) * ‖coord E 1 0 (F k t)‖ ≤ d t * G k ∧
      Real.exp (r t*|k|) * ‖coord E 1 1 (F k t)‖ ≤ p t * H k) :
    Size r p (fun t => StarProduct.synth mixed (fun k => F k t)) M := by
  refine Size.of_common hr hp hp' F hm (fun _ => rfl) _ hg hb ?_
  filter_upwards [hc] with k hk
  intro t
  rw [W,norm_eq_sum E 1,Fin.sum_univ_two,mul_assoc,mul_add,
    mul_left_comm (p t),mul_add (p t)]
  exact mul_le_mul_of_nonneg_left
    (add_le_add ((hk.2 t).1.trans (mul_le_mul_of_nonneg_right (hd t) hk.1))
      (hk.2 t).2) (by positivity)

/-- Apply all three estimates with the actual residual decomposition.
The parameter N is the norm bound of the difference itself. -/
theorem Rates.sources (h : Rates r e b a w v p u P D R) (hv : ∀ t, v t ≤ w t)
    (y : Jet E 1) (hs : Size r a slow A) (hl : Size r w wave M)
    (ht : Size r v tail Y) (h₁ : Size r p z₁ B) (h₂ : Size r p z₂ B)
    (hd : Size r p (z₁-z₂) N) :
    Size r u (SourceShear.residual b y slow (wave+tail) tail)
      (R*(‖y‖*Y)+R*((A+1/2*(M+Y))*(M+Y))) ∧
    Size r u (SourceShear.fourth e y (z₁-z₂)) (P*(‖y‖*N)) ∧
    Size r u (SourceShear.fifth b slow (wave+tail) z₁ z₂ (z₁-z₂))
      (D*((A+((M+Y)+B))*N)) := by
  have hw := hl.add (ht.split h.tail h.tail_pos h.main h.main_pos hv) h.rad_pos
  exact ⟨h.residual y hs hw ht,h.fourth y hd,h.fifth hs hw h₁ h₂ hd⟩

/-- Radius comparisons for the two uses of the tail, first as the
linear term yζ₂ and then inside the total wave ℓ+ζ₂. -/
theorem early_tail {L ε ω f S : ℝ} (hL : 0 < L) (hf : 0 < f)
    (he : ε ≤ 1) (hw : StripWave.amplitude L f (-S) ≤ ω) (hb : L^2 * ω ≤ ε)
    {t : ℝ} (ht : t ≤ -S) :
    L^2 * StripWave.amplitude L f t ^ 2 ≤ ε*ω ∧ ε*ω ≤ ω := by
  have hx := (StripWave.amplitude_mono hL hf ht).trans hw
  have hp := StripWave.amplitude_pos hL f t
  have hw' := hp.trans_le hx
  refine ⟨?_,mul_le_of_le_one_left hw'.le he⟩
  rw [sq (StripWave.amplitude _ _ _),← mul_assoc]
  exact mul_le_mul ((mul_le_mul_of_nonneg_left hx (sq_nonneg _)).trans hb) hx hp.le
    ((mul_nonneg (sq_nonneg _) hw'.le).trans hb)

theorem late_tail {L ω f t : ℝ} (hL : 2 ≤ L) (hf : 0 < f)
    (hw : 0 ≤ ω) (hb : ω ≤ StripWave.terminal L) (ht : t ≤ 0) :
    let w := StripWave.amplitude L f t + ω
    L^2 * StripWave.amplitude L f t ^ 2 ≤ L^2 * w^2 ∧ L^2 * w^2 ≤ w := by
  intro w
  have h₁ : 1 ≤ L := by linarith
  have hL' := zero_lt_one.trans_le h₁
  have hp := StripWave.amplitude_pos hL' f t
  have hw' : 0 < w := add_pos_of_pos_of_nonneg hp hw
  have hx : w ≤ 2 * StripWave.terminal L := by
    rw [two_mul]
    exact add_le_add (StripWave.amplitude_le hL' hf ht) hb
  refine ⟨mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le (le_add_of_nonneg_right hw) _)
    (sq_nonneg _),?_⟩
  rw [sq w,← mul_assoc]
  apply mul_le_of_le_one_left hw'.le
  refine (mul_le_mul_of_nonneg_left hx (sq_nonneg L)).trans ?_
  rw [StripWave.terminal,← mul_assoc,← div_eq_mul_inv,div_le_one (by positivity : 0 < L^78)]
  exact (mul_le_mul_of_nonneg_left hL (sq_nonneg L)).trans
    ((pow_succ L 2).symm.trans_le (pow_le_pow_right₀ h₁ (by norm_num)))

/-- Produce the controls with their actual measure, without dividing by
the weight at an exceptional time or discarding a Fourier input atom.
Only the final frequency zero is deleted. -/
theorem Size.projected (h : Size r w f M) (hr : ∀ t, 0 ≤ r t) (hw : ∀ t, 0 ≤ w t) :
    ∃ (F : I → ℝ → Jet E 1) (G : ℝ → ℝ), G 0 = 0 ∧ (∀ k, 0 ≤ G k) ∧
      Integrable (fun k => (1+|k|)*G k) mixed ∧ (∫ k, (1+|k|)*G k ∂mixed) ≤ M ∧
      (∀ t, Integrable (F t) mixed ∧ StarProduct.synth mixed (F t) = f t) ∧
      ∀ k t, Real.exp (r t*|k|) * ‖nonzero (F t) k‖ ≤ w t * G k := by
  obtain ⟨F,H,hH,hb,hp,hs,_,hn⟩ := h.major hr hw
  let G (k : ℝ) := nonzero H k / (1+|k|)
  have hG (k) : (1+|k|) * G k = nonzero H k := mul_div_cancel₀ _ (by positivity)
  have hi : Integrable (nonzero H) mixed :=
    hH.indicator (measurableSet_singleton 0).compl
  refine ⟨F,G,by simp [G],?_,?_,?_,hs,?_⟩
  · intro k
    apply div_nonneg _ (by positivity)
    by_cases hk : k = 0
    · simp [hk]
    rw [nonzero_apply _ hk]
    exact hp k
  · simp only [hG]
    exact hi
  · simp only [hG]
    refine (integral_mono hi hH (fun k => ?_)).trans hb
    by_cases hk : k = 0
    · rw [hk,nonzero_zero]; exact hp _
    rw [nonzero_apply _ hk]
  intro k t
  by_cases hk : k = 0
  · simp [hk,G]
  unfold G
  rw [nonzero_apply H hk,← mul_div_assoc,le_div_iff₀' (by positivity : 0 < 1+|k|),
    ← mul_assoc]
  exact hn k t

section Cutoff
open StripTimes

/-- The bounds for the two shear numerators cost at most one fixed
polynomial. In the application p is H_p and the height bound is (H1). -/
theorem clock_cutoff {m : ℕ} {α C : ℝ} (hm : 3+StripTimes.exponent α ≤ (m:ℝ)) :
    ∀ᶠ l : ℝ in atTop, ∀ p : ℝ, 1 ≤ p → q l * p ≤ q l ^ 3 →
      C*p * q l ^ StripTimes.exponent α ≤ q l ^ m ∧
      4*C / q l ≤ q l^(-(1/2):ℝ) := by
  filter_upwards [tendsto_q.eventually_ge_atTop 1,tendsto_q.eventually_ge_atTop C,
    power_absorbed (4*C) 0 (by norm_num : (0:ℝ)<1/2)] with l hq hd hs
  intro p hp hH
  have hpos := q_pos l
  constructor
  · have h₁ := (mul_le_mul_of_nonneg_right hd (zero_le_one.trans hp)).trans hH
    refine (mul_le_mul_of_nonneg_right h₁ (Real.rpow_pos_of_pos hpos _).le).trans ?_
    have hx := Real.rpow_le_rpow_of_exponent_le hq hm
    rw [Real.rpow_add hpos,Real.rpow_natCast,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,
      Real.rpow_natCast] at hx
    exact hx
  rw [Real.rpow_zero,mul_one] at hs
  rw [div_le_iff₀ hpos]
  exact hs.trans_eq (by
    rw [← Real.rpow_add_one hpos.ne',show (-(1/2):ℝ)+1 = 1/2 by norm_num])

/-- The same numerical smallness that pays for the early difference
also makes both tail comparisons valid up to and including the join. -/
theorem tail_cutoff {K L ω ε : ℝ} (hL : 1 ≤ L) (hk : L^200 ≤ K)
    (he : 0 < ε) (hc : 2*K^3*ε ≤ 1) (hw : ω ≤ ε^3) :
    ε ≤ 1 ∧ L^2 * ω ≤ ε ∧ ω ≤ StripWave.terminal L := by
  have h₁ : 1 ≤ K := (one_le_pow₀ hL).trans hk
  have h₂ := le_self_pow₀ h₁ (by decide : 3 ≠ 0)
  have h₃ : K * ε ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by linarith : K ≤ 2*K^3) he.le).trans hc
  have h₄ : ε ≤ 1 := (le_mul_of_one_le_left he.le h₁).trans h₃
  have h₅ : L^2 ≤ K := (pow_le_pow_right₀ hL (by norm_num : 2 ≤ 200)).trans hk
  have h₆ : L^78 ≤ K := (pow_le_pow_right₀ hL (by norm_num : 78 ≤ 200)).trans hk
  have h₇ : ε^3 ≤ ε^2 := pow_le_pow_of_le_one he.le h₄ (by norm_num)
  refine ⟨h₄,?_,?_⟩
  · refine (mul_le_mul_of_nonneg_left (hw.trans h₇) (sq_nonneg _)).trans ?_
    rw [sq ε,← mul_assoc]
    exact mul_le_of_le_one_left he.le ((mul_le_mul_of_nonneg_right h₅ he.le).trans h₃)
  have hp := zero_lt_one.trans_le hL
  rw [StripWave.terminal,← one_div, le_div_iff₀' (by positivity : 0 < L^78)]
  exact (mul_le_mul_of_nonneg_left
    (hw.trans (pow_le_of_le_one he.le h₄ (by norm_num))) (pow_nonneg hp.le _)).trans
    ((mul_le_mul_of_nonneg_right h₆ he.le).trans h₃)

end Cutoff

end Gsqg.SourceShear

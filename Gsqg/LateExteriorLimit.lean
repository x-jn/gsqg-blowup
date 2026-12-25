module

public import Mathlib.Analysis.Normed.Group.Tannery
public import Gsqg.CompositionFirst
public import Gsqg.SourceShear
public import Gsqg.KernelProfile

@[expose] public section

/-!
# Exterior terms in the convergence of the selected sources (§5.11, Step 3b)

At fixed scales we may bound the whole rescaled potential on the two
discs. Work on the common time interval including the constant extensions.
The frequency norm is the integral *of* the uniform norm in time. Expand
in the vertical variable before removing any output mode.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Gsqg.LateExteriorLimit

open CompositionCauchy
open ExteriorJets (discs)
open Mixed (mixed)
open VerticalJet StarProduct
open ModeLeibniz (profile)
open scoped Gsqg.CompositionCauchy

set_option maxRecDepth 4096
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 60000

/-- The rescaled exterior potential, including the time factor and the
Jacobian of horizontal frequency rescaling. -/
structure Path (I : Set ℝ) [CompactSpace I] where
  field : I → CompositionCauchy.Field
  raw : ℝ → C(I × discs,ℂ)
  agrees : ∀ k (t : I) (z : discs), raw k (t,z) = (field t).data k z
  mem : Integrable raw mixed

variable {I : Set ℝ} [CompactSpace I] {δ : ℝ}

def Path.data (P : Path I) := P.mem.toL1 P.raw

abbrev Space (I E : Set ℝ) [CompactSpace I] [CompactSpace E] : Type :=
  ℝ →₁[mixed] C(I, Jet E 1)

section Coefficients

private theorem rep_sub (a b : C(discs,ℂ)) :
    Compactness.rep (a-b) = Compactness.rep a - Compactness.rep b := by
  funext z
  by_cases h : z ∈ discs <;> simp [Compactness.rep,h]

private def delta (P Q : CompositionCauchy.Field) : CompositionCauchy.Field where
  data k := P.data k - Q.data k
  measurable := P.measurable.sub Q.measurable
  holo k := by rw [rep_sub]; exact (P.holo k).sub (Q.holo k)

variable (P Q : CompositionCauchy.Field) (he : δ ≤ 1/10)

private theorem delta_coeff (q : ℕ) (k : ℝ) :
    (delta P Q).coeff he q k = P.coeff he q k - Q.coeff he q k := by
  ext y : 1
  have hz := profile_inside he y.property
  have hp := (P.holo k).analyticAt (isOpen_interior.mem_nhds hz)
  have hq := (Q.holo k).analyticAt (isOpen_interior.mem_nhds hz)
  simp only [Field.coeff_apply, Field.hat, delta, rep_sub, sub_apply,
    iteratedDeriv_sub hp.contDiffAt hq.contDiffAt, sub_div]

theorem coeff_dist (q : ℕ) (k : ℝ) :
    dist (CompositionFirst.coeff P he q k) (CompositionFirst.coeff Q he q k) ≤
      (8 * (40 / 3 : ℝ)^q) * dist (P.data k) (Q.data k) := by
  have h : CompositionFirst.coeff P he q k - CompositionFirst.coeff Q he q k =
      CompositionFirst.coeff (delta P Q) he q k := by
    apply VerticalJet.ext
    intro i
    rw [map_sub]
    fin_cases i
    · exact (delta_coeff P Q he q k).symm
    · change ((q:ℂ)+1) • P.coeff he (q+1) k - ((q:ℂ)+1) • Q.coeff he (q+1) k =
        ((q:ℂ)+1) • (delta P Q).coeff he (q+1) k
      rw [delta_coeff,smul_sub]
  rw [dist_eq_norm,h,dist_eq_norm]
  exact CompositionFirst.norm_coeff (delta P Q) he q k

end Coefficients

namespace Path
variable (P Q : Path I) (he : δ ≤ 1/10)

theorem eval_eq (k : ℝ) (t : I) : (P.field t).data k = (P.raw k).curry t := by
  ext z : 1
  exact (P.agrees k t z).symm

theorem integrable (t : I) : Integrable (P.field t).ψ mixed := by
  have h (k : ℝ) : ‖(P.field t).ψ k‖ ≤ ‖P.raw k‖ := by
    rw [Real.norm_of_nonneg ((P.field t).ψ_nonneg k)]
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun z => ?_
    rw [← P.agrees k t z]
    exact (P.raw k).norm_coe_le_norm (t,z)
  exact P.mem.norm.mono' (P.field t).ψ_measurable.aestronglyMeasurable (ae_of_all _ h)

/-- The Taylor coefficient is a path in the first jet space. -/
def coefficient (q : ℕ) (k : ℝ) : C(I,Jet (profile δ) 1) where
  toFun t := CompositionFirst.coeff (P.field t) he q k
  continuous_toFun := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
    have h := ((P.raw k).curry.continuous.tendsto t).dist
      (tendsto_const_nhds (x := (P.raw k).curry t))
    have h' := h.const_mul (8 * (40 / 3 : ℝ)^q)
    rw [dist_self,mul_zero] at h'
    apply squeeze_zero (fun _ => dist_nonneg) _ h'
    intro u
    simpa only [P.eval_eq] using coeff_dist (P.field u) (P.field t) he q k

theorem norm_coefficient (q : ℕ) (k : ℝ) :
    ‖P.coefficient he q k‖ ≤ (8 * (40 / 3 : ℝ)^q) * ‖P.raw k‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
  refine (CompositionFirst.norm_coeff (P.field t) he q k).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun z => ?_
  rw [← P.agrees k t z]
  exact (P.raw k).norm_coe_le_norm (t,z)

theorem coeff_integrable (q : ℕ) : Integrable (P.coefficient he q) mixed := by
  let : MeasurableSpace (Jet (profile δ) 1) := borel _
  let : BorelSpace (Jet (profile δ) 1) := ⟨rfl⟩
  have hm : Measurable (P.coefficient he q) := ContinuousMap.measurable_iff_eval.mpr
    (fun t => (CompositionFirst.measurable_coeff (P.field t) he q).measurable)
  exact (P.mem.norm.const_mul _).mono' hm.aestronglyMeasurable
    (ae_of_all _ (P.norm_coefficient he q))

def seed (q : ℕ) : Space I (profile δ) := (P.coeff_integrable he q).toL1 _

theorem seed_ae (q : ℕ) : P.seed he q =ᵐ[mixed] P.coefficient he q :=
  (P.coeff_integrable he q).coeFn_toL1

theorem norm_seed (q : ℕ) :
    ‖P.seed he q‖ ≤ (8 * (40 / 3 : ℝ)^q) * ‖P.data‖ := by
  rw [L1.norm_eq_integral_norm,L1.norm_eq_integral_norm,← integral_const_mul]
  refine integral_mono_ae (L1.integrable_coeFn _).norm
    ((L1.integrable_coeFn _).norm.const_mul _) ?_
  filter_upwards [P.seed_ae he q, P.mem.coeFn_toL1] with k hk ht
  rw [hk,data,ht]
  exact P.norm_coefficient he q k

theorem dist_seed (q : ℕ) :
    dist (P.seed he q) (Q.seed he q) ≤ (8 * (40 / 3 : ℝ)^q) * dist P.data Q.data := by
  rw [L1.dist_eq_integral_dist,L1.dist_eq_integral_dist,← integral_const_mul]
  simp only [dist_eq_norm]
  refine integral_mono_ae ((L1.integrable_coeFn _).sub (L1.integrable_coeFn _)).norm
    (((L1.integrable_coeFn _).sub (L1.integrable_coeFn _)).norm.const_mul _) ?_
  filter_upwards [P.seed_ae he q, Q.seed_ae he q, P.mem.coeFn_toL1,
    Q.mem.coeFn_toL1] with k hk hk' ht ht'
  rw [hk,hk',data,data,ht,ht']
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
  rw [sub_apply,← dist_eq_norm]
  refine (coeff_dist (P.field t) (Q.field t) he q k).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [dist_eq_norm]
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun z => ?_
  rw [sub_apply,← P.agrees k t z,← Q.agrees k t z]
  exact (P.raw k - Q.raw k).norm_coe_le_norm (t,z)

end Path


section Product

variable {E : Set ℝ} [CompactSpace E]

/-- Evaluation of the full mixed-frequency sum, without dropping atoms. -/
theorem norm_sum (v : Space I E) (x : ℝ) : ‖synth mixed v x‖ ≤ ‖v‖ := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  rw [L1.norm_eq_integral_norm]
  simp only [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]

def sumAt (x : ℝ) : Space I E →L[ℂ] C(I,Jet E 1) :=
  LinearMap.mkContinuous
    { toFun := fun v => synth mixed v x
      map_add' := by
        intro a b
        have ia := Push.integrable_phase (S := fun k => k) (L1.integrable_coeFn a)
          measurable_id x
        have ib := Push.integrable_phase (S := fun k => k) (L1.integrable_coeFn b)
          measurable_id x
        unfold synth
        rw [← integral_add ia ib]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add a b] with k hk
        simp only [hk,Pi.add_apply,smul_add]
      map_smul' := by
        intro c a
        rw [RingHom.id_apply]
        unfold synth
        rw [← integral_smul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c a] with k hk
        rw [hk,Pi.smul_apply,smul_comm] }
    1 (fun v => by rw [one_mul]; exact norm_sum v x)

theorem sumAt_eq (x : ℝ) (v : Space I E) : sumAt (I := I) (E := E) x v = synth mixed v x := rfl

theorem sumAt_injective {u v : Space I E} (h : ∀ x, sumAt (I := I) (E := E) x u = sumAt (I := I) (E := E) x v) : u = v :=
  Lp.ext (synth_injective_ae (L1.integrable_coeFn u) (L1.integrable_coeFn v) (funext h))

def pointProd (a b : C(I,Jet E 1)) : C(I,Jet E 1) :=
  ⟨fun t => prodCLM E 1 (a t) (b t), by fun_prop⟩

theorem norm_pointProd (a b : C(I,Jet E 1)) : ‖pointProd a b‖ ≤ ‖a‖ * ‖b‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
  exact (SourceShear.prod_one (a t) (b t)).trans (mul_le_mul
    (a.norm_coe_le_norm _) (b.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))

def pointBilin : C(I,Jet E 1) →L[ℂ] C(I,Jet E 1) →L[ℂ] C(I,Jet E 1) :=
  IsBoundedBilinearMap.toContinuousLinearMap (f := Function.uncurry pointProd)
    { add_left := by
        intro a b c
        ext t : 1
        exact (prodCLM E 1).map_add₂ (a t) (b t) (c t)
      smul_left := by
        intro r a b
        ext t : 1
        exact (prodCLM E 1).map_smul₂ r (a t) (b t)
      add_right := by
        intro a b c
        ext t : 1
        exact (prodCLM E 1 (a t)).map_add (b t) (c t)
      smul_right := by
        intro r a b
        ext t : 1
        exact (prodCLM E 1 (a t)).map_smul r (b t)
      bound := ⟨1,zero_lt_one, fun a b => by rw [one_mul]; exact norm_pointProd a b⟩ }

set_option maxHeartbeats 650000 in
theorem exists_mul (a b : Space I E) :
    ∃ c : Space I E, ‖c‖ ≤ ‖a‖ * ‖b‖ ∧ ∀ x, sumAt (I := I) (E := E) x c =
      pointBilin (I := I) (E := E) (sumAt (I := I) (E := E) x a)
        (sumAt (I := I) (E := E) x b) := by
  have ha := L1.integrable_coeFn a
  have hb := L1.integrable_coeFn b
  let M := fun z : ℝ × ℝ => pointBilin (I := I) (E := E) (a z.1) (b z.2)
  have hi : Integrable M (mixed.prod mixed) :=
    ha.op_fst_snd (op := fun u v => pointBilin (I := I) (E := E) u v) (by fun_prop) ⟨1,fun u v => by rw [one_mul]; exact norm_pointProd u v⟩ hb
  obtain ⟨H,hH,ht,hp⟩ := Push.push (μ := mixed.prod mixed) (ν := mixed)
    (S := fun z : ℝ × ℝ => z.1+z.2) measurable_add Wiener.mixed_conv_ac hi
  refine ⟨hH.toL1 _,?_,?_⟩
  · have hH' : (∫ k, ‖H k‖ ∂mixed) ≤ ∫ z, ‖M z‖ ∂mixed.prod mixed := by
      simpa only [preimage_univ,setIntegral_univ,coe_normSeminorm] using
        hp (normSeminorm ℝ _) continuous_norm univ MeasurableSet.univ
    rw [L1.norm_eq_integral_norm,L1.norm_eq_integral_norm a,L1.norm_eq_integral_norm b,
      ← integral_prod_mul]
    refine (le_of_eq (integral_congr_ae ?_)).trans (hH'.trans
      (integral_mono hi.norm (ha.norm.mul_prod hb.norm) (fun z => norm_pointProd _ _)))
    filter_upwards [hH.coeFn_toL1] with k hk
    rw [hk]
  intro x
  have he := ht (fun k => Complex.exp (↑(k*x) * Complex.I)) (by fun_prop)
    (fun k => (Complex.norm_exp_ofReal_mul_I (k*x)).le)
  simp only [sumAt_eq,synth]
  refine Eq.trans ?_ (he.symm.trans ?_)
  · apply integral_congr_ae
    filter_upwards [hH.coeFn_toL1] with k hk
    rw [hk]
  refine Eq.trans ?_ (integral_prod_bilin (pointBilin (I := I) (E := E))
    (Push.integrable_phase (S := fun k => k) ha measurable_id x)
    (Push.integrable_phase (S := fun k => k) hb measurable_id x))
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  simp only [M, add_mul, Complex.ofReal_add, Complex.exp_add, map_smul, mul_smul]
  rw [smul_comm]
  rfl

def mul (a b : Space I E) : Space I E := (exists_mul a b).choose

theorem norm_mul (a b : Space I E) : ‖mul a b‖ ≤ ‖a‖ * ‖b‖ :=
  (exists_mul a b).choose_spec.1

theorem sumAt_mul (a b : Space I E) (x : ℝ) :
    sumAt (I := I) (E := E) x (mul a b) =
      pointBilin (I := I) (E := E) (sumAt (I := I) (E := E) x a)
        (sumAt (I := I) (E := E) x b) :=
  (exists_mul a b).choose_spec.2 x

def convolution : Space I E →L[ℂ] Space I E →L[ℂ] Space I E :=
  IsBoundedBilinearMap.toContinuousLinearMap (f := Function.uncurry mul)
    { add_left := by
        intro a b c
        apply sumAt_injective
        intro x
        simp only [Function.uncurry,sumAt_mul,map_add,add_apply]
      smul_left := by
        intro c a b
        apply sumAt_injective
        intro x
        simp only [Function.uncurry,sumAt_mul,map_smul,smul_apply]
      add_right := by
        intro a b c
        apply sumAt_injective
        intro x
        simp only [Function.uncurry,sumAt_mul,map_add]
      smul_right := by
        intro c a b
        apply sumAt_injective
        intro x
        simp only [Function.uncurry,sumAt_mul,map_smul]
      bound := ⟨1,zero_lt_one,fun a b => by rw [one_mul]; exact norm_mul a b⟩ }

end Product


section Power

variable {E : Set ℝ} [CompactSpace E]

/-- The coefficient is the zeroth power, so no auxiliary unit or artificial
zero Fourier mode is introduced. -/
def power (z a : Space I E) : ℕ → Space I E
  | 0 => a
  | n+1 => convolution (I := I) (E := E) (power z a n) z

theorem norm_power (z a : Space I E) (n : ℕ) :
    ‖power z a n‖ ≤ ‖a‖ * ‖z‖^n := by
  induction n with
  | zero => simp [power]
  | succ n ih =>
    rw [pow_succ,← mul_assoc]
    exact (norm_mul (power z a n) z).trans
      (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

theorem power_tendsto {X : Type*} {l : Filter X} {z a : X → Space I E}
    {z₀ a₀ : Space I E} (hz : Tendsto z l (𝓝 z₀)) (ha : Tendsto a l (𝓝 a₀)) (n : ℕ) :
    Tendsto (fun i => power (z i) (a i) n) l (𝓝 (power z₀ a₀ n)) := by
  induction n with
  | zero => exact ha
  | succ n ih =>
    have hc : Continuous (fun p : Space I E × Space I E =>
        convolution (I := I) (E := E) p.1 p.2) := by fun_prop
    simp only [power]
    have h := (hc.tendsto (power z₀ a₀ n,z₀)).comp (ih.prodMk_nhds hz)
    simp only [Function.comp_def] at h
    exact h

def eval (x : ℝ) (t : I) (y : E) : Space I E →L[ℂ] ℂ :=
  (coordCLM E 1 0 y).comp ((ContinuousMap.evalCLM ℂ t).comp (sumAt (I := I) (E := E) x))

theorem eval_eq (x : ℝ) (t : I) (y : E) (v : Space I E) :
    eval x t y v = synth mixed (CompositionFirst.part 0 (fun k => v k t)) x y := by
  unfold CompositionFirst.part
  rw [synth_map _ (SourceShear.eval_int (L1.integrable_coeFn v) t)]
  have hs := synth_map (ContinuousMap.evalCLM ℂ (M := Jet E 1) t) (L1.integrable_coeFn v) x
  change _ = coord E 1 0 (synth mixed (fun k => ContinuousMap.evalCLM ℂ t (v k)) x) y
  rw [hs]
  rfl

theorem norm_eval (x : ℝ) (t : I) (y : E) (v : Space I E) :
    ‖eval x t y v‖ ≤ ‖v‖ :=
  (norm_coordCLM_le E 1 0 y _).trans (((synth mixed v x).norm_coe_le_norm t).trans
    (norm_sum v x))

theorem eval_power (x : ℝ) (t : I) (y : E) (z a : Space I E) (n : ℕ) :
    eval x t y (power z a n) = eval x t y a * eval x t y z ^ n := by
  induction n with
  | zero => simp [power]
  | succ n ih =>
    rw [pow_succ,← mul_assoc,← ih]
    change coordCLM E 1 0 y (sumAt (I := I) (E := E) x (mul (power z a n) z) t) = _
    rw [sumAt_mul]
    exact coordCLM_zero_prod E 1 y _ _

end Power

namespace Path

variable (P : Path I) (he : δ ≤ 1/10) (z : Space I (profile δ))

theorem eval_seed (x : ℝ) (t : I) (y : profile δ) (q : ℕ) :
    eval x t y (P.seed he q) =
      ∫ k, Complex.exp (↑(k*x) * Complex.I) * (P.field t).coeff he q k y ∂mixed := by
  rw [LateExteriorLimit.eval_eq]
  let f := CompositionFirst.part 0 (fun k => P.seed he q k t)
  have hf : Integrable f mixed := (coord (profile δ) 1 0).integrable_comp
    (SourceShear.eval_int (L1.integrable_coeFn (P.seed he q)) t)
  change ContinuousMap.evalCLM ℂ y (synth mixed f x) = _
  rw [← synth_map (ContinuousMap.evalCLM ℂ y) hf]
  unfold f CompositionFirst.part synth
  apply integral_congr_ae
  filter_upwards [P.seed_ae he q] with k hk
  rw [hk]
  rfl

def term (q : ℕ) : Space I (profile δ) := power z (P.seed he q) q

theorem term_bound (hz : ‖z‖ ≤ 1/32) (q : ℕ) :
    ‖P.term he z q‖ ≤ (8 * ‖P.data‖) * (5/12:ℝ)^q := by
  refine (norm_power z (P.seed he q) q).trans ?_
  refine (mul_le_mul (P.norm_seed he q)
    (pow_le_pow_left₀ (norm_nonneg _) hz q) (by positivity) (by positivity)).trans_eq ?_
  rw [show (5/12:ℝ) = 40/3 * (1/32) by norm_num,mul_pow]
  ring

def compose : Space I (profile δ) := ∑' q, P.term he z q

theorem hasSum (hz : ‖z‖ ≤ 1/32) : HasSum (P.term he z) (P.compose he z) :=
  (Summable.of_norm_bounded ((summable_geometric_of_lt_one
    (by norm_num : (0:ℝ) ≤ 5/12) (by norm_num)).mul_left (8 * ‖P.data‖))
    (P.term_bound he z hz)).hasSum

/-- Identification in physical variables at every time, not only almost
every time. The vertical perturbation fits inside the Cauchy radius. -/
theorem eval_compose (hz : ‖z‖ ≤ 1/32) (x : ℝ) (t : I) (y : profile δ) :
    eval x t y (P.compose he z) =
      (P.field t).value mixed x ((y:ℂ) + eval x t y z) := by
  have h := (eval x t y).hasSum (P.hasSum he z hz)
  have heq (q : ℕ) : eval x t y (P.term he z q) =
      (∫ k, Complex.exp (↑(k*x) * Complex.I) * (P.field t).coeff he q k y ∂mixed)
      * eval x t y z ^ q := by
    rw [term,eval_power,eval_seed]
  simp only [heq] at h
  exact h.unique ((P.field t).taylor (P.integrable t) he x y
    (((norm_eval x t y z).trans hz).trans_lt (by norm_num)))

theorem represents (hz : ‖z‖ ≤ 1/32) (t : I) :
    CompositionFirst.Represents (P.field t) mixed (fun k => z k t)
      (fun k => P.compose he z k t) := by
  intro x y
  rw [← LateExteriorLimit.eval_eq,← LateExteriorLimit.eval_eq]
  exact P.eval_compose he z hz x t y

variable {X : Type*} {l : Filter X} {R : X → Path I} {P₀ : Path I}
  {Z : X → Space I (profile δ)} {z₀ : Space I (profile δ)}

theorem seed_tendsto (h : Tendsto (fun i => (R i).data) l (𝓝 P₀.data)) (q : ℕ) :
    Tendsto (fun i => (R i).seed he q) l (𝓝 (P₀.seed he q)) := by
  rw [tendsto_iff_dist_tendsto_zero] at h ⊢
  have hg := h.const_mul (8 * (40 / 3 : ℝ)^q)
  rw [mul_zero] at hg
  exact squeeze_zero (fun _ => dist_nonneg) (fun i => (R i).dist_seed P₀ he q) hg

/-- Strong convergence under simultaneous perturbations of the data,
the extended clock and the graph. No estimates uniform in the strip
scales are required here. -/
theorem compose_tendsto (h : Tendsto (fun i => (R i).data) l (𝓝 P₀.data))
    (hz : Tendsto Z l (𝓝 z₀)) (hs : ∀ᶠ i in l, ‖Z i‖ ≤ 1/32) :
    Tendsto (fun i => (R i).compose he (Z i)) l (𝓝 (P₀.compose he z₀)) := by
  refine tendsto_tsum_of_dominated_convergence
    (f := fun i q => (R i).term he (Z i) q) (g := P₀.term he z₀)
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 5/12)
      (by norm_num)).mul_left (8 * (‖P₀.data‖ + 1))) ?_ ?_
  · intro q
    exact power_tendsto hz (seed_tendsto he h q) q
  filter_upwards [hs,h.norm.eventually (gt_mem_nhds (lt_add_one _))] with i hi hb
  intro q
  refine ((R i).term_bound he (Z i) hi q).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb.le (by norm_num)) (by positivity)

end Path



section Projection
variable {E : Set ℝ} [CompactSpace E]

/-- This projection never acts on the inputs to a product. -/
def project (v : Space I E) : Space I E :=
  ((L1.integrable_coeFn v).indicator (measurableSet_singleton (0:ℝ)).compl).toL1 _

theorem project_ae (v : Space I E) : project v =ᵐ[mixed] Mixed.nonzero v :=
  ((L1.integrable_coeFn v).indicator (measurableSet_singleton (0:ℝ)).compl).coeFn_toL1

theorem project_zero (v : Space I E) : project v 0 = 0 := by
  simpa using (Mixed.ae_mixed_iff.mp (project_ae v)).2 0

theorem dist_project (u v : Space I E) : dist (project u) (project v) ≤ dist u v := by
  rw [L1.dist_eq_integral_dist,L1.dist_eq_integral_dist]
  simp only [dist_eq_norm]
  refine integral_mono_ae ((L1.integrable_coeFn _).sub (L1.integrable_coeFn _)).norm
    ((L1.integrable_coeFn _).sub (L1.integrable_coeFn _)).norm ?_
  filter_upwards [project_ae u,project_ae v] with k hu hv
  rw [hu,hv]
  by_cases h : k = 0
  · simp [h]
  rw [Mixed.nonzero_apply _ h,Mixed.nonzero_apply _ h]

theorem project_continuous : Continuous (project : Space I E → Space I E) :=
  (LipschitzWith.of_dist_le_mul (K := 1) (fun u v => by simpa using dist_project u v)).continuous

/-- The two descriptions of the vertical domain use different endpoints
syntactically. Transport the entire jet path along their equality. -/
def Path.onGraph (P : Path I) (he : δ ≤ 1/10) (hE : E = profile δ)
    (z : Space I E) : Space I E := by
  subst E
  exact P.compose he z

theorem Path.eval_onGraph (P : Path I) (he : δ ≤ 1/10) (hE : E = profile δ)
    (z : Space I E) (hz : ‖z‖ ≤ 1/32) (x : ℝ) (t : I) (y : E) :
    eval x t y (P.onGraph he hE z) =
      (P.field t).value mixed x ((y:ℂ) + eval x t y z) := by
  subst E
  exact P.eval_compose he z hz x t y

theorem Path.onGraph_tendsto (he : δ ≤ 1/10) (hE : E = profile δ)
    {X : Type*} {l : Filter X} {R : X → Path I} {P : Path I}
    {Z : X → Space I E} {z : Space I E}
    (h : Tendsto (fun i => (R i).data) l (𝓝 P.data))
    (hz : Tendsto Z l (𝓝 z)) (hs : ∀ᶠ i in l, ‖Z i‖ ≤ 1/32) :
    Tendsto (fun i => (R i).onGraph he hE (Z i)) l (𝓝 (P.onGraph he hE z)) := by
  subst E
  exact Path.compose_tendsto he h hz hs

end Projection

open Weighted (Front both)
open scoped Gsqg.GraphFront

variable {F : Front} (he : F.ε ≤ 1/10) (P R : Path I)
    (z b : Space I (both F))

/-- The exterior part of (st:N) before removing the output atom. P denotes
the smooth truncated potential Ψ₀^♯, R the sum Ψ₀^♯+Ψ₁. Both include ν⁻¹,
the stretch and the extended clock. Here z is the entire graph Z₀+z and
b is the slow background. -/
def full : Space I (both F) :=
  R.onGraph he (KernelProfile.both_eq F) z -
    P.onGraph he (KernelProfile.both_eq F) b

def physical (x : ℝ) (t : I) (y : both F) :=
  (R.field t).value mixed x ((y:ℂ) + eval x t y z) -
    (P.field t).value mixed x ((y:ℂ) + eval x t y b)

include he in
theorem shifted_mem (hz : ‖z‖ ≤ 1/32) (x : ℝ) (t : I) (y : both F) :
    (y:ℂ) + eval x t y z ∈ discs := by
  have hy : (y:ℝ) ∈ profile F.ε := by rw [← KernelProfile.both_eq F]; exact y.property
  apply disc_inclusion he hy
  rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left]
  exact ((norm_eval x t y z).trans hz).trans (by norm_num)

theorem eval_full (hz : ‖z‖ ≤ 1/32) (hb : ‖b‖ ≤ 1/32) (x : ℝ) (t : I) (y : both F) :
    eval x t y (full he P R z b) = physical P R z b x t y := by
  rw [full,map_sub,Path.eval_onGraph _ _ _ _ hz,Path.eval_onGraph _ _ _ _ hb]
  rfl

/-- The term in the selected, nonzero output equation. -/
def source : Space I (both F) := project (full he P R z b)

theorem source_zero : source he P R z b 0 = 0 := project_zero _

theorem source_ae : source he P R z b =ᵐ[mixed] Mixed.nonzero (full he P R z b) :=
  project_ae _

/-- Match any integrable construction at a fixed time, for instance the
one produced by the weighted estimates for T₆ and T₇. -/
theorem source_slice (hz : ‖z‖ ≤ 1/32) (hb : ‖b‖ ≤ 1/32) (t : I)
    {f : ℝ → Jet (both F) 1} (hf : Integrable f mixed)
    (h : ∀ x (y : both F), coordCLM (both F) 1 0 y (synth mixed f x) =
      physical P R z b x t y) :
    (fun k => source he P R z b k t) =ᵐ[mixed] Mixed.nonzero f := by
  have hi := SourceShear.eval_int (L1.integrable_coeFn (full he P R z b)) t
  have ha : (fun k => full he P R z b k t) =ᵐ[mixed] f := by
    apply synth_injective_ae hi hf
    funext x
    apply coord_zero_injective _ _ (GraphFront.both_local F) (GraphFront.unique_diff F)
    rw [← synth_map _ hi]
    exact ContinuousMap.ext fun y => (LateExteriorLimit.eval_eq x t y (full he P R z b)).symm.trans
      ((eval_full he P R z b hz hb x t y).trans (h x y).symm)
  filter_upwards [source_ae he P R z b,ha] with k hk hv
  rw [hk]
  by_cases h₀ : k = 0
  · simp [h₀]
  rw [Mixed.nonzero_apply _ h₀,Mixed.nonzero_apply _ h₀,hv]

variable {X : Type*} {l : Filter X} {A B : X → Path I} {P₀ R₀ : Path I}
    {Z U : X → Space I (both F)} {z₀ b₀ : Space I (both F)}

/-- §5.11 Step 3(b), exterior contribution to N′. The result holds even
before restricting to |k| ≤ K. It uses the full L¹(d𝔪; C(I,C¹(E))) topology. -/
theorem source_tendsto
    (ha : Tendsto (fun i => (A i).data) l (𝓝 P₀.data))
    (hr : Tendsto (fun i => (B i).data) l (𝓝 R₀.data))
    (hz : Tendsto Z l (𝓝 z₀)) (hb : Tendsto U l (𝓝 b₀))
    (hs : ∀ᶠ i in l, ‖Z i‖ ≤ 1/32) (hu : ∀ᶠ i in l, ‖U i‖ ≤ 1/32) :
    Tendsto (fun i => source he (A i) (B i) (Z i) (U i)) l
      (𝓝 (source he P₀ R₀ z₀ b₀)) := by
  have hE := KernelProfile.both_eq F
  have h := (Path.onGraph_tendsto he hE hr hz hs).sub (Path.onGraph_tendsto he hE ha hb hu)
  exact (project_continuous.tendsto _).comp h

end Gsqg.LateExteriorLimit

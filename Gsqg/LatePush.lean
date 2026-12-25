module

public import Gsqg.StarProduct
public import Gsqg.Multilinear
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic

@[expose] public section

/-!
# Pushforward of the late graph terms in the unweighted path norm

The argument applies in particular to order-one vertical jets. The inputs
already contain their horizontal slot weights. The kernel divides them
out at the time of evaluation. All integer atoms remain in the product
measure and in the output. We first build one fixed contraction for
frequency addition, then vary the mode kernels before applying it.
-/

noncomputable section
open Set Filter MeasureTheory Function
open scoped Topology
namespace Gsqg.LatePush
open Mixed (mixed)
open StarProduct (synth synth_injective_ae)

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

abbrev tuples (n : ℕ) := Measure.pi (fun _ : Fin n => mixed)

abbrev Space (I : Set ℝ) [CompactSpace I] (E : Type*) [NormedAddCommGroup E] :=
  ℝ →₁[mixed] C(I,E)

section Addition

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S : Ω → ℝ}

public def test (hS : Measurable S) (x : ℝ) : (Ω →₁[μ] E) →ₗ[ℂ] E where
  toFun f := ∫ k, Complex.exp (↑(S k * x) * Complex.I) • f k ∂μ
  map_add' f g := by
    rw [← integral_add (Push.integrable_phase (L1.integrable_coeFn f) hS x)
      (Push.integrable_phase (L1.integrable_coeFn g) hS x)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add f g] with k hk
    rw [hk, Pi.add_apply, smul_add]
  map_smul' c f := by
    rw [RingHom.id_apply, ← integral_smul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c f] with k hk
    rw [hk, Pi.smul_apply, smul_comm]

public theorem sum_meas : Measurable (fun k : Fin n → ℝ => ∑ i, k i) := by fun_prop

variable [CompleteSpace E]

public theorem exists_addition (f : (Fin n → ℝ) →₁[tuples n] E) :
    ∃ g : ℝ →₁[mixed] E, ‖g‖ ≤ ‖f‖ ∧
      ∀ x, test (S := fun k => k) measurable_id x g = test sum_meas x f := by
  obtain ⟨g, hg, ht, hb⟩ := Push.push sum_meas (Push.mixed_frequency.map_sum_ac n)
    (L1.integrable_coeFn f)
  refine ⟨hg.toL1 g, ?_, ?_⟩
  · rw [L1.norm_of_fun_eq_integral_norm, L1.norm_eq_integral_norm]
    simpa only [preimage_univ, setIntegral_univ, coe_normSeminorm] using
      hb (normSeminorm ℝ _) continuous_norm univ MeasurableSet.univ
  intro x
  let φ := fun k : ℝ => Complex.exp (↑(k*x) * Complex.I)
  refine Eq.trans ?_ (ht φ (by unfold φ; fun_prop)
    (fun k => (Complex.norm_exp_ofReal_mul_I (k*x)).le)).symm
  apply integral_congr_ae
  filter_upwards [hg.coeFn_toL1] with k hk
  exact congrArg (fun y => φ k • y) hk

public theorem test_ext {f g : ℝ →₁[mixed] E}
    (h : ∀ x, test (S := fun k => k) measurable_id x f =
      test (S := fun k => k) measurable_id x g) : f = g :=
  Lp.ext <| synth_injective_ae (L1.integrable_coeFn f) (L1.integrable_coeFn g) (funext h)

/-- Frequency addition acts by a contraction on the whole product L¹ space. -/
def addition : ((Fin n → ℝ) →₁[tuples n] E) →L[ℂ] (ℝ →₁[mixed] E) :=
  LinearMap.mkContinuous
    { toFun := fun f => (exists_addition f).choose
      map_add' := fun f g => test_ext fun x => by
        rw [(exists_addition (f+g)).choose_spec.2, map_add, map_add,
          (exists_addition f).choose_spec.2, (exists_addition g).choose_spec.2]
      map_smul' := fun c f => test_ext fun x => by
        rw [RingHom.id_apply, (exists_addition (c • f)).choose_spec.2, map_smul, map_smul,
          (exists_addition f).choose_spec.2] }
    1 (fun f => by rw [one_mul]; exact (exists_addition f).choose_spec.1)

theorem addition_norm : ‖addition (n := n) (E := E)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun f => by rw [one_mul]; exact (exists_addition f).choose_spec.1)

theorem addition_apply {f : (Fin n → ℝ) → E} (hf : Integrable f (tuples n)) (x : ℝ) :
    synth mixed (addition (hf.toL1 f)) x =
      ∫ k, Complex.exp (↑((∑ i, k i)*x) * Complex.I) • f k ∂tuples n := by
  refine ((exists_addition (hf.toL1 f)).choose_spec.2 x).trans (integral_congr_ae ?_)
  filter_upwards [hf.coeFn_toL1] with k hk
  exact congrArg (fun y => Complex.exp (↑((∑ i, k i)*x) * Complex.I) • y) hk

end Addition

structure Kernel (I : Set ℝ) [CompactSpace I] (n : ℕ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E] where
  pos : 0 < n
  A : (Fin n → ℝ) → I → MultilinearMap (RingHom.id ℂ) (fun _ : Fin n => E) E
  joint : Continuous (fun z : ((Fin n → ℝ) × I) × (Fin n → E) => A z.1.1 z.1.2 z.2)
  C : ℝ
  nonneg : 0 ≤ C
  bound : ∀ k t u, ‖A k t u‖ ≤ C * ∏ i, ‖u i‖

namespace Kernel

variable {I : Set ℝ} [CompactSpace I] (a : Kernel I n E)

def fiber (k : Fin n → ℝ) (u : Fin n → C(I,E)) : C(I,E) :=
  ⟨fun t => a.A k t (fun i => u i t),
    a.joint.comp ((continuous_const.prodMk continuous_id).prodMk
      (continuous_pi (fun i => (u i).continuous)))⟩

theorem fiber_continuous :
    Continuous (fun z : (Fin n → ℝ) × (Fin n → C(I,E)) => a.fiber z.1 z.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact a.joint.comp ((continuous_fst.fst.prodMk continuous_snd).prodMk
    (continuous_pi fun i => ((continuous_apply i).comp continuous_fst.snd).eval continuous_snd))

theorem fiber_bound (k : Fin n → ℝ) (u : Fin n → C(I,E)) :
    ‖a.fiber k u‖ ≤ a.C * ∏ i, ‖u i‖ := by
  refine (ContinuousMap.norm_le _ (mul_nonneg a.nonneg (by positivity))).mpr (fun t => ?_)
  exact (a.bound k t (fun i => u i t)).trans (mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => (u i).norm_coe_le_norm t)) a.nonneg)

def input (f : Fin n → Space I E) (k : Fin n → ℝ) : C(I,E) :=
  a.fiber k (fun i => f i (k i))

omit [NormedSpace ℂ E] in
private theorem measurable_tuple (f : Fin n → Space I E) :
    AEStronglyMeasurable (fun k : Fin n → ℝ => fun i => f i (k i)) (tuples n) := by
  let g := fun i : Fin n => fun x : C(I,E) => fun j : Fin n => if i = j then x else 0
  have hc (i : Fin n) : Continuous (g i) := by
    apply continuous_pi
    intro j
    by_cases h : i = j <;> simp [g,h,continuous_id',continuous_const]
  have he (k : Fin n → ℝ) : (fun i => f i (k i)) = ∑ i, g i (f i (k i)) := by
    ext j
    simp [Finset.sum_apply,g]
  rw [funext he]
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    (hc i).comp_aestronglyMeasurable ((Lp.aestronglyMeasurable (f i)).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => mixed) i))

theorem integrable (f : Fin n → Space I E) : Integrable (a.input f) (tuples n) := by
  have hi := (Integrable.fintype_prod (fun i => (L1.integrable_coeFn (f i)).norm)).const_mul a.C
  exact hi.mono' (a.fiber_continuous.comp_aestronglyMeasurable
    (continuous_id.aestronglyMeasurable.prodMk (measurable_tuple f)))
    (ae_of_all _ fun k => a.fiber_bound k _)

def lifted (f : Fin n → Space I E) : (Fin n → ℝ) →₁[tuples n] C(I,E) :=
  (a.integrable f).toL1 (a.input f)

theorem lifted_bound (f : Fin n → Space I E) : ‖a.lifted f‖ ≤ a.C * ∏ i, ‖f i‖ := by
  rw [lifted,L1.norm_of_fun_eq_integral_norm]
  have hi := (Integrable.fintype_prod (fun i => (L1.integrable_coeFn (f i)).norm)).const_mul a.C
  refine (integral_mono (a.integrable f).norm hi (fun k => a.fiber_bound k _)).trans_eq ?_
  simp_rw [L1.norm_eq_integral_norm]
  rw [integral_const_mul,integral_fintype_prod_eq_prod (E := fun _ => ℝ)
    (μ := fun _ : Fin n => mixed) (fun i k => ‖f i k‖)]

omit [NormedSpace ℂ E] in
private theorem raw_update (f : Fin n → Space I E) (i : Fin n) (u : Space I E)
    (k : Fin n → ℝ) (t : I) :
    (fun j => update f i u j (k j) t) =
      update (fun j => f j (k j) t) i (u (k i) t) := by
  funext j
  by_cases h : j = i <;> simp [h]

theorem lifted_add (f : Fin n → Space I E) (i : Fin n) (u v : Space I E) :
    a.lifted (update f i (u+v)) = a.lifted (update f i u) + a.lifted (update f i v) := by
  apply Lp.ext
  refine (a.integrable _).coeFn_toL1.trans ?_
  refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
  filter_upwards [(a.integrable (update f i u)).coeFn_toL1,
    (a.integrable (update f i v)).coeFn_toL1,
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => mixed) i).ae
      (Lp.coeFn_add u v)] with k hu hv hk
  rw [Pi.add_apply, lifted, lifted, hu, hv]
  apply ContinuousMap.ext
  intro t
  simp only [input, fiber, ContinuousMap.coe_mk, add_apply, raw_update,
    hk, Pi.add_apply, MultilinearMap.map_update_add]

theorem lifted_smul (f : Fin n → Space I E) (i : Fin n) (c : ℂ) (u : Space I E) :
    a.lifted (update f i (c • u)) = c • a.lifted (update f i u) := by
  apply Lp.ext
  refine (a.integrable _).coeFn_toL1.trans ?_
  refine EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
  filter_upwards [(a.integrable (update f i u)).coeFn_toL1,
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => mixed) i).ae
      (Lp.coeFn_smul c u)] with k hu hk
  rw [Pi.smul_apply, lifted, hu]
  apply ContinuousMap.ext
  intro t
  simp only [input, fiber, ContinuousMap.coe_mk, smul_apply, raw_update,
    hk, Pi.smul_apply, MultilinearMap.map_update_smul, RingHom.id_apply]

def multilinear : MultilinearMap (RingHom.id ℂ) (fun _ : Fin n => Space I E)
    ((Fin n → ℝ) →₁[tuples n] C(I,E)) :=
  MultilinearMap.mk' a.lifted a.lifted_add a.lifted_smul

def beforePush : ContinuousMultilinearMap ℂ (fun _ : Fin n => Space I E)
    ((Fin n → ℝ) →₁[tuples n] C(I,E)) :=
  a.multilinear.mkContinuous a.C a.lifted_bound

variable [CompleteSpace E]

def op : ContinuousMultilinearMap ℂ (fun _ : Fin n => Space I E) (Space I E) :=
  addition.compContinuousMultilinearMap a.beforePush

theorem op_norm : ‖a.op‖ ≤ a.C := by
  refine ContinuousMultilinearMap.opNorm_le_bound a.nonneg (fun f => ?_)
  change ‖addition (a.lifted f)‖ ≤ _
  exact ((exists_addition (a.lifted f)).choose_spec.1).trans (a.lifted_bound f)

theorem op_apply (f : Fin n → Space I E) (t : I) (x : ℝ) :
    synth mixed (a.op f) x t = ∫ k, Multilinear.phase ((∑ i, k i)*x) •
      a.A k t (fun i => f i (k i) t) ∂Measure.pi (fun _ : Fin n => mixed) := by
  change synth mixed (addition (a.lifted f)) x t = _
  rw [lifted, addition_apply, ContinuousMap.integral_apply
    (Push.integrable_phase (a.integrable f) sum_meas x)]
  apply integral_congr_ae
  filter_upwards with k
  simp only [Multilinear.phase, mul_comm Complex.I, smul_apply,
    input, fiber, ContinuousMap.coe_mk]

variable {a : Kernel I n E} {b : ℕ → Kernel I n E} {C : ℝ}

omit [CompleteSpace E] in
theorem lifted_limit (h : ∀ j, (b j).C ≤ C)
    (ht : ∀ k (u : Fin n → C(I,E)), Tendsto (fun j => (b j).fiber k u) atTop (𝓝 (a.fiber k u)))
    (f : Fin n → Space I E) :
    Tendsto (fun j => (b j).lifted f) atTop (𝓝 (a.lifted f)) := by
  have hi := (Integrable.fintype_prod (fun i => (L1.integrable_coeFn (f i)).norm)).const_mul C
  have hl := tendsto_integral_of_dominated_convergence (μ := tuples n)
    (F := fun j k => ‖(b j).input f k - a.input f k‖) (f := fun _ => (0 : ℝ))
    (fun k => C * ∏ i, ‖f i (k i)‖ + ‖a.input f k‖)
    (fun j => (((b j).integrable f).sub (a.integrable f)).norm.1)
    (hi.add (a.integrable f).norm)
    (fun j => ae_of_all _ fun k => by
      rw [norm_norm]
      refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
      exact ((b j).fiber_bound k (fun i => f i (k i))).trans
        (mul_le_mul_of_nonneg_right (h j) (by positivity)))
    (ae_of_all _ fun k => tendsto_iff_norm_sub_tendsto_zero.mp (ht k (fun i => f i (k i))))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [lifted, ← Integrable.toL1_sub, L1.norm_of_fun_eq_integral_norm, Pi.sub_apply]
  simpa only [integral_zero] using hl

/-- Strong continuity in the kernel requires no uniform convergence
with respect to the independent frequency variables. -/
theorem limit (h : ∀ j, (b j).C ≤ C)
    (ht : ∀ k (u : Fin n → C(I,E)), Tendsto (fun j => (b j).fiber k u) atTop (𝓝 (a.fiber k u)))
    (f : Fin n → Space I E) :
    Tendsto (fun j => (b j).op f) atTop (𝓝 (a.op f)) :=
  (addition.continuous.tendsto _).comp (lifted_limit h ht f)

end Kernel
end Gsqg.LatePush

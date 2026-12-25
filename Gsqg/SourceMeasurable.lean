module

public import Gsqg.StarProduct
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

@[expose] public section

/-!
# Recovering a jointly measurable source from physical values

At every time the source is a mixed-measure Fourier coefficient in L¹.
Its synthesis at a countable dense set of horizontal points determines
this L¹ class. Lusin–Souslin recovers the measurability of the class from
these physical observations. Approximating by a dense sequence at a
summable rate gives a jointly measurable function with the right class
at *every* parameter, without putting a measure on the parameter space.
-/

noncomputable section
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology ENNReal
namespace Gsqg.SourceMeasurable
open Mixed StarProduct

variable {E : Type*} [NormedAddCommGroup E] {T : Type*} [MeasurableSpace T]

local instance : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩

section Fourier
variable [NormedSpace ℂ E] [CompleteSpace E]

/-- An undetermined horizontal constant affects only the atom at zero. -/
theorem synth_eq_off_zero {f g : ℝ → E} (hf : Integrable f mixed) (hg : Integrable g mixed)
    (u : E) (he : ∀ x, synth mixed f x = synth mixed g x + u) :
    ∀ᵐ k ∂mixed, k ≠ 0 → f k = g k := by
  have hu := integrable_spike mixed_zero u
  have h : synth mixed f = synth mixed (g + spike u) := by
    funext x
    rw [he]
    simp only [synth, Pi.add_apply, smul_add]
    rw [integral_add (Push.integrable_phase (S := fun k => k) hg measurable_id x)
      (Push.integrable_phase (S := fun k => k) hu measurable_id x)]
    congr 1
    refine (integral_spike mixed_zero u).symm.trans (integral_congr_ae ?_)
    filter_upwards with k
    by_cases hk : k = 0
    · simp [hk]
    simp [spike_ne u hk]
  filter_upwards [synth_injective_ae hf (hg.add hu) h] with k hk
  intro hne
  simpa [spike_ne u hne] using hk

omit [CompleteSpace E] in
theorem continuous_synth {f : ℝ → E} (hf : Integrable f mixed) :
    Continuous (synth mixed f) := by
  refine continuous_of_dominated (F := fun x k => Complex.exp (↑(k*x) * Complex.I) • f k)
    (fun x => (Push.integrable_phase hf measurable_id x).1) ?_ hf.norm
    (ae_of_all _ fun k => by fun_prop)
  intro x
  refine ae_of_all _ fun k => ?_
  simp only [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, le_refl]

/-- Observations only involve horizontal real points. -/
def observe (f : ℝ →₁[mixed] E) (n : ℕ) := synth mixed f (denseSeq ℝ n)

omit [CompleteSpace E] in
theorem observe_continuous : Continuous (observe (E := E)) := by
  refine continuous_pi fun n => LipschitzWith.continuous (K := 1) ?_
  refine LipschitzWith.of_dist_le_mul fun f g => ?_
  have hf := L1.integrable_coeFn f
  have hg := L1.integrable_coeFn g
  let x := denseSeq ℝ n
  rw [L1.dist_eq_integral_dist]
  simp only [observe, synth, NNReal.coe_one, one_mul, dist_eq_norm]
  rw [← integral_sub (Push.integrable_phase (S := fun k => k) hf measurable_id x)
    (Push.integrable_phase (S := fun k => k) hg measurable_id x)]
  apply norm_integral_le_of_norm_le (hf.sub hg).norm
  filter_upwards with k
  simp only [← smul_sub, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, Pi.sub_apply, le_refl]

theorem observe_injective : Function.Injective (observe (E := E)) := by
  intro f g he
  have hf := L1.integrable_coeFn f
  have hg := L1.integrable_coeFn g
  exact Lp.ext <| synth_injective_ae hf hg <| (denseRange_denseSeq ℝ).equalizer
    (continuous_synth hf) (continuous_synth hg) he

variable [SecondCountableTopology E]

theorem measurable_class (f : T → ℝ → E) (hf : ∀ t, Integrable (f t) mixed)
    (hm : ∀ x : ℝ, StronglyMeasurable (fun t => synth mixed (f t) x)) :
    StronglyMeasurable (fun t => (hf t).toL1 (f t)) := by
  borelize E
  borelize ↥(ℝ →₁[mixed] E)
  have he := observe_continuous.measurableEmbedding (observe_injective (E := E))
  refine Measurable.stronglyMeasurable (he.measurable_comp_iff.mp ?_)
  refine Measurable.of_eval fun n => ?_
  convert (hm (denseSeq ℝ n)).measurable using 1
  funext t
  change synth mixed ((hf t).toL1 (f t)) _ = synth mixed (f t) _
  unfold synth
  apply integral_congr_ae
  filter_upwards [(hf t).coeFn_toL1] with k hk
  rw [hk]

end Fourier

section Representatives
variable [SecondCountableTopology E]

omit [SecondCountableTopology E] in
private theorem ae_tendsto {v : ℕ → ℝ →₁[mixed] E} {f : ℝ →₁[mixed] E}
    (h : ∀ n, dist f (v n) < (1/2:ℝ)^n) :
    ∀ᵐ k ∂mixed, Tendsto (fun n => v n k) atTop (𝓝 (f k)) := by
  have hs : Summable (fun n => ‖v n - f‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    rw [← dist_eq_norm, dist_comm]
    exact (h n).le
  have ht : ∀ᵐ k ∂mixed, Summable (fun n => ‖(v n - f) k‖) := by
    apply summable_norm_of_tsum_eLpNorm_ne_top (p := 1) le_rfl
    simpa only [Lp.eNorm_def] using tsum_eNorm_ne_top_iff_summable_norm.mpr hs
  filter_upwards [ht, ae_all_iff.mpr (fun n => Lp.coeFn_sub (v n) f)] with k hk he
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [he, Pi.sub_apply] using hk.tendsto_atTop_zero

private theorem quantize {X : Type*} [MetricSpace X] {u : ℕ → X} (hu : DenseRange u)
    {F : T → X} (hF : StronglyMeasurable F) :
    ∃ i : ℕ → T → ℕ, (∀ n, Measurable (i n)) ∧
      ∀ n t, dist (F t) (u (i n t)) < (1/2:ℝ)^n := by
  classical
  have h (n : ℕ) (t : T) : ∃ i, dist (F t) (u i) < (1/2:ℝ)^n :=
    hu.exists_dist_lt (F t) (by positivity)
  let idx (n : ℕ) (t : T) := Nat.find (h n t)
  have hi (n : ℕ) : Measurable (idx n) := by
    apply measurable_find (h n)
    intro i
    exact measurableSet_lt (hF.dist stronglyMeasurable_const).measurable measurable_const
  exact ⟨idx, hi, fun n t => Nat.find_spec (h n t)⟩

variable [CompleteSpace E]

theorem joint_of_class (F : T → ℝ →₁[mixed] E) (hF : StronglyMeasurable F) :
    ∃ g : T → ℝ → E, StronglyMeasurable (Function.uncurry g) ∧ ∀ t, ⇑(F t) =ᵐ[mixed] g t := by
  classical
  borelize E
  let u := denseSeq ↥(ℝ →₁[mixed] E)
  obtain ⟨idx, hi, h⟩ := quantize (denseRange_denseSeq ↥(ℝ →₁[mixed] E)) hF
  have hu : Measurable (fun p : ℕ × ℝ => u p.1 p.2) :=
    measurable_from_prod_countable_right (fun i => (Lp.stronglyMeasurable (u i)).measurable)
  let v (n : ℕ) (p : T × ℝ) := u (idx n p.1) p.2
  have hv (n : ℕ) : StronglyMeasurable (v n) :=
    (hu.comp (((hi n).comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable
  refine ⟨fun t k => limUnder atTop (fun n => v n (t,k)),
    StronglyMeasurable.limUnder (l := atTop) hv, ?_⟩
  intro t
  filter_upwards [ae_tendsto (f := F t) (v := fun n => u (idx n t))
    (fun n => h n t)] with k hk
  exact hk.limUnder_eq.symm

theorem representative [NormedSpace ℂ E] (f : T → ℝ → E) (hf : ∀ t, Integrable (f t) mixed)
    (hm : ∀ x : ℝ, StronglyMeasurable (fun t => synth mixed (f t) x)) :
    ∃ g : T → ℝ → E, StronglyMeasurable (Function.uncurry g) ∧ ∀ t, f t =ᵐ[mixed] g t := by
  obtain ⟨g, hgm, hge⟩ := joint_of_class _ (measurable_class f hf hm)
  exact ⟨g, hgm, fun t => (hf t).coeFn_toL1.symm.trans (hge t)⟩

end Representatives
end Gsqg.SourceMeasurable

module

public import Gsqg.LateSynthesis
public import Gsqg.FixedPointLimit

@[expose] public section

/-!
# From primed convergence to convergence with the horizontal weight

At a fixed scale any uniform positive analytic radius suffices. We
reserve half of it to control the tails under the full mixed measure,
including its integer atoms. The multiplier may vary in both the data
and the common time variable.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace Gsqg.LateRadiusLimit

open Mixed (mixed)

abbrev Path (I : Set ℝ) (E : Type*) [NormedAddCommGroup E] [CompactSpace I] :=
  ℝ →₁[mixed] C(I,E)

variable {I : Set ℝ} [CompactSpace I] {E : Type*} [NormedAddCommGroup E]
    {ρ B D A : ℝ} {f u : Path I E} {g v : ℕ → Path I E}
    {L : C(I,ℝ)} {M : ℕ → C(I,ℝ)}

structure Analytic (ρ B : ℝ) (f : Path I E) : Prop where
  exponential : Integrable (fun k => Real.exp (ρ*|k|)*‖f k‖) mixed
  bound : (∫ k, Real.exp (ρ*|k|)*‖f k‖ ∂mixed) ≤ B

theorem of_major {H : ℝ → ℝ} (hH : Integrable H mixed)
    (hB : (∫ k, H k ∂mixed) ≤ B)
    (h : ∀ᵐ k ∂mixed, Real.exp (ρ*|k|) * ‖f k‖ ≤ H k) : Analytic ρ B f := by
  have hw : Integrable (fun k => Real.exp (ρ*|k|)*‖f k‖) mixed := by
    refine hH.mono' ((by fun_prop : Continuous (fun k : ℝ => Real.exp (ρ*|k|))).aestronglyMeasurable.mul
      (L1.integrable_coeFn f).norm.1) ?_
    filter_upwards [h] with k hk
    rwa [Real.norm_of_nonneg (by positivity)]
  exact ⟨hw,(integral_mono_ae hw hH h).trans hB⟩

theorem Analytic.sub {v : Path I E} (hf : Analytic ρ B f) (hv : Analytic ρ D v) :
    Analytic ρ (B+D) (f-v) := by
  refine of_major (hf.exponential.add hv.exponential) ?_ ?_
  · rw [integral_add' hf.exponential hv.exponential]
    exact add_le_add hf.bound hv.bound
  · filter_upwards [Lp.coeFn_sub f v] with k hk
    rw [hk,Pi.sub_apply,Pi.add_apply,← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_sub_le ..) (Real.exp_pos _).le

theorem Analytic.add {v : Path I E} (hf : Analytic ρ B f) (hv : Analytic ρ D v) :
    Analytic ρ (B+D) (f+v) := by
  refine of_major (hf.exponential.add hv.exponential) ?_ ?_
  · rw [integral_add' hf.exponential hv.exponential]
    exact add_le_add hf.bound hv.bound
  · filter_upwards [Lp.coeFn_add f v] with k hk
    rw [hk,Pi.add_apply,Pi.add_apply,← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le ..) (Real.exp_pos _).le

def factor (A k : ℝ) := 1 + A*|k|

theorem factor_nn (hA : 0 ≤ A) (k : ℝ) : 0 ≤ factor A k := by
  unfold factor
  positivity

theorem factor_half (hρ : 0 < ρ) (hA : 0 ≤ A) (k : ℝ) :
    Real.exp (ρ/2 * |k|) * factor A k ≤ (1 + A / (ρ/2)) * Real.exp (ρ*|k|) := by
  have h : ρ/2 * |k| ≤ Real.exp (ρ/2 * |k|) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hv : A * |k| ≤ A / (ρ/2) * Real.exp (ρ/2 * |k|) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    rw [mul_assoc,mul_comm |k|]
    exact mul_le_mul_of_nonneg_left h hA
  have hw : (1:ℝ) ≤ Real.exp (ρ/2 * |k|) := Real.one_le_exp_iff.mpr (by positivity)
  refine (mul_le_mul_of_nonneg_left (add_le_add hw hv) (Real.exp_pos _).le).trans_eq ?_
  rw [show ρ*|k| = ρ/2*|k| + ρ/2*|k| by ring,Real.exp_add]
  ring


def mass (A : ℝ) (f : Path I E) (k : ℝ) := factor A k * ‖f k‖

theorem mass_nn (hA : 0 ≤ A) (f : Path I E) (k : ℝ) : 0 ≤ mass A f k :=
  mul_nonneg (factor_nn hA k) (norm_nonneg _)

theorem mass_meas (A : ℝ) (f : Path I E) : AEStronglyMeasurable (mass A f) mixed :=
  (by unfold factor; fun_prop : Continuous (factor A)).aestronglyMeasurable.mul
    (L1.integrable_coeFn f).norm.1

theorem Analytic.half (hf : Analytic ρ B f) (hρ : 0 < ρ) (hA : 0 ≤ A) :
    Integrable (fun k => Real.exp (ρ/2 * |k|) * mass A f k) mixed ∧
      (∫ k, Real.exp (ρ/2 * |k|) * mass A f k ∂mixed) ≤ (1 + A / (ρ/2)) * B := by
  have hd (k : ℝ) : Real.exp (ρ/2 * |k|) * mass A f k ≤
      (1 + A / (ρ/2)) * (Real.exp (ρ*|k|)*‖f k‖) := by
    rw [mass,← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (factor_half hρ hA k) (norm_nonneg _)
  have hv := hf.exponential.const_mul (1 + A / (ρ/2))
  have hw : Integrable (fun k => Real.exp (ρ/2 * |k|) * mass A f k) mixed := by
    refine hv.mono' ((by fun_prop : Continuous (fun k : ℝ => Real.exp (ρ/2 * |k|))).aestronglyMeasurable.mul
      (mass_meas A f)) (Eventually.of_forall fun k => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (mass_nn hA _ _))]
    exact hd k
  refine ⟨hw,(integral_mono hw hv hd).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hf.bound (by positivity)

theorem Analytic.integrable (hf : Analytic ρ B f) (hρ : 0 < ρ) (hA : 0 ≤ A) :
    Integrable (mass A f) mixed := by
  refine (hf.half hρ hA).1.mono' (mass_meas A f) (Eventually.of_forall fun k => ?_)
  rw [Real.norm_of_nonneg (mass_nn hA f k)]
  exact le_mul_of_one_le_left (mass_nn hA f k) (Real.one_le_exp_iff.mpr (by positivity))


theorem tendsto_mass (hρ : 0 < ρ) (hA : 0 ≤ A)
    (hg : ∀ n, Analytic ρ B (g n)) (hu : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun n => ∫ k, mass A (g n) k ∂mixed) atTop (𝓝 0) := by
  have hi (n) := (hg n).integrable hρ hA
  have hn (n) : ∀ᵐ k ∂mixed, 0 ≤ mass A (g n) k := Eventually.of_forall (mass_nn hA _)
  refine FixedPointLimit.tendsto_integral_of_local_and_tail
    (A := fun j : ℕ => Icc (-(j:ℝ)) j)
    (e := fun j : ℕ => ((1 + A / (ρ/2)) * B) * Real.exp (-(ρ/2 * j)))
    (fun _ => measurableSet_Icc) hi hn ?_ ?_ ?_
  · intro j
    have h : Tendsto (fun n => (1 + A*j) * ‖g n‖) atTop (𝓝 0) := by
      simpa using hu.norm.const_mul (1 + A*j)
    refine squeeze_zero (fun n => integral_nonneg (mass_nn hA _)) (fun n => ?_) h
    rw [L1.norm_eq_integral_norm,← integral_const_mul]
    have hw := (L1.integrable_coeFn (g n)).norm.const_mul (1+A*j)
    refine le_trans (integral_mono_ae (hi n).integrableOn hw.integrableOn ?_)
      (setIntegral_le_integral hw (Eventually.of_forall fun k => by positivity))
    filter_upwards [ae_restrict_mem measurableSet_Icc] with k hk
    exact mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (abs_le.mpr hk) hA)) (norm_nonneg _)
  · intro j n
    have hh := (hg n).half hρ hA
    exact FixedPointLimit.exponential_tail (by positivity) (hi n) (hn n) hh.1 hh.2 j
  · have ht : Tendsto (fun j : ℕ => ρ/2 * j) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
    simpa only [Function.comp_def,mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul ((1 + A / (ρ/2)) * B)


theorem Analytic.mass_bound (hf : Analytic ρ B f) (hρ : 0 < ρ) (hA : 0 ≤ A) :
    (∫ k, mass A f k ∂mixed) ≤ (1 + A / (ρ/2)) * B := by
  obtain ⟨hi,h⟩ := hf.half hρ hA
  exact (integral_mono (hf.integrable hρ hA) hi fun k =>
    le_mul_of_one_le_left (mass_nn hA f k) (Real.one_le_exp_iff.mpr (by positivity))).trans h

section Multipliers

variable [NormedSpace ℝ E]

def Weighted (L : C(I,ℝ)) (u f : Path I E) : Prop :=
  ∀ᵐ k ∂mixed, ∀ t : I, u k t = (1 + L t * |k|) • f k t

def raw (L : C(I,ℝ)) (k : ℝ) (x : C(I,E)) : C(I,E) where
  toFun t := (1 + L t * |k|) • x t
  continuous_toFun := by fun_prop

theorem raw_cont (L : C(I,ℝ)) : Continuous (Function.uncurry (raw (E := E) L)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun a : (ℝ × C(I,E)) × I => (1 + L a.2 * |a.1.1|) • a.1.2 a.2)
  exact (continuous_const.add ((L.continuous.comp continuous_snd).mul
    continuous_fst.fst.abs)).smul (continuous_fst.snd.eval continuous_snd)

theorem raw_bound (L : C(I,ℝ)) (k : ℝ) (x : C(I,E)) :
    ‖raw L k x‖ ≤ factor ‖L‖ k * ‖x‖ := by
  refine (ContinuousMap.norm_le _ (mul_nonneg (factor_nn (norm_nonneg _) _) (norm_nonneg _))).mpr
    fun t => ?_
  change ‖(1 + L t * |k|) • x t‖ ≤ _
  rw [norm_smul]
  refine mul_le_mul ?_ (x.norm_coe_le_norm _) (norm_nonneg _) (factor_nn (norm_nonneg _) _)
  refine (norm_add_le _ _).trans ?_
  rw [norm_one,norm_mul,Real.norm_of_nonneg (abs_nonneg _)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (L.norm_coe_le_norm _) (abs_nonneg _))


theorem Analytic.exists_weighted (hf : Analytic ρ B f) (hρ : 0 < ρ) (L : C(I,ℝ)) :
    ∃ u, Weighted L u f := by
  have hi : Integrable (fun k => raw L k (f k)) mixed :=
    (hf.integrable hρ (norm_nonneg L)).mono'
      ((raw_cont L).comp_aestronglyMeasurable
        (aestronglyMeasurable_id.prodMk (L1.integrable_coeFn f).1))
      (Eventually.of_forall fun k => raw_bound L k (f k))
  refine ⟨hi.toL1 _,?_⟩
  filter_upwards [hi.coeFn_toL1] with k hk
  intro t
  rw [hk]
  rfl

theorem Weighted.norm_eq (hu : Weighted L u f) (hl : ∀ t, 0 ≤ L t) :
    ‖u‖ = ∫ k, ⨆ t : I, (1 + L t*|k|) * ‖f k t‖ ∂mixed := by
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [hu] with k hk
  rw [ContinuousMap.norm_eq_iSup_norm]
  exact iSup_congr fun t => by rw [hk,norm_smul,Real.norm_of_nonneg (show 0 ≤ 1+L t*|k| from factor_nn (hl t) k)]

theorem raw_change (L M : C(I,ℝ)) (k : ℝ) (x : C(I,E)) :
    ‖raw M k x - raw L k x‖ ≤ ‖M-L‖ * (factor 1 k * ‖x‖) := by
  refine (ContinuousMap.norm_le _
    (mul_nonneg (norm_nonneg _) (mul_nonneg (factor_nn zero_le_one _) (norm_nonneg _)))).mpr
      fun t => ?_
  change ‖(1 + M t*|k|) • x t - (1 + L t*|k|) • x t‖ ≤ _
  rw [← sub_smul,add_sub_add_left_eq_sub,← sub_mul,norm_smul,norm_mul,
    Real.norm_of_nonneg (abs_nonneg _),← mul_assoc]
  exact mul_le_mul (mul_le_mul ((M-L).norm_coe_le_norm t)
    (by unfold factor; simp) (abs_nonneg _) (norm_nonneg _))
      (x.norm_coe_le_norm _) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (factor_nn zero_le_one _))


theorem Weighted.distance {M : C(I,ℝ)} {g v : Path I E} (hu : Weighted L u f)
    (hv : Weighted M v g) (hρ : 0 < ρ) (hf : Analytic ρ B f) (hg : Analytic ρ B g) :
    dist v u ≤ ‖M-L‖ * ((1 + 1 / (ρ/2)) * B) + ∫ k, mass ‖L‖ (g-f) k ∂mixed := by
  rw [dist_eq_norm,L1.norm_eq_integral_norm]
  have hi := (hg.integrable hρ zero_le_one).const_mul ‖M-L‖
  have hj := (hg.sub hf).integrable hρ (norm_nonneg L)
  refine (integral_mono_ae (L1.integrable_coeFn (v-u)).norm (hi.add hj) ?_).trans ?_
  · filter_upwards [hu,hv,Lp.coeFn_sub g f,Lp.coeFn_sub v u] with k hk hj he hw
    have hu' : u k = raw L k (f k) := ContinuousMap.ext hk
    have hv' : v k = raw M k (g k) := ContinuousMap.ext hj
    rw [hw,Pi.sub_apply,hu',hv',Pi.add_apply,mass,mass,he,Pi.sub_apply]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (raw L k (g k)) _).trans
      (add_le_add (raw_change ..) ?_)
    rw [show raw L k (g k) - raw L k (f k) = raw L k (g k - f k)
      from ContinuousMap.ext fun _ => (smul_sub _ _ _).symm]
    exact raw_bound ..
  · rw [integral_add' hi hj,integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (hg.mass_bound hρ zero_le_one) (norm_nonneg _)) le_rfl

theorem Weighted.tendsto (hu : Weighted L u f)
    (hv : ∀ n, Weighted (M n) (v n) (g n)) (hρ : 0 < ρ)
    (hf : Analytic ρ B f) (hg : ∀ n, Analytic ρ B (g n))
    (hu' : Tendsto g atTop (𝓝 f)) (hL : Tendsto M atTop (𝓝 L)) :
    Tendsto v atTop (𝓝 u) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun n => dist_nonneg)
    (fun n => hu.distance (hv n) hρ hf (hg n)) ?_
  have ht := tendsto_mass hρ (norm_nonneg L) (fun n => (hg n).sub hf)
    (by simpa using hu'.sub_const f)
  simpa using (((hL.sub_const L).norm.mul_const ((1 + 1 / (ρ/2))*B)).add ht)


theorem convergence (hρ : 0 < ρ)
    (hf : Analytic ρ B f) (hg : ∀ n, Analytic ρ B (g n))
    (hu : Tendsto g atTop (𝓝 f)) (hL : Tendsto M atTop (𝓝 L)) :
    ∃ u v, Weighted L u f ∧ (∀ n, Weighted (M n) (v n) (g n)) ∧ Tendsto v atTop (𝓝 u) := by
  obtain ⟨u,hu'⟩ := hf.exists_weighted hρ L
  choose v hv using fun n => (hg n).exists_weighted hρ (M n)
  exact ⟨u,v,hu',hv,hu'.tendsto hv hρ hf hg hu hL⟩

theorem small (hρ : 0 < ρ)
    (hf : Analytic ρ B f) (hg : ∀ n, Analytic ρ B (g n))
    (hu : Tendsto g atTop (𝓝 f)) (hL : Tendsto M atTop (𝓝 L))
    (hl : ∀ t, 0 ≤ L t)
    (hs : (∫ k, ⨆ t : I, (1 + L t*|k|) * ‖f k t‖ ∂mixed) ≤ 1/64) :
    ∃ u v, Weighted L u f ∧ (∀ n, Weighted (M n) (v n) (g n)) ∧
      Tendsto v atTop (𝓝 u) ∧ ‖u‖ ≤ 1/64 ∧ ∀ᶠ n in atTop, ‖v n‖ ≤ 1/32 := by
  obtain ⟨u,v,hu',hv,ht⟩ := convergence hρ hf hg hu hL
  have hm := (hu'.norm_eq hl).trans_le hs
  exact ⟨u,v,hu',hv,ht,hm,ht.norm.eventually (ge_mem_nhds (hm.trans_lt (by norm_num)))⟩

end Multipliers


section Representation

open EarlySpectral (Scale Fourier Primed)

theorem of_representative {U : ℝ → C(I,E)} (hi : Integrable U mixed)
    (hw : Integrable (fun k => Real.exp (ρ*|k|)*‖U k‖) mixed)
    (hb : (∫ k, Real.exp (ρ*|k|)*‖U k‖ ∂mixed) ≤ B) :
    Analytic ρ B (hi.toL1 U) := by
  refine of_major hw hb ?_
  filter_upwards [hi.coeFn_toL1] with k hk
  rw [hk]

variable {X : Type*} {Q e : ℝ} {x : X} {seq : ℕ → X} {U : X → Fourier Q e}
    {l : C(Scale Q,ℝ)} {m : ℕ → C(Scale Q,ℝ)}

theorem primed (hi : ∀ y, Integrable (U y) mixed)
    (hu : Primed U x seq) :
    Tendsto (fun n => (hi (seq n)).toL1 (U (seq n))) atTop (𝓝 ((hi x).toL1 (U x))) :=
  (EarlySpectral.primed_iff hi).mp hu

theorem primed_small (hi : ∀ y, Integrable (U y) mixed)
    (hρ : 0 < ρ) (hw : ∀ y, Integrable (fun k => Real.exp (ρ*|k|)*‖U y k‖) mixed)
    (hb : ∀ y, (∫ k, Real.exp (ρ*|k|)*‖U y k‖ ∂mixed) ≤ B)
    (hu : Primed U x seq) (hl : Tendsto m atTop (𝓝 l)) (h₀ : ∀ t, 0 ≤ l t)
    (hs : (∫ k, ⨆ t : Scale Q, (1 + l t*|k|) * ‖U x k t‖ ∂mixed) ≤ 1/64) :
    ∃ u v, Weighted l u ((hi x).toL1 (U x)) ∧
      (∀ n, Weighted (m n) (v n) ((hi (seq n)).toL1 (U (seq n)))) ∧
      Tendsto v atTop (𝓝 u) ∧ ‖u‖ ≤ 1/64 ∧ ∀ᶠ n in atTop, ‖v n‖ ≤ 1/32 := by
  have h (y : X) := of_representative (hi y) (hw y) (hb y)
  refine small hρ (h x) (fun n => h (seq n)) (primed hi hu) hl h₀ ?_
  refine le_trans (le_of_eq (integral_congr_ae ?_)) hs
  filter_upwards [(hi x).coeFn_toL1] with k hk
  rw [hk]

end Representation


theorem of_point {U : ℝ → C(I,E)} {H : ℝ → ℝ} (hi : Integrable U mixed)
    (hH : Integrable H mixed) (hB : (∫ k, H k ∂mixed) ≤ B)
    (h₀ : ∀ᵐ k ∂mixed, 0 ≤ H k)
    (h : ∀ᵐ k ∂mixed, ∀ t, Real.exp (ρ*|k|) * ‖U k t‖ ≤ H k) :
    Analytic ρ B (hi.toL1 U) := by
  refine of_major hH hB ?_
  filter_upwards [hi.coeFn_toL1,h₀,h] with k hk h₀' he
  rw [hk,mul_comm,← le_div_iff₀ (Real.exp_pos _)]
  exact (ContinuousMap.norm_le _ (div_nonneg h₀' (Real.exp_pos _).le)).mpr
    (fun t => (le_div_iff₀ (Real.exp_pos _)).mpr (by rw [mul_comm]; exact he t))

open LateSynthesis (U major major_mass major_integrable major_le radiusOK)
open scoped Gsqg.GraphFront

/-- The actual extended correction inherits the uniform estimate from
its encoded late-strip norm. The lower bound for the radius applies
also to the constant extension to the left of the joining time. -/
theorem correction {F : Weighted.Front} {p : LateSpace.Params}
    (z : LateSpace.Space F p) (h : radiusOK p ρ) :
    Analytic ρ (LateSpace.bot p * ‖z‖) ((LateSynthesis.integrable z).toL1 (U z)) := by
  refine of_point _ (major_integrable z) (major_mass z)
    (Eventually.of_forall fun k => norm_nonneg _) (Eventually.of_forall fun k t => ?_)
  have hb := major_le z t k
  rw [LateSynthesis.row_eq] at hb
  refine le_trans ?_ hb
  exact mul_le_mul_of_nonneg_right ((Real.exp_monotone
    (mul_le_mul_of_nonneg_right (h.2 t) (abs_nonneg k))).trans
      (le_mul_of_one_le_left (Real.exp_pos _).le (le_add_of_nonneg_right (abs_nonneg _))))
        (norm_nonneg _)

end Gsqg.LateRadiusLimit

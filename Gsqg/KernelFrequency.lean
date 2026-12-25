module

public import Gsqg.KernelFubini
public import Gsqg.Push
public import Gsqg.Weighted

@[expose] public section

/-!
# Frequency estimates for multilinear forms

The output of (3.19) is a single Bochner coefficient. Both its sup norm
and its weighted L² seminorm obey the convolution bounds in `nl:sup`
and `nl:L2`. All frequency tuples, including those with atomic entries,
use the same addition map.
-/

noncomputable section

open MeasureTheory Set Filter Function
open scoped ENNReal Topology
open Gsqg.Multilinear Gsqg.CauchyKernel Gsqg.ModeContinuity Gsqg.KernelFubini
open Gsqg.VerticalJet (Jet component)

namespace Gsqg.KernelFrequency

section Energy

variable {E : Set ℝ} [CompactSpace E] {q : ℝ → ℂ} {φ : ℝ → ℝ} {P B : ℝ}

/-- The multiply-by-φ map lands in genuine L² for every profile. -/
theorem mem_energy (hw : ProfileWeight φ q E P B) (F : C(E,ℂ)) :
    MemLp (fun t => φ t • ModeContinuity.ext F t) 2 (volume.restrict E) := by
  have hEc : IsCompact E := isCompact_iff_compactSpace.mpr inferInstance
  have hm := hw.measurable.smul (ext_measurable hEc.measurableSet F)
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  change Integrable (fun t => ‖φ t • ModeContinuity.ext F t‖ ^ 2) (volume.restrict E)
  simp only [norm_smul, Real.norm_of_nonneg (hw.nonneg _)]
  exact (hw.integrable F).restrict

def energyMap (hw : ProfileWeight φ q E P B) :
    C(E,ℂ) →ₗ[ℝ] Lp ℂ 2 (volume.restrict E) where
  toFun F := (mem_energy hw F).toLp _
  map_add' F G := by
    apply Lp.ext
    filter_upwards [(mem_energy hw (F + G)).coeFn_toLp, Lp.coeFn_add
      ((mem_energy hw F).toLp _) ((mem_energy hw G).toLp _),
      (mem_energy hw F).coeFn_toLp, (mem_energy hw G).coeFn_toLp,
      ae_restrict_mem (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace E)).measurableSet]
      with t h₁ h₂ h₃ h₄ ht
    rw [h₁,h₂,Pi.add_apply,h₃,h₄,ext_apply _ ht,ext_apply _ ht,ext_apply _ ht,
      add_apply,smul_add]
  map_smul' c F := by
    apply Lp.ext
    filter_upwards [(mem_energy hw (c • F)).coeFn_toLp, Lp.coeFn_smul c
      ((mem_energy hw F).toLp _), (mem_energy hw F).coeFn_toLp,
      ae_restrict_mem (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace E)).measurableSet]
      with t h₁ h₂ h₃ ht
    simp only [RingHom.id_apply]
    rw [h₁,h₂,Pi.smul_apply,h₃,ext_apply _ ht,ext_apply _ ht]
    exact smul_comm (φ t) c (F ⟨t,ht⟩)

theorem norm_energyMap (hw : ProfileWeight φ q E P B) (F : C(E,ℂ)) :
    ‖energyMap hw F‖ = weighted φ F := by
  change ‖(mem_energy hw F).toLp _‖ = _
  rw [← Real.sqrt_sq (norm_nonneg _), Weighted.toLp_norm_sq, weighted]
  simp only [norm_smul, Real.norm_of_nonneg (hw.nonneg _)]

theorem energy_bound (hw : ProfileWeight φ q E P B) (F : C(E,ℂ)) :
    weighted φ F ≤ Real.sqrt (volume.real E) * P * ‖F‖ := by
  have hE : IsCompact E := isCompact_iff_compactSpace.mpr inferInstance
  have hP := (hw.nonneg 0).trans (hw.bound 0)
  have hi : (∫ t in E, (φ t * ‖ModeContinuity.ext F t‖)^2) ≤
      ∫ _ in E, (P * ‖F‖)^2 := by
    refine setIntegral_mono_on (hw.integrable F).integrableOn
      (integrableOn_const hE.measure_lt_top.ne) hE.measurableSet ?_
    intro t ht
    rw [ext_apply _ ht]
    have := hw.nonneg t
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul (hw.bound t) (F.norm_coe_le_norm _) (norm_nonneg _) hP) 2
  rw [setIntegral_const, smul_eq_mul] at hi
  refine (Real.sqrt_le_sqrt hi).trans_eq ?_
  rw [Real.sqrt_mul measureReal_nonneg, Real.sqrt_sq (by positivity),mul_assoc]

/-- The weighted continuous-profile norm is a continuous real seminorm,
including for weights vanishing at the endpoints or in the interior. -/
theorem energy_seminorm (hw : ProfileWeight φ q E P B) :
    ∃ p : Seminorm ℝ C(E,ℂ), Continuous p ∧ ∀ F, p F = weighted φ F := by
  let T := (energyMap hw).mkContinuous (Real.sqrt (volume.real E) * P)
    (fun F => (norm_energyMap hw F).le.trans (energy_bound hw F))
  exact ⟨(normSeminorm ℝ _).comp T.toLinearMap, continuous_norm.comp T.continuous,
    norm_energyMap hw⟩

end Energy

section Transport

variable {n : ℕ} {μ : Measure ℝ} [SigmaFinite μ] {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- A single output supports both seminorm inequalities with the same
representative, and integral tests on all Borel sets. -/
structure Output (μ : Measure ℝ) (M : (Fin n → ℝ) → X) (G : ℝ → X) : Prop where
  source : Integrable M (frequencies (Fin n) μ)
  result : Integrable G μ
  tests : ∀ f : ℝ → ℂ, Measurable f → (∀ k, ‖f k‖ ≤ 1) →
    (∫ k, f (∑ i, k i) • M k ∂frequencies (Fin n) μ) = ∫ k, f k • G k ∂μ
  bound : ∀ p : Seminorm ℝ X, Continuous p → ∀ S : Set ℝ, MeasurableSet S →
    (∫ k in S, p (G k) ∂μ) ≤
      ∫ k in (fun k => ∑ i, k i) ⁻¹' S, p (M k) ∂frequencies (Fin n) μ

variable {M : (Fin n → ℝ) → X} {G : ℝ → X}

theorem output (hm : Push.FrequencyMeasure μ) (hi : Integrable M (frequencies (Fin n) μ)) :
    ∃ G : ℝ → X, Output μ M G := by
  obtain ⟨G,hG,ht,hb⟩ := Push.push (by fun_prop) (hm.map_sum_ac n) hi
  exact ⟨G,hi,hG,ht,hb⟩

omit [SigmaFinite μ] [CompleteSpace X] in
theorem Output.phase (h : Output μ M G) (x : ℝ) :
    (∫ k, Multilinear.phase ((∑ i, k i)*x) • M k ∂frequencies (Fin n) μ) =
      ∫ k, Multilinear.phase (k*x) • G k ∂μ :=
  h.tests (fun t => Multilinear.phase (t*x)) (by unfold Multilinear.phase; fun_prop)
    (by simp)

omit [CompleteSpace X] in
/-- Carry a scalar constant through convolution without distributing it
over a distinguished input slot. -/
theorem Output.star (h : Output μ M G) (hm : Push.FrequencyMeasure μ)
    (p : Seminorm ℝ X) (hp : Continuous p) {C : ℝ} {w : Fin n → ℝ → ℝ}
    (hw : ∀ i k, 0 ≤ w i k) (hM : ∀ k, p (M k) ≤ C * ∏ i, w i (k i)) :
    ∀ᵐ k ∂μ, ENNReal.ofReal (p (G k)) ≤
      ENNReal.ofReal C * Push.star μ (fun i t => ENNReal.ofReal (w i t)) k := by
  have hi := Push.integrable_seminorm h.result p hp
  have hi' := Push.integrable_seminorm h.source p hp
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀
    (ENNReal.measurable_ofReal.comp_aemeasurable hi.1.aemeasurable) ?_
  intro S hS _
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hm.setLIntegral_star _ hS,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans ?_ (lintegral_mono (f := fun k => ENNReal.ofReal (p (M k))) ?_)
  · have hpos : 0 ≤ᵐ[μ.restrict S] (fun k => p (G k)) :=
      ae_of_all _ fun _ => apply_nonneg p _
    have hpos' : 0 ≤ᵐ[(frequencies (Fin n) μ).restrict ((fun k => ∑ i, k i) ⁻¹' S)]
        (fun k => p (M k)) := ae_of_all _ fun _ => apply_nonneg p _
    rw [← ofReal_integral_eq_lintegral_ofReal hi.integrableOn hpos,
        ← ofReal_integral_eq_lintegral_ofReal hi'.integrableOn hpos']
    exact ENNReal.ofReal_le_ofReal (h.bound p hp S hS)
  · intro k
    have hp' : 0 ≤ ∏ i, w i (k i) := Finset.prod_nonneg (fun i _ => hw i _)
    simpa only [ENNReal.ofReal_mul' hp', ENNReal.ofReal_prod_of_nonneg (fun i _ => hw i (k i))]
      using ENNReal.ofReal_le_ofReal (hM k)


/-- A Borel carrier inside the actual sum set. Its construction uses a
compact exhaustion up to null sets, so no measurability assertion for
the image of an arbitrary Borel set under addition is needed. -/
theorem sum_carrier {T : Set (Fin n → ℝ)} (hT : MeasurableSet T) (μ : Measure ℝ)
    [SigmaFinite μ] :
    ∃ S : Set ℝ, MeasurableSet S ∧ S ⊆ (fun k => ∑ i, k i) '' T ∧
      ∀ᵐ k ∂frequencies (Fin n) μ, k ∈ T → (∑ i, k i) ∈ S := by
  let L : (Fin n → ℝ) → ℝ := fun k => ∑ i, k i
  have hL : Continuous L := by unfold L; fun_prop
  obtain ⟨ν,hν,hac,_⟩ := exists_isFiniteMeasure_absolutelyContinuous (frequencies (Fin n) μ)
  obtain ⟨u,_,hu,hu'⟩ := exists_seq_strictAnti_tendsto' (α := ℝ≥0∞) zero_lt_one
  choose K hsub hcompact happrox using fun i =>
    hT.exists_isCompact_sdiff_lt (measure_ne_top ν T) (hu i).1.ne'
  let S := ⋃ i, L '' K i
  refine ⟨S,MeasurableSet.iUnion (fun i => ((hcompact i).image hL).measurableSet),
    iUnion_subset (fun i => image_mono (hsub i)),?_⟩
  rw [ae_iff]
  apply hac
  apply le_antisymm _ bot_le
  refine ge_of_tendsto hu' (Eventually.of_forall fun i =>
    le_trans (measure_mono ?_) (happrox i).le)
  intro k hk
  change ¬ (k ∈ T → L k ∈ S) at hk
  push Not at hk
  exact ⟨hk.1,fun he => hk.2 (mem_iUnion.mpr ⟨i,mem_image_of_mem _ he⟩)⟩

omit [CompleteSpace X] in
theorem Output.carried (h : Output μ M G) {T : Set (Fin n → ℝ)} (hT : MeasurableSet T)
    (hz : ∀ k ∉ T, M k = 0) :
    ∃ S : Set ℝ, MeasurableSet S ∧ S ⊆ (fun k => ∑ i, k i) '' T ∧
      ∀ᵐ k ∂μ, G k ≠ 0 → k ∈ S := by
  obtain ⟨S,hS,hsub,ha⟩ := sum_carrier hT μ
  refine ⟨S,hS,hsub,?_⟩
  let D := (fun k : Fin n → ℝ => ∑ i, k i) ⁻¹' Sᶜ
  have hD : MeasurableSet D := (show Measurable (fun k : Fin n → ℝ => ∑ i, k i)
    by fun_prop) hS.compl
  have hzero : (∫ k in D, ‖M k‖ ∂frequencies (Fin n) μ) = 0 := by
    refine (integral_congr_ae (g := fun _ => (0 : ℝ)) ?_).trans (integral_zero _ _)
    filter_upwards [ae_restrict_mem hD, ae_restrict_of_ae ha] with k hk hka
    exact norm_eq_zero.mpr (hz k fun ht => hk (hka ht))
  have hineq : (∫ k in Sᶜ, ‖G k‖ ∂μ) ≤ 0 :=
    (h.bound (normSeminorm ℝ X) continuous_norm _ hS.compl).trans_eq hzero
  have hz' := (integral_eq_zero_iff_of_nonneg
    (show 0 ≤ (fun k => ‖G k‖) from fun _ => norm_nonneg _) h.result.norm.integrableOn).mp
      (le_antisymm hineq (integral_nonneg (fun _ => norm_nonneg _)))
  filter_upwards [(ae_restrict_iff' hS.compl).mp hz'] with k hk
  exact fun hne => by
    by_contra hnot
    exact hne (norm_eq_zero.mp (hk hnot))

end Transport

section Estimates

variable {n : ℕ} {s : Finset (Fin n)} {m : Fin n → ℕ} {E Jp Jm : Set ℝ} [CompactSpace E]
    (A : ∀ i, ℝ → Jet E (m i)) (d : Fin n → ℕ)
    {l α c Q : ℝ} {μ : Measure ℝ} {χ : ℝ → ℝ} {q : ℝ → ℂ}

/-- The first free index is measured in τ, the second in σ₀. -/
def energyWeight (s : Finset (Fin n)) (l : ℝ) (φ : ℝ → ℝ) (i j : Fin n) (k : ℝ) :=
  if j = i then weighted φ (amplitude A d j k) else weight s l (size A d s) j k

theorem weight_nonneg (s : Finset (Fin n)) (hl : 0 ≤ l) (i : Fin n) (k : ℝ) :
    0 ≤ weight s l (size A d s) i k := by
  unfold weight size
  split <;> positivity

theorem energyWeight_nonneg (s : Finset (Fin n)) (hl : 0 ≤ l) (φ : ℝ → ℝ) (i j : Fin n) (k : ℝ) :
    0 ≤ energyWeight A d s l φ i j k := by
  unfold energyWeight
  split
  · exact Real.sqrt_nonneg _
  · exact weight_nonneg A d s hl j k

variable (geom : Geometry E Jp Jm) (hd : ∀ i ∈ s, d i < m i) (hl : 0 ≤ l)
    {M : C(Params s E Jp Jm, C(E,ℂ))} (hM : ModeBounds α c Q χ q M)

include hM in
theorem tuple_sup (k : Fin n → ℝ) :
    ‖M (params A d geom hd hl k)‖ ≤
      (c * Q * 8^n * ∫ z, majorant α z ∂strip) * ∏ i, weight s l (size A d s) i (k i) := by
  let p := params A d geom hd hl k
  refine (hM.sup p).trans_eq ?_
  rw [Fintype.card_fin, mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ s
  · simp only [weight,ite_eq_left hi]
    rfl
  · simp only [weight,ite_eq_right hi,← p.bound_free hi]
    rfl

theorem cost_eq (k : Fin n → ℝ) (i : Fin n) (φ : ℝ → ℝ) :
    let p := params A d geom hd hl k
    (∏ j, energyWeight A d s l φ i j (k j)) =
      weighted φ (p.profiles i) * Schur.cost s i p.scale p.freq p.bound := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  dsimp only
  congr 1
  · rw [energyWeight,ite_eq_left rfl]
    rfl
  · apply Finset.prod_congr rfl
    intro j hj
    rw [energyWeight,ite_eq_right (Finset.mem_erase.mp hj).1]
    rfl

include hM in
theorem tuple_energy {φ : ℝ → ℝ} {P B : ℝ} (hw : ProfileWeight φ q E P B)
    {i : Fin n} (hi : i ∉ s) (k : Fin n → ℝ) :
    weighted φ (M (params A d geom hd hl k)) ≤
      (c * 8^n * B * P * ∫ z, majorant α z ∂strip) *
        ∏ j, energyWeight A d s l φ i j (k j) := by
  refine (hM.energy hw (params A d geom hd hl k) hi).trans_eq ?_
  rw [Fintype.card_fin, cost_eq A d geom hd hl]
  ring

include hM in
theorem tuple_zero (k : Fin n → ℝ) (i : Fin n) (hi : amplitude A d i (k i) = 0) :
    M (params A d geom hd hl k) = 0 := by
  let p := params A d geom hd hl k
  have hp : p.profiles i = 0 := hi
  have he : ModeContinuity.ext (p.profiles i) = 0 := by
    rw [hp,ext_eq_rep,VerticalJet.rep_zero]
  ext y
  change M p y = 0
  rw [hM.value]
  refine (integral_congr_ae (g := fun _ => (0 : ℂ)) ?_).trans (integral_zero _ _)
  filter_upwards with z
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
  simp [he]

/-- A representative can be made zero at every frequency outside the
actual sum set, even when the sum set is not known to be Borel. -/
theorem Output.restrict {N : (Fin n → ℝ) → C(E,ℂ)} {G : ℝ → C(E,ℂ)}
    (h : Output μ N G) {S : Set ℝ} (ha : ∀ᵐ k ∂μ, G k ≠ 0 → k ∈ S) :
    Output μ N (S.indicator G) := by
  have he : G =ᵐ[μ] S.indicator G := by
    filter_upwards [ha] with k hk
    by_cases hz : G k = 0
    · simp [indicator,hz]
    · exact (indicator_of_mem (hk hz) G).symm
  refine ⟨h.source,h.result.congr he,fun f hf hb => (h.tests f hf hb).trans ?_,
    fun p hp T hT => le_trans (le_of_eq ?_) (h.bound p hp T hT)⟩
  · apply integral_congr_ae
    filter_upwards [he] with k hk using congrArg (f k • ·) hk
  · apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae he] with k hk using congrArg p hk.symm

/-- The pointwise frequency sum set. -/
def sumSet : Set ℝ :=
  (fun k : Fin n → ℝ => ∑ i, k i) '' {k | ∀ i, amplitude A d i (k i) ≠ 0}

/-- One Fourier coefficient for all the estimates at the given free pair.
The inverse test on characters recovers (3.19). -/
structure Estimates (μ : Measure ℝ) (s : Finset (Fin n)) (l α c Q : ℝ)
    (χ : ℝ → ℝ) (q : ℝ → ℂ) (G : ℝ → C(E,ℂ)) : Prop where
  integrable : Integrable G μ
  inverse : ∀ x (y : E), (∫ k, phase (k*x) • G k ∂μ) y =
    ∫ k, spectral (coefficient (Fintype.card (Fin n)-1) α c χ q y) l y (scalar A d) x k
      ∂frequencies (Fin n) μ
  carrier : support G ⊆ sumSet A d
  sup : ∀ᵐ k ∂μ, ENNReal.ofReal ‖G k‖ ≤
    ENNReal.ofReal (c * Q * 8^n * ∫ z, majorant α z ∂strip) *
      Push.star μ (fun i t => ENNReal.ofReal (weight s l (size A d s) i t)) k
  energy : ∀ {φ : ℝ → ℝ} {P B : ℝ}, ProfileWeight φ q E P B → ∀ {i}, i ∉ s →
    ∀ᵐ k ∂μ, ENNReal.ofReal (weighted φ (G k)) ≤
      ENNReal.ofReal (c * 8^n * B * P * ∫ z, majorant α z ∂strip) *
        Push.star μ (fun j t => ENNReal.ofReal (energyWeight A d s l φ i j t)) k

theorem Estimates.closed_support {G : ℝ → C(E,ℂ)} (h : Estimates A d μ s l α c Q χ q G) :
    tsupport G ⊆ closure (sumSet A d) :=
  closure_mono h.carrier

variable [SigmaFinite μ]

omit [SigmaFinite μ] in
theorem Output.phase_apply {N : (Fin n → ℝ) → C(E,ℂ)} {G : ℝ → C(E,ℂ)}
    (h : Output μ N G) (x : ℝ) (y : E) :
    (∫ k, Multilinear.phase (k*x) • G k ∂μ) y =
      ∫ k, Multilinear.phase ((∑ i, k i)*x) * N k y ∂frequencies (Fin n) μ := by
  rw [← h.phase]
  let u := fun k : Fin n → ℝ => Multilinear.phase ((∑ i, k i)*x)
  have hu : Continuous u := by unfold u Multilinear.phase; fun_prop
  have hi : Integrable (u • N) (frequencies (Fin n) μ) :=
    h.source.bdd_smul 1 hu.aestronglyMeasurable (ae_of_all _ fun k => (norm_phase _).le)
  exact ContinuousMap.integral_apply hi y

include hM in
theorem tuple_estimates (hμ : Push.FrequencyMeasure μ)
    (hm : StronglyMeasurable (fun k => M (params A d geom hd hl k)))
    (hi : Integrable (fun k => M (params A d geom hd hl k)) (frequencies (Fin n) μ)) :
    ∃ G, Estimates A d μ s l α c Q χ q G := by
  let N := fun k => M (params A d geom hd hl k)
  obtain ⟨G,hG⟩ := output hμ hi
  obtain ⟨S,_,hS,ha⟩ := hG.carried (measurableSet_support hm.measurable)
    (fun k hk => not_ne_iff.mp hk)
  have h := hG.restrict ha
  refine ⟨S.indicator G,h.result,?_,?_,?_,?_⟩
  · intro x y
    rw [h.phase_apply]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    change phase _ * M _ y = _
    rw [hM.value]
    rfl
  · intro k hk
    have hk' : k ∈ S := by
      by_contra hn
      exact hk (indicator_of_notMem hn G)
    obtain ⟨z,hz,rfl⟩ := hS hk'
    exact ⟨z,fun i hz' => hz (tuple_zero A d geom hd hl hM z i hz'),rfl⟩
  · exact h.star hμ (normSeminorm ℝ _) continuous_norm (weight_nonneg A d s hl)
      (tuple_sup A d geom hd hl hM)
  · intro φ P B hw i hi
    obtain ⟨p,hp,he⟩ := energy_seminorm hw
    simp_rw [← he]
    apply h.star hμ p hp (energyWeight_nonneg A d s hl φ i)
    intro k
    rw [he]
    exact tuple_energy A d geom hd hl hM hw hi k

variable [Nonempty E]

include geom hd hl in
/-- Equations nl:sup and nl:L2 with actual convolution densities, including
the support assertion after nl:L2. With μ the mixed measure use
`Push.mixed_frequency`. No null sets are discarded at atoms. -/
theorem frequency_estimates (hμ : Push.FrequencyMeasure μ) (hn : s.card + 2 = Fintype.card (Fin n))
    (hA : ∀ i, StronglyMeasurable (A i))
    (hf : ∀ i ∉ s, Integrable (fun k => ‖component E (m i) (d i) (A i k)‖) μ)
    (hw : ∀ i ∈ s, Integrable (fun k => (1+l*|k|) *
      (‖component E (m i) (d i) (A i k)‖ + ‖component E (m i) (d i+1) (A i k)‖)) μ)
    (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hχ : Measurable χ) (hχb : ∀ r, |χ r| ≤ 1)
    (hq : Continuous q) (hqb : ∀ t, ‖q t‖ ≤ Q) (hs : ∀ t ∉ E, q t = 0) :
    ∃ G, Estimates A d μ s l α c Q χ q G := by
  obtain ⟨M,hM⟩ := mode_bounds geom.union geom.plus geom.minus geom.separation hn
    h₀ h₁ hc hχ hχb hq hqb hs
  have hm := mode_stronglyMeasurable A d geom hd hA (fun _ => hl) measurable_const
    (k := id) (fun i => measurable_pi_apply i) M
  refine tuple_estimates A d geom hd hl hM hμ hm ?_
  let y := Classical.choice (inferInstance : Nonempty E)
  have ha := inputs A d geom hn hd hl hA hf hw y y.2
  have hi : Integrable (fun k => ∏ i, weight s l (size A d s) i (k i))
      (frequencies (Fin n) μ) := Integrable.fintype_prod (weight_integrable ha.free ha.weighted)
  exact (hi.const_mul _).mono' hm.aestronglyMeasurable (ae_of_all _ (tuple_sup A d geom hd hl hM))

end Estimates

end Gsqg.KernelFrequency

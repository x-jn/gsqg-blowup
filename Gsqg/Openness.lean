module

public import Gsqg.JetContinuity
public import Gsqg.VaryingBounds

@[expose] public section

/-!
# Openness and smooth continuous dependence in ou:local(ii)

A family converging to a smooth datum cannot use a fixed excessive gradient
integral before the reference time. Otherwise stop each solution exactly at
that budget. At the stopping times the uniform high-order bound and the
active L² comparison give uniform C¹ convergence on the preceding intervals.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology Real ENNReal
namespace Gsqg.Openness
open SobolevEmbedding JetContinuity

variable {S α T B : ℝ} {f : Field} {θ : Path} {v : Velocity}

/-- Existence through the reference time with a finite integral bound. -/
def Controlled (α S B : ℝ) (f : Field) : Prop :=
  ∃ θ v, Solves α f S θ v ∧ (∫⁻ t in Ico 0 S, gradSup (θ t)) ≤ ENNReal.ofReal B

theorem first_budget (h : Solves α f T θ v) (hB : 0 < B)
    (hbig : B < ∫ t in Ico 0 T, (gradSup (θ t)).toReal) :
    ∃ R, R ≤ T ∧ Solves α f R θ v ∧
      (∫⁻ t in Ico 0 R, gradSup (θ t)) = ENNReal.ofReal B := by
  let g := fun t => (gradSup (θ t)).toReal
  let F := fun r => ∫ t in (0 : ℝ)..r, g t
  have hc : ContinuousOn F (Icc 0 T) := by
    have hi : IntegrableOn g (uIcc 0 T) := by
      rw [uIcc_of_le h.positive.le]
      exact Gradient.closed_integrable h
    simpa only [F,uIcc_of_le h.positive.le] using intervalIntegral.continuousOn_primitive_interval hi
  have h0 : F 0 = 0 := by simp [F]
  have he (r : ℝ) (hr : 0 ≤ r) : F r = ∫ t in Ico 0 r, g t := by
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr]
  have hT : B < F T := by rw [he _ h.positive.le]; exact hbig
  obtain ⟨R,hR,hRB⟩ := intermediate_value_Icc h.positive.le hc
    (show B ∈ Icc (F 0) (F T) from ⟨h0.trans_le hB.le,hT.le⟩)
  have hr : 0 < R := hR.1.lt_of_ne (fun hz => hB.ne (h0.symm.trans (hz ▸ hRB)))
  have hs := Lifetime.restrict h hr hR.2
  refine ⟨R,hR.2,hs,?_⟩
  rw [he _ hr.le] at hRB
  exact (ENNReal.ofReal_toReal (Gradient.closed_lintegral_ne_top hs)).symm.trans
    (congrArg ENNReal.ofReal ((Gradient.closed_integral hs).symm.trans hRB))

/-- An obstruction to a common regular time also spends any prescribed
finite positive budget, by the maximal-solution blowup criterion. -/
theorem stop (h : LocalTheory α) (hf : SmoothPeriodic f) (hS : 0 < S) (hB : 0 < B)
    (hn : ¬ Controlled α S B f) :
    ∃ T θ v, T ≤ S ∧ Solves α f T θ v ∧
      (∫⁻ t in Ico 0 T, gradSup (θ t)) = ENNReal.ofReal B := by
  obtain ⟨w,u,hm,hd⟩ := h f hf
  have hex : ∃ R, R ≤ S ∧ Solves α f R w u ∧
      B < ∫ t in Ico 0 R, (gradSup (w t)).toReal := by
    by_cases ht : ENNReal.ofReal S < lifetime α f
    · have hs := hm.solves S hS ht
      refine ⟨S,le_rfl,hs,?_⟩
      rw [Gradient.closed_integral hs]
      apply (ENNReal.ofReal_lt_iff_lt_toReal hB.le (Gradient.closed_lintegral_ne_top hs)).mp
      exact lt_of_not_ge fun hle => hn ⟨w,u,hs,hle⟩
    · have hl := le_of_not_gt ht
      let D := (lifetime α f).toReal
      have he : lifetime α f = ENNReal.ofReal D :=
        (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hl)).symm
      have hp : 0 < D := ENNReal.ofReal_pos.mp (he ▸ hm.positive : 0 < ENNReal.ofReal D)
      have hD : D ≤ S := (ENNReal.ofReal_le_ofReal_iff hS.le).mp (he ▸ hl)
      obtain ⟨R,hR,hbig⟩ := (Gradient.diverges_iff_unbounded hm he hp).mp (hd D he) B
      refine ⟨R,hR.2.le.trans hD,hm.solves R hR.1 ?_,hbig⟩
      exact ((ENNReal.ofReal_lt_ofReal_iff hp).mpr hR.2).trans_eq he.symm
  obtain ⟨R,hR,hs,hbig⟩ := hex
  obtain ⟨T,hT,hsol,hint⟩ := first_budget hs hB hbig
  exact ⟨T,w,u,hT.trans hR,hsol,hint⟩

/-- Escaping every finite-order ball would give a smooth convergent sequence. -/
theorem shrinking {a : ℕ → Field} (ha : ∀ i, SmoothPeriodic (a i)) (hf : SmoothPeriodic f)
    (hs : ∀ i : ℕ, energy i (a i - f) < 1 / ((i : ℝ)+1)) : Initial a f := by
  intro m
  apply squeeze_zero' (Eventually.of_forall fun _ => energy_nonneg _ _) _
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [eventually_ge_atTop m] with i hi
  exact (energy_mono (smooth_sub (ha i) hf) hi).trans (hs i).le

variable {a : ℕ → Field} {A : ℕ → Path} {U : ℕ → Velocity} {T' : ℕ → ℝ}
  {L C : ℝ}

theorem initial_smooth (h : Solves α f S θ v) : SmoothPeriodic f := by
  rw [← h.initial]
  exact Lifetime.slice h (left_mem_Icc.mpr h.positive.le)

theorem reference_bound (h : Solves α f S θ v) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 S, ∀ x, ‖fderiv ℝ (θ t) x‖ ≤ L := by
  have hr : UniformDecay.Regular S θ := ⟨h.positive,h.smooth,h.periodic⟩
  obtain ⟨L,hL⟩ := PicardVelocity.regular_bounded hr 1
  simp only [norm_iteratedFDeriv_one] at hL
  exact ⟨|L|,abs_nonneg _,fun t ht x => (hL t ht x).trans (le_abs_self _)⟩

theorem reference_energy (h : Solves α f S θ v) (hC : 0 ≤ C)
    (hop : Uniqueness.OperatorBound α C) (m : ℕ) :
    ∃ D : ℝ, ∀ t ∈ Icc 0 S, energy m (θ t) ≤ D := by
  have hi : CommonBounds.InitialBounds (fun _ : Unit => f) := by
    intro n
    obtain ⟨D,hD,hb⟩ := PicardJets.initial_bound (initial_smooth h) n
    exact ⟨D,hD,fun _ p hp x _ => hb p hp x⟩
  obtain ⟨D,hD⟩ := CommonBounds.uniform_energy hC hop (fun _ : Unit => h)
    (Gradient.closed_lintegral_ne_top h) (fun _ => le_rfl) hi m
  exact ⟨D,hD ()⟩

/-- A uniform derivative bound up to the varying right endpoints. No
choice of a positive lower bound on those endpoints is needed. -/
theorem close_derivatives (hα : α ≤ 1) (h : Solves α f S θ v)
    (h' : ∀ i, Solves α (a i) (T' i) (A i) (U i)) (hT : ∀ i, T' i ≤ S)
    (ha : Initial a f) (hL : 0 ≤ L)
    (hl : ∀ t ∈ Icc 0 S, ∀ x, ‖fderiv ℝ (θ t) x‖ ≤ L)
    (h₁ : ∃ D : ℝ, ∀ t ∈ Icc 0 S, energy 6 (θ t) ≤ D)
    (h₂ : ∃ D : ℝ, ∀ i t, t ∈ Icc 0 (T' i) → energy 6 (A i t) ≤ D) :
    ∀ᶠ i in atTop, ∀ t ∈ Icc 0 (T' i), ∀ x, ‖fderiv ℝ (A i t) x‖ ≤ L+1 := by
  obtain ⟨D,hD⟩ := h₁
  obtain ⟨F,hF⟩ := h₂
  let M := 2*(|D|+|F|)+1
  have hM : 0 < M := by unfold M; positivity
  have hE := Shear.embedding_nonneg 1
  let δ := 1 / (Shear.embedding 1 + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : (Shear.embedding 1 + 1)*δ = 1 := mul_div_cancel₀ _ (by positivity)
  have hc := ((ha 0).add (ha 0)).mul_const (Real.exp (S * (3*L)))
  rw [add_zero,zero_mul] at hc
  filter_upwards [hc.eventually (gt_mem_nhds
    (by positivity : 0 < (δ^2)^2/M))] with i hi
  intro t ht x
  have ht' := Icc_subset_Icc_right (hT i) ht
  have hh := Lifetime.restrict h (h' i).positive (hT i)
  have hb (s : ℝ) (hs : s ∈ Icc 0 (T' i)) (y : Point) (_ : y ∈ cell) :=
    hl s (Icc_subset_Icc_right (hT i) hs) y
  have hc₁ := coupled_normalized hα hh (h' i) (CommonBounds.active_step hh)
    (CommonBounds.active_step (h' i)) hL hb hb ht
  have hc₂ : energy 0 (A i t - θ t) < (δ^2)^2/M :=
    (le_add_of_nonneg_right (energy_nonneg _ _)).trans_lt
      ((hc₁.trans (mul_le_mul_of_nonneg_left
        (Real.exp_monotone (mul_le_mul_of_nonneg_right (hT i) (by positivity)))
        (add_nonneg (energy_nonneg _ _) (energy_nonneg _ _)))).trans_lt hi)
  have hA := Lifetime.slice (h' i) ht
  have hθ := Lifetime.slice h ht'
  have h₆ : energy (2*3) (A i t - θ t) ≤ M :=
    (energy_sub hA hθ 6).trans (by
      unfold M
      linarith [hD t ht',hF i t ht,le_abs_self D,le_abs_self F])
  have h₃ : energy 3 (A i t - θ t) < δ^2 :=
    (sq_lt_sq₀ (energy_nonneg _ _) (sq_nonneg _)).mp
      (((interpolate (smooth_sub hA hθ) 3).trans
        (mul_le_mul_of_nonneg_left h₆ (energy_nonneg _ _))).trans_lt
        ((lt_div_iff₀ hM).mp hc₂))
  have hs : Shear.H 3 (A i t - θ t) ≤ δ :=
    (Real.sqrt_le_sqrt h₃.le).trans_eq (Real.sqrt_sq hδ.le)
  have he := (Shear.spatial_bound (smooth_sub hA hθ) 1 x).trans
    (mul_le_mul_of_nonneg_left hs hE)
  rw [norm_iteratedFDeriv_one, fderiv_sub (hA.1.differentiable (by simp) x)
    (hθ.1.differentiable (by simp) x)] at he
  refine (norm_le_norm_sub_add _ (fderiv ℝ (θ t) x)).trans ?_
  linarith only [he,hδ',hδ,hl t ht' x]

/-- Uniform control in an actual finite Sobolev ball of smooth periodic
initial fields. No common lifespan assumption is made for the neighbors. -/
theorem controlled_neighborhood (hα : α ≤ 1) (hC : 0 ≤ C)
    (hop : Uniqueness.OperatorBound α C) (hloc : LocalTheory α)
    (h : Solves α f S θ v) :
    ∃ B : ℝ, ∃ m : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ g : Field, SmoothPeriodic g →
      energy m (g - f) < ε → Controlled α S B g := by
  obtain ⟨K,hK,hk⟩ := reference_bound h
  let B := 2*(K+1)*S + 1
  have hS := h.positive
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B,?_⟩
  by_contra! hbad
  choose a ha he hn using (fun i : ℕ => hbad i (1 / ((i : ℝ)+1)) (by positivity))
  have hi := shrinking ha (initial_smooth h) he
  choose T' A U hT h' hint using (fun i => stop hloc (ha i) hS hB (hn i))
  have h₁ := reference_energy h hC hop 6
  have h₂ := VaryingBounds.uniform_energy hC hop h' hT ENNReal.ofReal_ne_top
    (fun i => (hint i).le) (hi.uniform ha (initial_smooth h)) 6
  obtain ⟨i,hi⟩ := (close_derivatives hα h h' hT hi hK hk h₁ h₂).exists
  have hgrad (t) (ht : t ∈ Icc 0 (T' i)) : (gradSup (A i t)).toReal ≤ 2*(K+1) :=
    GradientControl.gradSup_le_of_fderiv_le (by positivity) (hi t ht)
  have hj := VaryingBounds.integral_budget (fun _ : Unit => h' i) (fun _ => hT i)
    (fun _ => hgrad) ()
  rw [hint i, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*(K+1)),
    ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 2*(K+1)*S)] at hj
  exact (lt_add_one _).not_ge hj

/-- Openness in ou:local(ii), stated in a basis of the smooth topology. -/
theorem neighborhood (hα : α ≤ 1) (hC : 0 ≤ C)
    (hop : Uniqueness.OperatorBound α C) (hloc : LocalTheory α) (h : Solves α f S θ v) :
    ∃ m : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ g : Field, SmoothPeriodic g → energy m (g - f) < ε →
      ENNReal.ofReal S < lifetime α g := by
  obtain ⟨_,m,ε,hε,hb⟩ := controlled_neighborhood hα hC hop hloc h
  refine ⟨m,ε,hε,fun g hg he => ?_⟩
  obtain ⟨w,u,hs,_⟩ := hb g hg he
  obtain ⟨_,_,hm,_⟩ := hloc g hg
  exact hm.extendible S ⟨w,u,hs⟩

theorem nearby_lifetimes (hα : α ≤ 1) (hC : 0 ≤ C)
    (hop : Uniqueness.OperatorBound α C) (hloc : LocalTheory α) (h : Solves α f S θ v)
    (ha : ∀ i, SmoothPeriodic (a i)) (hi : Initial a f) :
    ∀ᶠ i in atTop, ENNReal.ofReal S < lifetime α (a i) := by
  obtain ⟨m,ε,hε,hb⟩ := neighborhood hα hC hop hloc h
  filter_upwards [(hi m).eventually (gt_mem_nhds hε)] with i he using hb _ (ha i) he

/-- The common integral bound follows from convergence of the data. For an
already chosen solution sequence, uniqueness transfers the bound to its
actual fields. The finitely many exceptional indices are covered as well. -/
theorem automatic_budget (hα : α ≤ 1) (hC : 0 ≤ C)
    (hop : Uniqueness.OperatorBound α C) (hloc : LocalTheory α) (h : Solves α f S θ v)
    (h' : ∀ i, Solves α (a i) S (A i) (U i)) (ha : Initial a f) :
    ∃ M : ENNReal, M ≠ ⊤ ∧ ∀ i, (∫⁻ t in Ico 0 S, gradSup (A i t)) ≤ M := by
  obtain ⟨B,m,ε,hε,hb⟩ := controlled_neighborhood hα hC hop hloc h
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((ha m).eventually (gt_mem_nhds hε))
  let J := fun i => ∫⁻ t in Ico 0 S, gradSup (A i t)
  have hj (i : ℕ) : J i ≠ ⊤ := Gradient.closed_lintegral_ne_top (h' i)
  refine ⟨(∑ i ∈ Finset.range N, J i) + ENNReal.ofReal B, ENNReal.add_ne_top.mpr
    ⟨ENNReal.sum_ne_top.mpr (fun i _ => hj i), ENNReal.ofReal_ne_top⟩, fun i => ?_⟩
  rcases lt_or_ge i N with hi | hi
  · exact le_trans (Finset.single_le_sum (f := J) (fun _ _ => zero_le)
      (Finset.mem_range.mpr hi)) (le_add_of_nonneg_right (zero_le))
  · obtain ⟨w,u,hs,hint⟩ := hb (a i) (initial_smooth (h' i)) (hN i hi)
    have he := (EnergyUnique.unique_closed hα (h' i) hs).1
    refine le_trans ?_ (le_add_of_nonneg_left (zero_le))
    refine le_trans ?_ hint
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    rw [he (Ico_subset_Icc_self ht)]

variable {g : Field} {q : Path} {b : ℕ → Field} {Q : ℕ → Path}

/-- The joint continuity assertion, including the passive field and its
dependence on the active input. -/
theorem continuous_dependence (hα : α ≤ 1) (hC : 0 ≤ C)
    (hop : Uniqueness.OperatorBound α C) (hloc : LocalTheory α)
    (h : Solves α f S θ v) (k : PicardEnergy.Step α S g θ q v)
    (h' : ∀ i, Solves α (a i) S (A i) (U i))
    (k' : ∀ i, PicardEnergy.Step α S (b i) (A i) (Q i) (U i))
    (ha : Initial a f) (hb : Initial b g) :
    (∀ m, ConvergesAt (Icc 0 S) A θ m) ∧ (∀ m, ConvergesAt (Icc 0 S) Q q m) ∧
    PicardVelocity.Jets S A θ ∧ PicardVelocity.Jets S Q q := by
  obtain ⟨_,hM,hint⟩ := automatic_budget hα hC hop hloc h h' ha
  exact common_interval hα hC hop h k h' k' ha hb hM hint

theorem active_jets (hα : α ≤ 1) (hC : 0 ≤ C)
    (hop : Uniqueness.OperatorBound α C) (hloc : LocalTheory α)
    (h : Solves α f S θ v) (h' : ∀ i, Solves α (a i) S (A i) (U i)) (ha : Initial a f) :
    PicardVelocity.Jets S A θ :=
  (continuous_dependence hα hC hop hloc h (CommonBounds.active_step h) h'
    (fun i => CommonBounds.active_step (h' i)) ha ha).2.2.1

end Gsqg.Openness

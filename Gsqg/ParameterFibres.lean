module

public import Gsqg.ParameterJets

@[expose] public section

/-!
# One family of absolutely convergent fibre integrals for Remark 3.2

A finite measure equivalent to the product frequency measure permits
ordinary disintegration over the sum map. The two scalar densities undo
the changes of measure. The resulting family of measures is fixed before
the coefficient, its Banach range and the parameter interval. A countable
intersection of sets of absolute convergence then covers every parameter
in the interval and every order of any given jet simultaneously.
-/

noncomputable section
open MeasureTheory Filter Set

namespace Gsqg.ParameterFibres

open Push (Represents FrequencyMeasure)
variable {m : Measure ℝ} [SigmaFinite m] {n : ℕ}
local notation "Ω" => (Fin n → ℝ)
local notation "μₙ" => (Measure.pi (fun _ : Fin n => m))

structure Law (m : Measure ℝ) (n : ℕ) where
  aux : Measure (Fin n → ℝ)
  finite : IsFiniteMeasure aux
  forward : Measure.pi (fun _ : Fin n => m) ≪ aux
  reverse : aux ≪ Measure.pi (fun _ : Fin n => m)

attribute [local instance] Law.finite

theorem exists_law (m : Measure ℝ) [SigmaFinite m] (n : ℕ) :
    Nonempty (Law m n) := by
  obtain ⟨ξ,hξ,h₁,h₂⟩ := exists_isFiniteMeasure_absolutelyContinuous
    (Measure.pi (fun _ : Fin n => m))
  exact ⟨⟨ξ,hξ,h₁,h₂⟩⟩

def law (m : Measure ℝ) [SigmaFinite m] (n : ℕ) := (exists_law m n).some

namespace Law

variable (D : Law m n)

def graph (k : Ω) := (∑ i, k i,k)

lemma measurable_graph : Measurable (graph (n := n)) := by unfold graph; fun_prop

def joint := D.aux.map graph

instance finite_joint : IsFiniteMeasure D.joint := by
  unfold joint
  infer_instance

def factor (x : ℝ) (k : Ω) :=
  (D.joint.fst.rnDeriv m x).toReal * ((μₙ).rnDeriv D.aux k).toReal

def fibre (x : ℝ) : Measure Ω :=
  if D.joint.fst.rnDeriv m x = 0 then 0 else D.joint.condKernel x

theorem supported :
    ∀ᵐ x ∂m, ∀ᵐ k ∂D.fibre x, ∑ i, k i = x := by
  have hs : ∀ᵐ z ∂D.joint, ∑ i, z.2 i = z.1 := by
    unfold joint
    apply (ae_map_iff measurable_graph.aemeasurable (measurableSet_eq_fun (by fun_prop) measurable_fst)).mpr
    exact ae_of_all _ fun _ => rfl
  have hu : ∀ᵐ x ∂D.joint.fst, ∀ᵐ k ∂D.joint.condKernel x, ∑ i, k i = x := by
    rw [← D.joint.disintegrate D.joint.condKernel] at hs
    exact Measure.ae_ae_of_ae_compProd hs
  filter_upwards [Measure.ae_rnDeriv_ne_zero_imp_of_ae m hu] with x hx
  unfold fibre
  split
  · simp
  exact hx ‹_›

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem evaluate (hm : FrequencyMeasure m) {M : Ω → E} {G : ℝ → E}
    (hi : Integrable M μₙ) (hg : Integrable G m) (hr : Represents m M G) :
    ∀ᵐ x ∂m, Integrable (fun k => D.factor x k • M k) (D.fibre x) ∧
      G x = ∫ k, D.factor x k • M k ∂D.fibre x := by
  let u := fun k : Ω => ((μₙ).rnDeriv D.aux k).toReal • M k
  let v := fun z : ℝ × Ω => u z.2
  let R := D.joint.fst.rnDeriv m
  have hs : Measurable (fun k : Ω => ∑ i, k i) := by fun_prop
  have ha : D.joint.fst ≪ m := by
    rw [show D.joint.fst = D.aux.map (fun k : Ω => ∑ i, k i) from
      Measure.fst_map_prodMk hs measurable_id]
    exact (D.reverse.map hs).trans (hm.map_sum_ac n)
  have hU : Integrable u D.aux := (integrable_rnDeriv_smul_iff D.forward).mpr hi
  have hv : Integrable v D.joint := by
    have h : Integrable u (D.joint.map Prod.snd) := by
      rw [show D.joint.map Prod.snd = D.aux.map id from
        Measure.snd_map_prodMk hs measurable_id,Measure.map_id]
      exact hU
    exact h.comp_measurable measurable_snd
  have he : G =ᵐ[m] fun x => (R x).toReal • ∫ k, u k ∂D.joint.condKernel x := by
    have hI := (integrable_rnDeriv_smul_iff ha).mpr hv.integral_condKernel
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hg hI ?_
    intro s h _
    rw [hr s h,setIntegral_rnDeriv_smul ha h,Measure.setIntegral_condKernel_univ_right h hv.integrableOn]
    unfold joint
    rw [setIntegral_map (h.prod MeasurableSet.univ) hv.1 measurable_graph.aemeasurable]
    have hp : graph ⁻¹' (s ×ˢ (univ : Set Ω)) = (fun k : Ω => ∑ i, k i) ⁻¹' s := by
      ext; simp [graph]
    rw [hp]
    exact (setIntegral_rnDeriv_smul D.forward (hs h)).symm
  filter_upwards [he,Measure.ae_rnDeriv_ne_zero_imp_of_ae m hv.condKernel_ae] with x hx h
  by_cases hz : D.joint.fst.rnDeriv m x = 0
  · simp [fibre,hz, hx,R]
  rw [fibre,ite_eq_right hz]
  have hux : Integrable u (D.joint.condKernel x) := h hz
  have hf : (fun k => D.factor x k • M k) = fun k => (R x).toReal • u k := by
    funext k
    exact mul_smul _ _ _
  rw [hf,integral_smul]
  exact ⟨hux.smul _,hx⟩

variable {T : Type*} [TopologicalSpace T]
local instance space (K : CompactExhaustion T) (j : ℕ) : CompactSpace (K j) :=
  isCompact_iff_compactSpace.mp (K.isCompact j)

/-- One exceptional set of output frequencies works for all parameters.
Absolute convergence holds in the uniform norm on each compact piece. -/
theorem paths (hm : FrequencyMeasure m) (K : CompactExhaustion T)
    {M : Ω → C(T,E)} {G : ℝ → C(T,E)}
    (hi : ∀ j, Integrable (fun k => (M k).restrict (K j)) μₙ)
    (hg : ∀ j, Integrable (fun x => (G x).restrict (K j)) m)
    (hr : ∀ j, Represents m (fun k => (M k).restrict (K j)) (fun x => (G x).restrict (K j))) :
    ∀ᵐ x ∂m, (∀ᵐ k ∂D.fibre x, ∑ i, k i = x) ∧
      (∀ j, Integrable (fun k => D.factor x k • (M k).restrict (K j)) (D.fibre x)) ∧
      ∀ t, Integrable (fun k => D.factor x k • M k t) (D.fibre x) ∧
        G x t = ∫ k, D.factor x k • M k t ∂D.fibre x := by
  filter_upwards [D.supported,ae_all_iff.mpr (fun j => D.evaluate hm (hi j) (hg j) (hr j))]
    with x hs h
  refine ⟨hs,fun j => (h j).1,?_⟩
  intro t
  obtain ⟨j,hj⟩ := K.exists_mem t
  let s : K j := ⟨t,hj⟩
  have hx := congrArg (fun g : C(K j,E) => g s) (h j).2
  rw [ContinuousMap.integral_apply (h j).1 s] at hx
  exact ⟨(ContinuousMap.evalCLM ℂ (M := E) s).integrable_comp (h j).1,hx⟩

include D in
/-- Dominate every time slice by the same integrable scalar function.
There is no loss in the integral of the majorant. -/
theorem majorant (hm : FrequencyMeasure m) (K : CompactExhaustion T)
    {M : Ω → C(T,E)} {G : ℝ → C(T,E)}
    (hi : ∀ j, Integrable (fun k => (M k).restrict (K j)) μₙ)
    (hg : ∀ j, Integrable (fun x => (G x).restrict (K j)) m)
    (hr : ∀ j, Represents m (fun k => (M k).restrict (K j)) (fun x => (G x).restrict (K j)))
    {g : Ω → ℝ} (hs : Integrable g μₙ) (hb : ∀ k t, ‖M k t‖ ≤ g k) :
    ∃ B : ℝ → ℝ, Integrable B m ∧ (∫ x, B x ∂m) = (∫ k, g k ∂μₙ) ∧
      ∀ᵐ x ∂m, ∀ t, ‖G x t‖ ≤ B x := by
  let u := fun k => (g k : ℂ)
  have hu : Integrable u μₙ := Complex.ofRealCLM.integrable_comp hs
  have hS : Measurable (fun k : Ω => ∑ i, k i) := by fun_prop
  obtain ⟨H,hH,ht,_⟩ := Push.push hS (hm.map_sum_ac n) hu
  have hrep := Push.represents_of_tests ht
  refine ⟨fun x => (H x).re,Complex.reCLM.integrable_comp hH,?_,?_⟩
  · have he : (∫ x, H x ∂m) = ∫ k, u k ∂μₙ := by
      simpa using hrep univ MeasurableSet.univ
    change (∫ x, Complex.reCLM (H x) ∂m) = _
    rw [Complex.reCLM.integral_comp_comm hH,he,← Complex.reCLM.integral_comp_comm hu]
    rfl
  · filter_upwards [D.paths hm K hi hg hr,D.evaluate hm hu hH hrep] with x hx hy
    intro t
    obtain ⟨hM,he⟩ := hx.2.2 t
    rw [he,hy.2]
    change _ ≤ Complex.reCLM _
    rw [← Complex.reCLM.integral_comp_comm hy.1]
    refine (norm_integral_le_integral_norm _).trans (integral_mono
      hM.norm (Complex.reCLM.integrable_comp hy.1) ?_)
    intro k
    have hf : 0 ≤ D.factor x k := by unfold factor; positivity
    change ‖D.factor x k • M k t‖ ≤ Complex.reCLM (D.factor x k • u k)
    rw [norm_smul,Real.norm_of_nonneg hf,map_smul]
    exact mul_le_mul_of_nonneg_left (hb k t) hf

end Law

open Multilinear (weight strip majorant)
open VariableBounds (Family PathOutput)

section Modes
variable {T : Type*} [TopologicalSpace T] [SecondCountableTopology T]
  {s : Finset (Fin n)} {D : Set ℝ} [CompactSpace D] [Nonempty D] {α C : ℝ}
  {L : ℝ → ℝ × ℝ → ℂ} {a : T → ℝ} {b : T → Fin n → ℝ → ℝ → ℂ}
  {B : T → Fin n → ℝ → ℝ} {g : Fin n → ℝ → ℝ}

theorem mode_bound (W : Family m s D α C L a b B g) :
    ∃ v : Ω → ℝ, Integrable v μₙ ∧ ∀ k t, ‖W.modes k t‖ ≤ v k := by
  let q := C * 8 ^ Fintype.card (Fin n) * ∫ z, majorant α z ∂strip
  obtain ⟨y⟩ := ‹Nonempty D›
  have hc := (W.kernel y y.property).nonneg
  have hq : 0 ≤ q := mul_nonneg (by positivity) (integral_nonneg (Multilinear.majorant_nonneg _))
  refine ⟨_,(Integrable.fin_nat_prod W.integrable).mul_const q,?_⟩
  intro k t
  have hn (i : Fin n) : 0 ≤ weight s (a t) (B t) i (k i) := by
    have h := W.weight_bounds t y i (k i)
    exact h.1.trans h.2.1
  have hg : 0 ≤ ∏ i, g i (k i) :=
    Finset.prod_nonneg fun i _ => (hn i).trans (W.sup i _ _)
  apply (ContinuousMap.norm_le _ (mul_nonneg hg hq)).mpr
  intro z
  exact (Multilinear.mode_estimate 0 W.alpha_pos W.alpha_lt (W.inputs t z z.property)
    (W.kernel z z.property) k).2.trans (mul_le_mul_of_nonneg_right
      (Finset.prod_le_prod₀ (fun i _ => hn i) (fun i _ => W.sup i _ _)) hq)

local instance space (K : CompactExhaustion T) (j : ℕ) : CompactSpace (K j) :=
  isCompact_iff_compactSpace.mp (K.isCompact j)

/-- The full two-free-slot setting of Lemma 3.6 allows continuous
coefficients for the two distinguished inputs. -/
theorem mode_absolute [T2Space T] [Nonempty T]
    (W : Family m s D α C L a b B g) (hm : FrequencyMeasure m) (K : CompactExhaustion T)
    {G : ℝ → C(T,C(D,ℂ))} (out : PathOutput m W.modes G)
    (hg : ∀ j, Integrable (fun x => (G x).restrict (K j)) m) :
    let R := law m n
    ∃ u : ℝ → ℝ, Integrable u m ∧
      ∀ᵐ x ∂m, (∀ᵐ k ∂R.fibre x, ∑ i, k i = x) ∧
        ∀ t, ‖G x t‖ ≤ u x ∧
          Integrable (fun k => R.factor x k • W.modes k t) (R.fibre x) ∧
          G x t = ∫ k, R.factor x k • W.modes k t ∂R.fibre x := by
  intro R
  obtain ⟨v,hv,hb⟩ := mode_bound W
  have hi (j : ℕ) : Integrable (fun k => (W.modes k).restrict (K j)) μₙ := by
    refine hv.mono' (W.modes_measurable K j) (ae_of_all _ fun k => ?_)
    have hp := (norm_nonneg _).trans (hb k (Classical.arbitrary T))
    exact (ContinuousMap.norm_le _ hp).mpr fun t => hb k t.val
  have hr (j : ℕ) : Represents m (fun k => (W.modes k).restrict (K j))
      (fun x => (G x).restrict (K j)) := by
    intro U hU
    apply ContinuousMap.ext
    intro t
    rw [ContinuousMap.integral_apply (hg j).integrableOn,
      ContinuousMap.integral_apply (hi j).integrableOn]
    exact Push.represents_of_tests (out.tests t.val) U hU
  obtain ⟨u,hu,_,hdom⟩ := R.majorant hm K hi hg hr hv hb
  refine ⟨u,hu,?_⟩
  filter_upwards [R.paths hm K hi hg hr,hdom] with x hx hw
  exact ⟨hx.1,fun t => ⟨hw t,hx.2.2 t⟩⟩

end Modes

open ParameterJets ParameterJets.Input VerticalJet

section Jets
variable {T : Type*} [TopologicalSpace T] [Nonempty T] [SecondCountableTopology T]
  {E : Set ℝ} [CompactSpace E] {r : ℕ} (P : Input T E n r) (H : P.Domain m)

include H in
theorem one_term (j : Fin (r+1)) (a : Index n j.val) :
    ∃ g : Ω → ℝ, Integrable g μₙ ∧
      ∀ k t, ‖(P.family H j a).modes k t‖ ≤ g k := by
  have : Nonempty E := P.nonempty
  exact mode_bound (P.family H j a)

include H in
theorem one_order (j : Fin (r+1)) :
    ∃ g : Ω → ℝ, Integrable g μₙ ∧ ∀ k t, ‖coord E r j (P.jet k t)‖ ≤ g k := by
  choose g hi hb using one_term P H j
  refine ⟨_,integrable_finsetSum Finset.univ
    (f := fun a k => ‖multiplicity a‖ * g a k) (fun a _ => (hi a).const_mul _),?_⟩
  intro k t
  rw [← component_val,P.coordinate H]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hb a k t) (norm_nonneg _)

include H in
theorem whole_jet :
    ∃ g : Ω → ℝ, Integrable g μₙ ∧ ∀ k t, ‖P.jet k t‖ ≤ g k := by
  choose g hi hb using one_order P H
  refine ⟨_,integrable_finsetSum Finset.univ (f := g) (fun j _ => hi j),?_⟩
  intro k t
  rw [norm_eq_sum E r]
  exact Finset.sum_le_sum fun j _ => hb j k t

variable [T2Space T]
attribute [local instance] space

/-- With the a.e. envelopes of Remark 3.2, every compatible output of the
jet pushforward is represented on the original input. The same integrable
majorant applies on all compact pieces of the parameter interval. -/
theorem absolute (h : P.AeDomain m) (hm : FrequencyMeasure m) (K : CompactExhaustion T)
    {G : ℝ → C(T,Jet E r)} (hg : P.Pushed (μ := m) K G) :
    let D := law m n
    ∃ B : ℝ → ℝ, Integrable B m ∧
      ∀ᵐ x ∂m, (∀ᵐ k ∂D.fibre x, ∑ i, k i = x) ∧
        (∀ j, Integrable (fun k => D.factor x k • (P.jet k).restrict (K j)) (D.fibre x)) ∧
        ∀ t, ‖G x t‖ ≤ B x ∧
          Integrable (fun k => D.factor x k • P.jet k t) (D.fibre x) ∧
          G x t = ∫ k, D.factor x k • P.jet k t ∂D.fibre x := by
  intro D
  obtain ⟨Q,d,_,_,_,_,he⟩ := normalize h
  have hq : Q.Pushed (μ := m) K G := hg.congr he.symm
  obtain ⟨g,hi,hb⟩ := whole_jet Q d
  obtain ⟨B,hB,_,hdom⟩ := D.majorant hm K (Q.jet_integrable d K) hq.compact hq.regions hi hb
  have hp (j : ℕ) : Integrable (fun k => (P.jet k).restrict (K j)) μₙ := by
    apply (Q.jet_integrable d K j).congr
    filter_upwards [he] with k hk
    rw [hk]
  refine ⟨B,hB,?_⟩
  filter_upwards [D.paths hm K hp hg.compact hg.regions,hdom] with x hx hu
  exact ⟨hx.1,hx.2.1,fun t => ⟨hu t,hx.2.2 t⟩⟩

end Jets

end Gsqg.ParameterFibres

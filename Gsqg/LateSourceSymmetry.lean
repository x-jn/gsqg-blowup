module

public import Gsqg.LateSelection
public import Gsqg.LateSynthesis
public import Gsqg.SourceMeasurable
public import Gsqg.SourceLinearReflection
public import Gsqg.LateSymbolLimit

@[expose] public section

/-!
# Physical evenness and the nonzero source in Proposition 5.9

Horizontal constants in the combined physical source are immaterial.
Reflection of a mixed Fourier density preserves the integer atoms. We
test the two symmetries on horizontal increments, including both edges
of each vertical face, and then obtain one exceptional set of frequencies
valid on the entire closed time interval.
-/
noncomputable section
open Filter Set MeasureTheory TopologicalSpace
open scoped Gsqg.GraphFront ComplexConjugate Topology
namespace Gsqg.LateSourceSymmetry

open Weighted (Front both)
open WaveSymmetry (sigma)
open WaveKernel (value)
open GraphNegative (jet)
open StarProduct (synth)
open LateSpace (Params J)
open LateSelection (Source Input)
open Mixed (mixed)

set_option maxRecDepth 4600
set_option maxHeartbeats 550000

variable {F : Front} {p : Params} {f : ℝ → J F}

def mirror (F : Front) : J F →L[ℂ] J F :=
  ⟨sigma F 1,LateSpace.sigma_cont F⟩

theorem flip_integrable (h : Integrable f mixed) :
    Integrable (fun k => f (-k)) mixed := by
  let := LateSynthesis.neg_invariant
  exact (Measure.measurePreserving_neg mixed).integrable_comp_of_integrable h

theorem synth_flip (f : ℝ → J F) (x : ℝ) :
    synth mixed (fun k => f (-k)) x = synth mixed f (-x) := by
  let := LateSynthesis.neg_invariant
  unfold synth
  conv_rhs => rw [← integral_neg_eq_self]
  simp only [neg_mul_neg]

theorem synth_mirror (h : Integrable f mixed) (x : ℝ) :
    synth mixed (-(fun k => mirror F (f (-k)))) x = -mirror F (synth mixed f (-x)) := by
  rw [← synth_flip,← StarProduct.synth_map _ (flip_integrable h)]
  simp only [synth,Pi.neg_apply,smul_neg,integral_neg]

theorem synth_jet (h : Integrable f mixed) (x : ℝ) :
    synth mixed (fun k => jet (both F) 1 (f (-k))) x = jet (both F) 1 (synth mixed f x) := by
  let := LateSynthesis.neg_invariant
  unfold synth
  rw [← (jet (both F) 1).integral_comp_comm
    (Push.integrable_phase (S := fun k => k) h measurable_id x)]
  conv_rhs => rw [← integral_neg_eq_self]
  simp only [GraphNegative.jet_smul,← Complex.exp_conj,Complex.conj_I,
    Complex.conj_ofReal,neg_mul,Complex.ofReal_neg,mul_neg,neg_neg,map_mul,map_neg]

def increment (f : ℝ → J F) (x : ℝ) := synth mixed f x - synth mixed f 0

/-- Reality and evenness in both coordinates modulo horizontal constants. -/
structure Physical (f : ℝ → J F) : Prop where
  integrable : Integrable f mixed
  real : ∀ x, jet (both F) 1 (increment f x) = increment f x
  even : ∀ x, mirror F (increment f (-x)) = -increment f x

theorem value_sub (u v : J F) {y : ℝ} (hy : y ∈ both F) :
    value F 1 (u-v) y = value F 1 u y - value F 1 v y := by
  simp only [value,map_sub,Compactness.rep_of_mem _ hy,sub_apply]

/-- The physical representative may have a complex vertical offset. -/
theorem Physical.of_values (h : Integrable f mixed) (U : ℝ → ℝ → ℝ) (c : ℝ → ℂ)
    (he : ∀ x y, y ∈ both F → U (-x) (-y) = U x y)
    (hu : ∀ x y, y ∈ both F → value F 1 (synth mixed f x) y = U x y + c y) :
    Physical f := by
  have hv (x y : ℝ) (hy : y ∈ both F) :
      value F 1 (increment f x) y = (U x y : ℂ) - U 0 y := by
    rw [increment,value_sub _ _ hy,hu _ _ hy,hu _ _ hy,add_sub_add_right_eq_sub]
  refine ⟨h,fun x => ?_,fun x => ?_⟩
  · apply WaveSymmetry.ext
    intro y hy
    rw [WaveSymmetry.jet_apply,hv _ _ hy,map_sub,Complex.conj_ofReal,Complex.conj_ofReal]
  · apply WaveSymmetry.ext
    intro y hy
    change value F 1 (sigma F 1 _) y = _
    have h0 := he 0 y hy
    rw [neg_zero] at h0
    rw [WaveSymmetry.sigma_apply,WaveSymmetry.value_neg,hv _ _ hy,
      hv _ _ ((WaveSymmetry.face F).mpr hy),he _ y hy,h0]

private theorem offset {E : Type*} [AddCommGroup E] {x y a b : E}
    (h : y - b = x - a) : x = y + (a-b) := by
  calc
    x = (x-a)+a := (sub_add_cancel ..).symm
    _ = y + (a-b) := by rw [← h]; abel

private theorem reflected {E : Type*} [AddCommGroup E] {x y a b : E}
    (h : y - b = -(x-a)) : x = -y + (a+b) := by
  calc
    x = -(-(x-a))+a := by rw [neg_neg,sub_add_cancel]
    _ = -y + (a+b) := by rw [← h]; abel

open VerticalJet (coordCLM)

/-- The difference of the two evaluations agrees definitionally with
the increments used to compare physical source decompositions. -/
def trace (f : ℝ → J F) (x : ℝ) (y : both F) : ℂ :=
  coordCLM _ _ 0 y (synth mixed f x) - coordCLM _ _ 0 y (synth mixed f 0)

def reflect (y : both F) : both F := ⟨-y.val,(WaveSymmetry.face F).mpr y.property⟩

theorem trace_increment (f : ℝ → J F) (x : ℝ) (y : both F) :
    value F 1 (increment f x) y = trace f x y := by
  rw [increment,value_sub _ _ y.property]
  simp only [value,Compactness.rep_of_mem _ y.property,trace,VerticalJet.coordCLM_apply]

theorem Physical.of_trace (h : Integrable f mixed)
    (hr : ∀ x y, conj (trace f x y) = trace f x y)
    (he : ∀ x y, trace f (-x) (reflect y) = trace f x y) : Physical f := by
  refine ⟨h,fun x => ?_,fun x => ?_⟩
  · apply WaveSymmetry.ext
    intro y hy
    rw [WaveSymmetry.jet_apply]
    simpa only [← trace_increment] using hr x ⟨y,hy⟩
  apply WaveSymmetry.ext
  intro y hy
  change value F 1 (sigma F 1 _) y = _
  rw [WaveSymmetry.sigma_apply,WaveSymmetry.value_neg]
  simpa only [← trace_increment,reflect] using congrArg Neg.neg (he x ⟨y,hy⟩)

theorem Physical.of_real_trace (h : Integrable f mixed) (U : ℝ → both F → ℝ)
    (hu : ∀ x y, trace f x y = (U x y : ℂ) - U 0 y)
    (he : ∀ x y, U (-x) (reflect y) = U x y) : Physical f := by
  apply Physical.of_trace h
  · intro x y
    rw [hu,map_sub,Complex.conj_ofReal,Complex.conj_ofReal]
  intro x y
  have h0 := he 0 y
  rw [neg_zero] at h0
  rw [hu,hu,he,h0]

theorem Physical.coefficients (h : Physical f) :
    ∀ᵐ k ∂mixed, k ≠ 0 →
      f (-k) = jet (both F) 1 (f k) ∧ sigma F 1 (jet (both F) 1 (f k)) = -f k := by
  let J₀ := jet (both F) 1
  have hr := SourceMeasurable.synth_eq_off_zero h.integrable
    (J₀.integrable_comp (flip_integrable h.integrable))
    (synth mixed f 0 - J₀ (synth mixed f 0)) (by
      intro x
      dsimp only [J₀,Function.comp_apply]
      rw [synth_jet h.integrable]
      have he := h.real x
      rw [increment,map_sub] at he
      exact offset he)
  have hm := SourceMeasurable.synth_eq_off_zero h.integrable
    ((mirror F).integrable_comp (flip_integrable h.integrable)).neg
    (synth mixed f 0 + mirror F (synth mixed f 0)) (by
      intro x
      rw [synth_mirror h.integrable]
      have he := h.even x
      rw [increment,increment,map_sub] at he
      exact reflected he)
  filter_upwards [hr,hm] with k hr hm
  intro hk
  have hr' : f (-k) = jet (both F) 1 (f k) := by
    rw [hr hk]
    exact (GraphNegative.jet_involutive _ _ _).symm
  refine ⟨hr',?_⟩
  rw [← hr']
  have he : f k = -sigma F 1 (f (-k)) := hm hk
  rw [he,neg_neg]

section Paths
variable {g : Source F}

/-- One-time integrability with almost-everywhere path continuity
gives joint strong measurability for the original representatives.
All time approximants take finitely many values in the closed slab. -/
theorem joint (hg : ∀ t ∈ Icc p.a 0, AEStronglyMeasurable (fun k => g k t) mixed)
    (hc : ∀ᵐ k ∂mixed, ContinuousOn (g k) (Icc p.a 0)) :
    AEStronglyMeasurable (Function.uncurry g)
      (mixed.prod (volume.restrict (Ioc p.a 0))) := by
  let I := Icc p.a (0:ℝ)
  let τ : ℝ → I := projIcc _ _ p.ha.2
  have hm : StronglyMeasurable τ := continuous_projIcc.stronglyMeasurable
  let s := hm.approx
  let ν := volume.restrict (Ioc p.a (0:ℝ))
  apply aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n (v : ℝ × ℝ) => g v.1 (s n v.2))
  · intro n
    let f (i : ↥(s n).range) (k : ℝ) := g k i.val
    have h (i : ↥(s n).range) : AEStronglyMeasurable (f i) mixed :=
      hg _ i.val.property
    let u (i : ↥(s n).range) := (h i).mk (f i)
    let v (r : ℝ) : ↥(s n).range := ⟨s n r,SimpleFunc.mem_range_self _ _⟩
    have hU : StronglyMeasurable (Function.uncurry u) :=
      stronglyMeasurable_uncurry_of_countable fun i => (h i).stronglyMeasurable_mk
    have hv : Measurable v := (s n).measurable.subtype_mk
    have he : ∀ᵐ k ∂mixed, ∀ i, f i k = u i k :=
      ae_all_iff.mpr fun i => (h i).ae_eq_mk
    refine (hU.comp_measurable ((hv.comp measurable_snd).prodMk measurable_fst)
      ).aestronglyMeasurable.congr ?_
    have hx : ∀ᵐ z ∂mixed.prod ν, ∀ i, f i z.1 = u i z.1 :=
      Measure.quasiMeasurePreserving_fst.ae he
    filter_upwards [hx] with z hz
    exact (hz (v z.2)).symm
  have hx : ∀ᵐ z ∂mixed.prod ν, ContinuousOn (g z.1) I :=
    Measure.quasiMeasurePreserving_fst.ae hc
  have ht : ∀ᵐ z ∂mixed.prod ν, z.2 ∈ Ioc p.a (0:ℝ) :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hx,ht] with z hz h
  have hu := ((continuousOn_iff_continuous_domRestrict.mp hz).tendsto (τ z.2)).comp
    (hm.tendsto_approx z.2)
  change Tendsto _ atTop (𝓝 (g z.1 (τ z.2))) at hu
  rw [show τ z.2 = ⟨z.2,Ioc_subset_Icc_self h⟩ from projIcc_of_mem _ _] at hu
  exact hu

/-- The combined source coefficient has the required pair of
symmetries at all times outside a single null set of frequencies.
No continuity at the output zero atom is used here. -/
theorem simultaneous (hp : ∀ t ∈ Icc p.a 0, Physical (fun k => g k t))
    (hc : ∀ᵐ k ∂mixed, k ≠ 0 → ContinuousOn (g k) (Icc p.a 0)) :
    ∀ᵐ k ∂mixed, k ≠ 0 → ∀ t ∈ Icc p.a 0,
      g (-k) t = jet (both F) 1 (g k t) ∧ sigma F 1 (jet (both F) 1 (g k t)) = -g k t := by
  let I := Icc p.a (0:ℝ)
  let _ : Nonempty I := ⟨⟨p.a,le_rfl,p.ha.2⟩⟩
  have he : ∀ᵐ k ∂mixed, ∀ n : ℕ, k ≠ 0 →
      g (-k) (denseSeq I n) = jet (both F) 1 (g k (denseSeq I n)) ∧
      sigma F 1 (jet (both F) 1 (g k (denseSeq I n))) = -g k (denseSeq I n) :=
    ae_all_iff.mpr fun n => (hp _ (denseSeq I n).property).coefficients
  filter_upwards [hc,LateSpace.ae_neg hc,he] with k h h' ht
  intro hk t hmem
  have h₁ := continuousOn_iff_continuous_domRestrict.mp (h hk)
  have h₂ := continuousOn_iff_continuous_domRestrict.mp (h' (neg_ne_zero.mpr hk))
  have h₃ := (jet (both F) 1).continuous.comp h₁
  have h₄ := (LateSpace.sigma_cont F).comp h₃
  have hx := (denseRange_denseSeq I).equalizer h₂ h₃ (funext fun n => (ht n hk).1)
  have hy := (denseRange_denseSeq I).equalizer h₄ h₁.neg (funext fun n => (ht n hk).2)
  exact ⟨congrFun hx ⟨t,hmem⟩,congrFun hy ⟨t,hmem⟩⟩

theorem input_of_joint (hj : AEStronglyMeasurable (Function.uncurry g)
      (mixed.prod (volume.restrict (Ioc p.a 0))))
    (hp : ∀ t ∈ Icc p.a 0, Physical (fun k => g k t))
    (hc : ∀ᵐ k ∂mixed, k ≠ 0 → ContinuousOn (g k) (Icc p.a 0)) :
    Input p g := by
  have h := simultaneous hp hc
  refine ⟨hj,?_,?_⟩
  · filter_upwards [h] with k hk
    intro hne
    exact ae_restrict_of_forall_mem measurableSet_Icc fun t ht => (hk hne t ht).1
  filter_upwards [h] with k hk
  intro hpos
  exact ae_restrict_of_forall_mem measurableSet_Icc fun t ht => (hk hpos.ne' t ht).2

theorem input (hp : ∀ t ∈ Icc p.a 0, Physical (fun k => g k t))
    (hc : ∀ᵐ k ∂mixed, ContinuousOn (g k) (Icc p.a 0)) :
    Input p g :=
  input_of_joint (joint (fun t ht => (hp t ht).integrable.aestronglyMeasurable) hc)
    hp (hc.mono fun _ h _ => h)

theorem add {g' : Source F} (h : Input p g) (h' : Input p g') :
    Input p (g+g') := by
  refine ⟨h.joint.add h'.joint,?_,?_⟩
  · filter_upwards [h.real,h'.real] with k h₀ h₁
    intro hk
    filter_upwards [h₀ hk,h₁ hk] with t ht hu
    simp only [Pi.add_apply,map_add,ht,hu]
  filter_upwards [h.even,h'.even] with k h₀ h₁
  intro hk
  filter_upwards [h₀ hk,h₁ hk] with t ht hu
  simp only [Pi.add_apply,map_add,ht,hu,neg_add]

end Paths

section Cutoff
open LateSpace (Space raw)
variable {α d : ℝ} (ha : 0 < α) (h1 : α < 1) (hd : 8 ≤ d)
    {lam : ℝ → ℝ} (hl : ContinuousOn lam (Icc p.a 0))
    (hp : ∀ t ∈ Icc p.a 0, 0 < lam t) (z : Space F p)

def cutoff (lam : ℝ → ℝ) (z : Space F p) : Source F :=
  fun k t => SourceCutoff.discrepancy ha h1 hd F (lam t*k) (raw z k t)

include hl hp in
theorem cutoff_continuous (k : ℝ) :
    ContinuousOn (cutoff ha h1 hd lam z k) (Icc p.a 0) := by
  by_cases hk : k = 0
  · subst k
    apply (continuousOn_const (c := (0 : J F))).congr
    intro t _
    rw [cutoff,LateSpace.raw_zero,map_zero]
  exact (SourceCutoff.discrepancy_continuous ha h1 hd hl hp hk).clm_apply
    (LateSpace.raw_continuous z k).continuousOn

private theorem measurable_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {A : ℝ → X →L[ℂ] X} {u : ℝ → X}
    (h : ContinuousOn A {0}ᶜ) (hu : AEStronglyMeasurable u mixed) :
    AEStronglyMeasurable (fun k => A k (u k)) mixed := by
  have he : Continuous (fun x : (X →L[ℂ] X) × X => x.1 x.2) :=
    continuous_fst.clm_apply continuous_snd
  have hm := h.stronglyMeasurable_of_countable_compl (by simp)
  exact he.comp_aestronglyMeasurable (hm.aestronglyMeasurable.prodMk hu)

include hp in
theorem cutoff_measurable (t : ℝ) (ht : t ∈ Icc p.a 0) :
    AEStronglyMeasurable (fun k => cutoff ha h1 hd lam z k t) mixed := by
  let D : Set ℝ := {0}ᶜ
  have hD : ContinuousOn (fun k => SourceCutoff.discrepancy ha h1 hd F (lam t*k)) D := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous (fun k : D => lam t * k.val) :=
      continuous_const.mul continuous_subtypeVal
    exact ((SlowSymbol.symbol ha h1 hd F 1).continuous.comp hc).sub
      (LateSymbolLimit.full_cont ha h1 F hc fun k => mul_ne_zero (hp t ht).ne' k.property)
  have he : AEStronglyMeasurable (fun k => raw z k t) mixed :=
    (continuous_eval_const (p.clamp t)).comp_aestronglyMeasurable (LateSpace.rep_meas z)
  exact measurable_apply hD he

theorem cutoff_pair (lam : ℝ → ℝ) (z : Space F p) (k t : ℝ) :
    cutoff ha h1 hd lam z (-k) t = jet (both F) 1 (cutoff ha h1 hd lam z k t) ∧
    sigma F 1 (jet (both F) 1 (cutoff ha h1 hd lam z k t)) = -cutoff ha h1 hd lam z k t := by
  obtain ⟨hr,he⟩ := SourceLinearReflection.discrepancy ha h1 hd F (lam t*k) (raw z (-k) t)
  rw [LateSpace.raw_real] at hr
  rw [LateSpace.raw_odd] at he
  simp only [cutoff,mul_neg]
  have h := (GraphNegative.jet_involutive (both F) 1 _).symm.trans
    (congrArg (jet (both F) 1) hr)
  rw [← h]
  exact ⟨rfl,he⟩

include hl hp in
/-- No unweighted frequency integrability of the singular multiplier
is needed. Its application is zero at the atom, and elsewhere the
operator depends continuously on time along the physical strip. -/
theorem cutoff_input : Input p (cutoff ha h1 hd lam z) :=
  ⟨joint (cutoff_measurable ha h1 hd hp z)
    (Eventually.of_forall (cutoff_continuous ha h1 hd hl hp z)),
    Eventually.of_forall fun k _ => Eventually.of_forall fun t =>
      (cutoff_pair ha h1 hd lam z k t).1,
    Eventually.of_forall fun k _ => Eventually.of_forall fun t =>
      (cutoff_pair ha h1 hd lam z k t).2⟩

include hl hp in
/-- Combining the singular and integrable pieces supplies both
analytic side conditions in LateParameters.Prepared.data. -/
theorem combined {g : Source F}
    (hg : ∀ t ∈ Icc p.a 0, Physical (fun k => g k t))
    (h₀ : ∀ t ∈ Icc p.a 0, g 0 t = 0)
    (hc : ∀ᵐ k ∂mixed, k ≠ 0 → ContinuousOn (g k) (Icc p.a 0)) :
    Input p (cutoff ha h1 hd lam z + g) ∧
    ∀ᵐ k ∂mixed, ContinuousOn ((cutoff ha h1 hd lam z + g) k) (Icc p.a 0) := by
  have h' : ∀ᵐ k ∂mixed, ContinuousOn (g k) (Icc p.a 0) := by
    filter_upwards [hc] with k hk
    by_cases h : k = 0
    · subst k
      exact (continuousOn_const (c := (0 : J F))).congr h₀
    exact hk h
  refine ⟨add (cutoff_input ha h1 hd hl hp z) (input hg h'),?_⟩
  filter_upwards [h'] with k hk
  exact (cutoff_continuous ha h1 hd hl hp z k).add hk


include hl hp in
/-- This form accepts the complex-valued field used to compare the
seven residuals, with any value for the discarded output atom. -/
theorem combined_field {g : Source F} {U : Icc p.a 0 → ℝ → both F → ℂ}
    (hj : AEStronglyMeasurable (Function.uncurry g)
      (mixed.prod (volume.restrict (Ioc p.a 0))))
    (hg : ∀ t : Icc p.a 0, Integrable (fun k => g k t) mixed)
    (hv : ∀ t : Icc p.a 0, ∀ x y, trace (fun k => g k t) x y = U t x y - U t 0 y)
    (hr : ∀ t x y, conj (U t x y) = U t x y)
    (he : ∀ t x y, U t (-x) (reflect y) = U t x y)
    (hc : ∀ᵐ k ∂mixed, k ≠ 0 → ContinuousOn (g k) (Icc p.a 0)) :
    Input p (cutoff ha h1 hd lam z + g) ∧
    ∀ᵐ k ∂mixed, k ≠ 0 → ContinuousOn ((cutoff ha h1 hd lam z + g) k) (Icc p.a 0) := by
  have h : ∀ t ∈ Icc p.a 0, Physical (fun k => g k t) := by
    intro t ht
    let s : Icc p.a 0 := ⟨t,ht⟩
    apply Physical.of_trace (hg s)
    · intro x y
      rw [hv s,map_sub,hr,hr]
    intro x y
    have h0 := he s 0 y
    rw [neg_zero] at h0
    rw [hv s,hv s,he,h0]

  refine ⟨add (cutoff_input ha h1 hd hl hp z) (input_of_joint hj h hc),?_⟩
  filter_upwards [hc] with k hk
  exact fun hne => (cutoff_continuous ha h1 hd hl hp z k).add (hk hne)

end Cutoff

end Gsqg.LateSourceSymmetry

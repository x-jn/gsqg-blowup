module

public import Gsqg.LateSourceSymmetry
public import Gsqg.LateSourceScale
public import Gsqg.Plane.RealStrip.SelectionBasic

@[expose] public section

/-!
# Reality of the source at nonzero frequencies

Horizontal increments remove the free constant in the physical flux.
Fourier uniqueness is applied to the integrable terms before adding the
cutoff discrepancy. The latter, including its singular scalar, is paired
directly at each frequency. The mixed measure retains every integer atom.
-/
noncomputable section
open Filter Set MeasureTheory TopologicalSpace
open scoped Gsqg.GraphFront ComplexConjugate Topology
namespace Gsqg.Plane.RealStrip.LateSourceSymmetry

open Weighted (Front both)
open WaveKernel (value)
open GraphNegative (jet)
open StarProduct (synth)
open LateSpace (Params J)
open LateSelection (Source)
open Correction (Input Space raw)
open Gsqg.LateSourceSymmetry (increment trace trace_increment synth_jet flip_integrable joint value_sub)
open Mixed (mixed)

set_option maxRecDepth 4600
set_option maxHeartbeats 550000

variable {F : Front} {p : Params} {f : ℝ → J F}

/-- Reality modulo a horizontal constant that may depend on the vertical label. -/
structure Physical (f : ℝ → J F) : Prop where
  integrable : Integrable f mixed
  real : ∀ x, jet (both F) 1 (increment f x) = increment f x

/-- The physical representative may have a complex vertical offset. -/
theorem Physical.of_values (h : Integrable f mixed) (U : ℝ → ℝ → ℝ) (c : ℝ → ℂ)
    (hu : ∀ x y, y ∈ both F → value F 1 (synth mixed f x) y = U x y + c y) :
    Physical f := by
  have hv (x y : ℝ) (hy : y ∈ both F) :
      value F 1 (increment f x) y = (U x y : ℂ) - U 0 y := by
    rw [increment,value_sub _ _ hy,hu _ _ hy,hu _ _ hy,add_sub_add_right_eq_sub]
  refine ⟨h,fun x => ?_⟩
  apply WaveSymmetry.ext
  intro y hy
  rw [WaveSymmetry.jet_apply,hv _ _ hy,map_sub,Complex.conj_ofReal,Complex.conj_ofReal]

private theorem offset {E : Type*} [AddCommGroup E] {x y a b : E}
    (h : y - b = x - a) : x = y + (a-b) := by
  calc
    x = (x-a)+a := (sub_add_cancel ..).symm
    _ = y + (a-b) := by rw [← h]; abel

theorem Physical.of_trace (h : Integrable f mixed)
    (hr : ∀ x y, conj (trace f x y) = trace f x y) : Physical f := by
  refine ⟨h,fun x => ?_⟩
  apply WaveSymmetry.ext
  intro y hy
  rw [WaveSymmetry.jet_apply]
  simpa only [← trace_increment] using hr x ⟨y,hy⟩

theorem Physical.of_real_trace (h : Integrable f mixed) (U : ℝ → both F → ℝ)
    (hu : ∀ x y, trace f x y = (U x y : ℂ) - U 0 y) : Physical f := by
  apply Physical.of_trace h
  intro x y
  rw [hu,map_sub,Complex.conj_ofReal,Complex.conj_ofReal]

theorem Physical.coefficients (h : Physical f) :
    ∀ᵐ k ∂mixed, k ≠ 0 →
      f (-k) = jet (both F) 1 (f k) := by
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
  filter_upwards [hr] with k hk
  intro hne
  rw [hk hne]
  exact (GraphNegative.jet_involutive _ _ _).symm

section Paths
variable {g : Source F}

/-- The same exceptional set works on the entire closed slab, including the join. -/
theorem simultaneous (hp : ∀ t ∈ Icc p.a 0, Physical (fun k => g k t))
    (hc : ∀ᵐ k ∂mixed, k ≠ 0 → ContinuousOn (g k) (Icc p.a 0)) :
    ∀ᵐ k ∂mixed, k ≠ 0 → ∀ t ∈ Icc p.a 0,
      g (-k) t = jet (both F) 1 (g k t) := by
  let I := Icc p.a (0:ℝ)
  let _ : Nonempty I := ⟨⟨p.a,le_rfl,p.ha.2⟩⟩
  have he : ∀ᵐ k ∂mixed, ∀ n : ℕ, k ≠ 0 →
      g (-k) (denseSeq I n) = jet (both F) 1 (g k (denseSeq I n)) :=
    ae_all_iff.mpr fun n => (hp _ (denseSeq I n).property).coefficients
  filter_upwards [hc,LateSpace.ae_neg hc,he] with k h h' ht
  intro hk t hmem
  have h₁ := continuousOn_iff_continuous_domRestrict.mp (h hk)
  have h₂ := continuousOn_iff_continuous_domRestrict.mp (h' (neg_ne_zero.mpr hk))
  have h₃ := (jet (both F) 1).continuous.comp h₁
  have hx := (denseRange_denseSeq I).equalizer h₂ h₃ (funext fun n => ht n hk)
  exact congrFun hx ⟨t,hmem⟩

theorem simultaneous_atom (hp : ∀ t ∈ Icc p.a 0, Physical (fun k => g k t))
    (hc : ∀ᵐ k ∂mixed, k ≠ 0 → ContinuousOn (g k) (Icc p.a 0))
    (n : ℤ) (hn : n ≠ 0) : ∀ t ∈ Icc p.a 0,
      g (-(n:ℝ)) t = jet (both F) 1 (g n t) :=
  (Mixed.ae_mixed_iff.mp (simultaneous hp hc)).2 n (Int.cast_ne_zero.mpr hn)

theorem input_of_joint (hj : AEStronglyMeasurable (Function.uncurry g)
      (mixed.prod (volume.restrict (Ioc p.a 0))))
    (hp : ∀ t ∈ Icc p.a 0, Physical (fun k => g k t))
    (hc : ∀ᵐ k ∂mixed, k ≠ 0 → ContinuousOn (g k) (Icc p.a 0)) :
    Input p g := by
  have h := simultaneous hp hc
  refine ⟨hj,?_⟩
  filter_upwards [h] with k hk
  intro hne
  exact ae_restrict_of_forall_mem measurableSet_Icc fun t ht => hk hne t ht

theorem input (hp : ∀ t ∈ Icc p.a 0, Physical (fun k => g k t))
    (hc : ∀ᵐ k ∂mixed, ContinuousOn (g k) (Icc p.a 0)) :
    Input p g :=
  input_of_joint (joint (fun t ht => (hp t ht).integrable.aestronglyMeasurable) hc)
    hp (hc.mono fun _ h _ => h)

theorem add {g' : Source F} (h : Input p g) (h' : Input p g') :
    Input p (g+g') := by
  refine ⟨h.joint.add h'.joint,?_⟩
  filter_upwards [h.real,h'.real] with k h₀ h₁
  intro hk
  filter_upwards [h₀ hk,h₁ hk] with t ht hu
  simp only [Pi.add_apply,map_add,ht,hu]

end Paths

section Cutoff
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
    rw [cutoff,Correction.raw_zero,map_zero]
  exact (SourceCutoff.discrepancy_continuous ha h1 hd hl hp hk).clm_apply
    (Correction.raw_continuous z k).continuousOn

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
    (continuous_eval_const (p.clamp t)).comp_aestronglyMeasurable (Correction.rep_meas z)
  exact measurable_apply hD he

/-- No unweighted integrability is needed for the scalar containing the signed mean. -/
theorem scalar_pair (α d : ℝ) (lam : ℝ → ℝ) (z : Space F p) (k t : ℝ) :
    conj (SourceCutoff.rank (α := α) (d := d) F (lam t * -k) (raw z (-k) t)) =
      SourceCutoff.rank (α := α) (d := d) F (lam t * k) (raw z k t) := by
  rw [mul_neg,(SourceLinearReflection.rank α d F (lam t*k) (raw z (-k) t)).1,
    Correction.raw_real]

theorem scalar_zero (α d : ℝ) (lam : ℝ → ℝ) (z : Space F p) (t : ℝ) :
    SourceCutoff.rank (α := α) (d := d) F (lam t * 0) (raw z 0 t) = 0 := by
  simp only [SourceCutoff.rank,← LateSymbolLimit.meanCLM_eq,Correction.raw_zero,map_zero,mul_zero]

include ha h1 hd hl hp in
/-- Continuity is in time at fixed frequency. The zero row vanishes and
the nonzero rows may approach the singular frequency arbitrarily closely. -/
theorem scalar_continuous (k : ℝ) :
    ContinuousOn (fun t => SourceCutoff.rank (α := α) (d := d) F (lam t*k) (raw z k t))
      (Icc p.a 0) := by
  by_cases hk : k = 0
  · subst k
    exact (continuousOn_const (c := (0 : ℂ))).congr (fun t _ => scalar_zero α d lam z t)
  rw [continuousOn_iff_continuous_domRestrict]
  have hc : Continuous (fun t : Icc p.a 0 => lam t * k) :=
    (continuousOn_iff_continuous_domRestrict.mp hl).mul continuous_const
  have hs := LateSymbolLimit.singular_cont ha h1 hd hc
    (fun t => mul_ne_zero (hp t t.property).ne' hk)
  have hm := (LateSymbolLimit.meanCLM F).continuous.comp (Correction.raw_continuous z k)
  change Continuous (fun t : Icc p.a 0 =>
    SourceCutoff.rank (α := α) (d := d) F (lam t*k) (raw z k t))
  simp only [SourceCutoff.rank,← LateSymbolLimit.meanCLM_eq]
  exact hs.mul (hm.comp continuous_subtypeVal)

theorem cutoff_pair (lam : ℝ → ℝ) (z : Space F p) (k t : ℝ) :
    cutoff ha h1 hd lam z (-k) t = jet (both F) 1 (cutoff ha h1 hd lam z k t) := by
  have hr := (SourceLinearReflection.discrepancy ha h1 hd F (lam t*k) (raw z (-k) t)).1
  rw [Correction.raw_real] at hr
  simp only [cutoff,mul_neg]
  exact (GraphNegative.jet_involutive (both F) 1 _).symm.trans
    (congrArg (jet (both F) 1) hr)

/-- The actual sum, including the rank term, is paired for all times on
one full-measure set. This assertion makes no assumption on the zero atom. -/
theorem combined_pair {g : Source F} (lam : ℝ → ℝ)
    (hg : ∀ t ∈ Icc p.a 0, Physical (fun k => g k t))
    (hc : ∀ᵐ k ∂mixed, k ≠ 0 → ContinuousOn (g k) (Icc p.a 0)) :
    ∀ᵐ k ∂mixed, k ≠ 0 → ∀ t ∈ Icc p.a 0,
      (cutoff ha h1 hd lam z + g) (-k) t =
        jet (both F) 1 ((cutoff ha h1 hd lam z + g) k t) := by
  filter_upwards [simultaneous hg hc] with k hk
  intro hne t ht
  simp only [Pi.add_apply,map_add,cutoff_pair ha h1 hd lam z k t,hk hne t ht]

/-- Uniqueness also holds for the full source after adding the same
singular term. Only the two regular representatives enter Fourier
uniqueness. The result holds in particular at every nonzero atom. -/
theorem combined_unique {g g' : Source F} {U : Gsqg.LateSourceScale.Field F p}
    (lam : ℝ → ℝ) (hg : Gsqg.LateSourceScale.Realizes p g U)
    (hg' : Gsqg.LateSourceScale.Realizes p g' U)
    (hc : ∀ᵐ k ∂mixed, k ≠ 0 → ContinuousOn (g k) (Icc p.a 0))
    (hc' : ∀ᵐ k ∂mixed, k ≠ 0 → ContinuousOn (g' k) (Icc p.a 0)) :
    ∀ᵐ k ∂mixed, k ≠ 0 → EqOn ((cutoff ha h1 hd lam z + g) k)
      ((cutoff ha h1 hd lam z + g') k) (Icc p.a 0) := by
  have he : Gsqg.LateSourceParts.Same p g g' :=
    Gsqg.LateSourceParts.Same.of_values (fun t ht => hg.integrable ⟨t,ht⟩)
      (fun t ht => hg'.integrable ⟨t,ht⟩) (fun t ht x y =>
        (hg.values ⟨t,ht⟩ x y).trans (hg'.values ⟨t,ht⟩ x y).symm)
  filter_upwards [he.every_time hc hc'] with k hk
  intro hne t ht
  exact congrArg (cutoff ha h1 hd lam z k t + ·) (hk hne ht)

/-- At a nonzero integer the entire time path, including its cutoff
term, is independent of the regular representative and conjugate-paired. -/
theorem combined_atom {g g' : Source F} {U : Gsqg.LateSourceScale.Field F p}
    (lam : ℝ → ℝ) (hg : Gsqg.LateSourceScale.Realizes p g U)
    (hg' : Gsqg.LateSourceScale.Realizes p g' U)
    (hr : ∀ t x y, conj (U t x y) = U t x y)
    (hc : ∀ᵐ k ∂mixed, k ≠ 0 → ContinuousOn (g k) (Icc p.a 0))
    (hc' : ∀ᵐ k ∂mixed, k ≠ 0 → ContinuousOn (g' k) (Icc p.a 0))
    (n : ℤ) (hn : n ≠ 0) :
    EqOn ((cutoff ha h1 hd lam z + g) n) ((cutoff ha h1 hd lam z + g') n) (Icc p.a 0) ∧
    ∀ t ∈ Icc p.a 0, (cutoff ha h1 hd lam z + g) (-(n:ℝ)) t =
      jet (both F) 1 ((cutoff ha h1 hd lam z + g) n t) := by
  have h : ∀ t ∈ Icc p.a 0, Physical (fun k => g k t) := by
    intro t ht
    let s : Icc p.a 0 := ⟨t,ht⟩
    apply Physical.of_trace (hg.integrable s)
    intro x y
    have hv : trace (fun k => g k t) x y = U s x y - U s 0 y := hg.values s x y
    rw [hv,map_sub,hr,hr]
  exact ⟨(Mixed.ae_mixed_iff.mp (combined_unique ha h1 hd z lam hg hg' hc hc')).2 n
    (Int.cast_ne_zero.mpr hn),
    (Mixed.ae_mixed_iff.mp (combined_pair ha h1 hd z lam h hc)).2 n (Int.cast_ne_zero.mpr hn)⟩

include hl hp in
/-- No unweighted frequency integrability of the singular multiplier
is needed. Its application is zero at the atom, and elsewhere the
operator depends continuously on time along the physical strip. -/
theorem cutoff_input : Input p (cutoff ha h1 hd lam z) :=
  ⟨joint (cutoff_measurable ha h1 hd hp z)
    (Eventually.of_forall (cutoff_continuous ha h1 hd hl hp z)),
    Eventually.of_forall fun k _ => Eventually.of_forall fun t =>
      cutoff_pair ha h1 hd lam z k t⟩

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
    (hc : ∀ᵐ k ∂mixed, k ≠ 0 → ContinuousOn (g k) (Icc p.a 0)) :
    Input p (cutoff ha h1 hd lam z + g) ∧
    ∀ᵐ k ∂mixed, k ≠ 0 → ContinuousOn ((cutoff ha h1 hd lam z + g) k) (Icc p.a 0) := by
  have h : ∀ t ∈ Icc p.a 0, Physical (fun k => g k t) := by
    intro t ht
    let s : Icc p.a 0 := ⟨t,ht⟩
    apply Physical.of_trace (hg s)
    intro x y
    rw [hv s,map_sub,hr,hr]
  refine ⟨add (cutoff_input ha h1 hd hl hp z) (input_of_joint hj h hc),?_⟩
  filter_upwards [hc] with k hk
  exact fun hne => (cutoff_continuous ha h1 hd hl hp z k).add (hk hne)

end Cutoff

end Gsqg.Plane.RealStrip.LateSourceSymmetry

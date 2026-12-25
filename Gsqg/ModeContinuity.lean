module

public import Gsqg.Schur

@[expose] public section

/-!
# Joint continuity in the parameters of the multilinear modes

Lemma 3.6 (nl:mult). The integrable bound is locally uniform in all
parameters, including height. For a fixed displacement from the height,
continuity at a zero of the coefficient uses just a product of sup
bounds. These two observations permit a direct dominated convergence
argument without differentiating in frequency.
-/

noncomputable section

open MeasureTheory Filter Set
open scoped Topology
open Gsqg.Multilinear Gsqg.CauchyKernel

namespace Gsqg.ModeContinuity

section Families

variable {ι X : Type*} [Fintype ι] [TopologicalSpace X]
    {E : Set ℝ} {L : ℝ → ℝ × ℝ → ℂ}
    {a : X → ι → ℝ → ℂ} {b k : X → ι → ℝ} {l : X → ℝ}
    {α C c Q : ℝ} {s : Finset ι}

/-- Keep both the external parameter and the height free. -/
def family (L : ℝ → ℝ × ℝ → ℂ) (a : X → ι → ℝ → ℂ) (l : X → ℝ)
    (k : X → ι → ℝ) (p : X × ℝ) (z : ℝ × ℝ) : ℂ :=
  integrand (L p.2) (l p.1) 0 p.2 (fun i _ => a p.1 i) (k p.1) z

theorem family_continuous (z : ℝ × ℝ)
    (ha : ∀ x, ∀ y ∈ E, Inputs (Measure.dirac 0) s (l x) y E
      (fun i _ => a x i) (fun i _ => b x i))
    (hL : ∀ y ∈ E, KernelBound (Fintype.card ι) α C y E (L y))
    (hac : ∀ i, ContinuousOn (fun p : X × ℝ => a p.1 i p.2) (univ ×ˢ E))
    (hb : ∀ i, Continuous fun x => b x i)
    (hk : ∀ i, Continuous fun x => k x i) (hl : Continuous l)
    (hc : Continuous (fun y => L y z)) :
    ContinuousOn (fun p => family L a l k p z) (univ ×ˢ E) := by
  intro p hp
  let S : Set (X × ℝ) := univ ×ˢ E
  have ht : Tendsto (fun u : X × ℝ => L u.2 z) (𝓝[S] p) (𝓝 (L p.2 z)) :=
    (hc.comp continuous_snd).continuousWithinAt
  change Tendsto (fun u => family L a l k u z) (𝓝[S] p) (𝓝 (family L a l k p z))
  by_cases hz : L p.2 z = 0
  · have he : family L a l k p z = 0 := by simp [family, integrand, hz]
    rw [he]
    let d := fun x => ∏ i, 2 * b x i
    have hd : Continuous d := continuous_finsetProd _ (fun i _ => continuous_const.mul (hb i))
    refine squeeze_zero_norm' (a := fun u => ‖L u.2 z‖ * d u.1) ?_ ?_
    · refine eventually_nhdsWithin_of_forall fun u hu => ?_
      rw [family, integrand, norm_mul, norm_prod]
      by_cases h : L u.2 z = 0
      · simp [h]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => ?_)
      exact delta_free ((ha u.1 _ hu.2).bound i 0 u.2 hu.2)
        ((ha u.1 _ hu.2).bound i 0 _ ((hL _ hu.2).support z h))
    · simpa only [hz, norm_zero, zero_mul, Function.comp_apply] using
        ht.norm.mul ((hd.comp continuous_fst).continuousWithinAt.tendsto (x := p) (s := S))
  have hshift : Tendsto (fun u : X × ℝ => (u.1,u.2-z.2)) (𝓝[S] p)
      (𝓝[S] (p.1,p.2-z.2)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (show Continuous (fun u : X × ℝ => (u.1,u.2-z.2)) by fun_prop).continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin, ht.eventually_ne hz] with u hu hn
      exact ⟨mem_univ _, (hL _ hu.2).support z hn⟩
  refine ht.mul (tendsto_finsetProd _ (fun i _ => ?_))
  have h₁ := (hac i p hp).tendsto
  have h₂ := (hac i (p.1,p.2-z.2) ⟨mem_univ _, (hL _ hp.2).support z hz⟩).tendsto.comp hshift
  have h₃ : Continuous (fun u : X × ℝ => phase (k u.1 i * (0 - l u.1 * z.1))) := by
    have hki : Continuous (fun u : X × ℝ => k u.1 i) := (hk i).comp continuous_fst
    unfold phase
    fun_prop
  simp only [delta, mul_zero]
  exact (tendsto_const_nhds.mul h₁).sub (h₃.continuousWithinAt.tendsto.mul h₂)

variable [DecidableEq ι] [FirstCountableTopology X]

/-- Joint continuity in the external parameters and the profile height
under a locally bounded product majorant. No global bound on the
frequencies or the horizontal scale is required. -/
theorem joint (h₀ : 0 < α) (h₁ : α < 1)
    (ha : ∀ x, ∀ y ∈ E, Inputs (Measure.dirac 0) s (l x) y E
      (fun i _ => a x i) (fun i _ => b x i))
    (hL : ∀ y ∈ E, KernelBound (Fintype.card ι) α C y E (L y))
    (hac : ∀ i, ContinuousOn (fun p : X × ℝ => a p.1 i p.2) (univ ×ˢ E))
    (hb : ∀ i, Continuous fun x => b x i)
    (hk : ∀ i, Continuous fun x => k x i) (hl : Continuous l)
    (hc : ∀ z, Continuous (fun y => L y z)) :
    ContinuousOn (fun p : X × ℝ =>
      mode (L p.2) (l p.1) p.2 (fun i _ => a p.1 i) (k p.1)) (univ ×ˢ E) := by
  let D := fun x => (∏ i, weight s (l x) (fun j _ => b x j) i (k x i)) *
    (C * 8 ^ Fintype.card ι)
  have hD : Continuous D := by
    refine (continuous_finsetProd _ (fun i _ => ?_)).mul continuous_const
    by_cases hi : i ∈ s
    · simp only [weight, ite_eq_left hi]
      exact (continuous_const.add (hl.mul (hk i).abs)).mul (hb i)
    · simpa only [weight, ite_eq_right hi] using hb i
  have he (p : X × ℝ) :
      mode (L p.2) (l p.1) p.2 (fun i _ => a p.1 i) (k p.1) =
      ∫ z, family L a l k p z ∂strip := by
    unfold family
    rw [integral_mode]
    simp [phase]
  simp_rw [he]
  intro p hp
  let S : Set (X × ℝ) := univ ×ˢ E
  refine continuousWithinAt_of_dominated (F := family L a l k) ?_ ?_
    ((majorant_integrable h₀ h₁).const_mul (D p.1+1)) ?_
  · exact eventually_nhdsWithin_of_forall fun u hu =>
      (mode_estimate 0 h₀ h₁ (ha u.1 _ hu.2) (hL _ hu.2) (k u.1)).1.aestronglyMeasurable
  · have hd : ∀ᶠ u in 𝓝[S] p, D u.1 < D p.1 + 1 :=
      (hD.comp continuous_fst).continuousWithinAt.eventually
        (gt_mem_nhds (by simp))
    filter_upwards [hd, self_mem_nhdsWithin] with u hu hu'
    refine Eventually.of_forall fun z => ?_
    have h := integrand_bound 0 h₀ (ha u.1 _ hu'.2) (hL _ hu'.2) (k u.1) z
    rw [← mul_assoc] at h
    exact h.trans (mul_le_mul_of_nonneg_right hu.le (majorant_nonneg α z))
  · exact Eventually.of_forall fun z => family_continuous z ha hL hac hb hk hl (hc z) _ hp

/-- Continuous dependence in the C⁰ topology, not just at individual
heights. The compact-open topology of C(E,ℂ) is the uniform topology
for the compact profile E. -/
theorem in_sup (h₀ : 0 < α) (h₁ : α < 1)
    (ha : ∀ x, ∀ y ∈ E, Inputs (Measure.dirac 0) s (l x) y E
      (fun i _ => a x i) (fun i _ => b x i))
    (hL : ∀ y ∈ E, KernelBound (Fintype.card ι) α C y E (L y))
    (hac : ∀ i, ContinuousOn (fun p : X × ℝ => a p.1 i p.2) (univ ×ˢ E))
    (hb : ∀ i, Continuous fun x => b x i)
    (hk : ∀ i, Continuous fun x => k x i) (hl : Continuous l)
    (hc : ∀ z, Continuous (fun y => L y z)) :
    ∃ M : C(X,C(E,ℂ)), ∀ x y,
      M x y = mode (L y) (l x) y (fun i _ => a x i) (k x) := by
  let F := fun p : X × E => mode (L p.2) (l p.1) p.2 (fun i _ => a p.1 i) (k p.1)
  have hF : Continuous F :=
    (joint h₀ h₁ ha hL hac hb hk hl hc).comp_continuous
      (f := fun p : X × E => (p.1,(p.2:ℝ))) (by fun_prop)
      (fun p => ⟨mem_univ _,p.2.property⟩)
  exact ⟨(⟨F,hF⟩ : C(X × E,ℂ)).curry, fun _ _ => rfl⟩

end Families

section Space

/-- Extend by zero simply to express the formulas of the paper as
functions on the real line. The values outside E are immaterial. -/
def ext {E : Set ℝ} (f : C(E,ℂ)) : ℝ → ℂ :=
  Function.extend (Subtype.val : E → ℝ) f (fun _ => 0)

theorem ext_apply {E : Set ℝ} (f : C(E,ℂ)) {y : ℝ} (hy : y ∈ E) :
    ext f y = f ⟨y,hy⟩ :=
  Subtype.val_injective.extend_apply f (fun _ => 0) ⟨y,hy⟩

theorem ext_measurable {E : Set ℝ} (hE : MeasurableSet E) (f : C(E,ℂ)) :
    Measurable (ext f) :=
  (MeasurableEmbedding.subtypeVal hE).measurable_extend f.continuous.measurable measurable_const

theorem ext_joint {X : Type*} [TopologicalSpace X] {E : Set ℝ} [CompactSpace E]
    {f : X → C(E,ℂ)} (hf : Continuous f) :
    ContinuousOn (fun p : X × ℝ => ext (f p.1) p.2) (univ ×ˢ E) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  let h := fun p : ↥((univ : Set X) ×ˢ E) => (⟨p.1.2,p.2.2⟩ : E)
  have hh : Continuous h := by unfold h; fun_prop
  have hx : Continuous (fun p : ↥((univ : Set X) ×ˢ E) => f p.1.1) := by fun_prop
  convert hx.eval hh using 1
  funext p
  exact ext_apply _ p.2.2

variable {ι : Type*} {s : Finset ι} {E Jp Jm : Set ℝ}

/-- Parameters for Lemma 3.6. Use the graph topology of the derivative
on the C¹ factors. The derivative of a free factor is omitted by fixing
the second coordinate to zero, leaving all of C⁰ available for it.
Both the scale and the frequency vector vary in their ordinary topology. -/
abbrev Params (s : Finset ι) (E Jp Jm : Set ℝ) :=
  {p : ℝ × (ι → ℝ) × (ι → C(E,ℂ)) × (ι → C(E,ℂ)) //
    0 ≤ p.1 ∧ (∀ i ∉ s, p.2.2.2 i = 0) ∧
    ∀ i ∈ s, ∀ J ∈ ({Jp, Jm} : Set (Set ℝ)), DifferentiableOn ℝ (ext (p.2.2.1 i)) J ∧
      ∀ t ∈ J, derivWithin (ext (p.2.2.1 i)) J t = ext (p.2.2.2 i) t}

namespace Params

variable (p : Params s E Jp Jm)

/-- Scale. -/
def scale : ℝ := p.1.1

/-- Frequency tuple. -/
def freq : ι → ℝ := p.1.2.1

/-- Input profiles. -/
def profiles : ι → C(E,ℂ) := p.1.2.2.1

/-- Continuous derivative on the two closed components for paid factors. -/
def derivatives : ι → C(E,ℂ) := p.1.2.2.2

variable [CompactSpace E]

/-- The sum of the two sup norms, as in §3.1. -/
def bound (j : ι) : ℝ := ‖p.profiles j‖ + ‖p.derivatives j‖

theorem bound_free {j : ι} (hj : j ∉ s) : p.bound j = ‖p.profiles j‖ := by
  have hd : p.derivatives j = 0 := p.2.2.1 j hj
  rw [bound, hd, norm_zero, add_zero]

theorem bound_value (j : ι) {u : ℝ} (hu : u ∈ E) :
    ‖ext (p.profiles j) u‖ ≤ p.bound j := by
  rw [ext_apply _ hu]
  exact ((p.profiles j).norm_coe_le_norm _).trans (le_add_of_nonneg_right (norm_nonneg _))

theorem bound_derivative (hE : E = Jp ∪ Jm) (j : ι) (hj : j ∈ s)
    (J : Set ℝ) (hJ : J ∈ ({Jp,Jm} : Set (Set ℝ))) :
    DifferentiableOn ℝ (ext (p.profiles j)) J ∧
      ∀ t ∈ J, ‖derivWithin (ext (p.profiles j)) J t‖ ≤ p.bound j := by
  obtain ⟨hd,he⟩ := p.2.2.2 j hj J hJ
  refine ⟨hd, fun t ht => ?_⟩
  have ht' : t ∈ E := by
    rw [hE]
    rcases hJ with h|h
    · exact Or.inl (by rwa [← h])
    · have h' : J = Jm := h
      exact Or.inr (by rwa [← h'])
  have he' : derivWithin (ext (p.profiles j)) J t = ext (p.derivatives j) t := he t ht
  rw [he', ext_apply _ ht']
  exact ((p.derivatives j).norm_coe_le_norm _).trans (le_add_of_nonneg_left (norm_nonneg _))

end Params

end Space

section Estimates

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : Finset ι}
    {E Jp Jm : Set ℝ} [CompactSpace E] {α c Q : ℝ}
    {χ : ℝ → ℝ} {q : ℝ → ℂ}

omit [DecidableEq ι] in
theorem Params.inputs (p : Params s E Jp Jm) (hE : E = Jp ∪ Jm)
    (hp : Convex ℝ Jp) (hm : Convex ℝ Jm) (hsep : ∀ u ∈ Jp, ∀ v ∈ Jm, 1 ≤ |u-v|)
    (hn : s.card + 2 = Fintype.card ι) :
    ∀ y ∈ E, Inputs (Measure.dirac 0) s p.scale y E
      (fun i _ => ext (p.profiles i)) (fun i _ => p.bound i) := by
  have hEc : IsCompact E := isCompact_iff_compactSpace.mpr inferInstance
  exact inputs_of_components hE hp hm hsep hn p.2.1
    (fun i => (ext_measurable hEc.measurableSet (p.profiles i)).comp measurable_snd)
    (fun i _ _ ht => p.bound_value i ht) (fun i hi _ => p.bound_derivative hE i hi)
    (fun _ _ => integrable_dirac (by simp)) (fun _ _ => integrable_dirac (by simp))

/-- Absolute convergence, joint continuity in C⁰, and the actual sup
norm estimate (nl:Msup) of Lemma 3.6. -/
theorem joint_mode [Nonempty E]
    (hE : E = Jp ∪ Jm) (hp : Convex ℝ Jp) (hm : Convex ℝ Jm)
    (hsep : ∀ u ∈ Jp, ∀ v ∈ Jm, 1 ≤ |u-v|) (hn : s.card + 2 = Fintype.card ι)
    (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hχ : Measurable χ) (hχb : ∀ r, |χ r| ≤ 1)
    (hq : Continuous q) (hqb : ∀ t, ‖q t‖ ≤ Q) (hs : ∀ t ∉ E, q t = 0) :
    let L := coefficient (Fintype.card ι - 1) α c χ q
    ∃ M : C(Params s E Jp Jm, C(E,ℂ)), (∀ p y,
      M p y = mode (L y) p.scale y (fun i _ => ext (p.profiles i)) p.freq) ∧
      (∀ (p : Params s E Jp Jm) (y : E), Integrable
        (integrand (L y) p.scale 0 y (fun i _ => ext (p.profiles i)) p.freq) strip) ∧
      ∀ p, ‖M p‖ ≤ (∏ i, if i ∈ s then
        (1 + p.scale * |p.freq i|) * p.bound i else ‖p.profiles i‖) *
          (c * Q * 8 ^ Fintype.card ι * ∫ z, majorant α z ∂strip) := by
  let L := coefficient (Fintype.card ι - 1) α c χ q
  have ha := fun p : Params s E Jp Jm => p.inputs hE hp hm hsep hn
  have hL : ∀ y ∈ E, KernelBound (Fintype.card ι) α (c*Q) y E (L y) := by
    intro y _
    have hk := coefficient_bound (Fintype.card ι - 1) y h₀ h₁ hc hχ hχb hq hqb hs
    rw [show Fintype.card ι - 1 + 1 = Fintype.card ι by omega] at hk
    exact hk
  have hpr (i : ι) : Continuous (fun p : Params s E Jp Jm => p.profiles i) := by
    unfold Params.profiles
    fun_prop
  have hd (i : ι) : Continuous (fun p : Params s E Jp Jm => p.derivatives i) := by
    unfold Params.derivatives
    fun_prop
  have hb (i : ι) : Continuous (fun p : Params s E Jp Jm => p.bound i) :=
    (hpr i).norm.add (hd i).norm
  have hf (i : ι) : Continuous (fun p : Params s E Jp Jm => p.freq i) := by
    unfold Params.freq
    fun_prop
  have hl : Continuous (fun p : Params s E Jp Jm => p.scale) := by
    unfold Params.scale
    fun_prop
  obtain ⟨M,he⟩ := in_sup h₀ h₁ ha hL (fun i => ext_joint (hpr i)) hb hf hl
    (fun z => coefficient_continuous _ α c χ hq z)
  refine ⟨M, he, fun p y => (mode_estimate 0 h₀ h₁ (ha p _ y.2) (hL _ y.2) p.freq).1, ?_⟩
  intro p
  apply (ContinuousMap.norm_le_of_nonempty _).mpr
  intro y
  rw [he]
  refine (mode_estimate 0 h₀ h₁ (ha p _ y.2) (hL _ y.2) p.freq).2.trans_eq ?_
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ s
  · simp [weight, hi]
  · simp [weight, hi, p.bound_free hi]

end Estimates

section Data

variable {ι : Type*} {s : Finset ι} {E Jp Jm : Set ℝ}

/-- A profile with separate C¹ regularity on the two closed intervals
has a single continuous derivative datum on E. -/
theorem derivative_on_union (hE : E = Jp ∪ Jm) (hp : IsClosed Jp) (hm : IsClosed Jm)
    (hsep : ∀ u ∈ Jp, ∀ v ∈ Jm, 1 ≤ |u-v|) (g : ℝ → ℂ)
    (hd : ∀ J ∈ ({Jp,Jm} : Set (Set ℝ)), ContinuousOn (derivWithin g J) J) :
    ∃ D : C(E,ℂ), ∀ J ∈ ({Jp,Jm} : Set (Set ℝ)), EqOn (ext D) (derivWithin g J) J := by
  classical
  let d := fun t => if t ∈ Jp then derivWithin g Jp t else derivWithin g Jm t
  have hl : EqOn d (derivWithin g Jp) Jp := fun _ ht => ite_eq_left ht
  have hr : EqOn d (derivWithin g Jm) Jm := by
    intro t ht
    apply ite_eq_right
    intro h
    have h' := hsep t h t ht
    norm_num at h'
  have hc : ContinuousOn d E := by
    rw [hE]
    exact ((hd Jp (by simp)).congr hl).union_of_isClosed
      ((hd Jm (by simp)).congr hr) hp hm
  let D : C(E,ℂ) := ⟨E.domRestrict d, continuousOn_iff_continuous_domRestrict.mp hc⟩
  refine ⟨D, fun J hJ t ht => ?_⟩
  rcases (show J = Jp ∨ J = Jm by simpa using hJ) with rfl|rfl
  · rw [ext_apply _ (show t ∈ E by rw [hE]; exact Or.inl ht)]
    exact hl ht
  · rw [ext_apply _ (show t ∈ E by rw [hE]; exact Or.inr ht)]
    exact hr ht

/-- Every tuple with just the regularity stated in the paper can be
represented in Params. No condition is imposed on off-profile values. -/
theorem of_profiles (hE : E = Jp ∪ Jm) (hp : IsClosed Jp) (hm : IsClosed Jm)
    (hsep : ∀ u ∈ Jp, ∀ v ∈ Jm, 1 ≤ |u-v|) {lambda : ℝ} (hl : 0 ≤ lambda)
    (k : ι → ℝ) (g : ι → ℝ → ℂ) (hg : ∀ i, ContinuousOn (g i) E)
    (hd : ∀ i ∈ s, ∀ J ∈ ({Jp,Jm} : Set (Set ℝ)), DifferentiableOn ℝ (g i) J ∧
      ContinuousOn (derivWithin (g i) J) J) :
    ∃ p : Params s E Jp Jm, p.scale = lambda ∧ p.freq = k ∧
      (∀ i, EqOn (ext (p.profiles i)) (g i) E) ∧
      (∀ i ∈ s, ∀ J ∈ ({Jp,Jm} : Set (Set ℝ)),
        EqOn (ext (p.derivatives i)) (derivWithin (g i) J) J) := by
  classical
  let A : ι → C(E,ℂ) := fun i =>
    ⟨E.domRestrict (g i), continuousOn_iff_continuous_domRestrict.mp (hg i)⟩
  have he (i : ι) : EqOn (ext (A i)) (g i) E := by
    intro t ht
    rw [ext_apply _ ht]
    rfl
  have hD (i : ι) : ∃ D : C(E,ℂ), (i ∉ s → D = 0) ∧ (i ∈ s →
      ∀ J ∈ ({Jp,Jm} : Set (Set ℝ)), EqOn (ext D) (derivWithin (g i) J) J) := by
    by_cases hi : i ∈ s
    · obtain ⟨D,hD⟩ := derivative_on_union hE hp hm hsep (g i)
        (fun J hJ => (hd i hi J hJ).2)
      exact ⟨D, fun h => (h hi).elim, fun _ => hD⟩
    · exact ⟨0, fun _ => rfl, fun h => (hi h).elim⟩
  choose D hD using hD
  have hr (i : ι) (hi : i ∈ s) (J : Set ℝ) (hJ : J ∈ ({Jp,Jm} : Set (Set ℝ))) :
      DifferentiableOn ℝ (ext (A i)) J ∧
        ∀ t ∈ J, derivWithin (ext (A i)) J t = ext (D i) t := by
    have hsub : J ⊆ E := by
      rw [hE]
      rcases (show J = Jp ∨ J = Jm by simpa using hJ) with rfl|rfl
      · exact subset_union_left
      · exact subset_union_right
    have he' := (he i).mono hsub
    exact ⟨(hd i hi J hJ).1.congr (fun _ ht => he' ht), fun _ ht =>
      (derivWithin_congr he' (he' ht)).trans ((hD i).2 hi J hJ ht).symm⟩
  exact ⟨⟨(lambda,k,A,D),hl,(fun i => (hD i).1),hr⟩, rfl, rfl, he, fun i => (hD i).2⟩

/-- The mode itself depends only on the restricted profile values. -/
theorem mode_congr [Fintype ι] (m : ℕ) (α c lambda : ℝ) (k : ι → ℝ)
    (χ : ℝ → ℝ) {q : ℝ → ℂ} (hs : ∀ t ∉ E, q t = 0)
    {a b : ι → ℝ → ℂ} (hab : ∀ i, EqOn (a i) (b i) E) {y : ℝ} (hy : y ∈ E) :
    mode (coefficient m α c χ q y) lambda y (fun i _ => a i) k =
    mode (coefficient m α c χ q y) lambda y (fun i _ => b i) k := by
  unfold mode
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : y-z.2 ∈ E
  · apply congrArg (fun u : ℂ => coefficient m α c χ q y z * u)
    apply Finset.prod_congr rfl
    intro i _
    dsimp only
    rw [hab i hy, hab i hz]
  · simp [coefficient, hs _ hz]

end Data


section Weights

open Gsqg.Schur

variable {E : Set ℝ} {φ : ℝ → ℝ} {q : ℝ → ℂ} {P B : ℝ}

/-- The weighted L² norm written as an ordinary integral on E. -/
def weighted (φ : ℝ → ℝ) (F : C(E,ℂ)) : ℝ :=
  Real.sqrt (∫ y in E, (φ y * ‖ext F y‖)^2)

/-- The elementary assumptions on a bounded nonnegative weight. -/
structure ProfileWeight (φ : ℝ → ℝ) (q : ℝ → ℂ) (E : Set ℝ) (P B : ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ φ t
  bound : ∀ t, φ t ≤ P
  support : ∀ t ∉ E, φ t = 0
  measurable : Measurable φ
  b_nonneg : 0 ≤ B
  dominated : ∀ t, ‖q t‖ ≤ B * φ t

theorem weighted_le (hs : ∀ t ∉ E, φ t = 0)
    {F G : C(E,ℂ)} {f : ℝ → ℂ} (he : ∀ y : E, F y = f y)
    {A : ℝ} (hA : 0 ≤ A) (h : energy φ f ≤ A^2 * energy φ (ext G)) :
    weighted φ F ≤ A * weighted φ G := by
  have h' : energy φ (ext F) = energy φ f := by
    unfold energy
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ E
    · dsimp only
      rw [ext_apply _ hy, he]
    · simp [hs _ hy]
  unfold weighted
  rw [← energy_eq hs, ← energy_eq hs, h']
  exact (Real.sqrt_le_sqrt h).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hA])

variable {ι : Type*} {s : Finset ι} {Jp Jm : Set ℝ} [CompactSpace E]
    {α c Q d : ℝ} {χ ρ : ℝ → ℝ}

theorem Params.bound_nonneg (p : Params s E Jp Jm) (j : ι) : 0 ≤ p.bound j :=
  add_nonneg (norm_nonneg _) (norm_nonneg _)

theorem Params.bound_sup (p : Params s E Jp Jm) (j : ι) (y : ℝ) (hy : y ∈ E) :
    ‖ext (p.profiles j) y‖ ≤ ‖p.profiles j‖ := by
  rw [ext_apply _ hy]
  exact (p.profiles j).norm_coe_le_norm _

variable [Fintype ι] [DecidableEq ι]

/-- The bound produced in (nl:ML2), expressed with the actual weighted
norm of the chosen free coordinate and the C⁰/C¹ graph norms. -/
theorem weighted_mode (hE : E = Jp ∪ Jm) (hp : Convex ℝ Jp) (hm : Convex ℝ Jm)
    (hsep : ∀ u ∈ Jp, ∀ v ∈ Jm, 1 ≤ |u-v|) (hn : s.card + 2 = Fintype.card ι)
    (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hχ : Measurable χ) (hχb : ∀ r, |χ r| ≤ 1) (hq : Continuous q)
    (hw : ProfileWeight φ q E P B) (p : Params s E Jp Jm) {i : ι} (hi : i ∉ s)
    {F : C(E,ℂ)} (he : ∀ y : E,
      F y = mode (coefficient (Fintype.card ι-1) α c χ q y) p.scale y
        (fun j _ => ext (p.profiles j)) p.freq) :
    weighted φ F ≤ (c * 8^Fintype.card ι * B * P * cost s i p.scale p.freq p.bound *
      ∫ z, majorant α z ∂strip) * weighted φ (p.profiles i) := by
  have hEc : IsCompact E := isCompact_iff_compactSpace.mpr inferInstance
  have hreg := p.inputs hE hp hm hsep hn
  have hcard : Fintype.card ι = Fintype.card ι - 1 + 1 := by omega
  have hl : 0 ≤ p.scale := p.2.1
  have h := mode_energy hEc hi hl p.freq h₀ h₁ hc hχ hχb hw.nonneg hw.bound hw.support
    hw.measurable hw.b_nonneg hq hw.dominated
    (fun j => ext_measurable hEc.measurableSet (p.profiles j))
    p.bound_nonneg (fun j _ ht => p.bound_value j ht)
    (fun j hj t ht u hu => (hreg t ht).lipschitz j hj 0 u hu) hcard (hn.trans hcard)
  have hB := hw.b_nonneg
  have hP := (hw.nonneg 0).trans (hw.bound 0)
  have hcost := cost_nonneg s i hl p.freq p.bound_nonneg
  have hmass : 0 ≤ ∫ z, majorant α z ∂strip := integral_nonneg (majorant_nonneg α)
  refine weighted_le (f := fun y => mode (coefficient (Fintype.card ι-1) α c χ q y)
    p.scale y (fun j _ => ext (p.profiles j)) p.freq) hw.support he (by positivity) ?_
  have h' := h.2
  rw [← hcard] at h'
  exact h'

/-- The cutoff error bound of (nl:Mdsup), with just the sup norms of
all inputs on the right side. -/
theorem sup_difference [Nonempty E] (hE : E = Jp ∪ Jm) (hp : Convex ℝ Jp)
    (hm : Convex ℝ Jm) (hsep : ∀ u ∈ Jp, ∀ v ∈ Jm, 1 ≤ |u-v|)
    (hn : s.card + 2 = Fintype.card ι)
    (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hd : 8 ≤ d) (hr : Measurable ρ) (hrb : ∀ t, ρ t ∈ Icc (0:ℝ) 1)
    (hrc : ∀ t, |t| ≤ 1/2 → ρ t = 1)
    (hq : Continuous q) (hqb : ∀ t, ‖q t‖ ≤ Q) (hs : ∀ t ∉ E, q t = 0)
    (p : Params s E Jp Jm) {F G : C(E,ℂ)}
    (hF : ∀ y : E, F y = mode (coefficient (Fintype.card ι-1) α c
      (fun r => ρ (r/d)) q y) p.scale y (fun j _ => ext (p.profiles j)) p.freq)
    (hG : ∀ y : E, G y = mode (coefficient (Fintype.card ι-1) α c
      (fun _ => 1) q y) p.scale y (fun j _ => ext (p.profiles j)) p.freq) :
    ‖F-G‖ ≤ c * 8^Fintype.card ι * Q * (∏ j, ‖p.profiles j‖) *
      (12 * 2^(α+1) / (α+1) * d^(-1-α)) := by
  have hEc : IsCompact E := isCompact_iff_compactSpace.mpr inferInstance
  have hreg := p.inputs hE hp hm hsep hn
  have hcard : Fintype.card ι = Fintype.card ι - 1 + 1 := by omega
  have hl : 0 ≤ p.scale := p.2.1
  apply (ContinuousMap.norm_le_of_nonempty _).mpr
  intro y
  rw [sub_apply, hF, hG]
  have h := cutoff_sup (l := p.bound) p.freq hl h₀ h₁ hc hd hr hrb hrc hq hqb hs
    (fun j => ext_measurable hEc.measurableSet (p.profiles j)) p.bound_sup
    (fun j hj t ht u hu => (hreg t ht).lipschitz j hj 0 u hu) hcard (hn.trans hcard) y.2
  rw [← hcard] at h
  exact h

/-- The cutoff error bound of (nl:MdL2). All non-energy factors are
estimated solely in C⁰. -/
theorem weighted_difference (hE : E = Jp ∪ Jm) (hp : Convex ℝ Jp)
    (hm : Convex ℝ Jm) (hsep : ∀ u ∈ Jp, ∀ v ∈ Jm, 1 ≤ |u-v|)
    (hn : s.card + 2 = Fintype.card ι)
    (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hd : 8 ≤ d) (hr : Measurable ρ) (hrb : ∀ t, ρ t ∈ Icc (0:ℝ) 1)
    (hrc : ∀ t, |t| ≤ 1/2 → ρ t = 1)
    (hq : Continuous q) (hw : ProfileWeight φ q E P B)
    (p : Params s E Jp Jm) (i : ι) {F G : C(E,ℂ)}
    (hF : ∀ y : E, F y = mode (coefficient (Fintype.card ι-1) α c
      (fun r => ρ (r/d)) q y) p.scale y (fun j _ => ext (p.profiles j)) p.freq)
    (hG : ∀ y : E, G y = mode (coefficient (Fintype.card ι-1) α c
      (fun _ => 1) q y) p.scale y (fun j _ => ext (p.profiles j)) p.freq) :
    weighted φ (F-G) ≤ (c * 8^Fintype.card ι * B * P *
      (∏ j ∈ Finset.univ.erase i, ‖p.profiles j‖) *
      (12 * 2^(α+1) / (α+1) * d^(-1-α))) * weighted φ (p.profiles i) := by
  have hEc : IsCompact E := isCompact_iff_compactSpace.mpr inferInstance
  have hreg := p.inputs hE hp hm hsep hn
  have hcard : Fintype.card ι = Fintype.card ι - 1 + 1 := by omega
  have hl : 0 ≤ p.scale := p.2.1
  have h := cutoff_energy (l := p.bound) hEc i hl p.freq h₀ h₁ hc hd hr hrb hrc
    hw.nonneg hw.bound hw.support hw.measurable hw.b_nonneg hq hw.dominated
    (fun j => ext_measurable hEc.measurableSet (p.profiles j)) (fun _ => norm_nonneg _) p.bound_sup
    (fun j hj t ht u hu => (hreg t ht).lipschitz j hj 0 u hu) hcard (hn.trans hcard)
  have hB := hw.b_nonneg
  have hP := (hw.nonneg 0).trans (hw.bound 0)
  have hprod : 0 ≤ ∏ j ∈ Finset.univ.erase i, ‖p.profiles j‖ :=
    Finset.prod_nonneg (fun _ _ => norm_nonneg _)
  have hd' : 0 < d := by linarith
  let M := fun χ y => mode (coefficient (Fintype.card ι-1) α c χ q y)
    p.scale y (fun j _ => ext (p.profiles j)) p.freq
  let D := fun y => M (fun r => ρ (r/d)) y - M (fun _ => 1) y
  refine weighted_le (f := D) hw.support (fun y => ?_) (by positivity) ?_
  · rw [sub_apply, hF, hG]
  · have h' := h.2
    rw [← hcard] at h'
    exact h'

end Weights

section Assembly

open Gsqg.Schur

variable {E Jp Jm : Set ℝ} [CompactSpace E] [Nonempty E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {s : Finset ι}
    {q : ℝ → ℂ} {ρ χ : ℝ → ℝ} {α c d Q : ℝ}

/-- Simultaneous convergence, sup and weighted estimates on every
admissible input. The operator argument M carries joint continuity. -/
structure ModeBounds (α c Q : ℝ) (χ : ℝ → ℝ) (q : ℝ → ℂ)
    (M : C(Params s E Jp Jm, C(E,ℂ))) : Prop where
  value : ∀ p (y : E), M p y =
    mode (coefficient (Fintype.card ι-1) α c χ q y) p.scale y
      (fun j _ => ext (p.profiles j)) p.freq
  absolute : ∀ (p : Params s E Jp Jm) (y : E), Integrable
    (integrand (coefficient (Fintype.card ι-1) α c χ q y) p.scale 0 y
      (fun j _ => ext (p.profiles j)) p.freq) strip
  sup : ∀ p, ‖M p‖ ≤ (∏ i, if i ∈ s then
    (1 + p.scale * |p.freq i|) * p.bound i else ‖p.profiles i‖) *
    (c * Q * 8 ^ Fintype.card ι * ∫ z, majorant α z ∂strip)
  energy : ∀ {φ : ℝ → ℝ} {P B : ℝ}, ProfileWeight φ q E P B →
    ∀ (p : Params s E Jp Jm) {i : ι}, i ∉ s →
      weighted φ (M p) ≤ (c * 8^Fintype.card ι * B * P * cost s i p.scale p.freq p.bound *
        ∫ z, majorant α z ∂strip) * weighted φ (p.profiles i)

/-- Single cutoff, including χ = 1 for the infinite strip. -/
theorem mode_bounds (hE : E = Jp ∪ Jm) (hp : Convex ℝ Jp) (hm : Convex ℝ Jm)
    (hsep : ∀ u ∈ Jp, ∀ v ∈ Jm, 1 ≤ |u-v|) (hn : s.card + 2 = Fintype.card ι)
    (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hχ : Measurable χ) (hχb : ∀ r, |χ r| ≤ 1)
    (hq : Continuous q) (hqb : ∀ t, ‖q t‖ ≤ Q) (hs : ∀ t ∉ E, q t = 0) :
    ∃ M : C(Params s E Jp Jm, C(E,ℂ)), ModeBounds α c Q χ q M := by
  obtain ⟨M,he,ha,hM⟩ := joint_mode hE hp hm hsep hn h₀ h₁ hc hχ hχb hq hqb hs
  refine ⟨M,he,ha,hM,?_⟩
  intro φ P B hw p i hi
  exact weighted_mode hE hp hm hsep hn h₀ h₁ hc hχ hχb hq hw p hi (he p)

/-- Lemma 3.6, all four estimates and joint continuity. The common
constants are explicit, and the error bounds are uniform in the
frequencies. The two free indices are the complement of s. -/
theorem multilinear (hE : E = Jp ∪ Jm) (hp : Convex ℝ Jp) (hm : Convex ℝ Jm)
    (hsep : ∀ u ∈ Jp, ∀ v ∈ Jm, 1 ≤ |u-v|) (hn : s.card + 2 = Fintype.card ι)
    (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hd : 8 ≤ d) (hr : Measurable ρ) (hrb : ∀ t, ρ t ∈ Icc (0:ℝ) 1)
    (hrc : ∀ t, |t| ≤ 1/2 → ρ t = 1)
    (hq : Continuous q) (hs : ∀ t ∉ E, q t = 0) :
    let qE : C(E,ℂ) := ⟨fun y => q y, hq.comp continuous_subtypeVal⟩
    ∃ M N : C(Params s E Jp Jm, C(E,ℂ)),
      ModeBounds α c ‖qE‖ (fun r => ρ (r/d)) q M ∧
      ModeBounds α c ‖qE‖ (fun _ => 1) q N ∧
      (∀ p, ‖M p - N p‖ ≤ c * 8^Fintype.card ι * ‖qE‖ * (∏ j, ‖p.profiles j‖) *
        (12 * 2^(α+1) / (α+1) * d^(-1-α))) ∧
      ∀ {φ : ℝ → ℝ} {P B : ℝ}, ProfileWeight φ q E P B →
      ∀ p (i : ι), weighted φ (M p - N p) ≤ (c * 8^Fintype.card ι * B * P *
        (∏ j ∈ Finset.univ.erase i, ‖p.profiles j‖) *
        (12 * 2^(α+1) / (α+1) * d^(-1-α))) * weighted φ (p.profiles i) := by
  let qE : C(E,ℂ) := ⟨fun y => q y, hq.comp continuous_subtypeVal⟩
  have hqb (t : ℝ) : ‖q t‖ ≤ ‖qE‖ := by
    by_cases h : t ∈ E
    · exact qE.norm_coe_le_norm ⟨t,h⟩
    · rw [hs _ h, norm_zero]
      exact norm_nonneg _
  obtain ⟨hχ,hχb,_⟩ := cutoff_bounds hd hr hrb hrc
  obtain ⟨M,hM⟩ := mode_bounds hE hp hm hsep hn h₀ h₁ hc hχ hχb hq hqb hs
  obtain ⟨N,hN⟩ := mode_bounds (χ := fun _ => 1) hE hp hm hsep hn h₀ h₁ hc
    measurable_const (by simp) hq hqb hs
  refine ⟨M,N,hM,hN,fun p => ?_,?_⟩
  · exact sup_difference hE hp hm hsep hn h₀ h₁ hc hd hr hrb hrc hq hqb hs
      p (hM.value p) (hN.value p)
  · intro φ P B hw p i
    exact weighted_difference hE hp hm hsep hn h₀ h₁ hc hd hr hrb hrc hq hw
      p i (hM.value p) (hN.value p)

end Assembly

section Physical

/-- Pull the absolutely integrable expression back to the original
profile coordinate t = y − v. -/
theorem shifted_integrable {F : ℝ × ℝ → ℂ} {E : Set ℝ} {y : ℝ}
    (hi : Integrable F strip) (hs : ∀ z, F z ≠ 0 → y-z.2 ∈ E)
    (hE : ∀ t ∈ E, |y-t| ≤ 3) :
    Integrable (fun p : ℝ × ℝ => F (p.1,y-p.2))
      ((volume : Measure ℝ).prod (volume.restrict E)) := by
  let μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume
  have hres (S : Set ℝ) :
      (volume : Measure ℝ).prod (volume.restrict S) = μ.restrict (univ ×ˢ S) := by
    unfold μ
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have h : Integrable F μ := by
    have h' : IntegrableOn F (univ ×ˢ Icc (-3 : ℝ) 3) μ := by
      rw [IntegrableOn, ← hres]
      exact hi
    refine h'.integrable_of_forall_notMem_eq_zero fun z hz => ?_
    by_contra hne
    apply hz
    exact ⟨mem_univ _, abs_le.mp (by simpa using hE _ (hs z hne))⟩
  have hp := (MeasurePreserving.id (volume : Measure ℝ)).prod
    ((volume : Measure ℝ).measurePreserving_sub_left y)
  rw [hres]
  exact (hp.integrable_comp_of_integrable h).integrableOn

variable {ι : Type*} [Fintype ι] {q : ℝ → ℂ} {E : Set ℝ}
    {m : ℕ} {α c y lambda : ℝ} {χ : ℝ → ℝ} {g : ι → ℝ → ℂ} {k : ι → ℝ}

/-- The integrand of (nl:M) in the original variables, including the
normalization by −1/n!. -/
def original (m : ℕ) (G : ℝ → ℝ → ℝ) (q : ℝ → ℂ) (lambda y : ℝ) (g : ι → ℝ → ℂ)
    (k : ι → ℝ) (r t : ℝ) : ℂ :=
  (-(q t * (↑(iteratedDeriv m (G r) (y-t)) : ℂ)) / ((m+1).factorial : ℂ)) *
    ∏ j, (g j y - phase (-(lambda * k j * r)) * g j t)

/-- Recover the exact double integral with the differentiated
two-dimensional kernel. This also proves absolute convergence in those
coordinates. -/
theorem original_coordinates {G : ℝ → ℝ → ℝ}
    (hE : MeasurableSet E) (hs : ∀ t ∉ E, q t = 0) (hdiam : ∀ t ∈ E, |y-t| ≤ 3)
    (hG : ∀ r v, |v| ≤ 3 → iteratedDeriv m (G r) v =
      χ r * iteratedDeriv m (potential α c r) v)
    (hi : Integrable (integrand (coefficient m α c χ q y) lambda 0 y
      (fun j _ => g j) k) strip) :
    Integrable (Function.uncurry (original m G q lambda y g k))
      ((volume : Measure ℝ).prod (volume.restrict E)) ∧
    mode (coefficient m α c χ q y) lambda y (fun j _ => g j) k =
      ∫ r : ℝ, ∫ t in E, original m G q lambda y g k r t := by
  let F := integrand (coefficient m α c χ q y) lambda 0 y (fun j _ => g j) k
  have hF (z : ℝ × ℝ) (hne : F z ≠ 0) : y-z.2 ∈ E := by
    by_contra h
    exact hne (by simp [F, integrand, coefficient, hs _ h])
  have hr : ∀ᵐ r : ℝ ∂volume, r ≠ 0 := by simp [ae_iff]
  have he (r : ℝ) (hr : r ≠ 0) (t : ℝ) (ht : t ∈ E) :
      F (r,y-t) = original m G q lambda y g k r t := by
    have hz : (r,y-t) ≠ (0 : ℝ × ℝ) := by
      intro h
      exact hr (congrArg Prod.fst h)
    simp only [F, integrand, coefficient, ite_eq_right hz, sub_sub_cancel, original,
      hG r _ (hdiam t ht), delta_factored, mul_zero]
    simp [phase]
  constructor
  · refine (shifted_integrable hi hF hdiam).congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hr,
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE)] with p hp ht
    exact he p.1 hp p.2 ht
  · have h := physical_coordinates hi hF hdiam
    rw [integral_mode, mul_zero, show phase 0 = 1 by simp [phase], one_mul] at h
    refine h.trans (integral_congr_ae ?_)
    filter_upwards [hr] with r hne
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hE] with t ht
    exact he r hne t ht

end Physical

section Specialization

variable {E Jp Jm : Set ℝ} {φ : ℝ → ℝ} {q : ℝ → ℂ}
    {α c Q d ε B P : ℝ} {ρ : ℝ → ℝ}

/-- Geometry entering the application to the actual profile intervals. -/
theorem profile_intervals (he₀ : 0 < ε) (he : ε ≤ 1/10)
    (hp : Jp = Icc (1-ε) (1+ε)) (hm : Jm = Icc (-1-ε) (-1+ε)) (hE : E = Jp ∪ Jm) :
    IsCompact E ∧ E.Nonempty ∧ IsClosed Jp ∧ IsClosed Jm ∧ Convex ℝ Jp ∧ Convex ℝ Jm ∧
      (∀ u ∈ Jp, ∀ v ∈ Jm, 1 ≤ |u-v|) ∧ ∀ u ∈ E, ∀ v ∈ E, |u-v| ≤ 3 := by
  subst Jp Jm E
  refine ⟨isCompact_Icc.union isCompact_Icc, ⟨1, Or.inl ?_⟩, isClosed_Icc, isClosed_Icc,
    convex_Icc .., convex_Icc .., fun _ hu _ hv => profile_separation he hu hv,
    fun _ hu _ hv => profile_diameter he rfl hu hv⟩
  exact ⟨by linarith, by linarith⟩

variable [CompactSpace E]

/-- For the weight in §3.1 only the displayed domination condition on
q remains after continuity and support of the real profile are given. -/
theorem sqrt_weight {p : ℝ → ℝ} (hp : Continuous p) (hs : ∀ t ∉ E, p t = 0)
    (hB : 0 ≤ B) (hq : ∀ t, ‖q t‖ ≤ B * Real.sqrt |p t|) :
    let φ := fun t => Real.sqrt |p t|
    let Φ : C(E,ℝ) := ⟨fun y => φ y, (hp.abs.sqrt.comp continuous_subtypeVal)⟩
    ProfileWeight φ q E ‖Φ‖ B := by
  let Φ : C(E,ℝ) := ⟨fun y => Real.sqrt |p y|, hp.abs.sqrt.comp continuous_subtypeVal⟩
  refine ⟨fun _ => Real.sqrt_nonneg _, fun t => ?_, fun t ht => by simp [hs t ht],
    hp.abs.sqrt.measurable, hB, hq⟩
  by_cases ht : t ∈ E
  · exact (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact Φ.norm_coe_le_norm ⟨t,ht⟩)
  · rw [hs t ht, abs_zero, Real.sqrt_zero]
    exact norm_nonneg _

/-- In particular, the real integral defining the displayed weighted
norm cannot be a default value from a failed integrability condition. -/
theorem ProfileWeight.integrable (hw : ProfileWeight φ q E P B) (F : C(E,ℂ)) :
    Integrable (fun y => (φ y * ‖ext F y‖)^2) volume := by
  have hEc : IsCompact E := isCompact_iff_compactSpace.mpr inferInstance
  refine Schur.weighted_integrable hEc hw.nonneg hw.bound hw.support hw.measurable
    (ext_measurable hEc.measurableSet F) (B := ‖F‖) ?_
  intro t ht
  rw [ext_apply _ ht]
  exact F.norm_coe_le_norm _

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : Finset ι}

omit [CompactSpace E] in
/-- The choice of the two exceptional indices of Lemma 3.6. -/
theorem two_free {i j : ι} (hne : i ≠ j) :
    let s := (Finset.univ.erase i).erase j
    i ∉ s ∧ j ∉ s ∧ s.card + 2 = Fintype.card ι := by
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  have hi := Finset.card_erase_add_one (Finset.mem_univ i)
  have he := Finset.card_erase_add_one hj
  rw [Finset.card_univ] at hi
  exact ⟨by simp, by simp, by omega⟩

variable {M : C(Params s E Jp Jm, C(E,ℂ))}

/-- The finite-cutoff operator returned by multilinear is the integral
(nl:M) with the two-dimensional cutoff and is absolutely convergent. -/
theorem ModeBounds.original_finite
    (hM : ModeBounds α c Q (fun r => ρ (r/d)) q M)
    (hd : 8 ≤ d) (hrc : ∀ t, |t| ≤ 1/2 → ρ t = 1) (hs : ∀ t ∉ E, q t = 0)
    (hdiam : ∀ u ∈ E, ∀ v ∈ E, |u-v| ≤ 3) (p : Params s E Jp Jm) (y : E) :
    let F := original (Fintype.card ι-1) (cutoff ρ d α c) q p.scale y
      (fun j => ext (p.profiles j)) p.freq
    Integrable (Function.uncurry F) ((volume : Measure ℝ).prod (volume.restrict E)) ∧
      M p y = ∫ r : ℝ, ∫ t in E, F r t := by
  have hEc : IsCompact E := isCompact_iff_compactSpace.mpr inferInstance
  dsimp only
  rw [hM.value]
  exact original_coordinates hEc.measurableSet hs (hdiam _ y.2)
    (fun r _ hv => cutoff_deriv_eq _ α c r hrc hd (by linarith)) (hM.absolute p y)

/-- The second operator returned by multilinear is the integral with
the untruncated potential. -/
theorem ModeBounds.original_infinite
    (hM : ModeBounds α c Q (fun _ => 1) q M) (hs : ∀ t ∉ E, q t = 0)
    (hdiam : ∀ u ∈ E, ∀ v ∈ E, |u-v| ≤ 3) (p : Params s E Jp Jm) (y : E) :
    let F := original (Fintype.card ι-1) (potential α c) q p.scale y
      (fun j => ext (p.profiles j)) p.freq
    Integrable (Function.uncurry F) ((volume : Measure ℝ).prod (volume.restrict E)) ∧
      M p y = ∫ r : ℝ, ∫ t in E, F r t := by
  have hEc : IsCompact E := isCompact_iff_compactSpace.mpr inferInstance
  dsimp only
  rw [hM.value]
  exact original_coordinates hEc.measurableSet hs (hdiam _ y.2)
    (fun _ _ _ => (one_mul _).symm) (hM.absolute p y)

end Specialization

end Gsqg.ModeContinuity

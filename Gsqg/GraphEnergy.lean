module

public import Gsqg.GraphFront
public import Gsqg.WeightedConjugacy
public import Gsqg.FrozenParam

@[expose] public section

/-!
# Change of variables for Lemma 4.7(i)

A continuous vertical graph represents a unique element of the weighted
space. Conversely equality as weighted classes forces equality of two
continuous jets, by uniqueness of the traces on each non-degenerate face.
The map to the energy pair uses the unnormalized change of variables in
(ev:graphf).
-/

noncomputable section
open MeasureTheory Set Filter
open Gsqg.Weighted Gsqg.VerticalJet Gsqg.GraphFront
open Gsqg.GraphExistence (rep_out rep_continuousOn)
open Gsqg.Compactness (rep rep_of_mem)

namespace Gsqg.GraphEnergy

section Embedding
variable (F : Front) (m : ℕ)

/-- The values on the two faces, extended by zero. -/
def toFun (u : Jet (both F) m) : ℝ → ℂ := rep (coord (both F) m 0 u)

theorem measurable_toFun (u : Jet (both F) m) : Measurable (toFun F m u) := by
  refine measurable_of_restrict_of_restrict_compl (both_compact F).measurableSet
    (continuousOn_iff_continuous_domRestrict.mp (rep_continuousOn _)).measurable ?_
  have he : (both F)ᶜ.domRestrict (toFun F m u) = fun _ => 0 :=
    funext fun z => rep_out _ z.property
  rw [he]
  exact measurable_const

theorem mem (u : Jet (both F) m) : MemLp (toFun F m u) 2 (weighted F) := by
  rw [weighted_mem_iff F (measurable_toFun F m u)]
  exact (GraphBounds.weighted_mem (phi_mem F) u).restrict _

def embedLinear : Jet (both F) m →ₗ[ℂ] W F where
  toFun u := (mem F m u).toLp _
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(mem F m (u+v)).coeFn_toLp, (mem F m u).coeFn_toLp,
      (mem F m v).coeFn_toLp,
      Lp.coeFn_add ((mem F m u).toLp _) ((mem F m v).toLp _)] with z hs hu hv ha
    rw [hs, ha, Pi.add_apply, hu, hv]
    simp only [toFun, map_add, rep_add, Pi.add_apply]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(mem F m (c • u)).coeFn_toLp, (mem F m u).coeFn_toLp,
      Lp.coeFn_smul c ((mem F m u).toLp _)] with z hs hu ha
    rw [hs, RingHom.id_apply, ha, Pi.smul_apply, hu]
    simp only [toFun, map_smul, rep_smul, Pi.smul_apply]

theorem embedLinear_ae (u : Jet (both F) m) :
    ⇑(embedLinear F m u) =ᵐ[ν F] toFun F m u :=
  (ae_weighted F).mp (mem F m u).coeFn_toLp

theorem norm_sq (u : Jet (both F) m) :
    ‖embedLinear F m u‖ ^ 2 = ∫ z, ‖phi F z * toFun F m u z‖ ^ 2 := by
  rw [weighted_norm, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := both F)
    (f := fun z => ‖phi F z * toFun F m u z‖^2) (by
      intro z hz
      simp [toFun, rep_out _ hz])]
  apply integral_congr_ae
  filter_upwards [embedLinear_ae F m u] with z hz
  simp only [mulProfile, hz, phi]

theorem norm_le (u : Jet (both F) m) :
    ‖embedLinear F m u‖ ≤ Real.sqrt 2 * ‖u‖ := by
  have hm := GraphBounds.weighted_mem (phi_mem F) u
  have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hi' := (memLp_two_iff_integrable_sq_norm (phi_mem F).aestronglyMeasurable).mp (phi_mem F)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_sq, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), ← mass F, ← integral_mul_const]
  refine integral_mono hi (hi'.mul_const _) ?_
  intro z
  simp only [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (GraphBounds.rep_norm u z) _) (sq_nonneg _)

def embed : Jet (both F) m →L[ℂ] W F :=
  (embedLinear F m).mkContinuous (Real.sqrt 2) (norm_le F m)

theorem embed_ae (u : Jet (both F) m) :
    ⇑(embed F m u) =ᵐ[ν F] toFun F m u := embedLinear_ae F m u

theorem norm_embed (u : Jet (both F) m) :
    GraphBounds.weightedNorm (phi F) u = ‖embed F m u‖ := by
  unfold GraphBounds.weightedNorm
  rw [show (∫ z, ‖phi F z * rep (coord (both F) m 0 u) z‖^2) = ‖embed F m u‖ ^ 2
    from (norm_sq F m u).symm]
  exact Real.sqrt_sq (norm_nonneg _)

theorem embed_injective : Function.Injective (embed F m) := by
  intro u v h
  have he := (embed_ae F m u).symm
  rw [h] at he
  obtain ⟨hr,hl⟩ := (ae_split F).mp (he.trans (embed_ae F m v))
  have hc (w : Jet (both F) m) : ContinuousOn (toFun F m w) (both F) := rep_continuousOn _
  have hr' (w : Jet (both F) m) := (hc w).mono (show plus F ⊆ both F from subset_union_left)
  have hl' (w : Jet (both F) m) : ContinuousOn (fun y => toFun F m w (-y)) (plus F) :=
    (hc w).comp continuous_neg.continuousOn (fun _ hy => Or.inr (by simpa using hy))
  apply coord_zero_injective _ _ (both_local F) (unique_diff F)
  apply ContinuousMap.ext
  intro z
  have he' : toFun F m u z = toFun F m v z := by
    rcases z.property with h | h
    · exact continuous_unique F (hr' u) (hr' v) hr h
    · have a := continuous_unique F (hl' u) (hl' v) hl (show -(z:ℝ) ∈ plus F from h)
      simpa only [neg_neg] using a
  simpa only [toFun, rep_of_mem _ z.property] using he'

end Embedding

section Correspondence
open WeightedBlock (Regime physical)
open WeightedConjugacy (change block scalar background conv)
variable (F : Front) (m : ℕ)

/-- The actual map ι of (ev:F), including the factors one half. -/
def iota : Jet (both F) m →L[ℂ] Pair F :=
  (change F).symm.toContinuousLinearMap.comp (embed F m)

theorem iota_apply (u : Jet (both F) m) :
    energy F (iota F m u) = embed F m u := (change F).apply_symm_apply _

theorem iota_injective : Function.Injective (iota F m) :=
  (change F).symm.injective.comp (embed_injective F m)

theorem iota_norm (u : Jet (both F) m) :
    GraphBounds.weightedNorm (phi F) u = Real.sqrt 2 * ‖iota F m u‖ := by
  rw [norm_embed, ← iota_apply, energy_norm]

/-- Odd and even components of φ f on the positive face. -/
theorem iota_coordinates (u : Jet (both F) m) :
    ∀ᵐ y ∂μ F,
      (iota F m u).fst y = (F.φ y : ℂ) * (toFun F m u y - toFun F m u (-y)) / 2 ∧
      (iota F m u).snd y = (F.φ y : ℂ) * (toFun F m u y + toFun F m u (-y)) / 2 := by
  obtain ⟨hr,hl⟩ := (ae_split F).mp (embed_ae F m u)
  obtain ⟨h₁,h₂⟩ := energy_formula F (iota F m u)
  rw [iota_apply] at h₁ h₂
  filter_upwards [hr,hl,h₁,h₂,ae_pos F] with y hr' hl' h₁' h₂' hy
  rw [hr'] at h₁'
  rw [hl'] at h₂'
  have hz := Complex.ofReal_ne_zero.mpr hy.2.ne'
  rw [h₁',h₂']
  constructor <;> field_simp <;> ring

theorem conv_eq (G : WeightedBlock.Kernel) (s : ℝ → ℂ) (x : ℝ) :
    conv F G s x = ∫ z in both F, (G.V (x-z) : ℂ) * s z := by
  rw [conv, ← integral_indicator (both_compact F).measurableSet]
  exact integral_congr_ae (.of_forall fun z => by by_cases h : z ∈ both F <;> simp [h])

variable (r : Regime)

/-- Reconcile the convolution variable, the zero extension and the
order of the two drift terms in the two representations. -/
theorem background_eq (y : ℝ) :
    background F (physical r) y =
      (((∫ v, FrozenKernel.G r.α 0 v * p F (y-v)) + r.B * y : ℝ) : ℂ) := by
  rw [background, conv_eq, Complex.ofReal_add, ← integral_complex_ofReal]
  congr 1
  rw [← integral_sub_left_eq_self _ volume y]
  simp only [sub_sub_self, Complex.ofReal_mul]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  simp [p, phi_out F hz]

theorem convolution_eq (u : Jet (both F) m) {y : ℝ} (hy : y ∈ both F) :
    (∫ z in both F, GraphExistence.extend ((kernel r.hα r.h1 r.κ).restrict
      GraphExistence.Window) (y-z) * (signed F z * toFun F m u z)) =
    conv F (physical r).G (fun z => (p F z : ℂ) * embed F m u z) y := by
  rw [conv_eq]
  apply integral_congr_ae
  filter_upwards [embed_ae F m u, ae_restrict_mem (μ := volume)
    (both_compact F).measurableSet] with z he hz
  simp only [he, GraphExistence.extend_diff (both_small F) _ hy hz,
    kernel_apply r.hα r.h1 r.hk.le]
  rfl

/-- Intertwining with the exact weighted scalar generator, with no
endpoint evaluation of a general energy vector. -/
theorem embed_generator (u : Jet (both F) m) :
    embed F m (graphOperator F r.hα r.h1 m r.κ r.B u) =
      scalar F (physical r) (embed F m u) := by
  apply (WeightedConjugacy.scalar_iff F (physical r) _ _).mpr
  apply (ae_weighted F).mpr
  filter_upwards [embed_ae F m (graphOperator F r.hα r.h1 m r.κ r.B u),
    embed_ae F m u, ae_restrict_mem (μ := volume) (both_compact F).measurableSet] with y he hu hy
  rw [he, hu, background_eq, ← convolution_eq F m r u hy]
  unfold toFun
  rw [rep_of_mem _ hy, graphOperator_zero, sub_eq_neg_add, ← neg_mul]
  simp only [rep_of_mem _ hy]
  rfl

/-- Equivalently this is the original block generator on P,Q. -/
theorem iota_generator (u : Jet (both F) m) :
    iota F m (graphOperator F r.hα r.h1 m r.κ r.B u) =
      block F (physical r) (iota F m u) := by
  apply (change F).injective
  rw [WeightedConjugacy.change_apply, WeightedConjugacy.change_apply, iota_apply,
    embed_generator, ← WeightedConjugacy.intertwine, iota_apply]

end Correspondence

section Time
open WeightedBlock (Regime physical)
open WeightedConjugacy (block)

variable (F : Front) (m : ℕ) {α : ℝ} (hα : 0 < α) (h1 : α < 1)

/-- The physical block operator on the validity range κ>0, B≥0. Outside
a time interval satisfying these conditions the extension is unused. -/
def generator (k B : ℝ) : Pair F →L[ℝ] Pair F :=
  if h : 0 < k ∧ 0 ≤ B then
    (block F (physical ⟨α,k,B,hα,h1,h.1,h.2⟩)).restrictScalars ℝ
  else 0

theorem generator_apply {k B : ℝ} (hk : 0 < k) (hB : 0 ≤ B) (v : Pair F) :
    generator F hα h1 k B v =
      block F (physical ⟨α,k,B,hα,h1,hk,hB⟩) v := by
  rw [generator, dite_eq_left ⟨hk,hB⟩]
  rfl

def source (κ : ℝ → ℝ) (N : ℝ → Jet (both F) m) (t : ℝ) : Pair F :=
  (Complex.I * (κ t : ℂ)) • iota F m (N t)

variable {F m hα h1} {κ B : ℝ → ℝ} {a b s : ℝ}
    {f N : ℝ → Jet (both F) m} {x : Jet (both F) m}

theorem source_integrable (hab : a ≤ b) (hc : ContinuousOn κ (Icc a b))
    (hN : IntervalIntegrable N volume a b) :
    IntervalIntegrable (source F m κ N) volume a b := by
  have h : IntervalIntegrable (fun t => iota F m (N t)) volume a b :=
    ⟨(iota F m).integrable_comp hN.1, (iota F m).integrable_comp hN.2⟩
  apply h.continuousOn_smul
  rw [uIcc_of_le hab]
  exact continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hc)

/-- The same path solves (ev:eq) with F = iκ ι N. -/
theorem to_energy (hk : ∀ t ∈ Icc a b, 0 < κ t) (hB : ∀ t ∈ Icc a b, 0 ≤ B t)
    (hf : Solution F m hα h1 κ B N a b s x f) :
    GraphExistence.Solves (fun t => generator F hα h1 (κ t) (B t)) (source F m κ N)
      a b s (iota F m x) (fun t => iota F m (f t)) := by
  have h := GraphExistence.intertwine
    (A := fun t => graphOperator F hα h1 m (κ t) (B t))
    (B := fun t => generator F hα h1 (κ t) (B t))
    (g := fun t => (Complex.I * (κ t : ℂ)) • N t)
    (a := a) (b := b) (s := s) (x := x) (u := f)
    ((iota F m).restrictScalars ℝ)
    (fun t ht u => (iota_generator F m ⟨α,κ t,B t,hα,h1,hk t ht,hB t ht⟩ u).trans
      (generator_apply F hα h1 (hk t ht) (hB t ht) _).symm) hf
  have hs : (fun t => (iota F m).restrictScalars ℝ ((Complex.I * (κ t : ℂ)) • N t)) =
      source F m κ N := funext fun _ => map_smul (iota F m) _ _
  rw [hs] at h
  exact h

/-- Identification with a prescribed energy solution by uniqueness. -/
theorem identify (hk : ∀ t ∈ Icc a b, 0 < κ t) (hc : ContinuousOn κ (Icc a b))
    (hB : ∀ t ∈ Icc a b, 0 ≤ B t)
    (hN : IntervalIntegrable N volume a b) (hs : s ∈ Icc a b)
    (hA : ContinuousOn (fun t => generator F hα h1 (κ t) (B t)) (Icc a b))
    (hf : Solution F m hα h1 κ B N a b s x f) {X : ℝ → Pair F}
    (hX : GraphExistence.Solves (fun t => generator F hα h1 (κ t) (B t)) (source F m κ N)
      a b s (iota F m x) X) :
    EqOn (fun t => iota F m (f t)) X (Icc a b) := by
  obtain ⟨_,_,hu⟩ := GraphExistence.strong_exists_unique hA
    (source_integrable (hs.1.trans hs.2) hc hN) hs (iota F m x)
  exact (hu _ (to_energy hk hB hf)).symm.trans (hu _ hX)

end Time

section BlockContinuity
open WeightedBlock (Regime physical)
open WeightedConjugacy (block coords)

variable (F : Front)

/-- A norm-continuous assembly map for the two diagonal entries. -/
def assemble (K D : H F →L[ℂ] H F) (k : ℝ) : Pair F →L[ℝ] Pair F :=
  ((coords F).symm.toContinuousLinearMap.comp
    ((((-Complex.I * (k:ℂ)) • K).prodMap ((-Complex.I * (k:ℂ)) • D)).comp
      (((ContinuousLinearEquiv.prodComm ℂ (H F) (H F)).toContinuousLinearMap).comp
        (coords F).toContinuousLinearMap))).restrictScalars ℝ

theorem assemble_eq (r : Regime) :
    assemble F (WeightedBlock.K F (physical r)) (WeightedBlock.D F (physical r)) r.κ =
      generator F r.hα r.h1 r.κ r.B := by
  ext1 v
  rw [generator_apply F r.hα r.h1 r.hk r.hB]
  rfl

theorem assemble_continuousOn {a b : ℝ}
    {K D : ℝ → H F →L[ℂ] H F} {κ : ℝ → ℝ}
    (hK : ContinuousOn K (Icc a b)) (hD : ContinuousOn D (Icc a b))
    (hk : ContinuousOn κ (Icc a b)) :
    ContinuousOn (fun t => assemble F (K t) (D t) (κ t)) (Icc a b) := by
  have hc : ContinuousOn (fun t => -Complex.I * (κ t : ℂ)) (Icc a b) :=
    continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hk)
  exact (ContinuousLinearMap.continuous_restrictScalars ℝ).comp_continuousOn
    (continuousOn_const.clm_comp
      ((ContinuousOn.prod_mapL ℂ (hc.smul hK) (hc.smul hD)).clm_comp continuousOn_const))

variable {F} {m : ℕ} {α a b s : ℝ} {hα : 0 < α} {h1 : α < 1}
    {κ B : ℝ → ℝ} {N : ℝ → Jet (both F) m} {x : Jet (both F) m}

set_option maxHeartbeats 700000 in
/-- Operator norm continuity of the physical time-dependent generator,
including times when B vanishes. -/
theorem generator_continuousOn (F : Front) (hα : 0 < α) (h1 : α < 1)
    (hk : ∀ t ∈ Icc a b, 0 < κ t) (hc : ContinuousOn κ (Icc a b))
    (hB : ∀ t ∈ Icc a b, 0 ≤ B t) (hBc : ContinuousOn B (Icc a b)) :
    ContinuousOn (fun t => generator F hα h1 (κ t) (B t)) (Icc a b) := by
  have hd (σ : ℝ) :
      ContinuousOn (fun t => FrozenParam.family F hα h1 σ (κ t, B t)) (Icc a b) :=
    fun t ht => ContinuousAt.comp_continuousWithinAt (g := FrozenParam.family F hα h1 σ)
      (f := fun u => (κ u,B u))
      (FrozenParam.family_analytic F hα h1 σ (p := (κ t,B t)) (hk t ht)).continuousAt
      ((hc.prodMk hBc) t ht)
  refine (assemble_continuousOn F (hd (-1)) (hd 1) hc).congr ?_
  intro t ht
  let r : Regime := ⟨α,κ t,B t,hα,h1,hk t ht,hB t ht⟩
  change generator F r.hα r.h1 r.κ r.B = assemble F
    (FrozenParam.family F r.hα r.h1 (-1) (r.κ,r.B))
    (FrozenParam.family F r.hα r.h1 1 (r.κ,r.B)) r.κ
  rw [FrozenParam.family_physical F r (-1), FrozenParam.family_physical F r 1]
  exact (assemble_eq F r).symm

/-- Regularity transfer for the given energy solution. The identity
in W holds at each time, with the original graph datum at time s. -/
theorem graph_of_energy (hk : ∀ t ∈ Icc a b, 0 < κ t) (hc : ContinuousOn κ (Icc a b))
    (hB : ∀ t ∈ Icc a b, 0 ≤ B t) (hBc : ContinuousOn B (Icc a b))
    (hN : IntervalIntegrable N volume a b) (hs : s ∈ Icc a b)
    {X : ℝ → Pair F}
    (hX : GraphExistence.Solves (fun t => generator F hα h1 (κ t) (B t))
      (source F m κ N) a b s (iota F m x) X) :
    ∃ f, Solution F m hα h1 κ B N a b s x f ∧ ContinuousOn f (Icc a b) ∧
      ∀ t ∈ Icc a b, iota F m (f t) = X t ∧
        ⇑(energy F (X t)) =ᵐ[ν F] toFun F m (f t) ∧
        GraphBounds.weightedNorm (phi F) (f t) = Real.sqrt 2 * ‖X t‖ := by
  obtain ⟨f,hf,hfc,_⟩ := GraphFront.exists_unique F m hα h1 hk hc hBc hN hs x
  have he := identify hk hc hB hN hs (generator_continuousOn F hα h1 hk hc hB hBc) hf hX
  refine ⟨f,hf,hfc,fun t ht => ⟨he ht,?_⟩⟩
  rw [← he ht, iota_apply]
  exact ⟨embed_ae F m _, iota_norm F m _⟩

end BlockContinuity
end Gsqg.GraphEnergy

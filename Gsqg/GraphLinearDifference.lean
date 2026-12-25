module

public import Gsqg.GraphCouplingNorm
public import Gsqg.TameNorm

@[expose] public section

/-!
# Changing the background, §3, Proposition 3.10(d)

The unweighted direction can have no vertical derivative. The
multilinearity used below is only in the background entries, which are
all C¹. The difference and the direction occupy the two free positions.
-/

open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace Gsqg.GraphLinearDifference
open GraphFrequency GraphLinearJet GraphCoupling KernelFrequency VerticalJet AnalyticGraph
open GraphLinear (Data ell sigma tau phi orders)
open KernelFubini (amplitude scalar)
open Gsqg.Multilinear (delta raw spectral frequencies)
open Wiener (sandwich starPow)
open Compactness (rep)
open TameNorm (step cut)

variable {E : Set ℝ} [CompactSpace E] {μ : Measure ℝ} {q r : ℕ}
  (P : Data E) (z : ℝ → Jet E r)
  (v : Fin (q+1) → space μ P.L E)

def slots : ∀ i, ℝ → Jet E (orders r q i) :=
  Fin.cons (α := fun i => ℝ → Jet E (orders r q i)) z (fun j => (v j).val)

theorem measurable (hz : StronglyMeasurable z) (i : Fin (q+2)) :
    StronglyMeasurable (slots P z v i) := by
  cases i using Fin.cases with
  | zero => exact hz
  | succ j => exact (v j).property.1

theorem order (j : Fin (q+1)) (i : Fin (q+2)) (hi : i ∈ remaining j.succ) :
    0 < orders r q i := by
  cases i using Fin.cases with
  | zero => exact ((remaining_iff.mp hi).2 rfl).elim
  | succ j => exact Nat.zero_lt_one

theorem free (hi : Integrable z μ) (i : Fin (q+2)) :
    Integrable (fun k => ‖component E (orders r q i) 0 (slots P z v i k)‖) μ := by
  cases i using Fin.cases with
  | zero => exact ((component E r 0).integrable_comp hi).norm
  | succ j => exact ((component E 1 0).integrable_comp (v j).property.2.1).norm

theorem paid (j : Fin (q+1)) (i : Fin (q+2)) (hi : i ∈ remaining j.succ) :
    Integrable (fun k => (1+P.L*|k|) *
      (‖component E (orders r q i) 0 (slots P z v i k)‖ +
       ‖component E (orders r q i) 1 (slots P z v i k)‖)) μ := by
  cases i using Fin.cases with
  | zero => exact ((remaining_iff.mp hi).2 rfl).elim
  | succ i => exact GraphInputs.weighted_component (space_graph P.scale (v i)) le_rfl P.scale 0

abbrev Bound (j : Fin (q+1)) (G : ℝ → C(E,ℂ)) :=
  Estimates (slots P z v) 0 μ (remaining j.succ) P.L P.α P.c (P.signed.supNorm E 0) P.χ
    (KernelProfile.Signed.multiplier P.p 0) G

variable [SigmaFinite μ]

theorem single (hm : StripMeasure μ) (hz : StronglyMeasurable z) (hi : Integrable z μ)
    (j : Fin (q+1)) : ∃ G, Bound P z v j G := by
  obtain ⟨G,hG,_⟩ := P.signed.frequencies (slots P z v) 0 P.shape
    (order (r := r) j) P.scale hm.frequency (ModeContinuity.two_free j.succ_ne_zero.symm).2.2
    (measurable P z v hz) (fun i _ => free P z v hi i) (paid P z v j)
    P.small P.upper P.positive P.cutoff P.bounded (Nat.zero_le 1)
  exact ⟨G,hG⟩

def term (x : ℝ) (y : E) := raw (kernel P q) P.L x (scalar (slots P z v) 0) y

def form (x : ℝ) (y : E) : ℂ :=
  ∫ t, term P z v x y t ∂Multilinear.joint (Fin (q+2)) μ

theorem integrable (hz : StronglyMeasurable z) (hi : Integrable z μ) (x : ℝ) (y : E) :
    Integrable (term P z v x y) (Multilinear.joint (Fin (q+2)) μ) := by
  have hg : KernelFubini.Geometry E (ModeLeibniz.plus P.ε) (ModeLeibniz.minus P.ε) :=
    KernelFubini.geometry_intervals P.signed.small.1 P.signed.small.2 rfl rfl P.shape
  have : Nonempty E := ⟨y⟩
  let j := (0 : Fin (q+1))
  have hs (t) (ht : t ∉ E) : (P.p t : ℂ) = 0 := by
    rw [P.signed.supported t (by rwa [← P.shape]), Complex.ofReal_zero]
  exact (KernelFubini.term_inversion (slots P z v) 0 x hg
    (ModeContinuity.two_free j.succ_ne_zero.symm).2.2 (order (r := r) j) P.scale
    (measurable P z v hz) (fun i _ => free P z v hi i) (paid P z v j)
    P.small P.upper P.positive P.cutoff P.bounded
    (Complex.continuous_ofReal.comp P.signed.regular.continuous) hs).1 y y.property

theorem inverse (hz : StronglyMeasurable z) (hi : Integrable z μ)
    {j : Fin (q+1)} {G : ℝ → C(E,ℂ)} (h : Bound P z v j G) (x : ℝ) (y : E) :
    StarProduct.synth μ G x y = form P z v x y := by
  rw [GraphFrequency.synth_phase]
  rw [h.inverse,form,term,Multilinear.joint_eq x (integrable P z v hz hi x y)]
  simp only [KernelProfile.Signed.multiplier,iteratedDeriv_zero]
  rfl

omit [SigmaFinite μ] in
theorem term_step (j : Fin (q+1)) (f : space μ P.L E) (x : ℝ) (y : E)
    (t : (Fin (q+2) → ℝ) × ℝ × ℝ) :
    term P z (Function.update v j f) x y t =
      kernel P q y t.2 *
        (delta P.L x y (fun k => rep (component E 1 0 (f.val k))) (t.1 j.succ) t.2 *
          ∏ i ∈ Finset.univ \ {j.succ},
            delta P.L x y (scalar (slots P z v) 0 i) (t.1 i) t.2) := by
  let b := fun i => delta P.L x y (scalar (slots P z v) 0 i) (t.1 i) t.2
  let u := delta P.L x y (fun k => rep (component E 1 0 (f.val k))) (t.1 j.succ) t.2
  have hs (v : Fin (q+1) → space μ P.L E) (i : Fin (q+1)) :
      scalar (slots P z v) 0 i.succ = fun k => rep (component E 1 0 ((v i).val k)) := by
    funext k
    exact ext_eq_rep _
  have he : (fun i => delta P.L x y (scalar (slots P z (Function.update v j f)) 0 i)
      (t.1 i) t.2) = Function.update b j.succ u := by
    funext i
    cases i using Fin.cases with
    | zero => rw [Function.update_of_ne j.succ_ne_zero.symm]; rfl
    | succ i =>
      by_cases h : i = j
      · subst i; rw [Function.update_self,hs,Function.update_self]
      · rw [Function.update_of_ne (fun hi => h (Fin.succ_injective _ hi)),hs,
          Function.update_of_ne h]
        unfold b
        rw [hs]
  change _ * (∏ i, delta _ _ _ (scalar (slots P z (Function.update v j f)) 0 i)
    (t.1 i) t.2) = _
  rw [he, Finset.prod_update_of_mem (Finset.mem_univ j.succ)]

theorem telescope (w : Fin (q+1) → space μ P.L E) (hz : StronglyMeasurable z)
    (hi : Integrable z μ) (x : ℝ) (y : E) :
    form P z v x y - form P z w x y = ∑ i, form P z (step v w i) x y := by
  apply TameNorm.telescope v w (fun u => form P z u x y)
  intro j
  rw [TameNorm.cut_succ, show form P z (cut v w j.val) x y =
    form P z (Function.update (cut v w j.val) j (w j)) x y from
    congrArg (fun u => form P z u x y) (TameNorm.cut_prev v w j), step]
  unfold form
  rw [← integral_sub (integrable P z _ hz hi x y) (integrable P z _ hz hi x y)]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  simp only [term_step, Submodule.coe_sub, Pi.sub_apply, map_sub, delta]
  simp only [sub_eq_add_neg,rep_add,show ∀ v : C(E,ℂ), rep (-v) = - rep v by
    intro f; funext t; by_cases ht : t ∈ E <;> simp [rep, ht],Pi.add_apply,Pi.neg_apply]
  ring
variable (Z W : space μ P.L E)

/-- The slots of a telescoping difference. -/
def replaced (j : Fin (q+1)) := step (fun _ => Z) (fun _ => W) j

def growth (t : ℝ) := ell P Z.val t + ell P W.val t

omit [SigmaFinite μ] in
theorem pair_bounds (j : Fin (q+1)) :
    PairBounds (slots P z (replaced P Z W j)) 0 (remaining j.succ) j.succ P.L
      (sigma (Z-W).val) (growth P Z W) := by
  have hZ : StronglyMeasurable Z.val := Z.property.1
  have hW : StronglyMeasurable W.val := W.property.1
  apply of_slots j.succ_ne_zero (GraphLinear.measurable_sigma _ (hZ.sub hW))
    ((GraphLinear.measurable_ell P _ hZ).add (GraphLinear.measurable_ell P _ hW))
  · intro t
    change ‖component E 1 0 ((replaced P Z W j j).val t)‖ₑ ≤ _
    rw [replaced,TameNorm.step_self]
    exact le_rfl
  intro i hi hji t
  cases i using Fin.cases with
  | zero => exact (hi rfl).elim
  | succ i =>
    change ENNReal.ofReal ((1+P.L*|t|) *
      (‖component E 1 0 ((replaced P Z W j i).val t)‖ +
        ‖component E 1 1 ((replaced P Z W j i).val t)‖)) ≤ growth P Z W t
    rw [ell_one,replaced,growth]
    rcases TameNorm.step_other (fun _ => Z) (fun _ => W) (i := j) (j := i)
        (fun he => hji (congrArg Fin.succ he)) with he|he
    · rw [he]; exact le_add_right le_rfl
    · rw [he]; exact le_add_left le_rfl

variable {G H : ℝ → C(E,ℂ)}

theorem difference (hm : StripMeasure μ) (hz : StronglyMeasurable z)
    (hi : Integrable z μ) (hG : GraphLinear.Bound P Z.val z μ q G)
    (hH : GraphLinear.Bound P W.val z μ q H) :
    ∃ D : Fin (q+1) → ℝ → C(E,ℂ), (∀ j, Bound P z (replaced P Z W j) j (D j)) ∧
      (fun k => G k - H k) =ᵐ[μ] (fun k => ∑ j, D j k) := by
  choose D hD using fun j : Fin (q+1) => single P z (replaced P Z W j) hm hz hi j
  refine ⟨D,hD,?_⟩
  apply hm.injective (hG.integrable.sub hH.integrable)
    (integrable_finsetSum _ (fun j _ => (hD j).integrable))
  have hG' : Bound P z (fun _ => Z) (0 : Fin (q+1)) G := hG
  have hH' : Bound P z (fun _ => W) (0 : Fin (q+1)) H := hH
  funext x
  ext y
  have hsum : StarProduct.synth μ (fun k => ∑ j, D j k) x =
      ∑ j, StarProduct.synth μ (D j) x := by
    have hl := synth_lc Finset.univ (fun _ => (1:ℂ)) D (fun j _ => (hD j).integrable) x
    unfold linearCombination at hl
    simpa only [one_smul] using hl
  have hsub : StarProduct.synth μ (G - H) x =
      StarProduct.synth μ G x - StarProduct.synth μ H x := by
    unfold StarProduct.synth
    simp_rw [Pi.sub_apply,smul_sub]
    exact integral_sub (Push.integrable_phase (S := fun t => t) hG.integrable measurable_id x)
      (Push.integrable_phase (S := fun t => t) hH.integrable measurable_id x)
  rw [hsum,hsub,sub_apply,sum_apply,inverse P z _ hz hi hG',inverse P z _ hz hi hH',
    telescope P z _ _ hz hi]
  exact Finset.sum_congr rfl fun j _ => (inverse P z _ hz hi (hD j) x y).symm

section Tests

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : C(E,ℂ) →L[ℝ] X)

def direction (z : ℝ → Jet E r) (t : ℝ) := ‖T (component E r 0 (z t))‖ₑ

def test := (∀ f, ‖T f‖ = ‖f‖) ∨
  (∀ f, ‖T f‖ = ModeContinuity.weighted (phi P) f)

def constant := GraphLinear.supConstant P + GraphLinear.energyConstant P

theorem single_bound (hm : StripMeasure μ) (hz : StronglyMeasurable z)
    (hT : test P T) (j : Fin (q+1)) (h : Bound P z (replaced P Z W j) j G) :
    ∀ᵐ k ∂μ, ‖T (G k)‖ₑ ≤ constant P * 8^(q+2) *
      sandwich μ (sigma (Z-W).val) (starPow μ (growth P Z W) q) (direction T z) k := by
  have hd : Measurable (direction T z) :=
    (T.continuous.comp_stronglyMeasurable ((component E r 0).continuous.comp_stronglyMeasurable hz)).eNorm
  have h₀ (t : ℝ) :
      amplitude (slots P z (replaced P Z W j)) 0 0 t = component E r 0 (z t) := rfl
  rcases hT with hT|hT
  · have ht := pair_sup hm h (pair_bounds P z Z W j) hd (fun t => by
      rw [h₀,direction,← ofReal_norm,hT])
    filter_upwards [ht] with k hk
    rw [← ofReal_norm,hT,ofReal_norm]
    exact hk.trans (mul_le_mul_left (mul_le_mul_left
      (show GraphLinear.supConstant P ≤ constant P from le_add_right le_rfl) _) _)
  · have ht := pair_energy hm h (pair_bounds P z Z W j)
      (P.signed.profile_weight P.shape (Nat.zero_le 1)) hd
      (fun t => by rw [h₀,direction,← ofReal_norm,hT]; exact le_rfl)
    filter_upwards [ht] with k hk
    rw [← ofReal_norm,hT]
    exact hk.trans (mul_le_mul_left (mul_le_mul_left
      (show GraphLinear.energyConstant P ≤ constant P from le_add_left le_rfl) _) _)

theorem pointwise (hm : StripMeasure μ) (hz : StronglyMeasurable z)
    (hi : Integrable z μ) (hT : test P T) (hG : GraphLinear.Bound P Z.val z μ q G)
    (hH : GraphLinear.Bound P W.val z μ q H) :
    ∀ᵐ k ∂μ, ‖T (((q:ℝ)+2) • (G k - H k))‖ₑ ≤ constant P *
      (((q:ℝ≥0∞)+2)^2 * 8^(q+2) *
        sandwich μ (sigma (Z-W).val) (starPow μ (growth P Z W) q) (direction T z) k) := by
  obtain ⟨D,hD,he⟩ := difference P z Z W hm hz hi hG hH
  filter_upwards [he,ae_all_iff.mpr (fun j => single_bound P z Z W T hm hz hT j (hD j))]
    with k hk h
  rw [hk,map_smul,map_sum,eNorm_smul,← ofReal_norm ((q:ℝ)+2),Real.norm_of_nonneg (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_natCast,ENNReal.ofReal_ofNat]
  refine (mul_le_mul_right ((eNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => h j)) _).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  have hle : (q:ℝ≥0∞)+1 ≤ q+2 := add_le_add le_rfl (by norm_num)
  refine (mul_le_mul_right (mul_le_mul_left hle _) _).trans_eq ?_
  ring

end Tests

section Series

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : C(E,ℂ) →L[ℝ] X) {A B : ℕ → ℝ → C(E,ℂ)}

theorem conclusion (hm : StripMeasure μ) (hz : StronglyMeasurable z)
    (hi : Integrable z μ) (hT : test P T)
    (hA : ∀ q, GraphLinear.Bound P Z.val z μ q (A q))
    (hB : ∀ q, GraphLinear.Bound P W.val z μ q (B q))
    (ha : Wiener.Absolute μ (Wiener.analytic 0) (GraphLinear.linear A))
    (hb : Wiener.Absolute μ (Wiener.analytic 0) (GraphLinear.linear B)) :
    ∀ᵐ k ∂μ, ‖T ((∑' q, GraphLinear.linear A q k) - ∑' q, GraphLinear.linear B q k)‖ₑ ≤
      constant P * GraphCouplingNorm.factor 2 *
        sandwich μ (sigma (Z-W).val) (Wiener.envelope μ (growth P Z W)) (direction T z) k := by
  have h := (Wiener.coupling_series_le ((2:ℕ):ℝ)).choose_spec.2 (conv hm)
    (sigma (Z-W).val) (growth P Z W) (direction T z)
  change (fun k => ∑' q : ℕ, ((q:ℝ≥0∞)+2)^((2:ℕ):ℝ) * 8^(q+2) *
      sandwich μ (sigma (Z-W).val) (starPow μ (growth P Z W) q) (direction T z) k) ≤ᵐ[μ]
      fun k => GraphCouplingNorm.factor 2 * sandwich μ (sigma (Z-W).val)
        (Wiener.envelope μ (growth P Z W)) (direction T z) k at h
  simp only [ENNReal.rpow_natCast] at h
  have hw := Wiener.analytic_ge_one (le_refl 0)
  filter_upwards [h,ha.ae_summable hw,hb.ae_summable hw,
    ae_all_iff.mpr (fun q => pointwise P z Z W T hm hz hi hT (hA q) (hB q))]
    with k hk h₁ h₂ hq
  rw [← h₁.of_norm.tsum_sub h₂.of_norm,T.map_tsum (h₁.of_norm.sub h₂.of_norm),
    mul_assoc (constant P)]
  refine eNorm_tsum_le_tsum_eNorm.trans (le_trans ?_ (mul_le_mul_right hk _))
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun q => ?_
  rw [GraphLinear.linear,GraphLinear.linear,← smul_sub]
  exact hq q

end Series

section Jet

open KernelSeries (density)
open GraphCouplingNorm (base input)

variable (u : space μ P.L E)

def jetStep (j : Fin (q+1)) :=
  step (input P Z u q) (input P W u q) j.succ

omit [SigmaFinite μ] in
theorem jet_origin (j : Fin (q+1)) : jetStep P Z W u j 0 = u := by
  rw [jetStep,TameNorm.step_ne _ _ j.succ_ne_zero.symm]
  simp [input]

omit [SigmaFinite μ] in
theorem jet_delta (j : Fin (q+1)) : jetStep P Z W u j j.succ = Z-W := by
  simp [jetStep,input]

omit [SigmaFinite μ] in
theorem jet_other (j : Fin (q+1)) (i : Fin (q+2)) (hi : i ≠ 0) (hji : i ≠ j.succ) :
    jetStep P Z W u j i = Z ∨ jetStep P Z W u j i = W := by
  simpa only [jetStep,input,hi,↓reduceIte] using!
    TameNorm.step_other (input P Z u q) (input P W u q) hji

theorem jet_bound (hm : StripMeasure μ) (j : Fin (q+1)) :
    ∃ G : ℝ → Jet E 1, Integrable G μ ∧
      (∀ x (y : E), component E 1 0 (StarProduct.synth μ G x) y =
        GraphLinearJet.form P μ q x y (jetStep P Z W u j)) ∧
      ∀ᵐ k ∂μ, density P.L G k ≤
        (↑(3*(q+2)^2 : ℕ) : ℝ≥0∞) * ((base P * 8^(q+2)) *
          sandwich μ (density P.L (Z-W).val) (starPow μ (growth P Z W) q)
            (density P.L u.val) k) := by
  let F := family P (jetStep P Z W u j)
  obtain ⟨G,hG,_,he,hb⟩ := GraphTame.exists_tame_a F hm (le_refl 0)
    (fun i => space_graph P.scale (jetStep P Z W u j i))
  refine ⟨G,hG,fun x y => (he x y).trans (form_eq P _ x y).symm,?_⟩
  have hm' (f : space μ P.L E) := KernelSeries.measurable_density
    (show StronglyMeasurable f.val from f.property.1) P.L
  have hg : Measurable (growth P Z W) :=
    (GraphLinear.measurable_ell P _ Z.property.1).add (GraphLinear.measurable_ell P _ W.property.1)
  have hs := sandwich_bound hm (hm' u) (hm' (Z-W)) hg j.succ_ne_zero
    (f := fun i => density P.L (jetStep P Z W u j i).val)
    (fun t => by rw [jet_origin]) (fun t => by rw [jet_delta])
    (fun i hi hji t => by
      rw [growth,GraphCouplingNorm.ell_eq P,GraphCouplingNorm.ell_eq P]
      rcases jet_other P Z W u j i hi hji with h'|h'
      · rw [h']; exact le_add_right le_rfl
      · rw [h']; exact le_add_left le_rfl)
  filter_upwards [hs,hb] with k hk hu
  exact hu.trans (mul_le_mul_right (mul_le_mul_right hk _) _)

variable {R S : ℝ → Jet E 1}

theorem jet_difference (hm : StripMeasure μ) (hR : Integrable R μ) (hS : Integrable S μ)
    (h₁ : ∀ x (y : E), component E 1 0 (StarProduct.synth μ R x) y =
      GraphLinear.form P Z.val u.val μ q x y)
    (h₂ : ∀ x (y : E), component E 1 0 (StarProduct.synth μ S x) y =
      GraphLinear.form P W.val u.val μ q x y) :
    ∀ᵐ k ∂μ, density P.L (fun k => R k - S k) k ≤
        (↑(q+1 : ℕ) : ℝ≥0∞) * ((↑(3*(q+2)^2 : ℕ) : ℝ≥0∞) * ((base P * 8^(q+2)) *
          sandwich μ (density P.L (Z-W).val) (starPow μ (growth P Z W) q)
            (density P.L u.val) k)) := by
  choose D hD he hb using fun j : Fin (q+1) => jet_bound P Z W u hm j
  have heq : (fun k => R k - S k) =ᵐ[μ] fun k => ∑ j, D j k := by
    apply hm.injective (hR.sub hS) (integrable_finsetSum _ (fun j _ => hD j))
    funext x
    let F := family P (input P Z u q)
    apply coord_zero_injective E 1 F.pieces F.unique
    rw [← component_val E 1 0, Fin.val_zero]
    ext y
    have hsum : StarProduct.synth μ (fun k => ∑ j, D j k) x =
        ∑ j, StarProduct.synth μ (D j) x := by
      have hl := synth_lc Finset.univ (fun _ => (1:ℂ)) D (fun j _ => hD j) x
      unfold linearCombination at hl
      simpa only [one_smul] using hl
    have hsub : StarProduct.synth μ (R - S) x =
        StarProduct.synth μ R x - StarProduct.synth μ S x := by
      unfold StarProduct.synth
      simp_rw [Pi.sub_apply,smul_sub]
      exact integral_sub (Push.integrable_phase (S := fun t => t) hR measurable_id x)
        (Push.integrable_phase (S := fun t => t) hS measurable_id x)
    rw [hsum,hsub,map_sub,map_sum,sub_apply,sum_apply,h₁,h₂,← GraphCouplingNorm.input_form,
      ← GraphCouplingNorm.input_form]
    simp_rw [fun i => he i x y]
    exact TameNorm.map_tail (input P Z u q) (input P W u q)
      (GraphLinearJet.form P μ q x y) (by simp [input])
  filter_upwards [heq,ae_all_iff.mpr hb] with k hk h
  simp only [density]
  rw [hk]
  refine (mul_le_mul_left (eNorm_sum_le _ _) _).trans ?_
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum (fun j _ => h j)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem jet_pointwise (hm : StripMeasure μ) (hR : Integrable R μ) (hS : Integrable S μ)
    (h₁ : ∀ x (y : E), component E 1 0 (StarProduct.synth μ R x) y =
      GraphLinear.form P Z.val u.val μ q x y)
    (h₂ : ∀ x (y : E), component E 1 0 (StarProduct.synth μ S x) y =
      GraphLinear.form P W.val u.val μ q x y) :
    ∀ᵐ k ∂μ, density P.L (fun k => ((q : ℝ)+2) • (R k-S k)) k ≤
      3 * base P * (((q:ℝ≥0∞)+2)^4 * 8^(q+2) *
        sandwich μ (density P.L (Z-W).val) (starPow μ (growth P Z W) q)
          (density P.L u.val) k) := by
  filter_upwards [jet_difference P Z W u hm hR hS h₁ h₂] with k hk
  unfold density at hk ⊢
  rw [eNorm_smul,← ofReal_norm ((q:ℝ)+2),Real.norm_of_nonneg (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_ofNat,mul_assoc]
  refine (mul_le_mul_right hk _).trans ?_
  push_cast
  have hle : (q:ℝ≥0∞)+1 ≤ q+2 := add_le_add le_rfl (by norm_num)
  refine (mul_le_mul_right (mul_le_mul_left hle _) _).trans_eq ?_
  ring

theorem jet_conclusion (hm : StripMeasure μ) {R S : ℕ → ℝ → Jet E 1}
    (hR : ∀ q, Integrable (R q) μ) (hS : ∀ q, Integrable (S q) μ)
    (h₁ : ∀ q x (y : E), component E 1 0 (StarProduct.synth μ (R q) x) y =
      GraphLinear.form P Z.val u.val μ q x y)
    (h₂ : ∀ q x (y : E), component E 1 0 (StarProduct.synth μ (S q) x) y =
      GraphLinear.form P W.val u.val μ q x y)
    (hr : Wiener.Absolute μ (Wiener.joint 1 0 P.L) (GraphCouplingNorm.linear R))
    (hs : Wiener.Absolute μ (Wiener.joint 1 0 P.L) (GraphCouplingNorm.linear S)) :
    ∀ᵐ k ∂μ, density P.L (fun k => (∑' q, GraphCouplingNorm.linear R q k) -
      ∑' q, GraphCouplingNorm.linear S q k) k ≤
        3 * base P * GraphCouplingNorm.factor 4 *
          sandwich μ (density P.L (Z-W).val) (Wiener.envelope μ (growth P Z W))
            (density P.L u.val) k := by
  let F := fun (q : ℕ) k => ((q:ℝ)+2) • (R q k - S q k)
  have h := GraphCouplingNorm.density_sum hm 4 (F := F) (L := P.L)
    (σ := density P.L (Z-W).val) (g := growth P Z W) (z := density P.L u.val) (K := 3 * base P)
    (fun q => jet_pointwise P Z W u hm (hR q) (hS q) (h₁ q) (h₂ q))
  have hw := one_le_joint 1 (le_refl 0) P.L
  filter_upwards [h,hr.ae_summable hw,hs.ae_summable hw] with k hk hr' hs'
  refine le_trans ?_ hk
  simp only [density]
  rw [← hr'.of_norm.tsum_sub hs'.of_norm, ENNReal.tsum_mul_right]
  simp only [F,smul_sub,GraphCouplingNorm.linear]
  exact mul_le_mul_left eNorm_tsum_le_tsum_eNorm _

end Jet

end Gsqg.GraphLinearDifference

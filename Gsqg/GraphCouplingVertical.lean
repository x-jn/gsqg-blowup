module

public import Gsqg.GraphLinear
public import Gsqg.GraphTame
public import Gsqg.GraphCouplingNorm

@[expose] public section

/-!
# Vertical derivative with an unweighted direction, (nl:N1)(b)

Only the background pays the horizontal frequency weight. The
direction is free in every term. In a derivative term the other free
slot can be chosen to carry the only differentiated background factor.
-/

open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Gsqg.GraphCouplingVertical
open GraphFrequency VerticalJet GraphCoupling ModeIntegral AnalyticGraph
open GraphLinear (Data ell sigma tau phi energy)
open KernelFrequency KernelFubini
open Gsqg.Multilinear (majorant strip)
open Gsqg.ModeCount (Index degree multiplicity)

variable {μ : Measure ℝ} {E : Set ℝ} [CompactSpace E] {q : ℕ}
  (P : Data E) {Z z : ℝ → Jet E 1}

def input (Z z : ℝ → Jet E 1) (q : ℕ) (j : Fin (q+2)) := if j = 0 then z else Z

def family (hZ : StronglyMeasurable Z) (hz : StronglyMeasurable z) (q : ℕ) :
    Family (Fin (q+2)) E 1 where
  α := P.α
  c := P.c
  ε := P.ε
  lambda := P.L
  χ := P.χ
  q := fun t => (P.p t : ℂ)
  A := input Z z q
  alpha_pos := P.small
  alpha_lt := P.upper
  scale := P.scale
  small := P.signed.small.1
  upper := P.signed.small.2
  shape := P.shape
  nonneg := P.positive
  card := by simp
  order := le_rfl
  cutoff := P.cutoff
  cutoff_bound := P.bounded
  regular := (Complex.ofRealCLM.contDiff.comp P.signed.regular).of_le (by simp)
  support := by intro t ht; simp [P.signed.supported t (by rwa [← P.shape])]
  measurable := by intro i; unfold input; split <;> assumption

variable (hZ : StronglyMeasurable Z) (hz : StronglyMeasurable z)
    {a : Index (Fin (q+2))} {i : Fin (q+2)}

/-- Any derivative distribution of order at most one admits a choice
of the second free slot that leaves all paid positions undifferentiated. -/
theorem choose_slot (ha : (∑ j, a j) ≤ 1) :
    ∃ i : Fin (q+2), i ≠ 0 ∧ ∀ j ∈ remaining i, a (some j) = 0 := by
  obtain ⟨i,hi,h⟩ := GraphSlots.prescribed (by simp) 0 ha
  refine ⟨i,hi,fun j hj => ?_⟩
  obtain ⟨hu,hv⟩ := h j hj
  omega

theorem free_orders (hi : i ≠ 0) (ha : (∑ j, a j) ≤ 1) :
    a (some 0) + a (some i) ≤ 1 := by
  have hi' : some i ∈ Finset.univ.erase (some 0) := by simp [hi]
  have h := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) hi'
  rw [← Finset.add_sum_erase _ a (Finset.mem_univ (some 0))] at ha
  omega

theorem fits (hb : IsGraph μ 1 0 P.L Z) (h : Integrable z μ)
    (hi : i ≠ 0) (hd : ∀ j ∈ remaining i, a (some j) = 0) :
    Fits (family P hZ hz q) μ a (remaining i) := by
  refine ⟨(ModeContinuity.two_free hi.symm).2.2, fun j hj => by rw [hd j hj]; omega,
    fun j _ => ?_,fun j hj => ?_⟩
  · have hi' : Integrable ((family P hZ hz q).A j) μ := by
      change Integrable (input Z z q j) μ
      unfold input
      split
      · exact h
      · exact hb.integrable le_rfl
    exact ((component E 1 _).integrable_comp hi').norm
  · have he : (family P hZ hz q).A j = Z := ite_eq_right (remaining_iff.mp hj).2
    rw [hd j hj,he]
    exact GraphInputs.weighted_component hb le_rfl P.scale 0

theorem domain (hb : IsGraph μ 1 0 P.L Z) (h : Integrable z μ)
    (ha : (∑ j, a j) ≤ 1) : (family P hZ hz q).Domain μ a := by
  obtain ⟨i,hi,hd⟩ := choose_slot ha
  exact (fits_iff _).mpr ⟨remaining i,fits P hZ hz hb h hi hd⟩

def background (Z : ℝ → Jet E 1) (a : Index (Fin (q+2))) (t : ℝ) :=
  if a (some 0) = 0 then ‖Z t‖ₑ else sigma Z t

def direction (z : ℝ → Jet E 1) (a : Index (Fin (q+2))) (t : ℝ) :=
  component E 1 (a (some 0)) (z t)

include hZ in
theorem profile_bound (hi : i ≠ 0) (ha : (∑ j, a j) ≤ 1)
    (hd : ∀ j ∈ remaining i, a (some j) = 0) :
    PairBounds (m := fun _ => 1) (input Z z q) (fun j => a (some j)) (remaining i) i
      P.L (background Z a) (ell P Z) := by
  apply of_slots hi _ (GraphLinear.measurable_ell P Z hZ)
  · intro t
    simp only [input,hi,↓reduceIte,background]
    split_ifs with he
    · rw [← ofReal_norm,← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (norm_component_le E 1 _ _)
    · have := free_orders hi ha
      rw [show a (some i) = 0 by omega]
      exact le_rfl
  · intro j hj hji t
    simp only [input,hj,↓reduceIte,hd j (remaining_iff.mpr ⟨hji,hj⟩),Nat.zero_add,ell_one]
    exact le_rfl
  · unfold background
    by_cases h : a (some 0) = 0
    · simp only [h,↓reduceIte]
      exact hZ.eNorm
    · simp only [h,↓reduceIte]
      exact GraphLinear.measurable_sigma Z hZ

variable [SigmaFinite μ]

section Norms

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : C(E,ℂ) →L[ℝ] X)

/-- Both norms in (nl:N1)(b) are obtained using continuous linear maps. -/
def Test : Prop := (∀ f, ‖T f‖ = ‖f‖) ∨
  (∀ f, ‖T f‖ = ModeContinuity.weighted (phi P) f)

theorem sup_test : Test P (ContinuousLinearMap.id ℝ C(E,ℂ)) := .inl (fun _ => rfl)

theorem energy_test : Test P (energy P) := .inr fun u =>
  norm_energyMap (P.signed.profile_weight P.shape (Nat.zero_le 1)) u

def cost (δ : ℕ) := ENNReal.ofReal
  (P.c * P.signed.supNorm E δ * ∫ t, majorant P.α t ∂strip)

def constant := cost P 0 + cost P 1 + GraphLinear.energyConstant P

theorem constant_lt : constant P < ⊤ :=
  ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
    ⟨ENNReal.ofReal_lt_top,ENNReal.ofReal_lt_top⟩,ENNReal.ofReal_lt_top⟩

def quantity (z : ℝ → Jet E 1) (j : ℕ) (k : ℝ) := ‖T (component E 1 j (z k))‖ₑ

omit [SigmaFinite μ] in
theorem measurable_quantity (j : ℕ) (hz : StronglyMeasurable z) :
    Measurable (quantity T z j) :=
  (T.continuous.comp_stronglyMeasurable
    ((component E 1 j).continuous.comp_stronglyMeasurable hz)).eNorm

/-- For any distribution of one derivative, either it falls on z
or the direction is left undifferentiated. -/
theorem term (hm : StripMeasure μ) (hb : IsGraph μ 1 0 P.L Z) (h : Integrable z μ)
    (hT : Test P T) (ha : (∑ j, a j) ≤ 1) {G : ℝ → C(E,ℂ)}
    (hG : Density (family P hZ hz q) μ a G) :
    ∀ᵐ k ∂μ, ‖T (G k)‖ₑ ≤ constant P * 8^(q+2) *
      Wiener.sandwich μ (background Z a) (Wiener.starPow μ (ell P Z) q)
        (quantity T z (a (some 0))) k := by
  obtain ⟨i,hi,hd⟩ := choose_slot ha
  have hδ := (ModeLeibniz.degree_le a none).trans ha
  have he := all_bounds _ hm ha hG (fits P hZ hz hb h hi hd)
    (P.signed.sup_le P.shape (a none))
  have hpair := profile_bound P (z := z) hZ hi ha hd
  have hq := measurable_quantity T (a (some 0)) hz
  have h₀ (t : ℝ) :
      amplitude (m := fun _ => 1) (family P hZ hz q).A (fun j => a (some j)) 0 t =
        component E 1 (a (some 0)) (z t) := by simp only [amplitude,family,input,↓reduceIte]
  rcases hT with hT|hT
  · have ht := pair_sup hm he hpair hq (fun t => by
      rw [h₀,quantity,← ofReal_norm,hT])
    have hc : cost P (a none) ≤ constant P := by
      unfold constant
      refine le_trans ?_ (le_add_right le_rfl)
      rcases Nat.eq_zero_or_pos (a none) with h'|h'
      · rw [h']; exact le_add_right le_rfl
      · rw [show a none = 1 by omega]; exact le_add_left le_rfl
    filter_upwards [ht] with k hk
    rw [← ofReal_norm,hT,ofReal_norm]
    exact hk.trans (mul_le_mul_left (mul_le_mul_left hc _) _)
  · have ht := pair_energy hm he hpair (P.signed.profile_weight P.shape hδ) hq
      (fun t => by rw [h₀,quantity,← ofReal_norm,hT]; exact le_rfl)
    filter_upwards [ht] with k hk
    rw [← ofReal_norm,hT]
    exact hk.trans (mul_le_mul_left (mul_le_mul_left
      (show GraphLinear.energyConstant P ≤ constant P from le_add_left le_rfl) _) _)

/-- The first two coordinate estimates have one common scalar bound.
When the derivative hits the direction, the second free slot is not
differentiated and its full slope must not be charged. -/
def bound (P : Data E) (μ : Measure ℝ) (Z z : ℝ → Jet E 1) (q : ℕ) (k : ℝ) :=
  Wiener.sandwich μ (sigma Z) (Wiener.starPow μ (ell P Z) q) (quantity T z 1) k +
    Wiener.sandwich μ (fun t => ‖Z t‖ₑ) (Wiener.starPow μ (ell P Z) q) (quantity T z 0) k

theorem term_le (hm : StripMeasure μ) (hb : IsGraph μ 1 0 P.L Z) (h : Integrable z μ)
    (hT : Test P T) (ha : (∑ j, a j) ≤ 1) {G : ℝ → C(E,ℂ)}
    (hG : Density (family P hZ hz q) μ a G) :
    ∀ᵐ k ∂μ, ‖T (G k)‖ₑ ≤ constant P * 8^(q+2) * bound T P μ Z z q k := by
  filter_upwards [term P hZ hz T hm hb h hT ha hG] with k hk
  refine hk.trans (mul_le_mul_right ?_ _)
  unfold background bound
  have h₀ := (ModeLeibniz.degree_le a (some 0)).trans ha
  rcases Nat.eq_zero_or_pos (a (some 0)) with he|he
  · simp only [he,↓reduceIte]; exact le_add_left le_rfl
  · simp only [show a (some 0) = 1 by omega,one_ne_zero,↓reduceIte]
    exact le_add_right le_rfl

theorem vertical_le (hm : StripMeasure μ) (hb : IsGraph μ 1 0 P.L Z) (h : Integrable z μ)
    (hT : Test P T) {D : Index (Fin (q+2)) → ℝ → C(E,ℂ)}
    (hD : ∀ a, (∑ j, a j) ≤ 1 → Density (family P hZ hz q) μ a (D a)) :
    ∀ᵐ k ∂μ, ‖T (vertical 1 D k)‖ₑ ≤
      ((q:ℝ≥0∞)+3) * (constant P * 8^(q+2) * bound T P μ Z z q k) := by
  have hterm (a : Index (Fin (q+2))) (ha : a ∈ degree (Fin (q+2)) 1) :=
    term_le P hZ hz T hm hb h hT (ModeCount.mem_degree.mp ha).le
      (hD _ (ModeCount.mem_degree.mp ha).le)
  have ht : ∀ᵐ k ∂μ, ∀ a ∈ degree (Fin (q+2)) 1,
      ‖T (D a k)‖ₑ ≤ constant P * 8^(q+2) * bound T P μ Z z q k :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr hterm
  filter_upwards [ht] with k hk
  let S := degree (Fin (q+2)) 1
  have he : ((q:ℝ≥0∞)+3) = ∑ a ∈ S, (multiplicity a : ℝ≥0∞) := by
    rw [← Nat.cast_sum, ModeCount.degree_mass, Fintype.card_fin,pow_one]
    push_cast
    ring
  rw [he,Finset.sum_mul,vertical,linearCombination,map_sum]
  refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
  rw [Nat.cast_smul_eq_nsmul ℂ, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ,eNorm_smul,← ofReal_norm (Nat.multinomial Finset.univ a : ℝ),
    Real.norm_of_nonneg (by positivity),ENNReal.ofReal_natCast]
  exact mul_le_mul_right (hk a ha) _

end Norms

section Coefficients

/-- One actual jet-valued output, with its two coordinates recovered
from the undifferentiated and the differentiated forms. -/
structure OutputJet (P : Data E) (μ : Measure ℝ) [SigmaFinite μ]
    (Z z : ℝ → Jet E 1) (q : ℕ) (G : ℝ → Jet E 1) : Prop where
  integrable : Integrable G μ
  inverse : ∀ x (y : E), component E 1 0 (StarProduct.synth μ G x) y =
    GraphLinear.form P Z z μ q x y
  estimate : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : C(E,ℂ) →L[ℝ] X), Test P T →
      ∀ᵐ k ∂μ, ‖T (component E 1 1 (G k))‖ₑ ≤
        ((q:ℝ≥0∞)+3) * (constant P * 8^(q+2) * bound T P μ Z z q k)

theorem family_form (q : ℕ) (x : ℝ) (y : E) :
    (family P hZ hz q).form μ 0 x y = GraphLinear.form P Z z μ q x y := by
  have he : scalar (GraphLinear.slots Z z q) 0 =
      fun i t => Compactness.rep (component E 1 0 (input Z z q i t)) := by
    funext i t
    rw [scalar, GraphFrequency.ext_eq_rep]
    cases i using Fin.cases with
    | zero => simp only [input,↓reduceIte]; rfl
    | succ j => simp only [input,Fin.succ_ne_zero,↓reduceIte]; rfl
  rw [GraphLinear.form,he]
  simp only [Family.form,Family.term, Pi.zero_apply,iteratedDeriv_zero]
  rfl

include hZ hz in
theorem jet (hm : StripMeasure μ) (hb : IsGraph μ 1 0 P.L Z)
    (h : Integrable z μ) (q : ℕ) : ∃ G, OutputJet P μ Z z q G := by
  let F := family P hZ hz q
  have hd (a : Index (Fin (q+2))) (ha : (∑ j, a j) ≤ 1) := domain P hZ hz hb h ha
  choose! D hD using fun (a : Index (Fin (q+2))) (ha : (∑ j, a j) ≤ 1) =>
    density_exists F hm ha (hd a ha)
  have hi := F.coefficientJet_integrable 0 (hd 0 (by simp)) (fun a ha => hd a ha.le)
  obtain ⟨G,hG⟩ := KernelFrequency.output hm.frequency hi
  refine ⟨G,hG.result,fun x y => (GraphDerivative.form_inverse F hG hd x y).trans
    (family_form P hZ hz q x y),?_⟩
  have hi' (a : Index (Fin (q+2))) (ha : a ∈ Finset.univ.piAntidiag 1) :=
    (hD a (ModeCount.mem_degree.mp ha).le).integrable
  have he : (fun k => component E 1 1 (G k)) =ᵐ[μ] vertical 1 D := by
    have hiV : Integrable (vertical 1 D) μ := integrable_lc _ _ _ hi'
    apply hm.injective ((component E 1 1).integrable_comp hG.result) hiV
    funext x
    rw [StarProduct.synth_map _ hG.result,synth_phase,← hG.phase]
    simp_rw [GraphDerivative.phase_jet F]
    ext y
    rw [GraphDerivative.jet_formula F hd x y le_rfl,vertical,synth_lc _ _ _ hi',sum_apply]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [smul_apply,smul_eq_mul,(hD a (ModeCount.mem_degree.mp ha).le).inverse]
  intro X _ _ T hT
  filter_upwards [he,vertical_le P hZ hz T hm hb h hT hD] with k hk hu
  rwa [hk]

end Coefficients

end Gsqg.GraphCouplingVertical

end


/-!
# Summing the vertical derivative terms in (nl:N1)(b)

The multiplicity n times the n+1 differentiated factors costs at most
2n². The two convolution bounds are kept separate during summation.
-/

open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace Gsqg.GraphVerticalSum
open ModeIntegral GraphCouplingVertical GraphFrequency GraphCoupling StarProduct VerticalJet AnalyticGraph
open GraphLinear (Data sigma ell phi energy)
open GraphCouplingNorm (linear factor)
open Wiener (Absolute bracket analytic sandwich starPow envelope)

variable {E : Set ℝ} [CompactSpace E] {μ : Measure ℝ} [SigmaFinite μ] (P : Data E)
  {Z z : ℝ → Jet E 1} {G : ℕ → ℝ → Jet E 1}
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (T : C(E,ℂ) →L[ℝ] X)

def major (P : Data E) (μ : Measure ℝ) (Z z : ℝ → Jet E 1) (k : ℝ) :=
  sandwich μ (sigma Z) (envelope μ (ell P Z)) (quantity T z 1) k +
    sandwich μ (fun t => ‖Z t‖ₑ) (envelope μ (ell P Z)) (quantity T z 0) k

omit [SigmaFinite μ] in
theorem major_measurable : Measurable (major T P μ Z z) :=
  (Wiener.measurable_sandwich _ _ _ _).add (Wiener.measurable_sandwich _ _ _ _)

theorem weight_sum (hm : StripMeasure μ) :
    ∀ᵐ k ∂μ, ∑' q : ℕ, ((q:ℝ≥0∞)+2)^2 * 8^(q+2) *
      bound T P μ Z z q k ≤ factor 2 * major T P μ Z z k := by
  have hterm (B u : ℝ → ℝ≥0∞) :
      ∀ᵐ k ∂μ, ∑' q : ℕ, ((q:ℝ≥0∞)+2)^2 * 8^(q+2) *
          sandwich μ B (starPow μ (ell P Z) q) u k ≤
        factor 2 * sandwich μ B (envelope μ (ell P Z)) u k := by
    have h := (Wiener.coupling_series_le ((2:ℕ):ℝ)).choose_spec.2 (conv hm) B (ell P Z) u
    change (fun k => ∑' q : ℕ, ((q:ℝ≥0∞)+2)^((2:ℕ):ℝ) * 8^(q+2) *
      sandwich μ B (starPow μ (ell P Z) q) u k) ≤ᵐ[μ]
      fun k => factor 2 * sandwich μ B (envelope μ (ell P Z)) u k at h
    simp only [ENNReal.rpow_natCast] at h
    exact h
  filter_upwards [hterm (sigma Z) (quantity T z 1),
    hterm (fun t => ‖Z t‖ₑ) (quantity T z 0)] with k h₀ h₁
  simp only [bound,major,mul_add,tsum_add]
  exact add_le_add h₀ h₁

theorem component_smul (j : ℕ) (c : ℝ) (u : Jet E 1) :
    component E 1 j (c • u) = c • component E 1 j u := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ),map_smul,RCLike.real_smul_eq_coe_smul (K := ℂ)]

theorem series_bound (hm : StripMeasure μ) (hT : Test P T)
    (hG : ∀ q, OutputJet P μ Z z q (G q)) :
    ∀ᵐ k ∂μ, ∑' q, ‖T (component E 1 1 (linear G q k))‖ₑ ≤
      (2 * constant P) * factor 2 * major T P μ Z z k := by
  filter_upwards [weight_sum (Z := Z) (z := z) P T hm,
    ae_all_iff.mpr (fun q => (hG q).estimate T hT)] with k hk h
  rw [mul_assoc (2 * constant P)]
  refine le_trans ?_ (mul_le_mul_right hk _)
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun q => ?_
  rw [linear, component_smul, map_smul, eNorm_smul,← ofReal_norm ((q:ℝ)+2),
    Real.norm_of_nonneg (by positivity),ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_natCast,ENNReal.ofReal_ofNat]
  refine (mul_le_mul_right (h q) _).trans ?_
  have hle : (q:ℝ≥0∞) + 3 ≤ 2 * (q + 2 : ℝ≥0∞) := by
    rw [mul_add,two_mul]
    exact add_le_add (le_add_right le_rfl) (by norm_num)
  refine (mul_le_mul_right (mul_le_mul_left hle _) _).trans_eq ?_
  ring

theorem first_integrable (hm : StripMeasure μ) (hsmall : mass μ 1 0 P.L Z ≤ 1/32)
    (hZ : StronglyMeasurable Z) (hz : StronglyMeasurable z) (hi : Integrable z μ)
    (hG : ∀ q, OutputJet P μ Z z q (G q)) :
    Absolute μ (analytic 0) (fun q k => component E 1 1 (linear G q k)) := by
  let I := ContinuousLinearMap.id ℝ C(E,ℂ)
  have hgraph : IsGraph μ 1 0 P.L Z := ⟨hZ.aestronglyMeasurable,hsmall.trans_lt (by norm_num)⟩
  have hg : bracket μ 0 (ell P Z) ≤ 1/32 := by rwa [GraphLinear.ell_bracket P Z hZ]
  have hσ : bracket μ 0 (sigma Z) < ⊤ :=
    GraphLinear.sigma_finite Z hZ (hgraph.integrable le_rfl)
  have hZ' : bracket μ 0 (fun t => ‖Z t‖ₑ) < ⊤ := by
    rw [Wiener.bracket_eq hZ.eNorm]
    simp only [analytic,zero_mul,Real.exp_zero,ENNReal.ofReal_one,mul_one]
    exact hasFiniteIntegral_iff_eNorm.mp (hgraph.integrable le_rfl).2
  have hz' (j : ℕ) : bracket μ 0 (quantity I z j) < ⊤ := by
    rw [Wiener.bracket_eq (measurable_quantity I j hz)]
    simp only [analytic,zero_mul,Real.exp_zero,ENNReal.ofReal_one,mul_one]
    exact hasFiniteIntegral_iff_eNorm.mp ((component E 1 j).integrable_comp hi).2
  have hs (B u : ℝ → ℝ≥0∞) (hB : bracket μ 0 B < ⊤) (hu : bracket μ 0 u < ⊤) :
      (∫⁻ t, sandwich μ B (envelope μ (ell P Z)) u t * analytic 0 t ∂μ) < ⊤ := by
    rw [← Wiener.bracket_eq (Wiener.measurable_sandwich _ _ _ _)]
    exact (Wiener.bracket_sandwich (conv hm) (zero hm) le_rfl hg B u).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) hB) hu)
  have hF (q : ℕ) : AEStronglyMeasurable (fun k => component E 1 1 (linear G q k)) μ :=
    ((component E 1 1).integrable_comp ((hG q).integrable.smul ((q:ℝ)+2))).aestronglyMeasurable
  refine Wiener.absolute_of_bound hF (Wiener.measurable_analytic 0)
    (B := fun k => 2 * constant P * factor 2 * major I P μ Z z k) ?_ (series_bound P I hm (sup_test P) hG)
  have hc := ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp : (2:ℝ≥0∞) < ⊤)
    (constant_lt P)) (GraphCouplingNorm.finite 2)
  simp_rw [mul_assoc (2 * constant P * factor 2)]
  rw [lintegral_const_mul' _ _ hc.ne]
  apply ENNReal.mul_lt_top hc
  simp only [major,add_mul]
  rw [lintegral_add_left ((Wiener.measurable_sandwich _ _ _ _).fun_mul (Wiener.measurable_analytic _))]
  exact ENNReal.add_lt_top.mpr ⟨hs _ _ hσ (hz' 1),hs _ _ hZ' (hz' 0)⟩

variable (hZ : StronglyMeasurable Z) (hz : StronglyMeasurable z)

include hZ hz in
theorem resolve (hm : StripMeasure μ) (hsmall : mass μ 1 0 P.L Z ≤ 1/32)
    (hi : Integrable z μ) :
    ∃ G : ℕ → ℝ → Jet E 1, (∀ q, OutputJet P μ Z z q (G q)) ∧
      Absolute μ (analytic 0) (linear G) := by
  have hb : IsGraph μ 1 0 P.L Z := ⟨hZ.aestronglyMeasurable,hsmall.trans_lt (by norm_num)⟩
  choose G hG using jet P hZ hz hm hb hi
  obtain ⟨H,hH,hS,_⟩ := GraphLinear.coupling P Z z hm le_rfl hZ hz hsmall hi
  have he (q : ℕ) : (fun k => component E 1 0 (G q k)) =ᵐ[μ] H q := by
    apply hm.injective ((component E 1 0).integrable_comp (hG q).integrable) (hH q).integrable
    funext x
    ext y
    rw [synth_map _ (hG q).integrable,(hG q).inverse,synth_phase,(hH q).inverse]
    rfl
  have ht := first_integrable P hm hsmall hZ hz hi hG
  have hF (q : ℕ) : AEStronglyMeasurable (linear G q) μ :=
    ((hG q).integrable.smul ((q:ℝ)+2)).aestronglyMeasurable
  refine ⟨G,hG,hF,?_⟩
  refine lt_of_le_of_lt ?_ (ENNReal.add_lt_top.mpr ⟨hS.2,ht.2⟩)
  rw [← tsum_add]
  refine tsum_le_tsum fun q => ?_
  rw [← lintegral_add_left' (((hS.1 q).eNorm).fun_mul (Wiener.measurable_analytic _).aemeasurable)]
  refine lintegral_mono_ae ?_
  filter_upwards [he q] with k hk
  rw [← add_mul]
  apply mul_le_mul_left
  rw [← ofReal_norm,← GraphCoupling.ell_one,ENNReal.ofReal_add (by positivity) (by positivity),
    ofReal_norm,ofReal_norm,linear,component_smul,hk]
  exact le_rfl

/-- Both estimates act on the same coefficient of the summed series. -/
theorem conclude (hm : StripMeasure μ) (hT : Test P T)
    (hG : ∀ q, OutputJet P μ Z z q (G q)) (hs : Absolute μ (analytic 0) (linear G)) :
    ∀ᵐ k ∂μ, ‖T (component E 1 1 (∑' q, linear G q k))‖ₑ ≤
      2 * constant P * factor 2 * major T P μ Z z k := by
  filter_upwards [hs.ae_summable (Wiener.analytic_ge_one (le_refl 0)),
    series_bound P T hm hT hG] with k hk hb
  rw [(component E 1 1).map_tsum hk.of_norm, T.map_tsum (hk.of_norm.mapL (component E 1 1))]
  exact eNorm_tsum_le_tsum_eNorm.trans hb

include P in
/-- The series derivative is literally the first vertical derivative
of its continuous profile, including the one-sided endpoint values. -/
theorem derivative (u : Jet E 1) (y : E) :
    derivWithin (Compactness.rep (component E 1 0 u)) E y = component E 1 1 u y := by
  have hp : LocalPieces E := by
    rw [P.shape]
    exact localPieces_union isCompact_Icc isCompact_Icc (convex_Icc ..) (convex_Icc ..)
      (disjoint_left.mpr fun _ hu hv => by
        have h := Multilinear.profile_separation P.signed.small.2 hu hv
        norm_num at h)
  have hu : UniqueDiffOn ℝ E := by rw [P.shape]; exact ModeLeibniz.unique P.signed.small.1
  have he := (derivative_component hp u (by omega : 0 < 1) y.property).derivWithin (hu _ y.property)
  rwa [Compactness.rep_of_mem _ y.property] at he

end Gsqg.GraphVerticalSum

module

public import Gsqg.TameNorm
public import Gsqg.GraphLinearJet

@[expose] public section

/-!
# The difference of the two quadratic remainders

Proposition 3.11(a)–(c). The telescoping order puts the direction
in slot zero. We never charge it a horizontal weight in (b), even
when differentiating another slot vertically.
-/

noncomputable section

open MeasureTheory Filter Finset
open scoped ENNReal
namespace Gsqg.GraphRemainder
open Wiener GraphFrequency VerticalJet ModeIntegral AnalyticGraph GraphCoupling
open GraphDerivative GraphLinear ModeCount

variable {μ : Measure ℝ} [SigmaFinite μ] {ρ : ℝ} {q : ℕ}
    {E : Set ℝ} [CompactSpace E]

section Vertical

variable (P : Family (Fin (q+2)) E 1)
    {D : Index (Fin (q+2)) → ℝ → C(E,ℂ)}
    {U : Fin (q+2) → Index (Fin (q+2)) → ℝ → C(E,ℂ)}
    {G : ℝ → Jet E 1} {σ g z : ℝ → ℝ≥0∞} {i : Fin (q+2)}

theorem select_zero {a : Index (Fin (q+2))} (ha : a ∈ through (Fin (q+2)) 1) :
    ∃ s, Selected 1 a none s ∧ (0 : Fin (q+2)) ∉ s := by
  obtain ⟨s,hs⟩ := exists_selected (by simp) ha (some 0)
  refine ⟨s,⟨hs.1,?_⟩,fun h => hs.free 0 h rfl⟩
  intro k hk
  have := hs.half k hk
  omega

/-- Every non-free factor has order zero. The factor in position i
need not remain free, since its full ℓ₁ weight is available. -/
theorem vertical_term (hm : StripMeasure μ) (hρ : 0 ≤ ρ)
    (hA : ∀ j, IsGraph μ 1 ρ P.lambda (P.A j)) (h : Densities P μ D U)
    (hi : i ≠ 0) (hz : Measurable z) (hσ : Measurable σ) (hg : Measurable g)
    (h₀ : ∀ t, ‖P.A 0 t‖ₑ ≤ z t)
    (h₁ : ∀ t, KernelSeries.density P.lambda (P.A i) t ≤ σ t)
    (hr : ∀ j, j ≠ 0 → j ≠ i → ∀ t, KernelSeries.density P.lambda (P.A j) t ≤ g t)
    (a : Index (Fin (q+2))) (ha : a ∈ through (Fin (q+2)) 1) :
    ∀ᵐ k ∂μ, ‖D a k‖ₑ ≤
      (lowerConstant (GraphTame.constant P (GraphTame.profileSize P.q)) 1) *
        sandwich μ σ (starPow μ g q) z k := by
  obtain ⟨s,hs,hfree⟩ := select_zero ha
  have hd := mem_through.mp ha
  have hb := all_bounds P hm hd (h.plain a hd)
    (GraphTame.plain_fits P hρ (fun j => GraphSlots.of_full (hA j)) hs)
    (GraphTame.profile_bound P _ ((ModeLeibniz.degree_le a none).trans hd))
  let F := fun j t => ENNReal.ofReal (factor P.A P.lambda a none s j t)
  have hB (j t) : F j t ≤ KernelSeries.density P.lambda (P.A j) t := by
    have hv := ENNReal.ofReal_le_ofReal (factor_bound P.A P.lambda P.scale hs (hs.first ha j) t)
    rw [GraphTame.ell_eq P.A P.scale] at hv
    exact hv
  have hZ (t) : F 0 t ≤ z t := by
    unfold F
    rw [factor_free P.A P.lambda a hfree (by simp),value,ofReal_norm]
    exact (eNorm_le_iff_norm_le.mpr (norm_component_le _ _ _ _)).trans (h₀ t)
  have hw := sandwich_bound hm hz hσ hg hi hZ
    (fun t => (hB i t).trans (h₁ t)) (fun j hj hji t => (hB j t).trans (hr j hj hji t))
  filter_upwards [hb.sup,hw] with k hD hS
  rw [← ofReal_norm]
  exact hD.trans (mul_le_mul' (lowerConstant_le ha
    (GraphTame.constant P (GraphTame.profileSize P.q))) hS)

theorem vertical_bound (hm : StripMeasure μ) (hρ : 0 ≤ ρ)
    (hA : ∀ j, IsGraph μ 1 ρ P.lambda (P.A j))
    (h : Densities P μ D U) (hG : Realizes P μ D U G)
    (hi : i ≠ 0) (hz : Measurable z) (hσ : Measurable σ) (hg : Measurable g)
    (h₀ : ∀ t, ‖P.A 0 t‖ₑ ≤ z t)
    (h₁ : ∀ t, KernelSeries.density P.lambda (P.A i) t ≤ σ t)
    (hr : ∀ j, j ≠ 0 → j ≠ i → ∀ t, KernelSeries.density P.lambda (P.A j) t ≤ g t) :
    ∀ᵐ k ∂μ, ‖G k‖ₑ ≤
      KernelSeries.factor P.α P.c P.q * ((q:ℝ≥0∞)+2)^2 * 8^(q+2) *
        sandwich μ σ (starPow μ g q) z k := by
  let R := fun k => lowerConstant (GraphTame.constant P (GraphTame.profileSize P.q)) 1 *
    sandwich μ σ (starPow μ g q) z k
  have hb : ∀ᵐ k ∂μ, ∀ a ∈ through (Fin (q+2)) 1, ‖D a k‖ₑ ≤ R k :=
    (eventually_all_finset _).mpr (vertical_term P hm hρ hA h hi hz hσ hg h₀ h₁ hr)
  have ht : ∀ᵐ k ∂μ, ∀ r ∈ Finset.range (1+1),
      component E 1 r (G k) = vertical r D k :=
    (eventually_all_finset _).mpr fun r hr' => hG.plain r (Nat.le_of_lt_succ (mem_range.mp hr'))
  filter_upwards [hb, ht] with k hb ht
  rw [GraphTame.eNorm_range]
  calc
    _ ≤ ∑ a ∈ through (Fin (q+2)) 1, (multiplicity a : ℝ≥0∞) * ‖D a k‖ₑ := by
      rw [sum_through]
      apply Finset.sum_le_sum
      intro r hr'
      rw [ht r hr']
      exact GraphTame.term_vertical D r k
    _ ≤ ∑ a ∈ through (Fin (q+2)) 1, (multiplicity a : ℝ≥0∞) * R k :=
      Finset.sum_le_sum fun a ha => mul_le_mul_right (hb a ha) _
    _ = (↑(q+4 : ℕ) : ℝ≥0∞) * R k := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, sum_through]
      simp only [degree_mass, Fintype.card_fin, sum_range_succ, sum_range_zero, pow_zero, pow_one]
      congr 2
      omega
    _ ≤ (↑(3*(q+2)^2 : ℕ) : ℝ≥0∞) * R k :=
      mul_le_mul_left (Nat.cast_le.mpr (by nlinarith)) _
    _ = _ := by
      unfold R KernelSeries.factor
      rw [GraphTame.lower_eq]
      push_cast
      ring

end Vertical
section Pair

variable (P : Data E) (Q : Family (Fin (q+2)) E 1)
    {D : Index (Fin (q+2)) → ℝ → C(E,ℂ)}
    {U : Fin (q+2) → Index (Fin (q+2)) → ℝ → C(E,ℂ)}
    {G : ℝ → Jet E 1} {σ g : ℝ → ℝ≥0∞} {i : Fin (q+2)}

theorem vertical_zero (D : Index (Fin (q+2)) → ℝ → C(E,ℂ)) : vertical 0 D = D 0 := by
  funext t
  simp [vertical,linearCombination,Nat.multinomial]

theorem density_eq {L : ℝ} (hL : 0 ≤ L) (A : ℝ → Jet E 1) (k : ℝ) :
    KernelSeries.density L A k = ENNReal.ofReal ((1+L*|k|)*‖A k‖) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity)
    (by positivity), ENNReal.ofReal_one,ofReal_norm,mul_comm]
  rfl

theorem sup_energy (hm : StripMeasure μ)
    (hα : Q.α = P.α) (hc : Q.c = P.c) (hp : Q.q = fun t => (P.p t : ℂ))
    (hA : ∀ j, IsGraph μ 1 0 Q.lambda (Q.A j))
    (h : Densities Q μ D U) (hG : Realizes Q μ D U G)
    (hi : i ≠ 0) (hσ : Measurable σ) (hg : Measurable g)
    (h₁ : ∀ t, sigma (Q.A i) t ≤ σ t)
    (hr : ∀ j, j ≠ 0 → j ≠ i → ∀ t, KernelSeries.density Q.lambda (Q.A j) t ≤ g t) :
    ∀ᵐ k ∂μ, sigma G k ≤ supConstant P * 8^(q+2) *
      sandwich μ σ (starPow μ g q) (sigma (Q.A 0)) k ∧
      tau P G k ≤ energyConstant P * 8^(q+2) *
      sandwich μ σ (starPow μ g q) (tau P (Q.A 0)) k := by
  have hs : Selected 1 (0 : Index (Fin (q+2))) none (remaining i) :=
    ⟨(ModeContinuity.two_free hi.symm).2.2,fun _ _ => by simp⟩
  have hq : ∀ t, ‖iteratedDeriv 0 Q.q t‖ ≤ P.signed.supNorm E 0 := by
    rw [hp]
    exact P.signed.sup_le P.shape 0
  have hd : (∑ j, (0 : Index (Fin (q+2))) j) ≤ 1 := by simp
  have hb := all_bounds Q hm hd (h.plain 0 hd)
    (GraphTame.plain_fits Q le_rfl (fun j => GraphSlots.of_full (hA j)) hs) hq
  have hp' := of_slots (m := fun _ => 1) (d := fun _ => 0) (A := Q.A) (L := Q.lambda)
    hi hσ hg h₁ (fun j hj hji t => by
      rw [GraphCoupling.ell_one]
      exact (density_eq Q.scale (Q.A j) t).symm.trans_le (hr j hj hji t))
  have hv := pair_sup hm hb hp' (measurable_sigma (Q.A 0) (Q.measurable 0))
    (fun t => by rw [ofReal_norm]; exact le_rfl)
  have hw : ModeContinuity.ProfileWeight (phi P) (iteratedDeriv 0 Q.q) E
      (P.signed.rootNorm E) P.signed.constant := by
    rw [hp]
    exact P.signed.profile_weight P.shape (Nat.zero_le 1)
  have he := pair_energy hm hb hp' hw (measurable_tau P (Q.A 0) (Q.measurable 0))
    (fun _ => le_rfl)
  have h0 := hG.plain 0 (by omega)
  rw [vertical_zero] at h0
  filter_upwards [h0,hv,he] with k hk hv he
  rw [hα,hc] at hv he
  unfold sigma tau
  rw [hk]
  exact ⟨hv,he⟩

end Pair

section Collect

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

abbrev terms (q : ℕ) (X : Type*) := Fin (q+2) → Fin (q+1) → ℝ → X

def block (F : terms q X) (k : ℝ) := ∑ i, ∑ j, F i j k

theorem block_bound (B : X →L[ℝ] Y) (w : ℝ → ℝ≥0∞)
    {F : terms q X} {K R : ℝ≥0∞} {d : ℕ} {k : ℝ}
    (h : ∀ i j, ‖B (F i j k)‖ₑ * w k ≤ K * ((q:ℝ≥0∞)+2)^d * 8^(q+2) * R) :
    ‖B (block F k)‖ₑ * w k ≤ K * ((q:ℝ≥0∞)+2)^(d+2) * 8^(q+2) * R := by
  unfold block
  simp_rw [map_sum]
  calc
    _ ≤ (∑ i, ∑ j, ‖B (F i j k)‖ₑ) * w k :=
      mul_le_mul_left ((eNorm_sum_le _ _).trans
        (Finset.sum_le_sum fun _ _ => eNorm_sum_le _ _)) _
    _ ≤ ∑ _ : Fin (q+2), ∑ _ : Fin (q+1), K * ((q:ℝ≥0∞)+2)^d * 8^(q+2) * R := by
      simp_rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.sum_const,card_univ,card_univ,Fintype.card_fin,Fintype.card_fin,
        nsmul_eq_mul,nsmul_eq_mul]
      push_cast
      refine (mul_le_mul_right (mul_le_mul_left
        (add_le_add_right (by norm_num : (1:ℝ≥0∞) ≤ 2) (q:ℝ≥0∞)) _) _).trans_eq ?_
      rw [pow_add]
      ring

def polynomial (d : ℕ) := (coefficient_bound d).choose

theorem polynomial_lt (d : ℕ) : polynomial d < ⊤ := (coefficient_bound d).choose_spec.1

theorem collected (hm : StripMeasure μ) (B : X →L[ℝ] Y) (w : ℝ → ℝ≥0∞)
    {F : ∀ q : ℕ, terms q X} {K : ℝ≥0∞} {d : ℕ} {σ g z : ℝ → ℝ≥0∞}
    (h : ∀ (q : ℕ) i j, ∀ᵐ k ∂μ, ‖B (F q i j k)‖ₑ * w k ≤
      K * ((q:ℝ≥0∞)+2)^d * 8^(q+2) * sandwich μ σ (starPow μ g q) z k) :
    ∀ᵐ k ∂μ, (∑' q, ‖B (block (F q) k)‖ₑ * w k) ≤
      K * polynomial (d+2) * sandwich μ σ (envelope μ g) z k := by
  have hb := ae_all_iff.mpr fun q => ae_all_iff.mpr fun i => ae_all_iff.mpr (h q i)
  filter_upwards [hb, sandwich_series (conv hm) σ z (measurable_starPow μ g)
    (fun j => 16^j)] with k hk he
  change _ ≤ K * polynomial (d+2) * sandwich μ σ (fun t => ∑' j, 16^j * starPow μ g j t) z k
  rw [← he,← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro q
  refine (block_bound B w (F := F q) (hk q)).trans ?_
  rw [mul_assoc K]
  refine (mul_le_mul_left (mul_le_mul_right ((coefficient_bound _).choose_spec.2 q) K) _).trans_eq ?_
  unfold polynomial
  dsimp only
  ac_rfl

end Collect

section Series

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : ∀ q : ℕ, terms q X} {K : ℝ≥0∞} {σ g z : ℝ → ℝ≥0∞}

def series (F : ∀ q : ℕ, terms q X) (k : ℝ) := ∑' q, block (F q) k

omit [SigmaFinite μ] in
theorem evaluated (B : X →L[ℝ] Y) (w : ℝ → ℝ≥0∞)
    (hs : ∀ᵐ k ∂μ, Summable (fun q => block (F q) k))
    (h : ∀ᵐ k ∂μ, (∑' q, ‖B (block (F q) k)‖ₑ * w k) ≤
      K * sandwich μ σ (envelope μ g) z k) :
    ∀ᵐ k ∂μ, ‖B (series F k)‖ₑ * w k ≤ K * sandwich μ σ (envelope μ g) z k := by
  filter_upwards [hs,h] with k hs hk
  rw [series,B.map_tsum hs]
  rw [ENNReal.tsum_mul_right] at hk
  exact (mul_le_mul_left eNorm_tsum_le_tsum_eNorm _).trans hk

omit [NormedSpace ℝ X] in
theorem absolute (hm : StripMeasure μ) (hρ : 0 ≤ ρ) {L : ℝ}
    (hg : bracket μ ρ g ≤ 1/32) (hσ : bracket μ ρ σ < ⊤) (hz : bracket μ ρ z < ⊤)
    (hK : K < ⊤) (hF : ∀ q i j, Integrable (F q i j) μ)
    (h : ∀ᵐ k ∂μ, (∑' q, ‖block (F q) k‖ₑ * (1+horizontal L k)) ≤
      K * sandwich μ σ (envelope μ g) z k) :
    Absolute μ (joint 1 ρ L) (fun q => block (F q)) := by
  have hB := TameNorm.remainder_norm hm hρ hg h
  have hfin := hB.trans_lt (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) hK) hσ) hz)
  have hi (q) : AEStronglyMeasurable (block (F q)) μ :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
      Finset.aestronglyMeasurable_fun_sum _ fun j _ => (hF q i j).1
  refine ⟨hi,?_⟩
  have hw : Measurable (fun k => 1+horizontal L k) :=
    measurable_const.add (measurable_horizontal L)
  have ha (q) := (hi q).eNorm.fun_mul hw.aemeasurable
  rw [TameNorm.bracket_ae (AEMeasurable.tsum ha)] at hfin
  rw [← lintegral_tsum (fun q => (hi q).eNorm.fun_mul
    (measurable_joint 1 ρ L).aemeasurable)]
  refine lt_of_le_of_lt (lintegral_mono fun k => ?_) hfin
  rw [← ENNReal.tsum_mul_right]
  exact tsum_le_tsum fun q => le_of_eq (by simp only [joint,pow_one]; ac_rfl)

end Series

section Inputs

open GraphLinearJet (space family space_graph)
open TameNorm (remainderInputs)
open KernelSeries (density measurable_density)

variable (P : Data E) (x u v : space μ P.L E)

def profile (P : Data E) (t : ℝ) := (P.p t : ℂ)
def kernelCost (P : Data E) := KernelSeries.factor P.α P.c (profile P)
def envelopeInput := density P.L x.val + density P.L u.val + density P.L v.val
def changes := density P.L u.val + density P.L v.val
def unweighted := sigma u.val + sigma v.val

omit [SigmaFinite μ] in
theorem measurable_input : Measurable (envelopeInput P x u v) :=
  ((measurable_density x.property.1 P.L).add
    (measurable_density u.property.1 P.L)).add (measurable_density v.property.1 P.L)

omit [SigmaFinite μ] in
theorem measurable_changes : Measurable (changes P u v) :=
  (measurable_density u.property.1 P.L).add (measurable_density v.property.1 P.L)

omit [SigmaFinite μ] in
theorem measurable_unweighted : Measurable (unweighted P u v) :=
  (measurable_sigma _ u.property.1).add (measurable_sigma _ v.property.1)

theorem density_add (L : ℝ) (A B : ℝ → Jet E 1) (t : ℝ) :
    density L (A+B) t ≤ density L A t + density L B t := by
  unfold density
  rw [Pi.add_apply,← add_mul]
  exact mul_le_mul_left (eNorm_add_le ..) _

variable (i : Fin (q+2)) (j : Fin (q+1))

omit [SigmaFinite μ] in
theorem rest (r : Fin (q+2)) (hr : r ≠ 0) (hr' : r ≠ j.succ) (t : ℝ) :
    density P.L (remainderInputs x u v i j r).val t ≤ envelopeInput P x u v t := by
  simp only [envelopeInput,Pi.add_apply]
  rcases TameNorm.remainder_other x u v i j hr hr' with h|h|h
  · rw [h]
    exact (density_add P.L x.val u.val t).trans le_self_add
  · rw [h,add_right_comm]
    exact (density_add P.L x.val v.val t).trans le_self_add
  · rw [h]
    exact le_self_add.trans le_self_add

omit [SigmaFinite μ] in
theorem marked :
    (∀ t, sigma (remainderInputs x u v i j j.succ).val t ≤ unweighted P u v t) ∧
    (∀ t, density P.L (remainderInputs x u v i j j.succ).val t ≤ changes P u v t) := by
  rcases TameNorm.remainder_perturbation x u v i j with h|h
  · rw [h]
    simp only [unweighted,changes,Pi.add_apply]
    exact ⟨fun _ => le_self_add,fun _ => le_self_add⟩
  · rw [h]
    simp only [unweighted,changes,Pi.add_apply]
    exact ⟨fun _ => le_add_self,fun _ => le_add_self⟩

/-- A single summand of the second telescoping identity, with the
four simultaneous bounds of (a), (b), and (c). -/
structure Child (G : ℝ → Jet E 1) : Prop where
  integ : Integrable G μ
  inverse : ∀ t (y : E), component E 1 0 (StarProduct.synth μ G t) y =
    GraphLinearJet.form P μ q t y (remainderInputs x u v i j)
  sup : ∀ᵐ k ∂μ, sigma G k ≤ supConstant P * 8^(q+2) *
    sandwich μ (unweighted P u v) (starPow μ (envelopeInput P x u v) q) (sigma (u-v).val) k
  energy : ∀ᵐ k ∂μ, tau P G k ≤ energyConstant P * 8^(q+2) *
    sandwich μ (unweighted P u v) (starPow μ (envelopeInput P x u v) q) (tau P (u-v).val) k
  vertical : ∀ᵐ k ∂μ, ‖G k‖ₑ ≤ kernelCost P * ((q:ℝ≥0∞)+2)^2 * 8^(q+2) *
    sandwich μ (changes P u v) (starPow μ (envelopeInput P x u v) q) (fun t => ‖(u-v).val t‖ₑ) k
  full : ∀ᵐ k ∂μ, density P.L G k ≤ kernelCost P * ((q:ℝ≥0∞)+2)^2 * 8^(q+2) *
    sandwich μ (changes P u v) (starPow μ (envelopeInput P x u v) q) (density P.L (u-v).val) k

theorem child (hm : StripMeasure μ) : ∃ G, Child P x u v i j G := by
  let V := remainderInputs x u v i j
  let Q := family P V
  have hA (r) : IsGraph μ 1 0 Q.lambda (Q.A r) := space_graph P.scale (V r)
  obtain ⟨D,U,G,h,hG⟩ := jet_exists Q hm le_rfl hA
  have h0 : Q.A 0 = (u-v).val := congrArg Subtype.val (TameNorm.remainder_zero x u v i j)
  have hi := Fin.succ_ne_zero j
  have hr := rest P x u v i j
  have hg := measurable_input P x u v
  obtain ⟨hσ,hw⟩ := marked P x u v i j
  have hs := sup_energy P Q hm rfl rfl rfl hA h hG hi
    (measurable_unweighted P u v) hg hσ hr
  rw [h0] at hs
  refine ⟨G,hG.integrable,fun t y => (hG.inverse t y).trans
      (GraphLinearJet.form_eq P V t y).symm,hs.mono (fun _ hk => hk.1),
      hs.mono (fun _ hk => hk.2),?_,?_⟩
  · exact vertical_bound Q hm le_rfl hA h hG hi
      (u-v).property.1.measurable.eNorm (measurable_changes P u v) hg
      (fun t => by rw [h0]) hw hr
  · have hb := GraphTame.tame_a Q hm le_rfl hA (GraphTame.profile_bound Q) h
      hG.plain hG.horizontal
    rw [GraphTame.lower_eq] at hb
    have hw' := sandwich_bound hm (measurable_density (u-v).property.1 P.L)
      (measurable_changes P u v) hg hi (f := fun r => density P.L (Q.A r))
      (fun t => by rw [h0]) hw hr
    filter_upwards [hb,hw'] with k hb hw'
    refine hb.trans ?_
    rw [← mul_assoc]
    apply mul_le_mul' _ hw'
    change _ ≤ KernelSeries.factor Q.α Q.c Q.q * _ * _
    unfold KernelSeries.factor
    push_cast
    exact le_of_eq (by ring)

end Inputs
section Assemble

open GraphLinearJet (space)
open StarProduct (synth)
open KernelSeries (density)
variable (P : Data E) (x u v : space μ P.L E)
    {F : ∀ q : ℕ, terms q (Jet E 1)}

/-- Degree q+2 of the nonlinear residual minus the corresponding term
with v. Replacing v by zero gives the nonlinear residual itself. -/
def residualTerm (q : ℕ) (t : ℝ) (y : E) :=
  let M := GraphLinearJet.form P μ q t y
  M (fun _ => x+u) - M (fun _ => x+v) - (q+2) • M (TameNorm.initial x (u-v))

omit [SigmaFinite μ] in
theorem synth_sum {n : ℕ} (H : Fin n → ℝ → Jet E 1)
    (h : ∀ i, Integrable (H i) μ) (t : ℝ) :
    synth μ (fun k => ∑ i, H i k) t = ∑ i, synth μ (H i) t := by
  have hb := synth_lc univ (fun _ => 1) H (fun i _ => h i) t
  unfold linearCombination at hb
  simpa only [one_smul] using hb

theorem inverse_block (h : ∀ q i j, Child P x u v i j (F q i j))
    (q : ℕ) (t : ℝ) (y : E) :
    component E 1 0 (synth μ (block (F q)) t) y = residualTerm P x u v q t y := by
  have hi (i : Fin (q+2)) :
      Integrable (fun k => ∑ j, F q i j k) μ :=
    integrable_finsetSum univ fun j _ => (h q i j).integ
  unfold residualTerm block
  dsimp only
  rw [synth_sum (fun i k => ∑ j, F q i j k) hi,
    TameNorm.difference x u v _ (fun w e => GraphLinearJet.form_symmetric P w t y e)]
  simp_rw [fun i => synth_sum (F q i) (fun j => (h q i j).integ) t,map_sum,sum_apply]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => (h q i j).inverse t y))

theorem inverse_series (hρ : 0 ≤ ρ)
    (h : ∀ q i j, Child P x u v i j (F q i j))
    (ha : Absolute μ (joint 1 ρ P.L) (fun q => block (F q))) (t : ℝ) (y : E) :
    HasSum (fun q => residualTerm P x u v q t y)
      (component E 1 0 (synth μ (series F) t) y) := by
  simp_rw [← inverse_block P x u v h]
  exact ((KernelSeries.synth_hasSum ha hρ t).map (component E 1 0)
    (component E 1 0).continuous).map (ContinuousMap.evalCLM ℂ y)
    (ContinuousMap.evalCLM ℂ y).continuous

/-- Constants depend only on the kernel and profile. The polynomial
loss accounts for the q+2 times q+1 choices of distinguished slots. -/
structure Estimates (G : ℝ → Jet E 1) : Prop where
  sup : ∀ᵐ k ∂μ, sigma G k ≤ supConstant P * polynomial 2 *
    sandwich μ (unweighted P u v) (envelope μ (envelopeInput P x u v)) (sigma (u-v).val) k
  energy : ∀ᵐ k ∂μ, tau P G k ≤ energyConstant P * polynomial 2 *
    sandwich μ (unweighted P u v) (envelope μ (envelopeInput P x u v)) (tau P (u-v).val) k
  vertical : ∀ᵐ k ∂μ, ‖G k‖ₑ ≤ kernelCost P * polynomial 4 *
    sandwich μ (changes P u v) (envelope μ (envelopeInput P x u v)) (fun t => ‖(u-v).val t‖ₑ) k
  full : ∀ᵐ k ∂μ, density P.L G k ≤ kernelCost P * polynomial 4 *
    sandwich μ (changes P u v) (envelope μ (envelopeInput P x u v)) (density P.L (u-v).val) k

theorem horizontal_total (hm : StripMeasure μ)
    (h : ∀ q i j, Child P x u v i j (F q i j)) :
    ∀ᵐ k ∂μ, (∑' q, ‖block (F q) k‖ₑ * (1+horizontal P.L k)) ≤ kernelCost P * polynomial 4 *
    sandwich μ (changes P u v) (envelope μ (envelopeInput P x u v)) (density P.L (u-v).val) k :=
  collected hm (ContinuousLinearMap.id ℝ (Jet E 1)) (fun k => 1+horizontal P.L k)
    (d := 2) (F := F) (fun q i j => (h q i j).full)

theorem estimates (hm : StripMeasure μ) (hρ : 0 ≤ ρ)
    (h : ∀ q i j, Child P x u v i j (F q i j))
    (ha : Absolute μ (joint 1 ρ P.L) (fun q => block (F q))) :
    Estimates P x u v (series F) := by
  have hs := (ha.ae_summable (one_le_joint 1 hρ P.L)).mono fun _ hk => hk.of_norm
  let B := (component E 1 0).restrictScalars ℝ
  let J := ContinuousLinearMap.id ℝ (Jet E 1)
  let V := (GraphLinear.energy P).comp B
  constructor
  · have hb := collected hm B (fun _ => 1) (F := F) (K := supConstant P) (d := 0)
      (σ := unweighted P u v) (g := envelopeInput P x u v) (z := sigma (u-v).val)
      (fun q i j => by simpa only [B,pow_zero,mul_one] using! (h q i j).sup)
    simpa only [B,mul_one] using! evaluated B (fun _ => 1) hs hb
  · have hv (a : Jet E 1) : ‖V a‖ₑ = ENNReal.ofReal
        (ModeContinuity.weighted (phi P) (component E 1 0 a)) :=
      energy_eNorm P _
    have hb := collected hm V (fun _ => 1) (F := F) (K := energyConstant P) (d := 0)
      (σ := unweighted P u v) (g := envelopeInput P x u v) (z := tau P (u-v).val)
      (fun q i j => by simpa only [hv,pow_zero,mul_one] using! (h q i j).energy)
    simpa only [hv,mul_one] using! evaluated V (fun _ => 1) hs hb
  · have hb := collected hm J (fun _ => 1) (F := F) (K := kernelCost P) (d := 2)
      (σ := changes P u v) (g := envelopeInput P x u v) (z := fun t => ‖(u-v).val t‖ₑ)
      (fun q i j => by simpa only [mul_one] using! (h q i j).vertical)
    simpa only [mul_one] using! evaluated J (fun _ => 1) hs hb
  · exact evaluated J (fun k => 1+horizontal P.L k) hs (horizontal_total P x u v hm h)

omit [SigmaFinite μ] in
theorem changes_le : changes P u v ≤ envelopeInput P x u v := by
  intro t
  simp only [changes,envelopeInput,Pi.add_apply]
  exact add_le_add le_add_self le_rfl

omit [SigmaFinite μ] in
theorem delta_le : density P.L (u-v).val ≤ changes P u v := by
  intro t
  change ‖u.val t - v.val t‖ₑ * (1 + horizontal P.L t) ≤
    ‖u.val t‖ₑ * (1+horizontal P.L t) + ‖v.val t‖ₑ * (1+horizontal P.L t)
  rw [← add_mul]
  exact mul_le_mul_left (eNorm_sub_le ..) _

theorem total_absolute (hm : StripMeasure μ) (hρ : 0 ≤ ρ)
    (h : ∀ q i j, Child P x u v i j (F q i j))
    (hg : bracket μ ρ (envelopeInput P x u v) ≤ 1/32) :
    Absolute μ (joint 1 ρ P.L) (fun q => block (F q)) := by
  have hs := (bracket_mono (m := μ) (Eventually.of_forall (changes_le P x u v)) ρ).trans_lt
    (hg.trans_lt (by finiteness))
  have hz := (bracket_mono (Eventually.of_forall (delta_le P u v)) ρ).trans_lt hs
  exact absolute hm hρ hg hs hz (ENNReal.mul_lt_top
    (KernelSeries.factor_finite P.α P.c (profile P)) (polynomial_lt 4))
    (fun q i j => (h q i j).integ) (horizontal_total P x u v hm h)

/-- The same represented difference has all four bounds in Proposition
3.11(a)–(c), including the energy estimate and the unweighted C¹ bound. -/
theorem nl_N2 (hm : StripMeasure μ) (hρ : 0 ≤ ρ)
    (hs : AnalyticGraph.mass μ 1 ρ P.L x.val + AnalyticGraph.mass μ 1 ρ P.L u.val +
      AnalyticGraph.mass μ 1 ρ P.L v.val ≤ 1/32) :
    ∃ G : ℝ → Jet E 1, IsGraph μ 1 ρ P.L G ∧
      (∀ t (y : E), HasSum (fun q => residualTerm P x u v q t y)
        (component E 1 0 (synth μ G t) y)) ∧ Estimates P x u v G := by
  choose F hF using fun (q : ℕ) (i : Fin (q+2)) (j : Fin (q+1)) => child P x u v i j hm
  have hg := TameNorm.small_sum x.property.1.aestronglyMeasurable
    u.property.1.aestronglyMeasurable v.property.1.aestronglyMeasurable hs
  have ha := total_absolute P x u v hm hρ hF hg
  exact ⟨series F,KernelSeries.sum_graph ha hρ,inverse_series P x u v hρ hF ha,
    estimates P x u v hm hρ hF ha⟩

theorem nl_N2lip (hm : StripMeasure μ) (hρ : 0 ≤ ρ)
    (hs : AnalyticGraph.mass μ 1 ρ P.L x.val + AnalyticGraph.mass μ 1 ρ P.L u.val +
      AnalyticGraph.mass μ 1 ρ P.L v.val ≤ 1/32)
    {G : ℝ → Jet E 1} (hG : IsGraph μ 1 ρ P.L G) (h : Estimates P x u v G) :
    bracket μ ρ (tau P G) ≤ 2 * (energyConstant P * polynomial 2) *
      (bracket μ ρ (sigma u.val) + bracket μ ρ (sigma v.val)) *
        bracket μ ρ (tau P (u-v).val) ∧
    AnalyticGraph.mass μ 1 ρ P.L G ≤ 2 * (kernelCost P * polynomial 4) *
      (AnalyticGraph.mass μ 1 ρ P.L u.val + AnalyticGraph.mass μ 1 ρ P.L v.val) *
        AnalyticGraph.mass μ 1 ρ P.L (u-v).val := by
  have hg := TameNorm.small_sum x.property.1.aestronglyMeasurable
    u.property.1.aestronglyMeasurable v.property.1.aestronglyMeasurable hs
  exact ⟨TameNorm.remainder_lip hm hρ hg
    (measurable_sigma u.val u.property.1).aemeasurable
    (measurable_sigma v.val v.property.1).aemeasurable h.energy,
    TameNorm.graph_lip hm hρ hg u.property.1.aestronglyMeasurable
      v.property.1.aestronglyMeasurable (u-v).property.1.aestronglyMeasurable hG.measurable h.full⟩

end Assemble
section Third

variable {X : Type*} [AddCommGroup X] (x y z : X) (i : Fin (q+2)) (j : Fin (q+1))

open TameNorm

theorem pivot_change {r : Fin (q+2)} (hr : r ≠ 0) :
    pivot x z 0 i r - pivot y z 0 i r = x-y := by
  have h : Equiv.swap i 0 r ≠ i :=
    fun he => hr ((Equiv.swap i 0).injective (he.trans (Equiv.swap_apply_right _ _).symm))
  rw [pivot,pivot,Function.comp_apply,Function.comp_apply,step_ne _ _ h,step_ne _ _ h]
  split <;> abel

theorem pivot_mark :
    remainderInputs x z 0 i j j.succ = remainderInputs y z 0 i j j.succ := by
  rw [remainderInputs,remainderInputs,step_self,step_self,initial,initial,
    Function.update_of_ne (Fin.succ_ne_zero j),Function.update_of_ne (Fin.succ_ne_zero j)]
  have he := pivot_change x y z i (Fin.succ_ne_zero j)
  rw [← sub_eq_zero]
  calc
    _ = (pivot x z 0 i j.succ - pivot y z 0 i j.succ) - (x-y) := by abel
    _ = 0 := by rw [he,sub_self]

theorem rest_change {r : Fin (q+2)} (hr : r ≠ 0) (hr' : r ≠ j.succ) :
    remainderInputs x z 0 i j r - remainderInputs y z 0 i j r = x-y := by
  rw [remainderInputs,remainderInputs,step_ne _ _ hr',step_ne _ _ hr']
  split
  · exact pivot_change x y z i hr
  · simp [initial,hr]

def triple (k : Fin (q+2)) :=
  step (remainderInputs x z 0 i j) (remainderInputs y z 0 i j) k

theorem triple_zero {k : Fin (q+2)} (hk : k ≠ 0) :
    triple x y z i j k 0 = z := by
  rw [triple,step_ne _ _ hk.symm]
  simp

theorem triple_second {k : Fin (q+2)} (hk : k ≠ j.succ) :
    triple x y z i j k j.succ = z ∨ triple x y z i j k j.succ = 0 := by
  rw [triple,step_ne _ _ hk.symm]
  split <;> exact remainder_perturbation _ z 0 i j

theorem triple_third {k : Fin (q+2)} (hk : k ≠ 0) (hk' : k ≠ j.succ) :
    triple x y z i j k k = x-y :=
  (step_self _ _ k).trans (rest_change x y z i j hk hk')

theorem triple_rest {k r : Fin (q+2)} (hr : r ≠ 0) (hr' : r ≠ j.succ) (hr'' : r ≠ k) :
    triple x y z i j k r = x+z ∨ triple x y z i j k r = y+z ∨
    triple x y z i j k r = x ∨ triple x y z i j k r = y := by
  rw [triple,step_ne _ _ hr'']
  split
  · have h := remainder_other x z 0 i j hr hr'
    simp only [add_zero] at h
    tauto
  · have h := remainder_other y z 0 i j hr hr'
    simp only [add_zero] at h
    tauto

end Third

section ThirdForm

open TameNorm
open GraphLinearJet (space)
variable (P : Data E) (x y z : space μ P.L E)

/-- Applying the double telescope at each background first keeps
the same two distinguished slots on both sides. -/
theorem as_double (q : ℕ) (t : ℝ) (a : E) :
    residualTerm P x z 0 q t a =
    ∑ i : Fin (q+2), ∑ j : Fin (q+1),
      GraphLinearJet.form P μ q t a (remainderInputs x z 0 i j) :=
  TameNorm.difference x z 0 _ (fun w e => GraphLinearJet.form_symmetric P w t a e)

/-- The quadratic term does not depend on x. -/
theorem cancel_head (t : ℝ) (a : E) :
    residualTerm P x z 0 0 t a - residualTerm P y z 0 0 t a = 0 := by
  rw [as_double,as_double,sub_eq_zero]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  funext r
  fin_cases j
  fin_cases r
  · simp
  · exact pivot_mark (q := 0) x y z i 0

theorem third_form (q : ℕ) (t : ℝ) (a : E) :
    residualTerm P x z 0 (q+1) t a - residualTerm P y z 0 (q+1) t a =
      ∑ i : Fin (q+3), ∑ j : Fin (q+2), ∑ k : Fin (q+3),
        GraphLinearJet.form P μ (q+1) t a (triple x y z i j k) := by
  rw [as_double,as_double,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  exact telescope _ _ _ (step_map _ _ (GraphLinearJet.form P μ (q+1) t a))

end ThirdForm
section Quadratic

open GraphLinearJet (space)
variable (P : Data E) (x z : space μ P.L E)

/-- The two quadratic estimates (nl:N2norm) on the residual itself. -/
theorem nl_N2norm (hm : StripMeasure μ) (hρ : 0 ≤ ρ)
    (hs : AnalyticGraph.mass μ 1 ρ P.L x.val + AnalyticGraph.mass μ 1 ρ P.L z.val ≤ 1/32)
    {G : ℝ → Jet E 1} (hG : IsGraph μ 1 ρ P.L G) (h : Estimates P x z 0 G) :
    bracket μ ρ (tau P G) ≤ 2 * (energyConstant P * polynomial 2) *
      bracket μ ρ (sigma z.val) * bracket μ ρ (tau P z.val) ∧
    AnalyticGraph.mass μ 1 ρ P.L G ≤ 2 * (kernelCost P * polynomial 4) *
      AnalyticGraph.mass μ 1 ρ P.L z.val ^ 2 := by
  have h0 : AnalyticGraph.mass μ 1 ρ P.L (0 : space μ P.L E).val = 0 := by
    change (∫⁻ k, ‖(0 : Jet E 1)‖ₑ * joint 1 ρ P.L k ∂μ) = 0
    have he : ‖(0 : Jet E 1)‖ₑ = 0 := by rw [← ofReal_norm,norm_zero,ENNReal.ofReal_zero]
    simp only [he,zero_mul,lintegral_zero]
  have hσ : bracket μ ρ (sigma (0 : space μ P.L E).val) = 0 := by
    rw [bracket_eq (measurable_sigma _ (0 : space μ P.L E).property.1)]
    simp [sigma]
  have hb := nl_N2lip P x z 0 hm hρ (by rwa [h0,add_zero]) hG h
  rw [hσ,h0,add_zero,add_zero,sub_zero] at hb
  rw [sq]
  rw [mul_assoc (2 * (kernelCost P * polynomial 4))] at hb
  exact hb

end Quadratic


end Gsqg.GraphRemainder

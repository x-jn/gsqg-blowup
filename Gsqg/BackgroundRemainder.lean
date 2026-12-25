module

public import Gsqg.GraphRemainder
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-!
# Three distinguished slots in Proposition 3.11(d)

After telescoping the two perturbations, changing the background
leaves the first two distinguished slots unchanged. The third
difference is exactly the change of the background. Summing over
the remaining slots costs only the same geometric envelope.
-/

open MeasureTheory Filter Finset
open scoped ENNReal
noncomputable section
namespace Gsqg.BackgroundRemainder

open Wiener GraphFrequency GraphCoupling

variable {μ : Measure ℝ} [SigmaFinite μ] {q : ℕ}

section Triple

variable {z σ b g : ℝ → ℝ≥0∞}

def triple (q : ℕ) (z σ b g : ℝ → ℝ≥0∞) (i : Fin (q+3)) :=
  if i = 0 then z else if i = 1 then σ else if i = 2 then b else g

theorem triple_eq (hm : StripMeasure μ) (hz : Measurable z) (hσ : Measurable σ)
    (hb : Measurable b) (hg : Measurable g) (q : ℕ) :
    Push.star μ (triple q z σ b g) =ᵐ[μ]
      sandwich μ (star μ σ b) (starPow μ g q) z := by
  have hF (i : Fin (q+3)) : Measurable (triple q z σ b g i) := by
    unfold triple
    split_ifs <;> assumption
  apply (withDensity_eq_iff_of_sigmaFinite (measurable_push _).aemeasurable
    (measurable_sandwich _ _ _ _).aemeasurable).mp
  have h₀ : triple q z σ b g 0 = z := ite_eq_left rfl
  have h₁ : triple q z σ b g (0 : Fin (q+2)).succ = σ := by
    rw [triple,ite_eq_right (Fin.succ_ne_zero _)]
    exact ite_eq_left rfl
  have h₂ : triple q z σ b g (0 : Fin (q+1)).succ.succ = b := by
    rw [triple,ite_eq_right (Fin.succ_ne_zero _)]
    have hne : (0 : Fin (q+1)).succ.succ ≠ (1 : Fin (q+3)) :=
      fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ (show
        (0 : Fin (q+1)).succ.succ = (0 : Fin (q+2)).succ from h))
    rw [ite_eq_right hne]
    exact ite_eq_left rfl
  have ht : (fun i : Fin q => triple q z σ b g i.succ.succ.succ) = fun _ => g := by
    funext i
    have h₁' : i.succ.succ.succ ≠ (1 : Fin (q+3)) :=
      fun h => i.succ.succ_ne_zero (Fin.succ_injective _
        (show i.succ.succ.succ = (0 : Fin (q+2)).succ from h))
    have h₂' : i.succ.succ.succ ≠ (2 : Fin (q+3)) := by
      change i.succ.succ.succ ≠ (0 : Fin (q+1)).succ.succ
      intro h
      exact i.succ_ne_zero (Fin.succ_injective _ (Fin.succ_injective _ h))
    rw [triple,ite_eq_right (Fin.succ_ne_zero _),ite_eq_right h₁',ite_eq_right h₂']
  rw [hm.frequency.star_cons hF,hm.frequency.star_cons (fun i => hF i.succ),
    hm.frequency.star_cons (fun i => hF i.succ.succ),h₀,h₁,h₂,ht,
    star_constant hm hg,sandwich_spec (conv hm),star_spec (conv hm),
    Measure.conv_comm (μ.withDensity z), ← Measure.conv_assoc]

theorem triple_bound (hm : StripMeasure μ) (hz : Measurable z) (hσ : Measurable σ)
    (hb : Measurable b) (hg : Measurable g) {i j : Fin (q+3)}
    (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j)
    {f : Fin (q+3) → ℝ → ℝ≥0∞} (h₀ : ∀ t, f 0 t ≤ z t)
    (h₁ : ∀ t, f i t ≤ σ t) (h₂ : ∀ t, f j t ≤ b t)
    (hr : ∀ k, k ≠ 0 → k ≠ i → k ≠ j → ∀ t, f k t ≤ g t) :
    Push.star μ f ≤ᵐ[μ] sandwich μ (star μ σ b) (starPow μ g q) z := by
  let e₁ := Equiv.swap (1 : Fin (q+3)) i
  let e₂ := Equiv.swap (2 : Fin (q+3)) (e₁.symm j)
  let e := e₂.trans e₁
  have h₀' : e₁ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by simp) hi.symm
  have h₁' : e₁ 1 = i := Equiv.swap_apply_left _ _
  have h₀'' : (0 : Fin (q+3)) ≠ e₁.symm j :=
    fun h => hj (by rw [← e₁.apply_symm_apply j,← h,h₀'])
  have h₁'' : (1 : Fin (q+3)) ≠ e₁.symm j :=
    fun h => hij (by rw [← e₁.apply_symm_apply j,← h,h₁'])
  have hz0 : (0 : Fin (q+3)) ≠ 2 := by
    change (0 : Fin (q+3)) ≠ (0 : Fin (q+1)).succ.succ
    exact (Fin.succ_ne_zero _).symm
  have hz1 : (1 : Fin (q+3)) ≠ 2 := by
    change (0 : Fin (q+2)).succ ≠ (0 : Fin (q+1)).succ.succ
    exact fun h => (Fin.succ_ne_zero _).symm (Fin.succ_injective _ h)
  have e0 : e 0 = 0 := by
    change e₁ (e₂ 0) = 0
    rw [show e₂ 0 = 0 from Equiv.swap_apply_of_ne_of_ne hz0 h₀'',h₀']
  have e1 : e 1 = i := by
    change e₁ (e₂ 1) = i
    rw [show e₂ 1 = 1 from Equiv.swap_apply_of_ne_of_ne hz1 h₁'',h₁']
  have e2 : e 2 = j := by
    change e₁ (e₂ 2) = j
    rw [show e₂ 2 = e₁.symm j from Equiv.swap_apply_left _ _, e₁.apply_symm_apply]
  have he (r t) : (f ∘ e) r t ≤ triple q z σ b g r t := by
    simp only [Function.comp_apply,triple]
    split_ifs with h h' h''
    · simpa only [h,e0] using h₀ t
    · simpa only [h',e1] using h₁ t
    · simpa only [h'',e2] using h₂ t
    · exact hr _ (fun ha => h (e.injective (ha.trans e0.symm)))
        (fun ha => h' (e.injective (ha.trans e1.symm)))
        (fun ha => h'' (e.injective (ha.trans e2.symm))) t
  filter_upwards [star_permute hm f e,ModeCount.star_mono hm.frequency he,
    triple_eq hm hz hσ hb hg q] with k hk hl hr'
  rwa [hk,← hr']

end Triple
section Collect

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

abbrev terms (q : ℕ) (X : Type*) := Fin (q+3) → Fin (q+2) → Fin (q+3) → ℝ → X

def block (F : terms q X) (k : ℝ) := ∑ i, ∑ j, ∑ r, F i j r k

def cost (d : ℕ) := (coefficient_bound (d+3)).choose * 16

theorem cost_lt (d : ℕ) : cost d < ⊤ :=
  ENNReal.mul_lt_top (coefficient_bound (d+3)).choose_spec.1
    (by simp)

theorem block_bound (B : X →L[ℝ] Y) (w : ℝ → ℝ≥0∞)
    {F : terms q X} {K R : ℝ≥0∞} {d : ℕ} {k : ℝ}
    (h : ∀ i j r, ‖B (F i j r k)‖ₑ * w k ≤ K * ((q:ℝ≥0∞)+3)^d * 8^(q+3) * R) :
    ‖B (block F k)‖ₑ * w k ≤ K * cost d * (16^q * R) := by
  unfold block
  simp_rw [map_sum]
  calc
    _ ≤ (∑ i, ∑ j, ∑ r, ‖B (F i j r k)‖ₑ) * w k :=
      mul_le_mul_left ((eNorm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ =>
        (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => eNorm_sum_le _ _))) _
    _ ≤ ∑ _ : Fin (q+3), ∑ _ : Fin (q+2), ∑ _ : Fin (q+3),
        K * ((q:ℝ≥0∞)+3)^d * 8^(q+3) * R := by
      simp_rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        Finset.sum_le_sum fun r _ => h i j r
    _ ≤ K * (((q:ℝ≥0∞)+3)^(d+3) * 8^(q+3)) * R := by
      simp only [Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      push_cast
      refine (mul_le_mul_right (mul_le_mul_left
        (add_le_add_right (by norm_num : (2:ℝ≥0∞) ≤ 3) (q:ℝ≥0∞)) _) _).trans_eq ?_
      rw [pow_add]
      ring
    _ ≤ _ := by
      have hc := (coefficient_bound (d+3)).choose_spec.2 (q+1)
      rw [Nat.cast_add,Nat.cast_one,add_assoc,show (1:ℝ≥0∞)+2 = 3 by norm_num] at hc
      refine (mul_le_mul_left (mul_le_mul_right hc K) R).trans ?_
      unfold cost
      rw [pow_succ]
      exact le_of_eq (by ring)

theorem collected (hm : StripMeasure μ) (B : X →L[ℝ] Y) (w : ℝ → ℝ≥0∞)
    {F : ∀ q : ℕ, terms q X} {K : ℝ≥0∞} {d : ℕ} {σ g z : ℝ → ℝ≥0∞}
    (h : ∀ (q : ℕ) i j r, ∀ᵐ k ∂μ, ‖B (F q i j r k)‖ₑ * w k ≤
      K * ((q:ℝ≥0∞)+3)^d * 8^(q+3) * sandwich μ σ (starPow μ g q) z k) :
    ∀ᵐ k ∂μ, (∑' q, ‖B (block (F q) k)‖ₑ * w k) ≤
      K * cost d * sandwich μ σ (envelope μ g) z k := by
  have hb := ae_all_iff.mpr fun q => ae_all_iff.mpr fun i =>
    ae_all_iff.mpr fun j => ae_all_iff.mpr (h q i j)
  filter_upwards [hb, sandwich_series (conv hm) σ z (measurable_starPow μ g)
    (fun j => 16^j)] with k hk he
  change _ ≤ K * cost d * sandwich μ σ (fun t => ∑' j, 16^j * starPow μ g j t) z k
  rw [← he,← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun q => block_bound B w (F := F q) (hk q)

end Collect
section Estimates

open GraphLinear GraphDerivative KernelFrequency KernelFubini ModeContinuity
open ModeCount VerticalJet AnalyticGraph ModeIntegral
open KernelSeries (density)
open Multilinear (weight majorant strip)

variable {E : Set ℝ} [CompactSpace E] (P : Data E)
    (Q : Family (Fin (q+3)) E 1)
    {D : Index (Fin (q+3)) → ℝ → C(E,ℂ)}
    {U : Fin (q+3) → Index (Fin (q+3)) → ℝ → C(E,ℂ)}
    {G : ℝ → Jet E 1} {σ b g z : ℝ → ℝ≥0∞} {i j : Fin (q+3)}

/-- Leave the changed background and one perturbation free. The
second perturbation carries the full horizontal weight. -/
theorem energy_bound (hm : StripMeasure μ)
    (hα : Q.α = P.α) (hc : Q.c = P.c) (hp : Q.q = fun t => (P.p t : ℂ))
    (hA : ∀ r, IsGraph μ 1 0 Q.lambda (Q.A r))
    (h : Densities Q μ D U) (hG : Realizes Q μ D U G)
    (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j)
    (hz : Measurable z) (hσ : Measurable σ) (hb : Measurable b) (hg : Measurable g)
    (h₀ : ∀ t, tau P (Q.A 0) t ≤ z t)
    (h₁ : ∀ t, sigma (Q.A i) t ≤ σ t)
    (h₂ : ∀ t, ell P (Q.A j) t ≤ b t) (hL : Q.lambda = P.L)
    (hr : ∀ r, r ≠ 0 → r ≠ i → r ≠ j → ∀ t, ell P (Q.A r) t ≤ g t) :
    ∀ᵐ k ∂μ, tau P G k ≤ energyConstant P * 8^(q+3) *
      sandwich μ (star μ σ b) (starPow μ g q) z k := by
  have hs : Selected 1 (0 : Index (Fin (q+3))) none (remaining i) :=
    ⟨(ModeContinuity.two_free hi.symm).2.2,fun _ _ => by simp⟩
  have hq : ∀ t, ‖iteratedDeriv 0 Q.q t‖ ≤ P.signed.supNorm E 0 := by
    rw [hp]
    exact P.signed.sup_le P.shape 0
  have hd : (∑ j, (0 : Index (Fin (q+3))) j) ≤ 1 := by simp
  have hf := all_bounds Q hm hd (h.plain 0 hd)
    (GraphTame.plain_fits Q le_rfl (fun r => GraphSlots.of_full (hA r)) hs) hq
  have hw : ProfileWeight (phi P) (iteratedDeriv 0 Q.q) E
      (P.signed.rootNorm E) P.signed.constant := by
    rw [hp]
    exact P.signed.profile_weight P.shape (Nat.zero_le 1)
  let f := fun r t => ENNReal.ofReal (energyWeight (m := fun _ => 1)
    Q.A (fun _ => 0) (remaining i) Q.lambda (phi P) 0 r t)
  have he (r : Fin (q+3)) (hr : r ≠ 0) (hr' : r ≠ i) (t : ℝ) :
      f r t = ell P (Q.A r) t := by
    have hs' := remaining_iff.mpr ⟨hr',hr⟩
    simp only [f,energyWeight,hr,↓reduceIte,weight,size,KernelFubini.slope,
      hs',amplitude,Nat.zero_add,ell_one,hL,GraphLinear.ell]
  have ht := triple_bound hm hz hσ hb hg hi hj hij (f := f)
    (fun t => by simpa only [f,energyWeight,↓reduceIte] using! h₀ t)
    (fun t => by
      simp only [f,energyWeight,hi,↓reduceIte,weight_free
        (show i ∉ remaining i by simp [remaining]),ofReal_norm]
      exact h₁ t)
    (fun t => by rw [he j hj hij.symm]; exact h₂ t)
    (fun r h₃ h₄ h₅ t => by rw [he r h₃ h₄]; exact hr r h₃ h₄ h₅ t)
  have h0 := hG.plain 0 (by omega)
  have hv : vertical 0 D = D 0 := by
    funext t
    simp [vertical,linearCombination,Nat.multinomial]
  rw [hv] at h0
  filter_upwards [h0,ht,hf.energy hw (show 0 ∉ remaining i by simp [remaining])]
    with k hk ht he'
  unfold tau
  rw [hk]
  refine he'.trans (mul_le_mul' ?_ ht)
  rw [hα,hc,show P.c * 8^(q+3) * P.signed.constant * P.signed.rootNorm E *
      (∫ r, majorant P.α r ∂strip) =
    P.c * P.signed.constant * P.signed.rootNorm E * (∫ r, majorant P.α r ∂strip) * 8^(q+3) by ring,
    ENNReal.ofReal_mul' (by positivity),ENNReal.ofReal_pow (by positivity)]
  simp [energyConstant]

/-- The full graph estimate also retains both perturbation weights. -/
theorem full_bound (hm : StripMeasure μ) (hA : ∀ r, IsGraph μ 1 0 Q.lambda (Q.A r))
    (h : Densities Q μ D U) (hG : Realizes Q μ D U G)
    (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j)
    (hz : Measurable z) (hσ : Measurable σ) (hb : Measurable b) (hg : Measurable g)
    (h₀ : ∀ t, density Q.lambda (Q.A 0) t ≤ z t)
    (h₁ : ∀ t, density Q.lambda (Q.A i) t ≤ σ t)
    (h₂ : ∀ t, density Q.lambda (Q.A j) t ≤ b t)
    (hr : ∀ r, r ≠ 0 → r ≠ i → r ≠ j → ∀ t, density Q.lambda (Q.A r) t ≤ g t) :
    ∀ᵐ k ∂μ, density Q.lambda G k ≤ KernelSeries.factor Q.α Q.c Q.q *
      ((q:ℝ≥0∞)+3)^2 * 8^(q+3) * sandwich μ (star μ σ b) (starPow μ g q) z k := by
  have ht := triple_bound hm hz hσ hb hg hi hj hij
    (f := fun r => density Q.lambda (Q.A r)) h₀ h₁ h₂ hr
  have hv := GraphTame.tame_a Q hm le_rfl hA (GraphTame.profile_bound Q) h
    hG.plain hG.horizontal
  rw [GraphTame.lower_eq] at hv
  filter_upwards [ht,hv] with k ht hv
  refine hv.trans ?_
  rw [← mul_assoc]
  apply mul_le_mul' _ ht
  unfold KernelSeries.factor
  push_cast
  exact le_of_eq (by ring)

end Estimates
section Evaluate

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : ∀ q : ℕ, terms q X} {K : ℝ≥0∞} {σ g z : ℝ → ℝ≥0∞} {ρ : ℝ}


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
    (hK : K < ⊤) (hF : ∀ q i j r, Integrable (F q i j r) μ)
    (h : ∀ᵐ k ∂μ, (∑' q, ‖block (F q) k‖ₑ * (1+horizontal L k)) ≤
      K * sandwich μ σ (envelope μ g) z k) :
    Absolute μ (joint 1 ρ L) (fun q => block (F q)) := by
  have hB := TameNorm.remainder_norm hm hρ hg h
  have hfin := hB.trans_lt (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) hK) hσ) hz)
  have hi (q) : AEStronglyMeasurable (block (F q)) μ :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
      Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
        Finset.aestronglyMeasurable_fun_sum _ fun r _ => (hF q i j r).1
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

end Evaluate
section Inputs

open GraphLinear GraphDerivative VerticalJet ModeIntegral AnalyticGraph
open GraphLinearJet (space family space_graph)
open GraphRemainder (triple_zero triple_second triple_third triple_rest envelopeInput kernelCost)
open KernelSeries (density measurable_density)
variable {E : Set ℝ} [CompactSpace E] (P : Data E) (x y z : space μ P.L E)

def energyInput := star μ (sigma (x-y).val) (density P.L z.val)
def graphInput := star μ (density P.L (x-y).val) (density P.L z.val)

variable (i : Fin (q+3)) (j : Fin (q+2)) (k : Fin (q+3))

structure Child (G : ℝ → Jet E 1) : Prop where
  integ : Integrable G μ
  inverse : ∀ t (a : E), component E 1 0 (StarProduct.synth μ G t) a =
    GraphLinearJet.form P μ (q+1) t a (GraphRemainder.triple x y z i j k)
  energy : ∀ᵐ t ∂μ, tau P G t ≤ energyConstant P * 8^(q+3) *
    sandwich μ (energyInput P x y z) (starPow μ (envelopeInput P x y z) q) (tau P z.val) t
  full : ∀ᵐ t ∂μ, density P.L G t ≤ kernelCost P * ((q:ℝ≥0∞)+3)^2 * 8^(q+3) *
    sandwich μ (graphInput P x y z) (starPow μ (envelopeInput P x y z) q) (density P.L z.val) t

theorem zero_child {r : Fin (q+3)} (h : GraphRemainder.triple x y z i j k r = 0) :
    Child P x y z i j k 0 := by
  refine ⟨integrable_zero _ _ _,fun t a => ?_, ae_of_all _ fun t => ?_,ae_of_all _ fun t => ?_⟩
  · rw [(GraphLinearJet.form P μ (q+1) t a).map_coord_zero r h]
    simp [StarProduct.synth]
  · change ENNReal.ofReal (ModeContinuity.weighted (phi P) (component E 1 0 0)) ≤ _
    rw [← energy_eNorm P,map_zero,map_zero,← ofReal_norm,norm_zero,ENNReal.ofReal_zero]
    exact zero_le
  · change ‖(0 : Jet E 1)‖ₑ * (1 + horizontal P.L t) ≤ _
    rw [← ofReal_norm,norm_zero,ENNReal.ofReal_zero,zero_mul]
    exact zero_le

omit [SigmaFinite μ] in
theorem rest (r : Fin (q+3)) (hr : r ≠ 0) (hr' : r ≠ k) (hr'' : r ≠ j.succ) (t : ℝ) :
    density P.L (GraphRemainder.triple x y z i j k r).val t ≤ envelopeInput P x y z t := by
  simp only [envelopeInput,Pi.add_apply]
  rcases triple_rest x y z i j hr hr'' hr' with h|h|h|h
  · rw [h]
    exact (GraphRemainder.density_add P.L x.val z.val t).trans (add_le_add le_self_add le_rfl)
  · rw [h]
    exact (GraphRemainder.density_add P.L y.val z.val t).trans (add_le_add le_add_self le_rfl)
  · rw [h]
    exact le_self_add.trans le_self_add
  · rw [h]
    exact le_add_self.trans le_self_add

theorem child (hm : StripMeasure μ) : ∃ G, Child P x y z i j k G := by
  by_cases hk : k = 0
  · subst k
    exact ⟨0,zero_child P x y z i j 0 (r := 0) (by
      rw [GraphRemainder.triple,TameNorm.step_self,TameNorm.remainder_zero,
        TameNorm.remainder_zero,sub_self])⟩
  by_cases hkj : k = j.succ
  · subst k
    exact ⟨0,zero_child P x y z i j j.succ (r := j.succ) (by
      rw [GraphRemainder.triple,TameNorm.step_self,
        GraphRemainder.pivot_mark x y z i j,sub_self])⟩
  let V := GraphRemainder.triple x y z i j k
  let Q := family P V
  have hA (r) : IsGraph μ 1 0 Q.lambda (Q.A r) := space_graph P.scale (V r)
  obtain ⟨D,U,G,h,hG⟩ := jet_exists Q hm le_rfl hA
  have h0 : Q.A 0 = z.val := congrArg Subtype.val (triple_zero x y z i j hk)
  have h1 : Q.A k = (x-y).val := congrArg Subtype.val (triple_third x y z i j hk hkj)
  have h2 : ∀ t, density P.L (Q.A j.succ) t ≤ density P.L z.val t := by
    intro t
    change density P.L (V j.succ).val t ≤ _
    unfold V
    rcases triple_second x y z i j hkj with h|h
    · rw [h]
    · rw [h]
      change ‖(0 : Jet E 1)‖ₑ * _ ≤ _
      rw [← ofReal_norm,norm_zero,ENNReal.ofReal_zero,zero_mul]
      exact zero_le
  have hg := GraphRemainder.measurable_input P x y z
  have hz := measurable_density z.property.1 P.L
  have hr := rest P x y z i j k
  refine ⟨G,hG.integrable,fun t a => (hG.inverse t a).trans
    (GraphLinearJet.form_eq P V t a).symm,?_,?_⟩
  · exact energy_bound P Q hm rfl rfl rfl hA h hG hk (Fin.succ_ne_zero j) hkj
      (measurable_tau P z.val z.property.1) (measurable_sigma (x-y).val (x-y).property.1)
      hz hg (fun t => by rw [h0]) (fun t => by rw [h1])
      (fun t => (GraphRemainder.density_eq P.scale (Q.A j.succ) t).symm.trans_le (h2 t))
      rfl (fun r hr0 hr1 hr2 t =>
        (GraphRemainder.density_eq P.scale (Q.A r) t).symm.trans_le (hr r hr0 hr1 hr2 t))
  · exact full_bound Q hm hA h hG hk (Fin.succ_ne_zero j) hkj
      hz (measurable_density (x-y).property.1 P.L) hz hg
      (fun t => by rw [h0]; exact le_rfl) (fun t => by rw [h1]; exact le_rfl) h2 hr

end Inputs
section Assemble

open GraphLinear GraphDerivative VerticalJet AnalyticGraph StarProduct
open GraphLinearJet (space)
open GraphRemainder (envelopeInput kernelCost residualTerm)
open KernelSeries (density)
variable {ρ : ℝ} {E : Set ℝ} [CompactSpace E] (P : Data E) (x y z : space μ P.L E)
    {F : ∀ q : ℕ, terms q (Jet E 1)}

theorem inverse_block (h : ∀ q i j k, Child P x y z i j k (F q i j k))
    (q : ℕ) (t : ℝ) (a : E) :
    component E 1 0 (synth μ (block (F q)) t) a =
      residualTerm P x z 0 (q+1) t a - residualTerm P y z 0 (q+1) t a := by
  have hj (i j) : Integrable (fun t => ∑ r, F q i j r t) μ :=
    integrable_finsetSum univ fun r _ => (h q i j r).integ
  have hi (i) : Integrable (fun t => ∑ j, ∑ r, F q i j r t) μ :=
    integrable_finsetSum univ fun j _ => hj i j
  unfold block
  rw [GraphRemainder.synth_sum (fun i t => ∑ j, ∑ r, F q i j r t) hi,
    GraphRemainder.third_form P x y z q t a]
  simp_rw [fun i => GraphRemainder.synth_sum (fun j t => ∑ r, F q i j r t) (hj i) t,
    fun i j => GraphRemainder.synth_sum (F q i j) (fun r => (h q i j r).integ) t,
    map_sum,sum_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun r _ => (h q i j r).inverse t a

theorem inverse_series (hρ : 0 ≤ ρ)
    (h : ∀ q i j k, Child P x y z i j k (F q i j k))
    (ha : Absolute μ (joint 1 ρ P.L) (fun q => block (F q))) (t : ℝ) (a : E) :
    HasSum (fun q => residualTerm P x z 0 q t a - residualTerm P y z 0 q t a)
      (component E 1 0 (synth μ (series F) t) a) := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.sum_range_one,GraphRemainder.cancel_head,sub_zero]
  simp_rw [← inverse_block P x y z h]
  exact ((KernelSeries.synth_hasSum ha hρ t).map (component E 1 0)
    (component E 1 0).continuous).map (ContinuousMap.evalCLM ℂ a)
    (ContinuousMap.evalCLM ℂ a).continuous

theorem horizontal_total (hm : StripMeasure μ)
    (h : ∀ q i j k, Child P x y z i j k (F q i j k)) :
    ∀ᵐ k ∂μ, (∑' q, ‖block (F q) k‖ₑ * (1+horizontal P.L k)) ≤ kernelCost P * cost 2 *
      sandwich μ (graphInput P x y z) (envelope μ (envelopeInput P x y z)) (density P.L z.val) k :=
  collected hm (ContinuousLinearMap.id ℝ (Jet E 1)) (fun k => 1+horizontal P.L k)
    (d := 2) (F := F) (fun q i j r => (h q i j r).full)

theorem total_absolute (hm : StripMeasure μ) (hρ : 0 ≤ ρ)
    (h : ∀ q i j k, Child P x y z i j k (F q i j k))
    (hg : bracket μ ρ (envelopeInput P x y z) ≤ 1/32) :
    Absolute μ (joint 1 ρ P.L) (fun q => block (F q)) := by
  have ht := hg.trans_lt (show (1:ℝ≥0∞) / 32 < ⊤ by finiteness)
  have hz : bracket μ ρ (density P.L z.val) < ⊤ :=
    (bracket_mono (show density P.L z.val ≤ᵐ[μ] envelopeInput P x y z from
      Eventually.of_forall fun t => by
        simp only [envelopeInput,Pi.add_apply]
        exact le_add_self) ρ).trans_lt ht
  have hd : bracket μ ρ (density P.L (x-y).val) < ⊤ :=
    (bracket_mono (show density P.L (x-y).val ≤ᵐ[μ] envelopeInput P x y z from
      Eventually.of_forall fun t => by
        simp only [envelopeInput,Pi.add_apply]
        exact (GraphRemainder.delta_le P x y t).trans le_self_add) ρ).trans_lt ht
  have hs := (bracket_star (conv hm) hρ _ _).trans_lt (ENNReal.mul_lt_top hd hz)
  exact absolute hm hρ hg hs hz (ENNReal.mul_lt_top
    (KernelSeries.factor_finite P.α P.c (GraphRemainder.profile P)) (cost_lt 2))
    (fun q i j r => (h q i j r).integ) (horizontal_total P x y z hm h)

/-- The two outputs of Proposition 3.11(d), on the very same jet. -/
structure Estimates (G : ℝ → Jet E 1) : Prop where
  energy : ∀ᵐ k ∂μ, tau P G k ≤ energyConstant P * cost 0 *
    sandwich μ (energyInput P x y z) (envelope μ (envelopeInput P x y z)) (tau P z.val) k
  graph : ∀ᵐ k ∂μ, density P.L G k ≤ kernelCost P * cost 2 *
    sandwich μ (graphInput P x y z) (density P.L z.val) (envelope μ (envelopeInput P x y z)) k

theorem flip (hm : StripMeasure μ) (a b c : ℝ → ℝ≥0∞) :
    sandwich μ a b c =ᵐ[μ] sandwich μ a c b := by
  apply (withDensity_eq_iff_of_sigmaFinite (measurable_sandwich _ _ _ _).aemeasurable
    (measurable_sandwich _ _ _ _).aemeasurable).mp
  rw [sandwich_spec (conv hm),sandwich_spec (conv hm),
    Measure.conv_assoc,Measure.conv_assoc, Measure.conv_comm (μ.withDensity b)]

theorem estimates (hm : StripMeasure μ) (hρ : 0 ≤ ρ)
    (h : ∀ q i j r, Child P x y z i j r (F q i j r))
    (ha : Absolute μ (joint 1 ρ P.L) (fun q => block (F q))) :
    Estimates P x y z (series F) := by
  have hs := (ha.ae_summable (one_le_joint 1 hρ P.L)).mono fun _ hk => hk.of_norm
  let B := (component E 1 0).restrictScalars ℝ
  let J := ContinuousLinearMap.id ℝ (Jet E 1)
  let V := (GraphLinear.energy P).comp B
  constructor
  · have hv (a : Jet E 1) : ‖V a‖ₑ = ENNReal.ofReal
        (ModeContinuity.weighted (phi P) (component E 1 0 a)) :=
      energy_eNorm P _
    have hb := collected hm V (fun _ => 1) (F := F) (K := energyConstant P) (d := 0)
      (σ := energyInput P x y z) (g := envelopeInput P x y z) (z := tau P z.val)
      (fun q i j r => by simpa only [hv,pow_zero,mul_one] using! (h q i j r).energy)
    simpa only [hv,mul_one] using! evaluated V (fun _ => 1) hs hb
  · have hb := evaluated J (fun k => 1+horizontal P.L k) hs (horizontal_total P x y z hm h)
    filter_upwards [hb,flip hm (graphInput P x y z) (envelope μ (envelopeInput P x y z))
      (density P.L z.val)] with k hk he
    rw [← he]
    exact hk

/-- A representation of the difference with the original indexing,
including cancellation of its quadratic term. -/
theorem nl_N2d (hm : StripMeasure μ) (hρ : 0 ≤ ρ)
    (hs : AnalyticGraph.mass μ 1 ρ P.L x.val + AnalyticGraph.mass μ 1 ρ P.L y.val +
      AnalyticGraph.mass μ 1 ρ P.L z.val ≤ 1/32) :
    ∃ G : ℝ → Jet E 1, IsGraph μ 1 ρ P.L G ∧
      (∀ t (a : E), HasSum (fun q => residualTerm P x z 0 q t a - residualTerm P y z 0 q t a)
        (component E 1 0 (synth μ G t) a)) ∧ Estimates P x y z G := by
  choose F hF using fun (q : ℕ) (i : Fin (q+3)) (j : Fin (q+2)) (k : Fin (q+3)) =>
    child P x y z i j k hm
  have hg := TameNorm.small_sum x.property.1.aestronglyMeasurable
    y.property.1.aestronglyMeasurable z.property.1.aestronglyMeasurable hs
  have ha := total_absolute P x y z hm hρ hF hg
  exact ⟨series F,KernelSeries.sum_graph ha hρ,inverse_series P x y z hρ hF ha,
    estimates P x y z hm hρ hF ha⟩

end Assemble
section Binomial

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    {n : ℕ}

/-- Canonical positions for the r perturbation factors. -/
def first (x z : X) (r : ℕ) (j : Fin n) := if j.val < r then z else x

theorem regroup (D : MultilinearMap (RingHom.id ℝ) (fun _ : Fin n => X) Y)
    (hs : ∀ v (e : Equiv.Perm (Fin n)), D (v ∘ e) = D v)
    (x z : X) (s : Finset (Fin n)) :
    D (s.piecewise (fun _ => z) (fun _ => x)) = D (first x z s.card) := by
  have hn : s.card ≤ n := by simpa using s.card_le_univ
  let B : {i : Fin n // i.val < s.card} ≃ Fin s.card :=
    ⟨fun i => ⟨i.1.val,i.property⟩,fun j => ⟨⟨j.val,j.isLt.trans_le hn⟩,j.isLt⟩,
      fun _ => rfl,fun _ => rfl⟩
  have he : Fintype.card {i // i ∈ s} = Fintype.card {i : Fin n // i.val < s.card} := by
    rw [Fintype.card_congr B,Fintype.card_fin]
    exact Fintype.card_coe s
  have hc : Fintype.card {i // i ∉ s} = Fintype.card {i : Fin n // ¬ i.val < s.card} := by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,he]
  let e := Fintype.equivOfCardEq he
  let f := Fintype.equivOfCardEq hc
  let p := Equiv.subtypeCongr e f
  rw [← hs (first x z s.card) p]
  congr 1
  funext i
  by_cases hi : i ∈ s
  · have hp : p i = (e ⟨i,hi⟩).val := by
      simp only [p,Equiv.subtypeCongr,Equiv.trans_apply,Equiv.sumCompl_symm_apply_of_pos hi]
      rfl
    simp only [Function.comp_apply,first,hp,ite_eq_left (e ⟨i,hi⟩).property,
      s.piecewise_eq_of_mem _ _ hi]
  · have hp : p i = (f ⟨i,hi⟩).val := by
      simp only [p,Equiv.subtypeCongr,Equiv.trans_apply,Equiv.sumCompl_symm_apply_of_neg hi]
      rfl
    simp only [Function.comp_apply,first,hp,ite_eq_right (f ⟨i,hi⟩).property,
      s.piecewise_eq_of_notMem _ _ hi]

theorem binomial (D : MultilinearMap (RingHom.id ℝ) (fun _ : Fin n => X) Y)
    (hs : ∀ v (e : Equiv.Perm (Fin n)), D (v ∘ e) = D v) (x z : X) :
    D (fun _ => x+z) = ∑ r ∈ range (n+1), n.choose r • D (first x z r) := by
  have hv : (fun _ : Fin n => x+z) = (fun _ => z) + (fun _ => x) :=
    funext fun _ => add_comm x z
  rw [hv,D.map_add_univ,← Finset.powerset_univ]
  simp_rw [regroup D hs]
  simpa only [card_univ,Fintype.card_fin] using Finset.sum_powerset_apply_card
    (x := (univ : Finset (Fin n))) (fun r => D (first x z r))

/-- The degree of the represented residual is exactly the binomial sum
starting at two in (nl:NN). -/
theorem nl_NN {E : Set ℝ} [CompactSpace E] (P : GraphLinear.Data E)
    (x z : GraphLinearJet.space μ P.L E) (q : ℕ) (t : ℝ) (a : E) :
    GraphRemainder.residualTerm P x z 0 q t a =
      ∑ r ∈ range (q+1), (q+2).choose (r+2) •
        GraphLinearJet.form P μ q t a (first x z (r+2)) := by
  let D := GraphLinearJet.form P μ q t a
  have h₀ : first (n := q+2) x z 0 = (fun _ => x) := by funext i; simp [first]
  have h₁ : first (n := q+2) x z 1 = TameNorm.initial x z := by
    funext i
    by_cases h : i = 0
    · simp [h,first,TameNorm.initial]
    · have hn : ¬ i.val < 1 := fun hl => h (Fin.ext (Nat.lt_one_iff.mp hl))
      simp [first,hn,TameNorm.initial,h]
  have he := binomial D (fun w e => GraphLinearJet.form_symmetric P w t a e) x z
  rw [sum_range_succ',sum_range_succ'] at he
  simp only [h₀,h₁,Nat.zero_add,Nat.choose_zero_right,Nat.choose_one_right,one_smul,D] at he
  unfold GraphRemainder.residualTerm
  dsimp only
  rw [he,add_zero,sub_zero,add_sub_cancel_right,add_sub_cancel_right]

end Binomial

section Differences


variable {ρ : ℝ} {E : Set ℝ} [CompactSpace E] (P : GraphLinear.Data E)
    (x u v : GraphLinearJet.space μ P.L E)

/-- The telescoped series agrees term by term with the original
difference of binomial remainders, for arbitrary u and v. -/
theorem difference (q : ℕ) (t : ℝ) (a : E) :
    GraphRemainder.residualTerm P x u v q t a =
    GraphRemainder.residualTerm P x u 0 q t a - GraphRemainder.residualTerm P x v 0 q t a := by
  unfold GraphRemainder.residualTerm
  simp only [TameNorm.initial,sub_zero,add_zero]
  rw [MultilinearMap.map_update_sub,smul_sub]
  abel

def binomialTerm (q : ℕ) (t : ℝ) (a : E) :=
  ∑ r ∈ range (q+1), (q+2).choose (r+2) • GraphLinearJet.form P μ q t a (first x u (r+2))

/-- Parts (a)–(c) on the original binomial series (nl:NN). -/
theorem original (hm : StripMeasure μ) (hρ : 0 ≤ ρ)
    (hs : AnalyticGraph.mass μ 1 ρ P.L x.val + AnalyticGraph.mass μ 1 ρ P.L u.val +
      AnalyticGraph.mass μ 1 ρ P.L v.val ≤ 1/32) :
    ∃ G : ℝ → VerticalJet.Jet E 1, AnalyticGraph.IsGraph μ 1 ρ P.L G ∧
      (∀ t (a : E), HasSum (fun q => binomialTerm P x u q t a - binomialTerm P x v q t a)
        (VerticalJet.component E 1 0 (StarProduct.synth μ G t) a)) ∧
      GraphRemainder.Estimates P x u v G := by
  obtain ⟨G,hG,h,hb⟩ := GraphRemainder.nl_N2 P x u v hm hρ hs
  refine ⟨G,hG,fun t a => ?_,hb⟩
  have ht := h t a
  simp_rw [difference P x u v,nl_NN] at ht
  exact ht

end Differences

section Uniqueness

open VerticalJet StarProduct GraphLinearJet
variable {E : Set ℝ} [CompactSpace E] {m : ℕ} {ρ : ℝ} {F G : ℝ → Jet E m}

omit [SigmaFinite μ] in
/-- On the two intervals the zeroth coordinate determines the entire
jet. This also gives uniqueness of the Fourier representative. -/
theorem jet_unique (hm : StripMeasure μ) (hp : LocalPieces E) (hu : UniqueDiffOn ℝ E)
    (hf : Integrable F μ) (hg : Integrable G μ)
    (h : ∀ t (y : E), component E m 0 (synth μ F t) y = component E m 0 (synth μ G t) y) :
    F =ᵐ[μ] G := by
  apply hm.injective hf hg
  funext t
  apply VerticalJet.ext E m
  intro i
  have h0 := ContinuousMap.ext (h t)
  have hr := Nat.le_of_lt_succ i.isLt
  ext y
  have h₁ := ModeIntegral.component_derivative hp hu (synth μ F t) hr y.property
  have h₂ := ModeIntegral.component_derivative hp hu (synth μ G t) hr y.property
  rw [h0] at h₁
  have he := h₁.symm.trans h₂
  rw [Compactness.rep_of_mem _ y.property, Compactness.rep_of_mem _ y.property,
    component_val] at he
  exact he

omit [SigmaFinite μ] in
theorem synth_sub (hf : Integrable F μ) (hg : Integrable G μ) (t : ℝ) :
    synth μ (F-G) t = synth μ F t - synth μ G t := by
  unfold synth
  simp only [Pi.sub_apply,smul_sub]
  exact integral_sub (Push.integrable_phase (S := fun k => k) hf measurable_id t)
    (Push.integrable_phase (S := fun k => k) hg measurable_id t)

open GraphLinear (Data)
open GraphRemainder (residualTerm)
variable (P : Data E) (x z : GraphLinearJet.space μ P.L E)

/-- A representative of the binomial series with its graph norm. -/
structure Represents (ρ : ℝ) (H : ℝ → Jet E 1) : Prop where
  graph : AnalyticGraph.IsGraph μ 1 ρ P.L H
  inverse : ∀ t (a : E), HasSum (fun q => residualTerm P x z 0 q t a)
    (component E 1 0 (synth μ H t) a)

theorem residual_exists (hm : StripMeasure μ) (hρ : 0 ≤ ρ)
    (hs : AnalyticGraph.mass μ 1 ρ P.L x.val + AnalyticGraph.mass μ 1 ρ P.L z.val ≤ 1/32) :
    ∃ H, Represents P x z ρ H := by
  have h₀ : AnalyticGraph.mass μ 1 ρ P.L (0 : GraphLinearJet.space μ P.L E).val = 0 := by
    change (∫⁻ k, ‖(0 : Jet E 1)‖ₑ * joint 1 ρ P.L k ∂μ) = 0
    have he : ‖(0 : Jet E 1)‖ₑ = 0 := by rw [← ofReal_norm,norm_zero,ENNReal.ofReal_zero]
    simp only [he,zero_mul,lintegral_zero]
  obtain ⟨H,hH,h,_⟩ := GraphRemainder.nl_N2 P x z 0 hm hρ (by rwa [h₀,add_zero])
  exact ⟨H,hH,h⟩

omit [SigmaFinite μ] in
theorem sub_identify (hm : StripMeasure μ) (hρ : 0 ≤ ρ)
    {F G H : ℝ → Jet E 1} {f g : ℕ → ℝ → E → ℂ}
    (hF : AnalyticGraph.IsGraph μ 1 ρ P.L F)
    (hG : AnalyticGraph.IsGraph μ 1 ρ P.L G)
    (hH : AnalyticGraph.IsGraph μ 1 ρ P.L H)
    (hf : ∀ t (a : E), HasSum (fun q => f q t a) (component E 1 0 (synth μ F t) a))
    (hg : ∀ t (a : E), HasSum (fun q => g q t a) (component E 1 0 (synth μ G t) a))
    (hh : ∀ t (a : E), HasSum (fun q => f q t a - g q t a)
      (component E 1 0 (synth μ H t) a)) :
    H =ᵐ[μ] F-G := by
  let Q := GraphLinearJet.family P (fun _ : Fin (0+2) => (0 : GraphLinearJet.space μ P.L E))
  refine jet_unique hm Q.pieces Q.unique (hH.integrable hρ)
    ((hF.integrable hρ).sub (hG.integrable hρ)) (fun t a => ?_)
  rw [synth_sub (hF.integrable hρ) (hG.integrable hρ),map_sub]
  exact (hh t a).unique ((hf t a).sub (hg t a))

/-- The two outputs are the actual difference for any representatives
of the nonlinear series, including at every atom. -/
theorem background_sub (y : GraphLinearJet.space μ P.L E) (hm : StripMeasure μ) (hρ : 0 ≤ ρ)
    (hs : AnalyticGraph.mass μ 1 ρ P.L x.val + AnalyticGraph.mass μ 1 ρ P.L y.val +
      AnalyticGraph.mass μ 1 ρ P.L z.val ≤ 1/32)
    {F G : ℝ → Jet E 1} (hf : Represents P x z ρ F) (hg : Represents P y z ρ G) :
    Estimates P x y z (F-G) := by
  obtain ⟨H,hH,h,he⟩ := nl_N2d P x y z hm hρ hs
  have ha := sub_identify P hm hρ (f := residualTerm P x z 0) (g := residualTerm P y z 0)
    hf.graph hg.graph hH hf.inverse hg.inverse h
  constructor
  · filter_upwards [ha,he.energy] with k h hk
    unfold GraphLinear.tau at hk ⊢
    rwa [← h]
  · filter_upwards [ha,he.graph] with k h hk
    unfold KernelSeries.density at hk ⊢
    rwa [← h]

theorem perturbation_sub (v : GraphLinearJet.space μ P.L E) (hm : StripMeasure μ) (hρ : 0 ≤ ρ)
    (hs : AnalyticGraph.mass μ 1 ρ P.L x.val + AnalyticGraph.mass μ 1 ρ P.L z.val +
      AnalyticGraph.mass μ 1 ρ P.L v.val ≤ 1/32)
    {F G : ℝ → Jet E 1} (hf : Represents P x z ρ F) (hg : Represents P x v ρ G) :
    GraphRemainder.Estimates P x z v (F-G) := by
  obtain ⟨H,hH,h,he⟩ := GraphRemainder.nl_N2 P x z v hm hρ hs
  simp_rw [difference P x z v] at h
  have ha := sub_identify P hm hρ (f := residualTerm P x z 0) (g := residualTerm P x v 0)
    hf.graph hg.graph hH hf.inverse hg.inverse h
  constructor
  · filter_upwards [ha,he.sup] with k h hk
    unfold GraphLinear.sigma at hk ⊢
    rwa [← h]
  · filter_upwards [ha,he.energy] with k h hk
    unfold GraphLinear.tau at hk ⊢
    rwa [← h]
  · filter_upwards [ha,he.vertical] with k h hk
    rwa [← h]
  · filter_upwards [ha,he.full] with k h hk
    unfold KernelSeries.density at hk ⊢
    rwa [← h]

end Uniqueness
end Gsqg.BackgroundRemainder

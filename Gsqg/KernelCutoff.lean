module

public import Gsqg.KernelSeries
public import Gsqg.GraphLinear

@[expose] public section

/-!
# Fourier coefficients of a cutoff difference

For (nl:N5)(c,d) take the difference before pushing forward by
frequency addition. Its two seminorm estimates use no derivatives of
the input profiles on the right-hand sides. The inverse transform
identifies this pushforward with the difference of the original
representatives, including on every atom.
-/

noncomputable section

open MeasureTheory Set Filter Function
open scoped ENNReal Topology
open Gsqg.Multilinear hiding joint
open Gsqg.CauchyKernel Gsqg.ModeContinuity Gsqg.KernelFubini
open Gsqg.VerticalJet (Jet component)
open Gsqg.GraphFrequency (StripMeasure synth_phase)
open Gsqg.StarProduct (synth)

namespace Gsqg.KernelCutoff
open KernelFrequency

variable {n : ℕ} {s : Finset (Fin n)} {m : Fin n → ℕ} {E Jp Jm : Set ℝ} [CompactSpace E]
    (A : ∀ i, ℝ → Jet E (m i)) (a : Fin n → ℕ)
    {l α c Q d : ℝ} {μ : Measure ℝ} {ρ χ : ℝ → ℝ} {q : ℝ → ℂ}

/-- The horizontal tail integral at the actual cutoff scale. -/
def tail (α d : ℝ) := 12 * 2^(α+1) / (α+1) * d^(-1-α)

def cost (A : ∀ i, ℝ → Jet E (m i)) (a : Fin n → ℕ) (φ : ℝ → ℝ)
    (i j : Fin n) (k : ℝ) :=
  if j = i then weighted φ (amplitude A a j k) else ‖amplitude A a j k‖

/-- The estimates have a common frequency coefficient. The weighted
slot i is arbitrary, with no relation to the two initially free slots. -/
structure Bounds (μ : Measure ℝ) (α c Q d : ℝ) (q : ℝ → ℂ)
    (G : ℝ → C(E,ℂ)) : Prop where
  sup : ∀ᵐ k ∂μ, ENNReal.ofReal ‖G k‖ ≤
    ENNReal.ofReal (c * 8^n * Q * tail α d) *
      Push.star μ (fun i t => ENNReal.ofReal ‖amplitude A a i t‖) k
  energy : ∀ {φ : ℝ → ℝ} {P B : ℝ}, ProfileWeight φ q E P B → ∀ i,
    ∀ᵐ k ∂μ, ENNReal.ofReal (weighted φ (G k)) ≤
      ENNReal.ofReal (c * 8^n * B * P * tail α d) *
        Push.star μ (fun j t => ENNReal.ofReal (cost A a φ i j t)) k

theorem cost_eq (k : Fin n → ℝ) (i : Fin n) (φ : ℝ → ℝ) :
    (∏ j, cost A a φ i j (k j)) =
      weighted φ (amplitude A a i (k i)) *
        ∏ j ∈ Finset.univ.erase i, ‖amplitude A a j (k j)‖ := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  · simp [cost]
  · apply Finset.prod_congr rfl
    intro j hj
    rw [cost,ite_eq_right (Finset.mem_erase.mp hj).1]

theorem cost_nonneg (φ : ℝ → ℝ) (i j : Fin n) (k : ℝ) :
    0 ≤ cost A a φ i j k := by
  unfold cost
  split
  · exact Real.sqrt_nonneg _
  · exact norm_nonneg _

section Transport

variable [SigmaFinite μ] {F G D : ℝ → C(E,ℂ)}
  (geom : Geometry E Jp Jm) (ha : ∀ i ∈ s, a i < m i) (hl : 0 ≤ l)
  {M N : C(Params s E Jp Jm, C(E,ℂ))}

/-- The inverse transform of the chosen representative is the
pushforward of the actual multilinear integrand. -/
theorem transport (hm : StripMeasure μ) (hM : ModeBounds α c Q χ q M)
    {R : ℝ} (hF : Estimates A a μ s l α c R χ q F)
    (hi : Integrable (fun k => M (params A a geom ha hl k)) (frequencies (Fin n) μ))
    (x : ℝ) :
    synth μ F x = ∫ k, phase ((∑ i, k i)*x) • M (params A a geom ha hl k)
      ∂frequencies (Fin n) μ := by
  obtain ⟨B,hB⟩ := output hm.frequency hi
  rw [synth_phase, hB.phase]
  apply ContinuousMap.ext
  intro y
  rw [hF.inverse,hB.phase_apply]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  change _ = phase _ * M _ y
  rw [hM.value]
  rfl

omit [SigmaFinite μ] in
theorem weighted_sub {Y X : Type*} [MeasurableSpace Y] [NormedAddCommGroup X] [NormedSpace ℂ X]
    {ν : Measure Y} {F G : Y → X} (hF : Integrable F ν) (hG : Integrable G ν)
    {u : Y → ℂ} (hu : Measurable u) (hb : ∀ k, ‖u k‖ ≤ 1) :
    (∫ k, u k • (F k - G k) ∂ν) = (∫ k, u k • F k ∂ν) - ∫ k, u k • G k ∂ν := by
  have hi : Integrable (fun k => u k • F k) ν :=
    hF.bdd_smul 1 hu.aestronglyMeasurable (ae_of_all _ hb)
  have hj : Integrable (fun k => u k • G k) ν :=
    hG.bdd_smul 1 hu.aestronglyMeasurable (ae_of_all _ hb)
  simp_rw [smul_sub]
  exact integral_sub hi hj

theorem identify {η : ℝ → ℝ} (hm : StripMeasure μ)
    (hM : ModeBounds α c Q χ q M) (hN : ModeBounds α c Q η q N)
    {R T : ℝ} (hF : Estimates A a μ s l α c R χ q F)
    (hG : Estimates A a μ s l α c T η q G)
    (hi : Integrable (fun k => M (params A a geom ha hl k)) (frequencies (Fin n) μ))
    (hj : Integrable (fun k => N (params A a geom ha hl k)) (frequencies (Fin n) μ))
    (hD : Output μ (fun k => M (params A a geom ha hl k) - N (params A a geom ha hl k)) D) :
    (fun k => F k - G k) =ᵐ[μ] D := by
  apply hm.injective (hF.integrable.sub hG.integrable) hD.result
  funext x
  have h := weighted_sub hF.integrable hG.integrable (u := fun k => phase (k*x))
    (by unfold phase; fun_prop) (fun _ => (norm_phase _).le)
  have h' := weighted_sub hi hj (u := fun k => phase ((∑ i, k i)*x))
    (by unfold phase; fun_prop) (fun _ => (norm_phase _).le)
  rw [synth_phase, synth_phase]
  simp only [Pi.sub_apply]
  rw [h, ← hD.phase, h', ← synth_phase, ← synth_phase,
    transport A a geom ha hl hm hM hF hi, transport A a geom ha hl hm hN hG hj]

omit [SigmaFinite μ] in
theorem integrable_mode (hM : ModeBounds α c Q χ q M)
    (hA : ∀ i, StronglyMeasurable (A i))
    (hi : Integrable (fun k => ∏ i, weight s l (size A a s) i (k i))
      (frequencies (Fin n) μ)) :
    Integrable (fun k => M (params A a geom ha hl k)) (frequencies (Fin n) μ) := by
  have hm := mode_stronglyMeasurable A a geom ha hA (fun _ => hl) measurable_const
    (k := id) (fun i => measurable_pi_apply i) M
  exact (hi.const_mul _).mono' hm.aestronglyMeasurable (ae_of_all _ (tuple_sup A a geom ha hl hM))

include geom ha hl in
/-- The error before pushforward has only C⁰ factors in every slot.
F and G may be any representatives satisfying the frequency identities. -/
theorem difference [Nonempty E] (hm : StripMeasure μ)
    (hn : s.card + 2 = Fintype.card (Fin n))
    (hA : ∀ i, StronglyMeasurable (A i))
    (hf : ∀ i ∉ s, Integrable (fun k => ‖component E (m i) (a i) (A i k)‖) μ)
    (hw : ∀ i ∈ s, Integrable (fun k => (1+l*|k|) *
      (‖component E (m i) (a i) (A i k)‖ + ‖component E (m i) (a i+1) (A i k)‖)) μ)
    (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hd : 8 ≤ d) (hr : Measurable ρ) (hrb : ∀ t, ρ t ∈ Icc (0:ℝ) 1)
    (hrc : ∀ t, |t| ≤ 1/2 → ρ t = 1)
    (hq : Continuous q) (hqb : ∀ t, ‖q t‖ ≤ Q) (hs : ∀ t ∉ E, q t = 0)
    {R T : ℝ} (hF : Estimates A a μ s l α c R (fun r => ρ (r/d)) q F)
    (hG : Estimates A a μ s l α c T (fun _ => 1) q G) :
    Bounds A a μ α c Q d q (fun k => F k - G k) := by
  obtain ⟨hχ,hχb,_⟩ := Schur.cutoff_bounds hd hr hrb hrc
  obtain ⟨M,hM⟩ := mode_bounds geom.union geom.plus geom.minus geom.separation hn
    h₀ h₁ hc hχ hχb hq hqb hs
  obtain ⟨N,hN⟩ := mode_bounds (χ := fun _ => 1) geom.union geom.plus geom.minus geom.separation hn
    h₀ h₁ hc measurable_const (by simp) hq hqb hs
  let y := Classical.choice (inferInstance : Nonempty E)
  have hin := inputs A a geom hn ha hl hA hf hw y y.2
  have hprod : Integrable (fun k => ∏ i, weight s l (size A a s) i (k i))
      (frequencies (Fin n) μ) := Integrable.fintype_prod (weight_integrable hin.free hin.weighted)
  have hi := integrable_mode A a geom ha hl hM hA hprod
  have hj := integrable_mode A a geom ha hl hN hA hprod
  have hdiff : Integrable (fun k => M (params A a geom ha hl k) - N (params A a geom ha hl k))
      (frequencies (Fin n) μ) := hi.sub hj
  obtain ⟨D,hD⟩ := output hm.frequency hdiff
  have he := identify A a geom ha hl hm hM hN hF hG hi hj hD
  constructor
  · have hu : ∀ k, ‖M (params A a geom ha hl k) - N (params A a geom ha hl k)‖ ≤
        (c * 8^n * Q * tail α d) * ∏ i, ‖amplitude A a i (k i)‖ := by
      intro k
      let p := params A a geom ha hl k
      refine (sup_difference geom.union geom.plus geom.minus geom.separation hn
        h₀ h₁ hc hd hr hrb hrc hq hqb hs p (hM.value p) (hN.value p)).trans_eq ?_
      rw [Fintype.card_fin, mul_right_comm]
      rfl
    have hb := hD.star hm.frequency (normSeminorm ℝ _) continuous_norm
      (w := fun i t => ‖amplitude A a i t‖) (fun _ _ => norm_nonneg _) hu
    filter_upwards [he,hb] with k hk hk'
    rw [hk]
    exact hk'
  · intro φ P B hφ i
    obtain ⟨p,hp,hp'⟩ := energy_seminorm hφ
    have hu : ∀ k, p (M (params A a geom ha hl k) - N (params A a geom ha hl k)) ≤
        (c * 8^n * B * P * tail α d) * ∏ j, cost A a φ i j (k j) := by
      intro k
      let u := params A a geom ha hl k
      rw [hp', cost_eq]
      refine (weighted_difference geom.union geom.plus geom.minus geom.separation hn
        h₀ h₁ hc hd hr hrb hrc hq hφ u i (hM.value u) (hN.value u)).trans_eq ?_
      rw [Fintype.card_fin, mul_right_comm _ _ (12 * 2^(α+1) / (α+1) * d^(-1-α)),
        mul_assoc (c * 8^n * B * P * _), mul_comm (∏ j ∈ Finset.univ.erase i, ‖u.profiles j‖)]
      rfl
    have hb := hD.star hm.frequency p hp (cost_nonneg A a φ i) hu
    filter_upwards [he,hb] with k hk hk'
    rw [hk, ← hp']
    exact hk'

end Transport

section Series

open AnalyticGraph ModeIntegral VerticalJet KernelSeries
open GraphTame (profileSize)

variable {ε L : ℝ} {g f : ℝ → Jet (domain ε) 1}
    {F G : ℕ → ℝ → Jet (domain ε) 1}
    (H : Kernel ε α c L χ q)

theorem joint_sum (hL : 0 ≤ L) (k : Fin n → ℝ) :
    Wiener.joint 1 0 L (∑ i, k i) ≤ ∏ i, Wiener.joint 1 0 L (k i) := by
  suffices ∀ s : Finset (Fin n), Wiener.joint 1 0 L (∑ i ∈ s, k i) ≤
      ∏ i ∈ s, Wiener.joint 1 0 L (k i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [Wiener.joint, Wiener.analytic, Wiener.horizontal]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (Wiener.joint_add _ le_rfl hL _ _).trans (mul_le_mul_right ih _)

variable [SigmaFinite μ]

theorem diagonal_weight (hm : StripMeasure μ) (hg : StronglyMeasurable g)
    (hL : 0 ≤ L) (n : ℕ) :
    Push.star μ (fun _ : Fin n => fun t => ENNReal.ofReal ‖component (domain ε) 1 0 (g t)‖) *
        Wiener.joint 1 0 L ≤ᵐ[μ]
      Push.star μ (fun _ : Fin n => density L g) := by
  have h := (component (domain ε) 1 0).continuous.comp_stronglyMeasurable hg
  refine hm.frequency.weighted_star (fun _ => h.norm.measurable.ennreal_ofReal)
    (Wiener.measurable_joint ..) (ae_of_all _ fun k => ?_)
  refine (mul_le_mul_right (joint_sum hL k) _).trans ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun i _ => ?_
  simp only [density, Wiener.joint, Wiener.analytic, zero_mul, Real.exp_zero, ENNReal.ofReal_one,
    one_mul, pow_one, ofReal_norm]
  apply mul_le_mul_left
  simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal
    (norm_component_le (domain ε) 1 0 (g (k i)))

include H in
theorem diagonal_bounds (hm : StripMeasure μ)
    (hg : StronglyMeasurable g) (he : f =ᵐ[μ] g) (hf : IsGraph μ 1 0 L g)
    (hF : Series μ 0 L α c χ q f F) (j : ℕ) {s : Finset (Fin (j+2))} (hs : s.card = j) :
    ∃ D, Estimates (m := fun _ => 1) (fun _ => g) (fun _ => 0) μ s L α c (profileSize q 0) χ q D ∧
      (fun t => component (domain ε) 1 0 (F j t)) =ᵐ[μ] D := by
  let P := H.family hg j
  have hfit : GraphFrequency.Fits P μ 0 s := by
    refine ⟨by simp [hs],fun _ _ => Nat.zero_lt_one,fun _ _ =>
      ((GraphInputs.graph_component hf 0).integrable le_rfl).norm,fun _ _ =>
      GraphInputs.weighted_component hf le_rfl H.scale 0⟩
  have hb : ∀ t, ‖iteratedDeriv ((0 : Option (Fin (j+2)) → ℕ) none) P.q t‖ ≤
      profileSize q 0 := by
    simpa only [P, Kernel.family, Pi.zero_apply, iteratedDeriv_zero] using H.profile_bound
  obtain ⟨D,hD⟩ := GraphFrequency.bounds_exist P hm (by simp) hfit hb
  have hD' := GraphFrequency.of_bounds P hD
  have hi := hF.summable.term (one_le_joint _ le_rfl _) j
  have ha : (fun t => component (domain ε) 1 0 (F j t)) =ᵐ[μ] D := by
    apply hm.injective ((component (domain ε) 1 0).integrable_comp hi) hD'.integrable
    funext x
    ext y
    rw [StarProduct.synth_map _ hi,hD'.inverse]
    exact (hF.inverse j x y).trans (family_form H hg he j x y).symm
  refine ⟨D,?_,ha⟩
  simpa only [GraphFrequency.Bounds, P, Kernel.family, Pi.zero_apply, iteratedDeriv_zero] using hD

/-- The part of the cutoff discrepancy of order j+2. -/
def term (F G : ℕ → ℝ → Jet (domain ε) 1) (j : ℕ) (k : ℝ) :=
  component (domain ε) 1 0 (F j k) - component (domain ε) 1 0 (G j k)

variable {p : ℝ → ℝ}

def profileBound (p : ℝ → ℝ) := profileSize (fun t => (p t : ℂ)) 0

theorem diagonal_term (hm : StripMeasure μ)
    (hp : KernelProfile.Signed ε p) (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hL : 0 ≤ L) (hd : 8 ≤ d) (hr : Measurable ρ) (hrb : ∀ t, ρ t ∈ Icc (0:ℝ) 1)
    (hrc : ∀ t, |t| ≤ 1/2 → ρ t = 1)
    (hg : StronglyMeasurable g) (he : f =ᵐ[μ] g) (hf : IsGraph μ 1 0 L g)
    (hF : Series μ 0 L α c (fun r => ρ (r/d)) (fun t => (p t : ℂ)) f F)
    (hG : Series μ 0 L α c (fun _ => 1) (fun t => (p t : ℂ)) f G)
    (j : ℕ) :
    ∀ᵐ k ∂μ, density L (term F G j) k ≤
      ENNReal.ofReal (c * profileBound p * tail α d) * 8^(j+2) *
        Push.star μ (fun _ : Fin (j+2) => density L g) k := by
  obtain ⟨hχ,hχb,_⟩ := Schur.cutoff_bounds hd hr hrb hrc
  have H := of_signed hp h₀ h₁ hc hL hχ hχb
  have H' := of_signed (χ := fun _ => 1) hp h₀ h₁ hc hL measurable_const (by simp)
  have hgeom := geometry_intervals hp.small.1 hp.small.2
    (show ModeLeibniz.plus ε = _ from rfl) (show ModeLeibniz.minus ε = _ from rfl)
    (show domain ε = ModeLeibniz.profile ε from union_comm _ _)
  have : Nonempty (domain ε) := ⟨⟨1,Or.inr ⟨by linarith [hp.small.1],by linarith [hp.small.1]⟩⟩⟩
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq
    (by simp : j ≤ (Finset.univ : Finset (Fin (j+2))).card)
  obtain ⟨U,hU,heU⟩ := diagonal_bounds H hm hg he hf hF j hs
  obtain ⟨V,hV,heV⟩ := diagonal_bounds H' hm hg he hf hG j hs
  have hB := difference (m := fun _ : Fin (j+2) => 1) (fun _ => g) (fun _ => 0)
    hgeom (fun _ _ => Nat.zero_lt_one) hL hm (s := s) (by simp [hs]) (fun _ => hg)
    (fun _ _ => ((GraphInputs.graph_component hf 0).integrable le_rfl).norm)
    (fun _ _ => GraphInputs.weighted_component hf le_rfl hL 0)
    h₀ h₁ hc hd hr hrb hrc H.regular.continuous H.profile_bound H.support hU hV
  have hC : ENNReal.ofReal (c * 8^(j+2) * profileBound p * tail α d) =
      ENNReal.ofReal (c * profileBound p * tail α d) * 8^(j+2) := by
    rw [show c * 8^(j+2) * profileBound p * tail α d =
      (c * profileBound p * tail α d) * 8^(j+2) by ring, ENNReal.ofReal_mul' (by positivity),
      ENNReal.ofReal_pow (by positivity)]
    norm_num
  filter_upwards [heU,heV,hB.sup,diagonal_weight hm hg hL (j+2)] with k hu hv hb hw
  rw [density, term]
  rw [hu,hv,← ofReal_norm,← hC]
  refine (mul_le_mul_left hb _).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_right
  simpa only [Pi.mul_apply, Wiener.joint, Wiener.analytic, zero_mul, Real.exp_zero, ENNReal.ofReal_one,
    one_mul, pow_one, amplitude] using hw

/-- Geometric summation, including the boundary of the small ball. -/
theorem geometric {a : ℝ≥0∞} (ha : a ≤ ENNReal.ofReal (1/32)) (K : ℝ≥0∞) :
    (∑' j : ℕ, K * 8^(j+2) * a^(j+2)) ≤ K * 128 * a^2 := by
  have hsmall : 8 * a ≤ 2⁻¹ := by
    refine (mul_le_mul_right ha 8).trans ?_
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv]
  calc
    _ ≤ ∑' j : ℕ, (K * 8^2 * a^2) * (2⁻¹)^j := by
      refine tsum_le_tsum fun j => ?_
      refine le_trans ?_ (mul_le_mul_right (pow_le_pow_left₀ zero_le hsmall j) _)
      rw [pow_add,pow_add,mul_pow]
      exact le_of_eq (by ring)
    _ = _ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
      ring


def nonlinear (F G : ℕ → ℝ → Jet (domain ε) 1) (k : ℝ) :=
  component (domain ε) 1 0 ((∑' j, F j k) - ∑' j, G j k)

omit [SigmaFinite μ] in
theorem sum_bound (hF : Wiener.Absolute μ (Wiener.joint 1 0 L) F)
    (hG : Wiener.Absolute μ (Wiener.joint 1 0 L) G) :
    mass μ 1 0 L (nonlinear F G) ≤ ∑' j, mass μ 1 0 L (term F G j) := by
  let T := component (domain ε) 1 0
  have ht : ∀ j, AEStronglyMeasurable (term F G j) μ := fun j =>
    (T.continuous.comp_aestronglyMeasurable (hF.1 j)).sub
      (T.continuous.comp_aestronglyMeasurable (hG.1 j))
  unfold mass
  rw [← lintegral_tsum (f := fun j k => ‖term F G j k‖ₑ * Wiener.joint 1 0 L k)
    (fun j => (ht j).eNorm.fun_mul (Wiener.measurable_joint ..).aemeasurable)]
  refine lintegral_mono_ae ?_
  filter_upwards [hF.ae_summable (one_le_joint _ le_rfl _),
    hG.ae_summable (one_le_joint _ le_rfl _)] with k hf hg
  have he : nonlinear F G k = ∑' j, term F G j k := by
    change T _ = _
    rw [← hf.of_norm.tsum_sub hg.of_norm, T.map_tsum (hf.of_norm.sub hg.of_norm)]
    exact tsum_congr fun j => T.map_sub _ _
  rw [he,ENNReal.tsum_mul_right]
  exact mul_le_mul_left eNorm_tsum_le_tsum_eNorm _

theorem term_bound (hm : StripMeasure μ) (hg : StronglyMeasurable g) (j : ℕ)
    {K : ℝ≥0∞} (hK : K < ⊤) (hb : ∀ᵐ k ∂μ, density L (term F G j) k ≤
      K * 8^(j+2) * Push.star μ (fun _ : Fin (j+2) => density L g) k) :
    mass μ 1 0 L (term F G j) ≤ K * 8^(j+2) * (mass μ 1 0 L g)^(j+2) := by
  rw [mass_eq,← bracket_density hg.aestronglyMeasurable]
  refine le_trans ?_ (mul_le_mul_right
    (bracket_product hm.frequency le_rfl (measurable_density hg L) (j+2)) _)
  have hstar : Measurable (Push.star μ (fun _ : Fin (j+2) => density L g)) :=
    Measure.measurable_rnDeriv _ _
  rw [Wiener.bracket_eq hstar,← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_mono_ae ?_
  filter_upwards [hb] with k hk
  rw [← mul_assoc]
  exact mul_le_mul_left hk _

/-- Nonlinear part of (nl:N5)(d). In fact the difference is controlled
at the faster tail rate d^(-1-α) and with a quadratic factor. The
coefficients are those of any two series in Proposition 3.9. -/
theorem nl_N5_d_nonlinear (hm : StripMeasure μ)
    (hp : KernelProfile.Signed ε p) (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hL : 0 ≤ L) (hd : 8 ≤ d) (hr : Measurable ρ) (hrb : ∀ t, ρ t ∈ Icc (0:ℝ) 1)
    (hrc : ∀ t, |t| ≤ 1/2 → ρ t = 1)
    (hf : IsGraph μ 1 0 L f) (hsmall : mass μ 1 0 L f ≤ ENNReal.ofReal (1/32))
    (hF : Series μ 0 L α c (fun r => ρ (r/d)) (fun t => (p t : ℂ)) f F)
    (hG : Series μ 0 L α c (fun _ => 1) (fun t => (p t : ℂ)) f G) :
    let C := ENNReal.ofReal (c * profileBound p * tail α d) * 128 * (mass μ 1 0 L f)^2
    mass μ 1 0 L (nonlinear F G) ≤ C ∧ mass μ 0 0 L (dX L (nonlinear F G)) ≤ C := by
  intro C
  let g := hf.measurable.mk f
  have he : f =ᵐ[μ] g := hf.measurable.ae_eq_mk
  have hg : StronglyMeasurable g := hf.measurable.stronglyMeasurable_mk
  have hm' : mass μ 1 0 L g = mass μ 1 0 L f := by
    unfold mass
    apply lintegral_congr_ae
    filter_upwards [he] with t ht using by rw [ht]
  have hb : mass μ 1 0 L (nonlinear F G) ≤ C := by
    refine (sum_bound hF.summable hG.summable).trans
      (le_trans (tsum_le_tsum fun j => ?_) (geometric hsmall _))
    rw [← hm']
    exact term_bound hm hg j ENNReal.ofReal_lt_top
      (diagonal_term hm hp h₀ h₁ hc hL hd hr hrb hrc hg he
        (GraphInputs.graph_congr hf he) hF hG j)
  have hA : AEStronglyMeasurable (nonlinear F G) μ :=
    (component (domain ε) 1 0).continuous.comp_aestronglyMeasurable
      ((hF.graph le_rfl).measurable.sub (hG.graph le_rfl).measurable)
  refine ⟨hb,?_⟩
  rw [mass_succ (a := 0) hA hL] at hb
  exact le_trans (le_add_left le_rfl) hb

end Series


section Coupling

open AnalyticGraph (IsGraph)
open GraphLinear GraphCoupling
open Wiener (sandwich starPow envelope)
variable {r : ℕ} (P : GraphLinear.Data E)
    (Z : ℝ → Jet E 1) (z : ℝ → Jet E r)

def fullData : GraphLinear.Data E :=
  { P with χ := fun _ => 1, cutoff := measurable_const, bounded := by simp }

def supCost (d : ℝ) := ENNReal.ofReal (P.c * P.signed.supNorm E 0 * tail P.α d)
def energyCost (d : ℝ) :=
  ENNReal.ofReal (P.c * P.signed.constant * P.signed.rootNorm E * tail P.α d)

theorem cost_factor (x : ℝ) (j : ℕ) :
    ENNReal.ofReal (x * 8^(j+2)) = ENNReal.ofReal x * 8^(j+2) := by
  rw [ENNReal.ofReal_mul' (by positivity), ENNReal.ofReal_pow (by positivity)]
  norm_num

theorem coupling_slots (j : ℕ) :
    (fun i t => ENNReal.ofReal ‖amplitude (slots Z z j) 0 i t‖) =
      pair j (sigma z) (sigma Z) (sigma Z) ∧
    (fun i t => ENNReal.ofReal (cost (slots Z z j) 0 (phi P) 0 i t)) =
      pair j (tau P z) (sigma Z) (sigma Z) := by
  constructor
  · funext i t
    rw [ofReal_norm]
    cases i using Fin.cases with
    | zero => simp only [pair,↓reduceIte]; rfl
    | succ i => simp only [pair,Fin.succ_ne_zero,↓reduceIte,ite_self]; rfl
  · funext i t
    cases i using Fin.cases with
    | zero => simp only [pair,cost,↓reduceIte]; rfl
    | succ i => simp only [pair,cost,Fin.succ_ne_zero,↓reduceIte,ite_self,ofReal_norm]; rfl

variable [SigmaFinite μ] {F G : ℕ → ℝ → C(E,ℂ)}

theorem coupling_single (hm : StripMeasure μ)
    (hd : 8 ≤ d) (hr : Measurable ρ) (hrb : ∀ t, ρ t ∈ Icc (0:ℝ) 1)
    (hrc : ∀ t, |t| ≤ 1/2 → ρ t = 1) (hP : P.χ = fun t => ρ (t/d))
    (hZ : StronglyMeasurable Z) (hz : StronglyMeasurable z)
    (hb : IsGraph μ 1 0 P.L Z) (hi : Integrable z μ) (j : ℕ)
    (hF : Bound P Z z μ j (F j)) (hG : Bound (fullData P) Z z μ j (G j)) :
    ∀ᵐ k ∂μ,
      ‖F j k - G j k‖ₑ ≤ supCost P d * 8^(j+2) *
        sandwich μ (sigma Z) (starPow μ (sigma Z) j) (sigma z) k ∧
      ‖energy P (F j k - G j k)‖ₑ ≤ energyCost P d * 8^(j+2) *
        sandwich μ (sigma Z) (starPow μ (sigma Z) j) (tau P z) k := by
  let geom : Geometry E (ModeLeibniz.plus P.ε) (ModeLeibniz.minus P.ε) :=
    geometry_intervals P.signed.small.1 P.signed.small.2 rfl rfl P.shape
  have : Nonempty E := by
    refine ⟨⟨1,?_⟩⟩
    rw [P.shape]
    exact Or.inl ⟨by linarith [P.signed.small.1],by linarith [P.signed.small.1]⟩
  have ha : ∀ i ∈ remaining (1 : Fin (j+2)), (0:ℕ) < orders r j i := by
    intro i h
    cases i using Fin.cases with
    | zero => exact ((remaining_iff.mp h).2 rfl).elim
    | succ => exact Nat.zero_lt_one
  have hc := (ModeContinuity.two_free (show (0 : Fin (j+2)) ≠ 1 by simp)).2.2
  have hf : ∀ i ∉ remaining (1 : Fin (j+2)),
      Integrable (fun k => ‖component E (orders r j i) 0 (slots Z z j i k)‖) μ := by
    intro i _
    cases i using Fin.cases with
    | zero => exact ((component E r 0).integrable_comp hi).norm
    | succ => exact ((component E 1 0).integrable_comp (hb.integrable le_rfl)).norm
  have hw : ∀ i ∈ remaining (1 : Fin (j+2)), Integrable (fun k => (1+P.L*|k|) *
      (‖component E (orders r j i) 0 (slots Z z j i k)‖ +
        ‖component E (orders r j i) 1 (slots Z z j i k)‖)) μ := by
    intro i h
    cases i using Fin.cases with
    | zero => exact ((remaining_iff.mp h).2 rfl).elim
    | succ => exact GraphInputs.weighted_component hb le_rfl P.scale 0
  unfold GraphLinear.Bound at hF
  rw [hP] at hF
  have H := difference (slots Z z j) 0 geom ha P.scale hm hc (slots_measurable Z z hZ hz j)
    hf hw P.small P.upper P.positive hd hr hrb hrc (P.signed.regular_multiplier 0)
    (P.signed.sup_le P.shape 0) (fun y hy => P.signed.supported_multiplier 0 y (P.shape ▸ hy))
    hF hG
  have hσ := measurable_sigma Z hZ
  have hs := H.sup
  have he := H.energy (P.signed.profile_weight P.shape (Nat.zero_le 1)) 0
  rw [(coupling_slots P Z z j).1] at hs
  change ∀ᵐ k ∂μ, ENNReal.ofReal (weighted (phi P) (F j k - G j k)) ≤
    ENNReal.ofReal (P.c * 8^(j+2) * P.signed.constant * P.signed.rootNorm E * tail P.α d) *
      Push.star μ (fun i t => ENNReal.ofReal (cost (slots Z z j) 0 (phi P) 0 i t)) k at he
  rw [(coupling_slots P Z z j).2] at he
  filter_upwards [hs,he,star_pair hm (measurable_sigma z hz) hσ hσ j,
      star_pair hm (measurable_tau P z hz) hσ hσ j] with k hs' he' h₁ h₂
  rw [← ofReal_norm,energy_eNorm,← h₁,← h₂,supCost,energyCost,← cost_factor,← cost_factor]
  exact ⟨hs'.trans_eq (by congr 2; ring),he'.trans_eq (by congr 2; ring)⟩

/-- First estimate of (nl:N5)(c) for both seminorms, summed at the
level of the actual coupling coefficients. -/
theorem nl_N5_c_coupling (hm : StripMeasure μ)
    (hd : 8 ≤ d) (hr : Measurable ρ) (hrb : ∀ t, ρ t ∈ Icc (0:ℝ) 1)
    (hrc : ∀ t, |t| ≤ 1/2 → ρ t = 1) (hP : P.χ = fun t => ρ (t/d))
    (hZ : StronglyMeasurable Z) (hz : StronglyMeasurable z)
    (hsmall : AnalyticGraph.mass μ 1 0 P.L Z ≤ 1/32) (hi : Integrable z μ)
    (hF : ∀ j, Bound P Z z μ j (F j)) (hG : ∀ j, Bound (fullData P) Z z μ j (G j)) :
    ∀ᵐ k ∂μ,
      let D := (∑' j, linear F j k) - ∑' j, linear G j k
      ‖D‖ₑ ≤ supCost P d * GraphLinear.factor *
        sandwich μ (sigma Z) (envelope μ (sigma Z)) (sigma z) k ∧
      ENNReal.ofReal (weighted (phi P) D) ≤ energyCost P d * GraphLinear.factor *
        sandwich μ (sigma Z) (envelope μ (sigma Z)) (tau P z) k := by
  have hb : IsGraph μ 1 0 P.L Z :=
    ⟨hZ.aestronglyMeasurable,hsmall.trans_lt (by norm_num)⟩
  have hs := coupling_single P Z z hm hd hr hrb hrc hP hZ hz hb hi (F := F) (G := G)
  have hA := GraphLinear.absolute P Z z hm le_rfl hZ hz hsmall hi hF
  have hB := GraphLinear.absolute (fullData P) Z z hm le_rfl hZ hz hsmall hi hG
  have hu := hA.ae_summable (Wiener.analytic_ge_one le_rfl)
  have hv := hB.ae_summable (Wiener.analytic_ge_one le_rfl)
  let D := fun j k => linear F j k - linear G j k
  have hD : ∀ᵐ k ∂μ, Summable (fun j => D j k) := by
    filter_upwards [hu,hv] with k h₁ h₂ using h₁.of_norm.sub h₂.of_norm
  have hE := GraphLinear.sum_bounds (F := D) (K := supCost P d) (B := sigma Z)
    (g := sigma Z) (u := sigma z) hm hD (fun j =>
      (hs j (hF j) (hG j)).mono fun k hk => by
        rw [show D j k = ((j:ℝ)+2) • (F j k-G j k) from (smul_sub _ _ _).symm]
        exact GraphLinear.multiplicity hk.1)
  have hW := GraphLinear.sum_bounds (F := fun j k => energy P (D j k))
    (K := energyCost P d) (B := sigma Z) (g := sigma Z) (u := tau P z) hm
    (hD.mono fun _ hk => hk.mapL (energy P)) (fun j =>
      (hs j (hF j) (hG j)).mono fun k hk => by
        rw [show D j k = ((j:ℝ)+2) • (F j k-G j k) from (smul_sub _ _ _).symm,map_smul]
        exact GraphLinear.multiplicity hk.2)
  filter_upwards [hu,hv,hD,hE.all,hW.all] with k h₁ h₂ hd' he hw
  rw [← (energy P).map_tsum hd',energy_eNorm] at hw
  have hsum : (∑' j, D j k) = (∑' j, linear F j k) - ∑' j, linear G j k :=
    h₁.of_norm.tsum_sub h₂.of_norm
  rw [hsum] at he hw
  exact ⟨he,hw⟩

end Coupling

end Gsqg.KernelCutoff

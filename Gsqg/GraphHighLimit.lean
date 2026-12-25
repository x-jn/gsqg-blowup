module

public import Gsqg.GraphResidualHigh
public import Gsqg.GraphRemainder

@[expose] public section

/-!
# Differentiating the sums of §3.13

The kth derivative estimates in GraphTameHigh and GraphResidualHigh are
initially estimates of sums of individual derivatives. To identify the
derivative of the sum itself, use absolute summability at the two
endpoints of the vertical jet and interpolation on the fixed support.
In particular the proof works for unweighted perturbations and at m = 1.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal
namespace Gsqg.GraphHighLimit

open GraphTameHigh VerticalJet ModeIntegral GraphFrequency AnalyticGraph
open StarProduct (synth)
open Compactness (rep rep_of_mem)
open Wiener (Absolute analytic analytic_ge_one bracket sandwich starPow envelope)

variable {μ : Measure ℝ} {m : ℕ} {E : Set ℝ} [CompactSpace E]

section Interpolation

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

omit [CompleteSpace X] in
theorem synth_summable {F : ℕ → ℝ → X} (h : Absolute μ (analytic 0) F) (t : ℝ) :
    Summable (fun r => ‖synth μ (F r) t‖) := by
  apply tsum_eNorm_ne_top_iff_summable_norm.mp
  refine (lt_of_le_of_lt (tsum_le_tsum fun r => ?_) (h.unweighted (analytic_ge_one le_rfl))).ne
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun k => ?_)
  apply le_of_eq
  rw [eNorm_eq_iff_norm_eq,norm_smul,Complex.norm_exp_ofReal_mul_I,one_mul]

theorem synth_sum {F : ℕ → ℝ → X} (h : Absolute μ (analytic 0) F) (t : ℝ) :
    HasSum (fun r => synth μ (F r) t) (synth μ (fun k => ∑' r, F r k) t) := by
  rw [h.synthesis (analytic_ge_one le_rfl)]
  exact (synth_summable h t).of_norm.hasSum

/-- All intermediate components are summable in sup norm. There is no
assumption on a mixed derivative or on the horizontal moment. -/
theorem jet_summable {U : ℕ → Jet E m} {ε : ℝ} (hE : E = ModeLeibniz.profile ε)
    (he : 0 < ε)
    (h₀ : Summable (fun r => ‖component E m 0 (U r)‖))
    (hm : Summable (fun r => ‖component E m m (U r)‖)) :
    Summable (fun r => ‖U r‖) := by
  obtain ⟨C,_,hC⟩ := interpolation hE he m
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun r => hC (U r)) ((h₀.add hm).mul_left C)

theorem endpoints {F G : ℕ → ℝ → C(E,ℂ)}
    (P : Profile E m) (hp : LocalPieces E) (hu : UniqueDiffOn ℝ E)
    (hF : Absolute μ (analytic 0) F) (hG : Absolute μ (analytic 0) G)
    (t : ℝ) {f : ℕ → ℝ → ℂ} (hf : ∀ r, ContDiffOn ℝ m (f r) E)
    (h₀ : ∀ r (y : E), synth μ (F r) t y = f r y)
    (hm : ∀ r (y : E), synth μ (G r) t y = iteratedDerivWithin m (f r) E y) :
    ContDiffOn ℝ m (fun y => ∑' r, f r y) E ∧
      ∀ y : E, synth μ (fun k => ∑' r, F r k) t y = ∑' r, f r y ∧
        synth μ (fun k => ∑' r, G r k) t y =
          iteratedDerivWithin m (fun z => ∑' r, f r z) E y := by
  let U := fun r => pack hu (hf r)
  have e₀ : (fun r => component E m 0 (U r)) = fun r => synth μ (F r) t := by
    funext r
    ext y
    unfold U
    rw [h₀,pack_apply hu (hf r) (Nat.zero_le m),iteratedDerivWithin_zero]
  have em : (fun r => component E m m (U r)) = fun r => synth μ (G r) t := by
    funext r
    ext y
    unfold U
    rw [hm,pack_apply hu (hf r) le_rfl]
  have ef (r : ℕ) : component E m 0 (U r) = synth μ (F r) t := congrFun e₀ r
  have eg (r : ℕ) : component E m m (U r) = synth μ (G r) t := congrFun em r
  have hi : Summable (fun r => ‖U r‖) :=
    jet_summable P.shape P.small
      (by simp only [ef]; exact synth_summable hF t)
      (by simp only [eg]; exact synth_summable hG t)
  let V := ∑' r, U r
  have e₁ : component E m 0 V = synth μ (fun k => ∑' r, F r k) t := by
    unfold V
    rw [(component E m 0).map_tsum hi.of_norm]
    simp only [ef]
    exact (synth_sum hF t).tsum_eq
  have e₂ : component E m m V = synth μ (fun k => ∑' r, G r k) t := by
    unfold V
    rw [(component E m m).map_tsum hi.of_norm]
    simp only [eg]
    exact (synth_sum hG t).tsum_eq
  have es (y : E) : synth μ (fun k => ∑' r, F r k) t y = ∑' r, f r y := by
    rw [hF.synthesis (analytic_ge_one le_rfl)]
    exact ((ContinuousMap.evalCLM ℂ y).map_tsum (synth_summable hF t).of_norm).trans
      (tsum_congr fun r => h₀ r y)
  have he : EqOn (fun y => ∑' r, f r y) (rep (component E m 0 V)) E := by
    intro y hy
    rw [rep_of_mem _ hy,e₁]
    exact (es ⟨y,hy⟩).symm
  refine ⟨(contDiff_component hp hu V).congr (fun _ hy => he hy),fun y => ⟨es y,?_⟩⟩
  rw [iteratedDerivWithin_congr he y.property,component_derivative hp hu V le_rfl y.property,
    rep_of_mem _ y.property,e₂]

end Interpolation

section Zeroth

open ModeCount GraphCoupling GraphInputs GraphSlots
variable [SigmaFinite μ] {r : ℕ} {σ z g : ℝ → ℝ≥0∞}

/-- Zeroth-order summands with two fixed free slots. No horizontal
weight is needed on either of those slots. -/
theorem zero_density (P : Family (Fin (r+2)) E m) (hm : StripMeasure μ)
    (hA : ∀ i, IsGraph μ 0 0 P.lambda (P.A i))
    (hW : ∀ i, i ≠ 0 → i ≠ 1 → IsGraph μ 1 0 P.lambda (P.A i))
    (hz : Measurable z) (hσ : Measurable σ) (hg : Measurable g)
    (h₀ : ∀ k, single 0 (P.A 0) k ≤ z k) (h₁ : ∀ k, single 0 (P.A 1) k ≤ σ k)
    (hr : ∀ i, i ≠ 0 → i ≠ 1 → ∀ k, weight P.lambda 1 (P.A i) k ≤ g k) :
    ∃ F : ℝ → C(E,ℂ), Integrable F μ ∧ (∀ t (y : E), synth μ F t y = P.form μ 0 t y) ∧
      ∀ᵐ k ∂μ, ‖F k‖ₑ ≤ GraphTame.base P.α P.c (GraphTame.profileSize P.q) 0 *
        8^(r+2) * sandwich μ σ (starPow μ g r) z k := by
  let s := remaining (1 : Fin (r+2))
  have hs : Selected m (0 : Index (Fin (r+2))) none s := by
    refine ⟨(ModeContinuity.two_free (by simp : (0 : Fin (r+2)) ≠ 1)).2.2,?_⟩
    intro i _
    simp
  have hf : Fits P μ 0 s := by
    refine ⟨hs.1,hs.positive P.order,fun i _ =>
      ((graph_component (hA i) _).integrable le_rfl).norm,fun i hi => ?_⟩
    exact weighted_component (hW i (remaining_iff.mp hi).2 (remaining_iff.mp hi).1)
      le_rfl P.scale _
  obtain ⟨F,hF⟩ := bounds_exist P hm (a := 0) (by simp) hf
    (GraphTame.profile_bound P 0 (Nat.zero_le _))
  let f := fun i t => ENNReal.ofReal (factor P.A P.lambda 0 none s i t)
  have h₀' (k) : f 0 k ≤ z k := by
    have h : (0 : Fin (r+2)) ∉ s := fun he => (remaining_iff.mp he).2 rfl
    unfold f
    rw [factor_free P.A P.lambda _ h (by simp),value,ofReal_norm]
    exact h₀ k
  have h₁' (k) : f 1 k ≤ σ k := by
    have h : (1 : Fin (r+2)) ∉ s := fun he => (remaining_iff.mp he).1 rfl
    unfold f
    rw [factor_free P.A P.lambda _ h (by simp),value,ofReal_norm]
    exact h₁ k
  have h' (i) (hi : i ≠ 0) (hi' : i ≠ 1) (k) : f i k ≤ g k := by
    refine le_trans ?_ (hr i hi hi' k)
    exact ENNReal.ofReal_le_ofReal (factor_bound P.A P.lambda P.scale hs
      (i := i) (r := 1) (by unfold need; split <;> simp) k)
  refine ⟨F,hF.integrable,(of_bounds P hF).inverse,?_⟩
  filter_upwards [hF.sup,sandwich_bound hm hz hσ hg (by simp : (1:Fin (r+2)) ≠ 0)
    h₀' h₁' h'] with k hk hk'
  rw [← ofReal_norm,← GraphTame.constant_eq P (GraphTame.profileSize P.q) 0]
  exact hk.trans (mul_le_mul_right hk' _)

variable (P : Profile E m) {x u : ℝ → Jet E m}

theorem linear_zero (hm : StripMeasure μ) (hx : StronglyMeasurable x)
    (hu : StronglyMeasurable u) (hX : IsGraph μ 1 0 P.L x)
    (hU : IsGraph μ 0 0 P.L u) (hs : cut μ 0 P.L 1 x ≤ 1/32) :
    ∃ F : ℕ → ℝ → C(E,ℂ), Absolute μ (analytic 0) (scaled F) ∧
      (∀ r t (y : E), synth μ (F r) t y = (P.linear hx hu r).form μ 0 t y) := by
  have h (r : ℕ) : LinearData (P.linear hx hu r) μ x u :=
    ⟨by simp [Profile.linear,Profile.family],fun i hi => by simp [Profile.linear,Profile.family,hi],
      hX,hU⟩
  have hA (r i) : IsGraph μ 0 0 (P.linear hx hu r).lambda ((P.linear hx hu r).A i) := by
    by_cases hi : i = 0
    · rw [hi,(h r).direction]
      exact hU
    · rw [(h r).background i hi]
      exact hX.mono (by omega) le_rfl
  choose F hF hi hb using fun r => zero_density (P.linear hx hu r) hm (hA r)
    (fun i hi _ => by rw [(h r).background i hi]; exact hX)
    (measurable_single hu 0) (measurable_single hx 0) (weight_measurable hx P.L 1)
    (fun k => by rw [(h r).direction]) (fun k => by rw [(h r).background 1 (by simp)])
    (fun i hi _ k => by rw [(h r).background i hi]; exact le_rfl)
  refine ⟨F,?_,hi⟩
  exact (Wiener.coupling_absolute (conv hm) (GraphCoupling.zero hm) le_rfl hs
    (lt_top_iff_ne_top.mpr (single_finite hx (hX.integrable le_rfl) 0))
    (lt_top_iff_ne_top.mpr (single_finite hu (hU.integrable le_rfl) 0))
    1 (K := GraphTame.base P.α P.c (GraphTame.profileSize P.w) 0) ENNReal.ofReal_lt_top
    (F := scaled F) (fun r => ((hF r).smul ((r:ℝ)+2)).aestronglyMeasurable)
    (fun r => by
      filter_upwards [hb r] with k hk
      rw [scaled_eNorm,ENNReal.rpow_one]
      refine (mul_le_mul_right hk _).trans_eq ?_
      simp only [Profile.linear,Profile.family]
      ac_rfl)).1

end Zeroth

section Linear

variable [SigmaFinite μ] (P : Profile E m) {x u : ℝ → Jet E m}

def T (hx : StronglyMeasurable x) (hu : StronglyMeasurable u)
    (μ : Measure ℝ) [SigmaFinite μ] (t y : ℝ) :=
  ∑' r : ℕ, ((r:ℝ)+2) • (P.linear hx hu r).form μ 0 t y

omit [SigmaFinite μ] in
theorem synth_scaled (F : ℕ → ℝ → C(E,ℂ)) (r : ℕ) (t : ℝ) (y : E) :
    synth μ (scaled F r) t y = ((r:ℝ)+2) • synth μ (F r) t y := by
  unfold synth scaled
  simp_rw [smul_comm _ ((r:ℝ)+2),integral_smul]
  rfl

/-- Proposition 3.13(a) for the m-th derivative of the sum, including
the unweighted direction. All lower derivatives are continuous too. -/
theorem linear (hm : StripMeasure μ) (hx : StronglyMeasurable x)
    (hu : StronglyMeasurable u) (hX : IsGraph μ 1 0 P.L x)
    (hU : IsGraph μ 0 0 P.L u) (hs : cut μ 0 P.L 1 x ≤ 1/32) :
    ∃ G : ℝ → C(E,ℂ), Integrable G μ ∧
      (∀ t, ContDiffOn ℝ m (T P hx hu μ t) E ∧
        ∀ y : E, synth μ G t y = iteratedDerivWithin m (T P hx hu μ t) E y) ∧
      ∀ᵐ k ∂μ, ‖G k‖ₑ ≤
        P.leading 1 * sandwich μ (single 0 x) (envelope μ (weight P.L 1 x)) (single m u) k +
        Wiener.star μ (p μ P.lower m (weight P.L m x) (weight P.L 1 x)) (plain (m-1) u) k := by
  obtain ⟨F,hF,hi⟩ := linear_zero P hm hx hu hX hU hs
  obtain ⟨G,hG,hg,hb⟩ := nl_N3a P hm hx hu hX hU hs
  refine ⟨_,hG.integrable (analytic_ge_one le_rfl),?_,hb⟩
  intro t
  let f := fun (r : ℕ) y => ((r:ℝ)+2) • (P.linear hx hu r).form μ 0 t y
  have hf (r : ℕ) : ContDiffOn ℝ m (f r) E := by
    have h : LinearData (P.linear hx hu r) μ x u :=
      ⟨by simp [Profile.linear,Profile.family],fun i hi' =>
        by simp [Profile.linear,Profile.family,hi'],hX,hU⟩
    let Q := P.linear hx hu r
    have he := GraphSlots.vertical_exchange Q le_rfl
      (Q.coefficientJet_integrable t (h.domain (by simp)) (fun _ ha => h.domain ha.le))
      (fun _ ha => Q.term_integrable t ha.le (h.domain ha.le))
    exact he.1.const_smul ((r:ℝ)+2)
  have e₀ (r : ℕ) (y : E) : synth μ (scaled F r) t y = f r y := by
    rw [synth_scaled,hi]
  have em (r : ℕ) (y : E) :
      synth μ (scaled G r) t y = iteratedDerivWithin m (f r) E y := by
    unfold f
    rw [synth_scaled,hg,iteratedDerivWithin_fun_const_smul_field]
  have he := endpoints P (P.linear hx hu 0).pieces (P.linear hx hu 0).unique
    hF hG t hf e₀ em
  exact ⟨he.1,fun y => (he.2 y).2⟩

end Linear

section Residual

open GraphResidualHigh
variable [SigmaFinite μ] (P : Profile E m) (x u : space μ P.L E m)

theorem child_zero (hm : StripMeasure μ) {r : ℕ} (i : Fin (r+2)) (j : Fin (r+1)) :
    ∃ F : ℝ → C(E,ℂ), Integrable F μ ∧
      (∀ t (y : E), synth μ F t y = (family P (inputs P x u i j)).form μ 0 t y) ∧
      ∀ᵐ k ∂μ, ‖F k‖ₑ ≤ GraphTame.base P.α P.c (GraphTame.profileSize P.w) 0 *
        8^(r+2) * sandwich μ (single 0 u.val) (starPow μ (small P.L x.val u.val) r)
          (single 0 u.val) k := by
  have hb (l : Fin (r+2)) (h : l = 0 ∨ l = 1) (k) :
      single 0 (A P x u i j l) k ≤ single 0 u.val k := by
    rcases marked P x u i j h with he|he
    · rw [he]
    · simp [he,single]
  exact zero_density (family P (inputs P x u i j)) hm
    (fun l => (full_A P x u i j l).mono (by omega) le_rfl)
    (fun l _ _ => full_A P x u i j l) (measurable_single u.property.1 0)
    (measurable_single u.property.1 0) (small_measurable P.L x.property.1 u.property.1)
    (hb _ (.inl rfl)) (hb _ (.inr rfl))
    (fun l h₀ h₁ => small_le P.scale (ordinary P x u i j h₀ h₁))

theorem residual_zero (hm : StripMeasure μ)
    (hs : cut μ 0 P.L 1 x.val + cut μ 0 P.L 1 u.val ≤ 1/32) :
    ∃ F : ℕ → ℝ → C(E,ℂ), Absolute μ (analytic 0) F ∧
      (∀ r t (y : E), synth μ (F r) t y = residual P x u r t y) := by
  choose F hF hi hb using fun (r : ℕ) (i : Fin (r+2)) (j : Fin (r+1)) =>
    child_zero P x u hm i j
  refine ⟨fun r => block (F r),?_,?_⟩
  · have hu := lt_top_iff_ne_top.mpr (single_finite u.property.1
      (space_graph P.scale u |>.integrable le_rfl) 0)
    refine (Wiener.coupling_absolute (GraphCoupling.conv hm) (GraphCoupling.zero hm) le_rfl
      (smallness P x u hs) hu hu (↑(2:ℕ)) (F := fun r => block (F r))
      (K := GraphTame.base P.α P.c (GraphTame.profileSize P.w) 0) ENNReal.ofReal_lt_top
      (fun r => (block_integrable (hF r)).aestronglyMeasurable) ?_).1
    intro r
    filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (hb r i))] with k hk
    rw [ENNReal.rpow_natCast,← mul_one ‖block (F r) k‖ₑ]
    refine block_bound (F := F r) (k := k) (w := 1) ?_
    intro i j
    rw [mul_one]
    exact (mul_le_mul_right (hk i j) _).trans_eq (by ac_rfl)
  · intro r t y
    rw [block_synth (hF r),expand]
    simp only [sum_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hi r i j t y

theorem residual_smooth (r : ℕ) (t : ℝ) : ContDiffOn ℝ m (residual P x u r t) E := by
  have hc (v : Fin (r+2) → space μ P.L E m) :
      ContDiffOn ℝ m ((family P v).form μ 0 t) E :=
    (GraphSlots.vertical_graph (family P v) le_rfl
      (fun i => GraphSlots.of_full (space_graph P.scale (v i))) t (r := m) le_rfl).1
  unfold GraphResidualHigh.residual
  exact ((hc (fun _ => x+u)).sub (hc (fun _ => x))).sub
    ((hc (TameNorm.initial x u)).const_smul (r+2))

def N (t y : ℝ) := ∑' r, residual P x u r t y

/-- The nonlinear derivative estimate in Proposition 3.13(b) acts on
the genuine sum of the residuals. In particular, the identification
of the derivative survives at m = 1. -/
theorem nonlinear (hm : StripMeasure μ)
    (hs : cut μ 0 P.L 1 x.val + cut μ 0 P.L 1 u.val ≤ 1/32) :
    ∃ G : ℝ → C(E,ℂ), Integrable G μ ∧
      (∀ t, ContDiffOn ℝ m (N P x u t) E ∧
        ∀ y : E, synth μ G t y = iteratedDerivWithin m (N P x u t) E y) ∧
      ∀ᵐ k ∂μ, ‖G k‖ₑ ≤ majorant P x u false k := by
  obtain ⟨F,hF,hi⟩ := residual_zero P x u hm hs
  obtain ⟨G,hG,hg,hb⟩ := nl_N3b P x u hm hs
  refine ⟨_,hG.integrable (analytic_ge_one le_rfl),?_,hb⟩
  intro t
  let Q := family P (q := 0) (fun _ => x)
  have he := endpoints P Q.pieces Q.unique hF hG t (fun r => residual_smooth P x u r t)
    (fun r => hi r t) (fun r => hg r t)
  exact ⟨he.1,fun y => (he.2 y).2⟩

end Residual

section Mixed

variable (P : Profile E m)

theorem graph_sum {f : ℕ → ℝ → ℝ → ℂ} {G : ℕ → ℝ → Jet E m}
    (hG : Absolute μ (Wiener.joint 1 0 P.L) G)
    (hi : ∀ r t (y : E), component E m 0 (synth μ (G r) t) y = f r t y)
    (t : ℝ) (y : E) :
    component E m 0 (synth μ (fun k => ∑' r, G r k) t) y = ∑' r, f r t y := by
  have h := KernelSeries.synth_hasSum hG le_rfl t
  have hc := (h.map (component E m 0) (component E m 0).continuous).map
    (ContinuousMap.evalCLM ℂ y) (ContinuousMap.evalCLM ℂ y).continuous
  exact hc.tsum_eq.symm.trans (tsum_congr fun r => hi r t y)

variable [SigmaFinite μ] {x u : ℝ → Jet E m}

/-- The nonlinear mixed estimate refers to the same inverse Fourier
series as the vertical estimate. -/
theorem nonlinear_graph (x u : GraphResidualHigh.space μ P.L E m)
    (hm : StripMeasure μ) (ho : 2 ≤ m)
    (hs : cut μ 0 P.L 1 x.val + cut μ 0 P.L 1 u.val ≤ 1/32) :
    ∃ G : ℝ → Jet E m, IsGraph μ 1 0 P.L G ∧
      (∀ t (y : E), component E m 0 (synth μ G t) y = N P x u t y) ∧
      ∀ᵐ k ∂μ, KernelSeries.density P.L G k ≤ GraphResidualHigh.majorant P x u true k := by
  obtain ⟨G,hG,hi,hb⟩ := GraphResidualHigh.nl_N3b_graph P x u hm ho hs
  exact ⟨_,KernelSeries.sum_graph hG le_rfl,graph_sum P hG hi,hb⟩

/-- The linear mixed estimate refers to the m-jet of the same T as
the unweighted derivative estimate. -/
theorem linear_graph (hm : StripMeasure μ) (ho : 2 ≤ m) (hx : StronglyMeasurable x)
    (hu : StronglyMeasurable u) (hX : IsGraph μ 1 0 P.L x)
    (hU : IsGraph μ 1 0 P.L u) (hs : cut μ 0 P.L 1 x ≤ 1/32) :
    ∃ G : ℝ → Jet E m, IsGraph μ 1 0 P.L G ∧
      (∀ t (y : E), component E m 0 (synth μ G t) y = T P hx hu μ t y) ∧
      ∀ᵐ k ∂μ, KernelSeries.density P.L G k ≤
        P.top * poly 5 * sandwich μ (weight P.L 1 x) (envelope μ (weight P.L 1 x))
          (weight P.L m u) k +
        Wiener.star μ (p μ P.rest m (weight P.L m x) (weight P.L 1 x)) (weight P.L (m-1) u) k := by
  obtain ⟨G,hG,hi,hb⟩ := nl_N3a_graph P hm ho hx hu hX hU hs
  refine ⟨_,KernelSeries.sum_graph hG le_rfl,?_,hb⟩
  refine graph_sum P (f := fun r t y => ((r:ℝ)+2) • (P.linear hx hu r).form μ 0 t y) hG ?_
  intro r t y
  have he : synth μ (scaled G r) t = ((r:ℝ)+2) • synth μ (G r) t := by
    unfold synth scaled
    simp_rw [smul_comm _ ((r:ℝ)+2),integral_smul]
  rw [he]
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ),map_smul,smul_apply,hi]

end Mixed

section Radius

theorem radius {ρ : ℝ} (hρ : 0 ≤ ρ) (g : ℝ → ℝ≥0∞) :
    bracket μ 0 g ≤ bracket μ ρ g := by
  unfold bracket Wiener.mass
  refine lintegral_mono fun k => ?_
  simpa [Wiener.analytic] using analytic_ge_one hρ k

theorem cut_radius {ρ L : ℝ} (hρ : 0 ≤ ρ) (j : ℕ) (f : ℝ → Jet E m) :
    cut μ 0 L j f ≤ cut μ ρ L j f := radius hρ _

variable [SigmaFinite μ] (P : Profile E m) {ρ : ℝ}

/-- The weighted version of the first assertion in 3.13(a). The
coefficient of the highest derivative only involves the unweighted
background C⁰ density and a constant independent of m. -/
theorem linear_radius (hm : StripMeasure μ) (hρ : 0 ≤ ρ)
    {x u : ℝ → Jet E m}
    (hx : StronglyMeasurable x) (hu : StronglyMeasurable u)
    (hX : IsGraph μ 1 ρ P.L x) (hU : IsGraph μ 0 0 P.L u)
    (hs : cut μ ρ P.L 1 x ≤ 1/32) :
    ∃ G : ℝ → C(E,ℂ), Integrable G μ ∧
      (∀ t, ContDiffOn ℝ m (T P hx hu μ t) E ∧
        ∀ y : E, synth μ G t y = iteratedDerivWithin m (T P hx hu μ t) E y) ∧
      (∀ᵐ k ∂μ, ‖G k‖ₑ ≤
        P.leading 1 * sandwich μ (single 0 x) (envelope μ (weight P.L 1 x)) (single m u) k +
        Wiener.star μ (p μ P.lower m (weight P.L m x) (weight P.L 1 x)) (plain (m-1) u) k) ∧
      bracket μ ρ (fun k => ‖G k‖ₑ) ≤
        2 * P.leading 1 * bracket μ ρ (single 0 x) * bracket μ ρ (single m u) +
        2 * P.lower * m * mass μ 1 ρ P.L x * (1 + mass μ 1 ρ P.L x)^(m-1) *
          bracket μ ρ (plain (m-1) u) := by
  obtain ⟨G,hG,hi,hb⟩ := linear P hm hx hu (hX.mono le_rfl hρ) hU
    ((cut_radius hρ _ _).trans hs)
  refine ⟨G,hG,hi,hb,?_⟩
  exact (tame_norm (g := weight P.L 1 x) hm hρ hs hb).trans (add_le_add le_rfl
    (mul_le_mul_left (p_norm hm hρ P.scale hx hs) _))

/-- The weighted estimate of 3.13(b). No assumption of a finite
highest-order perturbation norm at ρ is needed for the pointwise result. -/
theorem nonlinear_radius (hm : StripMeasure μ) (hρ : 0 ≤ ρ)
    (x u : GraphResidualHigh.space μ P.L E m)
    (hs : cut μ ρ P.L 1 x.val + cut μ ρ P.L 1 u.val ≤ 1/32) :
    ∃ G : ℝ → C(E,ℂ), Integrable G μ ∧
      (∀ t, ContDiffOn ℝ m (N P x u t) E ∧
        ∀ y : E, synth μ G t y = iteratedDerivWithin m (N P x u t) E y) ∧
      (∀ᵐ k ∂μ, ‖G k‖ₑ ≤ GraphResidualHigh.majorant P x u false k) ∧
      bracket μ ρ (fun k => ‖G k‖ₑ) ≤
        2 * (P.top * poly 5) * cut μ ρ P.L 1 u.val * bracket μ ρ (single m u.val) +
        2*P.rest*(m+1)*(1+mass μ 1 ρ P.L x.val + cut μ ρ P.L (max 1 (m-1)) u.val)^m *
          (cut μ ρ P.L (max 1 (m-1)) u.val)^2 := by
  obtain ⟨G,hG,hi,hb⟩ := nonlinear P x u hm
    ((add_le_add (cut_radius hρ _ _) (cut_radius hρ _ _)).trans hs)
  exact ⟨G,hG,hi,hb,GraphResidualHigh.norm_bound P x u hm hρ hs
    (mixed := false) (H := fun k => ‖G k‖ₑ) hb⟩

end Radius

section MixedRadius

variable [SigmaFinite μ] (P : Profile E m) {ρ : ℝ}

/-- The mixed graph norm with analytic radius ρ for the linearized operator. -/
theorem linear_graph_radius (hm : StripMeasure μ) (ho : 2 ≤ m) (hρ : 0 ≤ ρ)
    {x u : ℝ → Jet E m}
    (hx : StronglyMeasurable x) (hu : StronglyMeasurable u)
    (hX : IsGraph μ 1 ρ P.L x) (hU : IsGraph μ 1 0 P.L u)
    (hs : cut μ ρ P.L 1 x ≤ 1/32) :
    ∃ G : ℝ → Jet E m, IsGraph μ 1 0 P.L G ∧
      (∀ t (y : E), component E m 0 (synth μ G t) y = T P hx hu μ t y) ∧
      (∀ᵐ k ∂μ, KernelSeries.density P.L G k ≤
        P.top * poly 5 * sandwich μ (weight P.L 1 x) (envelope μ (weight P.L 1 x))
          (weight P.L m u) k +
        Wiener.star μ (p μ P.rest m (weight P.L m x) (weight P.L 1 x))
          (weight P.L (m-1) u) k) ∧
      mass μ 1 ρ P.L G ≤
        2 * (P.top * poly 5) * cut μ ρ P.L 1 x * mass μ 1 ρ P.L u +
        2 * P.rest * m * mass μ 1 ρ P.L x * (1 + mass μ 1 ρ P.L x)^(m-1) *
          cut μ ρ P.L (m-1) u := by
  obtain ⟨G,hG,hi,hb⟩ := Gsqg.GraphHighLimit.linear_graph P hm ho hx hu
    (hX.mono le_rfl hρ) hU ((cut_radius hρ _ _).trans hs)
  refine ⟨G,hG,hi,hb,?_⟩
  rw [← KernelSeries.bracket_density hG.measurable,← cut_top P.scale hU.measurable]
  exact (tame_norm hm hρ hs hb).trans (add_le_add le_rfl
    (mul_le_mul_left (p_norm hm hρ P.scale hx hs) _))

/-- The mixed graph norm with analytic radius ρ for the nonlinear residual.
Here m ≥ 2 ensures that the last term only involves derivatives through m-1. -/
theorem nonlinear_graph_radius (hm : StripMeasure μ) (ho : 2 ≤ m) (hρ : 0 ≤ ρ)
    (x u : GraphResidualHigh.space μ P.L E m)
    (hs : cut μ ρ P.L 1 x.val + cut μ ρ P.L 1 u.val ≤ 1/32) :
    ∃ G : ℝ → Jet E m, IsGraph μ 1 0 P.L G ∧
      (∀ t (y : E), component E m 0 (synth μ G t) y = N P x u t y) ∧
      (∀ᵐ k ∂μ, KernelSeries.density P.L G k ≤ GraphResidualHigh.majorant P x u true k) ∧
      mass μ 1 ρ P.L G ≤
        2 * (P.top * poly 5) * cut μ ρ P.L 1 u.val * mass μ 1 ρ P.L u.val +
        2*P.rest*(m+1)*(1+mass μ 1 ρ P.L x.val + cut μ ρ P.L (m-1) u.val)^m *
          (cut μ ρ P.L (m-1) u.val)^2 := by
  obtain ⟨G,hG,hi,hb⟩ := nonlinear_graph P x u hm ho
    ((add_le_add (cut_radius hρ _ _) (cut_radius hρ _ _)).trans hs)
  refine ⟨G,hG,hi,hb,?_⟩
  have hk := GraphResidualHigh.norm_bound P x u hm hρ hs (mixed := true)
    (H := KernelSeries.density P.L G) hb
  simp only [GraphResidualHigh.high,↓reduceIte,weight_top P.scale,
    KernelSeries.bracket_density hG.measurable,KernelSeries.bracket_density
    u.property.1.aestronglyMeasurable,max_eq_right (by omega : 1 ≤ m-1)] at hk
  exact hk

end MixedRadius

section Compatibility

/- The higher jet representation has the same degreewise operators as
§§3.10–3.11. Restriction only forgets derivatives above order one. -/

variable (D : GraphLinear.Data E) (ho : 1 ≤ m)

abbrev profile (D : GraphLinear.Data E) (ho : 1 ≤ m) : Profile E m where
  α := D.α
  c := D.c
  ε := D.ε
  L := D.L
  χ := D.χ
  w := fun y => (D.p y : ℂ)
  positive := D.small
  upper := D.upper
  scale := D.scale
  small := D.signed.small.1
  bound := D.signed.small.2
  shape := D.shape
  nonneg := D.positive
  order := ho
  cutoff := D.cutoff
  cutoff_bound := D.bounded
  regular := (Complex.ofRealCLM.contDiff.comp D.signed.regular).of_le (by simp)
  support := by intro t ht; simp [D.signed.supported t (by rwa [← D.shape])]

def restrict (ho : 1 ≤ m) : Jet E m →L[ℂ] Jet E 1 :=
  derivativeCLM E m (j := 0) (n := 1) (by omega)

theorem restrict_value (u : Jet E m) : component E 1 0 (restrict ho u) = component E m 0 u :=
  GraphSlots.component_shift (j := 0) (n := 1) (by omega : 0+1 ≤ m) (Nat.zero_le 1) u

theorem restrict_cut (u : ℝ → Jet E m) {L : ℝ} (hL : 0 ≤ L) :
    KernelSeries.density L (fun k => restrict ho (u k)) = weight L 1 u := by
  rw [← weight_top hL]
  funext k
  simp only [weight, Finset.sum_range_succ, Finset.sum_range_zero, restrict,
    GraphSlots.component_shift (j := 0) (n := 1) (by omega : 0+1 ≤ m) (by omega : 0 ≤ 1),
    GraphSlots.component_shift (j := 0) (n := 1) (by omega : 0+1 ≤ m) (le_refl 1), zero_add]

def project (ho : 1 ≤ m) (x : GraphResidualHigh.space μ D.L E m) :
    GraphLinearJet.space μ D.L E := by
  let B := restrict (E := E) ho
  have hx : Integrable x.val μ := x.property.2.1
  have hd : Integrable (dX D.L x.val) μ := x.property.2.2
  have hs : StronglyMeasurable x.val := x.property.1
  refine ⟨fun k => B (x.val k),B.continuous.comp_stronglyMeasurable hs,B.integrable_comp hx,?_⟩
  exact (B.integrable_comp hd).congr (ae_of_all _ fun k => by simp only [dX,map_smul])

theorem project_val (x : GraphResidualHigh.space μ D.L E m) (t : ℝ) :
    (project D ho x).val t = restrict ho (x.val t) := rfl

variable [SigmaFinite μ]

theorem form_linear {x u : ℝ → Jet E m} (hx : StronglyMeasurable x)
    (hu : StronglyMeasurable u) (r : ℕ) (t : ℝ) (y : E) :
    ((profile D ho).linear hx hu r).form μ 0 t y =
      GraphLinear.form D (fun k => restrict ho (x k)) u μ r t y := by
  have he : KernelFubini.scalar (GraphLinear.slots (fun k => restrict ho (x k)) u r) 0 =
      fun i k => rep (component E m 0 (((profile D ho).linear hx hu r).A i k)) := by
    funext i k
    rw [KernelFubini.scalar,GraphFrequency.ext_eq_rep]
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      change rep (component E 1 0 (restrict ho (x k))) = _
      rw [restrict_value]
      simp [Profile.linear,Profile.family]
  rw [GraphLinear.form,he]
  simp only [Family.form,Family.term,Pi.zero_apply,iteratedDeriv_zero]
  rfl

set_option maxHeartbeats 600000 in
theorem form_residual (x u : GraphResidualHigh.space μ D.L E m) (r : ℕ) (t : ℝ) (y : E) :
    GraphResidualHigh.residual (profile D ho) x u r t y =
      GraphRemainder.residualTerm D (project D ho x) (project D ho u) 0 r t y := by
  have he (v : Fin (r+2) → GraphResidualHigh.space μ D.L E m) :
      (GraphResidualHigh.family (profile D ho) v).form μ 0 t y =
        GraphLinearJet.form D μ r t y (fun i => project D ho (v i)) := by
    rw [GraphLinearJet.form_eq]
    simp only [Family.form,Family.term,Pi.zero_apply,iteratedDeriv_zero,
      GraphResidualHigh.family,Profile.family,GraphLinearJet.family,project_val,restrict_value]
  have ha : project D ho (x+u) = project D ho x + project D ho u := by
    apply Subtype.ext
    funext k
    simp only [Submodule.coe_add,Pi.add_apply,project_val,map_add]
  have hb : (fun i : Fin (r+2) => project D ho (TameNorm.initial x u i)) =
      TameNorm.initial (project D ho x) (project D ho u) := by
    funext i
    by_cases hi : i = 0
    · simp [hi,TameNorm.initial]
    · simp [TameNorm.initial,hi]
  rw [GraphResidualHigh.residual,he,he,he]
  simp only [ha,hb,GraphRemainder.residualTerm,add_zero,sub_zero]

end Compatibility



/-- When both estimates are used, the unweighted density is the
highest component of the same mixed jet, including the integer atoms. -/
theorem same_coefficient [SigmaFinite μ] (hm : StripMeasure μ)
    (hp : LocalPieces E) (hu : UniqueDiffOn ℝ E)
    {f : ℝ → ℝ → ℂ} {F : ℝ → C(E,ℂ)} {G : ℝ → Jet E m}
    (hF : Integrable F μ) (hG : Integrable G μ)
    (hi : ∀ t (y : E), synth μ F t y = iteratedDerivWithin m (f t) E y)
    (hj : ∀ t (y : E), component E m 0 (synth μ G t) y = f t y) :
    F =ᵐ[μ] fun k => component E m m (G k) := by
  apply hm.injective hF ((component E m m).integrable_comp hG)
  funext t
  ext y
  have he : EqOn (f t) (rep (component E m 0 (synth μ G t))) E := by
    intro a ha
    rw [rep_of_mem _ ha]
    exact (hj t ⟨a,ha⟩).symm
  rw [hi,StarProduct.synth_map _ hG,iteratedDerivWithin_congr he y.property,
    component_derivative hp hu _ le_rfl y.property,rep_of_mem _ y.property]


end Gsqg.GraphHighLimit

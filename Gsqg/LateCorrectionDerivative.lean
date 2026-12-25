module

public import Gsqg.LateTime
public import Gsqg.LateSourceScale

@[expose] public section

/-!
# Recovering the physical derivative of the late correction

Cancel the two infinite-cutoff symbols at the same signed frequency.
The remaining finite symbol has a bound uniform in frequency at fixed
cutoff. Its inverse transform can therefore be differentiated together
with the regular source, using the common bound for the selector.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Gsqg.GraphFront

namespace Gsqg.LateCorrectionDerivative

open Weighted (Front both)
open VerticalJet (coord coordCLM prodCLM domain coord_zero_prod)
open GraphFront (axis graphOperator signed)
open GraphExistence (generator_apply)
open LateSpace (Params J Space raw)
open LateTime (response D dGraph dWave ordinate)
open LateSourceAggregate (Source)
open LateSourceParts (value discrepancy)
open Mixed (mixed)
open SlowProjection (front)
open SlowSynthesis (factor)
open StarProduct (synth)

set_option maxRecDepth 4600
set_option maxHeartbeats 650000

variable {F : Front} {p : Params} {α d l δ CΛ : ℝ}
    {ha : 0 < α} {h1 : α < 1} {hd : 8 ≤ d} {hf : CriticalBand.Thin α F}
    {lam B : ℝ → ℝ} {sl : EvolutionPhysical.Slab p.a p.T p.Q CΛ l lam B}
    {f g : Source F} {z : Space F p}

/-- The first variation at zero with finite cutoff, before the
horizontal derivative and before taking the real part. -/
def linear (α d : ℝ) (lam : ℝ → ℝ) (z : Space F p) (t x : ℝ) (y : both F) : ℂ :=
  ∫ k, Multilinear.phase (k*x) * KernelAssembly.finiteSymbol GevreyBump.ρ d α
    (KernelInfinity.coeff α) (signed F) (domain F.ε) (lam t*k) y
    (GraphIncrement.profile (LateSynthesis.row z t k)) ∂mixed

def finite (ha : 0 < α) (h1 : α < 1) (hd : 8 ≤ d) (lam : ℝ → ℝ) (z : Space F p)
    (t k : ℝ) : J F :=
  SlowSymbol.symbol ha h1 hd F 1 (lam t*k) (raw z k t)

def shear (F : Front) (b : ℝ) := (b : ℂ) • prodCLM (both F) 1 (axis F 1)

def total (ha : 0 < α) (h1 : α < 1) (hd : 8 ≤ d) (lam B : ℝ → ℝ)
    (z : Space F p) (g : Source F) (t k : ℝ) :=
  finite ha h1 hd lam z t k - shear F (B t) (raw z k t) + g k t

theorem graph_signed (ha : 0 < α) (h1 : α < 1) {a : ℝ} (hp : 0 < a)
    (k b : ℝ) (u : J F) :
    (if 0 < k then graphOperator F ha h1 1 (a*|k|) b u
      else -graphOperator F ha h1 1 (a*|k|) b u) =
      (Complex.I * ((a*k : ℝ) : ℂ)) • (SourceCutoff.full ha h1 F (a*k) u - shear F b u) := by
  have he : graphOperator F ha h1 1 (a*|k|) b u =
      (Complex.I * ((a*|k| : ℝ) : ℂ)) • (SourceCutoff.full ha h1 F (a*k) u - shear F b u) := by
    rw [graphOperator,generator_apply,SourceCutoff.full,abs_mul,abs_of_pos hp,
      GraphFront.field,map_add,map_smul,shear,SlowSymbol.convolution]
    simp only [sub_apply,add_apply,
      smul_apply,sub_add_eq_sub_sub]
  rw [he]
  by_cases hk : 0 < k
  · rw [ite_eq_left hk,abs_of_pos hk]
  rw [ite_eq_right hk,abs_of_nonpos (le_of_not_gt hk),mul_neg,Complex.ofReal_neg,mul_neg,
    neg_smul,neg_neg]

private theorem cancel_aux {E : Type*} [AddCommGroup E] (a b c d : E) :
    a - b + (c - a + d) = c - b + d := by abel

theorem cancel (ha : 0 < α) (h1 : α < 1) (hd : 8 ≤ d) (sl : EvolutionPhysical.Slab
    p.a p.T p.Q CΛ l lam B) (t : Icc p.a 0) (k : ℝ)
    (he : k ≠ 0 → f k t = discrepancy ha h1 hd lam z k t + g k t) :
    D ha h1 lam B z f t k =
      (Complex.I * ((lam t*k : ℝ) : ℂ)) • total ha h1 hd lam B z g t k := by
  rw [LateTime.D_at _ _ _ _ _ _ t.property,response]
  by_cases hk : k = 0
  · simp [hk]
  rw [ite_eq_right hk,graph_signed ha h1 (LateTime.positive sl t.property),he hk,
    ← smul_add,discrepancy,SourceCutoff.discrepancy,sub_apply,total,finite]
  rw [cancel_aux]

private theorem extend_bound {E : Type*} [NormedAddCommGroup E]
    (S : C(ℝ,E)) {A : ℝ} (h : ∀ k : ℝ, 1 ≤ |k| → ‖S k‖ ≤ A) :
    ∃ C : ℝ, ∀ k, ‖S k‖ ≤ C := by
  obtain ⟨K,hK⟩ := (isCompact_Icc : IsCompact (Icc (-1:ℝ) 1)).exists_bound_of_continuousOn
    S.continuous.continuousOn
  refine ⟨max K A,fun k => ?_⟩
  rcases le_total |k| 1 with hk|hk
  · exact (hK k (abs_le.mp hk)).trans (le_max_left ..)
  exact (h k hk).trans (le_max_right ..)

private theorem multiplier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : C(ℝ,E →L[ℂ] E)) {C : ℝ} (hC : ∀ k, ‖S k‖ ≤ C)
    (a : ℝ) {u : ℝ → E} (hu : Integrable u mixed) :
    Integrable (fun k => S (a*k) (u k)) mixed := by
  have hc : Continuous (fun k => S (a*k)) :=
    S.continuous.comp (continuous_const.mul continuous_id)
  have he : Continuous (fun p : (E →L[ℂ] E) × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  refine (hu.norm.const_mul C).mono'
    (he.comp_aestronglyMeasurable (hc.aestronglyMeasurable.prodMk hu.1)) ?_
  exact Eventually.of_forall fun k =>
    ((S (a*k)).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))

/-- Only a fixed-cutoff estimate. The high-frequency bound is
uniform in the cutoff. The compact part uses continuity through zero. -/
private theorem fixed_multiplier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : C(ℝ,E →L[ℂ] E)) {A : ℝ} (hA : 0 ≤ A) (h₁ : α < 1)
    (h : ∀ k ≠ 0, ‖S k‖ ≤ A * (1 + |k| ^ (α - 1)))
    (a : ℝ) {u : ℝ → E} (hu : Integrable u mixed) :
    Integrable (fun k => S (a*k) (u k)) mixed := by
  have hb (k : ℝ) (hk : 1 ≤ |k|) : ‖S k‖ ≤ A*(1+1) :=
    (h k (abs_pos.mp (zero_lt_one.trans_le hk))).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (Real.rpow_le_one_of_one_le_of_nonpos hk (sub_nonpos.mpr h₁.le))) hA)
  obtain ⟨_,hC⟩ := extend_bound S hb
  exact multiplier S hC a hu

theorem raw_integrable (z : Space F p) (t : ℝ) :
    Integrable (fun k => raw z k t) mixed :=
  EarlySpectral.evaluated (LateSpace.rep_integrable z) (p.clamp t)

theorem finite_integrable (ha : 0 < α) (h1 : α < 1) (hd : 8 ≤ d) (lam : ℝ → ℝ)
    (z : Space F p) (t : ℝ) : Integrable (finite ha h1 hd lam z t) mixed := by
  obtain ⟨_,hA,h⟩ := SlowSymbol.symbol_bound ha h1 F 1
  exact fixed_multiplier (SlowSymbol.symbol ha h1 hd F 1) hA h1 (h d hd)
    (lam t) (raw_integrable z t)

theorem total_integrable (ha : 0 < α) (h1 : α < 1) (hd : 8 ≤ d) (lam B : ℝ → ℝ)
    (z : Space F p) (t : ℝ) (hg : Integrable (fun k => g k t) mixed) :
    Integrable (total ha h1 hd lam B z g t) mixed :=
  ((finite_integrable ha h1 hd lam z t).sub
    ((shear F (B t)).integrable_comp (raw_integrable z t))).add hg

theorem synth_deriv {V H : ℝ → J F} (hv : Integrable V mixed) (hh : Integrable H mixed)
    {a : ℝ} (hp : 0 < a)
    (he : ∀ᵐ k ∂mixed, H k = (Complex.I * ((a*k : ℝ) : ℂ)) • V k) (x : ℝ) :
    HasDerivAt (synth mixed V) ((a:ℂ)⁻¹ • synth mixed H x) x := by
  let U := fun t k => Complex.exp (↑(k*t) * Complex.I) • V k
  let W := fun t k => (a:ℂ)⁻¹ • (Complex.exp (↑(k*t) * Complex.I) • H k)
  have hi (t : ℝ) : Integrable (U t) mixed := Push.integrable_phase hv measurable_id t
  have hw : Integrable (W x) mixed :=
    (Push.integrable_phase (S := fun k => k) hh measurable_id x).smul (a:ℂ)⁻¹
  have hs : (a:ℂ)⁻¹ • synth mixed H x = ∫ k, W x k ∂mixed := by
    rw [synth,← integral_smul]
  rw [hs]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := U) (F' := W)
    (s := univ) (x₀ := x) univ_mem (Eventually.of_forall fun t => (hi t).1)
    (hi x) hw.1 ?_ (hh.norm.const_mul ‖(a:ℂ)⁻¹‖) ?_).2
  · exact ae_of_all _ fun k t _ => by
      simp only [W,norm_smul,Complex.norm_exp_ofReal_mul_I,one_mul,le_refl]
  filter_upwards [he] with k hk
  intro t _
  have hn := Complex.ofReal_ne_zero.mpr hp.ne'
  refine ((SlowSynthesis.factor_deriv 0 t k).smul_const (V k)).congr_deriv ?_ |>.congr_of_eventuallyEq ?_
  · simp only [W,hk,smul_smul,Complex.ofReal_mul,factor]
    congr 1
    field_simp
    ring
  exact Eventually.of_forall fun r => by simp [U,factor]

theorem front_get (w : J F) (y : both F) :
    SlowProfile.get (domain F.ε) 1 0 y (front F 1 w) = (coordCLM (both F) 1 0 y w).re := by
  have hy : (y:ℝ) ∈ domain F.ε := (SlowProjection.both_eq F).le y.property
  rw [SlowProfile.get_mem hy,VerticalJet.component_eq _ _ zero_le_one]
  exact congrArg Complex.re (SlowProjection.front_eq F w 0 y.property)

theorem ordinate_coord (z : Space F p) (t x : ℝ) (y : both F) :
    ordinate z t x y = (value (raw z) t x y).re := by
  have he : synth mixed (LateSynthesis.row z t) x =
      front F 1 (synth mixed (fun k => raw z k t) x) :=
    StarProduct.synth_map (front F 1).toContinuousLinearEquiv.toContinuousLinearMap
      (raw_integrable z t) x
  rw [LateTime.ordinate_eq,LateSynthesis.synthesis_zero,he,front_get]
  rfl

theorem dgraph_coord (h : LateTime.Data ha h1 hf sl δ z f) (t x : ℝ) (y : both F) :
    SlowProfile.get (domain F.ε) 1 0 y (dGraph ha h1 lam B z f t x) =
      (coordCLM (both F) 1 0 y (synth mixed (D ha h1 lam B z f t) x)).re := by
  obtain ⟨b,hb,hk⟩ := h.common_bound
  have hi : Integrable (D ha h1 lam B z f t) mixed :=
    hb.mono' (h.measurable t) (hk.mono fun _ hk => hk t)
  have he : dGraph ha h1 lam B z f t x =
      front F 1 (synth mixed (D ha h1 lam B z f t) x) := by
    rw [dGraph,← show synth mixed (fun k => front F 1 (D ha h1 lam B z f t k)) x =
        front F 1 (synth mixed (D ha h1 lam B z f t) x) from
      StarProduct.synth_map (front F 1).toContinuousLinearEquiv.toContinuousLinearMap hi x]
    simp only [dWave,factor,pow_zero,mul_one,synth]
  rw [he,front_get]

theorem linear_coord (he : F.ε ≤ 1/10) (ha : 0 < α) (h1 : α < 1) (hd : 8 ≤ d)
    (lam : ℝ → ℝ) (z : Space F p) (t x : ℝ) (y : both F) :
    coordCLM (both F) 1 0 y (synth mixed (finite ha h1 hd lam z t) x) = linear α d lam z t x y := by
  rw [synth,← (coordCLM (both F) 1 0 y).integral_comp_comm (Push.integrable_phase
    (S := fun k => k) (finite_integrable ha h1 hd lam z t) measurable_id x),linear]
  apply integral_congr_ae
  filter_upwards with k
  rw [map_smul,smul_eq_mul,VerticalJet.coordCLM_apply,finite,
    SlowProjection.symbol_formula F 1 he ha h1 hd,Multilinear.phase,mul_comm Complex.I]
  rfl

theorem shear_coord (b : ℝ) (u : J F) (y : both F) :
    coordCLM (both F) 1 0 y (shear F b u) =
      (b : ℂ) * (y:ℂ) * coordCLM (both F) 1 0 y u := by
  rw [shear,smul_apply,map_smul,smul_eq_mul,
    VerticalJet.coordCLM_apply,coord_zero_prod,mul_apply,axis,GraphExistence.coord_restrictProfile,
    VerticalJet.coordCLM_apply,mul_assoc]
  simp

theorem total_coord (he : F.ε ≤ 1/10) (ha : 0 < α) (h1 : α < 1) (hd : 8 ≤ d)
    (lam B : ℝ → ℝ) (z : Space F p) (t x : ℝ) (y : both F)
    (hg : Integrable (fun k => g k t) mixed) :
    (coordCLM (both F) 1 0 y (synth mixed (total ha h1 hd lam B z g t) x)).re =
      (linear α d lam z t x y).re - B t * y * ordinate z t x y + (value g t x y).re := by
  have hu := raw_integrable z t
  have hl := Push.integrable_phase (S := fun k => k) (finite_integrable ha h1 hd lam z t)
    measurable_id x
  have hb := Push.integrable_phase (S := fun k => k)
    ((shear F (B t)).integrable_comp hu) measurable_id x
  have hG := Push.integrable_phase (S := fun k => k) hg measurable_id x
  have hS : synth mixed (total ha h1 hd lam B z g t) x =
      synth mixed (finite ha h1 hd lam z t) x -
      shear F (B t) (synth mixed (fun k => raw z k t) x) +
      synth mixed (fun k => g k t) x := by
    rw [← StarProduct.synth_map (shear F (B t)) hu]
    simp only [synth,total,smul_add,smul_sub]
    rw [integral_add (hl.sub' hb) hG,integral_sub hl hb]
  rw [hS,map_add,map_sub,linear_coord he,shear_coord,ordinate_coord]
  simp only [value,Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,zero_add]

theorem total_deriv {t : Icc p.a 0} (h : LateTime.Data ha h1 hf sl δ z f)
    (he : ∀ᵐ k ∂mixed, k ≠ 0 → f k t = discrepancy ha h1 hd lam z k t + g k t)
    (hg : Integrable (fun k => g k t) mixed) (x : ℝ) (y : both F) :
    HasDerivAt (fun u => (coordCLM (both F) 1 0 y
      (synth mixed (total ha h1 hd lam B z g t) u)).re)
      ((lam t)⁻¹ * SlowProfile.get (domain F.ε) 1 0 y (dGraph ha h1 lam B z f t x)) x := by
  obtain ⟨b,hb,hk⟩ := h.common_bound
  have hi : Integrable (D ha h1 lam B z f t) mixed :=
    hb.mono' (h.measurable t) (hk.mono fun _ hk => hk t)
  have hv := synth_deriv (total_integrable ha h1 hd lam B z t hg) hi
    (LateTime.positive sl t.property) (he.mono fun k hk => cancel ha h1 hd sl t k hk) x
  have hL := ((coordCLM (both F) 1 0 y).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x hv
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hL).congr_deriv ?_
  rw [dgraph_coord h]
  change (coordCLM (both F) 1 0 y
    ((lam t:ℂ)⁻¹ • synth mixed (D ha h1 lam B z f t) x)).re = _
  rw [map_smul,smul_eq_mul,← Complex.ofReal_inv,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

open LateSourceScale (Realizes)

variable {U : LateSourceScale.Field F p}

/-- Off-zero equality at the time under consideration suffices. At zero
both frequency derivatives vanish independently of the value of the source. -/
theorem derivative_ae (he : F.ε ≤ 1/10) (hd : 8 ≤ d)
    (h : LateTime.Data ha h1 hf sl δ z f) (hu : Realizes p g U) (t : Icc p.a 0)
    (eq : ∀ᵐ k ∂mixed, k ≠ 0 → f k t = discrepancy ha h1 hd lam z k t + g k t)
    (x : ℝ) (y : both F) :
    HasDerivAt (fun a => (linear α d lam z t a y).re -
      B t * y * ordinate z t a y + (U t a y).re)
      ((lam t)⁻¹ * SlowProfile.get (domain F.ε) 1 0 y (dGraph ha h1 lam B z f t x)) x := by
  let c := (U t 0 y).re - (value g t 0 y).re
  have hd' := (total_deriv h eq (hu.integrable t) x y).add_const c
  refine hd'.congr_of_eventuallyEq (Eventually.of_forall fun a => ?_)
  dsimp only [c]
  rw [total_coord he ha h1 hd lam B z t a y (hu.integrable t)]
  have hr := congrArg Complex.re (hu.values t a y)
  rw [Complex.sub_re,Complex.sub_re] at hr
  linarith only [hr]

theorem derivative (he : F.ε ≤ 1/10) (hd : 8 ≤ d)
    (h : LateTime.Data ha h1 hf sl δ z f) (hu : Realizes p g U)
    (eq : f = discrepancy ha h1 hd lam z + g) (t : Icc p.a 0) (x : ℝ) (y : both F) :
    HasDerivAt (fun a => (linear α d lam z t a y).re -
      B t * y * ordinate z t a y + (U t a y).re)
      ((lam t)⁻¹ * SlowProfile.get (domain F.ε) 1 0 y (dGraph ha h1 lam B z f t x)) x :=
  derivative_ae he hd h hu t (Eventually.of_forall fun k _ => by simp only [eq,Pi.add_apply]) x y

theorem corrected (he : F.ε ≤ 1/10) (hd : 8 ≤ d)
    (h : LateTime.Data ha h1 hf sl δ z f) (hu : Realizes p g U)
    (eq : f = discrepancy ha h1 hd lam z + g) (t : Icc p.a 0) (x : ℝ) (y : both F) :
    SlowProfile.get (domain F.ε) 1 0 y (dGraph ha h1 lam B z f t x) =
      lam t * deriv (fun a => (linear α d lam z t a y).re -
        B t * y * ordinate z t a y + (U t a y).re) x := by
  rw [(derivative he hd h hu eq t x y).deriv,← mul_assoc,
    mul_inv_cancel₀ (LateTime.positive sl t.property).ne',one_mul]

end Gsqg.LateCorrectionDerivative

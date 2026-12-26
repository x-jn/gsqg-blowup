module

public import Gsqg.LateCorrectionDerivative
public import Gsqg.Plane.RealStrip.LateTime
public import Gsqg.Plane.RealStrip.LateSourceParts

@[expose] public section

/-!
# Recovering the physical derivative on the real strip

Cancel the two infinite-cutoff symbols at the same signed frequency.
The remaining finite symbol has a bound uniform in frequency at fixed
cutoff. Its inverse transform can therefore be differentiated together
with the regular source, using the common bound for the selector.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Gsqg.GraphFront

namespace Gsqg.Plane.RealStrip.LateCorrectionDerivative

open Weighted (Front both)
open VerticalJet (coordCLM domain)
open GraphFront (signed)
open LateSpace (Params J)
open Correction (Space raw)
open Gsqg.Plane.RealStrip.LateTime (response D dGraph dWave ordinate)
open Gsqg.LateSourceAggregate (Source)
open Gsqg.Plane.RealStrip.LateSourceParts (value discrepancy)
open Mixed (mixed)
open Gsqg.SlowProjection (front)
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

export Gsqg.LateCorrectionDerivative (shear graph_signed synth_deriv front_get shear_coord)

def total (ha : 0 < α) (h1 : α < 1) (hd : 8 ≤ d) (lam B : ℝ → ℝ)
    (z : Space F p) (g : Source F) (t k : ℝ) :=
  finite ha h1 hd lam z t k - shear F (B t) (raw z k t) + g k t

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
  EarlySpectral.evaluated (Correction.rep_integrable z) (p.clamp t)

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

open Gsqg.LateSourceScale (Realizes)

variable {U : Gsqg.LateSourceScale.Field F p}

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

end Gsqg.Plane.RealStrip.LateCorrectionDerivative

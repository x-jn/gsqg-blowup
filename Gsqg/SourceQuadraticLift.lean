module

public import Gsqg.SourceQuadratic
public import Gsqg.LateSpace
public import Gsqg.SourceWindows

@[expose] public section

/-!
# Common graph inputs and mixed frequency majorants

Choose a common representative of each strip graph path and
pass between the nonnegative moment and real source controls.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Gsqg.GraphFront Topology
namespace Gsqg.SourceQuadraticWindows
open Weighted (Front both)
open Mixed (mixed)
open VerticalJet (Jet)
open GraphLinear (Data)
open GraphLinearJet (space)
open GraphRemainder (kernelCost polynomial changes envelopeInput)
open SourceMajorant (Profile Scaled moment)
open SourceQuadratic (Inputs charge weightedSup)
open SourceCutoff (Mass massCost Prices)
open Wiener (analytic bracket)
open LateSpace (Params Space raw)
open StripLinearLow (weight second slot tiny)
open StripLinearSplit (denom val)
open StripTimes (nextScale q)
open EvolutionPhysical (Slab)

set_option maxRecDepth 5000
set_option maxHeartbeats 600000

variable {F : Front} {p : Params} {a b c D : ℝ} {U V M : Profile}

theorem increase {g : ℝ → ℝ} (h : Mass g a) (hab : a ≤ b) : Mass g b :=
  ⟨h.pos,h.zero,h.summable,h.price.trans hab⟩

theorem bound_moment {g : ℝ → ℝ} (h : Mass g a)
    (hv : V =ᵐ[mixed] fun k => ENNReal.ofReal (g k)) :
    moment mixed V ≤ ENNReal.ofReal a := by
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal h.price)
  rw [ofReal_integral_eq_lintegral_ofReal h.summable
    (Eventually.of_forall fun k => mul_nonneg (by positivity : 0 ≤ 1+|k|) (h.pos k))]
  refine lintegral_mono_ae ?_
  filter_upwards [hv] with k hk
  rw [hk,massCost,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_add zero_le_one (abs_nonneg _),ENNReal.ofReal_one,
    ← Real.norm_eq_abs,ofReal_norm]

theorem real_control (ha : 0 ≤ a) (hv : AEMeasurable V mixed)
    (hb : moment mixed V ≤ ENNReal.ofReal a) :
    ∃ g : ℝ → ℝ, Mass g a ∧ ∀ᵐ k ∂mixed, k ≠ 0 → V k = ENNReal.ofReal (g k) := by
  have hn : (∫⁻ k, V k ∂mixed) ≠ ⊤ :=
    (lt_of_le_of_lt (lintegral_mono fun _ => le_mul_of_one_le_left' le_self_add)
      (hb.trans_lt ENNReal.ofReal_lt_top)).ne
  let g : ℝ → ℝ := fun k => if k = 0 then 0 else (V k).toReal
  have h₀ (k) : 0 ≤ g k := by unfold g; split <;> simp
  have hp : 0 ≤ᵐ[mixed] massCost g :=
    Eventually.of_forall fun k => mul_nonneg (by positivity : 0 ≤ 1+|k|) (h₀ k)
  have hg : AEMeasurable g mixed :=
    by
      let Q : ℝ → ℝ := fun k => if k = 0 then 0 else 1
      have hQ : Measurable Q := Measurable.ite (measurableSet_singleton 0)
        measurable_const measurable_const
      exact (hQ.aemeasurable.fun_mul hv.ennreal_toReal).congr (ae_of_all _ fun k => by
        by_cases h : k = 0 <;> simp [Q,g,h])
  have hm : AEMeasurable (massCost g) mixed :=
    (by fun_prop : Measurable fun k : ℝ => 1+|k|).aemeasurable.fun_mul hg
  have h : (∫⁻ k, ENNReal.ofReal (massCost g k) ∂mixed) ≤ ENNReal.ofReal a := by
    refine le_trans (lintegral_mono ?_) hb
    intro k
    change ENNReal.ofReal (massCost g k) ≤ (1+‖k‖ₑ) * V k
    rw [massCost,ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add zero_le_one (abs_nonneg _),ENNReal.ofReal_one,
      ← Real.norm_eq_abs,ofReal_norm]
    apply mul_le_mul_right
    unfold g
    split
    · simp
    exact ENNReal.ofReal_toReal_le
  have hi : Integrable (massCost g) mixed :=
    ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hp).mpr
      (h.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨g,⟨h₀,by simp [g],hi,?_⟩,?_⟩
  · rw [← ofReal_integral_eq_lintegral_ofReal hi hp] at h
    exact (ENNReal.ofReal_le_ofReal_iff ha).mp h
  filter_upwards [ae_lt_top' hv hn] with k hk
  intro hne
  simp only [g,hne,↓reduceIte,ENNReal.ofReal_toReal hk.ne]

section Lift
open LateSpace (rep rep_meas rep_integrable rep_ae)
open LateSpace.Ambient (toModel)
open AnalyticGraph (dX norm_dX measurable_dX)

abbrev Interval (p : Params) := ↥(Icc p.a 0)

instance (p : Params) : Nonempty (Interval p) := ⟨⟨0,p.ha.2,le_refl _⟩⟩

def slice (z : Space F p) (s : Interval p) (k : ℝ) : LateSpace.J F :=
  (rep_meas z).mk (rep z) k (p.clamp s)

theorem slice_strong (z : Space F p) (s : Interval p) :
    StronglyMeasurable (slice z s) :=
  (ContinuousMap.evalCLM ℂ (M := LateSpace.J F) (p.clamp s)).continuous.comp_stronglyMeasurable
    (rep_meas z).stronglyMeasurable_mk

theorem slice_integrable (z : Space F p) (s : Interval p) :
    Integrable (slice z s) mixed :=
  (ContinuousMap.evalCLM ℂ (M := LateSpace.J F) (p.clamp s)).integrable_comp
    ((rep_integrable z).congr (rep_meas z).ae_eq_mk)

theorem slice_point (z : Space F p) (s : Interval p) :
    ∀ᵐ k ∂mixed, |k| * ‖slice z s k‖ ≤ ‖toModel z.val k‖ := by
  filter_upwards [(rep_meas z).ae_eq_mk,rep_ae z] with k hk he
  let t := p.clamp s
  rw [slice,← hk,he]
  change |k| * ‖(p.factor k t)⁻¹ • toModel z.val k t‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (p.factor_pos _ _).le),← mul_assoc]
  have hh : |k| ≤ p.factor k t :=
    (le_add_of_nonneg_left zero_le_one).trans
      (le_mul_of_one_le_right (by positivity)
        (Real.one_le_exp (mul_nonneg (p.radius _ t.property).1 (abs_nonneg k))))
  have h' : |k| * (p.factor k t)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]; exact (div_le_one (p.factor_pos _ _)).mpr hh
  exact (mul_le_of_le_one_left (norm_nonneg _) h').trans
    ((toModel z.val k).norm_coe_le_norm t)

theorem slice_horizontal (z : Space F p) (L : ℝ) (hL : 0 ≤ L) (s : Interval p) :
    Integrable (dX L (slice z s)) mixed := by
  refine ((L1.integrable_coeFn (toModel z.val)).norm.const_mul L).mono'
    (measurable_dX (slice_strong z s).aestronglyMeasurable L) ?_
  filter_upwards [slice_point z s] with k hk
  rw [norm_dX hL,mul_assoc]
  exact mul_le_mul_of_nonneg_left hk hL

/-- A single strongly measurable representative for all times and
horizontal scales. The encoded norm provides the factor of |k|. -/
def toSpace (z : Space F p) (L : ℝ) (hL : 0 ≤ L) (s : Interval p) :
    space mixed L (both F) :=
  ⟨slice z s,slice_strong z s,slice_integrable z s,slice_horizontal z L hL s⟩

theorem toSpace_ae (z : Space F p) :
    ∀ᵐ k ∂mixed, ∀ (L : ℝ) (hL : 0 ≤ L) (s : Interval p),
      (toSpace z L hL s).val k = raw z k s := by
  filter_upwards [(rep_meas z).ae_eq_mk] with k hk
  exact fun _ _ s => congrArg (fun u : LateSpace.Path F p => u (p.clamp s)) hk.symm

theorem toSpace_cont (z : Space F p) (l : Interval p → ℝ) (h : ∀ s, 0 ≤ l s) (k : ℝ) :
    Continuous fun s => (toSpace z (l s) (h s) s).val k :=
  ((rep_meas z).mk (rep z) k).continuous.comp
    ((continuous_const.max (continuous_subtypeVal.min continuous_const)).subtype_mk _)


end Lift
end Gsqg.SourceQuadraticWindows

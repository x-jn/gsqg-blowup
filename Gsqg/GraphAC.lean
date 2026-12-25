module

public import Gsqg.GraphDissipation

@[expose] public section

/-!
# Absolutely continuous solutions and two-time propagation

For continuous bounded operator fields on compact time intervals, solve the
fundamental equation on the operator space and identify its columns with
the absolutely continuous solutions of (ev:eq). This gives the pointwise
form used in Lemma 4.1 for all positive frequencies.
-/

noncomputable section
open Set MeasureTheory
open scoped NNReal
open Gsqg.Weighted (Front H Pair)
open Gsqg.GraphInitial (diagonal)
open Gsqg.Indefinite (energy bracket flat)

namespace Gsqg.GraphAC

section Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A : ℝ → E →L[ℝ] E} {a b u s : ℝ} {Φ : ℝ → ℝ → E →L[ℝ] E}

/-- The two-time fundamental solution, defined on the full square.
The bounds in Proposition 4.5 are for its forward triangle. -/
structure Propagator (A : ℝ → E →L[ℝ] E) (a b : ℝ) (Φ : ℝ → ℝ → E →L[ℝ] E) : Prop where
  continuous : ContinuousOn A (Icc a b)
  initial : ∀ u ∈ Icc a b, Φ u u = ContinuousLinearMap.id ℝ E
  deriv : ∀ u ∈ Icc a b, ∀ t ∈ Icc a b,
    HasDerivWithinAt (fun r => Φ r u) ((A t).comp (Φ t u)) (Icc a b) t

theorem propagator_exists (hc : ContinuousOn A (Icc a b)) :
    ∃ Φ, Propagator A a b Φ := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let f := fun t (v : E →L[ℝ] E) => (A t).comp v
  have hl (t : ℝ) (ht : t ∈ Icc a b) : LipschitzWith K.toNNReal (f t) := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    rw [dist_eq_norm, dist_eq_norm]
    have he : f t v - f t w = (A t).comp (v-w) := by
      ext; simp [f]
    rw [he]
    exact ((A t).opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_right ((hK t ht).trans (Real.le_coe_toNNReal K)) (norm_nonneg _))
  have hex (u : ℝ) (hu : u ∈ Icc a b) : ∃ X, Indefinite.Curve f a b X ∧
      X u = ContinuousLinearMap.id ℝ E :=
    Indefinite.curve_exists hl (fun _ => hc.clm_comp continuousOn_const) hu _
  choose! Ψ hΨ h₀ using hex
  exact ⟨fun t u => Ψ u t,hc,h₀,hΨ⟩

section Columns
omit [CompleteSpace E]
theorem Propagator.column (h : Propagator A a b Φ) (hu : u ∈ Icc a b) (x : E) :
    Indefinite.Curve (fun t => A t) a b (fun t => Φ t u x) := by
  intro t ht
  simpa using (h.deriv u hu t ht).clm_apply (hasDerivWithinAt_const _ _ x)

theorem Propagator.represent (h : Propagator A a b Φ) (hu : u ∈ Icc a b)
    {X : ℝ → E} (hX : Indefinite.Curve (fun t => A t) a b X)
    (hs : s ∈ Icc a b) : X s = Φ s u (X u) := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn h.continuous
  have hl (t : ℝ) (ht : t ∈ Icc a b) : LipschitzWith K.toNNReal (A t) := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact (A t).le_of_opNorm_le ((hK t ht).trans (Real.le_coe_toNNReal _)) _
  exact Indefinite.curve_unique hl hX (h.column hu (X u)) hu (by simp [h.initial u hu]) hs

theorem Propagator.unique (h : Propagator A a b Φ)
    {Ψ : ℝ → ℝ → E →L[ℝ] E} (hΨ : Propagator A a b Ψ)
    (hu : u ∈ Icc a b) (hs : s ∈ Icc a b) : Ψ s u = Φ s u := by
  ext x
  simpa [hΨ.initial u hu] using h.represent hu (hΨ.column hu x) hs

theorem Propagator.cocycle (h : Propagator A a b Φ) {v : ℝ}
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (hs : s ∈ Icc a b) :
    Φ s u = (Φ s v).comp (Φ v u) := by
  ext x
  exact h.represent hv (h.column hu x) hs

/-- The columns are absolutely continuous solutions in the convention of (ev:eq). -/
theorem Propagator.strong (h : Propagator A a b Φ) (hu : u ∈ Icc a b) (x : E) :
    GraphExistence.Solves A (fun _ => 0) a b u x (fun t => Φ t u x) := by
  have hc := h.column hu x
  have hd : DifferentiableOn ℝ (fun t => Φ t u x) (Icc a b) :=
    fun t ht => (hc t ht).differentiableWithinAt
  have hab := hu.1.trans hu.2
  have he : Φ u u x = x := by simp [h.initial u hu]
  refine ⟨?_,he,?_⟩
  · obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (h.continuous.clm_apply hd.continuousOn)
    have hl : LipschitzOnWith C.toNNReal (fun t => Φ t u x) (Icc a b) := by
      rcases hab.eq_or_lt with heq|hlt
      · rw [heq, Icc_self]
        intro v hv w hw
        rw [mem_singleton_iff.mp hv,mem_singleton_iff.mp hw]
        simp
      refine (convex_Icc a b).lipschitzOnWith_of_nnNorm_derivWithin_le hd ?_
      intro t ht
      rw [(hc t ht).derivWithin (uniqueDiffOn_Icc hlt t ht)]
      exact NNReal.coe_le_coe.mp ((hC t ht).trans (Real.le_coe_toNNReal _))
    rw [← uIcc_of_le hab] at hl
    exact hl.absolutelyContinuousOnInterval
  · apply (ae_restrict_iff' measurableSet_Icc).mp
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [add_zero]
    exact (hc t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

end Columns
theorem Propagator.represent_ac (h : Propagator A a b Φ) (hu : u ∈ Icc a b)
    {X : ℝ → E} {x : E} (hX : GraphExistence.Solves A (fun _ => 0) a b u x X)
    (hs : s ∈ Icc a b) : X s = Φ s u x := by
  obtain ⟨_,_,huq⟩ := GraphExistence.strong_exists_unique h.continuous
    (intervalIntegrable_const (c := (0:E))) hu x
  exact (huq X hX hs).symm.trans (huq _ (h.strong hu x) hs)

end Operator

section Actual
variable {F : Front} {α a b : ℝ} {hα : 0 < α} {h1 : α < 1}
    {κ B : ℝ → ℝ} {X Y : ℝ → Pair F}
    (hk : ∀ t ∈ Icc a b, 0 < κ t) (hc : ContinuousOn κ (Icc a b))
    (hB : ∀ t ∈ Icc a b, 0 ≤ B t) (hBc : ContinuousOn B (Icc a b))

include hk hB in
theorem column_solves {Φ : ℝ → ℝ → Pair F →L[ℝ] Pair F}
    (h : Propagator (fun t => GraphEnergy.generator F hα h1 (κ t) (B t)) a b Φ)
    {u : ℝ} (hu : u ∈ Icc a b) (x : Pair F) :
    Indefinite.Solves (flat (H F)) κ (fun t => diagonal F hα h1 (κ t) (B t))
      (fun t => Φ t u x) a b := by
  intro t ht
  rw [GraphInitial.diagonal_velocity F hα h1 (hk t ht) (hB t ht)]
  exact h.column hu x t ht

include hk hc hB hBc in
/-- For homogeneous evolution with continuous coefficients, the a.e.
equation together with absolute continuity is equivalent to differentiability
from within the closed interval and the equation at every time. -/
theorem solves_iff {u : ℝ} (hu : u ∈ Icc a b) :
    GraphExistence.Solves (fun t => GraphEnergy.generator F hα h1 (κ t) (B t))
      (fun _ => 0) a b u (X u) X ↔
    Indefinite.Solves (flat (H F)) κ (fun t => diagonal F hα h1 (κ t) (B t)) X a b := by
  obtain ⟨Φ,hΦ⟩ := propagator_exists (GraphEnergy.generator_continuousOn F hα h1 hk hc hB hBc)
  constructor
  · intro hX
    have he (t : ℝ) (ht : t ∈ Icc a b) := hΦ.represent_ac hu hX ht
    have hY := column_solves hk hB hΦ hu (X u)
    intro t ht
    exact ((hY t ht).congr_of_mem he ht).congr_deriv (by rw [he t ht])
  · intro hX
    have hX' : Indefinite.Curve (fun t => GraphEnergy.generator F hα h1 (κ t) (B t)) a b X := by
      intro t ht
      have d := hX t ht
      rw [GraphInitial.diagonal_velocity F hα h1 (hk t ht) (hB t ht)] at d
      exact d
    have he : EqOn X (fun t => Φ t u (X u)) (Icc a b) := fun _ ht => hΦ.represent hu hX' ht
    have hY := hΦ.strong hu (X u)
    refine ⟨hY.1.congr (by rw [uIcc_of_le (hu.1.trans hu.2)]; exact he.symm),rfl,?_⟩
    apply (ae_restrict_iff' measurableSet_Icc).mp
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [add_zero]
    exact (hX' t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

include hk hB in
/-- Lemma 4.1 under the a.e. convention of (ev:eq), including an arbitrary
point where the initial value for each solution is prescribed. -/
theorem ev_mon {Q u v : ℝ} {K L : ℝ≥0} (hab : a ≤ b) (hQ : 0 < Q)
    (hκ : LipschitzOnWith K κ (Icc a b)) (hL : LipschitzOnWith L B (Icc a b))
    (hm : AntitoneOn κ (Icc a b)) (hn : AntitoneOn B (Icc a b))
    (dB : ∀ᵐ t ∂volume.restrict (Ioo a b), deriv B t ≤ -(1/Q^3))
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b)
    (hX : GraphExistence.Solves (fun t => GraphEnergy.generator F hα h1 (κ t) (B t))
      (fun _ => 0) a b u (X u) X)
    (hY : GraphExistence.Solves (fun t => GraphEnergy.generator F hα h1 (κ t) (B t))
      (fun _ => 0) a b v (Y v) Y) :
    (∀ t ∈ Icc a b, bracket (flat (H F)) (X t) (Y t) = bracket (flat (H F)) (X a) (Y a)) ∧
    (∃ M, LipschitzOnWith M (fun t => energy (diagonal F hα h1 (κ t) (B t)) (X t)) (Icc a b)) ∧
    ∀ᵐ t ∂volume.restrict (Ioo a b), ∃ e : ℝ,
      HasDerivAt (fun s => energy (diagonal F hα h1 (κ s) (B s)) (X s)) e t ∧
      e ≤ -(1/(2*Q^3)) * ‖X t‖ ^ 2 := by
  rcases hab.eq_or_lt with he|hlt
  · subst b
    refine ⟨?_,⟨0,?_⟩,?_⟩
    · simp
    · rw [Icc_self]
      intro t ht s hs
      rw [mem_singleton_iff.mp ht,mem_singleton_iff.mp hs]
      simp
    · simp
  exact GraphDissipation.ev_mon F hα h1 hlt hQ hk hB hκ hL hm hn dB
    ((solves_iff hk hκ.continuousOn hB hL.continuousOn hu).mp hX)
    ((solves_iff hk hκ.continuousOn hB hL.continuousOn hv).mp hY)

end Actual
end Gsqg.GraphAC

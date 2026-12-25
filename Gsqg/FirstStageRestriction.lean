module

public import Gsqg.FirstStageAllowed
public import Gsqg.OuterCompletion

@[expose] public section

/-!
# Restriction of Proposition 5.13 to the first family in Lemma 7.1

Restrict the independent solution map to the actual continuous family of
truncated tails. The physical paths do not change. In particular all jet
bounds remain independent of the outer parameters and schedules.
-/

noncomputable section
namespace Gsqg.FirstStageRestriction

open Set Filter MeasureTheory FirstStretch MovingFrame
open StripSpace (Parameters)
open StripSource (Family)
open Outer (FirstDatum FirstStage firstMatrix FirstReady Initial Param)
open StripMap (FirstResult)
open FirstStageAllowed (Source Solution Realized matrix Statement selected)
open UniformSelection (Selection)
open CriticalBand (Thin)
open scoped Topology ContDiff

set_option maxRecDepth 14000
set_option maxHeartbeats 1200000

variable {α L f γ c C τ : ℝ} {a : Parameters}
  {v : Family a.enlarge (time (a.L 0))}

/-- Equality at each time is understood almost everywhere on the cell.
The same representative defines a continuous map on the parameter space. -/
theorem sources (h : FirstDatum (a := a) v γ) :
    ∃ Q : C(a.enlarge.space,↥(Source (a.L 0) a.δ γ (a.c/2))),
      ∀ x t, (Q x).val t =ᵐ[volume.restrict cell] v.firstSource γ (x,t) := by
  obtain ⟨q,hq⟩ := h.continuous
  have hm (x) : q x ∈ Source (a.L 0) a.δ γ (a.c/2) := by
    intro t
    refine ⟨FirstExteriorParity.symmetric_of_ae (hq x t) (h.even _),?_⟩
    filter_upwards [hq x t] with y hy
    rw [hy,← neg_mul]
    refine ⟨h.bound _ _,fun hn => ?_⟩
    exact (show y ∈ StripSource.firstRegion γ a.δ from
      Classical.byContradiction fun hmem => hn (h.outside _ _ hmem)).2
  exact ⟨⟨fun x => ⟨q x,hm x⟩,q.continuous.subtype_mk hm⟩,hq⟩

theorem respect (x : a.enlarge.space)
    {q : Source (a.L 0) a.δ γ (a.c/2)}
    (hq : ∀ t, q.val t =ᵐ[volume.restrict cell] v.firstSource γ (x,t))
    {W : Path} (h : Solution a.α q W)
    (hb : FirstVerticalBudget.Budget a.δ (time (a.L 0)) γ
      (FirstVerticalBudget.flow a.α a.δ W)) :
    FirstPlateau.FirstSolution v x γ W := by
  refine ⟨h.smooth,h.shape.reg.continuousOn,h.shape.one,?_,hb.vertical⟩
  intro t z
  have hu : FirstPlateau.external v x γ t z =
      TorusKernel.velocity (HeatVelocity.kernel a.α) (q.val t) z := by
    apply integral_congr_ae
    filter_upwards [hq t] with y hy
    rw [hy]
    rfl
  rw [hu]
  exact h.equation t z

/-- Passing to the convention of zero extension used by the frame does
not alter a one-sided derivative at either end of the interval. -/
theorem change_extension {A M : ℝ → Mat} (h : FirstMatrix.Result c C L f A)
    (he : ∀ t ∈ full L, M t = A t) (hC : 0 ≤ C) :
    FirstMatrix.Result c C L f M := by
  have hs : FirstMatrix.SmoothTime L C M := by
    intro t ht
    obtain ⟨D,hd,hD⟩ := h.derivative t ht
    exact ⟨D,hd.congr he (he t ht),hD⟩
  refine ⟨?_,?_,hs,hs.regular hC⟩
  · intro t ht
    rw [he t ht]
    exact h.trace t ht
  · intro t ht
    rw [he t ht]
    exact h.bounds t ht

/-- Restrict the input to the actual family of tails at the first
scale. This works for all parameters, prior to taking any fixed point. -/
theorem initial (h : Realized a.α (a.L 0) f a.δ γ (a.c/2) c C (a.fixedBound 0))
    (hL : 0 < a.L 0) (hC : 0 ≤ C)
    {p q : ℝ} (hp : p ≤ c) (hq : C ≤ q) (τ : ℝ) :
    Initial a γ p q f τ := by
  intro v hv
  obtain ⟨Q,hQ⟩ := sources (a := a) (v := v) hv
  obtain ⟨W,hw,hj,hb,hm,A,hA,hc⟩ := h
  let w := fun x => W (Q x)
  have he (x) (t) (ht : t ∈ full (a.L 0)) :
      firstMatrix v w x t = matrix a.α a.δ (w x) t := ite_eq_left ht
  have hr (x) := change_extension (hm (Q x)) (he x) hC
  refine ⟨w,fun x => respect (a := a) (v := v) (γ := γ) x (q := Q x) (hQ x) (hw (Q x)) (hb (Q x)),?_,?_,?_,
    fun x => (hr x).trace,fun x => (hr x).prediction hL τ hC hp hq⟩
  · intro x
    have ht : (0:ℝ) ∈ full (a.L 0) := ⟨le_rfl,by unfold time; positivity⟩
    have hd := (hw (Q x)).shape
    exact ⟨(hw (Q x)).smooth 0 ht,hd.even 0 ht,hd.range 0 ht,hd.one 0 ht,
      fun z hz => hd.zero 0 ht z (abs_le.mpr ⟨hz.1.2,hz.2.2⟩),hj (Q x)⟩
  · intro z
    exact (StripSpace.continuous_value z).comp (hc.fst.comp Q.continuous)
  · let : CompactSpace (↥(full (a.L 0))) := isCompact_iff_compactSpace.mp isCompact_Icc
    have hc' := (A.continuous.comp (Q.continuous.comp
      (continuous_fst (Y := ↥(full (a.L 0)))))).eval continuous_snd
    exact hc'.congr fun r => (hA (Q r.1) r.2).trans (he r.1 r.2 r.2.property).symm

variable {k r b ε t U : ℝ} {ha : 0 < α} {hu : α < 1}

/-- The same jet bound fixed before the external data can be used on
every schedule in the outer construction. -/
theorem ready {P : Weighted.Front} {lo hi : ℝ} {freq : ℝ → ℝ}
    (he : P.ε ≤ 1/10) (ha : 0 < α) (h : Statement α lo hi freq) :
    ∃ p q : ℝ, 0 < p ∧ p ≤ q ∧ FirstReady P he α lo hi p q := by
  obtain ⟨p,q,hp,hq,cost,hs⟩ := h
  refine ⟨p,q,hp,hq,?_⟩
  intro d γ hd hg hg'
  have hc : 0 < (α*d/2)/2 := by positivity
  filter_upwards [eventually_gt_atTop 0,hs hc hg hg'] with L hL h
  obtain ⟨hf,hN,hN',_,hi⟩ := h
  let f := freq (StripWave.mu L)
  let N := FirstScale.waveCount α L
  refine ⟨f,hf,N,hN,hN',cost L,?_⟩
  intro sch H Cw τ c₀ C₀ hc₀ hC₀
  exact initial (a := Param sch α d H L f N Cw (cost L) P he)
    hi hL (hp.le.trans hq) hc₀ hC₀ τ

/-- Discharge the first-strip requirement in the completion argument
directly by restricting the independent-source theorem. -/
theorem first_ready (S : Selection ha hu k r b c C ε t U) :
    ∃ δ > 0, ∀ P : Weighted.Front, Thin α P → P.ε ≤ ε → P.ε ≤ δ →
    ∃ he : P.ε ≤ 1/10, ∃ p q : ℝ, 0 < p ∧ p ≤ q ∧ FirstReady P he α (3/4*t) U p q := by
  obtain ⟨δ,hδ,h⟩ := selected S
  refine ⟨min δ (1/10),lt_min hδ (by norm_num),?_⟩
  intro P hf hp hδ'
  obtain ⟨hs,he⟩ := le_min_iff.mp hδ'
  exact ⟨he,ready he ha (h P hf hp hs)⟩

end Gsqg.FirstStageRestriction

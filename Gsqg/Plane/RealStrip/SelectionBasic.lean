module

public import Gsqg.Plane.RealStrip.Correction

@[expose] public section

/-! # Physical source regularity under complex conjugation -/

noncomputable section
open Filter Set MeasureTheory
open scoped Gsqg.GraphFront ENNReal Topology

namespace Gsqg.Plane.RealStrip.Correction

open Weighted (Front both)
open Mixed (mixed)
open LateSpace (Params J ae_neg)
open GraphNegative (jet)
open LateSelection (Problem Scale Source slices)
open LateSourceAggregate (Split)
open LateContraction (readPath Resolves ball Base Difference energy)

set_option maxHeartbeats 850000
set_option maxRecDepth 9000

variable {F : Front} {p : Params} {N M : Source F} {B : ℝ} {f : Space F p → Source F}


structure Input (p : Params) (N : Source F) : Prop where
  joint : AEStronglyMeasurable (Function.uncurry N) (mixed.prod (volume.restrict (Ioc p.a 0)))
  real : ∀ᵐ k ∂mixed, k ≠ 0 → N (-k) =ᵐ[volume.restrict (Icc p.a 0)]
    fun t => jet (both F) 1 (N k t)

structure Regular (p : Params) (N : Source F) : Prop where
  slices : AEStronglyMeasurable (slices p N) mixed
  integrable : ∀ᵐ k ∂mixed, k ≠ 0 → IntervalIntegrable (N k) volume p.a 0
  real : ∀ᵐ k ∂mixed, k ≠ 0 → N (-k) =ᵐ[volume.restrict (Icc p.a 0)]
    fun t => jet (both F) 1 (N k t)

theorem Regular.of_symmetric (h : LateSelection.Regular p N) : Regular p N :=
  ⟨h.slices,h.integrable,h.real⟩

structure Estimates (p : Params) (lam : ℝ → ℝ) (A : ℝ) (f : Space F p → Source F) : Prop where
  zero : ∃ N z v v₀ v₁ w, Split p lam (f 0) N z v v₀ v₁ w ∧ Base p.Q p.L v v₀ v₁ w
  sub : ∀ u y, ‖u‖ ≤ ball p.Q → ‖y‖ ≤ ball p.Q → ∃ N z v v₀ v₁ w,
    Split p lam (f u - f y) N z v v₀ v₁ w ∧
      Difference p.L A ‖u-y‖ (energy p.Q p.a p.T p.h p.r₀ p.ω p.ρ (raw (u-y))) v v₀ v₁ w

theorem regular_of_joint {N : Source F}
    (hm : AEStronglyMeasurable (Function.uncurry N) (mixed.prod (volume.restrict (Ioc p.a 0))))
    (hi : ∀ᵐ k ∂mixed, k ≠ 0 → IntervalIntegrable (N k) volume p.a 0)
    (hr : ∀ᵐ k ∂mixed, k ≠ 0 → N (-k) =ᵐ[volume.restrict (Icc p.a 0)]
      fun t => jet (both F) 1 (N k t)) :
    Regular p N := by
  let : SecondCountableTopology (J F) :=
    (ModeIntegral.embedding (KernelProfile.both_eq F) F.small.1 1).secondCountableTopology
  let f := Function.curry (hm.mk (Function.uncurry N))
  have h : StronglyMeasurable (slices p f) :=
    GraphMeasurable.strong_timeSlice (g := f) hm.stronglyMeasurable_mk
  have hg : StronglyMeasurable (fun k : ℝ => if k = 0 then slices p N 0 else slices p f k) :=
    StronglyMeasurable.ite (measurableSet_singleton (0:ℝ))
      (stronglyMeasurable_const (b := slices p N 0)) h
  refine ⟨hg.aestronglyMeasurable.congr ?_,hi,hr⟩
  filter_upwards [hi,Measure.ae_ae_of_ae_prod hm.ae_eq_mk] with k hk ha
  by_cases h₀ : k = 0
  · subst k
    simp
  simp only [h₀,ite_false]
  have h' := (intervalIntegrable_iff_integrableOn_Ioc_of_le p.ha.2).mp (hk h₀)
  have heq : N k =ᵐ[volume.restrict (Ioc p.a 0)] f k := ha
  exact Lp.ext (((GraphMeasurable.timeSlice_ae (h'.congr heq)).trans heq.symm).trans
    (GraphMeasurable.timeSlice_ae h').symm)

theorem zero_in_ball (F : Front) (p : Params) : ‖(0 : Space F p)‖ ≤ ball p.Q := by
  rw [norm_zero]
  exact Real.rpow_nonneg (zero_le_one.trans p.w.large) _

theorem regular (S : Problem F p) (e : Estimates p S.lam B f)
    (u : Space F p) (hu : ‖u‖ ≤ ball p.Q) (h : Input p (f u)) : Regular p (f u) := by
  obtain ⟨_,_,_,_,_,_,h₀,_⟩ := e.zero
  obtain ⟨_,_,_,_,_,_,h₁,_⟩ := e.sub u 0 hu (zero_in_ball F p)
  refine regular_of_joint h.joint ?_ h.real
  have hz := Scale.split_integrable (S := S) h₀.bounds h₀.eq
  have hd := Scale.split_integrable (S := S) h₁.bounds h₁.eq
  filter_upwards [hz,hd] with k hz hd
  intro hk
  have hi := (hd hk).add (hz hk)
  simpa only [Pi.sub_apply,sub_add_cancel] using hi

theorem result_sub (S : Problem F p) (hn : Regular p N) (hm : Regular p M) :
    ∀ᵐ k ∂mixed, k ≠ 0 →
      EqOn (readPath (S.result N-S.result M) k)
        (readPath (S.result (N-M)) k) (Icc p.a 0) := by
  filter_upwards [hn.integrable,hm.integrable,ae_neg hn.integrable,ae_neg hm.integrable]
    with k hi hj hi' hj'
  intro hk
  rcases lt_or_gt_of_ne hk with hneg|hpos
  · have hp := neg_pos.mpr hneg
    intro t ht
    have he := S.sub_on N M (-k) hp (hi' hp.ne') (hj' hp.ne') ht
    have h := congrArg (jet (both F) 1) he
    change jet (both F) 1 (S.result N (-k) (p.clamp t)-S.result M (-k) (p.clamp t)) =
      jet (both F) 1 (S.result (N-M) (-k) (p.clamp t)) at h
    rw [map_sub,S.real,S.real,S.real] at h
    exact h
  exact S.sub_on N M k hpos (hi hk) (hj hk)

theorem resolves_rep (S : Problem F p) (h : Regular p N) {u : Space F p}
    (hu : rep u =ᵐ[mixed] S.result N) :
    ∀ᵐ k ∂mixed, ∀ hk : k ≠ 0, Resolves S.ha S.h1 S.hc.thin S.sl hk p.μ
      (N k) 0 (raw u k) := by
  filter_upwards [h.integrable,ae_neg h.integrable,h.real,hu] with k hi hj hr he
  intro hk
  refine S.resolves hk (hi hk) (hj (neg_ne_zero.mpr hk)) (hr hk) ?_ ?_
  · exact Eventually.of_forall fun t => by simp
  intro t _
  rw [raw,he,readPath]

end Gsqg.Plane.RealStrip.Correction

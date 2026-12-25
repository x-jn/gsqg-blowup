module

public import Gsqg.LateOfRaw
public import Gsqg.WaveTrace
public import Gsqg.LateMirror
public import Gsqg.LateLinear
public import Gsqg.LateSourceAggregate

@[expose] public section

/-! # The selected graph on the mixed spectrum

A single family of physical terminal data is used for all sources.
The solution is first obtained on positive frequencies in the graph
of Lemma 4.8, extended in time, and paired with its conjugate. The
zero atom is excluded from both summands.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Gsqg.GraphFront ComplexConjugate
namespace Gsqg.LateSelection

open Weighted (Front both)
open LateSpace (Params J raw rep Valid ae_neg)
open GraphMeasurable (Frequencies TimeL1 timeSlice)
open GraphNegative (jet jet_involutive)
open GraphRegular (canonical tests)
open GraphContinuity (selector)
open Mixed (mixed)

set_option maxHeartbeats 1000000
set_option maxRecDepth 4200

variable {F : Front} {p : Params}

/-- The order-two terminal control only serves to get the order-one
terminal data. It can be taken independently of the physical scale. -/
structure Problem (F : Front) (p : Params) where
  α : ℝ
  ha : 0 < α
  h1 : α < 1
  l : ℝ
  Λ : ℝ
  lam : ℝ → ℝ
  B : ℝ → ℝ
  sl : EvolutionPhysical.Slab p.a p.T p.Q Λ l lam B
  last : 0 < B 0
  R : ℝ
  hR : 0 ≤ R
  hc : GraphEndpoint.Control ha h1 F (1+1) R
  growth : EvolutionGrowth.threshold α ≤ p.Q
  inverse : l⁻¹ ≤ p.Q
  spectral : WaveTrace.Spectral hc (WaveTrace.cutoff α p.Q Λ) p.μ
    (⟨p.a,lam,B,sl,last⟩ : WaveTrace.Strip p.T p.Q Λ l)

abbrev Source (F : Front) := ℝ → ℝ → J F
abbrev Slices (F : Front) (p : Params) := ℝ → TimeL1 p.a 0 (J F)

def slices (p : Params) (N : Source F) : Slices F p :=
  fun k => timeSlice p.a 0 (N k)

def joinMap (p : Params) : C(p.I, Icc p.a (0:ℝ)) where
  toFun t := ⟨max p.a t,le_max_left _ _,max_le p.ha.2 t.property.2⟩
  continuous_toFun := (continuous_const.max continuous_subtypeVal).subtype_mk _

def conjugate : C(J F,J F) :=
  ⟨jet (both F) 1,(jet (both F) 1).continuous⟩

namespace Problem
variable (S : Problem F p) {N M : Source F}

def strip : WaveTrace.Strip p.T p.Q S.Λ S.l := ⟨p.a,S.lam,S.B,S.sl,S.last⟩

def cutoff := WaveTrace.cutoff S.α p.Q S.Λ

def vector (k : ℝ) (hk : 0 < k) : J F :=
  (canonical S.hc S.strip.scene S.cutoff p.w.pos ⟨k,hk⟩).low

def params (k : ℝ) (hk : 0 < k) :=
  StripLinearLow.endpoint S.ha S.h1 S.hc.thin S.sl hk p.μ

theorem params_eq (k : ℝ) (hk : 0 < k) :
    tests S.hc S.strip.scene S.cutoff p.μ = S.params k hk := by
  unfold tests params StripLinearLow.endpoint GraphEndpoint.parameters
  have h : S.strip.scene.strip.stretch 0 = S.l := S.sl.final
  rw [h]
  rfl

theorem datum (k : ℝ) (hk : 0 < k) :
    StripLinearLow.datum S.ha S.h1 S.hc.thin S.sl hk p.μ (S.vector k hk) := by
  have h := GraphRegular.canonical_data S.hc S.strip.scene S.cutoff p.w.pos ⟨k,hk⟩
  rw [S.params_eq k hk] at h
  exact h

def positive (U : Slices F p) (k : Frequencies) : LateSpace.Path F p :=
  (GraphMeasurable.graph S.ha S.h1 S.strip.scene.strip S.sl.join
    (tests S.hc S.strip.scene S.cutoff p.μ)
    (fun r => (canonical S.hc S.strip.scene S.cutoff p.w.pos r).low)
    k (U k)).comp (joinMap p)

def half (U : Slices F p) (k : ℝ) : LateSpace.Path F p :=
  if hk : 0 < k then S.positive U ⟨k,hk⟩ else 0

def paired (U : Slices F p) (k : ℝ) : LateSpace.Path F p :=
  S.half U k + conjugate.comp (S.half U (-k))

def result (N : Source F) := S.paired (slices p N)



theorem positive_measurable {U : Slices F p} (hU : StronglyMeasurable U) :
    StronglyMeasurable (S.positive U) := by
  have h := WaveTrace.measurable S.hc p.w.pos S.hR
    (show WaveTrace.Spectral S.hc S.cutoff p.μ S.strip from S.spectral)
    (N := fun k => U k) (hU.comp_measurable measurable_subtypeVal)
  exact (ContinuousMap.continuous_precomp (Z := J F) (joinMap p)).comp_stronglyMeasurable h

theorem half_measurable {U : Slices F p} (hU : StronglyMeasurable U) :
    StronglyMeasurable (S.half U) := by
  exact StronglyMeasurable.dite (s := Ioi (0:ℝ)) (S.positive_measurable hU)
    (g := fun _ => 0) stronglyMeasurable_const measurableSet_Ioi

theorem paired_measurable {U : Slices F p} (hU : StronglyMeasurable U) :
    StronglyMeasurable (S.paired U) := by
  have h := S.half_measurable hU
  exact h.add ((ContinuousMap.continuous_postcomp (X := p.I)
    (conjugate (F := F))).comp_stronglyMeasurable (h.comp_measurable measurable_neg))

theorem measurable (hN : AEStronglyMeasurable (slices p N) mixed) :
    AEStronglyMeasurable (S.result N) mixed := by
  refine (S.paired_measurable hN.stronglyMeasurable_mk).aestronglyMeasurable.congr ?_
  have he : S.half (slices p N) =ᵐ[mixed] S.half (hN.mk (slices p N)) := by
    filter_upwards [hN.ae_eq_mk] with k hk
    unfold half positive
    split
    · simp only [hk]
    rfl
  filter_upwards [he,ae_neg he] with k hk hl
  rw [result,paired,paired,hk,hl]

theorem zero (N : Source F) : S.result N 0 = 0 := by
  apply ContinuousMap.ext
  intro t
  simp [result,paired,half,conjugate]

theorem real (N : Source F) (k : ℝ) (t : p.I) :
    jet (both F) 1 (S.result N (-k) t) = S.result N k t := by
  simp only [result,paired,neg_neg,add_apply,ContinuousMap.comp_apply]
  change jet (both F) 1 (_ + jet (both F) 1 _) = _ + jet (both F) 1 _
  rw [map_add,jet_involutive,add_comm]

theorem half_join (N : Source F) (k : ℝ) (t : p.I) :
    S.half (slices p N) k (p.join t) = S.half (slices p N) k t := by
  have he : joinMap p (p.join t) = joinMap p t := by
    apply Subtype.ext
    change max p.a (max p.a (t:ℝ)) = max p.a (t:ℝ)
    rw [max_eq_right (le_max_left _ _)]
  unfold half
  split
  · unfold positive
    erw [ContinuousMap.comp_apply,ContinuousMap.comp_apply,he]
    rfl
  rfl

theorem extend (N : Source F) (k : ℝ) (t : p.I) :
    S.result N k (p.join t) = S.result N k t := by
  simp only [result,paired,add_apply,ContinuousMap.comp_apply,S.half_join]



theorem positive_eq (N : Source F) (k : ℝ) (hk : 0 < k)
    (hn : IntervalIntegrable (N k) volume p.a 0) (t : p.I) :
    S.result N k t = selector S.ha S.h1 (S.sl.coeff hk) hn S.sl.join
      (S.vector k hk) (S.params k hk) k (max p.a t) := by
  have he := GraphRegular.graph_representative S.hc S.strip.scene
    S.cutoff p.w.pos (⟨k,hk⟩ : Frequencies) (g := N k) hn (joinMap p t)
  rw [← S.params_eq k hk]
  have hr : S.result N k t = S.positive (slices p N) ⟨k,hk⟩ t := by
    have hh := not_lt.mpr (neg_nonpos.mpr hk.le)
    simp [result,paired,half,hk,hh,conjugate]
  rw [hr]
  exact he

theorem positive_on (N : Source F) (k : ℝ) (hk : 0 < k)
    (hn : IntervalIntegrable (N k) volume p.a 0) :
    EqOn (LateContraction.readPath (S.result N) k)
      (selector S.ha S.h1 (S.sl.coeff hk) hn S.sl.join
        (S.vector k hk) (S.params k hk) k) (Icc p.a 0) := by
  intro t ht
  rw [LateContraction.readPath,S.positive_eq N k hk hn]
  have h : (p.clamp t : ℝ) = t := by
    change max p.a (min t 0) = t
    rw [min_eq_left ht.2,max_eq_right ht.1]
  rw [h,max_eq_right ht.1]



theorem sub_on (N M : Source F) (k : ℝ) (hk : 0 < k)
    (hn : IntervalIntegrable (N k) volume p.a 0)
    (hm : IntervalIntegrable (M k) volume p.a 0) :
    EqOn (LateContraction.readPath (S.result N-S.result M) k)
      (LateContraction.readPath (S.result (N-M)) k) (Icc p.a 0) := by
  intro t ht
  change LateContraction.readPath (S.result N) k t -
    LateContraction.readPath (S.result M) k t = _
  rw [S.positive_on N k hk hn ht,S.positive_on M k hk hm ht,
    S.positive_on (N-M) k hk (hn.sub hm) ht]
  exact LateLinear.selector_sub S.ha S.h1 (S.sl.coeff hk) S.sl.join
    (S.vector k hk) (S.params k hk) k hn hm ht

end Problem

/-- Conditions on the total source. Positive and negative spectra
meet only through the conjugation law. The mirror law is imposed
before the horizontal derivative in the graph equation. -/
structure Regular (p : Params) (N : Source F) : Prop where
  slices : AEStronglyMeasurable (slices p N) mixed
  integrable : ∀ᵐ k ∂mixed, k ≠ 0 → IntervalIntegrable (N k) volume p.a 0
  real : ∀ᵐ k ∂mixed, k ≠ 0 → N (-k) =ᵐ[volume.restrict (Icc p.a 0)]
    fun t => jet (both F) 1 (N k t)
  even : ∀ᵐ k ∂mixed, 0 < k → ∀ᵐ t ∂volume.restrict (Icc p.a 0),
    WaveSymmetry.sigma F 1 (jet (both F) 1 (N k t)) = -N k t

namespace Problem
open LateContraction (readPath Resolves)
open GraphDuhamel (constant)
variable (S : Problem F p) {N M : Source F}

theorem mirror {k : ℝ} (hk : 0 < k)
    (hn : IntervalIntegrable (N k) volume p.a 0)
    (he : ∀ᵐ t ∂volume.restrict (Icc p.a 0),
      WaveSymmetry.sigma F 1 (jet (both F) 1 (N k t)) = -N k t)
    (t : p.I) :
    WaveSymmetry.sigma F 1 (S.result N (-k) t) = S.result N k t := by
  have hm := LateMirror.mirror S.ha S.h1 S.hc.thin S.sl hk S.growth S.inverse p.μ p.w.pos.le
    (S.vector k hk) (S.datum k hk) hn (he.mono fun s h => (LateMirror.input_iff 1 _).mp h)
  have hr : S.result N (-k) t = jet (both F) 1 (S.result N k t) := by
    rw [← S.real N k t,jet_involutive]
  rw [hr,S.positive_eq N k hk hn]
  exact hm _ ⟨le_max_left _ _,max_le p.ha.2 t.property.2⟩

theorem valid (h : Regular p N) :
    ∀ᵐ k ∂mixed, Valid k (S.result N k) (S.result N (-k)) := by
  filter_upwards [h.integrable,h.even,ae_neg h.integrable,ae_neg h.even]
    with k hi he hi' he'
  refine ⟨fun h t => by rw [h,S.zero]; rfl,S.real N k,?_,S.extend N k⟩
  intro t
  rcases lt_trichotomy 0 k with hk|hk|hk
  · exact S.mirror hk (hi hk.ne') (he hk) t
  · subst k
    rw [neg_zero,S.zero,zero_apply,map_zero]
  have hn := neg_pos.mpr hk
  have hm := S.mirror hn (hi' hn.ne') (he' hn) t
  rw [neg_neg] at hm
  have hu : S.result N (-k) t = jet (both F) 1 (S.result N k t) := by
    rw [← S.real N k t,jet_involutive]
  rw [hu,LateMirror.commute,hm,S.real]

theorem result_sub (hn : Regular p N) (hm : Regular p M) :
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



theorem positive_congr {k : ℝ} (hk : 0 < k)
    (hn : IntervalIntegrable (N k) volume p.a 0) {g : ℝ → J F}
    (he : N k =ᵐ[volume.restrict (Icc p.a 0)] g) :
    ∃ hg : IntervalIntegrable g volume p.a 0, EqOn (readPath (S.result N) k)
      (selector S.ha S.h1 (S.sl.coeff hk) hg S.sl.join
        (S.vector k hk) (S.params k hk) k) (Icc p.a 0) := by
  have he' := ae_mono (Measure.restrict_mono Ioc_subset_Icc_self (le_refl volume)) he
  have hg : IntervalIntegrable g volume p.a 0 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le p.ha.2] at hn ⊢
    exact hn.congr he'
  exact ⟨hg,(S.positive_on N k hk hn).trans (GraphRegular.selector_ae S.ha S.h1
    (S.sl.coeff hk) S.sl.join _ _ _ hn hg he')⟩

theorem resolves {k : ℝ} (hk : k ≠ 0)
    (hn : IntervalIntegrable (N k) volume p.a 0)
    (hn' : IntervalIntegrable (N (-k)) volume p.a 0)
    (hr : N (-k) =ᵐ[volume.restrict (Icc p.a 0)] fun t => jet (both F) 1 (N k t))
    {V g : ℝ → J F} {z : ℝ → ℂ}
    (he : N k =ᵐ[volume.restrict (Icc p.a 0)] fun t => V t + constant F (z t))
    (hg : EqOn g (readPath (S.result N) k) (Icc p.a 0)) :
    Resolves S.ha S.h1 S.hc.thin S.sl hk p.μ V z g := by
  have hp := abs_pos.mpr hk
  refine ⟨S.vector |k| hp, S.datum |k| hp, ?_⟩
  by_cases hk' : 0 < k
  · rw [ite_eq_left hk']
    obtain ⟨h,e⟩ := S.positive_congr hk' hn
      (g := V + fun t => constant F (z t)) he
    refine ⟨h,hg.trans ?_⟩
    change EqOn _ (StripLinearHigh.graph S.ha S.h1 S.hc.thin S.sl hp p.μ
      (S.vector |k| hp) h) _
    revert hp
    rw [abs_of_pos hk']
    exact fun _ => e
  rw [ite_eq_right hk']
  have hneg := lt_of_le_of_ne (le_of_not_gt hk') hk
  have hpo := neg_pos.mpr hneg
  have hv : N (-k) =ᵐ[volume.restrict (Icc p.a 0)]
      StripLinearHigh.reflect V + fun t => constant F (StripLinearHigh.scalar z t) := by
    filter_upwards [hr,he] with t hr he
    rw [hr,he,map_add,StripLinearHigh.constant_jet]
    rfl
  obtain ⟨h,e⟩ := S.positive_congr hpo hn' hv
  refine ⟨h,hg.trans ?_⟩
  intro t ht
  have heq := congrArg (jet (both F) 1) (e ht)
  rw [readPath,S.real] at heq
  change _ = StripLinearHigh.reflect (StripLinearHigh.graph S.ha S.h1 S.hc.thin S.sl hp p.μ
    (S.vector |k| hp) h) t
  revert hp
  rw [abs_of_neg hneg]
  exact fun _ => heq



theorem resolves_rep (h : Regular p N) {u : LateSpace.Space F p}
    (hu : rep u =ᵐ[mixed] S.result N) :
    ∀ᵐ k ∂mixed, ∀ hk : k ≠ 0, Resolves S.ha S.h1 S.hc.thin S.sl hk p.μ
      (N k) 0 (raw u k) := by
  filter_upwards [h.integrable,ae_neg h.integrable,h.real,hu] with k hi hj hr he
  intro hk
  refine S.resolves hk (hi hk) (hj (neg_ne_zero.mpr hk)) (hr hk) ?_ ?_
  · exact Eventually.of_forall fun t => by simp
  intro t _
  rw [raw,he,readPath]

end Problem

theorem regular_of_joint {N : Source F}
    (hm : AEStronglyMeasurable (Function.uncurry N) (mixed.prod (volume.restrict (Ioc p.a 0))))
    (hi : ∀ᵐ k ∂mixed, k ≠ 0 → IntervalIntegrable (N k) volume p.a 0)
    (hr : ∀ᵐ k ∂mixed, k ≠ 0 → N (-k) =ᵐ[volume.restrict (Icc p.a 0)]
      fun t => jet (both F) 1 (N k t))
    (he : ∀ᵐ k ∂mixed, 0 < k → ∀ᵐ t ∂volume.restrict (Icc p.a 0),
      WaveSymmetry.sigma F 1 (jet (both F) 1 (N k t)) = -N k t) :
    Regular p N := by
  let : SecondCountableTopology (J F) :=
    (ModeIntegral.embedding (KernelProfile.both_eq F) F.small.1 1).secondCountableTopology
  let f := Function.curry (hm.mk (Function.uncurry N))
  have h : StronglyMeasurable (slices p f) :=
    GraphMeasurable.strong_timeSlice (g := f) hm.stronglyMeasurable_mk
  have hg : StronglyMeasurable (fun k : ℝ => if k = 0 then slices p N 0 else slices p f k) :=
    StronglyMeasurable.ite (measurableSet_singleton (0:ℝ))
      (stronglyMeasurable_const (b := slices p N 0)) h
  refine ⟨hg.aestronglyMeasurable.congr ?_,hi,hr,he⟩
  filter_upwards [hi,Measure.ae_ae_of_ae_prod hm.ae_eq_mk] with k hk ha
  by_cases h₀ : k = 0
  · subst k
    simp
  simp only [h₀,ite_false]
  have h' := (intervalIntegrable_iff_integrableOn_Ioc_of_le p.ha.2).mp (hk h₀)
  have heq : N k =ᵐ[volume.restrict (Ioc p.a 0)] f k := ha
  exact Lp.ext (((GraphMeasurable.timeSlice_ae (h'.congr heq)).trans heq.symm).trans
    (GraphMeasurable.timeSlice_ae h').symm)

section Physical

open StripLinearLow (Raw tiny Ready)
open StripLinearSplit (SourceJets)
open GraphDuhamel (constant)
open EvolutionFrozen (scaleQ radius)
open LateContraction (readPath Resolves ball)
open LateSpace (Space)

variable {S : Problem F p} {Z C A b c₀ : ℝ}

structure Scale (S : Problem F p) (Z C A b c₀ : ℝ) : Prop where
  ready : Ready S.ha S.h1 S.hc.thin Z C A c₀ p.L S.l p.n₆
  large : StripLinearSplit.Large F S.ha S.h1 A b p.L
  strip : StripLinearHigh.Strip p.a p.Q p.T S.l A p.ρ
  power : EvolutionEstimates.cost (EvolutionSelected.degree S.α S.Λ) 1 ≤ p.n₆
  jet : StripLinearSplit.required S.α S.Λ p.n₆ ≤ p.n₇
  bound : 1 ≤ C
  rate : 0 ≤ Z
  time : c₀ ∈ Ioc (0:ℝ) 1
  low : 0 < b
  lower : b ≤ S.l
  q : p.Q = scaleQ p.L
  mu : p.μ = (p.L^40)⁻¹
  stretch : p.h = S.l*p.μ
  duration : p.T = c₀*p.L/p.h
  initial : p.r₀ = (p.L^78)⁻¹
  endpoint : p.ω = p.Q^p.n₆ * radius p.h p.r₀ (-p.T)

namespace Scale
variable (d : Scale S Z C A b c₀)

def price (S : Problem F p) (A b : ℝ) :=
  StripLinearSplit.price (StripLinearSplit.base F S.ha S.h1 A) b

def powerCost (S : Problem F p) :=
  StripLinearHigh.exponent S.α S.Λ p.n₆

variable {v v₀ v₁ w : ℝ → ℝ} {N V : Source F} {z : ℝ → ℝ → ℂ}
    {y : ℝ → LateSpace.Path F p}

include d in
theorem bounds (hzero : y 0 = 0)
    (hctrl : v 0 = 0 ∧ v₀ 0 = 0 ∧ v₁ 0 = 0 ∧ w 0 = 0)
    (hs : ∀ᵐ k ∂mixed, ∀ hk : k ≠ 0,
      Raw p.Q p.μ p.a p.T p.h p.r₀ p.ω (tiny p.L) |k| (v k) (w k) S.lam p.ρ (V k) (z k) ∧
      SourceJets p.Q p.μ p.T p.h p.r₀ p.ω (tiny p.L) |k| (v₀ k) (v₁ k) p.n₇ p.ρ (V k) (z k) ∧
      Resolves S.ha S.h1 S.hc.thin S.sl hk p.μ (V k) (z k) (readPath y k)) :
    StripLinearNorm.Bounds p.Q p.μ p.L p.a p.T p.h p.r₀ p.ω (StripLinearHigh.coeff A C)
      Z (price S A b) (powerCost S) p.n₇ p.ρ (readPath y) v v₀ v₁ w := by
  have hy : ∀ t ∈ Icc p.a 0, readPath y 0 t = 0 := by
    intro t _
    rw [readPath,hzero,zero_apply]
  have sl := S.sl
  have ht := d.strip
  generalize hsl : S.sl = sl' at hs
  clear hsl sl
  have hu := d.endpoint
  have hv := d.duration
  have hh := d.stretch
  have hq := d.q
  have hm := d.mu
  have hr := d.initial
  revert sl'
  rw [hu,hv,hh,hq,hm,hr]
  rw [hv,hh,hq,hm] at ht
  intro sl' hs
  exact LateContraction.bounds_of_selection d.ready d.bound d.time d.low d.lower d.large
    d.power d.jet hy hctrl sl' ht hs



include d in
theorem resolved (hzero : y 0 = 0)
    (hctrl : v 0 = 0 ∧ v₀ 0 = 0 ∧ v₁ 0 = 0 ∧ w 0 = 0)
    (hs : ∀ᵐ k ∂mixed, k ≠ 0 →
      Raw p.Q p.μ p.a p.T p.h p.r₀ p.ω (tiny p.L) |k| (v k) (w k) S.lam p.ρ (V k) (z k) ∧
      SourceJets p.Q p.μ p.T p.h p.r₀ p.ω (tiny p.L) |k| (v₀ k) (v₁ k) p.n₇ p.ρ (V k) (z k))
    (he : ∀ᵐ k ∂mixed, k ≠ 0 → N k =ᵐ[volume.restrict (Icc p.a 0)]
      fun t => V k t + constant F (z k t))
    (hi : ∀ᵐ k ∂mixed, k ≠ 0 → IntervalIntegrable (N k) volume p.a 0)
    (hr : ∀ᵐ k ∂mixed, k ≠ 0 → N (-k) =ᵐ[volume.restrict (Icc p.a 0)]
      fun t => GraphNegative.jet (both F) 1 (N k t))
    (hy : ∀ᵐ k ∂mixed, k ≠ 0 → EqOn (readPath y k) (readPath (S.result N) k) (Icc p.a 0)) :
    StripLinearNorm.Bounds p.Q p.μ p.L p.a p.T p.h p.r₀ p.ω (StripLinearHigh.coeff A C)
      Z (price S A b) (powerCost S) p.n₇ p.ρ (readPath y) v v₀ v₁ w := by
  apply d.bounds hzero hctrl
  filter_upwards [hi,ae_neg hi,hr,hs,he,hy] with k hi hj hr hs he hy
  intro hk
  exact ⟨(hs hk).1,(hs hk).2,S.resolves hk (hi hk) (hj (neg_ne_zero.mpr hk)) (hr hk) (he hk) (hy hk)⟩


theorem split_integrable
    (hs : ∀ᵐ k ∂mixed, k ≠ 0 →
      Raw p.Q p.μ p.a p.T p.h p.r₀ p.ω (tiny p.L) |k| (v k) (w k) S.lam p.ρ (V k) (z k) ∧
      SourceJets p.Q p.μ p.T p.h p.r₀ p.ω (tiny p.L) |k| (v₀ k) (v₁ k) p.n₇ p.ρ (V k) (z k))
    (he : ∀ᵐ k ∂mixed, k ≠ 0 → N k =ᵐ[volume.restrict (Icc p.a 0)]
      fun t => V k t + constant F (z k t)) :
    ∀ᵐ k ∂mixed, k ≠ 0 → IntervalIntegrable (N k) volume p.a 0 := by
  filter_upwards [hs,he] with k hk he
  intro hn
  obtain ⟨h₁,h₂⟩ := (hk hn).1.integrable S.sl (abs_pos.mpr hn) p.w.amp p.radius
  have hi := GraphDuhamel.source_input h₁ h₂
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le p.ha.2] at hi ⊢
  exact hi.congr (ae_mono (Measure.restrict_mono Ioc_subset_Icc_self (le_refl volume)) (he hn).symm)

end Scale
end Physical

section Aggregate

open LateSpace (Space)
open LateContraction (ball)
open LateSourceAggregate (Estimates)

variable {S : Problem F p} {Z C A b c₀ B : ℝ} {f : Space F p → Source F}

structure Input (p : Params) (N : Source F) : Prop where
  joint : AEStronglyMeasurable (Function.uncurry N) (mixed.prod (volume.restrict (Ioc p.a 0)))
  real : ∀ᵐ k ∂mixed, k ≠ 0 → N (-k) =ᵐ[volume.restrict (Icc p.a 0)]
    fun t => jet (both F) 1 (N k t)
  even : ∀ᵐ k ∂mixed, 0 < k → ∀ᵐ t ∂volume.restrict (Icc p.a 0),
    WaveSymmetry.sigma F 1 (jet (both F) 1 (N k t)) = -N k t


theorem zero_in_ball (F : Front) (p : Params) : ‖(0 : Space F p)‖ ≤ ball p.Q := by
  rw [norm_zero]
  exact Real.rpow_nonneg (zero_le_one.trans p.w.large) _

theorem regular (S : Problem F p) (e : Estimates p S.lam B f)
    (u : Space F p) (hu : ‖u‖ ≤ ball p.Q) (h : Input p (f u)) : Regular p (f u) := by
  obtain ⟨_,_,_,_,_,_,h₀,_⟩ := e.zero
  obtain ⟨_,_,_,_,_,_,h₁,_⟩ := e.sub u 0 hu (zero_in_ball F p)
  refine regular_of_joint h.joint ?_ h.real h.even
  have hz := Scale.split_integrable (S := S) h₀.bounds h₀.eq
  have hd := Scale.split_integrable (S := S) h₁.bounds h₁.eq
  filter_upwards [hz,hd] with k hz hd
  intro hk
  have hi := (hd hk).add (hz hk)
  simpa only [Pi.sub_apply,sub_add_cancel] using hi

namespace Scale
variable (d : Scale S Z C A b c₀)

include d in
theorem selected (e : Estimates p S.lam B f)
    (h : ∀ u, ‖u‖ ≤ ball p.Q → Input p (f u)) :
    LateContraction.Selected p (StripLinearHigh.coeff A C) Z (price S A b) B (powerCost S)
      (fun u => S.result (f u)) := by
  have reg := fun u hu => regular S e u hu (h u hu)
  refine ⟨fun u hu => S.measurable (reg u hu).slices,
    fun u hu => S.valid (reg u hu),?_,?_⟩
  · obtain ⟨_,_,v,v₀,v₁,w,h₀,base⟩ := e.zero
    have r := reg 0 (zero_in_ball F p)
    exact ⟨v,v₀,v₁,w,base,d.resolved (S.zero _) h₀.zero h₀.bounds h₀.eq
      r.integrable r.real (Eventually.of_forall fun _ _ _ _ => rfl)⟩
  intro u y hu hy
  obtain ⟨_,_,v,v₀,v₁,w,h₁,diff⟩ := e.sub u y hu hy
  have ru := reg u hu
  have ry := reg y hy
  have hd := split_integrable (S := S) h₁.bounds h₁.eq
  refine ⟨v,v₀,v₁,w,diff,d.resolved ?_ h₁.zero h₁.bounds h₁.eq hd ?_ (S.result_sub ru ry)⟩
  · rw [Pi.sub_apply,S.zero,S.zero,sub_zero]
  filter_upwards [ru.real,ry.real] with k h₁ h₂
  intro hk
  filter_upwards [h₁ hk,h₂ hk] with t ht hu
  simp only [Pi.sub_apply,ht,hu,map_sub]

def cost (S : Problem F p) (A C Z b : ℝ) :=
  LateContraction.cost (StripLinearHigh.coeff A C) Z (price S A b) b

include d in
theorem fixed (e : Estimates p S.lam B f) (hB : 0 ≤ B)
    (h : ∀ u, ‖u‖ ≤ ball p.Q → Input p (f u))
    (small : LateContraction.Small p.L p.Q B (cost S A C Z b) (powerCost S)) :
    ∃! z, ‖z‖ ≤ ball p.Q ∧ rep z =ᵐ[mixed] S.result (f z) := by
  have ht := d.duration
  rw [d.stretch] at ht
  exact LateContraction.st_z d.time d.low d.lower d.rate hB d.mu ht d.initial small
    (d.selected e h)

end Scale
end Aggregate

end Gsqg.LateSelection

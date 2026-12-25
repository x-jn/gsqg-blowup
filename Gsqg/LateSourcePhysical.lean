module

public import Gsqg.LateSourceScale

@[expose] public section

/-!
# Physical representatives for the source terms of Lemma 5.8

Horizontal constants drop out after composition. The untruncated scalar
in T₂ cancels algebraically before any Fourier inversion.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Gsqg.GraphFront Gsqg.CompositionCauchy
namespace Gsqg.LateSourcePhysical
open LateSourceScale
open Mixed (nonzero nonzero_apply)
open StarProduct (synth synth_map)
open VerticalJet (Jet coordCLM)
open Weighted (Front both)
open StripTimes (epsilon nextScale q)
open LateSourceAggregate
open LateSourceParts
open LateSpace (Params Space J raw)
open Mixed (mixed)
open SourceCutoffPrice (Matching Priced Reserve)
open SourceCutoff (Mass)
open StripLinearLow (tiny weight)
open LateContraction (ball energy)

set_option maxRecDepth 6500
set_option maxHeartbeats 760000

variable {F : Front} {p : Params} {f g : Source F} {lam : ℝ → ℝ}
    {l a α d R S D A : ℝ}

section Project

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {u : ℝ → E}

theorem centered (hu : Integrable u mixed) (x : ℝ) :
    synth mixed (nonzero u) x - synth mixed (nonzero u) 0 =
      synth mixed u x - synth mixed u 0 := by
  have hn : Integrable (nonzero u) mixed :=
    hu.indicator ((measurableSet_singleton (0:ℝ)).compl)
  unfold synth
  rw [← integral_sub (Push.integrable_phase (S := fun k => k) hn measurable_id x)
    (Push.integrable_phase (S := fun k => k) hn measurable_id 0),
    ← integral_sub (Push.integrable_phase (S := fun k => k) hu measurable_id x)
    (Push.integrable_phase (S := fun k => k) hu measurable_id 0)]
  apply integral_congr_ae
  filter_upwards with k
  by_cases hk : k = 0
  · simp [hk]
  rw [nonzero_apply u hk]

end Project

section Exterior
open StripSourceResidual (Solution charge output chosen reindex)
open ModeLeibniz (profile)
open StripSourceAverage (Majorant)

variable {G : Majorant} {P : Icc p.a 0 → ℝ → profile F.ε → ℂ}
    {U : ℝ → StripSourceResidual.Space F.ε}

def exterior (F : Front) (p : Params) :=
  output F p.ρ (weight p.T p.h p.r₀ p.ω)

def read (P : Icc p.a 0 → ℝ → profile F.ε → ℂ) : LateSourceScale.Field F p :=
  fun t x y => P t x ⟨y,by rw [← KernelProfile.both_eq F]; exact y.property⟩

theorem coord_reindex {E H : Set ℝ} [CompactSpace E] [CompactSpace H]
    (h : E = H) (u : Jet E 1) (y : H) :
    coordCLM H 1 0 y (reindex h u) =
      coordCLM E 1 0 ⟨y,by rw [h]; exact y.property⟩ u := by
  subst H
  rfl

theorem represents (h : Solution F l p.μ p.T p.h p.r₀ p.ω p.a p.n₇ lam p.ρ G P U) :
    Realizes p (exterior F p G U) (read (F := F) (p := p) P) := by
  let W := weight p.T p.h p.r₀ p.ω
  let H := chosen (F := F) p.ρ W G U
  let e := (reindex (KernelProfile.both_eq F).symm).toContinuousLinearEquiv.toContinuousLinearMap
  have hi (t : Icc p.a 0) : Integrable (nonzero (H t)) mixed :=
    (h.integrable t).indicator ((measurableSet_singleton (0:ℝ)).compl)
  refine ⟨h.joint,fun t => e.integrable_comp (hi t),?_⟩
  intro t x y
  have he (x : ℝ) :
      value (exterior F p G U) t x y =
        coordCLM _ 1 0 y (e (synth mixed (nonzero (H t)) x)) := by
    unfold value
    rw [← synth_map e (hi t)]
    rfl
  rw [he,he,← map_sub,← map_sub,centered (h.integrable t),map_sub,map_sub]
  have hv (x : ℝ) : coordCLM _ 1 0 y (e (synth mixed (H t) x)) = read (F := F) (p := p) P t x y := by
    change coordCLM _ 1 0 y
      (reindex (KernelProfile.both_eq F).symm (synth mixed (H t) x)) = _
    rw [coord_reindex]
    exact h.inverse t x _
  exact congrArg₂ (· - ·) (hv x) (hv 0)

theorem priced (h : Solution F l p.μ p.T p.h p.r₀ p.ω p.a p.n₇ lam p.ρ G P U)
    (hQ : p.Q = q l) (hL : p.L = nextScale l)
    (hv : Mass (charge l G) D) : Priced p lam (exterior F p G U) 0 D := by
  refine ⟨_,hv,?_⟩
  filter_upwards with k
  intro _
  rw [hQ,hL]
  exact h.raw k

theorem exterior_residual (r : Reserve p l)
    (hQ : p.Q = q l) (hL : p.L = nextScale l)
    (hv : Mass (charge l G) (epsilon l/64))
    (h : ∃ U, Solution F l p.μ p.T p.h p.r₀ p.ω p.a p.n₇ lam p.ρ G P U) :
    Initial p lam (read (F := F) (p := p) P) := by
  obtain ⟨U,hu⟩ := h
  exact ⟨_,represents hu,common_residual r hL (div_le_self (Real.exp_pos _).le
    (by norm_num)) (priced hu hQ hL hv)⟩

theorem exterior_difference (r : Reserve p l)
    (hQ : p.Q = q l) (hL : p.L = nextScale l) (hd : 0 ≤ d)
    (hv : Mass (charge l G) (epsilon l*d))
    (h : ∃ U, Solution F l p.μ p.T p.h p.r₀ p.ω p.a p.n₇ lam p.ρ G P U) :
    Change p lam (read (F := F) (p := p) P) d := by
  obtain ⟨U,hu⟩ := h
  exact ⟨_,represents hu,common_difference r hd le_rfl (priced hu hQ hL hv)⟩

end Exterior

section Assembly

theorem initial_source {r₁ r₂ r₃ r₄ r₅ r₆ r₇ : LateSourceScale.Field F p}
    (hl : ∀ s ∈ Icc p.a (-p.T), 0 ≤ lam s)
    (hf : Realizes p f (r₁+r₂+r₃+r₄+r₅+r₆+r₇))
    (h₁ : Initial p lam r₁) (h₂ : Initial p lam r₂) (h₃ : Initial p lam r₃)
    (h₄ : Initial p lam r₄) (h₅ : Initial p lam r₅)
    (h₆ : Initial p lam r₆) (h₇ : Initial p lam r₇) : Origin p lam f := by
  obtain ⟨_,g₁,b₁⟩ := h₁
  obtain ⟨_,g₂,b₂⟩ := h₂
  obtain ⟨_,g₃,b₃⟩ := h₃
  obtain ⟨_,g₄,b₄⟩ := h₄
  obtain ⟨_,g₅,b₅⟩ := h₅
  obtain ⟨_,g₆,b₆⟩ := h₆
  obtain ⟨_,g₇,b₇⟩ := h₇
  have h := (((((g₁.add g₂).add g₃).add g₄).add g₅).add g₆).add g₇
  exact seven hl (hf.agrees h) b₁ b₂ b₃ b₄ b₅ b₆ b₇

theorem change_source {r₁ r₃ r₄₅ r₆ : LateSourceScale.Field F p}
    {t₂ : Source F} {u v : Space F p}
    (hl : ∀ s ∈ Icc p.a (-p.T), 0 ≤ lam s) (hA : 0 ≤ A)
    (hf : Realizes p f (r₁+r₃+r₄₅+r₆))
    (h₁ : First p lam r₁ A (u-v)) (h₂ : Remainder p lam t₂ ‖u-v‖)
    (h₃ : Change p lam r₃ ‖u-v‖) (h₄ : Change p lam r₄₅ ‖u-v‖)
    (h₆ : Change p lam r₆ ‖u-v‖) :
    ∃ N z w w₀ w₁ j, Split p lam (t₂ + f) N z w w₀ w₁ j ∧
      LateContraction.Difference p.L (A+2) ‖u-v‖ (direction (u-v)) w w₀ w₁ j := by
  obtain ⟨_,g₁,b₁⟩ := h₁
  obtain ⟨_,g₃,b₃⟩ := h₃
  obtain ⟨_,g₄,b₄⟩ := h₄
  obtain ⟨_,g₆,b₆⟩ := h₆
  refine six hA hl ?_ b₁ h₂ b₃ b₄ b₆
  filter_upwards [hf.agrees (((g₁.add g₃).add g₄).add g₆)] with k hk
  intro he
  filter_upwards [hk he] with s hs
  simp only [Pi.add_apply,hs]
  abel

/-- Potentials for the origin and difference identities of (5.18).
Only the integrable part enters this definition. -/
structure Terms (p : Params) (lam : ℝ → ℝ) (A : ℝ)
    (U : Space F p → LateSourceScale.Field F p) : Prop where
  base : ∃ r₁ r₂ r₃ r₄ r₅ r₆ r₇,
    U 0 = r₁+r₂+r₃+r₄+r₅+r₆+r₇ ∧
    Initial p lam r₁ ∧ Initial p lam r₂ ∧ Initial p lam r₃ ∧ Initial p lam r₄ ∧
    Initial p lam r₅ ∧ Initial p lam r₆ ∧ Initial p lam r₇
  change : ∀ u v : Space F p, ‖u‖ ≤ ball p.Q → ‖v‖ ≤ ball p.Q →
    ∃ t₁ t₃ t₄₅ t₆, U u - U v = t₁+t₃+t₄₅+t₆ ∧ First p lam t₁ A (u-v) ∧
      Change p lam t₃ ‖u-v‖ ∧ Change p lam t₄₅ ‖u-v‖ ∧ Change p lam t₆ ‖u-v‖

def source (ha : 0 < α) (h1 : α < 1) (hd : 8 ≤ d) (lam : ℝ → ℝ)
    (R : Space F p → Source F) (u : Space F p) : Source F :=
  discrepancy ha h1 hd lam u + R u

theorem st_src (ha : 0 < α) (h1 : α < 1) (hd : 8 ≤ d)
    {R : Space F p → Source F} {U : Space F p → LateSourceScale.Field F p}
    (hl : ∀ s ∈ Icc p.a (-p.T), 0 ≤ lam s) (hA : 0 ≤ A)
    (hR : ∀ u, ‖u‖ ≤ ball p.Q → Realizes p (R u) (U u))
    (h : Terms p lam A U)
    (hT : ∀ u v : Space F p, Remainder p lam
      (discrepancy ha h1 hd lam u - discrepancy ha h1 hd lam v) ‖u-v‖) :
    Origin p lam (source ha h1 hd lam R 0) ∧
    Estimates p lam (A+2) (source ha h1 hd lam R) := by
  have hz : ‖(0 : Space F p)‖ ≤ ball p.Q := by
    rw [norm_zero]
    exact Real.rpow_nonneg (zero_le_one.trans p.w.large) _
  have h₀ : Origin p lam (source ha h1 hd lam R 0) := by
    obtain ⟨_,_,_,_,_,_,_,he,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := h.base
    have hf := hR 0 hz
    rw [he] at hf
    obtain ⟨N,z,v,v₀,v₁,w,hs,hv,hw⟩ :=
      initial_source hl hf h₁ h₂ h₃ h₄ h₅ h₆ h₇
    refine ⟨_,_,_,_,_,_,hs.congr ?_,hv,hw⟩
    have hr := LateSpace.raw_sub (0 : Space F p) 0
    simp only [sub_self] at hr
    filter_upwards [hr] with k hk
    intro _
    filter_upwards with t
    simp only [source,Pi.add_apply,discrepancy,hk t,map_zero,zero_add]
  refine ⟨h₀,h₀.base,?_⟩
  intro u v hu hv
  obtain ⟨_,_,_,_,he,h₁,h₃,h₄,h₆⟩ := h.change u v hu hv
  have hf := (hR u hu).sub (hR v hv)
  rw [he] at hf
  unfold source
  rw [add_sub_add_comm]
  exact change_source hl hA hf h₁ (hT u v) h₃ h₄ h₆

end Assembly

/-- The four integrable potentials in the physical source. -/
structure Potential (F : Front) (p : Params) where
  linear : LateSourceScale.Field F p
  quadratic : Space F p → LateSourceScale.Field F p
  shear : Space F p → LateSourceScale.Field F p
  exterior : Space F p → LateSourceScale.Field F p

namespace Potential
variable (u : Potential F p)

def total (z : Space F p) : LateSourceScale.Field F p :=
  u.linear + u.quadratic z + u.shear z + u.exterior z

structure Quadratic (p : Params) (lam : ℝ → ℝ) (A : ℝ) (u : Potential F p) : Prop where
  wave : ∃ r₄ r₅, u.quadratic 0 = r₄+r₅ ∧ Initial p lam r₄ ∧ Initial p lam r₅
  difference : ∀ x y : Space F p, ‖x‖ ≤ ball p.Q → ‖y‖ ≤ ball p.Q →
    ∃ t₁ t₃, u.quadratic x - u.quadratic y = t₁+t₃ ∧ First p lam t₁ A (x-y) ∧
      Change p lam t₃ ‖x-y‖

structure Transport (p : Params) (lam : ℝ → ℝ) (u : Potential F p) : Prop where
  wave : ∃ r₁ r₂ r₃, u.linear + u.shear 0 = r₁+r₂+r₃ ∧
    Initial p lam r₁ ∧ Initial p lam r₂ ∧ Initial p lam r₃
  difference : ∀ x y : Space F p, ‖x‖ ≤ ball p.Q → ‖y‖ ≤ ball p.Q →
    Change p lam (u.shear x - u.shear y) ‖x-y‖

structure Exterior (p : Params) (lam : ℝ → ℝ) (u : Potential F p) : Prop where
  wave : ∃ r₆ r₇, u.exterior 0 = r₆+r₇ ∧ Initial p lam r₆ ∧ Initial p lam r₇
  difference : ∀ x y : Space F p, ‖x‖ ≤ ball p.Q → ‖y‖ ≤ ball p.Q →
    Change p lam (u.exterior x - u.exterior y) ‖x-y‖

theorem terms (hq : Quadratic p lam A u) (ht : Transport p lam u)
    (he : Exterior p lam u) : Terms p lam A u.total := by
  constructor
  · obtain ⟨a,b,c,habc,ha,hb,hc⟩ := ht.wave
    obtain ⟨d,e,hde,hd,he'⟩ := hq.wave
    obtain ⟨f,g,hfg,hf,hg⟩ := he.wave
    refine ⟨a,b,c,d,e,f,g,?_,ha,hb,hc,hd,he',hf,hg⟩
    unfold total
    rw [← habc,hde,hfg]
    abel
  intro x y hx hy
  obtain ⟨a,b,hab,ha,hb⟩ := hq.difference x y hx hy
  refine ⟨a,b,_,_,?_,ha,hb,ht.difference x y hx hy,he.difference x y hx hy⟩
  unfold total
  rw [← hab]
  abel

end Potential

end Gsqg.LateSourcePhysical

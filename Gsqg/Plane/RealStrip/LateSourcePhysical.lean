module

public import Gsqg.LateSourcePhysical
public import Gsqg.Plane.RealStrip.LateSourceScale
public import Gsqg.Plane.RealStrip.LateSourceAggregate

@[expose] public section

/-! # Physical representatives and source estimates for real graphs -/

noncomputable section
open Set Filter MeasureTheory
open scoped Gsqg.GraphFront
namespace Gsqg.Plane.RealStrip.LateSourcePhysical

open Weighted (Front both)
open LateSpace (Params J)
open Correction (Space raw)

open Gsqg.LateSourceAggregate (Source Split Remainder)
open Gsqg.LateSourceScale (Realizes Origin Initial Change)
open Gsqg.Plane.RealStrip.LateSourceScale (First six direction)
open Gsqg.Plane.RealStrip.LateSourceParts (discrepancy)
open Correction (Estimates)
open LateContraction (ball)

export Gsqg.LateSourcePhysical
  (centered exterior read coord_reindex represents priced exterior_residual
    exterior_difference initial_source)

set_option maxRecDepth 6500
set_option maxHeartbeats 760000

variable {F : Front} {p : Params} {f : Source F} {lam : ℝ → ℝ} {α d A : ℝ}

section Assembly

theorem change_source {r₁ r₃ r₄₅ r₆ : Gsqg.LateSourceScale.Field F p}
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
    (U : Space F p → Gsqg.LateSourceScale.Field F p) : Prop where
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
    {R : Space F p → Source F} {U : Space F p → Gsqg.LateSourceScale.Field F p}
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
    have hr := Correction.raw_sub (0 : Space F p) 0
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
  linear : Gsqg.LateSourceScale.Field F p
  quadratic : Space F p → Gsqg.LateSourceScale.Field F p
  shear : Space F p → Gsqg.LateSourceScale.Field F p
  exterior : Space F p → Gsqg.LateSourceScale.Field F p

namespace Potential
variable (u : Potential F p)

def total (z : Space F p) : Gsqg.LateSourceScale.Field F p :=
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

end Gsqg.Plane.RealStrip.LateSourcePhysical

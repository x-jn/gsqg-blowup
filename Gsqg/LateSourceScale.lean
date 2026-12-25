module

public import Gsqg.LateSourceParts
public import Gsqg.StripSourceResidual

@[expose] public section

/-!
# Lemma 5.8 on the physical time slab

Assemble the source terms at the origin and the six difference terms.
The two shear terms use a joint representative. Projection in the last
term is applied to the completed exterior composition.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Gsqg.GraphFront
namespace Gsqg.LateSourceScale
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

def Origin (p : Params) (lam : ℝ → ℝ) (f : Source F) : Prop :=
  ∃ N z v v₀ v₁ w, Split p lam f N z v v₀ v₁ w ∧
    Mass (v+v₀+v₁) (p.Q^(-(1/6):ℝ)) ∧ Mass w (early p)

theorem seven {r₁ r₂ r₃ r₄ r₅ r₆ r₇ : Source F}
    (hl : ∀ s ∈ Icc p.a (-p.T), 0 ≤ lam s)
    (he : Agrees p f (r₁+r₂+r₃+r₄+r₅+r₆+r₇))
    (h₁ : Residual p lam r₁) (h₂ : Residual p lam r₂) (h₃ : Residual p lam r₃)
    (h₄ : Residual p lam r₄) (h₅ : Residual p lam r₅)
    (h₆ : Residual p lam r₆) (h₇ : Residual p lam r₇) : Origin p lam f := by
  refine base_strong ![r₁,r₂,r₃,r₄,r₅,r₆,r₇] ?_ hl ?_
  · simpa [Fin.sum_univ_succ,add_assoc] using he
  intro i
  fin_cases i <;> assumption

theorem Origin.base (h : Origin p lam f) :
    ∃ N z v v₀ v₁ w, Split p lam f N z v v₀ v₁ w ∧ LateContraction.Base p.Q p.L v v₀ v₁ w := by
  obtain ⟨N,z,v,v₀,v₁,w,hs,hv,hw⟩ := h
  exact ⟨_,_,_,_,_,_,hs,LateContraction.Cap.of_mass hv,
    LateContraction.Cap.early (zero_le_one.trans p.hL) (LateContraction.Cap.of_mass hw)⟩

def direction (u : Space F p) := energy p.Q p.a p.T p.h p.r₀ p.ω p.ρ (raw u)

/-- The six terms with one joint estimate for T₄ and T₅. -/
theorem six {t₁ t₂ t₃ t₄₅ t₆ : Source F} {u v : Space F p} (hA : 0 ≤ A)
    (hl : ∀ s ∈ Icc p.a (-p.T), 0 ≤ lam s)
    (he : Agrees p f (t₁+t₂+t₃+t₄₅+t₆))
    (h₁ : Leading p lam t₁ A ‖u-v‖ (direction (u-v)))
    (h₂ : Remainder p lam t₂ ‖u-v‖) (h₃ : Remainder p lam t₃ ‖u-v‖)
    (h₄ : Remainder p lam t₄₅ ‖u-v‖) (h₆ : Remainder p lam t₆ ‖u-v‖) :
    ∃ N z w w₀ w₁ j, Split p lam f N z w w₀ w₁ j ∧
      LateContraction.Difference p.L (A+2) ‖u-v‖ (direction (u-v)) w w₀ w₁ j := by
  refine difference (by norm_num : (4:ℕ) ≤ 5) (LateContraction.energy_nonneg (u-v))
    hA (norm_nonneg _) ![t₂,t₃,t₄₅,t₆] ?_ hl h₁ ?_
  · simpa [Fin.sum_univ_succ,add_assoc] using he
  intro i
  fin_cases i <;> assumption

/-- A physical potential on the closed interval. -/
abbrev Field (F : Front) (p : Params) := Icc p.a 0 → ℝ → both F → ℂ

/-- A coefficient represents its physical potential modulo a function
independent of the horizontal coordinate. -/
structure Realizes (p : Params) (f : Source F) (U : Field F p) : Prop where
  joint : Joint p f
  integrable : ∀ t : Icc p.a 0, Integrable (fun k => f k t) mixed
  values : ∀ t : Icc p.a 0, ∀ x y,
    value f t x y - value f t 0 y = U t x y - U t 0 y

namespace Realizes
variable {U V : Field F p}

theorem add (hf : Realizes p f U) (hg : Realizes p g V) :
    Realizes p (f+g) (U+V) := by
  refine ⟨hf.joint.add hg.joint,fun t => (hf.integrable t).add (hg.integrable t),?_⟩
  intro t x y
  have he (x : ℝ) : value (f+g) t x y = value f t x y + value g t x y := by
    simp only [value,StarProduct.synth,Pi.add_apply,smul_add]
    rw [integral_add (Push.integrable_phase (S := fun k => k) (hf.integrable t) measurable_id x)
      (Push.integrable_phase (S := fun k => k) (hg.integrable t) measurable_id x),map_add]
  simp only [he,Pi.add_apply]
  linear_combination hf.values t x y + hg.values t x y

theorem sub (hf : Realizes p f U) (hg : Realizes p g V) :
    Realizes p (f-g) (U-V) := by
  refine ⟨hf.joint.sub hg.joint,fun t => (hf.integrable t).sub (hg.integrable t),?_⟩
  intro t x y
  have he (x : ℝ) : value (f-g) t x y = value f t x y - value g t x y := by
    simp only [value,StarProduct.synth,Pi.sub_apply,smul_sub]
    rw [integral_sub (Push.integrable_phase (S := fun k => k) (hf.integrable t) measurable_id x)
      (Push.integrable_phase (S := fun k => k) (hg.integrable t) measurable_id x),map_sub]
  simp only [he,Pi.sub_apply]
  linear_combination hf.values t x y - hg.values t x y

theorem agrees (hf : Realizes p f U) (hg : Realizes p g U) :
    Agrees p f g := by
  have h : Same p f g := Same.of_values (fun t ht => hf.integrable ⟨t,ht⟩)
    (fun t ht => hg.integrable ⟨t,ht⟩) (fun t ht x y =>
      (hf.values ⟨t,ht⟩ x y).trans (hg.values ⟨t,ht⟩ x y).symm)
  exact h.joint hf.joint hg.joint

end Realizes

def Initial (p : Params) (lam : ℝ → ℝ) (U : Field F p) : Prop :=
  ∃ f, Realizes p f U ∧ Residual p lam f

def Change (p : Params) (lam : ℝ → ℝ) (U : Field F p) (d : ℝ) : Prop :=
  ∃ f, Realizes p f U ∧ Remainder p lam f d

def First (p : Params) (lam : ℝ → ℝ) (U : Field F p) (A : ℝ) (u : Space F p) : Prop :=
  ∃ f, Realizes p f U ∧ Leading p lam f A ‖u‖ (direction u)

end Gsqg.LateSourceScale

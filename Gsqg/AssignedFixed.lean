module

public import Gsqg.AssignedExterior
public import Gsqg.StripInactive

@[expose] public section

/-!
# Two uses of the projected field in the construction of §6

The map at an arbitrary input needs a continuous field, provided by the
projection. Recovery of the true field is required only in the induction.
Here the old-strip bound uses half the physical plateau radius, exactly as
in the induction with the projected matrix tests.
-/

noncomputable section
namespace Gsqg.AssignedFixed
open Set Real Filter MovingFrame Outer AssignedExterior
open StripSpace StripSpace.Parameters StripSource
open scoped Topology

set_option maxRecDepth 12000

variable {α b C c CM CV γ Cρ : ℝ} {ρ : ℝ → ℝ}

/-- The actual scale of the cutoff in the moving frame. -/
def cutoff (α b CM : ℝ) (j : ℕ) :=
  Scales.D α b j / (100 * Scales.Q b (j+1)^CM)

/-- The projected family exists on the entire space before the fixed
point argument. Its topology records every spatial derivative. -/
theorem project (hα : 0 < α) (h1 : α < 1) (hCM : 0 ≤ CM)
    (hρ : HeatCutoff.Cutoff ρ Cρ) :
    ∀ᶠ b : ℝ in atTop, ∀ {a : Parameters}, a.α = α → StripData.Conclusions a →
    ∀ {M : a.space → ℝ → Mat} {F : ∀ x, Frame (b^40) (M x)} {j : ℕ} {C γ CV : ℝ}
      (G : Geometry F j C γ) (v : Family a (b^40)), 1 ≤ CV →
    let d := cutoff a.α b CM j
    Nonempty (G.Projected v ρ CV d) ∧ Subsingleton (G.Projected v ρ CV d) := by
  filter_upwards [StripInactive.sizing hα h1 hCM] with b hsize
  intro a he h M F j C γ CV G v hCV d
  subst α
  have hR : Widths.Rb a.α (a.L j) = Widths.Rb a.α (Scales.L b j) := by rw [G.scales]
  obtain ⟨hd,_,_,hsep,_⟩ := hsize j _ d hR rfl
  exact G.project v hα h1 h hρ hCV (one_pos.trans_le hd) hsep

/-- Projection at the stage of the map, on the real globally assigned frame.
No fixed-point identities are used. -/
theorem assign (hα : 0 < α) (h1 : α < 1) (hCM : 0 ≤ CM)
    (hρ : HeatCutoff.Cutoff ρ Cρ) (hC : 1 ≤ C) (hCV : 1 ≤ CV) :
    ∀ᶠ b : ℝ in atTop, ∀ {a : Parameters}, a.α = α → a.L = Scales.L b →
    ∀ (v : Family a (b^40)) (p : Prediction a (b^40)) (j : ℕ)
      (ha : 0 < a.α) (h' : a.α < 1) (h : StripData.Conclusions a) (ht : 0 ≤ b^40)
      {c γ : ℝ},
    (∀ x, OldWidths.M1 c C b j (p.frame v j ha h' h ht x)) →
    ∃ G : Geometry (p.frame v j ha h' h ht) j C γ,
      Nonempty (G.Projected v ρ CV (cutoff a.α b CM j)) ∧
      Subsingleton (G.Projected v ρ CV (cutoff a.α b CM j)) := by
  filter_upwards [project hα h1 hCM hρ, prediction hC] with b hp hg
  intro a he hL v p j ha h' h ht c γ hm
  obtain ⟨G⟩ := hg hL v p j ha h' h ht (γ := γ) hm
  exact ⟨G,hp he h G v hCV⟩

/-- The horizontal and vertical sizes of the old exclusion are within the
range of the previously established plateau estimate. -/
theorem plateau :
    ∀ᶠ b : ℝ in atTop, ∀ {a : Parameters} {v : Family a (b^40)}
    {M : a.space → ℝ → Mat} {F : ∀ x, Frame (b^40) (M x)} {j : ℕ} {C γ A : ℝ}
    (G : Geometry F j C γ) {x : a.space},
    SpreadPhysical.Hypotheses v x (F x) j b C A →
    ∀ t, ∀ y ∈ G.O.region (x,t), v.centeredSum j (x,t) y = 0 := by
  filter_upwards [OldWidths.zero_region] with b hz
  intro a v M F j C γ A G x h t
  have he : Scales.D 10 b j = OldStrips.outer (Scales.L b j) := by
    unfold Scales.D OldStrips.outer
    congr 1
    ring
  have hu : Scales.D 10 b j ≤ 2 * OldStrips.outer (Scales.L b j) := by
    rw [he]
    exact le_mul_of_one_le_left (exp_pos _).le (by norm_num)
  exact hz h t G.O (G.size x t)
    (mul_le_mul hu (G.bounds (x,t)).2 (zero_le_one.trans (G.bounds (x,t)).1)
      (mul_nonneg (by norm_num) (exp_pos _).le)) hu

/-- The class constant is chosen from α, the cutoff and the fixed gap γ.
All three estimates in Lemma 6.20 hold at the same x. The assumption on
the old strips is exactly the output of `OldWidths.projected`. -/
theorem inactive (hα : 0 < α) (h1 : α < 1) (hρ : HeatCutoff.Cutoff ρ Cρ)
    (he : ∀ t, ρ (-t) = ρ t) (hg : 0 < γ) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ {CM c C : ℝ}, 0 ≤ CM → 0 < c → 1 ≤ C →
    ∀ᶠ b : ℝ in atTop, ∀ {CV : ℝ}, C₀ ≤ CV →
    ∀ {a : Parameters}, a.α = α → a.c = c → StripData.Conclusions a →
    ∀ {v : Family a (b^40)} {M : a.space → ℝ → Mat} {F : ∀ x, Frame (b^40) (M x)}
      {j : ℕ} {G : Geometry F j C γ} (E : G.Projected v ρ CV (cutoff a.α b CM j))
      {x : a.space},
    SpreadPhysical.Hypotheses v x (F x) j b C (2 * (γ/2)^(-α)) →
    (F x).g (b^40) ≤ exp (C*Scales.L b j) → E.Fixed x := by
  obtain ⟨C₀,hC₀,hfix⟩ := StripInactive.inactive hα h1 hρ he hg.le
    (show 0 ≤ 2 * (γ/2)^(-α) by positivity)
  refine ⟨C₀,hC₀,?_⟩
  intro CM c C hCM hc hC
  filter_upwards [hfix hCM hc hC, plateau] with b hi hp
  intro CV hCV a ha hc' h v M F j G E x hs htop
  subst α
  have hR : Widths.Rb a.α (a.L j) = Widths.Rb a.α (Scales.L b j) := by rw [G.scales]
  have hz (t : Icc (0:ℝ) (b^40)) := hi hCV rfl hc' G.scales h hs htop t
    (Widths.Rb a.α (a.L j)) (cutoff a.α b CM j) hR rfl G.P G.δ G.e G.m.pos G.unit
    G.ratio (G.matrix x t) (G.size x t) (G.direction x t) (G.bounds (x,t))
    E.regular E.V E.realizes
  exact ⟨hp G hs,fun t => (hz t).1,fun t => (hz t).2⟩

open StripMap

/-- Inductive use in `ou:end`. At a fixed point the previous matrix tests
supply exactly the older plateau, the true previous matrix, and the
amplitude and width estimates. No tests on the new strip are needed. -/
theorem from_tests (hα : 0 < α) (h1 : α < 1) (hρ : HeatCutoff.Cutoff ρ Cρ)
    (he : ∀ t, ρ (-t) = ρ t) (hg : 0 < γ) (hg' : γ ≤ 1) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ {CM cₐ C δ₀ : ℝ} (c CN : ℝ),
    0 ≤ CM → 0 < cₐ → 1 ≤ C → 0 < δ₀ →
    ∀ᶠ b : ℝ in atTop, ∀ {CV : ℝ}, C₀ ≤ CV →
    ∀ {a : Parameters}, a.α = α → a.c = cₐ → a.L = Scales.L b →
    ∀ {N lam : ℝ}, 0 < N → N ≤ b ^ CN → δ₀ ≤ lam → a.δ = lam/N →
    ∀ {o : Outputs a c C} (_ : Ready a c C) {x : a.enlarge.space}, Matches o x →
    ∀ {v : Family a.enlarge (b^40)} (P : ℕ → Prediction a.enlarge (b^40))
      (ha : 0 < a.α) (h₁ : a.α < 1) (hdata : StripData.Conclusions a.enlarge) (hT : 0 ≤ b^40),
    let F := fun n => (P n).frame v n ha h₁ hdata hT x
    (∀ i, OldWidths.M1 c C b i (F i)) →
    (∀ i t, t ∈ Icc 0 (b^40) → (F i).g t / 2 ≤ (F (i+1)).g t) →
    (∀ i, o.stretch x i = (F i).g (b^40)) →
    ∀ n : ℕ, (∀ i ≤ n, ∀ t : Icc (0:ℝ) (b^40),
      (P i).radius.val (x,t) = γ * OldWidths.physicalWidth F a.δ t i) →
    (∀ i ≤ n, (P i).Tests v i ha h₁ hdata x) →
    ∀ {G : Geometry ((P n).frame v n ha h₁ hdata hT) n C γ}
      (E : G.Projected v ρ CV (cutoff a.α b CM n)), E.Fixed x := by
  obtain ⟨C₀,hC₀,hfix⟩ := inactive hα h1 hρ he hg
  refine ⟨C₀,hC₀,?_⟩
  intro CM cₐ C δ₀ c CN hCM hc hC hδ
  filter_upwards [hfix hCM hc hC,
    OldWidths.projected (c := c) hα h1 hg hg' hδ hC CN] with b hi hp
  intro CV hCV a hae hac haL N lam hN hN' hlam hδ' o hr x hx v P ha h₁ hdata hT
    F hM hstep hstretch n hR htests G E
  have hs := hp hae haL hN hN' hlam hδ' hr hx P ha h₁ hdata hT hM hstep hstretch n hR htests
  exact hi hCV (a := a.enlarge) hae hac hdata E hs (hM n).grow.2

section Data
open StripProjection MeasureTheory
open scoped ContDiff

variable {a : Parameters} {v : Family a (b^40)} {M : a.space → ℝ → Mat}
  {F : ∀ x, Frame (b^40) (M x)} {j : ℕ} {G : Geometry F j C γ} {d : ℝ}

/-- (H3) on the closed box. The norm in the continuity assertion is the
uniform norm in both space and time, separately for each derivative. -/
structure FieldData (α D CV d R : ℝ) (f : a.space × Icc 0 (b^40) → Point → Point) : Prop where
  continuous : ∀ w, ∃ U : C(a.space,C(Icc 0 (b^40),C(Compactness.box R,Point))),
    ∀ x t z, U x t z = within R w (f (x,t)) z
  smooth : ∀ p, ContDiffOn ℝ ∞ (f p) (Compactness.box R)
  odd : ∀ p z, z ∈ Compactness.box R → f p (-z) = -f p z
  div : ∀ p z, z ∈ Compactness.box R →
    (fderivWithin ℝ (f p) (Compactness.box R) z (1,0)).1 +
    (fderivWithin ℝ (f p) (Compactness.box R) z (0,1)).2 = 0
  bound : ∀ p w z, z ∈ Compactness.box R →
    Kernel.radius (within R w (f p) z) ≤ Compactness.fieldBounds α D CV d w.length

/-- At every datum the same assigned geometry supplies (H3) and (H4)
with the respective topologies of (S5). -/
theorem inputs (E : G.Projected v ρ CV d) (hα : 0 < a.α) (h1 : a.α < 1)
    (h : StripData.Conclusions a) (hs : Small a C) :
    FieldData a.α (Scales.D a.α b j) CV d (Widths.Rb a.α (a.L j))
      (fun p => coord (E.V p) []) ∧
    StripSource.Admissible volume (region γ (Widths.Rb a.α (a.L j)))
      (exp (-(a.c/2)*a.L (j+1))) (v.source G.m γ) := by
  have hr : 0 < Widths.Rb a.α (a.L j) := by unfold Widths.Rb; positivity
  refine ⟨⟨?_,fun p => coord_smooth hr (E.V p) [],fun p => coord_odd (E.V p),
      fun p => coord_div hr (E.V p),fun p => within_bound hr (E.V p)⟩,
    (v.sources hα h1 h hs γ).2 j G.m⟩
  intro w
  let U : C((a.space × Icc 0 (b^40)) × Compactness.box (Widths.Rb a.α (a.L j)),Point) :=
    ⟨_,E.realizes.continuous w⟩
  exact ⟨U.curry.curry,fun _ _ _ => rfl⟩

end Data

end Gsqg.AssignedFixed

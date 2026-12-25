module

public import Gsqg.OldWidths
public import Gsqg.StripAspect

@[expose] public section

/-!
# Actual exterior fields in the inductive map

The geometry and the projected field are defined on all data, using only
the assigned frame and its (M1) estimates. The old plateau and the identity
of the projection are local assertions at a datum satisfying the induction
hypotheses.
-/

noncomputable section
namespace Gsqg.AssignedExterior
open Set Real Filter MovingFrame FrameExistence FrameComparison Outer
open StripSpace StripSpace.Parameters StripSource StripRemainder StripProjection
open StripRegions (Rect)
open scoped Topology

set_option maxRecDepth 12000

variable {a : Parameters} {b C γ c A CV CM α Cρ : ℝ} {ρ : ℝ → ℝ}
  {M : a.space → ℝ → Mat} {F : ∀ x, Frame (b^40) (M x)} {j : ℕ}

/-- A single continuous family of source coordinates, matrix and aspect
ratio for the two truncations. -/
structure Geometry {a : Parameters} {b : ℝ} {M : a.space → ℝ → Mat}
    (F : ∀ x, Frame (b^40) (M x)) (j : ℕ) (C γ : ℝ) where
  P : C(a.space × Icc 0 (b^40),Mat)
  m : Family.Frame a (b^40) C j
  e : C(a.space × Icc 0 (b^40),Point)
  ratio : C(a.space × Icc 0 (b^40),ℝ)
  scales : a.L = Scales.L b
  matrix : ∀ (x : a.space) (t : Icc 0 (b^40)), P (x,t) = M x t
  size : ∀ (x : a.space) (t : Icc 0 (b^40)), m.δ (x,t) = (F x).δ (a.width j) t
  direction : ∀ (x : a.space) (t : Icc 0 (b^40)), e (x,t) = (F x).e t
  rotate : ∀ z, rotation (e z) = m.O z
  shape : ∀ (x : a.space) (t : Icc 0 (b^40)),
    ratio (x,t) = aspect (F x) (Scales.Q b (j+1)) t
  bounds : ∀ z, ratio z ∈ Icc 1 (Scales.Q b (j+1)^4)
  small : ∀ z, 2*m.δ z*Scales.D 10 b j ≤ π/2

namespace Geometry

variable (G : Geometry F j C γ)

def δ : C(a.space × Icc 0 (b^40),ℝ) := ⟨G.m.δ,G.m.width_cont⟩

theorem unit (z : a.space × Icc 0 (b^40)) : dot (G.e z) (G.e z) = 1 := by
  rcases z with ⟨x,s⟩
  rw [G.direction x s]
  exact (F x).unit _ s.property

def O := StripRegions.older G.δ G.e G.m.pos G.unit G.δ.continuous G.e.continuous
  G.ratio G.ratio.continuous (Scales.D 10 b j)

def B := StripRegions.later G.δ G.e G.m.pos G.unit G.δ.continuous G.e.continuous
  (Widths.Rb a.α (a.L j)) γ

variable (x : a.space) (t : Icc 0 (b^40))

theorem older : G.O.forward (x,t) = G.B.forward (x,t) := by
  simp only [StripRegions.Rect.forward,O,B,StripRegions.older,StripRegions.later]

theorem width : G.B.δ (x,t) = (F x).δ (a.width j) t := G.size x t

theorem axis : G.B.e (x,t) = (F x).e t := G.direction x t

theorem source_width : G.B.δ (x,t) = G.m.δ (x,t) := rfl

theorem source_rotation : rotation (G.B.e (x,t)) = G.m.O (x,t) := G.rotate _

theorem horizontal : G.B.r (x,t) = 2 * Widths.Rb a.α (a.L j) := rfl

theorem vertical : G.B.s (x,t) = 2*γ := rfl

/-- This is the output used before invoking S. The real raw field is kept
in the type, including the two rectangles and the prescribed scales. -/
structure Projected (G : Geometry F j C γ) (v : Family a (b^40)) (ρ : ℝ → ℝ) (CV d : ℝ) where
  regular : StripExterior.Regular (Widths.Rb a.α (a.L j)) (raw v j G.P G.O G.B ρ d)
  V : C(a.space × Icc 0 (b^40),Class a.α (Scales.D a.α b j) CV d (Widths.Rb a.α (a.L j)))
  realizes : Realizes regular V

/-- The outer induction at x recovers the unprojected field on the whole
box for every time, not merely on the support of the transported profile. -/
structure Projected.Fixed {G : Geometry F j C γ} {v : Family a (b^40)} {CV d : ℝ}
    (E : G.Projected v ρ CV d) (x : a.space) : Prop where
  plateau : ∀ t, ∀ y ∈ G.O.region (x,t), v.centeredSum j (x,t) y = 0
  admissible : ∀ t, Admissible a.α (Scales.D a.α b j) CV d (Widths.Rb a.α (a.L j))
    (raw v j G.P G.O G.B ρ d (x,t))
  inactive : ∀ t, EqOn (coord (E.V (x,t)) []) (raw v j G.P G.O G.B ρ d (x,t))
    (Compactness.box (Widths.Rb a.α (a.L j)))

theorem project {d : ℝ} (v : Family a (b^40)) (hα : 0 < a.α) (h1 : a.α < 1)
    (ha : StripData.Conclusions a) (hc : HeatCutoff.Cutoff ρ Cρ)
    (hCV : 1 ≤ CV) (hd : 0 < d) (hR : 2*Widths.Rb a.α (a.L j) < Scales.D 10 b j) :
    Nonempty (G.Projected v ρ CV d) ∧ Subsingleton (G.Projected v ρ CV d) := by
  have hD : 0 < Scales.D a.α b j := exp_pos _
  have hr : 0 < Widths.Rb a.α (a.L j) := by unfold Widths.Rb; positivity
  generalize hrad : Widths.Rb a.α (a.L j) = R at hR hr
  obtain ⟨hF,V,hV,_⟩ := StripProjection.project_raw (R := R)
    (Dstar := Scales.D 10 b j) (D := Scales.D a.α b j) v j G.P G.δ G.e G.m.pos
    G.unit G.ratio γ hα h1 ha hR (fun z => (G.bounds z).1) G.small hc hD hd hr hCV
  subst R
  refine ⟨⟨⟨hF,V,hV⟩⟩,⟨?_⟩⟩
  rintro ⟨e,W,hw⟩ ⟨f,U,hu⟩
  have hwu : W = U := Realizes.unique hr hD hd hCV hw hu
  subst U
  rfl

end Geometry

/-- Joint continuity of the terminal problem defining B*. -/
theorem aspect_continuous (h : ContinuousFrame F) (q : ℝ) :
    Continuous fun z : a.space × Icc 0 (b^40) => aspect (F z.1) q z.2 := by
  have ht : 0 ≤ b^40 := by positivity
  let T : Icc (0:ℝ) (b^40) := ⟨b^40,ht,le_rfl⟩
  have hp := ClockContinuity.primitive (X := a.space)
    (u := fun x s => q^3 / (F x).g s ^ 2) ht
    (continuous_const.div (h.g.pow 2) fun z =>
      pow_ne_zero 2 ((F z.1).positive _ z.2.property).ne')
  have hi : Continuous (fun z : a.space × Icc 0 (b^40) =>
      ∫ t in z.2.val..b^40, q^3 / (F z.1).g t ^ 2) := by
    exact hp.neg.congr fun _ => neg_neg _
  have htime : Continuous (fun z : a.space × Icc 0 (b^40) => (z.1,T)) :=
    continuous_fst.prodMk continuous_const
  have hT := h.g.comp htime
  exact (h.g.pow 2).mul ((continuous_const.div (hT.pow 2) fun z =>
    pow_ne_zero 2 ((F z.1).positive _ T.property).ne').add hi)

theorem cell_size {l w : ℝ} (hl : 100 ≤ √l) (hw : w ≤ 2*exp (-√l)) :
    2*w*exp (10/100*√l) ≤ π/2 := calc
  _ ≤ 2*(2*exp (-√l))*exp (10/100*√l) := by gcongr
  _ = 4 * exp (-√l + 10/100*√l) := by rw [exp_add]; ring
  _ ≤ exp 3 * exp (-√l + 10/100*√l) :=
    mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 3]) (by positivity)
  _ ≤ 1 := by rw [← exp_add,exp_le_one_iff]; linarith
  _ ≤ _ := by linarith [Real.two_le_pi]

/-- Construct both moving truncations and the source frame for the
assigned matrix at every datum. Neither projection is assumed inactive. -/
theorem geometry (hC : 1 ≤ C) :
    ∀ᶠ b : ℝ in atTop, ∀ {a : Parameters}, a.L = Scales.L b →
    ∀ {M : a.space → ℝ → Mat} {F : ∀ x, Frame (b^40) (M x)} {j : ℕ} {c γ : ℝ},
    ContinuousFrame F → (∀ x, OldWidths.M1 c C b j (F x)) →
    ∀ P : C(a.space × Icc 0 (b^40),Mat), (∀ x t, P (x,t) = M x t) →
    Nonempty (Geometry F j C γ) := by
  filter_upwards [StripAspect.aspect_of_M1 C, eventually_ge_atTop 4,
    Real.tendsto_log_atTop.eventually_ge_atTop 8,
    Scales.all_strips (Real.tendsto_sqrt_atTop.eventually_ge_atTop 100)]
    with b haspect hb hlog hroot
  intro a hL M F j c γ hF h P hP
  have hb0 : 0 < b := by linarith
  have hl : 4 ≤ a.L j := by
    rw [hL]
    exact hb.trans (Scales.initial_le_L (by linarith) j)
  have hg (z : a.space × Icc 0 (b^40)) : 1/2 ≤ (F z.1).g z.2 := by
    have hh := ((h z.1).bounds hlog hb0 _ z.2.property).1
    rw [(F z.1).g_zero] at hh
    linarith
  have hg' (z : a.space × Icc 0 (b^40)) : (F z.1).g z.2 ≤ 2 * (F z.1).g (b^40) :=
    ((h z.1).bounds hlog hb0 _ z.2.property).2
  have htop (x : a.space) : (F x).g (b^40) ≤ exp (C*a.L j) := by
    rw [hL]
    exact (h x).grow.2
  let m : Family.Frame a (b^40) C j := Family.Frame.ofStretch hC hl
    (fun z => (F z.1).g z.2) (fun z => (F z.1).O z.2) (fun x => (F x).g (b^40))
    hF.g hF.O hg hg' htop
  refine ⟨⟨P,m,⟨_,hF.e⟩,⟨_,aspect_continuous hF (Scales.Q b (j+1))⟩,hL,hP,
    fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl,?_,?_⟩⟩
  · intro z
    exact haspect j (F z.1) (h z.1).size
      (fun t ht s hs => (h z.1).ratio _ _ ht.1 hs.1 hs.2) z.2 z.2.property
  · intro z
    have hw := (Widths.width_bounds hC hl (hg z) (hg' z) (htop z.1)).2
    have hmw : m.δ z ≤ 2*exp (-√(a.L j)) := hw
    rw [hL] at hmw
    exact cell_size (hroot j) hmw

/-- Specialization to the derivative predictors used by the actual map.
The preceding matrix has been projected, and need not be the velocity
derivative at the datum under consideration. -/
theorem prediction (hC : 1 ≤ C) :
    ∀ᶠ b : ℝ in atTop, ∀ {a : Parameters}, a.L = Scales.L b →
    ∀ (v : Family a (b^40)) (p : Prediction a (b^40)) (j : ℕ)
      (hα : 0 < a.α) (h1 : a.α < 1) (h : StripData.Conclusions a) (ht : 0 ≤ b^40)
      {c γ : ℝ},
    (∀ x, OldWidths.M1 c C b j (p.frame v j hα h1 h ht x)) →
    Nonempty (Geometry (p.frame v j hα h1 h ht) j C γ) := by
  filter_upwards [geometry hC] with b hg
  intro a hL v p j hα h1 h ht c γ hm
  exact hg hL (p.regular v j hα h1 h ht) hm (p.path v j hα h1 h)
    (fun x t => (p.coefficient_on v j hα h1 h x t).symm)

end Gsqg.AssignedExterior

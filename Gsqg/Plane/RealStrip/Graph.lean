module

public import Gsqg.LevelVelocity

@[expose] public section

/-!
# The real level graph

Reflect both spatial variables while retaining time. The graph displacement
also changes sign. The equality level has zero measure, so the complementary
step function gives reflection of the scalar. This computes the range and
both plateaux without a central symmetry hypothesis on the graph.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip

open Set Filter MeasureTheory
open LevelGraph (bands plus shape W graphOp bracket W_eq_profile)
open scoped ContDiff

set_option maxHeartbeats 500000

abbrev Triple := LevelGraph.Point

def reflect : Triple →L[ℝ] Triple where
  toFun u := ((u.1.1, -u.1.2), -u.2)
  map_add' u v := by simp [add_comm]
  map_smul' a u := by simp
  cont := by fun_prop

theorem reflect_apply (t x y : ℝ) : reflect ((t,x),y) = ((t,-x),-y) := rfl

def mirrorGraph (Z : Triple → ℝ) : Triple → ℝ := -(Z ∘ reflect)

@[simp] theorem mirrorGraph_apply (Z : Triple → ℝ) (t x y : ℝ) :
    mirrorGraph Z ((t,x),y) = -Z ((t,-x),-y) := rfl

@[simp] theorem mirrorGraph_twice (Z : Triple → ℝ) : mirrorGraph (mirrorGraph Z) = Z := by
  funext ⟨⟨t,x⟩,y⟩
  simp

variable {I : Set ℝ} {Z : Triple → ℝ} {p lam : ℝ → ℝ} {e t : ℝ}

theorem neg_mem_bands {y : ℝ} (hy : y ∈ bands e) : -y ∈ bands e := by
  rcases hy with h|h
  · right
    constructor <;> linarith [h.1,h.2]
  · left
    constructor <;> linarith [h.1,h.2]

theorem maps_reflect : MapsTo reflect (shape I (bands e)) (shape I (bands e)) :=
  fun _ h => ⟨⟨h.1.1,trivial⟩,neg_mem_bands h.2⟩

theorem mirror_admissible (A : LevelGraph.Admissible e I p Z) (hi : UniqueDiffOn ℝ I) :
    LevelGraph.Admissible e I p (mirrorGraph Z) := by
  refine ⟨A.positive, A.narrow, A.density, A.odd, A.support,
    (A.smooth.comp reflect.contDiff.contDiffOn maps_reflect).neg, ?_, ?_⟩
  · intro w hw
    rw [mirrorGraph, Pi.neg_apply, Function.comp_apply, abs_neg]
    exact A.small _ (maps_reflect hw)
  intro w hw
  have hZ := (A.smooth.differentiableOn one_ne_zero _ (maps_reflect hw)).hasFDerivWithinAt
  have hd := (hZ.comp w reflect.hasFDerivAt.hasFDerivWithinAt maps_reflect).neg
  have hv : reflect ((0,0),1) = -((0,0),1) := by simp [reflect_apply]
  unfold mirrorGraph
  rw [hd.fderivWithin (LevelGraph.unique_shape hi (LevelGraph.unique_bands A.positive) w hw)]
  change ‖-fderivWithin ℝ Z (shape I (bands e)) (reflect w) (reflect ((0,0),1))‖ ≤ _
  rw [hv, map_neg, neg_neg]
  exact A.slope _ (maps_reflect hw)

/-- Reflection covariance at arbitrary real values of the horizontal scale. -/
theorem W_reflect (A : LevelGraph.Admissible e I p Z) (hi : UniqueDiffOn ℝ I)
    (ht : t ∈ I) (X Y : ℝ) :
    W p lam (mirrorGraph Z) ((t,-X),-Y) = W p lam Z ((t,X),Y) := by
  let x := lam t * X
  let g := fun y => y + Z ((t,x),y)
  let S := {y ∈ bands e | g y = Y}
  have hs : S.Subsingleton := fun _ hy _ hz =>
    (A.order hi ht x).injOn hy.1 hz.1 (hy.2.trans hz.2.symm)
  have he : ∀ᵐ y ∂volume, y ∉ S := by
    rw [ae_iff]
    simpa using hs.measure_zero volume
  rw [W_eq_profile, W_eq_profile]
  unfold MovingJoin.profile
  rw [← integral_neg_eq_self]
  have h := integral_sub (A.integrable_levels ht x Y) A.integrable
  rw [A.zero, sub_zero] at h
  refine Eq.trans ?_ h
  apply integral_congr_ae
  filter_upwards [he] with y hy
  by_cases hb : y ∈ bands e
  · have hne : y + Z ((t,x),y) ≠ Y := fun h' => hy ⟨hb,h'⟩
    simp only [indicator, mem_ofPred_eq, mul_neg, mirrorGraph_apply, neg_neg, A.odd]
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rw [ite_eq_left (by linarith), ite_eq_right hlt.not_gt, zero_sub]
    · rw [ite_eq_right (by linarith), ite_eq_left hlt, sub_self]
  · simp [indicator, A.odd, A.support_bands hb]

theorem W_bounds (A : LevelGraph.Admissible e I p Z) (hi : UniqueDiffOn ℝ I)
    (ht : t ∈ I) (X Y : ℝ) (hpos : ∀ y ∈ plus e, 0 ≤ p y)
    (hmass : (∫ y in plus e, p y) = 1) :
    W p lam Z ((t,X),Y) ∈ Icc (0:ℝ) 1 ∧
    (|Y| ≤ 86/100 → W p lam Z ((t,X),Y) = 1) ∧
    (114/100 ≤ |Y| → W p lam Z ((t,X),Y) = 0) := by
  rcases le_total 0 Y with h | h
  · rw [abs_of_nonneg h]
    exact A.W_nonneg_half ht X h hpos hmass
  rw [abs_of_nonpos h, ← W_reflect A hi ht X Y]
  exact (mirror_admissible A hi).W_nonneg_half ht (-X) (neg_nonneg.mpr h) hpos hmass

theorem front_bounds {F : Weighted.Front}
    (A : LevelGraph.Admissible F.ε I (Weighted.p F) Z) (hi : UniqueDiffOn ℝ I)
    (ht : t ∈ I) (X Y : ℝ) :
    W (Weighted.p F) lam Z ((t,X),Y) ∈ Icc (0:ℝ) 1 ∧
    (|Y| ≤ 86/100 → W (Weighted.p F) lam Z ((t,X),Y) = 1) ∧
    (114/100 ≤ |Y| → W (Weighted.p F) lam Z ((t,X),Y) = 0) :=
  W_bounds A hi ht X Y
    (fun y hy => by rw [LevelVelocity.positive_p F y hy]; exact sq_nonneg _)
    (LevelVelocity.mass_p F)

section Front

open VerticalJet AnalyticGraph StarProduct GraphIncrement MatrixContinuity
open LevelVelocity (Kd Gd slice transport smooth_p support_p)
variable (B : Weighted.Front) {α d : ℝ}

/-- The front-level transport and matrix theorem for an arbitrary real
graph. The spectral measure can have both atoms and a density. -/
theorem front_level {μ : Measure ℝ} {f : ℝ → ℝ → Jet (domain B.ε) 1}
    {Ψ : ℝ → Plane → ℝ} {ν χ β : ℝ → ℝ}
    (hα : 0 < α) (ha : α < 1) (hd : 0 < d) (he : B.ε ≤ 1/10)
    (hi : UniqueDiffOn ℝ I) (hclosed : IsClosed I)
    (hl : ContDiffOn ℝ 1 lam I)
    (hl' : ∀ t ∈ I, HasDerivWithinAt lam (-2*χ t*lam t) I t)
    (hl0 : ∀ t ∈ I, lam t ≠ 0)
    (hz : ContDiffOn ℝ 1 Z (LevelGraph.shape I (LevelGraph.bands B.ε)))
    (hm : ∀ t ∈ I, AEStronglyMeasurable (f t) μ)
    (hb : ∀ t ∈ I, mass μ 1 0 (lam t) (f t) ≤ ENNReal.ofReal (1/32))
    (hZ : ∀ t ∈ I, ∀ x, ∀ y ∈ LevelGraph.bands B.ε,
      Z ((t,x),y) = (profile (synth μ (f t) x) y).re)
    (hΨ : ∀ t ∈ I, ∀ X Y : ℝ, 3 / 4 < |Y| → |Y| < 5 / 4 →
      DifferentiableAt ℝ (Ψ t) (X,Y))
    (hlev : ∀ t ∈ I, ∀ x, ∀ y ∈ LevelGraph.bands B.ε,
      HasDerivWithinAt (fun s ↦ Z ((s,x),y))
        (lam t * deriv (LevelGraph.bracket (Gd GevreyBump.ρ α d)
          (Weighted.p B) lam Z (ν t) (β t) (Ψ t) t y) x) I t) :
    let W := LevelGraph.W (Weighted.p B) lam Z
    let A := fun t : I ↦ fderiv ℝ (Kd GevreyBump.ρ α d (slice W t)) 0
    ContDiffOn ℝ 1 W (LevelGraph.cylinder I) ∧
    (∀ t ∈ I, ∀ X Y : ℝ, W ((t,X),Y) ∈ Icc (0:ℝ) 1 ∧ (|Y| ≤ 86/100 → W ((t,X),Y) = 1) ∧
      (114/100 ≤ |Y| → W ((t,X),Y) = 0)) ∧
    (∀ t ∈ I, ∀ X Y : ℝ, ∀ V : Plane,
      (3/4 < |Y| → |Y| < 5/4 → V = rotatedGradient (Ψ t) (X,Y)) →
      transport I W (χ t) (β t) (ν t • Kd GevreyBump.ρ α d (slice W t) (X,Y) + V) t X Y = 0)
      ∧ Continuous A ∧ ∀ t, trace2 (A t) = 0 := by
  intro W A
  have hg := LevelVelocity.of_mass B.small.1 he (smooth_p B).continuous (Weighted.p_odd B)
    (support_p B) hz hm hb hZ
  obtain ⟨hw,ht⟩ := LevelVelocity.level (ν := ν) (β := β) GevreyBump.cutoff hα ha hd hg
    hi hclosed hl hl' hl0 hΨ hlev
  have hp (t : ℝ) (ht : t ∈ I) (X Y : ℝ) := front_bounds (lam := lam) hg hi ht X Y
  refine ⟨hw,hp,ht,?_⟩
  exact LevelVelocity.matrix GevreyBump.cutoff ha hd hw.continuousOn
    (fun t h X Y => (hp t h X Y).1)
    (fun t h X Y hy => (hp t h X Y).2.1 (by linarith))

end Front

section Flux

variable {G : Point → ℝ} (hG : ∀ r z, G (-r,-z) = G (r,z))
    (hp : ∀ y, p (-y) = -p y)

include hG in
theorem reflected_primitive (r d : ℝ) :
    (∫ v in (0:ℝ)..-d, G (-r,v)) = -(∫ v in (0:ℝ)..d, G (r,v)) := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := d) (fun v => G (-r,v))
  simp only [hG, neg_zero] at h
  rw [h, intervalIntegral.integral_symm]

include hG hp

/-- The signs from the density and the oriented primitive cancel. -/
theorem graphOp_reflect (lam : ℝ → ℝ) (Z : Triple → ℝ) (t x y : ℝ) :
    graphOp G p lam (mirrorGraph Z) t (-x) (-y) = graphOp G p lam Z t x y := by
  unfold graphOp
  apply congrArg Neg.neg
  conv_lhs => rw [← integral_neg_eq_self]
  apply integral_congr_ae
  filter_upwards with r
  conv_lhs => rw [← integral_neg_eq_self]
  apply integral_congr_ae
  filter_upwards with z
  rw [hp, show -x - lam t * -r = -(x - lam t * r) by ring]
  simp only [mirrorGraph_apply, neg_neg]
  rw [show -y - -z + -Z ((t,x),y) - -Z ((t,x-lam t*r),z) =
    -(y-z+Z ((t,x),y)-Z ((t,x-lam t*r),z)) by ring, reflected_primitive hG, neg_mul_neg]

theorem bracket_reflect (lam : ℝ → ℝ) (Z : Triple → ℝ) (ν β : ℝ)
    (Ψ : Point → ℝ) (t x y : ℝ) :
    bracket G p lam (mirrorGraph Z) ν β (fun u => Ψ (-u)) t (-y) (-x) =
      bracket G p lam Z ν β Ψ t y x := by
  rw [bracket, bracket, graphOp_reflect hG hp]
  have hn (a b : ℝ) : -(-a,-b) = (a,b) := by ext <;> simp
  simp only [mirrorGraph_apply, neg_neg, neg_div, ← neg_add, neg_sq, hn]

theorem bracket_deriv_reflect (lam : ℝ → ℝ) (Z : Triple → ℝ) (ν β : ℝ)
    (Ψ : Point → ℝ) (t x y : ℝ) :
    deriv (bracket G p lam (mirrorGraph Z) ν β (fun u => Ψ (-u)) t (-y)) (-x) =
      -deriv (bracket G p lam Z ν β Ψ t y) x := by
  have h := funext fun u => bracket_reflect hG hp lam Z ν β Ψ t u y
  rw [← h, deriv_comp_neg, neg_neg]

theorem equation_reflect (lam ν β : ℝ → ℝ) (Ψ : ℝ → Point → ℝ)
    (he : ∀ t ∈ I, ∀ x, ∀ y ∈ bands e, HasDerivWithinAt (fun s => Z ((s,x),y))
      (lam t * deriv (bracket G p lam Z (ν t) (β t) (Ψ t) t y) x) I t) :
    ∀ t ∈ I, ∀ x, ∀ y ∈ bands e, HasDerivWithinAt (fun s => mirrorGraph Z ((s,x),y))
      (lam t * deriv (bracket G p lam (mirrorGraph Z) (ν t) (β t)
        (fun u => Ψ t (-u)) t y) x) I t := by
  intro t ht x y hy
  have hr := bracket_deriv_reflect hG hp lam Z (ν t) (β t) (Ψ t) t (-x) (-y)
  rw [neg_neg, neg_neg] at hr
  rw [hr, mul_neg]
  exact (he t ht (-x) (-y) (neg_mem_bands hy)).neg

end Flux
end Gsqg.Plane.RealStrip

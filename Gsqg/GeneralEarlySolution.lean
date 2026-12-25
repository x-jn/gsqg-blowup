module

public import Gsqg.GeneralEarly

@[expose] public section

/-!
# The uniform physical early solve and comparison on independent strips

Proposition 5.1, (S1)–(S3). All thresholds precede the choice of the
height, time, initial width and datum. The analytic loss in the residual
requires only Mₐ ≥ Q. The same transported scalar supplies the initial
mollification, the early half of the joint solution, and the matrix input.
-/

noncomputable section
namespace Gsqg.GeneralEarly

open Set Filter MeasureTheory Real
open MovingFrame (Mat Frame)
open TimeChange (freq longitudinal transverse)
open LevelVelocity (slice)
open EarlyKernel (Domain)
open EarlyTrace (onTime)
open ComparisonGeneral (Constants scalar restrict)
open ComparisonResidual (joined Profile slab motion)
open StripTimes (q epsilon q_ge_one q_pos)
open ExteriorGaussian (Source)
open scoped Topology ContDiff

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {α CM l Hp T τ γ w₀ : ℝ} {M : ℝ → Mat} {F : Frame T M}
  {V : Icc 0 T → Point → Point} {θ : Icc 0 T → Source} {V₀ V₁ : Velocity}
  {W : Path}

theorem length_pos (α CM l : ℝ) : 0 < length α CM l := by
  have := q_pos l
  unfold length
  positivity

theorem radius (hα : 0 < α) (l : ℝ) : 1 ≤ Widths.Rb α l :=
  one_le_mul_of_one_le_of_one_le (one_le_exp (by positivity)) (one_le_pow₀ (q_ge_one l))

theorem self_cont (hα : 0 < α) (h1 : α < 1) (hT : 0 ≤ T) (F : Frame T M)
    (hc : ContinuousOn W.uncurry (slab (Icc 0 T))) (hp : Profile (Icc 0 T) (q l) W)
    (CM Hp : ℝ) :
    Continuous (fun p : Icc 0 T × Point => self F α CM l Hp W p.1 p.2) := by
  have hi : Integrable (kernel α CM l) := Kernel.velocity_integrable α _ hα h1
    (GevreyBump.cutoff.smooth.of_le (by simp)) (fun _ hr => GevreyBump.cutoff.support _ hr.le)
    (inv_pos.mpr (length_pos α CM l))
  have hw : Continuous (fun p : Icc 0 T × Point => W p.1 p.2) :=
    hc.comp_continuous (continuous_fst.subtypeVal.prodMk continuous_snd)
      (fun p => ⟨p.1.property,trivial⟩)
  have hv := ComparisonField.smooth_cont (W := fun t : Icc 0 T => W t) hi hw
    (fun t => hp.range t t.property)
  have hs := ComparisonGeneral.speed_cont F α (q l * Hp) hT
  exact ((continuousOn_iff_continuous_domRestrict.mp hs).comp continuous_fst).smul hv

/-- No fixed extra power of Q in the depth is needed, including at CM = 1. -/
theorem exponent_margin (l : ℝ) (hCM : 1 ≤ CM) :
    2 * q l * exp (-3 * q l ^ CM) ≤ exp (-2 * q l ^ CM) := by
  let d := q l ^ CM
  have hq : q l ≤ d := Real.self_le_rpow_of_one_le (q_ge_one l) hCM
  have hd : 0 ≤ d := (q_pos l).le.trans hq
  have he : 2 * q l ≤ exp d := by
    calc
      _ ≤ (d/2 + 1)^2 := by nlinarith [sq_nonneg (d/2 - 1)]
      _ ≤ (exp (d/2))^2 := pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _
      _ = exp d := by rw [sq,← exp_add,add_halves]
  refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  unfold d
  congr 1
  ring

/-- The support of the spatial differential is contained in the
two transition bands, at each time including the end faces. -/
theorem off_bands (hp : Profile (Icc 0 T) (q l) W)
    (t : Icc 0 T) (z : Point) (hy : |z.2| ∉ Icc (3/4:ℝ) (5/4)) :
    fderiv ℝ (W t) z = 0 := by
  have he : ∃ c : ℝ, W t =ᶠ[𝓝 z] (fun _ => c) := by
    rcases lt_or_ge |z.2| (3/4) with h|h
    · refine ⟨1,?_⟩
      filter_upwards [continuous_snd.abs.continuousAt.eventually (gt_mem_nhds h)] with y h'
      exact hp.plateau _ t.property y (h'.le.trans (by norm_num))
    have h' : 5/4 < |z.2| := lt_of_not_ge (fun hu => hy ⟨h,hu⟩)
    refine ⟨0,?_⟩
    filter_upwards [continuous_snd.abs.continuousAt.eventually (lt_mem_nhds h')] with y h''
    exact hp.support _ t.property y ((by norm_num : (115/100:ℝ) ≤ 5/4).trans h''.le)
  obtain ⟨c,hc⟩ := he
  rw [hc.fderiv_eq,fderiv_const_apply]

/-- Only the (H3) approximation error remains in the moving equation
where the scalar varies. No value of (H4) inside its support is used. -/
theorem residual (hs : ComparisonResidual.Solves (Icc 0 T) F (kernel α CM l) (weight F α l Hp) (V₀+V₁) W)
    (hA : Approximation α CM l V θ V₀ V₁) (hCM : 1 ≤ CM)
    (hp : Profile (Icc 0 T) (q l) W)
    (t : Icc 0 T) (z : Point) (hz : |z.1| ≤ Widths.Rb α l/2) :
    |fderivWithin ℝ W.uncurry (slab (Icc 0 T)) (t.val,z)
      (1,F.drift t z + assigned F α CM l Hp V θ W t z)| ≤ exp (-2*q l^CM) := by
  by_cases hy : |z.2| ∈ Icc (3/4:ℝ) (5/4)
  · have he : F.drift t z + assigned F α CM l Hp V θ W t z -
        motion F (kernel α CM l) (weight F α l Hp) (V₀+V₁) W t z = V t z - V₀ t z := by
      simp only [motion,assigned,Pi.add_apply,hA.rough t z hz hy,self]
      abel
    rw [hs.form t.property]
    simp only [one_smul,he]
    rw [← Real.norm_eq_abs]
    have := q_pos l
    exact ((fderiv ℝ (W t) z).le_opNorm _).trans
      ((mul_le_mul ((StripMollify.derivative_le_twice_gradient _ _).trans
        (mul_le_mul_of_nonneg_left (hp.gradient _ t.property z) (by norm_num)))
        (hA.analytic t z hz hy) (norm_nonneg _) (by positivity : 0 ≤ 2*q l)).trans
        (exponent_margin l hCM))
  rw [hs.form t.property,off_bands hp t z hy]
  change |(0:ℝ)| ≤ _
  rw [abs_zero]
  exact (exp_pos _).le


/-- Any extension of the two exterior fields from their common domain
on the transition bands produces the identical residual. -/
theorem Result.extension {q₀ : Field} {B : ℕ → ℝ} {m : ℕ}
    (h : Result F α CM l Hp γ w₀ V θ V₀ V₁ W q₀ m B)
    (t : Icc 0 T) (z : Point) (u : Point)
    (hu : |z.2| ∈ Icc (3/4:ℝ) (5/4) →
      u = V t z + Kernel.convolve (HeatAnalytic.plane α) (θ t) z) :
    fderivWithin ℝ W.uncurry (slab (Icc 0 T)) (t.val,z)
        (1,F.drift t z + (u + self F α CM l Hp W t z)) =
      fderivWithin ℝ W.uncurry (slab (Icc 0 T)) (t.val,z)
        (1,F.drift t z + assigned F α CM l Hp V θ W t z) := by
  by_cases hy : |z.2| ∈ Icc (3/4:ℝ) (5/4)
  · rw [hu hy,assigned]
  simp only [h.solved.form t.property,off_bands h.profile t z hy]
  rfl

/-- Integrate the actual instantaneous supremum over the original slab,
using the two integrable envelopes at the same moving join. -/
theorem integral {p : LevelGraph.Point → ℝ} {w : Domain τ → ℝ}
    {u₀ u₁ : ℝ → ℝ} {B₀ B₁ : ℝ}
    (hα : 0 < α) (h1 : α < 1) (hp : 0 < τ) (ht : τ < T)
    (hw : ContinuousOn (joined w p).uncurry (slab (Icc 0 T)))
    (hr : Profile (Icc 0 T) (q l) (joined w p))
    (he : EarlyTransport.read w τ = slice p τ)
    (h₀ : ComparisonResidual.Vertical 0 τ (kernel α CM l) (weight F α l Hp)
      (EarlyTransport.read w) u₀ B₀)
    (h₁ : ComparisonResidual.Vertical τ T (kernel α CM l) (weight F α l Hp)
      (slice p) u₁ B₁)
    (hcost : B₀+B₁ ≤ γ/8) :
    (∫ t in (0:ℝ)..T, ComparisonAssembly.supRate (Widths.Rb α l)
      (self F α CM l Hp (joined w p)) t) ≤ γ/8 := by
  have hc := self_cont hα h1 (hp.trans ht).le F hw hr CM Hp
  refine (ComparisonResidual.budget (u := self F α CM l Hp (joined w p))
    (zero_le_one.trans (radius hα l)) hp.le ht.le hc h₀.integrable h₁.integrable
    h₀.cost h₁.cost ?_ ?_).trans hcost
  · intro t htime z _ hy
    rw [self,joined,ComparisonResidual.before _ _ htime.2]
    exact h₀.bound t htime z hy
  · intro t htime z _ hy
    rw [self,joined,ComparisonResidual.after he htime.1]
    exact h₁.bound t htime z hy

/-- The order predicate used when choosing one finite-order construction
for a prescribed scale. -/
def Local (P : Weighted.Front) (he : P.ε ≤ 1/10) (k : Constants)
    (α γ CM : ℝ) (m : ℕ) (l : ℝ) : Prop :=
    ∀ {T C Hp w₀ τ S f : ℝ} {M : ℝ → Mat} {F : Frame T M}
      {b₀ : ℝ → ℝ} {V : Icc 0 T → Point → Point} {θ : Icc 0 T → Source}
      {Z Y : LevelGraph.Point → ℝ} {V₀ V₁ : Velocity},
      0 < w₀ → Data P k m F α C CM l Hp τ S f b₀ V θ Z Y V₀ V₁ →
      ∃ w, Output P he k m F α CM l Hp γ w₀ τ f V θ Z Y V₀ V₁ w

/-- The order is fixed before taking the large-scale limit. Both
graphs use the same inverse frequency and physical velocity coefficients.
The height, the time window and the initial width are quantified after
the threshold, independently of the exterior input paths. -/
theorem uniform (P : Weighted.Front) (he : P.ε ≤ 1/10) (k : Constants) (n : ℕ)
    (hα : 0 < α) (h1 : α < 1) (hγ : 0 < γ) (hCM : 1 ≤ CM) :
    ∀ᶠ l : ℝ in atTop, Local P he k α γ CM (n+2) l := by
  have hc₁ : 0 < k.c₁ := by linarith [k.rate,k.perturbation]
  obtain ⟨E',_,hext⟩ := EarlyGraph.of_bands (n+2) hα hc₁ k.coarse_nonneg k.loss k.rough_nonneg
  obtain ⟨_,_,hconstruct⟩ := EarlyGraph.of_graphs P he n hα h1 (HeatKernel.coefficient α)
    (GevreyBump.cutoff.smooth.of_le (by simp)) (fun x hx => GevreyBump.cutoff.support x hx.le)
    GevreyBump.even k.peak k.slow k.D E' k.C₆ k.perturbation k.rate
  filter_upwards [hext,hconstruct,ComparisonGeneral.graph P he,
    ComparisonLate.both P hα h1 GevreyBump.cutoff k.lo_pos k.mode hγ]
    with l hfield hconstruct hgraph hbudget
  intro T C Hp w₀ τ S f M F b₀ V θ Z Y V₀ V₁ hw₀ h
  have hd := length_pos α CM l
  have hp := h.join.start
  have ht := h.join.stop
  have hlate := hgraph hα h1 hd (k.lo_pos.trans_le h.frequency) hp ht h.matrix h.graph
  have hfinal : EarlyGraph.Late (n+2) P l τ k.D k.C₆ k.c (Icc τ T) Z Y :=
    ⟨left_mem_Icc.mpr ht.le,uniqueDiffOn_Icc ht,hlate.admissible,
      h.graph.odd τ (left_mem_Icc.mpr ht.le),h.terminal.1,h.terminal.2⟩
  have hV := hfield _ _ h.analytic h.rough
  obtain ⟨_,w,hsol,heven,hgrad,hbound,hs₃⟩ := hconstruct τ _ hd _ _ _ _ h.join.early
    h.join.boundary _ _ _ hV _ _ _ _ h.slow hfinal
  obtain ⟨_,hz⟩ := h.windows
  obtain ⟨_,_,_,_,h₀,h₁,hcost,hsmall⟩ := hbudget hd h.frequency h.join.early hsol
    h.join.late h.join.continuous hlate.admissible hlate.smooth hlate.profile hz
  have hs : ComparisonResidual.Solves (Icc 0 T) F (kernel α CM l) (weight F α l Hp)
      (V₀+V₁) (joined w (scalar P F f Z)) :=
    ComparisonResidual.joined_solves hp ht (by omega : 1 ≤ n+2) hsol
      (fun _ _ => rfl) hlate.smooth hlate.equation
  have hr : Profile (Icc 0 T) (q l) (joined w (scalar P F f Z)) :=
    (Profile.of_early hsol.profile heven hgrad).paste hlate.profile
  refine ⟨w,hsol,heven,hV.exterior,hbound,hs,hr,residual hs h.approximation hCM hr,
    integral hα h1 hp ht hs.smooth.continuousOn hr (ComparisonResidual.terminal hp hsol)
      h₀ h₁ (hcost.trans hsmall),?_⟩
  rw [show joined w (scalar P F f Z) 0 = _ from
    ComparisonResidual.joined_before w (scalar P F f Z) ⟨0,left_mem_Icc.mpr hp.le⟩]
  unfold initial
  rw [show EarlyTransport.read w 0 = fun y => w (⟨0,left_mem_Icc.mpr hp.le⟩,y)
    from funext (EarlyTransport.read_at w ⟨0,left_mem_Icc.mpr hp.le⟩)]
  exact hs₃ _ _ _ (radius hα l) hw₀ hCM

end Gsqg.GeneralEarly

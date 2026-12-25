module

public import Gsqg.FirstTransport
public import Gsqg.FirstKernel
public import Gsqg.FirstPhysical

@[expose] public section

/-!
# Vertical Fubini formula for the first periodic correction

Only the restriction of the real correction kernel to a compact rectangle
is needed. The signed level density cancels the common lower endpoint,
including off the moving graph. This gives equality of potentials on an
open vertical neighbourhood of the whole transition region.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Gsqg.GraphFront Real Topology

namespace Gsqg.FirstCorrectionFubini

open Weighted (Front both p)
open FirstPolynomial (Cell Y)
open FirstTransport (plane)
open LevelGraph (Admissible bands)
attribute [local instance] Measure.Subtype.measureSpace
attribute [local instance] FirstIntegral.finiteFaces FirstIntegral.finitePeriod

variable {B : Front} {P t l a : ℝ} {I : Set ℝ} {Z : LevelGraph.Point → ℝ}
    {E : ℝ → ℝ → ℝ} {u : Point}

set_option maxHeartbeats 650000

abbrev rangeV := Icc (-3:ℝ) 3

theorem band_mem {y : ℝ} (hy : y ∈ both B) :
    y ∈ bands B.ε := by
  rw [← LevelVelocity.both_eq]
  exact hy

theorem difference (A : Admissible B.ε I (p B) Z) (ht : t ∈ I) (ha : |a| ≤ 3/2)
    (x : ℝ) {y : ℝ} (hy : y ∈ both B) : a - y - Z ((t,x),y) ∈ rangeV := by
  have hb := band_mem hy
  have hs := A.small ((t,x),y) ⟨⟨ht,trivial⟩,hb⟩
  have ht' : |y| ≤ 11/10 := by
    rcases hb with h|h
    · exact abs_le.mpr ⟨by linarith [h.1,A.narrow],by linarith [h.2,A.narrow]⟩
    exact abs_le.mpr ⟨by linarith [h.1,A.narrow],by linarith [h.2,A.narrow]⟩
  have h := abs_le.mp ha
  have h' := abs_le.mp hs
  have h'' := abs_le.mp ht'
  exact ⟨by linarith,by linarith⟩

/-- Give the integration boundary a measurable representative on the
entire line without assuming any regularity of Z outside the two bands. -/
def edge (B : Front) (Z : LevelGraph.Point → ℝ) (t x a : ℝ) : ℝ → ℝ :=
  (both B).indicator (fun y => a-y-Z ((t,x),y))

theorem edge_mem (A : Admissible B.ε I (p B) Z) (ht : t ∈ I) (ha : |a| ≤ 3/2)
    (x y : ℝ) : edge B Z t x a y ∈ rangeV := by
  by_cases hy : y ∈ both B
  · rw [edge,indicator_of_mem hy]; exact difference A ht ha x hy
  rw [edge,indicator_of_notMem hy]
  norm_num [rangeV]

theorem measurable_edge (A : Admissible B.ε I (p B) Z) (ht : t ∈ I) (a x : ℝ) :
    Measurable (edge B Z t x a) := by
  have h : ContinuousOn (fun y => a-y-Z ((t,x),y)) (both B) :=
    (continuousOn_const.sub continuousOn_id).sub (A.smooth.continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) (fun _ hy => ⟨⟨ht,trivial⟩,band_mem hy⟩))
  apply measurable_of_restrict_of_restrict_compl (GraphFront.both_compact B).measurableSet
  · exact (continuousOn_iff_continuous_domRestrict.mp
      (h.congr (fun _ hy => indicator_of_mem hy _))).measurable
  have he : (both B)ᶜ.domRestrict (edge B Z t x a) = fun _ => 0 :=
    funext fun y => indicator_of_notMem y.prop (fun z => a-z-Z ((t,x),z))
  rw [he]
  exact measurable_const

theorem out (A : Admissible B.ε I (p B) Z) {y : ℝ} (hy : y ∉ both B) : p B y = 0 :=
  A.support_bands (by rwa [← LevelVelocity.both_eq])

theorem plane_eq (A : Admissible B.ε I (p B) Z) (t l x a v : ℝ) :
    plane B l Z t (x,a-v) = ∫ y, {y | edge B Z t (l*x) a y < v}.indicator (p B) y := by
  rw [plane,LevelVelocity.slice,LevelGraph.W_eq_profile,MovingJoin.profile]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ both B
  · have he : a-v < y+Z ((t,l*x),y) ↔ a-y-Z ((t,l*x),y) < v := by
      constructor <;> intro h <;> linarith
    simp only [edge,Set.indicator,mem_ofPred_eq,he,hy,ite_true]
  simp only [Set.indicator,out A hy,ite_self]

theorem outside (A : Admissible B.ε I (p B) Z) (ht : t ∈ I) (ha : |a| ≤ 3/2)
    (l x : ℝ) {v : ℝ} (hv : v ∉ rangeV) : plane B l Z t (x,a-v) = 0 := by
  rw [plane_eq A]
  have he (y : ℝ) := edge_mem A ht ha (l*x) y
  rcases not_and_or.mp hv with hv|hv
  · have hn (y : ℝ) : ¬ edge B Z t (l*x) a y < v :=
      not_lt.mpr ((lt_of_not_ge hv).le.trans (he y).1)
    simp [indicator,hn]
  have hn (y : ℝ) : edge B Z t (l*x) a y < v := lt_of_le_of_lt (he y).2 (lt_of_not_ge hv)
  simp only [indicator,mem_ofPred_eq,hn,ite_true,A.zero]

theorem vertical (A : Admissible B.ε I (p B) Z) (ht : t ∈ I) (ha : |a| ≤ 3/2)
    (l x : ℝ) {g : ℝ → ℝ} (hg : ContinuousOn g rangeV) :
    (∫ v, g v * plane B l Z t (x,a-v)) =
      -(∫ y : both B, p B y * ∫ v in (0:ℝ)..(a-y-Z ((t,l*x),y)), g v) := by
  have hi : Integrable (rangeV.indicator g) :=
    (hg.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc
  refine Eq.trans ?_ ((LevelGraph.vertical_integral A.integrable A.zero hi
    (measurable_edge A ht a (l*x))).trans ?_)
  · refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only
    rw [← plane_eq A]
    by_cases hv : v ∈ rangeV
    · rw [indicator_of_mem hv]
    rw [outside A ht ha _ _ hv,mul_zero,mul_zero]
  apply congrArg Neg.neg
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := both B) (by
      intro y hy; rw [out A hy,zero_mul]),
    ← integral_subtype (GraphFront.both_compact B).measurableSet]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [edge,indicator_of_mem y.prop]
  apply congrArg (p B y * ·)
  apply intervalIntegral.integral_congr
  exact fun v hv => indicator_of_mem (uIcc_subset_Icc (by norm_num)
    (difference A ht ha (l*x) y.prop) hv) _

/-- Joint continuity on the relevant period rectangle suffices. The
extension by clipping is used only to invoke continuity of parametric
primitives on a fixed space. -/
theorem primitive (A : Admissible B.ε I (p B) Z) (ht : t ∈ I) (hu : |u.2| ≤ 3/2)
    (l : ℝ) (hE : ContinuousOn (Function.uncurry E) (Cell P ×ˢ rangeV)) :
    Continuous (fun z : Y B P => ∫ v in (0:ℝ)..(u.2-z.2-Z ((t,l*(u.1-z.1)),z.2)),
      E z.1 v) := by
  let c := fun v : ℝ => min (max v (-3)) 3
  let D := fun z : Y B P => u.2-z.2-Z ((t,l*(u.1-z.1)),z.2)
  let g := fun (z : Y B P) (v : ℝ) => E z.1 (c v)
  have hc (v) : c v ∈ rangeV :=
    ⟨le_min (le_max_right _ _) (by norm_num),min_le_right _ _⟩
  have hZ : Continuous (fun z : Y B P => Z ((t,l*(u.1-z.1)),z.2)) :=
    A.smooth.continuousOn.comp_continuous (f := fun z : Y B P => ((t,l*(u.1-z.1)),(z.2:ℝ)))
      (by fun_prop) (fun z => ⟨⟨ht,trivial⟩,band_mem z.2.prop⟩)
  have hD : Continuous D := by
    unfold D
    exact (by fun_prop : Continuous (fun z : Y B P => u.2-z.2)).sub hZ
  have hg : Continuous (Function.uncurry g) :=
    hE.comp_continuous (f := fun z : Y B P × ℝ => ((z.1.1:ℝ),c z.2))
      (by unfold c; fun_prop) (fun z => ⟨z.1.1.prop,hc _⟩)
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hg hD
    (a₀ := 0) (μ := volume)).congr ?_
  intro z
  apply intervalIntegral.integral_congr
  intro v hv
  have hv' : v ∈ rangeV := uIcc_subset_Icc (by norm_num)
    (difference A ht hu (l*(u.1-z.1)) z.2.prop) hv
  simp only [g,c,max_eq_left hv'.1,min_eq_left hv'.2]

theorem formula (A : Admissible B.ε I (p B) Z) (ht : t ∈ I) (hu : |u.2| ≤ 3/2)
    (l : ℝ) (hE : ContinuousOn (Function.uncurry E) (Cell P ×ˢ rangeV)) :
    -(∫ z : Y B P, p B z.2 * ∫ v in (0:ℝ)..(u.2-z.2-Z ((t,l*(u.1-z.1)),z.2)), E z.1 v) =
      ∫ r in Cell P, ∫ v : ℝ, E r v * plane B l Z t (u.1-r,u.2-v) := by
  have hi : Integrable (fun z : Y B P => p B z.2 * ∫ v in
      (0:ℝ)..(u.2-z.2-Z ((t,l*(u.1-z.1)),z.2)), E z.1 v) :=
    ((A.density.comp (continuous_subtypeVal.comp continuous_snd)).mul
      (primitive A ht hu l hE)).integrable_of_hasCompactSupport (μ := volume)
      (HasCompactSupport.of_compactSpace _)
  rw [Measure.volume_eq_prod] at hi
  rw [Measure.volume_eq_prod,integral_prod _ hi,← integral_neg,
    ← integral_subtype (s := Cell P) measurableSet_Icc]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  have hg : ContinuousOn (E r) rangeV :=
    hE.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hv => ⟨r.prop,hv⟩)
  exact (vertical A ht hu l (u.1-r) hg).symm

theorem physical {α : ℝ} (A : Admissible B.ε I (p B) Z) (ht : t ∈ I) (hu : |u.2| ≤ 3/2)
    (l : ℝ) (ha : 0 < α) (h1 : α < 1) (hp : 64 ≤ P) :
    -(∫ z : Y B P, p B z.2 * ∫ v in (0:ℝ)..(u.2-z.2-Z ((t,l*(u.1-z.1)),z.2)),
      FirstKernel.E GevreyBump.ρ α P z.1 v) =
      ∫ r in Cell P, ∫ v : ℝ, FirstKernel.E GevreyBump.ρ α P r v *
        plane B l Z t (u.1-r,u.2-v) := by
  apply formula A ht hu l
  intro z hz
  exact (FirstKernel.joint_smooth ha h1 GevreyBump.cutoff hp (z := z) hz.1
    ((abs_le.mpr hz.2).trans (by norm_num))).continuousAt.continuousWithinAt

/-- Local equality suffices for the comparison of physical velocities.
The slice on the left has first argument x = λ_f X. -/
theorem near {α : ℝ} (A : Admissible B.ε I (p B) Z) (ht : t ∈ I) (hu : |u.2| < 3/2)
    (l : ℝ) (ha : 0 < α) (h1 : α < 1) (hp : 64 ≤ P) :
    FirstPhysical.potential B P l (FirstKernel.E GevreyBump.ρ α P)
        (fun x y => Z ((t,x),y)) =ᶠ[𝓝 u]
    fun z => ∫ r in Cell P, ∫ v : ℝ, FirstKernel.E GevreyBump.ρ α P r v *
      plane B l Z t (z.1-r,z.2-v) := by
  have h : ∀ᶠ z : Point in 𝓝 u, |z.2| < 3/2 :=
    (continuous_snd.abs.tendsto u).eventually (gt_mem_nhds hu)
  filter_upwards [h] with z hz using physical A ht hz.le l ha h1 hp

end Gsqg.FirstCorrectionFubini

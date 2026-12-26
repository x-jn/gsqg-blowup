module

public import Gsqg.Plane.Recovery.FarDisplaced
public import Gsqg.ComparisonField

@[expose] public section

/-!
# Continuity through the moving rectangle

Translating the scalar and the observation point together fixes the
exclusion rectangle. The two sets of edges discarded in the dominated
convergence argument are edges of that fixed rectangle at the limiting
point. The wave needs no compact support.
-/

noncomputable section
open Set Filter MeasureTheory
namespace Gsqg.Plane.Recovery.Far.Displaced

open MovingFrame StripSource ComparisonField

variable {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {a : X → Point} {ν ε : X → ℝ} {q p W : X → Field} {γ R : ℝ} {k : Point → Point}

private theorem exterior (hk : Integrable k) (hp : Continuous p.uncurry)
    (hv : ∀ x y, p x y ∈ Icc (0:ℝ) 1) (γ R : ℝ) :
    Continuous (fun z : X × Point =>
      Kernel.convolve k ((region γ R)ᶜ.indicator (p z.1)) z.2) := by
  rw [continuous_iff_continuousAt]
  intro z
  apply continuousAt_of_dominated (bound := fun y => ‖k y‖)
  · refine Eventually.of_forall fun u => ?_
    have h : Continuous (p u.1) := hp.comp (continuous_const.prodMk continuous_id)
    have hm := h.measurable.indicator (region_compact γ R).measurableSet.compl
    exact (hm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.smul
      hk.aestronglyMeasurable
  · refine Eventually.of_forall fun u => ae_of_all _ fun y => ?_
    have h := indicator_unit (hv u.1) (region γ R)ᶜ (u.2-y)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h.1]
    exact mul_le_of_le_one_left (norm_nonneg _) h.2
  · exact hk.norm
  · filter_upwards [mask_continuous hp z γ R] with y hy
    have h : Continuous (fun u : X × Point => p u.1 (u.2-y)) :=
      hp.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const))
    have ht : ContinuousAt (fun u : X × Point =>
        (region γ R)ᶜ.indicator (p u.1) (u.2-y)) z := by
      apply (h.continuousAt.sub hy).congr_of_eventuallyEq
      exact Eventually.of_forall fun u => by
        by_cases hy : u.2-y ∈ region γ R <;> simp [hy]
    exact ht.smul continuousAt_const

theorem continuous_outside (hk : Integrable k) (hp : Continuous p.uncurry)
    (hv : ∀ x y, p x y ∈ Icc (0:ℝ) 1) (ha : Continuous a) (γ R : ℝ) :
    Continuous (fun z : X × Point =>
      Kernel.convolve k (outside (region γ R) (a z.1) (p z.1)) z.2) := by
  let w (x : X) (y : Point) := p x (y-a x)
  have hw : Continuous w.uncurry :=
    hp.comp (continuous_fst.prodMk (continuous_snd.sub (ha.comp continuous_fst)))
  have h := exterior hk hw (fun x y => hv x (y-a x)) γ R
  refine (h.comp (continuous_fst.prodMk (continuous_snd.add (ha.comp continuous_fst)))).congr ?_
  exact fun z => (translate_mask k (p z.1) (region γ R)ᶜ (a z.1) z.2).symm

theorem continuous_correction (hk : Integrable k)
    (hq : Continuous q.uncurry) (hu : ∀ x y, q x y ∈ Icc (0:ℝ) 1)
    (hp : Continuous p.uncurry) (hv : ∀ x y, p x y ∈ Icc (0:ℝ) 1)
    (hw : Continuous W.uncurry) (hb : ∀ x y, W x y ∈ Icc (0:ℝ) 1)
    (hν : Continuous ν) (hε : Continuous ε) (ha : Continuous a) (γ R : ℝ) :
    Continuous (fun z : X × Point =>
      correction k (ν z.1) (ε z.1) (a z.1) (region γ R) (q z.1) (p z.1) (W z.1) z.2) := by
  have h := (smooth_cont hk hq hu).sub ((smooth_cont hk hw hb).comp
    (continuous_fst.prodMk (continuous_snd.add (ha.comp continuous_fst))))
  have h' := (hε.comp continuous_fst).smul (continuous_outside hk hp hv ha γ R)
  refine ((hν.comp continuous_fst).smul (h.add h')).congr ?_
  intro z
  have hq' : Continuous (q z.1) := hq.comp (continuous_const.prodMk continuous_id)
  have hp' : Continuous (p z.1) := hp.comp (continuous_const.prodMk continuous_id)
  have hw' : Continuous (W z.1) := hw.comp (continuous_const.prodMk continuous_id)
  exact (correction_eq hk hq'.measurable (hu z.1) hp'.measurable (hv z.1)
    hw'.measurable (hb z.1) (region_compact γ R).measurableSet (ν z.1) (ε z.1) (a z.1) z.2).symm

theorem continuous_reference {α d C B : ℝ} {ρ : ℝ → ℝ} {A : X → Mat}
    {U : X → Point → Point} {K L : Set Point}
    (hα : 0 < α) (h1 : α < 1) (hc : HeatCutoff.Cutoff ρ C) (hd : 0 < d)
    (hγ : γ ≤ 1/16) (R : ℝ)
    (hA : Continuous A) (hU : Continuous U.uncurry)
    (hq : Continuous q.uncurry) (hK : IsCompact K) (hqk : ∀ x y, q x y ≠ 0 → y ∈ K)
    (hp : Continuous p.uncurry) (hL : IsCompact L) (hpl : ∀ x y, p x y ≠ 0 → y ∈ L)
    (hv : ∀ x y, p x y ∈ Icc (0:ℝ) 1)
    (hw : Continuous W.uncurry) (hb : ∀ x y, W x y ∈ Icc (0:ℝ) 1)
    (hν : Continuous ν) (hε : Continuous ε) (ha : Continuous a) (ha' : ∀ x, ‖a x‖ ≤ B) :
    Continuous (fun z : X × Point =>
      reference α ρ d (ν z.1) (ε z.1) (A z.1) (U z.1) (a z.1) (region γ R)
        (q z.1) (p z.1) (W z.1) z.2) := by
  have hi : Integrable (VelocityPhysical.cutoff α ρ d) :=
    Kernel.velocity_integrable α _ hα h1 (hc.smooth.of_le (by simp))
      (fun _ hr => hc.support _ hr.le) (inv_pos.mpr hd)
  have h₁ := (hA.comp (continuous_fst (Y := Point))).clm_apply continuous_snd
  have h₂ := (hν.comp continuous_fst).smul (smooth_cont hi hw hb)
  have h₃ := hU.comp (continuous_fst.prodMk (continuous_snd.sub (ha.comp continuous_fst)))
  have h₄ := continuous_shifted_field (f := q) hc hd α ha ha' hν hq hK hqk MeasurableSet.univ
  simp only [shiftedMask,preimage_univ,indicator_univ] at h₄
  have h₅ := continuous_shifted_field (f := p) hc hd α ha ha' (hν.mul hε) hp hL hpl
    (region_compact γ R).measurableSet.compl
  let w (x : X) (y : Point) := p x (y-a x)
  have h : Continuous w.uncurry :=
    hp.comp (continuous_fst.prodMk (continuous_snd.sub (ha.comp continuous_fst)))
  have hm (x : X) (y : Point) : |w x y| ≤ 1 := by
    dsimp [w]
    rw [abs_of_nonneg (hv _ _).1]
    exact (hv _ _).2
  obtain ⟨_,hl⟩ := plane_bound hα h1 hc
  have h₆ := ((hν.mul hε).comp continuous_fst).smul (rough_cont hl h hγ hm R)
  exact ((((h₁.add h₂).add h₃).add h₄).add h₅).add h₆

end Gsqg.Plane.Recovery.Far.Displaced

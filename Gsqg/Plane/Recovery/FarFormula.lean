module

public import Gsqg.Plane.Recovery.Split
public import Gsqg.Plane.Recovery.FarSplit
public import Gsqg.Plane.Recovery.CompareInputs
public import Gsqg.Plane.Core.Input.Recovery

@[expose] public section

/-!
# The physical velocity error on the central chart

The actual transported densities give the three smooth terms. The full
young kernel on the central rectangle occurs in both velocities. Its
cancellation leaves a difference of current profiles and a masked tail,
each acted on by the same integrable cutoff kernel.
-/

noncomputable section
open Set MeasureTheory
namespace Gsqg.Plane.Recovery

open StripSpace (Parameters)
open VelocityPhysical (cutoff)

set_option maxRecDepth 12000

/-- The reference wave need not have compact horizontal support. -/
theorem Far.cutoff_sub {α C d : ℝ} {ρ : ℝ → ℝ} {q w : Field}
    (hα : 0 < α) (h1 : α < 1) (hc : HeatCutoff.Cutoff ρ C) (hd : 0 < d)
    (hq : Measurable q) (hk : HasCompactSupport q) (hu : ∀ y, q y ∈ Icc (0:ℝ) 1)
    (hw : Measurable w) (hb : ∀ y, w y ∈ Icc (0:ℝ) 1) (z : Point) :
    Kernel.convolve (cutoff α ρ d) (q-w) z =
      Kernel.convolve (cutoff α ρ d) q z - Kernel.convolve (cutoff α ρ d) w z := by
  have : (volume : Measure Point).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  have hi : Integrable (cutoff α ρ d) :=
    Kernel.velocity_integrable α _ hα h1 (hc.smooth.of_le (by simp))
      (fun _ hr => hc.support _ hr.le) (inv_pos.mpr hd)
  have hj : Integrable (fun y => w y • cutoff α ρ d (z-y)) :=
    (hi.comp_sub_left z).bdd_smul 1 hw.aestronglyMeasurable (.of_forall fun y => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hb y).1]
      exact (hb y).2)
  rw [Kernel.convolve_eq,Kernel.convolve_eq,Kernel.convolve_eq,
    ← integral_sub (Far.cutoff_integrable hα h1 hc hd hq hk hu z) hj]
  simp only [Pi.sub_apply,sub_smul]

private theorem assemble_formula (o v₁ v₂ k₁ k₂ k₃ k₄ : Point) (ν μ : ℝ) :
    o + ν • (v₁ + k₁) + μ • (k₂ + v₂ + k₃) =
      o + ν • v₁ + μ • v₂ + μ • k₂ + ν • k₄ + ν • (k₁ - k₄) + μ • k₃ := by
  simp only [smul_add,smul_sub]
  abel

set_option maxHeartbeats 800000 in
theorem formula {p : Core.Plan} {a : Parameters} {d : Core.Scene p a} {n : ℕ}
    {A : Set a.enlarge.space} (hr : p.Ready a) (s : d.Stage n A) (ham : s.Matched) (x : A)
    {u : GeneralInputs.Datum (p.params a n)}
    (reads : Core.InputReads u (d.M n x.val) (s.reference x) (s.frame x)
      (fun t => V₀ d x.val (s.frame x) t) (fun t => source d x.val (s.frame x) t))
    {B K : ℝ} {q₀ : Field} {W : Path}
    (i : ComparisonData.Inputs d x.val n (s.frame x) B K q₀ W (Core.stripVelocity u W)) :
    i.Formula GevreyBump.ρ := by
  intro t z hz
  obtain ⟨hq,hk,hu,_⟩ := fhat_regular hr.box d x.val (s.frame x) t
  obtain ⟨hp,hl,hv,_⟩ := phat_regular hr.box d x.val (s.frame x) t
  have hw : Continuous (W t) := continuousOn_univ.mp (i.strip.cont.uncurry_left t.val t.property)
  have hs := Far.split hr.box.αpos hr.box.αlt GevreyBump.cutoff (p.params a n).d_pos
    hq.measurable hk hu z
  have ht := Far.split_late hr.box.αpos hr.box.αlt GevreyBump.cutoff (p.params a n).d_pos
    hp.measurable hl hv (StripSource.region_compact p.γ (p.params a n).R).measurableSet z
  have he := Far.cutoff_sub hr.box.αpos hr.box.αlt GevreyBump.cutoff (p.params a n).d_pos
    hq.measurable hk hu hw.measurable (i.strip.range _ t.property) z
  rw [residual hr.box d x.val (s.frame x) t z,K_eq,K_eq,hs,ht,
    reads.plan_assigned hr (ham x) W t z hz,← late_eq d x.val (s.frame x) t hr.box,he]
  simp only [V₀,Pi.add_apply,selfField,outerField,Far.field,Pi.smul_apply]
  exact assemble_formula _ _ _ _ _ _ _ _ _

end Gsqg.Plane.Recovery

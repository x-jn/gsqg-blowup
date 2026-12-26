module

public import Gsqg.KernelLinearCutoff

/-!
# The differentiated cutoff limit at one physical label

The zero-mode correction of the infinite potential is included in
the operator. The error estimate is evaluated after differentiation
and hence needs no bound on a choice of additive constant.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Gsqg.Plane.Seed.Reference

open VerticalJet (domain Jet)
open AnalyticGraph (mass IsGraph)
open KernelLinearCutoff (weight)
open GevreyBump (ρ)
open KernelExpansion (slab)
open StarProduct (synth)

variable {μ : Measure ℝ} {α ε l x : ℝ} {p : ℝ → ℝ} {g : ℝ → Jet (domain ε) 1}

/-- Undo the affine change of horizontal coordinate in a derivative,
including the complex-to-real conversion. -/
theorem unscale {b : ℝ → ℝ} {z : ℂ} (hl : 0 < l)
    (h : HasDerivAt (fun s : ℝ => (b (x+l*s) : ℂ)) z 0) :
    l * deriv b x = z.re := by
  have hd : HasDerivAt (fun s : ℝ => b (x+l*s)) z.re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h
  have he := hd.scomp_of_eq x (((hasDerivAt_id' x).sub_const x).div_const l) (by simp)
  have haff : ∀ w : ℝ, x+l*((w-x)/l) = w := by
    intro w
    field_simp
    ring
  simp only [Function.comp_def,haff] at he
  rw [he.deriv,smul_eq_mul,← mul_assoc,mul_one_div_cancel hl.ne',one_mul]

/-- Pointwise consequence of convergence in the graph norm. -/
theorem synth_zero {H : ℝ → ℝ → C(domain ε,ℂ)}
    (hg : ∀ d : ℝ, 8 ≤ d → IsGraph μ 0 0 l (H d))
    (hm : Tendsto (fun d => mass μ 0 0 l (H d)) atTop (𝓝 0))
    (x : ℝ) (y : domain ε) :
    Tendsto (fun d => (synth μ (H d) x y).re) atTop (𝓝 0) := by
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hm
  rw [ENNReal.toReal_zero] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop (8:ℝ)] with d hd
  rw [Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans
    (((synth μ (H d) x).norm_coe_le_norm y).trans ((hg d hd).synth_bound le_rfl x))

/-- Apply a real-space identification of the finite potential at every
horizontal coordinate. The limit is the infinite differentiated flux. -/
theorem derivative_limit [SigmaFinite μ] (hp : KernelProfile.Signed ε p)
    (ha : 0 < α) (h1 : α < 1) (hm : GraphFrequency.StripMeasure μ)
    (hl : 0 < l) (hg : IsGraph μ 1 0 l g)
    (hsmall : mass μ 1 0 l g ≤ ENNReal.ofReal (1/32)) (hr : GraphIncrement.RealGraph μ g)
    (x : ℝ) (y : domain ε) {B : ℝ → ℝ → ℝ}
    (hB : ∀ d : ℝ, 8 ≤ d → ∀ w : ℝ,
      Integrable (KernelDomain.finiteOriginal μ ρ d α (weight p) l w y g) (slab (domain ε)) →
      (∫ z, KernelDomain.finiteOriginal μ ρ d α (weight p) l w y g z ∂slab (domain ε)) =
        (B d w : ℂ)) :
    Tendsto (fun d => l * deriv (B d) x) atTop
      (𝓝 (KernelAssembly.operatorDx μ α (weight p) l x y g).re) := by
  obtain ⟨H,hH,hlim⟩ := KernelLinearCutoff.nl_N5_d_limit hp TruncatedDrift.gevrey_window
    GevreyBump.cutoff.smooth GevreyBump.even ha h1 hm hl hg hsmall hr
  have he := synth_zero (fun d hd => (hH d hd).1) hlim x y
  have ht := he.const_add (KernelAssembly.operatorDx μ α (weight p) l x y g).re
  rw [add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (8:ℝ)] with d hd
  have hd' := (hH d hd).2
  have hu := (hd' x y).2
  simp_rw [fun w => hB d hd w (hd' w y).1] at hu
  exact (unscale hl hu).symm

end Gsqg.Plane.Seed.Reference

module

public import Gsqg.SlowProjection

@[expose] public section

/-!
# From the kernel expansion back to the finite physical graph

The integrability inputs are on the actual product (r,y'). In particular
we never integrate the complex Fourier series term by term in this file.
The two applications are the graph itself and its constant zeroth term.
-/

noncomputable section
open Set MeasureTheory
namespace Gsqg.SlowPotential
open Weighted (Front both)
open VerticalJet
open SlowStrip SlowSynthesis
open SlowProfile (output)
open KernelAssembly (physical finitePrimitive)
open KernelExpansion (slab row)
open GraphFront (signed)
open LevelVelocity (Gd)
open LevelGraph (graphOp)
open GraphIncrement (profile)
open KernelInfinity (coeff domain_compact)

variable {α d : ℝ} {ρ : ℝ → ℝ} {B : Front} {p : Scales} {m : ℕ}

def data (B : Front) (ρ : ℝ → ℝ) (α d : ℝ) (lam : ℝ → ℝ) (Z : LevelGraph.Point → ℝ)
    (t x y : ℝ) (z : Point) : ℂ :=
  -signed B z.2 * ↑(finitePrimitive ρ d α (coeff α) z.1
    (y-z.2 + Z ((t,x),y) - Z ((t,x-lam t*z.1),z.2)))

theorem integrate {lam : ℝ → ℝ} {Z : LevelGraph.Point → ℝ} {t x y : ℝ}
    (hi : Integrable (data B ρ α d lam Z t x y) (slab (domain B.ε))) :
    (∫ z, data B ρ α d lam Z t x y z ∂slab (domain B.ε)) =
      (graphOp (Gd ρ α d) (Weighted.p B) lam Z t x y : ℂ) := by
  rw [integral_prod _ hi,graphOp,Complex.ofReal_neg,← integral_complex_ofReal,← integral_neg]
  apply integral_congr_ae
  filter_upwards with r
  have hs (v : ℝ) (hv : v ∉ domain B.ε) : data B ρ α d lam Z t x y (r,v) = 0 := by
    have ho : v ∉ both B := by rw [SlowProjection.both_eq]; exact hv
    simp [data,signed,Weighted.p,GraphFront.phi_out B ho]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hs,← integral_complex_ofReal,← integral_neg]
  apply integral_congr_ae
  filter_upwards with v
  simp only [data,signed,finitePrimitive,LevelVelocity.Gd_eq,Complex.ofReal_mul,neg_mul,coeff]

theorem row_integrable (he : B.ε ≤ 1/10) (hα : 0 < α) (ha : α < 1)
    (hρ : TruncatedDrift.Window ρ) (hd : 8 ≤ d) {y : ℝ} (hy : y ∈ domain B.ε) :
    Integrable (row (finitePrimitive ρ d α (coeff α)) (signed B) y) (slab (domain B.ε)) := by
  have hC := (HeatKernel.coefficient_pos hα ha).le
  have hc := KernelExpansion.finite_controlled hα ha hC hρ.measurable hρ.bound hρ.support hd
  have hS := KernelSeries.of_signed (KernelProfile.Signed.front B he) hα ha hC (le_refl 0)
    (χ := fun _ => 1) measurable_const (by simp)
  have hD := KernelExpansion.domain_diameter he hy
  have : IsFiniteMeasure (volume.restrict (domain B.ε)) :=
    isFiniteMeasure_restrict.mpr (domain_compact B.ε).measure_lt_top.ne
  refine (hc.row_P hα ha hC hS.regular.continuous hS.profile_bound
    (domain_compact B.ε).measurableSet hD).congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem (domain_compact B.ε).measurableSet)] with z hz
  simp only [row,finitePrimitive,KernelExpansion.P_finite hα ha hC hρ.plateau hd z.1
    (hD _ hz),signed]

theorem zero (he : B.ε ≤ 1/10) (hα : 0 < α) (ha : α < 1)
    (hρ : TruncatedDrift.Window ρ) (hd : 8 ≤ d) {y : ℝ} (hy : y ∈ domain B.ε)
    (lam : ℝ → ℝ) (t x : ℝ) :
    (∫ z, row (finitePrimitive ρ d α (coeff α)) (signed B) y z ∂slab (domain B.ε)) =
      (graphOp (Gd ρ α d) (Weighted.p B) lam 0 t x y : ℂ) := by
  have hr : row (finitePrimitive ρ d α (coeff α)) (signed B) y =
      data B ρ α d lam 0 t x y := by
    funext z
    simp only [row,data,Pi.zero_apply,add_zero,sub_zero]
  have hi := row_integrable he hα ha hρ hd hy
  rw [hr] at hi ⊢
  exact integrate hi

/-- Apply this with the lower-order slice used in Proposition 3.9.
Equality of zeroth coordinates at synthesis suffices. -/
theorem perturbed {f : p.Fourier (domain B.ε) m} {t : p.I}
    {g : ℝ → Jet (domain B.ε) 1} {x y : ℝ}
    (hg : ∀ X : ℝ, profile (StarProduct.synth volume g X) =
      Compactness.rep (coord (domain B.ε) m 0 (synthesis 0 f t X)))
    (hi : Integrable (physical volume (finitePrimitive ρ d α (coeff α)) (signed B)
      (p.scale t) x y g) (slab (domain B.ε))) :
    (∫ z, physical volume (finitePrimitive ρ d α (coeff α)) (signed B) (p.scale t) x y g z
      ∂slab (domain B.ε)) = (graphOp (Gd ρ α d) (Weighted.p B) p.scale (output f) t x y : ℂ) := by
  have ho (X Y : ℝ) : (profile (StarProduct.synth volume g X) Y).re = output f ((t,X),Y) := by
    rw [hg,SlowProfile.output_eq]
    rfl
  have hp : physical volume (finitePrimitive ρ d α (coeff α)) (signed B) (p.scale t) x y g =
      data B ρ α d p.scale (output f) t x y := by
    funext z
    simp only [physical,GraphIncrement.delta,data,Complex.sub_re,ho,← add_sub_assoc]
  rw [hp] at hi ⊢
  exact integrate hi



end Gsqg.SlowPotential

module

public import Gsqg.Plane.Seed.GraphCutoff
public import Gsqg.SlowPotential

/-!
# Passage from the finite potential to the level graph on the plane

The equality is used only on the two physical bands. The representative
of a synthesized graph away from those bands is immaterial.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Gsqg.GraphFront

namespace Gsqg.Plane.Seed.Reference

open VerticalJet (domain Jet)
open AnalyticGraph (mass IsGraph)
open KernelExpansion (slab)
open KernelDomain (finiteOriginal)
open GraphFront (signed)
open GraphIncrement (profile)
open StarProduct (synth)
open GevreyBump (ρ)
open LevelVelocity (Gd)

variable {μ : Measure ℝ} {α d l t : ℝ} {F : Weighted.Front}
    {g : ℝ → Jet (domain F.ε) 1} {Z : LevelGraph.Point → ℝ}

/-- Absolute convergence of the product integral is the only
integrability input for identifying a finite bracket. -/
theorem finite_bracket
    (hZ : ∀ x, ∀ y ∈ domain F.ε, Z ((t,x),y) = (profile (synth μ g x) y).re)
    (x : ℝ) (y : domain F.ε)
    (hi : Integrable (finiteOriginal μ ρ d α (signed F) l x y g) (slab (domain F.ε))) :
    (∫ z, finiteOriginal μ ρ d α (signed F) l x y g z ∂slab (domain F.ε)) =
      (LevelGraph.bracket (Gd ρ α d) (Weighted.p F) (fun _ => l) Z 1 0 0 t y x : ℂ) := by
  have he : finiteOriginal μ ρ d α (signed F) l x y g =ᵐ[slab (domain F.ε)]
      SlowPotential.data F ρ α d (fun _ => l) Z t x y := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (KernelInfinity.domain_compact F.ε).measurableSet)] with z hz
    simp only [finiteOriginal,KernelDomain.physical,KernelDomain.height,
      KernelDomain.shift,GraphIncrement.delta,SlowPotential.data,
      Complex.sub_re,hZ _ _ y.property,hZ _ _ hz,← add_sub_assoc]
  rw [integral_congr_ae he,SlowPotential.integrate (hi.congr he)]
  simp [LevelGraph.bracket]

/-- The horizontal derivative is taken before removal of the cutoff.
No vertical copies of the scalar occur. -/
theorem bracket_limit [SigmaFinite μ] (he : F.ε ≤ 1/10)
    (ha : 0 < α) (h1 : α < 1) (hm : GraphFrequency.StripMeasure μ)
    (hl : 0 < l) (hg : IsGraph μ 1 0 l g)
    (hsmall : mass μ 1 0 l g ≤ ENNReal.ofReal (1/32)) (hr : GraphIncrement.RealGraph μ g)
    (hZ : ∀ x, ∀ y ∈ domain F.ε, Z ((t,x),y) = (profile (synth μ g x) y).re)
    (x : ℝ) (y : domain F.ε) :
    Tendsto (fun d => l * deriv (LevelGraph.bracket (Gd ρ α d)
      (Weighted.p F) (fun _ => l) Z 1 0 0 t y) x) atTop
      (𝓝 (KernelAssembly.operatorDx μ α (signed F) l x y g).re) :=
  derivative_limit (B := fun d =>
    LevelGraph.bracket (Gd ρ α d) (Weighted.p F) (fun _ => l) Z 1 0 0 t y)
    (KernelProfile.Signed.front F he) ha h1 hm hl hg hsmall hr x y
    (fun _ _ w hi => finite_bracket hZ w y hi)

end Gsqg.Plane.Seed.Reference

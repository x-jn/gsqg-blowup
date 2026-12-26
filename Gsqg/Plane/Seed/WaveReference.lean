module

public import Gsqg.Plane.Seed.Graph
public import Gsqg.Plane.Seed.Kernel
public import Gsqg.Plane.Seed.WaveExact
public import Gsqg.Plane.Seed.WaveVertical

/-!
# The full reference profile before the initial horizontal cutoff

All conclusions concern a single scalar on the plane. In particular,
its unforced transport equation and the Jacobian sampled at the
origin use the same absolutely convergent planar convolution.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace Gsqg.Plane.Seed

open FirstStretch (full time)
open FirstMatrix (scalar)

/-- The reference part of the first-strip proposition on the plane. -/
structure ReferenceWave (α c A L f : ℝ) (W : Path) : Prop extends WaveControl α c A L f W where
  smooth : WaveSmooth L f W
  support : ∀ t ∈ full L, ∀ z : Point, 23/20 ≤ |z.2| → W t z = 0
  absolute : ∀ t ∈ full L, ∀ x : Point,
    Integrable (fun z => W t z • Local.pointKernel α (x-z))
  gradient : ∀ t ∈ full L,
    HasFDerivAt (Local.K α (W t)) (fderiv ℝ (Local.K α (W t)) 0) 0
  periodic : ∀ t ∈ full L, ∀ x y,
    Local.K α (W t) (x+2*Real.pi/f,y) = Local.K α (W t) (x,y)
  odd : ∀ t ∈ full L, ∀ z, Local.K α (W t) (-z) = -Local.K α (W t) z
  equation : ∀ t ∈ full L, ∀ z, HasDerivWithinAt (fun s => W s z)
    (-(fderiv ℝ (W t) z (Local.K α (W t) z))) (full L) t
  dominated : ∀ t ∈ full L, ∀ z,
    |(Local.K α (W t) z).2| ≤ verticalRate α W t
  integrable : IntervalIntegrable (verticalRate α W) volume 0 (time L)
  vertical_bound : (∫ t in (0:ℝ)..time L, verticalRate α W t) ≤ (1/16) / 8
  exact_matrix : FirstMatrix.Result c A L f (fun t => fderiv ℝ (Local.K α (W t)) 0)

set_option maxRecDepth 8192 in
/-- For every interior exponent, the front constants and the
frequency interval are fixed uniformly over all large initial scales. -/
theorem reference_wave {α : ℝ} (ha : 0 < α) (hu : α < 1) :
    ∃ c A lo hi : ℝ, 0 < c ∧ c ≤ A ∧ 0 < lo ∧ lo ≤ hi ∧ ∀ᶠ L : ℝ in atTop,
      ∃ f ∈ Icc lo hi, ∃ W : Path, ReferenceWave α c A L f W := by
  obtain ⟨C,hker⟩ := kernel_control ha hu
  obtain ⟨ε,hε,h⟩ := wave_uniform ha hu hker
  obtain ⟨P,he,hP,lo,hi,hlo,hhi,hG⟩ := reference_graph_good ha hu hε
  obtain ⟨c,A,hc,hA,hw⟩ := h P he hP lo hi hlo hhi
  refine ⟨c,A,lo,hi,hc,hA,hlo,hhi,?_⟩
  filter_upwards [hG,hw,eventually_gt_atTop (0:ℝ)] with L hgraph hw hL
  obtain ⟨f,u,R,G,z,g,Z,hf,hm,hg,hzero,ht,hs⟩ := hgraph
  have hW := hw g hf hm hg hzero ht
  obtain ⟨hI,hdom,hV⟩ := hW.vertical_integral hu hker hL
  refine ⟨f,hf,scalar P f Z,⟨hW,hs,?_,?_,?_,?_,?_,?_,hdom,hI,hV,?_⟩⟩
  · exact fun t h z => (hg.profile hL h z).2.2
  · intro t h x
    obtain ⟨K,hK⟩ := SlabKernel.bounds α
    rw [Recovery.pointKernel_eq,SlabKernel.plane_eq]
    exact (hK.integral ha hu (by norm_num) (hW.layer t h) le_rfl x).1
  · intro t h
    exact (SlabKernel.has_derivative ha hu (by norm_num) (hW.layer t h)
      (SlabKernel.small_plateau (hW.plateau t h))).differentiableAt.hasFDerivAt
  · exact fun t h => periodic_velocity (hs.periodic t h) α
  · exact fun t h => (hW.layer t h).odd_velocity α
  · exact WaveFlow.unforced ha hu hker hL (hlo.trans_le hf.1) hg ht
  · exact hW.result ha hu hker (hc.le.trans hA) hL

end Gsqg.Plane.Seed

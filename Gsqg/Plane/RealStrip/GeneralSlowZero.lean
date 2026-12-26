module

public import Gsqg.GeneralSlow
public import Gsqg.SourceCouplingSlow

@[expose] public section

/-!
# The zero slow solution in spectral coordinates

The pure Lebesgue density is represented in the mixed space by setting
all integer atoms to zero. The vanishing statement for the whole path
uses one exceptional set for all times, including the left extension.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.GeneralSlow

open MeasureTheory Set

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000

open SlowStrip (Scales)
open SlowFixedContinuous (forget)
open SlowProjection (project)
open SlowRetime (Input pull)
open VerticalJet (domain)
open Mixed (mixed)

variable {m n : ℕ} {e : ℝ} {p : Scales}

theorem density_zero (h : n ≤ m) {u : p.Fourier (domain e) m} (hu : u = 0) :
    forget (p := p) (project (p := p) h u) = 0 := by
  rw [hu,project,forget]
  let a := (SlowFixedContinuous.remove p (VerticalJet.Jet (domain e) n)).op
  let b := SlowProjection.lift p (SlowProjection.lower (D := domain e) h)
  exact (congrArg a b.map_zero).trans a.map_zero

/-- The physical-time path used by the source vanishes on a single
full-measure set of frequencies, independently of the inverse clock. -/
theorem source_zero (F : Weighted.Front) (hm : 1 ≤ m)
    {u : p.Fourier (domain F.ε) m} (hu : u = 0) (τ : ℝ → p.I) :
    ∀ᵐ k ∂mixed, ∀ t : ℝ, SourceCouplingSlow.path F hm u τ t k = 0 := by
  rw [hu]
  apply Mixed.ae_mixed_iff.mpr
  refine ⟨?_, fun n t => SourceCouplingSlow.path_int hm t n⟩
  have hi : ∀ᵐ k : ℝ, k ∉ range Mixed.integers :=
    (countable_range Mixed.integers).ae_notMem volume
  filter_upwards [hi,
    Lp.coeFn_zero C(p.I,VerticalJet.Jet (domain F.ε) m) 1 (volume : Measure ℝ)] with k hk hz t
  simp only [SourceCouplingSlow.path,Mixed.ofDensity,Mixed.assemble,dite_eq_right hk,
    Scales.Symbol.raw,hz,Pi.zero_apply,zero_apply,smul_zero,map_zero]

variable {I J : Type*} [MetricSpace I] [CompactSpace I] [MetricSpace J] [CompactSpace J]
  {E : Type*} [NormedAddCommGroup E]

theorem pull_zero {u : Input I E} (hu : u = 0) (a : C(J,I)) :
    pull u a =ᵐ[mixed] 0 := by
  rw [hu]
  apply Mixed.ae_mixed_iff.mpr
  refine ⟨?_, fun n => SlowRetime.atoms 0 a n⟩
  filter_upwards [SlowRetime.values (0 : Input I E) a,
    Lp.coeFn_zero C(I,E) 1 (volume : Measure ℝ)] with k hk hz
  refine ContinuousMap.ext fun t => ?_
  rw [hk,hz]
  rfl

theorem path_zero {f : ℝ → E} (hf : f =ᵐ[mixed] 0) (hi : Integrable f mixed) :
    hi.toL1 f = 0 :=
  Lp.ext ((hi.coeFn_toL1.trans hf).trans (Lp.coeFn_zero E 1 mixed).symm)

end Gsqg.Plane.RealStrip.GeneralSlow

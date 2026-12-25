module

public import Gsqg.GeneralOutputsAssembly

@[expose] public section

/-!
# Convergence on the physical strip with a moving join

§5.11, Steps 4 and 5. The two physical joining values are compared
globally on the plane at their respective times. On each spatial ball
the early transport and the late graph have common time bounds along
a convergent sequence. This yields uniform convergence on the whole
closed slab, including either order of the joining times.
-/

noncomputable section
namespace Gsqg.GeneralOutputsAssembly.Matched

open Set Filter Metric
open scoped Topology
open GeneralInputs (Params)
open GeneralClock (Clock)
open GeneralExterior (Fields)
open ComparisonStability (Extra)
open ComparisonGeneral (Constants)
open EarlyKernel (Domain)
open EarlyLate (joined)
open EarlySpectral (Fourier)

set_option maxRecDepth 16000
set_option maxHeartbeats 900000

variable {s : Params} {lo hi S f : ℝ}
  {b : Clock s lo hi f} {P : Weighted.Front} {he : P.ε ≤ 1/10}
  {k : Constants} {m : ℕ}
  {Z Y : GeneralInputs.Datum s → LevelGraph.Point → ℝ}
  {w : ∀ x, Domain (b.joining x) → ℝ}
  {U : GeneralInputs.Datum s → Fourier s.Q P.ε}
  (h : Matched P he k m b S Z Y w)

include h in
/-- Each graph is evaluated at its own physical joining time. -/
theorem join_continuous (hx : Extra P k s.α m s.l)
    (hc : GeneralWaves.Spectral b Z U) :
    Continuous fun x => UniformFun.ofFun
      (joined P (fun x : GeneralInputs.Datum s => x.frame) f Z w x (b.joining x)) := by
  rw [continuous_iff_seqContinuous]
  intro u x hu
  apply UniformFun.tendsto_iff_tendstoUniformly.mpr
  exact EarlySpectral.join (h.graphs hx) hc.represents (fun y => (b.join y).boundary)
    (hc.limit u x hu)

include h in
/-- No ordering assumption on the converging joining times. -/
theorem slab (d : Fields s) (hx : Extra P k s.α m s.l)
    (hc : GeneralWaves.Spectral b Z U)
    {u : ℕ → GeneralInputs.Datum s} {x : GeneralInputs.Datum s}
    (hu : Tendsto u atTop (𝓝 x)) (R : ℝ) :
    TendstoUniformlyOn
      (fun n => (joined P (fun x : GeneralInputs.Datum s => x.frame) f Z w (u n)).uncurry)
      (joined P (fun x : GeneralInputs.Datum s => x.frame) f Z w x).uncurry atTop
      (s.I ×ˢ closedBall (0:Point) R) := by
  obtain ⟨_,hs⟩ := h.solved hx
  have g := h.graphs hx
  have hl := b.coefficients.limits b.pos b.mem hu
  have hv := hc.represents.converges (fun y => (b.mem y).1)
    (fun y => (b.join y).late.rescale) (hc.limit u x hu) hl.clock
  have ht : EarlyStability.Late (g.stitched hs x) (fun n => g.stitched hs (u n)) :=
    ⟨g.time_bound hs d.input b.coefficients.physical hu,g.overlap hl hv⟩
  obtain ⟨_,hg⟩ := EarlyStability.kernel (κ := HeatKernel.coefficient s.α)
    d.valid.alpha d.valid.upper (GevreyBump.cutoff.smooth.of_le (by simp))
    (fun y hy => GevreyBump.cutoff.support y hy.le) d.cutoff
  obtain ⟨_,h₀,h₁⟩ := hs.uniform_valid b.coefficients.physical hu
  exact ht.ball hg h₀ h₁ hl.joining (d.input.coefficients hl hu b.mem w) R


/-- The actual scalar on its closed physical slab. -/
def cylinder (x : GeneralInputs.Datum s) : C(s.I × Point,ℝ) :=
  ⟨fun z => joined P (fun y : GeneralInputs.Datum s => y.frame) f Z w x z.1 z.2,
   (h.output x).comparison.smooth.continuousOn.comp_continuous
     (continuous_fst.subtypeVal.prodMk continuous_snd)
     (fun z => ⟨z.1.property,trivial⟩)⟩

theorem continuous_cylinder (d : Fields s) (hx : Extra P k s.α m s.l)
    (hc : GeneralWaves.Spectral b Z U) : Continuous h.cylinder := by
  rw [continuous_iff_seqContinuous]
  intro u x hu
  apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
  intro K hK
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn (f := Prod.snd) continuous_snd.continuousOn
  exact ((h.slab d hx hc hu R).comp
    (fun z : s.I × Point => ((z.1 : ℝ),z.2))).mono
      (fun z hz => ⟨z.1.property,mem_closedBall_zero_iff.mpr (hR z hz)⟩)

include h in
theorem joint (d : Fields s) (hx : Extra P k s.α m s.l)
    (hc : GeneralWaves.Spectral b Z U) :
    Continuous fun z : GeneralInputs.Datum s × (s.I × Point) =>
      joined P (fun x : GeneralInputs.Datum s => x.frame) f Z w z.1 z.2.1 z.2.2 :=
  ((h.continuous_cylinder d hx hc).comp continuous_fst).eval continuous_snd

end Gsqg.GeneralOutputsAssembly.Matched

module

public import Gsqg.Plane.Recovery.Derivative
public import Gsqg.Plane.Core.Plan
public import Gsqg.Plane.Core.Packets.Geometry
public import Gsqg.ComparisonData

/-!
# Inputs to comparison of a physical packet

The fixed coefficient and initial slice use the original compact parameter
space. All transport and differentiation use the given planar motion. The
kernel estimate is chosen for all motions and cutoff lengths at once.
-/

@[expose] public section
noncomputable section

open Set Filter Real MeasureTheory
open scoped Topology

namespace Gsqg.Plane.Recovery.ComparisonData

open MovingFrame FrameComparison Scales ComparisonScales
open StripSpace (Parameters)
open Gsqg.Plane.Recovery.ComparisonFlux (stripConst cutoff signed outside)

set_option maxRecDepth 8192

variable {S α w Cρ : ℝ} {ρ : ℝ → ℝ} {M : ℝ → Mat} {u : Velocity}

/-- Kernel bounds uniform in the first scale and the choice of motion.
The identity is required only on the enlarged physical rectangle. -/
def Uniform (α : ℝ) (ρ : ℝ → ℝ) (K : ℝ) : Prop :=
  ∀ {S : ℝ} {M : ℝ → Mat} {u : Velocity} {F : Frame S M} {h : Motion α S u}
    (e : FlowRecurrence.Data h F) (ν : ℝ → ℝ),
    2 * stripConst α K ≤ e.C →
    (∀ t ∈ Icc 0 S, ν t ∈ Icc (0 : ℝ) (2*e.H)) →
    (∀ t ∈ Icc 0 S, ∀ z ∈ CenterCell.box (aspect F e.Q t) (2*e.D),
      e.V t z = ν t • Kernel.convolve (cutoff e (HeatKernel.coefficient α) ρ) (signed e t) z +
        (ν t * e.ε) • Kernel.convolve (cutoff e (HeatKernel.coefficient α) ρ) (outside e t) z) →
    ComparisonDerivative.Regular e (cutoff e (HeatKernel.coefficient α) ρ) ν K

theorem uniform (hα : 0 < α) (h1 : α < 1) (hc : HeatCutoff.Cutoff ρ Cρ) :
    ∃ K : ℝ, 0 < K ∧ Uniform α ρ K :=
  ComparisonDerivative.regular_of_cutoff hα h1 (HeatKernel.coefficient α)
    (hc.smooth.of_le (by simp)) (fun r h => hc.support r h.le)

/-- Continuity at the endpoints uses the same closed slab as the trajectory law. -/
theorem residual_cont (F : Frame S M) (h : Motion α S u)
    (hM : ContinuousOn M (Icc 0 S)) (hw : 0 < w) :
    ContinuousOn (F.residual w u).uncurry (Icc 0 S ×ˢ (univ : Set Point)) := by
  have hA : ContinuousOn (F.A w) (Icc 0 S) :=
    fun _ hr => (F.A_deriv w hr).continuousWithinAt
  have hB : ContinuousOn (F.B w) (Icc 0 S) :=
    fun _ hr => (F.B_diff hw hr).continuousWithinAt
  have he : MapsTo Prod.fst (Icc 0 S ×ˢ (univ : Set Point)) (Icc 0 S) := fun _ h => h.1
  have hz := (hA.comp continuousOn_fst he).clm_apply continuousOn_snd
  have hv := h.velocitySmooth.continuousOn.comp (continuousOn_fst.prodMk hz)
    (fun _ hr => ⟨hr.1,trivial⟩)
  exact (hB.comp continuousOn_fst he).clm_apply (hv.sub ((hM.comp continuousOn_fst he).clm_apply hz))

variable {p : Core.Plan} {a : Parameters} {d : Core.Scene p a}
  {x : a.enlarge.space} {n : ℕ} {F : Frame p.T (d.M n x)}
  {A K : ℝ} {q₀ : Field} {W : Path} {U : Velocity}

/-- At a fixed trial only the current amplitude and the current initial
profile on the central chart are needed. -/
theorem fixed_of_match (h : p.Ready a)
    (hq : ∀ z ∈ cell, StripSpace.Parameters.profile x.val (n+1) z = q₀ z)
    (ha : a.amplitude x.val (n+1) = StripMap.imageAmplitude a n (F.g p.T)) :
    Gsqg.ComparisonData.Fixed a.enlarge x p.b n F q₀ := by
  refine ⟨h.scale,fun z hz => hq _ ?_,?_⟩
  · rw [TorusKernel.cell_eq,mem_closedBall_zero_iff]
    exact hz.le
  · change a.amplitude x.val (n+1) = H p.b (n+1) * (a.width n / F.g p.T)^a.α
    rw [ha,StripMap.imageAmplitude,show a.L 0 = p.b by rw [h.scale,L_zero]]

/-- The old trajectory estimate and the strip output are inputs here.
The new plateau and matrix bounds are conclusions. -/
structure Inputs (d : Core.Scene p a) (x : a.enlarge.space) (n : ℕ)
    (F : Frame p.T (d.M n x)) (A K : ℝ) (q₀ : Field) (W : Path) (U : Velocity) where
  ready : p.Ready a
  K_nonneg : 0 ≤ K
  bounds : Bounds a.α a.c p.γ K p.Cw p.C A p.b n
  fixed : Gsqg.ComparisonData.Fixed a.enlarge x p.b n F q₀
  final : F.g p.T ≤ exp (p.C * L p.b n)
  Z : ℝ
  control : TrajectoryBox.Control F (d.family.v x) (Widths.w (L p.b n)) (Q p.b (n+1))
    (H p.b (n+1)) Z (TrajectoryBox.outerRadius p.b n) a.α
  strip : Gsqg.ComparisonData.Output F (Widths.Rb a.α (L p.b n)) (Widths.w (L p.b n))
    (depth p.b p.Cw n) (Q p.b (n+1)) p.Cw p.γ q₀ W U

namespace Inputs

variable (i : Inputs d x n F A K q₀ W U)
include i

theorem width : a.width n = Widths.w (L p.b n) := by
  rw [StripSpace.Parameters.width,i.ready.scale]
  rfl

theorem geometry :
    Geometry F (d.family.v x) (a.width n) (Q p.b (n+1)) (D a.α p.b n) (depth p.b p.Cw n) a.α := by
  rw [i.width]
  exact i.bounds.geometry i.control

theorem lower : ∀ r ∈ p.I, exp (-2*p.C*L p.b n) ≤ F.δ (a.width n) r := by
  rw [i.width]
  exact i.bounds.lower_width i.control i.ready.Cle i.final

theorem central (z : Point) (hz : ‖z‖ < π) :
    Core.packet a x n z = q₀ z := by
  have hx : z ∈ cell := by
    rw [TorusKernel.cell_eq,mem_closedBall_zero_iff]
    exact hz.le
  exact (i.ready.box.packet_cell x n z hx).trans (i.fixed.central z hz)

theorem initial_one (z : Point)
    (hx : |z.1| ≤ (p.params a n).R / 2 * a.width n) (hy : |z.2| ≤ 3/4 * a.width n) :
    q₀ z = 1 := by
  rw [i.width] at hx hy
  exact i.bounds.plateau x i.fixed.scales rfl i.fixed.central z hx hy

end Inputs
end Gsqg.Plane.Recovery.ComparisonData

module

public import Gsqg.Plane.Core.General.Input.Output
public import Gsqg.Plane.Recovery.FarOffset

/-!
# Reading the moving-center reference field on each physical trial

The speed uses the matched amplitude. The coefficient in the younger
source remains the physical mass. Translation occurs inside the source,
before masking by the fixed rectangle. The transport error uses the
translated initial scalar and preserves the original exponent.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Real Metric

namespace Gsqg.Plane.Core.General.InputReads

open MovingFrame
open StripSpace (Parameters)
open StripSource (region)
open Recovery.Offset (late V₀ phat)
open ComparisonField (PlaneBound allowance)

set_option maxRecDepth 16000
set_option maxHeartbeats 900000

variable {p : Plan} {a : Parameters} {d : Scene p a} {n : ℕ} {x : Space p a}
  {F : Frame p.T (d.M n x)} {b : ℝ → ℝ} {u : RealStrip.Datum (p.params a n)}
  {K : ℝ} {W : Path}
  (h : InputReads u (d.M n x) b F (fun t => V₀ d x F t)
    (fun t => Recovery.Offset.source d x F t))
  (hr : p.Ready a)

include h hr in
theorem matched_speed (ha : amplitude x n = StripMap.imageAmplitude a n (F.g p.T))
    (t : p.I) :
    TimeChange.speed a.α (Scales.H p.b (n+1)) p.T u.frame.g t = Recovery.Offset.speed d x F t := by
  refine (h.speed a.α (Scales.H p.b (n+1)) t.property).trans ?_
  symm
  rw [Recovery.Offset.speed,ha,StripMap.imageAmplitude,Frame.δ,StripSpace.Parameters.width,hr.scale]
  exact Widths.amplitude_identity (F.positive _ t.property)
    (F.positive _ (right_mem_Icc.mpr hr.time.le))

include h hr in
theorem normalized_convolution (t : p.I) (k : Point → Point) (Z : Point) :
    Kernel.convolve k (u.θ t) Z =
      late d x F t • Kernel.convolve k ((region p.γ (p.params a n).R).indicator
        (fun y => phat d x F t (y - shift x n t))) Z := by
  have he := h.convolve t k Z
  refine he.trans ?_
  rw [Kernel.convolve_eq,Kernel.convolve_eq,← integral_smul]
  apply integral_congr_ae
  filter_upwards with y
  change ((region p.γ (p.params a n).R).indicator (Recovery.Offset.source d x F t) y) •
    k (Z-y) = _
  by_cases hy : y ∈ region p.γ (p.params a n).R
  · rw [indicator_of_mem hy,indicator_of_mem hy,smul_smul,Recovery.Offset.source_eq d x F t hr]
  · rw [indicator_of_notMem hy,indicator_of_notMem hy,zero_smul,smul_zero]

include h hr in
theorem plan_assigned (ha : amplitude x n = StripMap.imageAmplitude a n (F.g p.T))
    (W : Path) (t : p.I) (Z : Point) (hz : Z ∈ Compactness.box (p.params a n).R) :
    stripVelocity u W t Z = V₀ d x F t Z +
      late d x F t • Kernel.convolve (HeatAnalytic.plane a.α)
        ((region p.γ (p.params a n).R).indicator (fun y => phat d x F t (y - shift x n t))) Z +
      Recovery.Offset.speed d x F t • Kernel.convolve
        (VelocityPhysical.cutoff a.α GevreyBump.ρ (p.params a n).d) (W t) Z :=
  (stripVelocity_at u W t Z).trans
    (congrArg₂ (fun a b : Point => a + b)
      (congrArg₂ (fun a b : Point => a + b) (h.field t hz)
        (h.normalized_convolution hr t (HeatAnalytic.plane a.α) Z))
      (congrArg (fun r : ℝ => r • Kernel.convolve (VelocityPhysical.cutoff a.α GevreyBump.ρ
        (p.params a n).d) (W t) Z) (h.matched_speed hr ha t)))

include h hr in
theorem plan_external
    (_hm : LaterStretch.Member p.c p.C p.τ (Scales.L p.b n) (Scales.H p.b n)
      (Scales.p p.b n) F b)
    (ha : amplitude x n = StripMap.imageAmplitude a n (F.g p.T))
    (hK : PlaneBound a.α K)
    (hext : p.T * allowance a.α a.c p.CV K p.b n ≤ p.γ/8)
    (hT : 1 ≤ p.T) (W : Path) (t : p.I) (Z : Point) (hz : ‖Z‖ ≤ (p.params a n).R / 2) :
    ‖stripVelocity u W t Z - Recovery.Offset.speed d x F t • Kernel.convolve
      (VelocityPhysical.cutoff a.α GevreyBump.ρ (p.params a n).d) (W t) Z‖ ≤ 1 := by
  have hs := hr.valid n
  have he : stripSelf u W t Z = Recovery.Offset.speed d x F t • Kernel.convolve
      (VelocityPhysical.cutoff a.α GevreyBump.ρ (p.params a n).d) (W t) Z :=
    congrArg (fun r : ℝ => r • Kernel.convolve (VelocityPhysical.cutoff a.α GevreyBump.ρ
      (p.params a n).d) (W t) Z) (h.matched_speed hr ha t)
  have hU : stripVelocity u W t Z = stripExternal u t Z + stripSelf u W t Z :=
    stripVelocity_at u W t Z
  rw [hU,← he,add_sub_cancel_right]
  have hb : Z ∈ Compactness.box (p.params a n).R :=
    mem_closedBall_zero_iff.mpr (hz.trans (by linarith only [(p.params a n).R_pos]))
  refine (stripExternal_bound u hs hK t Z hb).trans ?_
  rw [stripAllowance_eq (p.params a n) (c := a.c) (B := p.b) (n := n) rfl rfl]
  apply le_of_mul_le_mul_left _ hr.time
  exact hext.trans (by linarith only [hr.γle,hT])

/-- The complete reference field for the comparison. The old-clock
solution and the matched physical scalar are allowed distinct names. -/
def plan_output {V₀' V₁ : Velocity} {q₀ : Field} {m j : ℕ} {B C : ℕ → ℝ}
    (h : InputReads u (d.M n x) b F (fun t => V₀ d x F t)
      (fun t => Recovery.Offset.source d x F t))
    (hr : p.Ready a)
    (_hm : LaterStretch.Member p.c p.C p.τ (Scales.L p.b n) (Scales.H p.b n)
      (Scales.p p.b n) F b)
    (hK : PlaneBound a.α K)
    (hext : p.T * allowance a.α a.c p.CV K p.b n ≤ p.γ/8)
    (hQ : 2 ≤ Scales.Q p.b (n+1))
    (hresult : RealStrip.GeneralEarly.Result u.frame a.α (p.Cw+6) (Scales.L p.b n)
      (Scales.H p.b n) p.γ (a.width n) (fun r => RealStrip.coord (u.p r) []) u.θ
      V₀' V₁ W q₀ m B)
    (hmoved : RealStrip.StripMollify.S3 (p.params a n).R (a.width n) (p.params a n).M
      j C (fun z => W 0 (z + shift x n 0)) (packet x n)) :
    Recovery.Offset.Output F (p.params a n).R (a.width n) (p.params a n).M
      (Scales.Q p.b (n+1)) p.Cw p.γ (shift x n) (packet x n) W (stripVelocity u W) := by
  have he : p.T * stripAllowance (p.params a n) K ≤ p.γ / 8 := by
    rw [stripAllowance_eq (p.params a n) (c := a.c) (B := p.b) (n := n) rfl rfl]
    exact hext
  exact h.output (c := shift x n) (hr.valid n) hK he hQ hr.cw hresult hmoved

end Gsqg.Plane.Core.General.InputReads

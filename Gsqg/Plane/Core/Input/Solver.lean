module

public import Gsqg.Plane.Core.Input.Output
public import Gsqg.Plane.Core.Input.Physical
public import Gsqg.Plane.Core.Plan
public import Gsqg.GeneralEarly

/-!
# S1 through S3 of the selected ordinary strip

The assignment, clock and early/late join are those of the general
strip result. On the planar side the same formula is rewritten in the
coordinates of the physical frame. No periodic transport is assumed.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Real

namespace Gsqg.Plane.Core

open MovingFrame
open GeneralInputs (Params Valid)
open StripSpace (Parameters)
open ComparisonField (PlaneBound)

set_option maxRecDepth 14000
set_option maxHeartbeats 800000

variable {s : Params} {u : GeneralInputs.Datum s} {M : ℝ → Mat} {b : ℝ → ℝ}
  {F : Frame s.T M} {V : s.I → Point → Point} {θ : s.I → Field} {K Cw : ℝ}
  {V₀ V₁ : Velocity} {W : Path} {q₀ : Field} {m : ℕ} {B : ℕ → ℝ}

theorem stripVelocity_general (u : GeneralInputs.Datum s) (W : Path) (t : s.I) (z : Point) :
    stripVelocity u W t z = GeneralEarly.assigned u.frame s.α s.CM s.l s.Hp
      (fun r => StripProjection.coord (u.p r) []) u.θ W t z :=
  stripVelocity_at u W t z

namespace InputReads

def output (h : InputReads u M b F V θ) (hs : Valid s)
    (hK : PlaneBound s.α K) (hθ : Continuous θ.uncurry)
    (hθb : ∀ t z, |θ t z| ≤ exp (-(s.c₁*s.L)))
    (hext : s.T * stripAllowance s K ≤ s.γ/8)
    (hQ : 2 ≤ s.Q) (hC : 2 ≤ Cw)
    (hresult : GeneralEarly.Result u.frame s.α s.CM s.l s.Hp s.γ s.w
      (fun r => StripProjection.coord (u.p r) []) u.θ V₀ V₁ W q₀ m B) :
    ComparisonData.Output F s.R s.w s.M s.Q Cw s.γ q₀ W (stripVelocity u W) := by
  refine h.of_closed hs hK hθ hθb hext hQ hC hresult.smooth hresult.profile.range
    (fun _ ht z hz => hresult.profile.plateau _ ht z (hz.trans (by norm_num)))
    (fun _ ht z hz => hresult.profile.support _ ht z ((by norm_num : (115/100:ℝ) ≤ 5/4).trans hz))
    hresult.profile.gradient ?_ hresult.integral hresult.initial.center_error
  intro t z hz
  rw [stripVelocity_general]
  exact hresult.residual t z hz

variable {p : Plan} {a : Parameters} {n : ℕ} {x : a.enlarge.space} {v Φ Ψ : Velocity}
  {u : GeneralInputs.Datum (p.params a n)} {F : Frame p.T M} {V : p.I → Point → Point}

/-- The specialization to a physical packet. It supplies both
hypotheses on the untruncated younger scalar internally. -/
def plan_output
    (h : InputReads u M b F V
      (fun t z => (F.δ (a.width n) t)^(-a.α) * rest a x (n+1) (Ψ t (F.A (a.width n) t z))))
    (hr : p.Ready a) (hf : Flow p.T v Φ Ψ)
    (hm : LaterStretch.Member p.c p.C p.τ (Scales.L p.b n) (Scales.H p.b n)
      (Scales.p p.b n) F b)
    (hK : PlaneBound a.α K)
    (hext : p.T * ComparisonField.allowance a.α a.c p.CV K p.b n ≤ p.γ/8)
    (hQ : 2 ≤ Scales.Q p.b (n+1))
    (hresult : GeneralEarly.Result u.frame a.α (p.Cw+6) (Scales.L p.b n) (Scales.H p.b n)
      p.γ (a.width n) (fun r => StripProjection.coord (u.p r) []) u.θ V₀ V₁ W q₀ m B) :
    ComparisonData.Output F (Widths.Rb a.α (Scales.L p.b n)) (Widths.w (Scales.L p.b n))
      (ComparisonScales.depth p.b p.Cw n) (Scales.Q p.b (n+1)) p.Cw p.γ q₀ W
      (stripVelocity u W) := by
  let s := p.params a n
  have hs := hr.valid n
  have hl : s.l = a.L n := (congrFun hr.scale n).symm
  have hmc : ContinuousOn M p.I := u.continuous.congr h.matrix.symm
  have hM : Continuous fun z : Unit × p.I => M z.2 :=
    (continuousOn_iff_continuous_domRestrict.mp hmc).comp continuous_snd
  have hΨ : Joint p.T (fun _ : Unit => Ψ) :=
    hf.backward.continuousOn.comp_continuous
      (continuous_snd.fst.subtypeVal.prodMk continuous_snd.snd)
      (fun z => ⟨z.2.1.property,trivial⟩)
  have hθ := tailInput.continuous (M := fun _ : Unit => M) hr.box n
    (continuous_const (y := x)) hΨ hr.time.le (fun _ => F) hM
  have hs' : s.T * stripAllowance s K ≤ s.γ/8 := by
    rw [stripAllowance_eq s (c := a.c) (B := p.b) (n := n) rfl rfl]
    exact hext
  have hθb := tailInput.bound (M := fun _ : Unit => M) (b := fun _ => b)
    hs hr.box hr.small hl rfl (hr.scale_large n) (hr.p_bound n) (fun _ => x) (fun _ => Ψ)
    (fun _ => F) (fun _ => hm)
  have hc := hθ.comp
    (show Continuous fun z : p.I × Point => (((),z.1),z.2) from
      (continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  have ho := h.output hs hK hc (fun t => hθb ((),t)) hs' hQ hr.cw hresult
  have hw : (p.params a n).w = Widths.w (Scales.L p.b n) := by
    change a.width n = _
    rw [StripSpace.Parameters.width,hr.scale]
    rfl
  rw [hw] at ho
  exact ho

end InputReads
end Gsqg.Plane.Core

module

public import Gsqg.Plane.Recovery.CompareInputs
public import Gsqg.Plane.Recovery.CompareSelf
public import Gsqg.Plane.Recovery.CompareCaps
public import Gsqg.Plane.Core.Terminal.Formula
public import Gsqg.Plane.Recovery.Ready

/-!
# One step of matrix recovery for the physical planar trial

The prefix identity is applied to the normalized velocity of the finite
sum, with the same background field at both levels. The contribution of
the cutoff kernel is evaluated on the exact packet. Its difference from
the reference strip vanishes on the new plateau.
-/

@[expose] public section
noncomputable section

open Set Filter Real
open scoped Topology

namespace Gsqg.Plane.Recovery.ComparisonData.Inputs

open MovingFrame Scales
open StripSpace (Parameters)

set_option maxRecDepth 8192

variable {p : Core.Plan} {a : Parameters} {d : Core.Scene p a}
  {x : a.enlarge.space} {n : ℕ} {F : Frame p.T (d.M n x)}
  {A K : ℝ} {q₀ : Field} {W : Path} {U : Velocity}
  (i : Inputs d x n F A K q₀ W U)

/-- The first-order part of the smooth self-field bound. -/
theorem self_bound (hA : p.CV^2 / 3 ≤ A) (t : p.I)
    (hh : StripGevrey.Third a.α (p.params a n).D p.CV (p.params a n).d
      (p.params a n).R (selfField d x F t)) (k : Fin 2) :
    ‖fderiv ℝ (selfField d x F t) 0 (Module.Basis.finTwoProd ℝ k)‖ ≤
      A * (p.params a n).D ^ (-a.α/2) / (p.params a n).d := by
  have hz : (0:Point) ∈ Compactness.box (p.params a n).R :=
    Metric.mem_closedBall_self (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (p.params a n).R_pos.le)
  have he := (Kernel.norm_le_radius _).trans (hh.bound [k] _ hz)
  simp only [MixedDeriv.jet_cons,MixedDeriv.jet_nil,List.length_cons,List.length_nil,
    Compactness.fieldBounds,Nat.zero_add,Nat.one_add,Nat.factorial_one,Nat.cast_one,one_pow,mul_one,pow_one] at he
  have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hA
    (Real.rpow_nonneg (p.params a n).D_pos.le (-a.α/2))) (p.params a n).d_pos.le
  refine he.trans (le_trans ?_ h)
  rw [show Nat.succ 1 = 2 from rfl]
  exact le_of_eq (by ring)

include i

/-- Taking the difference of two consecutive actual observations cancels
the external matrix, including its normalization by the common scale. -/
theorem matrix_succ (t : p.I) :
    d.M (n+1) x t = ComparisonDerivative.raw (d.M n x t) (a.amplitude x.val (n+1))
      (Local.K a.α (Core.packet a x n ∘ d.family.Ψ x t)) :=
  i.ready.box.observe_succ d.seed d.scale x n (d.family.flow x) (d.family.background x) t.property

set_option maxHeartbeats 800000 in
/-- Amplitude test for the ordinary-strip projection at the actual trial.
The proof uses the plateau estimate and the identity for the measured
matrices. -/
theorem entries (hu : Uniform a.α GevreyBump.ρ K) (hf : i.Formula GevreyBump.ρ)
    (hthird : ∀ t : p.I, StripGevrey.Third a.α (p.params a n).D p.CV (p.params a n).d
      (p.params a n).R (selfField d x F t))
    (hA : p.CV^2 / 3 ≤ A) (k l : Fin 2) (t : p.I) :
    |StripMatrix.entry (d.M (n+1) x t) k l -
      StripMatrix.entry (ComparisonDerivative.predicted (d.M n x t) (F.e t) (speed d x F t)
        (fderiv ℝ (Kernel.convolve (VelocityPhysical.cutoff a.α GevreyBump.ρ (p.params a n).d)
          (W t)) 0)) k l| ≤ 2 * exp (-(a.α^2 / 200) * (L p.b n) ^ (1/2 : ℝ)) := by
  have hb := i.ready.box
  obtain ⟨hs,hc⟩ := (d.family.flow x).transported t.property (hb.packet_smooth x n)
    (hb.packet_compact x n)
  have huq := (Core.Terminal.K_smooth hb.αpos hb.αlt hs hc).differentiable (by simp) 0
  have hz : (0:Point) ∈ Compactness.box (p.params a n).R :=
    Metric.mem_closedBall_self (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (p.params a n).R_pos.le)
  have hv := ((hthird t).smooth 0 hz).differentiableAt (by simp)
  have hl : 1 ≤ L p.b n := by linarith [i.bounds.initial]
  rw [i.matrix_succ t]
  exact ComparisonDerivative.amplitude (i.regular hu hf) t (d.M n x t)
    (a.amplitude x.val (n+1)) _ (selfField d x F t) huq hv
    (Eventually.of_forall (self_split hb d x F t)) i.initial_one
    (i.strip.plateau _ t.property) i.ready.Cle hl i.bounds.margin i.lower i.bounds.derivative
    i.bounds.velocity i.bounds.exponent i.bounds.drift i.bounds.cutoff
    (self_bound hA t (hthird t)) k l

theorem speed_eq (t : p.I) :
    speed d x F t = TimeChange.speed a.α (H p.b (n+1)) p.T F.g t :=
  VelocityPhysical.rate_eq F x t n i.fixed.amplitude

/-- These four entries use the exact clock and initial data of the
prediction in the stretching induction. -/
theorem small (hu : Uniform a.α GevreyBump.ρ K) (hf : i.Formula GevreyBump.ρ)
    (hthird : ∀ t : p.I, StripGevrey.Third a.α (p.params a n).D p.CV (p.params a n).d
      (p.params a n).R (selfField d x F t))
    (hA : p.CV^2 / 3 ≤ A) (hcaps : Caps a.α p.b) :
    ∀ t ∈ p.I, FirstStretch.Box (d.M (n+1) x t -
      PredictionRate.predicted F (TimeChange.speed a.α (H p.b (n+1)) p.T F.g)
        (selfMatrix a.α (p.params a n).d W) t)
      (FirstStretch.error (L p.b (n+1)) / 2) := by
  intro r hr
  let t : p.I := ⟨r,hr⟩
  apply box_of_entries
  intro k l
  have he := i.entries hu hf hthird hA k l t
  rw [i.speed_eq t] at he
  exact he.trans (hcaps n)

end Gsqg.Plane.Recovery.ComparisonData.Inputs

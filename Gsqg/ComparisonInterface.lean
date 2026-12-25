module

public import Gsqg.ComparisonDerivative
public import Gsqg.VelocitySplit
public import Gsqg.PicardVelocity

@[expose] public section

/-!
# Identifying the self-field in the matrix comparison

The strip profile is transported by the actual two-time flow. Its velocity
is expressed using the torus kernel and the rotated remainder kernel used
by the outer map.
-/

noncomputable section
namespace Gsqg.ComparisonInterface

open MeasureTheory Filter Set Metric Gsqg.MovingFrame Gsqg.FrameComparison
  Gsqg.FlowRecurrence Gsqg.ComparisonFlux Gsqg.ComparisonDerivative
  Gsqg.FlowJacobian Gsqg.StripRegions
open scoped Real ContDiff Topology

variable {S α Cρ : ℝ} {M : ℝ → Mat} {f : Field} {θ : Path} {u : Velocity}
  {F : Frame S M} {h : Solves α f S θ u} {ρ : ℝ → ℝ}
  (d : Data h F)

def rect : Rect (Icc 0 S) :=
  later (fun t : Icc 0 S => F.δ d.w t) (fun t => F.e t)
    (fun t => F.δ_pos d.geometry.width t.property) (fun t => F.unit _ t.property)
    (continuousOn_iff_continuous_domRestrict.mp d.δ_cont)
    (continuousOn_iff_continuous_domRestrict.mp (fun _ hr => (F.de _ hr).continuousWithinAt))
    (d.D * d.Q ^ 1000) d.γ

def length := d.D / (100*d.E)

def scalar (t : Icc 0 S) (y : Point) : ℝ := d.q (back h t y)

def frequency (a : ℝ) (r : ℝ) := a * F.δ d.w r ^ (-α)

def trueVelocity (t : Icc 0 S) := TorusKernel.velocity (HeatVelocity.kernel α) (scalar d t)

def selfVelocity (ρ : ℝ → ℝ) (a : ℝ) (t : Icc 0 S) (z : Point) :=
  F.B d.w t (a • TorusKernel.velocity (StripRemainder.error α ρ (length d) (F.B d.w t))
    (scalar d t) (F.A d.w t z))

theorem scalar_label (t : Icc 0 S) (z : Point) :
    scalar d t (F.A d.w t z) = d.q (d.label t z) := rfl

theorem scalar_flow (t : Icc 0 S) (z : Point) :
    scalar d t z = d.q (Transport.flow h t (start h) z) := by
  rw [scalar,back_eq h t.property]

theorem scalar_cont : Continuous (scalar d).uncurry := by
  have hc : Continuous (fun p : Icc 0 S × Point => (p.1.val,p.2)) :=
    continuous_fst.subtypeVal.prodMk continuous_snd
  exact d.q_cont.comp ((back_smooth h).continuousOn.comp_continuous hc
    (fun p => ⟨p.1.property,trivial⟩))

theorem scalar_smooth (hq : SmoothPeriodic d.q) (t : Icc 0 S) :
    SmoothPeriodic (scalar d t) := by
  have he : scalar d t = d.q ∘ Transport.flow h t (start h) := funext (scalar_flow d t)
  rw [he]
  refine ⟨hq.1.comp (FlowSmooth.flow_smooth h _ _),?_⟩
  intro y k
  rw [Function.comp_apply,Transport.flow_lattice,hq.2]
  rfl

theorem scalar_unit (t : Icc 0 S) (z : Point) : ‖scalar d t z‖ ≤ 1 := by
  rw [scalar,Real.norm_eq_abs,abs_of_nonneg (d.q_unit _).1]
  exact (d.q_unit _).2

theorem true_eq (hα : 0 < α) (h1 : α < 1) (hq : SmoothPeriodic d.q) (t : Icc 0 S) :
    trueVelocity d t = Synthesis.velocity α (scalar d t) :=
  HeatVelocity.velocity_eq_synthesis hα h1 (scalar_smooth d hq t)

theorem true_smooth (hα : 0 < α) (h1 : α < 1) (hq : SmoothPeriodic d.q) (t : Icc 0 S) :
    ContDiff ℝ ∞ (trueVelocity d t) := by
  rw [true_eq d hα h1 hq]
  exact Synthesis.velocity_smooth (by linarith) (scalar_smooth d hq t)

theorem self_smooth (hα : 0 < α) (h1 : α < 1) (hq : SmoothPeriodic d.q)
    (hc : HeatCutoff.Cutoff ρ Cρ) (a : ℝ) (t : Icc 0 S) :
    ContDiffAt ℝ ∞ (selfVelocity d ρ a t) 0 := by
  have hwidth (p : Icc 0 S) : 2 * (rect d).δ p * (2 * (0:ℝ)) < Real.pi/2 := by
    simp [Real.pi_pos]
  have hr := StripRemainder.regular_entire (rect d) (scalar d)
    (fun p => (scalar_smooth d hq p).1) (scalar_cont d)
    (StripRemainder.error_smooth hα h1 hc (length d)) hwidth
  have hs := StripRemainder.regular_apply
    (StripRemainder.regular_smul hr (continuous_const (y := a))) (rect d).inverse_continuous
  exact hs.smooth t 0 (by simp [Compactness.box])

set_option maxRecDepth 8192 in
theorem cutoff_width (t : Icc 0 S) :
    2 * F.δ d.w t * length d < Real.pi := by
  have hd := d.geometry.size
  have hw := d.geometry.width
  have hD : 4 * length d ≤ d.D := by
    rw [length,← mul_div_assoc,div_le_iff₀
      (mul_pos (by norm_num) (zero_lt_one.trans_le d.geometry.depth))]
    linarith only [mul_le_mul_of_nonneg_left d.geometry.depth hd.le,hd]
  have hQ : d.D ≤ d.D * d.Q ^ 1000 :=
    le_mul_of_one_le_right hd.le (one_le_pow₀ (by linarith [d.large]))
  calc
    _ ≤ 2 * (2*d.w) * length d :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (d.geometry.width_upper t) (by norm_num))
        d.geometry.gap_pos.le
    _ = d.w * (4*length d) := by ring
    _ ≤ d.w * (d.D * d.Q ^ 1000) := mul_le_mul_of_nonneg_left (hD.trans hQ) hw.le
    _ < _ := d.cell

theorem near (t : Icc 0 S) :
    ∀ᶠ z : Point in 𝓝 0, ‖F.A d.w t z‖ ≤ Real.pi/2 ∧
      2 * F.δ d.w t * (‖z‖ + length d) ≤ Real.pi := by
  have h₁ : ‖F.A d.w t 0‖ < Real.pi/2 := by simp [Real.pi_pos]
  have h₂ : 2 * F.δ d.w t * (‖(0:Point)‖ + length d) < Real.pi := by
    simpa using cutoff_width d t
  have hc : Continuous (fun z : Point => 2 * F.δ d.w t * (‖z‖ + length d)) :=
    continuous_const.mul (continuous_norm.add continuous_const)
  filter_upwards [((F.A d.w t).continuous.norm.continuousAt.eventually
    (gt_mem_nhds h₁)), hc.continuousAt.eventually (gt_mem_nhds h₂)] with z hz hz'
  exact ⟨le_of_lt hz,le_of_lt hz'⟩

theorem self_identity (hα : 0 < α) (h1 : α < 1)
    (hc : HeatCutoff.Cutoff ρ Cρ) (a : ℝ) (t : Icc 0 S) :
    (fun z => F.B d.w t (a • trueVelocity d t (F.A d.w t z))) =ᶠ[𝓝 0]
      fun z => selfVelocity d ρ a t z +
        frequency d a t • Kernel.convolve (cutoff d (HeatKernel.coefficient α) ρ)
          (fun y => d.q (d.label t y)) z := by
  have hm : Continuous (scalar d t) :=
    (scalar_cont d).comp (continuous_const.prodMk continuous_id)
  filter_upwards [near d t] with z hz
  exact VelocitySplit.self_split (rect d) t a d.geometry.gap_pos hα h1 hc
    hm.aestronglyMeasurable (ae_of_all _ (scalar_unit d t)) hz.1 hz.2

section Family

open StripSource StripSpace StripSpace.Parameters
variable {b : Parameters} (v : Family b S) (x : b.space) (j : ℕ)

theorem centered_velocity (hα : 0 < b.α) (h1 : b.α < 1) (t : Icc 0 S) :
    Synthesis.velocity b.α (v.centeredSum (j+1) (x,t)) =
      Synthesis.velocity b.α (v.centeredSum j (x,t)) +
      b.amplitude x (j+1) • TorusKernel.velocity (HeatVelocity.kernel b.α) (v.strip (j+1) (x,t)) := by
  let q := v.strip (j+1) (x,t)
  let a := b.amplitude x (j+1)
  have hp : v.centeredSum (j+1) (x,t) - v.centeredSum j (x,t) = fun z => (a • q) z - a := by
    funext z
    simp only [StripSource.Family.centeredSum,Pi.sub_apply,Pi.smul_apply,
      Finset.sum_range_succ _ (j+1),smul_eq_mul,a,q]
    ring
  have hq := StripMatrix.strip_smooth v (j+1) (x,t)
  have ha : SmoothPeriodic (a • q) :=
    ⟨contDiff_const.smul hq.1,fun z k => by simp only [q,Pi.smul_apply,hq.2 z k]⟩
  have h₂ : b.α ≤ 2 := by linarith
  rw [add_comm (Synthesis.velocity b.α (v.centeredSum j (x,t))),← sub_eq_iff_eq_add,← PicardVelocity.velocity_sub h₂
    (StripMatrix.centered_smooth v (j+1) (x,t)) (StripMatrix.centered_smooth v j (x,t)),
    hp,Outer.velocity_sub_const h₂ ha,← HeatVelocity.velocity_eq_synthesis hα h1 ha]
  funext z
  simp only [TorusKernel.velocity,Pi.smul_apply,smul_eq_mul,mul_smul,integral_smul,a,q]

theorem centered_step (hα : 0 < b.α) (h1 : b.α < 1) (t : Icc 0 S) :
    fderiv ℝ (Synthesis.velocity b.α (v.centeredSum (j+1) (x,t))) 0 =
      raw (fderiv ℝ (Synthesis.velocity b.α (v.centeredSum j (x,t))) 0)
        (b.amplitude x (j+1)) (TorusKernel.velocity (HeatVelocity.kernel b.α)
          (v.strip (j+1) (x,t))) := by
  have h₂ : b.α ≤ 2 := by linarith
  have hP := (Synthesis.velocity_smooth h₂ (StripMatrix.centered_smooth v j (x,t))).differentiable
    (by simp) 0
  have hq := (Synthesis.velocity_smooth h₂ (StripMatrix.strip_smooth v (j+1) (x,t))).differentiable
    (by simp) 0
  rw [centered_velocity v x j hα h1 t,HeatVelocity.velocity_eq_synthesis hα h1
    (StripMatrix.strip_smooth v (j+1) (x,t))]
  exact (hP.hasFDerivAt.add (hq.hasFDerivAt.const_smul _)).fderiv

variable {F : Frame S M} (d : Data (v.solves x) F)

theorem scalar_strip (hq : d.q = profile x (j+1)) (t : Icc 0 S) :
    scalar d t = v.strip (j+1) (x,t) := by
  funext z
  rw [scalar_flow,hq]
  rfl

theorem profile_smooth (hq : d.q = profile x (j+1)) : SmoothPeriodic d.q := by
  rw [hq]
  exact (b.stripBounds x.property).regular _

/-- This is the actual initial cutoff condition in StripMatrix.truncated_eq.
Only the older strips require an induction hypothesis. -/
theorem unmasked (hq : d.q = profile x (j+1)) (t : Icc 0 S)
    (r : StripMatrix.Radius b S) (hr : r.val (x,t) = d.γ * F.δ d.w t)
    (hold : ∀ z ∈ cell, Transport.square z < (r.val (x,t)) ^ 2 →
      ∀ i ≤ j, v.strip i (x,t) z = 1)
    (hp : ∀ y : Point, ‖y‖ ≤ 2*d.γ → d.q (d.label t y) = 1) :
    StripMatrix.truncatedSum v (j+1) r (x,t) = v.centeredSum (j+1) (x,t) := by
  apply StripMatrix.truncated_eq
  intro z hz hsq i hi
  rcases Nat.eq_or_lt_of_le hi with he|he
  · rw [he,← scalar_strip v x j d hq,scalar_flow]
    apply ComparisonSmall.physical_plateau d t hp
    have hh : Kernel.radius z ≤ r.val (x,t) := by
      have heq : Kernel.radius z = Real.sqrt (Transport.square z) := by
        simp [Kernel.radius,Transport.square,pow_two]
      rw [heq]
      exact (Real.sqrt_le_sqrt hsq.le).trans_eq (Real.sqrt_sq (r.pos _).le)
    rw [hr] at hh
    exact hh.trans (by rw [mul_assoc]; linarith [r.pos (x,t),hr])
  · exact hold z hz hsq i (Nat.le_of_lt_succ he)

/-- Identification of the exact matrix of the outer map on a fixed datum
with the raw derivative in the comparison estimate. -/
theorem matrix_raw (hα : 0 < b.α) (h1 : b.α < 1)
    (hq : d.q = profile x (j+1)) (t : Icc 0 S)
    (r : StripMatrix.Radius b S) (hr : r.val (x,t) = d.γ * F.δ d.w t)
    (hold : ∀ z ∈ cell, Transport.square z < (r.val (x,t)) ^ 2 →
      ∀ i ≤ j, v.strip i (x,t) z = 1)
    (hp : ∀ y : Point, ‖y‖ ≤ 2*d.γ → d.q (d.label t y) = 1) :
    StripMatrix.matrix v (j+1) r (x,t) =
      raw (fderiv ℝ (Synthesis.velocity b.α (v.centeredSum j (x,t))) 0)
        (b.amplitude x (j+1)) (trueVelocity d t) := by
  rw [StripMatrix.matrix,unmasked v x j d hq t r hr hold hp,
    centered_step v x j hα h1 t,trueVelocity,scalar_strip v x j d hq t]

set_option maxRecDepth 8192 in
/-- Entrywise amplitude estimate for the actual unprojected matrix.
The old plateau is used only in the smaller ball of the new strip.
The new plateau and the identity for the self-field are both derived. -/
theorem matrix_amplitude {K C : ℝ} (hc : HeatCutoff.Cutoff ρ Cρ)
    (s : Regular d (cutoff d (HeatKernel.coefficient b.α) ρ)
      (frequency d (b.amplitude x (j+1))) K)
    (hq : d.q = profile x (j+1)) (t : Icc 0 S)
    (r : StripMatrix.Radius b S) (hr : r.val (x,t) = d.γ * F.δ d.w t)
    (hold : ∀ z ∈ cell, Transport.square z < (r.val (x,t)) ^ 2 →
      ∀ i ≤ j, v.strip i (x,t) z = 1)
    (hp : ∀ y : Point, |y.1| ≤ d.D * d.Q ^ 1000 / 2 * d.w → |y.2| ≤ 3/4*d.w → d.q₀ y = 1)
    (hW : ∀ y : Point, |y.2| ≤ 3/4 → d.W t y = 1)
    (hC : 1 ≤ C) (hl₀ : 1 ≤ d.l) (hl : 24 * C * d.l ≤ d.E)
    (hδ : ∀ z ∈ Icc 0 S, Real.exp (-2*C*d.l) ≤ F.δ d.w z)
    (hlarge : 2 * (K * d.γ ^ (-2-b.α)) ≤ d.Q)
    (hscale : 4 * ComparisonSmall.coefficient b.α K ≤ d.Q)
    (hQ : 12 ≤ (1-b.α) * d.Q ^ 2)
    (he : S * Real.exp (-(1-b.α)/3*d.E) ≤ d.γ/4)
    {A : ℝ} (hD : 4*A ≤ length d)
    (hb : ∀ i : Fin 2, ‖fderiv ℝ (selfVelocity d ρ (b.amplitude x (j+1)) t) 0
      (Module.Basis.finTwoProd ℝ i)‖ ≤ A * d.D ^ (-b.α/2) / length d)
    (i n : Fin 2) :
    |StripMatrix.entry (StripMatrix.matrix v (j+1) r (x,t)) i n -
      StripMatrix.entry (predicted
        (fderiv ℝ (Synthesis.velocity b.α (v.centeredSum j (x,t))) 0)
        (F.e t) (frequency d (b.amplitude x (j+1)) t)
        (fderiv ℝ (Kernel.convolve (cutoff d (HeatKernel.coefficient b.α) ρ) (d.W t)) 0)) i n| ≤
      2 * Real.exp (-(b.α^2 / 200) * d.l ^ (1/2 : ℝ)) := by
  have hD₀ : 1 ≤ d.D := by
    rw [d.D_eq]
    have hα := s.pos
    exact Real.one_le_exp (by positivity)
  have htrue (y : Point) (hy : ‖y‖ ≤ 2*d.γ) : d.q (d.label t y) = 1 :=
    ComparisonSmall.plateau s.toSplit hδ hscale hQ hl he hD₀ hp t hy
  have hs := profile_smooth v x j d hq
  rw [matrix_raw v x j d s.pos s.lt hq t r hr hold htrue]
  exact amplitude s t _ _ (trueVelocity d t) (selfVelocity d ρ (b.amplitude x (j+1)) t)
    ((true_smooth d s.pos s.lt hs t).differentiable (by simp) 0)
    ((self_smooth d s.pos s.lt hs hc _ t).differentiableAt (by simp))
    (self_identity d s.pos s.lt hc _ t) hp hW hC hl₀ hl hδ hlarge hscale hQ he hD hb i n

end Family

end Gsqg.ComparisonInterface

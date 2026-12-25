module

public import Gsqg.ComparisonScales
public import Gsqg.StripMap
public import Gsqg.StripGevrey

@[expose] public section

/-!
# The induction step using the physical comparison

Instantiate the recurrence with the periodic profile and the normalized
tail of the very same element of the outer space. Separate the data
supplied by S from the already established induction hypotheses.
-/

noncomputable section
namespace Gsqg.ComparisonData

open Set Filter Real MeasureTheory Gsqg.MovingFrame Gsqg.FrameComparison
  Gsqg.Scales Gsqg.ComparisonScales Gsqg.ComparisonInterface Gsqg.StripSource
  Gsqg.StripSpace Gsqg.StripSpace.Parameters
open scoped Topology

set_option maxRecDepth 8192

variable {α S w R : ℝ} {M : ℝ → Mat} {F : Frame S M} {u U : Velocity}
  {f : Field} {θ W : Path}

/-- The physical velocity in the moving frame is jointly continuous on the
closed slab, even though the residual estimates are only used locally. -/
theorem residual_cont (F : Frame S M) (h : Solves α f S θ u)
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

/-- Extend a locally defined comparison field in space. No derivative of
this extension across the edge of the square is used. -/
def clamp (R : ℝ) (y : Point) : Point :=
  (max (-R) (min R y.1), max (-R) (min R y.2))

theorem clamp_bound (hR : 0 ≤ R) (y : Point) : ‖clamp R y‖ ≤ R := by
  rw [clamp,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]
  exact ⟨abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩,
    abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩⟩

theorem clamp_id {y : Point} (hy : ‖y‖ ≤ R) : clamp R y = y := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at hy
  obtain ⟨hl,hr⟩ := abs_le.mp hy.1
  obtain ⟨hl',hr'⟩ := abs_le.mp hy.2
  rw [clamp,min_eq_right hr,min_eq_right hr',max_eq_right hl,max_eq_right hl']

theorem clamp_cont (hR : 0 ≤ R)
    (hu : ContinuousOn U.uncurry (Icc 0 S ×ˢ {y | ‖y‖ ≤ R})) :
    ContinuousOn (fun p : ℝ × Point => U p.1 (clamp R p.2)) (Icc 0 S ×ˢ (univ : Set Point)) := by
  have hc : Continuous (clamp R) := by unfold clamp; fun_prop
  exact hu.comp (continuous_fst.prodMk (hc.comp continuous_snd)).continuousOn
    (fun p hp => ⟨hp.1,clamp_bound hR _⟩)

/-- Convert a derivative of a slice into the tangential component of the
space-time derivative used by the material equation. -/
theorem slice {r : ℝ} {z : Point} (hd : DifferentiableAt ℝ W.uncurry (r,z)) (v : Point) :
    fderiv ℝ W.uncurry (r,z) (0,v) = fderiv ℝ (W r) z v := by
  have ha := (hasFDerivAt_const (𝕜 := ℝ) r z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z)
  have he := (hd.hasFDerivAt.comp z ha).fderiv
  exact (congrArg (fun L : Point →L[ℝ] ℝ => L v) he).symm

theorem outside {r : ℝ} {z : Point} (hd : DifferentiableAt ℝ W.uncurry (r,z))
    (hs : ∀ y : Point, 5/4 ≤ |y.2| → W r y = 0) (hz : 5/4 < |z.2|) (v : Point) :
    fderiv ℝ W.uncurry (r,z) (0,v) = 0 := by
  have he : W r =ᶠ[𝓝 z] (fun _ => (0:ℝ)) :=
    (continuous_snd.abs.continuousAt.eventually (lt_mem_nhds hz)).mono
      (fun y hy => hs y hy.le)
  rw [slice hd,he.fderiv_eq]
  simp

variable {a : Parameters} {b γ C Cw A K Cρ : ℝ} {ρ : ℝ → ℝ} {j : ℕ}

/-- The scale and amplitude identities used at a fixed point. -/
structure Fixed (a : Parameters) (x : a.space) (b : ℝ) (j : ℕ)
    {M : ℝ → Mat} (F : Frame (b^40) M) (q₀ : Field) : Prop where
  scales : a.L = L b
  central : ∀ z : Point, ‖z‖ < Real.pi → profile x (j+1) z = q₀ z
  amplitude : a.amplitude x (j+1) = H b (j+1) * (a.width j / F.g (b^40))^a.α

theorem fixed {c C : ℝ} (o : StripMap.Outputs a c C) (h : StripMap.Ready a c C)
    {x : a.enlarge.space} (hx : Function.IsFixedPt (o.selfmap h) x)
    (hl : a.L = L b) {F : Frame (b^40) M} (hs : o.stretch x j = F.g (b^40)) :
    Fixed a.enlarge x b j F (o.later x j) := by
  obtain ⟨_,hq,ha⟩ := o.fixed_data h hx
  refine ⟨hl,fun z hz => hq _ _ ?_,?_⟩
  · rw [TorusKernel.cell_eq,mem_closedBall_zero_iff]
    exact hz.le
  · change a.amplitude x (j+1) = H b (j+1) * (a.width j / F.g (b^40))^a.α
    rw [ha,StripMap.imageAmplitude,hs,show a.L 0 = b by rw [hl,L_zero]]


/-- Inputs from S1, S2 and S3, before subtracting the physical field.
The external part of the vertical integral is charged separately. -/
structure Output {M : ℝ → Mat} (F : Frame S M) (R w E Q Cw γ : ℝ)
    (q₀ : Field) (W : Path) (U : Velocity) where
  join : ℝ
  join_mem : join ∈ Icc 0 S
  cont : ContinuousOn W.uncurry (Icc 0 S ×ˢ (univ : Set Point))
  local_cont : ContinuousOn U.uncurry (Icc 0 S ×ˢ {y | ‖y‖ ≤ R/2})
  range : ∀ r ∈ Icc 0 S, ∀ x, W r x ∈ Icc (0:ℝ) 1
  plateau : ∀ r ∈ Icc 0 S, ∀ x : Point, |x.2| ≤ 3/4 → W r x = 1
  support : ∀ r ∈ Icc 0 S, ∀ x : Point, 5/4 ≤ |x.2| → W r x = 0
  approx : ∀ y : Point, |y.1| ≤ R / 2 * w → |q₀ y - W 0 (w⁻¹ • y)| ≤ exp (-2*E)
  diff : ∀ r ∈ Ioo 0 S, r ≠ join → ∀ y, DifferentiableAt ℝ W.uncurry (r,y)
  transport : ∀ r ∈ Ioo 0 S, r ≠ join → ∀ y : Point, |y.1| ≤ R/2 →
    |fderiv ℝ W.uncurry (r,y) (1,F.drift r y + U r y)| ≤ exp (-2*E)
  gradient : ∀ r ∈ Ioo 0 S, r ≠ join → ∀ y : Point, ‖fderiv ℝ (W r) y‖ ≤ Q ^ Cw
  self : ℝ → ℝ
  ext : ℝ
  self_nonneg : ∀ r ∈ Icc 0 S, 0 ≤ self r
  ext_nonneg : 0 ≤ ext
  self_int : IntervalIntegrable self volume 0 S
  self_budget : (∫ r in (0:ℝ)..S, self r) ≤ γ/8
  ext_budget : S * ext ≤ γ/8
  vertical : ∀ r ∈ Icc 0 S, ∀ y : Point, |y.1| ≤ R/2 → |y.2| ≤ 1/2 →
    |(U r y).2| ≤ self r + ext

theorem Output.budget {E Q : ℝ} {q₀ : Field}
    (s : Output F R w E Q Cw γ q₀ W U) :
    (∫ r in (0:ℝ)..S, s.self r + s.ext) ≤ γ/4 := by
  rw [intervalIntegral.integral_add s.self_int intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  linarith only [s.self_budget,s.ext_budget]

section Induction

variable {F : Frame (b^40) M} {v : Family a (b^40)} {x : a.space}
  {q₀ : Field} {Z : ℝ}

/-- The unprojected inputs of the outer map agree at x with the physical
frame. The only older-strip support condition is local to its rectangle. -/
structure Alignment (v : Family a (b^40)) (x : a.space) (F : Frame (b^40) M)
    (j : ℕ) (C γ Cw : ℝ) (ρ : ℝ → ℝ) (W : Path) (U : Velocity) where
  m : Family.Frame a (b^40) C j
  P : a.space × Icc 0 (b^40) → Mat
  O : StripRegions.Rect (a.space × Icc 0 (b^40))
  B : StripRegions.Rect (a.space × Icc 0 (b^40))
  matrix : ∀ t, P (x,t) = M t
  older : ∀ t, O.forward (x,t) = B.forward (x,t)
  width : ∀ t, B.δ (x,t) = F.δ (a.width j) t
  axis : ∀ t, B.e (x,t) = F.e t
  source_width : ∀ t, B.δ (x,t) = m.δ (x,t)
  source_rotation : ∀ t, rotation (B.e (x,t)) = m.O (x,t)
  horizontal : ∀ t, B.r (x,t) = 2 * Widths.Rb a.α (a.L j)
  vertical : ∀ t, B.s (x,t) = 2*γ
  plateau : ∀ t, ∀ y ∈ O.region (x,t), v.centeredSum j (x,t) y = 0
  field : ∀ t : Icc 0 (b^40), ∀ z : Point, ‖z‖ ≤ Widths.Rb a.α (L b j) / 2 →
    let d := D a.α b j / (100 * depth b Cw j)
    U t z = ComparisonSplit.external v x m P O B ρ d γ t z +
      VelocityPhysical.rate F x t j • Kernel.convolve
        (VelocityPhysical.cutoff a.α ρ d) (W t) z

structure Inputs (v : Family a (b^40)) (x : a.space) (F : Frame (b^40) M)
    (j : ℕ) (C γ Cw A K : ℝ) (ρ : ℝ → ℝ) (q₀ : Field) (W : Path) (U : Velocity) where
  C_ge : 1 ≤ C
  positive : 0 < γ
  small : γ ≤ 1/16
  exponent : 0 ≤ Cw
  K_nonneg : 0 ≤ K
  lt : a.α < 1
  data : StripData.Conclusions a
  bounds : Bounds a.α a.c γ K Cw C A b j
  fixed : Fixed a x b j F q₀
  Z : ℝ
  control : TrajectoryBox.Control F (v.u x) (Widths.w (L b j)) (Q b (j+1))
    (H b (j+1)) Z (TrajectoryBox.outerRadius b j) a.α
  strip : Output F (Widths.Rb a.α (L b j)) (Widths.w (L b j)) (depth b Cw j)
    (Q b (j+1)) Cw γ q₀ W U
  align : Alignment v x F j C γ Cw ρ W U

namespace Inputs

variable (i : Inputs v x F j C γ Cw A K ρ q₀ W U)

include i in
theorem width : a.width j = Widths.w (L b j) := by
  rw [Parameters.width,i.fixed.scales]
  rfl

def radius (α b : ℝ) (j : ℕ) := Widths.Rb α (L b j)

theorem radius_pos : 0 < radius a.α b j := by
  unfold radius Widths.Rb
  positivity

/-- The true common velocity minus an extension of the comparison field.
Inside the central square this is the unmodified difference. -/
def errorVelocity (r : ℝ) (z : Point) : Point :=
  F.residual (Widths.w (L b j)) (v.u x) r z - U r (clamp (radius a.α b j / 2) z)

set_option maxHeartbeats 800000 in
def recurrence : FlowRecurrence.Data (v.solves x) F where
  w := Widths.w (L b j)
  Q := Q b (j+1)
  D := D a.α b j
  E := depth b Cw j
  γ := γ
  l := L b j
  ε := VelocitySplit.mass x (j+1) / a.amplitude x (j+1)
  H := H b (j+1)
  C := cost a.α K
  Cw := Cw
  join := i.strip.join
  q := profile x (j+1)
  q₀ := q₀
  p := VelocityPhysical.normalized x j
  W := W
  U := U
  V := errorVelocity (F := F) (v := v) (x := x) (j := j) (U := U)
  b := fun r => i.strip.self r + i.strip.ext
  geometry := i.bounds.geometry i.control
  time := i.bounds.time
  exponent := i.lt.le
  large := i.bounds.large
  w_eq := rfl
  D_eq := rfl
  small := i.bounds.small
  cell := i.bounds.cell_bound
  gap := i.positive
  gap_small := i.small
  eps := (i.bounds.relative x i.fixed.scales rfl i.data).1
  eps_small := (i.bounds.relative x i.fixed.scales rfl i.data).2
  H_nonneg := (H_pos _ _).le
  H_bound := i.bounds.height
  C_nonneg := cost_nonneg i.control.exponent i.lt i.K_nonneg
  coeff := i.bounds.coeff
  Cw_nonneg := i.exponent
  E_eq := rfl
  join_mem := i.strip.join_mem
  M_cont := i.control.matrix
  q_cont := ((a.stripBounds x.property).regular _).1.continuous
  p_cont := (VelocityPhysical.normalized_smooth x i.data j).1.continuous
  W_cont := i.strip.cont
  V_cont := (residual_cont F (v.solves x) i.control.matrix i.control.width).sub
    (clamp_cont (div_nonneg (radius_pos (a := a) (b := b) (j := j)).le (by norm_num))
      i.strip.local_cont)
  q_unit := (a.stripBounds x.property).range _
  p_unit := VelocityPhysical.normalized_unit x i.data j
  W_unit := i.strip.range
  central := i.fixed.central
  approx := i.strip.approx
  tail := by rw [← i.width]; exact i.bounds.tail x i.fixed.scales
  W_diff := i.strip.diff
  W_eq := fun r hr hj z hz => i.strip.transport r hr hj z ((norm_fst_le z).trans hz)
  gradient := by
    intro r hr hj z v
    rw [slice (i.strip.diff r hr hj z),← Real.norm_eq_abs]
    exact ((fderiv ℝ (W r) z).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (i.strip.gradient r hr hj z) (norm_nonneg _))
  support := fun r hr hj z v hz =>
    outside (i.strip.diff r hr hj z) (i.strip.support _ (Ioo_subset_Icc_self hr)) hz v
  split := by
    intro r _ z hz
    unfold errorVelocity
    rw [clamp_id (show ‖z‖ ≤ radius a.α b j / 2 from hz)]
    abel
  vertical := fun r hr z hz => i.strip.vertical r hr z ((norm_fst_le z).trans hz)
  b_nonneg := fun r hr => add_nonneg (i.strip.self_nonneg r hr) i.strip.ext_nonneg
  b_int := i.strip.self_int.add intervalIntegrable_const
  b_budget := i.strip.budget

include i

theorem joined : ComparisonSplit.Joined v x i.align.m i.align.P i.align.O i.align.B ρ i.recurrence := by
  refine ⟨?_,?_,rfl,rfl,rfl,?_,i.align.matrix,i.align.older,i.align.width,i.align.axis,
    i.align.source_width,i.align.source_rotation,i.align.horizontal,i.align.vertical,
    i.align.plateau,?_⟩
  · rw [i.fixed.scales]
    rfl
  · rw [i.fixed.scales]
    rfl
  · have h := i.fixed.amplitude
    rw [i.width] at h
    exact terminal F (v.solves x).positive.le i.control.width h
  · intro t z hz
    have h := i.align.field t z hz
    dsimp only [VelocityPhysical.rate] at h
    rw [i.width] at h
    exact h

theorem regular (hu : ComparisonSplit.Uniform a.α ρ K) :
    ComparisonDerivative.Regular i.recurrence
      (ComparisonFlux.cutoff i.recurrence (HeatKernel.coefficient a.α) ρ)
      (frequency i.recurrence (a.amplitude x (j+1))) K :=
  hu rfl i.data i.joined le_rfl

theorem lower : ∀ r ∈ Icc 0 (b^40), exp (-2*C*L b j) ≤ F.δ (Widths.w (L b j)) r := by
  intro r hr
  let t : Icc 0 (b^40) := ⟨r,hr⟩
  have h := i.align.m.lower (x,t)
  rw [← i.align.source_width t,i.align.width t,i.width,i.fixed.scales] at h
  exact h

/-- Both integrals of Lemma 6.21 with the physical q and tail. -/
theorem comparison (hu : ComparisonSplit.Uniform a.α ρ K) (t : Icc 0 (b^40)) :
    let δ := F.δ (a.width j) t
    let region := CenterCell.box (aspect F (Q b (j+1)) t) (D a.α b j)
    let m := VelocitySplit.mass x (j+1)
    let H := exp (-depth b Cw j)
    δ ^ 2 * (∫ z in region, |v.strip (j+1) (x,t) (F.A (a.width j) t z) - W t z|) ≤ H ∧
    m / a.amplitude x (j+1) * (δ ^ 2 * (∫ z in region ∩ {z : Point | 2*γ < |z.2|},
      m⁻¹ * v.tail (j+1) (x,t) (F.A (a.width j) t z))) ≤ H := by
  rw [i.width]
  exact ComparisonSplit.comparison hu i.data i.joined le_rfl t

/-- New-strip plateau in physical coordinates. Used directly in the
time-derivative estimate for the next partial sum. -/
theorem plateau_closed (hu : ComparisonSplit.Uniform a.α ρ K) (t : Icc 0 (b^40)) (z : Point)
    (hz : Kernel.radius z ≤ 2 * (γ * F.δ (a.width j) t)) : v.strip (j+1) (x,t) z = 1 := by
  have hp := i.bounds.plateau x i.fixed.scales rfl i.fixed.central
  have h (y : Point) (hy : ‖y‖ ≤ 2*γ) : i.recurrence.q (i.recurrence.label t y) = 1 :=
    ComparisonSmall.plateau (i.regular hu).toSplit i.lower i.bounds.velocity i.bounds.exponent
      i.bounds.margin i.bounds.drift i.bounds.gap hp t hy
  rw [i.width,← mul_assoc] at hz
  exact ComparisonSmall.physical_plateau i.recurrence t h hz

theorem plateau (hu : ComparisonSplit.Uniform a.α ρ K) (t : Icc 0 (b^40)) (z : Point)
    (hz : Kernel.radius z < 2 * (γ * F.δ (a.width j) t)) : v.strip (j+1) (x,t) z = 1 :=
  i.plateau_closed hu t z hz.le


/-- Exact identification with the self term in ou:V0. -/
theorem self_eq (t : Icc 0 (b^40)) :
    selfVelocity i.recurrence ρ (a.amplitude x (j+1)) t =
      StripGevrey.selfTerm v j i.align.B ρ (length i.recurrence) (x,t) := by
  have hA : i.align.B.forward (x,t) = F.A i.recurrence.w t := by
    rw [StripRegions.Rect.forward,i.align.width,i.align.axis,i.width]
    rfl
  have hB : i.align.B.inverse (x,t) = F.B i.recurrence.w t := by
    rw [StripRegions.Rect.inverse,i.align.width,i.align.axis,i.width]
    rfl
  funext z
  unfold selfVelocity StripGevrey.selfTerm StripRemainder.entire StripRemainder.response
  rw [hB,hA,scalar_strip v x j i.recurrence rfl t]
  rfl

theorem self_bound {A₀ : ℝ} (hA : A₀^2/3 ≤ A) (t : Icc 0 (b^40))
    (hh : StripGevrey.Third a.α (D a.α b j) A₀ (length i.recurrence) (radius a.α b j)
      (StripGevrey.selfTerm v j i.align.B ρ (length i.recurrence) (x,t)))
    (k : Fin 2) :
    ‖fderiv ℝ (selfVelocity i.recurrence ρ (a.amplitude x (j+1)) t) 0
      (Module.Basis.finTwoProd ℝ k)‖ ≤ A * i.recurrence.D ^ (-a.α/2) / length i.recurrence := by
  have hR := radius_pos (a := a) (b := b) (j := j)
  have hz : (0:Point) ∈ Compactness.box (radius a.α b j) := Metric.mem_closedBall_self (by positivity)
  have he := (Kernel.norm_le_radius _).trans (hh.bound [k] _ hz)
  rw [i.self_eq]
  simp only [MixedDeriv.jet_cons,MixedDeriv.jet_nil,List.length_cons,List.length_nil,
    Compactness.fieldBounds,Nat.zero_add,Nat.one_add,Nat.factorial_one,Nat.cast_one,one_pow,mul_one,pow_one] at he
  have hd : 0 < length i.recurrence := i.recurrence.geometry.gap_pos
  have hD := zero_lt_one.trans_le i.bounds.gap
  refine he.trans ?_
  change _ ≤ A * D a.α b j ^ (-a.α/2) / length i.recurrence
  have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hA
    (Real.rpow_nonneg hD.le (-a.α/2))) hd.le
  rw [show Nat.succ 1 = 2 from rfl]
  refine le_trans ?_ h
  exact le_of_eq (by ring)

/-- The exact entrywise estimate requested by the next retraction,
with the prediction evaluated using the actual S4 matrix. -/
theorem entries {A₀ : ℝ} (hu : ComparisonSplit.Uniform a.α ρ K)
    (hc : HeatCutoff.Cutoff ρ Cρ) (hA : A₀^2/3 ≤ A)
    (hh : ∀ t : Icc 0 (b^40), StripGevrey.Third a.α (D a.α b j) A₀
      (D a.α b j / (100 * depth b Cw j)) (radius a.α b j)
      (StripGevrey.selfTerm v j i.align.B ρ (D a.α b j / (100 * depth b Cw j)) (x,t)))
    (r : StripMatrix.Radius a (b^40)) (hr : ∀ t, r.val (x,t) = γ * F.δ (a.width j) t)
    (hold : ∀ t, ∀ z ∈ cell, Transport.square z < (r.val (x,t)) ^ 2 →
      ∀ n ≤ j, v.strip n (x,t) z = 1)
    (P : a.space × Icc 0 (b^40) → Mat)
    (hP : ∀ t, P (x,t) = fderiv ℝ (Kernel.convolve
      (VelocityPhysical.cutoff a.α ρ (D a.α b j / (100 * depth b Cw j))) (W t)) 0)
    (k l : Fin 2) (t : Icc 0 (b^40)) :
    |StripMatrix.entry (StripMatrix.matrix v (j+1) r (x,t)) k l -
      StripMatrix.entry (ComparisonDerivative.predicted
        (fderiv ℝ (Synthesis.velocity a.α (v.centeredSum j (x,t))) 0)
        (F.e t) (a.amplitude x (j+1) * (F.δ (a.width j) t)^(-a.α))
        (P (x,t))) k l| ≤ 2 * exp (-(a.α^2 / 200) * (L b j) ^ (1/2 : ℝ)) := by
  specialize hr t
  rw [i.width] at hr
  rw [hP t,i.width]
  have hl : 1 ≤ L b j := by linarith [i.bounds.initial]
  exact matrix_amplitude v x j i.recurrence hc (i.regular hu) rfl t r hr (hold t)
    (i.bounds.plateau x i.fixed.scales rfl i.fixed.central) (i.strip.plateau _ t.property)
    i.C_ge hl i.bounds.margin i.lower i.bounds.derivative i.bounds.velocity i.bounds.exponent
    i.bounds.drift i.bounds.cutoff (i.self_bound hA t (hh t)) k l

end Inputs
end Induction

end Gsqg.ComparisonData

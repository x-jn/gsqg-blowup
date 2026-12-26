module

public import Gsqg.Plane.Recovery.Frames
public import Gsqg.Recurrence
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# Transport of the two errors for a planar motion

This is the planar version of the moving-layer argument in
Gsqg.FlowRecurrence. The strip and the normalized tail move by the
same inverse flow. The change of variables uses area preservation
and the two frame Jacobians. No periodic PDE is imposed on the flow.
-/

noncomputable section
namespace Gsqg.Plane.Recovery.FlowRecurrence

open MeasureTheory Filter Set Gsqg.MovingFrame Gsqg.FrameComparison
  Gsqg.CenterCell Gsqg.Recurrence
open scoped Real ENNReal ContDiff Topology

variable {S α : ℝ} {M : ℝ → Mat} {u : Velocity}
  {F : Frame S M} {h : Motion α S u}

set_option maxRecDepth 8192
/-- The analytic and geometric inputs before the spatial estimate ou:L1.
The comparison velocity is U, the difference field in ou:G is V and
the majorant of the vertical speed in ou:fint is b. -/
structure Data (h : Motion α S u) (F : Frame S M) where
  w : ℝ
  Q : ℝ
  D : ℝ
  E : ℝ
  γ : ℝ
  l : ℝ
  ε : ℝ
  H : ℝ
  C : ℝ
  Cw : ℝ
  join : ℝ
  q : Field
  q₀ : Field
  p : Field
  W : Path
  U : Velocity
  V : Velocity
  b : ℝ → ℝ
  geometry : Geometry F u w Q D E α
  time : S ≤ Q
  exponent : α ≤ 1
  large : 128 ≤ Q
  w_eq : w = Real.exp (-Real.sqrt l)
  D_eq : D = Real.exp (α / 100 * Real.sqrt l)
  small : Q ^ 6 ≤ Real.exp (Real.sqrt l)
  cell : w * (D * Q ^ 1000) < Real.pi
  gap : 0 < γ
  gap_small : γ ≤ 1 / 16
  eps : 0 ≤ ε
  eps_small : ε * ⌈E⌉₊ ≤ 1
  H_nonneg : 0 ≤ H
  H_bound : H ≤ Q ^ (25/9 : ℝ)
  C_nonneg : 0 ≤ C
  coeff : C + 2 / γ * C ≤ Q ^ (2/9 : ℝ)
  Cw_nonneg : 0 ≤ Cw
  E_eq : E = Q ^ (Cw + 6)
  join_mem : join ∈ Icc 0 S
  M_cont : ContinuousOn M (Icc 0 S)
  q_cont : Continuous q
  p_cont : Continuous p
  W_cont : ContinuousOn W.uncurry (Icc 0 S ×ˢ (univ : Set Point))
  V_cont : ContinuousOn V.uncurry (Icc 0 S ×ˢ (univ : Set Point))
  q_unit : ∀ x, q x ∈ Icc (0:ℝ) 1
  p_unit : ∀ x, p x ∈ Icc (0:ℝ) 1
  W_unit : ∀ r ∈ Icc 0 S, ∀ x, W r x ∈ Icc (0:ℝ) 1
  central : ∀ y : Point, ‖y‖ < Real.pi → q y = q₀ y
  approx : ∀ y : Point, |y.1| ≤ D * Q ^ 1000 / 2 * w →
    |q₀ y - W 0 (w⁻¹ • y)| ≤ Real.exp (-2 * E)
  tail : ∀ y : Point, ‖y‖ < Real.pi → p y ≠ 0 → |y.2| ≤ γ / 2 * w
  W_diff : ∀ r ∈ Ioo 0 S, r ≠ join → ∀ y, DifferentiableAt ℝ W.uncurry (r,y)
  W_eq : ∀ r ∈ Ioo 0 S, r ≠ join → ∀ y : Point, ‖y‖ ≤ D * Q ^ 1000 / 2 →
    |fderiv ℝ W.uncurry (r,y) (1,F.drift r y + U r y)| ≤ Real.exp (-2 * E)
  gradient : ∀ r ∈ Ioo 0 S, r ≠ join → ∀ y v : Point,
    |fderiv ℝ W.uncurry (r,y) (0,v)| ≤ Q ^ Cw * ‖v‖
  support : ∀ r ∈ Ioo 0 S, r ≠ join → ∀ y v : Point, 5/4 < |y.2| →
    fderiv ℝ W.uncurry (r,y) (0,v) = 0
  split : ∀ r ∈ Icc 0 S, ∀ y : Point, ‖y‖ ≤ D * Q ^ 1000 / 2 →
    F.residual w u r y = U r y + V r y
  vertical : ∀ r ∈ Icc 0 S, ∀ y : Point, ‖y‖ ≤ D * Q ^ 1000 / 2 →
    |y.2| ≤ 1/2 → |(U r y).2| ≤ b r
  b_nonneg : ∀ r ∈ Icc 0 S, 0 ≤ b r
  b_int : IntervalIntegrable b volume 0 S
  b_budget : (∫ r in (0:ℝ)..S, b r) ≤ γ / 4

namespace Data

variable (d : Data h F)

def label (r : ℝ) (x : Point) := Motion.back h r (F.A d.w r x)

def error (r : ℝ) (x : Point) := |d.q (d.label r x) - d.W r x|

def mass (r : ℝ) (x : Point) := d.p (d.label r x)

def g (r : ℝ) (x : Point) :=
  {y : Point | |y.2| ≤ 5/4}.indicator (fun y => ‖d.V r y‖) x

def y (i : ℕ) := radius d.D ⌈d.E⌉₊ i

def x (i : ℕ) (r : ℝ) := d.y i * aspect F d.Q r

def threshold (i : ℕ) (r : ℝ) :=
  d.γ * (1 + (i:ℝ) / (2 * ⌈d.E⌉₊)) + ∫ s in (0:ℝ)..r, d.b s

def stripError (i : ℕ) (r : ℝ) :=
  bandMass (F.δ d.w r) (d.x i r) (d.y i) 0 (d.error r)

def escaped (i : ℕ) (r : ℝ) :=
  bandMass (F.δ d.w r) (d.x i r) (d.y i) (d.threshold i r) (d.mass r)

def A (i : ℕ) (r : ℝ) := d.stripError i r + d.ε * d.escaped i r

def gapError (t : Icc 0 S) (x : Point) (r : ℝ) :=
  d.q (d.label t x) - d.W r (Motion.X h F d.w t x r)

def pathFlux (t : Icc 0 S) (x : Point) (r : ℝ) := d.g r (Motion.X h F d.w t x r)

/-- The spatial estimate from the localized kernel, before the change
of variables. Its right hand side uses the actual previous two masses. -/
def Flux : Prop :=
  ∀ i < ⌈d.E⌉₊, ∀ r ∈ Icc 0 S,
    F.δ d.w r ^ 2 * (∫ z in larger F d.Q d.D d.E α (i+1) r, d.g r z) ≤ d.C * d.H * d.A i r

theorem label_eq (t : Icc 0 S) (x : Point) :
    d.label t x = Motion.flow h t (Motion.start h) (F.A d.w t x) := by
  rw [label,Motion.back_eq h t.property]

theorem label_cont : ContinuousOn d.label.uncurry (Icc 0 S ×ˢ (univ : Set Point)) := by
  have ha : ContinuousOn (F.A d.w) (Icc 0 S) :=
    fun _ hr => (F.A_deriv d.w hr).continuousWithinAt
  have he : MapsTo Prod.fst (Icc 0 S ×ˢ (univ : Set Point)) (Icc 0 S) := fun _ h => h.1
  exact (Motion.back_smooth h).continuousOn.comp
    (continuousOn_fst.prodMk ((ha.comp continuousOn_fst he).clm_apply continuousOn_snd))
    (fun _ h => ⟨h.1,trivial⟩)

theorem error_cont : ContinuousOn d.error.uncurry (Icc 0 S ×ˢ (univ : Set Point)) :=
  ((d.q_cont.comp_continuousOn d.label_cont).sub d.W_cont).abs

theorem mass_cont : ContinuousOn d.mass.uncurry (Icc 0 S ×ˢ (univ : Set Point)) :=
  d.p_cont.comp_continuousOn d.label_cont

theorem error_unit (r : ℝ) (hr : r ∈ Icc 0 S) (z : Point) :
    d.error r z ∈ Icc (0:ℝ) 1 := by
  obtain ⟨h₁,h₂⟩ := d.q_unit (d.label r z)
  obtain ⟨h₃,h₄⟩ := d.W_unit r hr z
  exact ⟨abs_nonneg _,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem g_nonneg (r : ℝ) (z : Point) : 0 ≤ d.g r z :=
  indicator_nonneg (fun _ _ => norm_nonneg _) _

theorem g_upper (r : ℝ) (z : Point) : d.g r z ≤ ‖d.V r z‖ := by
  by_cases hz : |z.2| ≤ 5/4
  · exact (indicator_of_mem (show z ∈ {y : Point | |y.2| ≤ 5/4} from hz) _).le
  · simp [g,hz]

theorem δ_cont : ContinuousOn (F.δ d.w) (Icc 0 S) :=
  fun _ hr => (F.dδ d.w hr).continuousWithinAt

theorem x_cont (i : ℕ) : ContinuousOn (d.x i) (Icc 0 S) :=
  continuousOn_const.mul (fun r hr => ((aspect_solves F d.Q h.positive.le).2 r hr).continuousWithinAt)

theorem threshold_cont (i : ℕ) : ContinuousOn (d.threshold i) (Icc 0 S) := by
  have hbi : IntegrableOn d.b (uIcc 0 S) volume := by
    rw [uIcc_of_le h.positive.le]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le h.positive.le).mp d.b_int
  have hi := intervalIntegral.continuousOn_primitive_interval hbi
  rw [uIcc_of_le h.positive.le] at hi
  exact continuousOn_const.add hi

theorem xy_bound (i : ℕ) (hi : i < ⌈d.E⌉₊) (r : ℝ) (hr : r ∈ Icc 0 S) :
    d.x i r ≤ 2 * d.D * d.Q ^ 4 ∧ d.y i ≤ 2 * d.D * d.Q ^ 4 := by
  have hb := radius_bounds d.geometry.size (Nat.pos_of_ne_zero (by omega : ⌈d.E⌉₊ ≠ 0)) hi.le
  have hx := mul_le_mul hb.2 (d.geometry.upper hr) (zero_le_one.trans (d.geometry.lower hr))
    (by linarith [d.geometry.size] : 0 ≤ 2 * d.D)
  exact ⟨hx,hb.2.trans (le_mul_of_one_le_right (by linarith [d.geometry.size])
    ((d.geometry.lower hr).trans (d.geometry.upper hr)))⟩

theorem A_cont {i : ℕ} (hi : i < ⌈d.E⌉₊) : ContinuousOn (d.A i) (Icc 0 S) := by
  have hE : ContinuousOn (d.stripError i) (Icc 0 S) :=
    moving_mass (d.x_cont i) continuousOn_const continuousOn_const d.δ_cont (d.xy_bound i hi)
      zero_le_one (fun z => d.error_cont.uncurry_right z trivial)
      (fun r hr => (continuousOn_univ.mp (d.error_cont.uncurry_left r hr)).aestronglyMeasurable)
      (fun r hr z _ => (abs_of_nonneg (d.error_unit r hr z).1).trans_le (d.error_unit r hr z).2)
  have hm : ContinuousOn (d.escaped i) (Icc 0 S) :=
    moving_mass (d.x_cont i) continuousOn_const (d.threshold_cont i) d.δ_cont (d.xy_bound i hi)
      zero_le_one (fun z => d.mass_cont.uncurry_right z trivial)
      (fun r hr => (continuousOn_univ.mp (d.mass_cont.uncurry_left r hr)).aestronglyMeasurable)
      (fun _ _ _ _ => (abs_of_nonneg (d.p_unit _).1).trans_le (d.p_unit _).2)
  exact hE.add (continuousOn_const.mul hm)

theorem b_bound (t : Icc 0 S) : (∫ r in (0:ℝ)..t.val, d.b r) ≤ d.γ / 4 :=
  (intervalIntegral.integral_mono_interval le_rfl t.property.1 t.property.2
    ((ae_restrict_iff' measurableSet_Ioc).mpr
      (ae_of_all _ (fun r hr => d.b_nonneg r (Ioc_subset_Icc_self hr)))) d.b_int).trans d.b_budget

theorem n_pos : 0 < (⌈d.E⌉₊:ℝ) := (zero_lt_one.trans_le d.geometry.depth).trans_le (Nat.le_ceil _)

theorem threshold_le {i : ℕ} (hi : i ≤ ⌈d.E⌉₊) (t : Icc 0 S) :
    d.threshold i t ≤ 2 * d.γ := by
  have he : (i:ℝ) / (2 * ⌈d.E⌉₊) ≤ 1 / 2 := by
    rw [div_le_iff₀ (mul_pos (by norm_num) d.n_pos)]
    linarith only [show (i:ℝ) ≤ ⌈d.E⌉₊ by exact_mod_cast hi]
  unfold threshold
  linarith only [mul_le_mul_of_nonneg_left he d.gap.le,d.b_bound t,d.gap]

theorem band_zero (i : ℕ) (r : ℝ) :
    band (d.x i r) (d.y i) 0 = layer F d.Q d.D d.E i r := by
  ext z
  simp [band,x,y,layer,box,abs_nonneg]

theorem budget (t : Icc 0 S) {i : ℕ} (hi : i ≤ ⌈d.E⌉₊) :
    (terminalMeasure F d.w d.Q d.D d.E i t).real univ * (1 + S) ≤ 1 :=
  d.geometry.budget t hi d.large d.time d.exponent d.w_eq d.D_eq d.small

theorem area (r : ℝ) (hr : r ∈ Icc 0 S) :
    2 * (F.δ d.w r ^ 2 * volume.real (band (d.x 0 r) (d.y 0) 0)) ≤ 1 := by
  have ha := d.budget ⟨r,hr⟩ (Nat.zero_le _)
  rw [d.band_zero,mul_comm (2:ℝ)]
  refine le_trans ?_ ha
  have hm : (terminalMeasure F d.w d.Q d.D d.E 0 r).real univ =
      F.δ d.w r ^ 2 * volume.real (layer F d.Q d.D d.E 0 r) := by
    simp [terminalMeasure,FrameComparison.weight,measureReal_def,ENNReal.toReal_ofReal (sq_nonneg _)]
  rw [← hm]
  exact mul_le_mul_of_nonneg_left (by linarith [d.geometry.time]) measureReal_nonneg

theorem frame_bound (t : Icc 0 S) {i : ℕ} (hi : i < ⌈d.E⌉₊)
    {z : Point} (hz : z ∈ layer F d.Q d.D d.E (i+1) t)
    {r : ℝ} (hr : r ∈ Icc 0 t.val) :
    ‖Motion.X h F d.w t z r‖ ≤ d.D * d.Q ^ 1000 / 2 :=
  (Motion.neighborhood h d.geometry t hi hz hr (z := Motion.X h F d.w t z r)
    (by rw [sub_self,norm_zero]; exact d.geometry.gap_pos.le)).2.2

theorem initial_error (t : Icc 0 S) {i : ℕ} (hi : i < ⌈d.E⌉₊)
    {z : Point} (hz : z ∈ layer F d.Q d.D d.E (i+1) t) :
    |d.gapError t z 0| ≤ Real.exp (-2 * d.E) := by
  rw [gapError,d.label_eq]
  exact Motion.initial h d.geometry t hi hz rfl d.cell d.q d.q₀ (d.W 0) d.central d.approx

theorem initial_tail (t : Icc 0 S) {i : ℕ} (hi : i < ⌈d.E⌉₊)
    {z : Point} (hz : z ∈ layer F d.Q d.D d.E (i+1) t)
    (hne : d.mass t z ≠ 0) : |(Motion.X h F d.w t z 0).2| ≤ d.γ / 2 := by
  let y := Motion.X h F d.w t z 0
  have hb : ‖y‖ ≤ d.D * d.Q ^ 1000 / 2 := d.frame_bound t hi hz (left_mem_Icc.mpr t.property.1)
  have hw := d.geometry.width
  have hy : ‖d.w • y‖ < Real.pi := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hw]
    exact (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg y] : ‖y‖ ≤ d.D * d.Q ^ 1000)
      hw.le).trans_lt d.cell
  have he : d.label t z = d.w • y := (d.label_eq t z).trans (Motion.initial_foot h F hw t z).symm
  rw [mass,he] at hne
  have hp := d.tail _ hy hne
  rw [Prod.smul_snd,smul_eq_mul,abs_mul,abs_of_pos hw,mul_comm] at hp
  exact le_of_mul_le_mul_right hp hw

theorem path_cont (t : Icc 0 S) (z : Point) :
    ContinuousOn (Motion.X h F d.w t z) (Icc 0 S) :=
  fun _ hr => (Motion.velocity h F d.geometry.width t z hr).continuousWithinAt

theorem flux_bound (hf : d.Flux) (t : Icc 0 S) {i : ℕ} (hi : i < ⌈d.E⌉₊)
    (r : ℝ) (hr : r ∈ Icc 0 t.val) :
    (∫ z, d.pathFlux t z r ∂terminalMeasure F d.w d.Q d.D d.E (i+1) t) ≤
      d.C * d.H * d.A i r := by
  have hs : r ∈ Icc 0 S := ⟨hr.1,hr.2.trans t.property.2⟩
  have hc := continuousOn_univ.mp (d.V_cont.uncurry_left r hs)
  have hg : IntegrableOn (d.g r) (larger F d.Q d.D d.E α (i+1) r) :=
    (hc.norm.continuousOn.integrableOn_compact (compact_box _ _)).indicator
      (measurableSet_le continuous_snd.abs.measurable measurable_const)
  exact (Motion.flux h d.geometry t hi hr (d.g r) (d.g_nonneg r) hg).2.trans (hf i hi r hs)

/-- Integrability on the product is proved before interchanging the
velocity-error integrals. The cutoff is allowed to be discontinuous. -/
theorem flux_int (t : Icc 0 S) (i : ℕ) :
    Integrable (d.pathFlux t).uncurry
      ((terminalMeasure F d.w d.Q d.D d.E i t).prod (volume.restrict (Ioc 0 t.val))) := by
  let B := layer F d.Q d.D d.E i t
  let K := B ×ˢ Icc (0:ℝ) t.val
  let Z := (Motion.X h F d.w t).uncurry
  let v := fun p : Point × ℝ => ‖d.V p.2 (Z p)‖
  have hk : IsCompact K := (compact_box _ _).prod isCompact_Icc
  have hs : K ⊆ (univ : Set Point) ×ˢ Icc 0 S :=
    fun _ h => ⟨trivial,h.2.1,h.2.2.trans t.property.2⟩
  have hz : ContinuousOn Z K := (Motion.continuous_X h F d.geometry.width t).mono hs
  have hv : ContinuousOn v K :=
    (d.V_cont.comp (continuousOn_snd.prodMk hz) (fun _ h => ⟨(hs h).2,trivial⟩)).norm
  let R := K ∩ (fun p => |(Z p).2|) ⁻¹' Iic (5/4 : ℝ)
  have hm : MeasurableSet R :=
    (hz.snd.abs.preimage_isClosed_of_isClosed hk.isClosed isClosed_Iic).measurableSet
  have hi : IntegrableOn (d.pathFlux t).uncurry K (volume.prod volume) := by
    refine ((hv.integrableOn_compact hk).indicator hm).congr_fun ?_ hk.measurableSet
    intro p hp
    by_cases hy : |(Z p).2| ≤ 5/4
    · have hr : p ∈ R := ⟨hp,hy⟩
      simp only [indicator_of_mem hr]
      exact (indicator_of_mem (show Z p ∈ {y : Point | |y.2| ≤ 5/4} from hy) (fun y => ‖d.V p.2 y‖)).symm
    · have hr : p ∉ R := fun h => hy h.2
      simp only [indicator_of_notMem hr]
      exact (indicator_of_notMem (show Z p ∉ {y : Point | |y.2| ≤ 5/4} from hy) (fun y => ‖d.V p.2 y‖)).symm
  rw [terminalMeasure,FrameComparison.weight,Measure.restrict_smul,Measure.prod_smul_left,Measure.prod_restrict]
  exact (hi.mono_set (prod_mono (Subset.refl B) Ioc_subset_Icc_self)).integrable.smul_measure
    ENNReal.ofReal_ne_top

/-- Differential bound on the trajectory away from the joining time. -/
theorem gap_deriv (t : Icc 0 S) {i : ℕ} (hi : i < ⌈d.E⌉₊)
    {z : Point} (hz : z ∈ layer F d.Q d.D d.E (i+1) t)
    {r : ℝ} (hr : r ∈ Ioo 0 t.val) (hne : r ≠ min d.join t.val) :
    HasDerivAt (d.gapError t z) (deriv (d.gapError t z) r) r ∧
    |deriv (d.gapError t z) r| ≤ Real.exp (-2 * d.E) + d.Q ^ d.Cw * d.pathFlux t z r := by
  have hrt : r ∈ Ioo 0 S := ⟨hr.1,hr.2.trans_le t.property.2⟩
  have hj : r ≠ d.join := fun he => hne (by rw [← he,min_eq_left hr.2.le])
  let y := Motion.X h F d.w t z r
  let L := fderiv ℝ d.W.uncurry (r,y)
  have hy := d.frame_bound t hi hz (Ioo_subset_Icc_self hr)
  have hd := (Motion.velocity h F d.geometry.width t z (Ioo_subset_Icc_self hrt)).hasDerivAt
    (Icc_mem_nhds hrt.1 hrt.2)
  have he : HasDerivAt (d.gapError t z)
      (-(L (1,F.drift r y + F.residual d.w u r y))) r :=
    (((d.W_diff r hrt hj y).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id' r).prodMk hd)).const_sub _)
  rw [he.deriv]
  refine ⟨he,?_⟩
  rw [abs_neg,d.split r (Ioo_subset_Icc_self hrt) y hy,
    show (1,F.drift r y + (d.U r y + d.V r y)) =
      ((1:ℝ),F.drift r y + d.U r y) + (0,d.V r y) by simp [add_assoc],map_add]
  refine (abs_add_le _ _).trans (add_le_add (d.W_eq r hrt hj y hy) ?_)
  change |L (0,d.V r y)| ≤ d.Q ^ d.Cw * d.g r y
  by_cases hband : |y.2| ≤ 5/4
  · rw [g,indicator_of_mem (show y ∈ {w : Point | |w.2| ≤ 5/4} from hband)]
    exact d.gradient r hrt hj y _
  · rw [g,indicator_of_notMem (show y ∉ {w : Point | |w.2| ≤ 5/4} from hband),
      show L (0,d.V r y) = 0 from d.support r hrt hj y _ (lt_of_not_ge hband),abs_zero,mul_zero]

theorem gap_int (t : Icc 0 S) {i : ℕ} (hi : i < ⌈d.E⌉₊)
    {z : Point} (hz : z ∈ layer F d.Q d.D d.E (i+1) t) :
    IntervalIntegrable (deriv (d.gapError t z)) volume 0 t.val := by
  have hv : ContinuousOn (fun r => ‖d.V r (Motion.X h F d.w t z r)‖) (Icc 0 S) :=
    (d.V_cont.comp (continuousOn_id.prodMk (d.path_cont t z)) (fun _ h => ⟨h,trivial⟩)).norm
  have hc := (continuousOn_const (c := Real.exp (-2 * d.E))).add
    ((continuousOn_const (c := d.Q ^ d.Cw)).mul hv)
  have hb := hc.integrableOn_Icc (μ := volume)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le t.property.1]
  refine (hb.mono_set (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right t.property.2))).mono'
    (measurable_deriv _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    Measure.ae_ne _ (min d.join t.val)] with r hr hne
  rw [Real.norm_eq_abs]
  exact (d.gap_deriv t hi hz hr hne).2.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (d.g_upper _ _)
      (Real.rpow_nonneg (by linarith [d.large]) _)))

theorem gap_final (t : Icc 0 S) :
    (fun z => d.gapError t z t) = fun z => d.q (d.label t z) - d.W t z := by
  funext z
  rw [gapError,Motion.terminal h F d.geometry.width]

theorem terminal_int {k : Field} (hk : Continuous k) (t : Icc 0 S) (i : ℕ) :
    Integrable k (terminalMeasure F d.w d.Q d.D d.E i t) := by
  rw [terminalMeasure,FrameComparison.weight,Measure.restrict_smul]
  exact (hk.continuousOn.integrableOn_compact (compact_box _ _)).integrable.smul_measure
    ENNReal.ofReal_ne_top

theorem strip_step (hf : d.Flux) {i : ℕ} (hi : i < ⌈d.E⌉₊) (t : Icc 0 S) :
    d.stripError (i+1) t ≤ Real.exp (-2 * d.E) +
      d.C * d.H * d.Q ^ d.Cw * ∫ r in (0:ℝ)..t.val, d.A i r := by
  have hq : Integrable (fun z => d.gapError t z t)
      (terminalMeasure F d.w d.Q d.D d.E (i+1) t) := by
    rw [d.gap_final]
    exact d.terminal_int
      ((d.q_cont.comp (continuousOn_univ.mp (d.label_cont.uncurry_left t.val t.property))).sub
        (continuousOn_univ.mp (d.W_cont.uncurry_left t.val t.property))) _ _
  have hEq : d.stripError (i+1) t =
      ∫ z, |d.gapError t z t| ∂terminalMeasure F d.w d.Q d.D d.E (i+1) t := by
    rw [stripError,bandMass,d.band_zero,terminal_integral]
    simp only [error,gapError,Motion.terminal h F d.geometry.width]
  rw [hEq]
  refine strip_transport (q := d.gapError t) (d := fun z => deriv (d.gapError t z))
    (s := min d.join t.val)
    ⟨le_min d.join_mem.1 t.property.1,min_le_right _ _⟩ t.property.2
    (by linarith [d.large]) (d.budget t hi) hq (d.flux_int t _)
    (ContinuousOn.intervalIntegrable_of_Icc t.property.1
      ((d.A_cont hi).mono (Icc_subset_Icc_right t.property.2)))
    (d.flux_bound hf t hi) ?_
  filter_upwards [ae_terminal F d.w d.Q d.D d.E (i+1) t] with z hz
  refine ⟨?_,fun _ hr hne => (d.gap_deriv t hi hz hr hne).1,d.gap_int t hi hz,
    fun _ hr hne => (d.gap_deriv t hi hz hr hne).2,d.initial_error t hi hz⟩
  exact (continuousOn_const.sub (d.W_cont.comp (continuousOn_id.prodMk (d.path_cont t z))
    (fun _ h => ⟨h,trivial⟩))).mono (Icc_subset_Icc_right t.property.2)

def Y (t : Icc 0 S) (z : Point) (r : ℝ) := (Motion.X h F d.w t z r).2

def verticalSpeed (t : Icc 0 S) (z : Point) (r : ℝ) :=
  (F.residual d.w u r (Motion.X h F d.w t z r)).2

theorem verticalSpeed_cont (t : Icc 0 S) (z : Point) :
    ContinuousOn (d.verticalSpeed t z) (Icc 0 S) := by
  have hA : ContinuousOn (F.A d.w) (Icc 0 S) :=
    fun _ hr => (F.A_deriv d.w hr).continuousWithinAt
  have hB : ContinuousOn (F.B d.w) (Icc 0 S) :=
    fun _ hr => (F.B_diff d.geometry.width hr).continuousWithinAt
  have hx := hA.clm_apply (d.path_cont t z)
  have hu := h.velocitySmooth.continuousOn.comp (continuousOn_id.prodMk hx)
    (fun _ hr => ⟨hr,trivial⟩)
  exact (hB.clm_apply (hu.sub (d.M_cont.clm_apply hx))).snd

theorem verticalSpeed_deriv (t : Icc 0 S) (z : Point) {r : ℝ} (hr : r ∈ Ioo 0 t.val) :
    HasDerivAt (d.Y t z) (d.verticalSpeed t z r) r := by
  have hrt : r ∈ Ioo 0 S := ⟨hr.1,hr.2.trans_le t.property.2⟩
  have hd := (Motion.velocity h F d.geometry.width t z (Ioo_subset_Icc_self hrt)).hasDerivAt
    (Icc_mem_nhds hrt.1 hrt.2)
  change HasDerivAt (fun s => (Motion.X h F d.w t z s).2) _ _
  simpa [verticalSpeed,Frame.drift] using hd.hasFDerivAt.snd.hasDerivAt

theorem verticalSpeed_bound (t : Icc 0 S) {i : ℕ} (hi : i < ⌈d.E⌉₊)
    {z : Point} (hz : z ∈ layer F d.Q d.D d.E (i+1) t)
    {r : ℝ} (hr : r ∈ Icc 0 t.val) (hy : |d.Y t z r| ≤ 1/2) :
    |d.verticalSpeed t z r| ≤ d.b r + d.pathFlux t z r := by
  have hs : r ∈ Icc 0 S := ⟨hr.1,hr.2.trans t.property.2⟩
  have hb := d.frame_bound t hi hz hr
  have hm : Motion.X h F d.w t z r ∈ {v : Point | |v.2| ≤ 5/4} := hy.trans (by norm_num)
  rw [verticalSpeed,d.split _ hs _ hb,Prod.snd_add,pathFlux,g,indicator_of_mem hm]
  exact (abs_add_le _ _).trans (add_le_add (d.vertical r hs _ hb hy)
    (by rw [← Real.norm_eq_abs]; exact norm_snd_le _))

def escapedDensity (i : ℕ) (t : Icc 0 S) : Field :=
  {z : Point | d.threshold i t ≤ |z.2|}.indicator (d.mass t)

theorem mass_step (hf : d.Flux) {i : ℕ} (hi : i < ⌈d.E⌉₊) (t : Icc 0 S) :
    d.escaped (i+1) t ≤ ⌈d.E⌉₊ * (2 / d.γ * d.C) * d.H * ∫ r in (0:ℝ)..t.val, d.A i r := by
  have hm : MeasurableSet {z : Point | d.threshold (i+1) t ≤ |z.2|} :=
    measurableSet_le measurable_const continuous_snd.abs.measurable
  have hp : Integrable (d.escapedDensity (i+1) t) (terminalMeasure F d.w d.Q d.D d.E (i+1) t) :=
    (d.terminal_int (continuousOn_univ.mp (d.mass_cont.uncurry_left t.val t.property)) _ _).indicator hm
  have he : d.escaped (i+1) t =
      ∫ z, d.escapedDensity (i+1) t z ∂terminalMeasure F d.w d.Q d.D d.E (i+1) t := by
    rw [terminal_integral,escapedDensity,setIntegral_indicator hm]
    rfl
  have hc : Icc (0:ℝ) t.val ⊆ Icc 0 S := Icc_subset_Icc_right t.property.2
  rw [he]
  refine mass_transport (Y := d.Y t) (v := d.verticalSpeed t) t.property.1 hi
    d.gap d.gap_small hp (d.flux_int t _)
    (ContinuousOn.intervalIntegrable_of_Icc t.property.1 ((d.A_cont hi).mono hc))
    (d.flux_bound hf t hi) (fun r hr => d.b_nonneg r (hc hr)) (d.b_bound t)
    (d.b_int.mono_set (by rw [uIcc_of_le t.property.1,uIcc_of_le h.positive.le]; exact hc)) ?_
  filter_upwards [ae_terminal F d.w d.Q d.D d.E (i+1) t] with z hz
  refine ⟨?_,fun _ _ => d.g_nonneg _ _,?_⟩
  · by_cases hmem : d.threshold (i+1) t ≤ |z.2|
    · rw [escapedDensity,indicator_of_mem (show z ∈ {w : Point | d.threshold (i+1) t ≤ |w.2|}
        from hmem)]
      exact (d.p_unit _).2
    · simp [escapedDensity,hmem]
  intro hne
  have hmem : z ∈ {w : Point | d.threshold (i+1) t ≤ |w.2|} :=
    by_contra fun hnot => hne (indicator_of_notMem hnot _)
  rw [escapedDensity,indicator_of_mem hmem] at hne
  refine ⟨(d.path_cont t z).snd.mono hc,fun _ hr => d.verticalSpeed_deriv t z hr,
    ContinuousOn.intervalIntegrable_of_Icc t.property.1 ((d.verticalSpeed_cont t z).mono hc),
    fun _ hr => d.verticalSpeed_bound t hi hz hr,d.initial_tail t hi hz hne,?_⟩
  rw [Y,Motion.terminal h F d.geometry.width]
  change d.threshold (i+1) t ≤ |z.2| at hmem
  simpa only [threshold,Nat.cast_add,Nat.cast_one] using hmem

theorem y_final : d.y ⌈d.E⌉₊ = d.D := by
  rw [y,radius,mul_div_cancel₀ _ d.n_pos.ne']
  ring

/-- Both physical conclusions of ou:C3 follow from the split-field
estimate ou:L1. The last mass uses the strict escape threshold. -/
theorem comparison (hf : d.Flux) (t : Icc 0 S) :
    F.δ d.w t ^ 2 * (∫ z in box (aspect F d.Q t) d.D, d.error t z) ≤ Real.exp (-d.E) ∧
    d.ε * (F.δ d.w t ^ 2 *
      (∫ z in box (aspect F d.Q t) d.D ∩ {z : Point | 2*d.γ < |z.2|}, d.mass t z)) ≤
      Real.exp (-d.E) := by
  have hq : Real.exp 1 ≤ d.Q := Real.exp_one_lt_three.le.trans d.geometry.large
  have hc := comparison_on_bands (F := d.error) (P := d.mass)
    (E := d.stripError) (m := d.escaped) (x := d.x) (a := d.threshold) (y := d.y)
    hq d.time d.Cw_nonneg d.E_eq rfl d.H_nonneg d.H_bound
    (mul_nonneg (div_nonneg (by norm_num) d.gap.le) d.C_nonneg) d.coeff d.eps d.eps_small
    d.δ_cont (fun i _ => d.x_cont i) (fun i _ => d.threshold_cont i) d.xy_bound d.area
    (fun z => d.error_cont.uncurry_right z trivial) (fun z => d.mass_cont.uncurry_right z trivial)
    (fun r hr => (continuousOn_univ.mp (d.error_cont.uncurry_left r hr)).aestronglyMeasurable)
    (fun r hr => (continuousOn_univ.mp (d.mass_cont.uncurry_left r hr)).aestronglyMeasurable)
    d.error_unit (fun _ _ _ => d.p_unit _) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ hi r hr => d.strip_step hf hi ⟨r,hr⟩) (fun _ hi r hr => d.mass_step hf hi ⟨r,hr⟩)
    t.property (d.threshold_le le_rfl t)
  simp only [x,d.y_final] at hc
  exact hc

end Data

end Gsqg.Plane.Recovery.FlowRecurrence

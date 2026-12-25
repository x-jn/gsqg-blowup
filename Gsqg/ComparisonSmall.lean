module

public import Gsqg.ComparisonFlux

@[expose] public section

/-!
# From ou:C3 to the plateau in ou:end

These are the first two steps of Lemma 6.22. The two small masses from
the previous lemma control the velocity in the inner half-box. A backward
crossing argument then locates the initial label of each point of the
new plateau.
-/

noncomputable section
namespace Gsqg.ComparisonSmall

open MeasureTheory Filter Set Gsqg.MovingFrame Gsqg.FrameComparison
  Gsqg.CenterCell Gsqg.Recurrence Gsqg.FlowRecurrence Gsqg.ComparisonFlux
open scoped Real ContDiff Topology

local instance planeHaar : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  infer_instance

variable {S α : ℝ} {M : ℝ → Mat} {f : Field} {θ : Path} {u : Velocity}
  {F : Frame S M} {h : Solves α f S θ u}
  {d : Data h F} {k : Point → Point} {ν : ℝ → ℝ} {K : ℝ}

def coefficient (α K : ℝ) := K * (8 / (1 - α) + 1)

theorem local_convolution (s : Split d k ν K) {B : ℝ} (hB : 1 ≤ B)
    {z : Point} (hz : z ∈ box B (d.D/2)) (p : Field) (hpm : Measurable p)
    (hpb : ∀ y, ‖p y‖ ≤ 1) (hgap : d.D / (100*d.E) ≤ d.D/2) :
    ‖Kernel.convolve k p z‖ ≤ coefficient α K *
      (∫ y in box B d.D, ‖p y‖) ^ ((1-α)/2) := by
  let R := box B d.D
  have hm : MeasurableSet R := (compact_box _ _).measurableSet
  have hi : IntegrableOn p R :=
    (integrableOn_const (C := (1:ℝ)) (compact_box _ _).measure_lt_top.ne).mono'
      hpm.aestronglyMeasurable (ae_of_all _ hpb)
  have hbd : ∀ᵐ y, ‖R.indicator p y‖ ≤ 1 := by
    refine ae_of_all _ fun y => ?_
    by_cases hy : y ∈ R
    · rw [indicator_of_mem hy]; exact hpb _
    · simp [hy]
  have hh := (Kernel.convolution_bound s.pos s.lt s.measurable.aestronglyMeasurable
    s.K_nonneg (by
      filter_upwards [Measure.ae_ne _ 0] with y hy
      exact s.bound y hy) ((integrable_indicator_iff hm).mpr hi) zero_le_one hbd z).2
  have he : Kernel.convolve k p z = Kernel.convolve k (R.indicator p) z := by
    rw [Kernel.convolve_eq,Kernel.convolve_eq]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    exact truncate_kernel hB hz (by linarith only [hgap] : d.D/2 + d.D/(100*d.E) ≤ d.D)
      k s.support p y
  have hn : (fun y => ‖R.indicator p y‖) = R.indicator (fun y => ‖p y‖) := by
    ext y
    by_cases hy : y ∈ R <;> simp [hy]
  rw [he]
  rw [hn,integral_indicator hm,Real.one_rpow,one_mul] at hh
  exact hh

theorem depth (d : Data h F) : d.Q ^ 6 ≤ d.E := by
  rw [d.E_eq,← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [d.large]) (by
    norm_num
    linarith [d.Cw_nonneg])

theorem scale_gap (d : Data h F) : d.D / (100*d.E) ≤ d.D/2 :=
  div_le_div_of_nonneg_left d.geometry.size.le (by norm_num) (by linarith [d.geometry.depth])

theorem zero_tail_mask (d : Data h F) {t : Icc 0 S} {z : Point}
    (hz : z ∈ box (aspect F d.Q t) d.D) : z ∈ (N d)ᶜ ↔ 2*d.γ < |z.2| := by
  have hy := box_mono (zero_le_one.trans (d.geometry.lower t.property))
    (by linarith [d.geometry.size] : d.D ≤ 2*d.D) hz
  have hh := (box_sup_bound (d.geometry.lower t.property) (d.geometry.upper t.property) hy).trans
    (radius_fits d.geometry.size.le (by linarith [d.large]))
  have hx : |z.1| ≤ 2 * (d.D * d.Q ^ 1000) := by
    have h1 : |z.1| ≤ ‖z‖ := norm_fst_le z
    linarith only [h1,hh,norm_nonneg z]
  simp [N,hx]

theorem tail_meas (d : Data h F) (t : Icc 0 S) : Measurable (outside d t) := by
  have hm : MeasurableSet (N d) :=
    (measurableSet_le continuous_fst.abs.measurable measurable_const).inter
      (measurableSet_le continuous_snd.abs.measurable measurable_const)
  exact (continuousOn_univ.mp (d.mass_cont.uncurry_left t.val t.property)).measurable.indicator hm.compl

theorem tail_unit (d : Data h F) (t : Icc 0 S) (z : Point) : outside d t z ∈ Icc (0:ℝ) 1 := by
  by_cases hz : z ∈ (N d)ᶜ
  · rw [outside,indicator_of_mem hz]
    exact d.p_unit _
  · rw [outside,indicator_of_notMem hz]
    exact ⟨le_rfl,zero_le_one⟩

def tail (d : Data h F) (t : Icc 0 S) (z : Point) := d.ε * outside d t z

theorem tail_unit_scaled (d : Data h F) (t : Icc 0 S) (z : Point) : ‖tail d t z‖ ≤ 1 := by
  have hn : 1 ≤ (⌈d.E⌉₊:ℝ) := d.geometry.depth.trans (Nat.le_ceil _)
  have he := (le_mul_of_one_le_right d.eps hn).trans d.eps_small
  rw [tail,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg d.eps (tail_unit d t z).1)]
  exact (mul_le_of_le_one_left (tail_unit d t z).1 he).trans (tail_unit d t z).2

theorem masses (s : Split d k ν K) (t : Icc 0 S) :
    F.δ d.w t ^ 2 * (∫ y in box (aspect F d.Q t) d.D, ‖signed d t y‖) ≤ Real.exp (-d.E) ∧
    F.δ d.w t ^ 2 * (∫ y in box (aspect F d.Q t) d.D, ‖tail d t y‖) ≤ Real.exp (-d.E) := by
  obtain ⟨he,hp⟩ := s.comparison t
  constructor
  · simpa only [signed,Real.norm_eq_abs,Data.error] using he
  let m := {y : Point | 2*d.γ < |y.2|}
  have hm : MeasurableSet m := measurableSet_lt measurable_const continuous_snd.abs.measurable
  have heq : EqOn (fun y => ‖tail d t y‖) (fun y => d.ε * m.indicator (d.mass t) y)
      (box (aspect F d.Q t) d.D) := by
    intro y hy
    dsimp only [tail]
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg d.eps (tail_unit d t y).1)]
    have hi : y ∈ (N d)ᶜ ↔ y ∈ m := zero_tail_mask d (t := t) hy
    by_cases hx : y ∈ m
    · rw [outside,indicator_of_mem (hi.mpr hx),indicator_of_mem hx]
    · rw [outside,indicator_of_notMem (mt hi.mp hx),indicator_of_notMem hx]
  rw [setIntegral_congr_fun (compact_box _ _).measurableSet heq,
    integral_const_mul,setIntegral_indicator hm,mul_left_comm]
  exact hp

theorem velocity_small (s : Split d k ν K) {C : ℝ} (t : Icc 0 S)
    (hδ : Real.exp (-2*C*d.l) ≤ F.δ d.w t)
    (hc : 4 * coefficient α K ≤ d.Q)
    (hq : 12 ≤ (1-α) * d.Q ^ 2) (hl : 24*C*d.l ≤ d.E)
    {z : Point} (hz : z ∈ box (aspect F d.Q t) (d.D/2)) :
    ‖d.V t z‖ ≤ Real.exp (-(1-α)/3*d.E) := by
  have h₁ := local_convolution s (d.geometry.lower t.property) hz (signed d t)
    ((d.q_cont.comp (continuousOn_univ.mp (d.label_cont.uncurry_left t.val t.property))).sub
      (continuousOn_univ.mp (d.W_cont.uncurry_left t.val t.property))).measurable
    (fun y => by rw [Real.norm_eq_abs]; exact (d.error_unit t t.property y).2) (scale_gap d)
  have h₂ := local_convolution s (d.geometry.lower t.property) hz (tail d t)
    (measurable_const.mul (tail_meas d t)) (tail_unit_scaled d t) (scale_gap d)
  have he : Kernel.convolve k (tail d t) z = d.ε • Kernel.convolve k (outside d t) z := by
    unfold Kernel.convolve
    rw [← integral_smul]
    simp only [tail,mul_smul]
  have hm := masses s t
  have hν := s.amplitude t t.property
  have hsub := box_mono (zero_le_one.trans (d.geometry.lower t.property))
    (by linarith [d.geometry.size] : d.D/2 ≤ 2*d.D) hz
  rw [s.formula t t.property z hsub,mul_smul,← he]
  exact combined_error _ _ hδ hm.1 hm.2 (integral_nonneg fun _ => norm_nonneg _)
    (integral_nonneg fun _ => norm_nonneg _) s.lt.le h₁ h₂ hν.1 hν.2
    (by linarith [d.large]) hc d.H_bound (depth d) hq hl

theorem quarter_bound (d : Data h F) :
    κ d.Q d.D α < d.D / 4 := by
  have hq : 4 ≤ d.Q ^ 6 := by
    refine le_trans (by linarith [d.large] : 4 ≤ d.Q) ?_
    exact le_self_pow₀ (by linarith [d.large]) (by norm_num)
  have hn := (hq.trans (depth d)).trans (Nat.le_ceil d.E)
  have hb := d.geometry.gap.trans (div_le_div_of_nonneg_left d.geometry.size.le
    (by norm_num) hn)
  linarith only [hb,d.geometry.gap_pos]

/-- The same residual bound used for the comparison layers is sufficient
for trajectories starting in the smaller plateau. -/
theorem inner (d : Data h F) (hD : 1 ≤ d.D) (t : Icc 0 S)
    {z : Point} (hz : ‖z‖ ≤ 2*d.γ) {r : ℝ} (hr : r ∈ Icc 0 t.val) :
    X h F d.w t z r ∈ box (aspect F d.Q r) (d.D/2) := by
  have hs : Icc (0:ℝ) t.val ⊆ Icc 0 S := Icc_subset_Icc_right t.property.2
  have hm : z ∈ box (aspect F d.Q t) (d.D/4) := by
    have hq : ‖z‖ ≤ d.D/4 := by linarith [d.gap_small]
    exact ⟨(norm_fst_le z).trans (hq.trans
      (le_mul_of_one_le_right (by linarith) (d.geometry.lower t.property))),
      (norm_snd_le z).trans hq⟩
  have hv : ∀ a ∈ Icc 0 t.val, ∀ v ∈ box (aspect F d.Q a) (2*(d.D/4)),
      S * ‖F.residual d.w u a v‖ ≤ κ d.Q d.D α := by
    intro a ha v h
    exact d.geometry.residual a (hs ha) v
      (box_mono (zero_le_one.trans (d.geometry.lower (hs ha))) (by linarith) h)
  have hb := F.backward_box h d.geometry.width t.property d.geometry.time d.geometry.small.1
    (quarter_bound d) (aspect F d.Q) (fun _ ha => d.geometry.lower (hs ha))
    (fun a ha => d.geometry.margin a (hs ha))
    (fun a ha => ((aspect_solves F d.Q h.positive.le).2 a (hs ha)).mono hs)
    hv z hm ⟨r,hs hr⟩ hr.2
  exact box_mono (zero_le_one.trans (d.geometry.lower (hs hr)))
    (by linarith [quarter_bound d] : d.D/4 + κ d.Q d.D α ≤ d.D/2) hb.1

theorem central_bound (d : Data h F) {t : ℝ} (ht : t ∈ Icc 0 S)
    {z : Point} (hz : z ∈ box (aspect F d.Q t) (d.D/2)) :
    ‖z‖ ≤ d.D * d.Q ^ 1000 / 2 := by
  have hm := box_mono (zero_le_one.trans (d.geometry.lower ht))
    (by linarith [d.geometry.size] : d.D/2 ≤ 2*d.D) hz
  exact (box_sup_bound (d.geometry.lower ht) (d.geometry.upper ht) hm).trans
    (radius_fits d.geometry.size.le (by linarith [d.large]))

/-- A last crossing of the safe band would cost more vertical displacement
than is available on the suffix. The speed bound need not hold outside. -/
theorem no_crossing {Y v b : ℝ → ℝ} {T t γ η : ℝ} (ht : t ∈ Icc 0 T)
    (hc : ContinuousOn Y (Icc 0 t)) (hd : ∀ r ∈ Ioo 0 t, HasDerivAt Y (v r) r)
    (hi : IntervalIntegrable v volume 0 t)
    (hbi : IntervalIntegrable b volume 0 T) (hb : ∀ r ∈ Icc 0 T, 0 ≤ b r)
    (hsmall : (∫ r in (0:ℝ)..T, b r) ≤ γ/4) (hγ : γ ≤ 1/16)
    (hη : 0 ≤ η) (he : T * η ≤ γ/4) (hfinal : |Y t| ≤ 2*γ)
    (hbound : ∀ r ∈ Icc 0 t, |Y r| ≤ 1/2 → |v r| ≤ b r + η) :
    |Y 0| ≤ 1/2 := by
  by_contra! hfail
  have hrev : ContinuousOn (fun s => |Y (t-s)|) (Icc 0 t) := by
    refine hc.abs.comp (continuousOn_const.sub continuousOn_id) ?_
    intro s hs
    exact ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩
  obtain ⟨l,hl,hl',hsafe⟩ := first_hit (r := 1/2) ht.1 hrev
    (by simp only [sub_zero]; linarith) (by simpa using hfail.le)
  let a := t-l
  have ha : 0 ≤ a := sub_nonneg.mpr hl.2
  have hat : a ≤ t := sub_le_self t hl.1
  have hsub : uIcc a t ⊆ uIcc 0 t := by
    rw [uIcc_of_le hat,uIcc_of_le ht.1]
    exact Icc_subset_Icc_left ha
  have hseg := hi.mono_set hsub
  have hftc : (∫ r in a..t, v r) = Y t - Y a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hat
      (hc.mono (Icc_subset_Icc_left ha))
      (fun r hr => hd r ⟨ha.trans_lt hr.1,hr.2⟩) hseg
  have hbseg := hbi.mono_set (show uIcc a t ⊆ uIcc 0 T by
    rw [uIcc_of_le hat,uIcc_of_le (ht.1.trans ht.2)]
    exact Icc_subset_Icc ha ht.2)
  have hupper : (∫ r in a..t, b r) ≤ γ/4 :=
    (intervalIntegral.integral_mono_interval ha hat ht.2
      ((ae_restrict_iff' measurableSet_Ioc).mpr
        (ae_of_all _ (fun r hr => hb r (Ioc_subset_Icc_self hr)))) hbi).trans hsmall
  have hcost : |Y a| - |Y t| ≤ γ/4 + γ/4 := by
    calc
      _ ≤ |Y a - Y t| := abs_sub_abs_le_abs_sub _ _
      _ = |∫ r in a..t, v r| := by rw [hftc,abs_sub_comm]
      _ ≤ ∫ r in a..t, |v r| := intervalIntegral.abs_integral_le_integral_abs hat
      _ ≤ ∫ r in a..t, b r + η := by
        refine intervalIntegral.integral_mono_on hat hseg.abs
          (hbseg.add intervalIntegrable_const) ?_
        intro r hr
        have hs : t-r ∈ Icc 0 l := ⟨sub_nonneg.mpr hr.2,sub_le_comm.mp hr.1⟩
        exact hbound r ⟨ha.trans hr.1,hr.2⟩ (by simpa using hsafe (t-r) hs)
      _ = (∫ r in a..t, b r) + (t-a)*η := by
        rw [intervalIntegral.integral_add hbseg intervalIntegrable_const,
          intervalIntegral.integral_const,smul_eq_mul]
      _ ≤ _ := add_le_add hupper ((mul_le_mul_of_nonneg_right
        ((sub_le_self t ha).trans ht.2) hη).trans he)
  change |Y a| = 1/2 at hl'
  linarith only [hcost,hl',hfinal,hγ]

theorem vertical_control (s : Split d k ν K) {C : ℝ}
    (hδ : ∀ t ∈ Icc 0 S, Real.exp (-2*C*d.l) ≤ F.δ d.w t)
    (hc : 4 * coefficient α K ≤ d.Q)
    (hq : 12 ≤ (1-α) * d.Q ^ 2) (hl : 24*C*d.l ≤ d.E)
    (he : S * Real.exp (-(1-α)/3*d.E) ≤ d.γ/4)
    (hD : 1 ≤ d.D) (t : Icc 0 S) {z : Point} (hz : ‖z‖ ≤ 2*d.γ) :
    |(X h F d.w t z 0).2| ≤ 1/2 := by
  have hs : Icc (0:ℝ) t.val ⊆ Icc 0 S := Icc_subset_Icc_right t.property.2
  have hfinal : |d.Y t z t| ≤ 2*d.γ := by
    rw [Data.Y,terminal h F d.geometry.width]
    exact (norm_snd_le z).trans hz
  refine no_crossing (Y := d.Y t z) t.property ((d.path_cont t z).snd.mono hs)
    (fun _ hr => d.verticalSpeed_deriv t z hr)
    (ContinuousOn.intervalIntegrable_of_Icc t.property.1 ((d.verticalSpeed_cont t z).mono hs))
    d.b_int d.b_nonneg d.b_budget d.gap_small (Real.exp_pos _).le he hfinal ?_
  intro r hr hy
  have hi := inner d hD t hz hr
  have hb := central_bound d (hs hr) hi
  rw [Data.verticalSpeed,d.split r (hs hr) _ hb,Prod.snd_add]
  exact (abs_add_le _ _).trans (add_le_add (d.vertical r (hs hr) _ hb hy)
    ((norm_snd_le _).trans (velocity_small s ⟨r,hs hr⟩ (hδ r (hs hr)) hc hq hl hi)))

set_option maxRecDepth 8192 in
/-- The whole strip-coordinate ball is a plateau of the true passive
scalar. The support condition on the planar datum is used only inside
the central period cell. -/
theorem plateau (s : Split d k ν K) {C : ℝ}
    (hδ : ∀ t ∈ Icc 0 S, Real.exp (-2*C*d.l) ≤ F.δ d.w t)
    (hc : 4 * coefficient α K ≤ d.Q)
    (hq : 12 ≤ (1-α) * d.Q ^ 2) (hl : 24*C*d.l ≤ d.E)
    (he : S * Real.exp (-(1-α)/3*d.E) ≤ d.γ/4)
    (hD : 1 ≤ d.D)
    (hp : ∀ y : Point, |y.1| ≤ d.D * d.Q ^ 1000 / 2 * d.w → |y.2| ≤ 3/4*d.w → d.q₀ y = 1)
    (t : Icc 0 S) {z : Point} (hz : ‖z‖ ≤ 2*d.γ) : d.q (d.label t z) = 1 := by
  let y := X h F d.w t z 0
  have hw := d.geometry.width
  have hy : ‖y‖ ≤ d.D * d.Q ^ 1000 / 2 :=
    central_bound d (left_mem_Icc.mpr h.positive.le) (inner d hD t hz (left_mem_Icc.mpr t.property.1))
  have hv : |y.2| ≤ 1/2 := vertical_control s hδ hc hq hl he hD t hz
  have hcell : ‖d.w • y‖ < Real.pi := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hw]
    exact (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg y] : ‖y‖ ≤ d.D*d.Q^1000)
      hw.le).trans_lt d.cell
  rw [d.label_eq,← initial_foot h F hw,d.central _ hcell]
  refine hp (d.w • y) ?_ ?_
  · rw [Prod.smul_fst,smul_eq_mul,abs_mul,abs_of_pos hw,mul_comm]
    exact mul_le_mul_of_nonneg_right ((norm_fst_le _).trans hy) hw.le
  · rw [Prod.smul_snd,smul_eq_mul,abs_mul,abs_of_pos hw,mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) hw.le

theorem radius_transpose {e : Point} (he : dot e e = 1) (x : Point) :
    Kernel.radius (transpose e x) = Kernel.radius x := by
  rw [transpose_apply,Kernel.radius,Kernel.radius]
  congr 1
  change dot e x ^ 2 + dot (J e) x ^ 2 = _
  calc
    _ = dot e e * (x.1 ^ 2 + x.2 ^ 2) := by rw [J_apply]; unfold dot; ring
    _ = _ := by rw [he,one_mul]

/-- Physical version of the plateau. The hypothesis uses the Euclidean
radius, so the radius of the ball is unchanged by the rotation. -/
theorem physical_plateau (d : Data h F) (t : Icc 0 S)
    (hp : ∀ z : Point, ‖z‖ ≤ 2*d.γ → d.q (d.label t z) = 1)
    {x : Point} (hx : Kernel.radius x ≤ 2*d.γ*F.δ d.w t) :
    d.q (Transport.flow h t (FlowJacobian.start h) x) = 1 := by
  have hd := F.δ_pos d.geometry.width t.property
  have hz : ‖F.B d.w t x‖ ≤ 2*d.γ := by
    refine (Kernel.norm_le_radius _).trans ?_
    change Kernel.radius ((F.δ d.w t)⁻¹ • transpose (F.e t) x) ≤ _
    rw [Kernel.radius_smul (inv_pos.mpr hd),radius_transpose (F.unit _ t.property),
      inv_mul_le_iff₀ hd,mul_comm]
    exact hx
  have hh := hp _ hz
  rw [d.label_eq,F.A_B d.geometry.width t.property] at hh
  exact hh

end Gsqg.ComparisonSmall

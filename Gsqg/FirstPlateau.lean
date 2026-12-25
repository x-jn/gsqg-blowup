module

public import Gsqg.FirstAssignment
public import Gsqg.TerminalMatrix
public import Gsqg.HeatVelocity
public import Gsqg.PicardVelocity
public import Gsqg.OperatorBound
public import Gsqg.Rescale
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

@[expose] public section

/-!
# The first strip in the outer induction (ou:first)

The first source uses the physical, possibly rough, cutoff of the transported
tail. On each time interval of confinement its velocity is identified with
the Fourier velocity of the smooth uncut tail. A weighted maximum argument
then identifies the two solutions. A finite continuation argument advances
the confinement interval, uniformly over all lifted trajectories.
-/

noncomputable section
namespace Gsqg.FirstPlateau

open Set Filter Real MeasureTheory StripSpace StripSpace.Parameters StripSource
  StripMatrix Outer Synthesis
open scoped Topology ContDiff NNReal

variable {T S α γ R : ℝ} {b : Parameters}

private theorem positive_impossible {q w : Path} {u v : Point} {C L t : ℝ} {x : Point}
    (ht : t ∈ Icc 0 S) (ht0 : 0 < t) (hx : x ∈ cell)
    (hq : SmoothPeriodic (q t)) (hw : SmoothPeriodic (w t))
    (dq : HasDerivWithinAt (fun r => q r x) (-(fderiv ℝ (q t) x u)) (Icc 0 S) t)
    (dw : HasDerivWithinAt (fun r => w r x) (-(fderiv ℝ (w t) x v)) (Icc 0 S) t)
    (hL : min ‖fderiv ℝ (q t) x‖ ‖fderiv ℝ (w t) x‖ ≤ L)
    (hdiff : ∀ M, (∀ z ∈ cell, |q t z - w t z| ≤ M) → ‖u - v‖ ≤ C * M)
    (hp : 0 < q t x - w t x)
    (hm : ∀ r ∈ Icc 0 S, ∀ z ∈ cell,
      |q r z - w r z| * exp (-(L * C + 1) * r) ≤
      (q t x - w t x) * exp (-(L * C + 1) * t)) : False := by
  let B := L * C + 1
  let D := q t x - w t x
  let P := fderiv ℝ (q t) x
  have hM (z : Point) (hz : z ∈ cell) : |q t z - w t z| ≤ D :=
    le_of_mul_le_mul_right (hm t ht z hz) (exp_pos _)
  have hd := Uniqueness.spatial_match hq hw hM
  rw [← hd, min_self] at hL
  have hv := hdiff D hM
  have hstrict : P (v - u) < B * D := by
    calc
      _ ≤ ‖P (v - u)‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
      _ ≤ ‖P‖ * ‖v - u‖ := P.le_opNorm _
      _ ≤ L * (C * D) := by
        rw [norm_sub_rev]
        exact mul_le_mul hL hv (norm_nonneg _) ((norm_nonneg _).trans hL)
      _ < _ := by dsimp [B,D]; linarith
  have hD : HasDerivWithinAt (fun r => q r x - w r x) (P (v - u)) (Icc 0 S) t := by
    apply (dq.sub dw).congr_deriv
    rw [← hd, map_sub]
    dsimp [P]
    ring
  have he : HasDerivWithinAt (fun r => exp (-B * r)) (exp (-B * t) * -B) (Icc 0 S) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (-B)).exp.hasDerivWithinAt
  have hmax : IsMaxOn (fun r => (q r x - w r x) * exp (-B * r)) (Icc 0 S) t :=
    fun r hr => (mul_le_mul_of_nonneg_right (le_abs_self _) (exp_pos _).le).trans (hm r hr x hx)
  have hn := Uniqueness.time_deriv_nonneg ht ht0 hmax (hD.mul he)
  have hneg := mul_lt_mul_of_pos_right hstrict (exp_pos (-B * t))
  change 0 ≤ P (v - u) * exp (-B * t) + D * (exp (-B * t) * -B) at hn
  linarith

/-- Comparison with a common time-dependent drift. The second solution
only needs joint continuity, smooth slices and the pointwise time equation. -/
theorem equal_on_interval {q w : Path} {u : Velocity} {v : Icc 0 T → Point → Point}
    {C : ℝ} (hS : S ∈ Icc 0 T)
    (hq : UniformDecay.Regular T q)
    (hw : ∀ t ∈ Icc 0 T, SmoothPeriodic (w t))
    (hc : ContinuousOn (Function.uncurry w) (Icc 0 T ×ˢ univ))
    (hinit : q 0 = w 0)
    (dq : ∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun r => q r x)
      (-(fderiv ℝ (q t) x (u t x))) (Icc 0 T) t)
    (dw : ∀ t : Icc 0 T, ∀ x, HasDerivWithinAt (fun r => w r x)
      (-(fderiv ℝ (w t) x (v t x))) (Icc 0 T) t)
    (hdiff : ∀ t : Icc 0 T, (t : ℝ) ≤ S → ∀ M,
      (∀ z ∈ cell, |q t z - w t z| ≤ M) → ∀ x ∈ cell, ‖u t x - v t x‖ ≤ C * M)
    (t : ℝ) (ht : t ∈ Icc 0 S) : q t = w t := by
  have hs : Icc 0 S ⊆ Icc 0 T := Icc_subset_Icc_right hS.2
  have hsc : Icc 0 S ×ˢ cell ⊆ Icc 0 T ×ˢ univ := prod_mono hs (subset_univ _)
  obtain ⟨L,hL⟩ := (isCompact_Icc.prod Gradient.cell_compact).exists_bound_of_continuousOn
    ((Gradient.continuousOn_spatial _ hq.smooth).mono hsc)
  let B := L * C + 1
  let F := fun p : ℝ × Point => |q p.1 p.2 - w p.1 p.2| * exp (-B * p.1)
  have hF : ContinuousOn F (Icc 0 S ×ˢ cell) := by
    have he : Continuous (fun p : ℝ × Point => exp (-B * p.1)) :=
      continuous_exp.comp (continuous_const.mul continuous_fst)
    exact ((hq.smooth.continuousOn.sub hc).abs.mono hsc).mul he.continuousOn
  have hne : (Icc 0 S ×ˢ cell).Nonempty :=
    (nonempty_Icc.mpr hS.1).prod Gradient.cell_nonempty
  obtain ⟨⟨r,y⟩, ⟨hr, hy⟩, hm⟩ :=
    (isCompact_Icc.prod Gradient.cell_compact).exists_isMaxOn hne hF
  have htop : F (r,y) ≤ 0 := by
    by_contra! hgt
    have hr0 : 0 < r := by
      rcases (show 0 ≤ r from hr.1).eq_or_lt with heq | hlt
      · subst r
        simp [F,hinit] at hgt
      · exact hlt
    have hd : q r y - w r y ≠ 0 := by
      intro heq
      simp [F,heq] at hgt
    have hLy : ‖fderiv ℝ (q r) y‖ ≤ L := hL (r,y) ⟨hr,hy⟩
    have d₁ := (dq r (hs hr) y).mono hs
    have d₂ := (dw ⟨r,hs hr⟩ y).mono hs
    have hdv := hdiff ⟨r,hs hr⟩ hr.2
    rcases lt_or_gt_of_ne hd with hneg | hpos
    · apply positive_impossible (C := C) (q := w) (w := q) hr hr0 hy (hw r (hs hr))
        (hq.slice (hs hr)) d₂ d₁ ((min_le_right ..).trans hLy) _
        (sub_pos.mpr (sub_neg.mp hneg))
      · intro s hrs z hz
        have hzy : F (s,z) ≤ F (r,y) := hm ⟨hrs,hz⟩
        rw [abs_sub_comm]
        simpa only [F,B,abs_of_neg hneg,neg_sub] using hzy
      · intro M hM
        rw [norm_sub_rev]
        exact hdv M (fun z hz => by rw [abs_sub_comm]; exact hM z hz) y hy
    · apply positive_impossible (C := C) (q := q) (w := w) hr hr0 hy (hq.slice (hs hr))
        (hw r (hs hr)) d₁ d₂ ((min_le_left ..).trans hLy) (fun M hM => hdv M hM y hy) hpos
      intro s hrs z hz
      have hzy : F (s,z) ≤ F (r,y) := hm ⟨hrs,hz⟩
      simpa only [F,B,abs_of_pos hpos] using hzy
  funext z
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  apply Uniqueness.lift_bound (hq.slice (hs ht)).2 (hw t (hs ht)).2 _ z
  intro x hx
  have hfin : F (t,x) ≤ 0 := (hm (show (t,x) ∈ Icc 0 S ×ˢ cell from ⟨ht,hx⟩)).trans htop
  exact nonpos_of_mul_nonpos_left hfin (exp_pos _)

/-- Linearity at a real scalar is taken with the same zero-mode convention. -/
theorem velocity_smul (hα : α ≤ 2) {f : Field} (hf : SmoothPeriodic f) (a : ℝ) :
    velocity α (a • f) = a • velocity α f := by
  have hg : SmoothPeriodic (a • f) :=
    ⟨contDiff_const.smul hf.1,fun z k => by simp only [Pi.smul_apply,hf.2 z k]⟩
  exact FourierUnique.velocity_unique (velocity_smooth hα hg).continuous
    (continuous_const.smul (velocity_smooth hα hf).continuous) (velocity_periodic _ _)
    (fun z k => by simp only [Pi.smul_apply,velocity_periodic α f z k])
    (velocity_law hα hg) (Rescale.velocity_smul a (velocity_law hα hf))

variable (v : Family b T) (x : b.space)

theorem smooth_tail (hd : StripData.Conclusions b) (t : Icc 0 T) :
    SmoothPeriodic (v.tail 0 (x,t)) := by
  obtain ⟨q,hq,_,_,he⟩ := v.tail_passive hd x 0
  rw [← he t]
  exact hq.slice t.property

/-- The common velocity is the first active velocity plus the true advected tail. -/
theorem split_velocity (h1 : b.α < 1) (hd : StripData.Conclusions b) (t : Icc 0 T) :
    v.u x t = b.amplitude x 0 • velocity b.α (v.strip 0 (x,t)) +
      velocity b.α (v.tail 0 (x,t)) := by
  have hu := v.solves x
  have h2 : b.α ≤ 2 := by linarith
  have hf := Lifetime.slice hu t.property
  have hv : v.u x t = velocity b.α (v.θ x t) :=
    FourierUnique.velocity_unique (Uniqueness.velocity_continuous hu t.property)
      (velocity_smooth h2 hf).continuous (hu.velocityPeriodic _ t.property)
      (velocity_periodic _ _) (hu.law _ t.property) (velocity_law h2 hf)
  have he : v.θ x t - v.tail 0 (x,t) = b.amplitude x 0 • v.strip 0 (x,t) := by
    funext z
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    exact sub_eq_iff_eq_add.mpr (by simpa using v.split hd 0 (x,t) z)
  rw [hv,← sub_eq_iff_eq_add,← PicardVelocity.velocity_sub h2 hf (smooth_tail v x hd t),
      he,velocity_smul h2 (strip_smooth v 0 (x,t))]

/-- Work with trajectories lifted from the central cell. Only the vertical
coordinate is confined. Horizontal winding is unrestricted. -/
def Confined (S R : ℝ) : Prop :=
  ∀ X : ℝ → Point, Transport.Trajectory T (v.u x) X → X 0 ∈ cell →
    b.series (Ioi 0) x (X 0) ≠ 0 → ∀ t ∈ Icc 0 S, |(X t).2| ≤ R

theorem vertical_min {z : Point} (hz : z ∈ cell) (k : Mode) :
    |z.2| ≤ |(z - lattice k).2| := by
  change |z.2| ≤ |z.2 - 2 * π * k.2|
  by_cases hk : k.2 = 0
  · simp [hk]
  have h1 : 1 ≤ |(k.2 : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have h2 : 2 * π ≤ |2 * π * (k.2 : ℝ)| := by
    rw [abs_mul,abs_of_pos Real.two_pi_pos]
    exact le_mul_of_one_le_right Real.two_pi_pos.le h1
  have h3 : |z.2| ≤ π := abs_le.mpr ⟨hz.1.2,hz.2.2⟩
  have h4 := abs_sub_abs_le_abs_sub (2 * π * (k.2 : ℝ)) z.2
  rw [abs_sub_comm] at h4
  linarith

theorem tail_height (hs : Confined v x S R) (t : Icc 0 T) (ht : (t : ℝ) ≤ S)
    (z : Point) (hz : z ∈ cell) (hne : v.tail 0 (x,t) z ≠ 0) : |z.2| ≤ R := by
  have hu := v.solves x
  let X := Transport.tracePath hu t z
  obtain ⟨y,hy,k,hk⟩ := Quotient.exists_cell (X 0)
  let Y := fun r => X r - lattice k
  have h0 : Y 0 = y := by simp [Y,hk]
  have hY : Transport.Trajectory T (v.u x) Y := by
    intro r hr
    have hvel := hu.velocityPeriodic r hr (X r - lattice k) k
    rw [sub_add_cancel] at hvel
    rw [show v.u x r (Y r) = v.u x r (X r) from hvel.symm]
    exact (Transport.trace_solves hu t z r hr).sub_const _
  have hy0 : b.series (Ioi 0) x (Y 0) ≠ 0 := by
    change b.series (Ioi 0) x (X 0) ≠ 0 at hne
    rw [hk,b.periodic_series] at hne
    rwa [h0]
  have hr := hs Y hY (h0.symm ▸ hy) hy0 t ⟨t.property.1,ht⟩
  change |(Transport.tracePath hu t z t - lattice k).2| ≤ R at hr
  rw [Transport.trace_start] at hr
  exact (vertical_min hz k).trans hr

def external (γ : ℝ) (t : Icc 0 T) :=
  TorusKernel.velocity (HeatVelocity.kernel b.α) (v.firstSource γ (x,t))

theorem external_eq (hα : 0 < b.α) (h1 : b.α < 1) (hd : StripData.Conclusions b)
    (hR : 0 < γ * b.δ) (hs : Confined v x S (γ * b.δ))
    (t : Icc 0 T) (ht : (t : ℝ) ≤ S) :
    external v x γ t = velocity b.α (v.tail 0 (x,t)) := by
  rw [← HeatVelocity.velocity_eq_synthesis hα h1 (smooth_tail v x hd t)]
  funext z
  unfold external TorusKernel.velocity
  apply setIntegral_congr_fun Gradient.cell_compact.measurableSet
  intro y hy
  dsimp only
  by_cases hm : y ∈ firstRegion γ b.δ
  · rw [Family.firstSource,indicator_of_mem hm]
  · have he : v.tail 0 (x,t) y = 0 := by
      by_contra hne
      exact hm ⟨hy,(tail_height v x hs t ht y hy hne).trans (by linarith)⟩
    rw [Family.firstSource,indicator_of_notMem hm,he]

/-- The part of S₁(i),(ii) used here. The majorant g may be the actual
supremum. It must control every horizontal lift in the central band. -/
structure FirstSolution (γ : ℝ) (W : Path) : Prop where
  smooth : ∀ t ∈ Icc 0 T, SmoothPeriodic (W t)
  cont : ContinuousOn (Function.uncurry W) (Icc 0 T ×ˢ univ)
  plateau : ∀ t ∈ Icc 0 T, ∀ z : Point, |z.2| ≤ 3 / 4 * b.δ → W t z = 1
  equation : ∀ t : Icc 0 T, ∀ z, HasDerivWithinAt (fun r => W r z)
    (-(fderiv ℝ (W t) z (b.amplitude x 0 • velocity b.α (W t) z +
      external v x γ t z))) (Icc 0 T) t
  vertical : ∃ g : ℝ → ℝ, IntervalIntegrable g volume 0 T ∧
    (∀ t ∈ Icc 0 T, ∀ z : Point, |z.2| ≤ b.δ / 2 →
      |(b.amplitude x 0 • velocity b.α (W t) z).2| ≤ g t) ∧
    (∫ t in (0:ℝ)..T, g t) ≤ γ * b.δ / 8

/-- The smallness conditions used at the first scale. -/
structure Small (b : Parameters) (T γ : ℝ) : Prop where
  radius : 0 < γ * b.δ
  innerPlateau : 2 * (γ * b.δ) ≤ 3 / 4 * b.δ
  initial : 5 / 4 * exp (-√(b.L 0)) ≤ γ * b.δ / 4
  drift : T * (HeatBound.operatorConstant b.α * (2 * exp (-b.c * b.L 0))) ≤ γ * b.δ / 8

theorem Small.inner (s : Small b T γ) : γ * b.δ ≤ b.δ / 2 := by
  linarith [s.radius,s.innerPlateau]

variable {W : Path} (hα : 0 < b.α) (h1 : b.α < 1) (hd : StripData.Conclusions b)
  (hs : Small b T γ) (hw : FirstSolution v x γ W) (hinit : profile x 0 = W 0)

include hα h1 hd hs hw hinit in
theorem same_on_prefix (hS : S ∈ Icc 0 T) (hconf : Confined v x S (γ * b.δ))
    (t : Icc 0 T) (ht : (t : ℝ) ≤ S) : v.strip 0 (x,t) = W t := by
  obtain ⟨q,hq,hq₀,hq',he⟩ := v.passive x ((b.stripBounds x.property).regular 0)
  have heq (r : Icc 0 T) : q r = v.strip 0 (x,r) := he r
  rw [← heq t]
  let V := fun r : Icc 0 T => fun z =>
    b.amplitude x 0 • velocity b.α (W r) z + external v x γ r z
  apply equal_on_interval (v := V) (C := b.amplitude x 0 * HeatBound.operatorConstant b.α)
    hS hq hw.smooth hw.cont (hq₀.trans hinit) hq' hw.equation _ t ⟨t.property.1,ht⟩
  intro r hr M hM z hz
  have hf := hq.slice r.property
  have hg := hw.smooth _ r.property
  have h2 : b.α ≤ 2 := by linarith
  have hB := HeatBound.difference hα h1 hf hg
    (velocity_smooth h2 hf).continuous (velocity_smooth h2 hg).continuous
    (velocity_periodic _ _) (velocity_periodic _ _)
    (velocity_law h2 hf) (velocity_law h2 hg) M hM z hz
  dsimp only [V]
  rw [split_velocity v x h1 hd r,← heq r,Pi.add_apply,Pi.smul_apply,
      external_eq v x hα h1 hd hs.radius hconf r hr, add_sub_add_right_eq_sub,
      ← smul_sub, norm_smul,Real.norm_eq_abs,abs_of_pos (hd.amplitudes x 0),mul_assoc]
  exact mul_le_mul_of_nonneg_left hB (hd.amplitudes x 0).le

include hs in
theorem initial_height (hL : 1 < b.L 0)
    (hstep : ∀ n, b.L (n+1) = b.L n ^ (5 / 4 : ℝ))
    {z : Point} (hz : z ∈ cell) (hne : b.series (Ioi 0) x z ≠ 0) :
    |z.2| ≤ γ * b.δ / 4 := by
  by_contra! hgt
  apply hne
  rw [tail_series]
  refine (tsum_congr ?_).trans tsum_zero
  intro n
  rw [Nat.add_comm (0+1) n]
  have h0 : profile x (n+1) z = 0 := by
    by_contra hp
    have h := ((b.stripBounds x.property).support n z hz hp).2
    have hle : b.L 0 ≤ b.L n := by
      rw [Plateau.scale_formula hL hstep n]
      exact Real.self_le_rpow_of_one_le hL.le (one_le_pow₀ (by norm_num))
    have hlt := Real.exp_le_exp.mpr (neg_le_neg (sqrt_le_sqrt hle))
    linarith [hs.initial]
  rw [term,h0,mul_zero]

variable (hL : 1 < b.L 0) (hstep : ∀ n, b.L (n+1) = b.L n ^ (5 / 4 : ℝ))

include hα h1 hd hs hw hinit hL hstep in
theorem improve (hS : S ∈ Icc 0 T) (hconf : Confined v x S (γ * b.δ)) :
    Confined v x S (γ * b.δ / 2) := by
  intro X hX hcell hn t ht
  have h0 := initial_height x hs hL hstep hcell hn
  have hT := ht.2.trans hS.2
  obtain ⟨g,hi,hg,hgint⟩ := hw.vertical
  let C := HeatBound.operatorConstant b.α * (2 * exp (-b.c * b.L 0))
  have hδ : 0 ≤ b.δ / 2 := hs.radius.le.trans hs.inner
  have hC : 0 ≤ C :=
    mul_nonneg (HeatBound.operatorConstant_nonneg h1) (by positivity)
  have hiC : IntervalIntegrable (fun _ => C) volume 0 T := intervalIntegrable_const
  have hi' : IntervalIntegrable (fun r => g r + C) volume 0 T := hi.add hiC
  have hnon : 0 ≤ᵐ[volume.restrict (Ioc 0 T)] (fun r => g r + C) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hg0 := hg r (Ioc_subset_Icc_self hr) 0 (by simpa using hδ)
    exact add_nonneg ((abs_nonneg _).trans hg0) hC
  have hsum : (∫ r in (0:ℝ)..t, g r + C) ≤ γ * b.δ / 4 := by
    apply (intervalIntegral.integral_mono_interval le_rfl ht.1 hT hnon hi').trans
    rw [intervalIntegral.integral_add hi hiC,intervalIntegral.integral_const,smul_eq_mul,sub_zero]
    dsimp only [C]
    linarith [hs.drift]
  have hspeed (r : ℝ) (hr : r ∈ Ioo 0 t) : |(v.u x r (X r)).2| ≤ g r + C := by
    have hrT : r ∈ Icc 0 T := ⟨hr.1.le,hr.2.le.trans hT⟩
    have hrs := hr.2.le.trans ht.2
    let s : Icc 0 T := ⟨r,hrT⟩
    have hpos := (hconf X hX hcell hn r ⟨hr.1.le,hrs⟩).trans hs.inner
    have hvel : v.u x r = b.amplitude x 0 • velocity b.α (W r) +
        velocity b.α (v.tail 0 (x,s)) := by
      have he := split_velocity v x h1 hd s
      rwa [same_on_prefix v x hα h1 hd hs hw hinit hS hconf s hrs] at he
    rw [hvel, Pi.add_apply, Pi.smul_apply, Prod.snd_add]
    apply (abs_add_le _ _).trans
    refine add_le_add (hg r hrT (X r) hpos) ((norm_snd_le (velocity b.α (v.tail 0 (x,s)) (X r))).trans ?_)
    exact HeatBound.velocity_bound hα h1 (smooth_tail v x hd s)
      (fun y => by
        have hh := v.tail_range hd 0 (x,s) y
        exact (abs_of_nonneg hh.1).le.trans hh.2) _
  let Y := fun r => (X r).2
  have hder (r : ℝ) (hr : r ∈ Ioo 0 t) :
      HasDerivAt Y (v.u x r (X r)).2 r :=
    ((hX r ⟨hr.1.le,hr.2.le.trans hT⟩).hasDerivAt
      (Icc_mem_nhds hr.1 (hr.2.trans_le hT))).snd
  have hdist : ‖Y t - Y 0‖ ≤ ∫ r in (0:ℝ)..t, g r + C := by
    apply norm_sub_le_integral_of_norm_deriv_le_of_le ht.1
    · exact fun r hr => ((hX r ⟨hr.1,hr.2.trans hT⟩).continuousWithinAt.mono
        (Icc_subset_Icc_right hT)).snd
    · exact fun r hr => (hder r hr).differentiableAt.differentiableWithinAt
    · exact .of_forall fun r hr => by
        rw [(hder r hr).deriv,Real.norm_eq_abs]
        exact hspeed r hr
    · apply hi'.mono_set
      rw [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans hT)]
      exact Icc_subset_Icc_right hT
  have hbound : |(X t).2 - (X 0).2| ≤ γ * b.δ / 4 := hdist.trans hsum
  linarith [abs_sub_abs_le_abs_sub (X t).2 (X 0).2]

/-- A common time step can be used for every lifted path. In particular
closure of the nonzero set never costs any of the factor-two margin. -/
theorem continue_confinement (hR : 0 < R)
    (h0 : ∀ z ∈ cell, b.series (Ioi 0) x z ≠ 0 → |z.2| ≤ R / 4)
    (himp : ∀ s ∈ Icc 0 T, Confined v x s R → Confined v x s (R/2)) :
    Confined v x T (R/2) := by
  have hu := v.solves x
  obtain ⟨K,hK⟩ := Transport.compact_bound hu.velocitySmooth.continuousOn hu.velocityPeriodic
  let ε := R / 2 / (K + 1 : ℝ)
  have hε : 0 < ε := by unfold ε; positivity
  have hKε : (K : ℝ) * ε ≤ R / 2 := by
    have he : ε * (K + 1 : ℝ) = R / 2 := div_mul_cancel₀ _ (by positivity)
    linarith
  have hall (n : ℕ) : Confined v x (min T (n * ε)) (R/2) := by
    induction n with
    | zero =>
      intro X _ hz hn t ht
      have he : t = 0 := le_antisymm (by simpa using ht.2.trans (min_le_right _ _)) ht.1
      rw [he]
      linarith [h0 (X 0) hz hn]
    | succ n ih =>
      apply himp _ ⟨le_min hu.positive.le (by positivity),min_le_left _ _⟩
      intro X hX hz hn t ht
      let r := min t (n * ε)
      have hrt : r ≤ t := min_le_left _ _
      have htT : t ∈ Icc 0 T := ⟨ht.1,ht.2.trans (min_le_left _ _)⟩
      have hrT : r ∈ Icc 0 T := ⟨le_min ht.1 (by positivity),hrt.trans htT.2⟩
      have hr' := ih X hX hz hn r ⟨hrT.1,le_min hrT.2 (min_le_right _ _)⟩
      have htime : ‖t - r‖ ≤ ε := by
        rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hrt)]
        have he := ht.2.trans (min_le_right _ _)
        rw [Nat.cast_succ] at he
        apply sub_le_comm.mp
        exact le_min (by linarith) (by linarith)
      have hd := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := X) (f' := fun r => v.u x r (X r)) (C := K) hX
        (fun s hst => hK s hst (X s)) hrT htT
      have hdiff : |(X t).2 - (X r).2| ≤ R / 2 := (norm_snd_le (X t - X r)).trans
        (hd.trans ((mul_le_mul_of_nonneg_left htime K.coe_nonneg).trans hKε))
      linarith [abs_sub_abs_le_abs_sub (X t).2 (X r).2]
  obtain ⟨n,hn⟩ := exists_nat_gt (T / ε)
  simpa only [min_eq_left ((div_lt_iff₀ hε).mp hn).le] using hall n

include hα h1 hd hs hw hinit hL hstep in
theorem first_scalar :
    (∀ t : Icc 0 T, v.strip 0 (x,t) = W t) ∧ Confined v x T (γ * b.δ / 2) := by
  have hc := continue_confinement v x hs.radius
    (fun _ hz hn => initial_height x hs hL hstep hz hn)
    (fun _ hm => improve v x hα h1 hd hs hw hinit hL hstep hm)
  have hconf : Confined v x T (γ * b.δ) :=
    fun X hX hz hn t ht => (hc X hX hz hn t ht).trans (half_le_self hs.radius.le)
  exact ⟨fun t => same_on_prefix v x hα h1 hd hs hw hinit
    (right_mem_Icc.mpr (v.solves x).positive.le) hconf t t.property.2, hc⟩

variable (p : Prediction b T)
  (hr : ∀ t : Icc 0 T, p.radius.val (x,t) = γ * b.δ)
  (hp : ∀ i k (t : Icc 0 T), p.predicted x i k t =
    entry (b.amplitude x 0 • fderiv ℝ (velocity b.α (W t)) 0) i k)

include hs hw hr in
theorem double_plateau (he : ∀ t : Icc 0 T, v.strip 0 (x,t) = W t)
    (t : Icc 0 T) (z : Point) (hz : Transport.square z ≤ (2 * p.radius.val (x,t))^2) :
    v.strip 0 (x,t) z = 1 := by
  rw [he]
  apply hw.plateau _ t.property
  rw [hr] at hz
  apply le_trans _ hs.innerPlateau
  have hpos := hs.radius
  unfold Transport.square at hz
  nlinarith [sq_abs z.2, sq_nonneg z.1]

include h1 hw in
theorem centered_gradient (he : ∀ t : Icc 0 T, v.strip 0 (x,t) = W t)
    (t : Icc 0 T) :
    fderiv ℝ (velocity b.α (v.centeredSum 0 (x,t))) 0 =
      b.amplitude x 0 • fderiv ℝ (velocity b.α (W t)) 0 := by
  have h2 : b.α ≤ 2 := by linarith
  have hf := hw.smooth t t.property
  have hsub : SmoothPeriodic (fun z => W t z - 1) :=
    ⟨hf.1.sub contDiff_const,fun z k => by simp only [hf.2 z k]⟩
  have hsum : v.centeredSum 0 (x,t) = b.amplitude x 0 • (fun z => W t z - 1) := by
    funext z
    simp [Family.centeredSum,he t]
  rw [hsum,velocity_smul h2 hsub,Outer.velocity_sub_const h2 hf]
  exact (((velocity_smooth h2 hf).differentiable (by simp) 0).hasFDerivAt.const_smul
    (b.amplitude x 0)).fderiv

include hα h1 hd hs hw hinit hL hstep hr hp in
/-- S₁ and the first fixed-point identity imply the full base case.
Inactivity of the projection on the zero correction needs no rate estimate. -/
theorem first :
    (∀ t : Icc 0 T, v.strip 0 (x,t) = W t) ∧
    (∀ t : Icc 0 T, ∀ z, Transport.square z ≤ (2 * p.radius.val (x,t))^2 →
       v.strip 0 (x,t) z = 1) ∧
    raw v 0 p.radius hα h1 hd x = p.predicted x ∧
    p.projected v 0 hα h1 hd x = p.predicted x := by
  have he := (first_scalar v x hα h1 hd hs hw hinit hL hstep).1
  have hpl := double_plateau v x hs hw p hr he
  have heq : raw v 0 p.radius hα h1 hd x = p.predicted x := by
    funext i k
    apply ContinuousMap.ext
    intro t
    change entry (matrix v 0 p.radius (x,t)) i k = _
    have hz : ∀ z ∈ cell, Transport.square z < (p.radius.val (x,t))^2 →
        ∀ i ≤ 0, v.strip i (x,t) z = 1 := by
      intro z _ hsq i hi
      rw [Nat.eq_zero_of_le_zero hi]
      exact hpl t z (by nlinarith [sq_nonneg (p.radius.val (x,t))])
    rw [StripMatrix.matrix,truncated_eq v 0 p.radius (x,t) hz,centered_gradient v x h1 hw he,hp]
  refine ⟨he,hpl,heq,?_⟩
  rw [Prediction.projected,assigned,heq,sub_self,Projection.matrixRetract_eq,add_zero]
  · simp [Projection.traceFree]
  · intro i j t
    simp
  · intro i j
    exact LipschitzWith.lipschitzOnWith (lipschitzWith_iff_dist_le_mul.mpr fun y z => by simp; positivity)

include hα h1 hd hs hw hinit hL hstep hr hp in
/-- The tests used by the common outer induction. Here K is the S₁(iii)
bound for each entry restricted to the final interval. -/
theorem first_tests (K : ℝ≥0) (hK : K + K ≤ p.lip)
    (hlip : ∀ i k, LipschitzOnWith K (p.predicted x i k) (Ici p.start)) :
    p.Tests v 0 hα h1 hd x := by
  obtain ⟨_,hpl,heq,_⟩ := first v x hα h1 hd hs hw hinit hL hstep p hr hp
  refine ⟨?_,⟨K,K,hK,?_,hlip⟩,?_⟩
  · intro i k t
    simp [heq]
  · rw [heq]
    exact hlip
  · intro t z _ hsq i hi
    rw [Nat.eq_zero_of_le_zero hi]
    exact hpl t z (by nlinarith [sq_nonneg (p.radius.val (x,t))])

include hα h1 hd hs hw hinit hL hstep hr hp in
/-- The S₁(iii) entry bound K = C_A L₁⁻⁷⁸ on the final interval
fits twice in Λ₁ = L₁ for all sufficiently large initial scales. -/
theorem first_tests_of_rate (C : ℝ≥0) (hC : 2 * (C : ℝ) ≤ b.L 0)
    (hl : (p.lip : ℝ) = b.L 0)
    (hrate : ∀ i k, LipschitzOnWith (C / (b.L 0).toNNReal ^ 78)
      (p.predicted x i k) (Ici p.start)) :
    p.Tests v 0 hα h1 hd x := by
  apply first_tests v x hα h1 hd hs hw hinit hL hstep p hr hp _ _ hrate
  have hll : (0:ℝ) ≤ b.L 0 := zero_le_one.trans hL.le
  rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_div, NNReal.coe_pow,
    Real.coe_toNNReal _ hll, hl]
  have hdv := div_le_self C.coe_nonneg (one_le_pow₀ hL.le (n := 78))
  linarith

/-- Both confinement margins follow uniformly for any count bounded
by L^D and any terminal frequency bounded below by ℓ > 0. This uses
the actual polynomial lifespan L^40, with α, c and γ fixed. -/
theorem eventually_small {c ℓ : ℝ} (α D : ℝ) (hc : 0 < c) (hℓ : 0 < ℓ)
    (hγ : 0 < γ) (hγ' : γ ≤ 1/16) :
    ∀ᶠ L : ℝ in atTop, ∀ b : Parameters, b.α = α → b.c = c → b.L 0 = L →
      ℓ / L ^ D ≤ b.δ → Small b (L ^ (40 : ℕ)) γ := by
  have h₀ := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * D) 1
    one_pos).comp Real.tendsto_sqrt_atTop).const_mul (5 : ℝ)
  have h₁ := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (D + (40 : ℕ)) c hc).const_mul
    (16 * HeatBound.operatorConstant α)
  rw [mul_zero] at h₀ h₁
  have hpos := mul_pos hγ hℓ
  filter_upwards [eventually_gt_atTop (0:ℝ), h₀.eventually (gt_mem_nhds hpos),
    h₁.eventually (gt_mem_nhds hpos)] with L hL hA hB
  intro b ha hb he hδ
  have hD : 0 < L ^ D := Real.rpow_pos_of_pos hL D
  have hδp := (div_pos hℓ hD).trans_le hδ
  have hbound := mul_le_mul_of_nonneg_left ((div_le_iff₀ hD).mp hδ) hγ.le
  change 5 * (√L ^ (2 * D) * exp (-1 * √L)) < γ * ℓ at hA
  rw [Real.rpow_mul (sqrt_nonneg _),Real.rpow_two,Real.sq_sqrt hL.le,
    neg_one_mul] at hA
  change 16 * HeatBound.operatorConstant α *
    (L ^ (D + (40 : ℕ)) * exp (-c * L)) < γ * ℓ at hB
  rw [Real.rpow_add hL,Real.rpow_natCast] at hB
  refine ⟨mul_pos hγ hδp,?_,?_,?_⟩
  · nlinarith
  · rw [he]
    apply le_of_mul_le_mul_right _ hD
    linarith
  · rw [he,ha,hb]
    apply le_of_mul_le_mul_right _ hD
    linarith


open MovingFrame FirstStretch Stretch

/-- Direct interface to the first matrix assignment. Its four a.e.
derivative bounds are converted to the rates required by the induction. -/
theorem tests_first_assignment {τ c C f : ℝ}
    (v : Family b (time (b.L 0))) (x : b.space)
    (hα : 0 < b.α) (h1 : b.α < 1) (hd : StripData.Conclusions b)
    (hs : Small b (time (b.L 0)) γ) (hw : FirstSolution v x γ W)
    (hinit : profile x 0 = W 0)
    (hL : 1 < b.L 0) (hstep : ∀ n, b.L (n+1) = b.L n ^ (5 / 4 : ℝ))
    (hτ : 0 < τ) (hu : τ ≤ 1 / 2) (r : Radius b (time (b.L 0)))
    (hr : ∀ t, r.val (x,t) = γ * b.δ)
    (A : C(b.space × Icc 0 (time (b.L 0)), Mat)) (hA : ∀ z, traceless (A z))
    (hp : ∀ t : Icc 0 (time (b.L 0)), A (x,t) =
      b.amplitude x 0 • fderiv ℝ (velocity b.α (W t)) 0)
    (hC : 0 < C) (hCL : 2 * C ≤ b.L 0)
    (hb : Prediction.FirstEntries c C f τ (b.L 0)
      ((Prediction.first _ τ hτ hu r A hA).base x)) :
    (Prediction.first _ τ hτ hu r A hA).Tests v 0 hα h1 hd x := by
  let p := Prediction.first _ τ hτ hu r A hA
  have hL0 := zero_le_one.trans hL.le
  have hi (i k : Fin 2) (t : Icc 0 (time (b.L 0))) :
      p.predicted x i k t = entry (b.amplitude x 0 • fderiv ℝ (velocity b.α (W t)) 0) i k := by
    rw [← hp t]
    rfl
  apply first_tests_of_rate v x hα h1 hd hs hw hinit hL hstep p hr hi C.toNNReal
    (by rwa [Real.coe_toNNReal _ hC.le]) (Real.coe_toNNReal _ hL0)
  intro i k
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro s hst t htt
  have hst' : (s : ℝ) ∈ FirstStretch.terminal (b.L 0) τ := ⟨hst,s.property.2⟩
  have htt' : (t : ℝ) ∈ FirstStretch.terminal (b.L 0) τ := ⟨htt,t.property.2⟩
  have hB := (Prediction.first_data v hα h1 hd hτ hu r A hA hL0 x hb).diff hu hst' htt'
  rw [Prediction.first_base hτ hu r A hA x s,Prediction.first_base hτ hu r A hA x t] at hB
  rw [Real.dist_eq,Subtype.dist_eq,Real.dist_eq,NNReal.coe_div,NNReal.coe_pow,
    Real.coe_toNNReal _ hL0, Real.coe_toNNReal _ hC.le, div_eq_mul_inv, ← inv_pow]
  change |entry (A (x,s)) i k - entry (A (x,t)) i k| ≤
    C * freq (b.L 0) * |(s : ℝ) - t|
  fin_cases i <;> fin_cases k
  · simpa [entry,entries] using hB.a
  · simpa [entry,entries] using hB.b
  · simpa [entry,entries] using hB.c
  · simpa [entry,entries] using hB.d


/-- The support assertion also holds on the boundary of the period cell.
A nearby nonzero point may be represented in a different cell. -/
theorem tail_support (hs : Confined v x T R) (t : Icc 0 T)
    {z : Point} (hz : z ∈ cell) (hm : z ∈ tsupport (v.tail 0 (x,t))) :
    |z.2| ≤ R := by
  by_contra! hgt
  obtain ⟨w,hw,hnear⟩ := Metric.mem_closure_iff.mp hm _ (sub_pos.mpr hgt)
  obtain ⟨y,hy,k,rfl⟩ := Quotient.exists_cell w
  change v.tail 0 (x,t) (y + lattice k) ≠ 0 at hw
  rw [v.tail_periodic] at hw
  have hh := tail_height v x hs t t.property.2 y hy hw
  rw [dist_eq_norm] at hnear
  have hsnd : |z.2 - (y.2 + (lattice k).2)| < |z.2| - R :=
    (norm_snd_le (z - (y + lattice k))).trans_lt hnear
  have hmin := vertical_min hz k
  have htri := abs_sub_abs_le_abs_sub (z.2 - (lattice k).2) y.2
  rw [sub_sub,add_comm (lattice k).2 y.2] at htri
  change |z.2| ≤ |z.2 - (lattice k).2| at hmin
  linarith

/-- The scale threshold has the same quantifier order as outer_data.
No choice of profile, derivative bounds or period count enters it. -/
theorem eventually_base_small {c ℓ : ℝ} (α C D : ℝ) (hc : 0 < c) (hℓ : 0 < ℓ)
    (hγ : 0 < γ) (hγ' : γ ≤ 1/16) :
    ∀ᶠ L : ℝ in atTop, ∀ lam, ℓ ≤ lam → ∀ N : ℕ, L ≤ N → (N : ℝ) ≤ L ^ D →
      ∀ threshold R B,
      Small (StripData.baseParameters α c C L lam N threshold R B).enlarge (time L) γ := by
  filter_upwards [eventually_small α D hc hℓ hγ hγ',eventually_gt_atTop 0] with L hs hL
  intro lam hlam N hn hn' threshold R B
  exact hs _ rfl rfl rfl (div_le_div₀ (hℓ.trans_le hlam).le hlam (hL.trans_le hn) hn')

end Gsqg.FirstPlateau

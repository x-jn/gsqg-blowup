module

public import Gsqg.FrameComparison
public import Gsqg.StripSource
public import Gsqg.FirstStretch

@[expose] public section

/-!
# Trajectory bounds at variable scales for ou:traj and ou:spread

Unlike the nested layers in ou:C3, the radii in ou:spread range up to D*.
The terminal point may lie on the boundary of the support. We use a strict
central-cell bound before passing from nonzero values to this closed support.
-/

noncomputable section

namespace Gsqg.TrajectoryBox
open Set Filter MeasureTheory MovingFrame FrameComparison CenterCell StripSpace StripSpace.Parameters
open scoped Real Topology

variable {T Q H C L w α ξ : ℝ} {M : ℝ → Mat} {F : Frame T M} {u : Velocity}
  {f : Field} {θ : Path}

/-- The parameters here are Q, H, the split-field constant C, and L = D*.
Only the local Hölder bound from ou:split is needed for the residual. -/
structure Control (F : Frame T M) (u : Velocity) (w Q H C L α : ℝ) : Prop where
  time : 1 ≤ T
  large : 4 ≤ Q
  width : 0 < w
  exponent : 0 < α
  upperExponent : α ≤ 1
  length : 4 + 4 * T * Q ^ 3 ≤ Q ^ 4
  matrix : ContinuousOn M (Icc 0 T)
  rate : ∀ r ∈ Icc 0 T, 2 * chi (M r) (F.e r) ≤ Q ^ 3
  growth : ∀ r ∈ Icc 0 T, ∀ a ∈ Icc r T, F.g r ≤ 2 * F.g a
  margin : ∀ r ∈ Icc 0 T, 2 * |shear (M r) (F.e r)| + 1 ≤ Q ^ 3
  coeff : C ≤ Q ^ (2/9 : ℝ)
  height : 0 ≤ H
  heightMax : H ≤ Q ^ (25/9 : ℝ)
  split : ∀ r ∈ Icc 0 T, ∀ x : Point, ‖x‖ ≤ Q ^ 5 * L →
    ‖F.residual w u r x‖ ≤ 1 + C * H * ‖x‖ ^ (1 - α)

/-- The displacement scale κ(ξ) of ou:kappa. -/
def step (Q ξ α : ℝ) := Q ^ 8 * ξ ^ (1 - α)

theorem step_bounds (hQ : 4 ≤ Q) (ha : 0 < α) (ha' : α ≤ 1)
    (hmin : Q ^ (10 / α) ≤ ξ) :
    4 ≤ ξ ∧ 0 < step Q ξ α ∧ step Q ξ α ≤ ξ / Q^2 ∧ step Q ξ α < ξ := by
  have hQ' : 1 ≤ Q := by linarith
  have hQp : 0 < Q := by linarith
  have hξ : 4 ≤ ξ := hQ.trans ((Real.self_le_rpow_of_one_le hQ'
    (by rw [le_div_iff₀ ha]; linarith)).trans hmin)
  have hξp : 0 < ξ := by linarith
  have hp : Q ^ 10 ≤ ξ ^ α := by
    have h := Real.rpow_le_rpow (by positivity) hmin ha.le
    rw [← Real.rpow_mul hQp.le, div_mul_cancel₀ _ ha.ne'] at h
    norm_num at h
    exact h
  have hs : step Q ξ α ≤ ξ / Q^2 := by
    rw [le_div_iff₀ (by positivity : 0 < Q ^ 2)]
    calc
      _ = Q ^ 10 * ξ ^ (1-α) := by unfold step; ring
      _ ≤ ξ ^ α * ξ ^ (1-α) := by gcongr
      _ = ξ := by rw [← Real.rpow_add hξp, add_sub_cancel, Real.rpow_one]
  exact ⟨hξ, by unfold step; positivity, hs,
    hs.trans_lt (div_lt_self hξp (by nlinarith : 1 < Q^2))⟩

namespace Control
variable (G : Control F u w Q H C L α)
include G

theorem aspect_bounds {r : ℝ} (hr : r ∈ Icc 0 T) :
    1 ≤ aspect F Q r ∧ aspect F Q r ≤ Q ^ 4 :=
  ⟨Box.lower F.positive F.dg (aspect_solves F Q (hr.1.trans hr.2)) G.rate _ hr,
   (Box.upper (by linarith [G.large]) F.positive F.dg G.growth
     (aspect_solves F Q (hr.1.trans hr.2)) hr).trans G.length⟩

/-- The local residual estimate suffices on the doubled moving box. -/
theorem step_velocity (hmin : Q ^ (10/α) ≤ ξ) (hmax : ξ ≤ L)
    {r : ℝ} (hr : r ∈ Icc 0 T) :
    ∀ y ∈ box (aspect F Q r) (2*ξ), T * ‖F.residual w u r y‖ ≤ step Q ξ α := by
  have hξ := (step_bounds G.large G.exponent G.upperExponent hmin).1
  obtain ⟨hB,hB'⟩ := G.aspect_bounds hr
  have hv := residual_from_split (D := ξ / 2) G.large G.length (by linarith) (by linarith)
    G.exponent.le G.upperExponent G.coeff G.height G.heightMax hB hB' (G.split r hr)
  rwa [show 4 * (ξ / 2) = 2 * ξ by ring, κ, show 2 * (ξ / 2) = ξ by ring] at hv

/-- Lemma 6.18, with the actual trajectory of the given solution and the
choice κ = Q⁸ ξ^(1−α), simultaneously for all allowed radii. -/
theorem backward (h : Solves α f T θ u) (hmin : Q ^ (10/α) ≤ ξ) (hmax : ξ ≤ L)
    (t : Icc 0 T) {x : Point} (hx : x ∈ box (aspect F Q t) ξ)
    {r : ℝ} (hr : r ∈ Icc 0 t.val) :
    X h F w t x r ∈ box (aspect F Q r) (ξ + step Q ξ α) ∧
    |(X h F w t x r).2 - x.2| ≤ step Q ξ α := by
  have hs : Icc (0:ℝ) t.val ⊆ Icc 0 T := Icc_subset_Icc_right t.property.2
  obtain ⟨_,hp,_,hlt⟩ := step_bounds G.large G.exponent G.upperExponent hmin
  exact F.backward_box h G.width t.property G.time hp.le hlt (aspect F Q)
    (fun _ ha => (G.aspect_bounds (hs ha)).1) (fun a ha => G.margin a (hs ha))
    (fun a ha => ((aspect_solves F Q h.positive.le).2 a (hs ha)).mono hs)
    (fun _ ha => G.step_velocity hmin hmax (hs ha)) x hx ⟨r, hs hr⟩ hr.2

/-- The square of radius ρ lies in Ω_ρ. Its full backward path stays in
the square of radius 2Q⁴ρ used in the dyadic argument. -/
theorem norm_bound (h : Solves α f T θ u) (hmin : Q ^ (10/α) ≤ ξ) (hmax : ξ ≤ L)
    (t : Icc 0 T) {x : Point} (hx : ‖x‖ ≤ ξ) {r : ℝ} (hr : r ∈ Icc 0 t.val) :
    ‖X h F w t x r‖ ≤ 2 * Q ^ 4 * ξ := by
  have ha := step_bounds G.large G.exponent G.upperExponent hmin
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hx
  have hx' : x ∈ box (aspect F Q t) ξ :=
    ⟨hx.1.trans (le_mul_of_one_le_right (by linarith [ha.1])
      (G.aspect_bounds t.property).1), hx.2⟩
  obtain ⟨hb,hb'⟩ := G.aspect_bounds (show r ∈ Icc 0 T from ⟨hr.1, hr.2.trans t.property.2⟩)
  have hm : X h F w t x r ∈ box (aspect F Q r) (2 * ξ) :=
    box_mono (zero_le_one.trans hb) (by linarith [ha.2.2.2]) (G.backward h hmin hmax t hx' hr).1
  exact (box_sup_bound hb hb' hm).trans_eq (by ring)

/-- All time-dependent terms are continuous on the closed slab. -/
theorem continuous_residual (h : Solves α f T θ u) (t : Icc 0 T) (x : Point) :
    ContinuousOn (fun r => F.residual w u r (X h F w t x r)) (Icc 0 T) := by
  have hX : ContinuousOn (X h F w t x) (Icc 0 T) :=
    fun _ hr => (velocity h F G.width t x hr).continuousWithinAt
  have hA : ContinuousOn (F.A w) (Icc 0 T) :=
    fun _ hr => (F.A_deriv w hr).continuousWithinAt
  have hB : ContinuousOn (F.B w) (Icc 0 T) :=
    fun _ hr => (F.B_diff G.width hr).continuousWithinAt
  have hz := hA.clm_apply hX
  have hv := h.velocitySmooth.continuousOn.comp (continuousOn_id.prodMk hz)
    (fun _ hr => ⟨hr,trivial⟩)
  exact hB.clm_apply (hv.sub (G.matrix.clm_apply hz))

/-- Use the same numerical bounds to provide the geometry for ou:C3. -/
theorem geometry {D E : ℝ} (hD : 1 ≤ D) (hL : D ≤ L) (hE : 1 ≤ E)
    (hscale : E * Q^10 ≤ D^α) : Geometry F u w Q D E α :=
  ⟨G.time, by linarith [G.large], G.width, zero_lt_one.trans_le hD, hE, G.exponent.le,
    hscale, G.length, G.rate, G.growth, G.margin,
    fun r hr => residual_from_split G.large G.length hD hL G.exponent.le G.upperExponent
      G.coeff G.height G.heightMax (G.aspect_bounds hr).1 (G.aspect_bounds hr).2 (G.split r hr)⟩

end Control

variable {a : StripSpace.Parameters} {n : ℕ} {p : a.space} {v : StripSource.Family a T}

theorem support_foot (F : Frame T M) (v : StripSource.Family a T) (p : a.space)
    (t : Icc 0 T) {x : Point} (hx : x ∈ tsupport (v.strip (n+1) (p,t) ∘ F.A (a.width n) t))
    (hcell : ‖a.width n • X (v.solves p) F (a.width n) t x 0‖ < Real.pi) :
    |(X (v.solves p) F (a.width n) t x 0).2| ≤ 5/4 := by
  have hw : 0 < a.width n := Real.exp_pos _
  let z := fun y => X (v.solves p) F (a.width n) t y 0
  have hc : Continuous z := continuousOn_univ.mp
    (ContinuousOn.uncurry_right 0 (left_mem_Icc.mpr (v.solves p).positive.le)
      (continuous_X (v.solves p) F hw t))
  have hsmall : ∀ᶠ y in 𝓝 x, ‖a.width n • z y‖ < Real.pi :=
    ((hc.const_smul (a.width n)).norm.continuousAt).eventually (gt_mem_nhds hcell)
  refine le_of_tendsto_of_tendsto_of_frequently hc.snd.abs.continuousAt tendsto_const_nhds ?_
  refine ((mem_closure_iff_frequently.mp hx).and_eventually hsmall).mono ?_
  intro y hy
  have hy' : a.width n • z y ∈ cell := by
    have hnorm := hy.2.le
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hnorm
    rw [cell, Icc_prod_eq]
    exact ⟨abs_le.mp hnorm.1, abs_le.mp hnorm.2⟩
  have hn : profile p.val (n+1) (a.width n • z y) ≠ 0 := by
    unfold z
    rw [initial_foot (v.solves p) F hw]
    exact hy.1
  have hh := ((a.stripBounds p.property).support n _ hy' hn).2
  change |a.width n * (z y).2| ≤ 5/4 * a.width n at hh
  rw [abs_mul, abs_of_pos hw, mul_comm (a.width n)] at hh
  exact le_of_mul_le_mul_right hh hw

/-- Endpoint, initial support, vertical velocity and radius estimates for
the same path. These are the path inputs needed in Lemma 6.19. -/
theorem path (G : Control F (v.u p) (a.width n) Q H C L a.α)
    (hcell : a.width n * (2 * Q^4 * L) < Real.pi)
    {ρ : ℝ} (hmin : Q ^ (10 / a.α) ≤ ρ) (hmax : ρ ≤ L)
    (t : Icc 0 T) {x : Point}
    (hx : x ∈ tsupport (v.strip (n+1) (p,t) ∘ F.A (a.width n) t)) (hρ : ‖x‖ ≤ ρ) :
    let z := X (v.solves p) F (a.width n) t x
    let y := fun r => (z r).2
    let V := fun r => (F.residual (a.width n) (v.u p) r (z r)).2
    y t = x.2 ∧ |y 0| ≤ 5/4 ∧ ContinuousOn y (Icc 0 t.val) ∧
      (∀ r ∈ Ioo 0 t.val, HasDerivAt y (V r) r) ∧ IntervalIntegrable V volume 0 t.val ∧
      ∀ r ∈ Icc 0 t.val, ‖z r‖ ≤ 2*Q^4*ρ := by
  let z := X (v.solves p) F (a.width n) t x
  let V := fun r => (F.residual (a.width n) (v.u p) r (z r)).2
  have hs : Icc (0:ℝ) t.val ⊆ Icc 0 T := Icc_subset_Icc_right t.property.2
  have hb : ∀ r ∈ Icc (0:ℝ) t.val, ‖z r‖ ≤ 2*Q^4*ρ :=
    fun _ hr => G.norm_bound (v.solves p) hmin hmax t hρ hr
  have hd (r : ℝ) (hr : r ∈ Icc 0 t.val) :
      HasDerivWithinAt (fun s => (z s).2) (V r) (Icc 0 t.val) r := by
    have hv := velocity (v.solves p) F G.width t x (hs hr)
    simpa [Frame.drift,z,V] using (hv.hasFDerivWithinAt.snd.hasDerivWithinAt.mono hs)
  refine ⟨congrArg Prod.snd (terminal (v.solves p) F G.width t x),
    support_foot F v p t hx ?_, fun r hr => (hd r hr).continuousWithinAt,
    fun r hr => (hd r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2),
    ContinuousOn.intervalIntegrable_of_Icc t.property.1
      ((G.continuous_residual (v.solves p) t x).snd.mono hs), hb⟩
  rw [norm_smul, Real.norm_of_nonneg G.width.le]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    ((hb 0 (left_mem_Icc.mpr t.property.1)).trans
      (mul_le_mul_of_nonneg_left hmax (by positivity))) G.width.le) hcell

/-- The outer radius of the strip after the one indexed by n. -/
def outerRadius (b : ℝ) (n : ℕ) := Scales.D 10 b n

theorem outerRadius_eq (b : ℝ) (n : ℕ) :
    outerRadius b n = Real.exp (1/10 * √(Scales.L b n)) := by
  unfold outerRadius Scales.D
  rw [show (10:ℝ) / 100 = 1/10 by norm_num]

/-- The scale tests for ou:spread, ou:C3 and the invocation of ou:traj at
D/4 in ou:end hold simultaneously for all strips, with no data-dependent
choice of the first scale. -/
theorem uniform_scales (ha : 0 < α) (ha' : α ≤ 1) {CM : ℝ} (hCM : 0 ≤ CM) :
    ∀ᶠ b : ℝ in atTop, ∀ n : ℕ,
      let q := Scales.Q b (n+1)
      let D := Scales.D α b n
      let L := outerRadius b n
      q ^ (10/α) ≤ L ^ (3/4:ℝ) ∧
      Real.exp (-√(Scales.L b n)) * (2 * q^4 * L) < Real.pi ∧
      1 ≤ D ∧ 2 * D ≤ L ∧ 1 ≤ q ^ CM ∧ q ^ CM * q ^ 10 ≤ D ^ α ∧ q ^ (10/α) ≤ D/4 ∧
      8 * Real.exp (-√(Scales.L b n)) * (2 * q^4 * L) ≤ Real.pi := by
  filter_upwards [Scales.Q_le_D (by norm_num : (0:ℝ)<10) (by norm_num : (0:ℝ)<3/4) (10/α),
    Scales.Q_le_D (by norm_num : (0:ℝ)<10) (by norm_num : (0:ℝ)<1) 5,
    Scales.Q_le_D ha (by norm_num : (0:ℝ)<1) (10/α+1),
    Scales.transport_scales 8, Scales.spacing_scale ha CM, eventually_gt_atTop 1]
    with b hmin h4 hd hq hs hb n
  have hp := Scales.one_le_Q b (n+1)
  have h8 := (hq n).2.2.2.trans (Real.rpow_le_self_of_one_le hp (by norm_num))
  have hq' : 4 ≤ Scales.Q b (n+1) := by linarith
  have hD : Scales.Q b (n+1) ^ (10/α) ≤ Scales.D α b n / 4 := by
    specialize hd n
    rw [Real.rpow_add (Scales.Q_pos _ _), Real.rpow_one, Real.rpow_one] at hd
    exact (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
      ((mul_le_mul_of_nonneg_left hq' (by positivity)).trans hd)
  have hD' : 2 ≤ Scales.D α b n := by
    linarith [Real.one_le_rpow hp (by positivity : 0 ≤ 10/α)]
  have hcell : 8 * Real.exp (-√(Scales.L b n)) *
      (2 * Scales.Q b (n+1)^4 * outerRadius b n) ≤ Real.pi := by
    have hL : 8 * Scales.Q b (n+1) ^ 4 ≤ outerRadius b n := by
      specialize h4 n
      rw [show (5:ℝ) = ((5:ℕ):ℝ) by norm_num, Real.rpow_natCast, Real.rpow_one,
        pow_succ'] at h4
      exact (mul_le_mul_of_nonneg_right h8 (by positivity)).trans h4
    have hsmall : Real.exp (-√(Scales.L b n)) * outerRadius b n ^ 2 < 1 := by
      rw [outerRadius_eq, pow_two, ← Real.exp_add, ← Real.exp_add, Real.exp_lt_one_iff]
      linarith [Real.sqrt_pos.mpr (Scales.L_pos (by linarith : 0 < b) n)]
    have hpos : 0 < outerRadius b n := Real.exp_pos _
    calc
      _ = Real.exp (-√(Scales.L b n)) *
          (2 * (8 * Scales.Q b (n+1)^4) * outerRadius b n) := by ring
      _ ≤ Real.exp (-√(Scales.L b n)) * (2 * outerRadius b n * outerRadius b n) := by gcongr
      _ = 2 * (Real.exp (-√(Scales.L b n)) * outerRadius b n ^ 2) := by ring
      _ ≤ 2 := by linarith
      _ ≤ Real.pi := Real.two_le_pi
  refine ⟨hmin n, by linarith only [hcell,Real.pi_pos], by linarith, ?_,
    Real.one_le_rpow hp hCM, hs n, hD, hcell⟩
  · calc
      _ ≤ Scales.D α b n ^ 2 := by nlinarith
      _ ≤ outerRadius b n := by
        rw [outerRadius_eq, Scales.D, pow_two, ← Real.exp_add, Real.exp_le_exp]
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

/-- The bounds on the previous matrix and its growth ratio, together with
the residual estimate of ou:split, imply the full trajectory control.
The threshold for b is independent of the index, frame and solution. -/
theorem control_of_M1 {CH : ℝ} (hCH : 0 ≤ CH) (ha : 0 < α) (ha' : α ≤ 1) (C : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ n : ℕ, ∀ {M : ℝ → Mat} (F : Frame (b ^ 40) M) (u : Velocity) (w : ℝ),
      0 < w → ContinuousOn M (Icc 0 (b^40)) →
      (∀ r ∈ Icc 0 (b^40), ‖M r‖ ≤ CH * Scales.H b n) →
      (∀ r ∈ Icc 0 (b^40), ∀ a ∈ Icc r (b^40), F.g r ≤ Scales.p b n * F.g a) →
      (∀ r ∈ Icc 0 (b^40), ∀ x : Point, ‖x‖ ≤ (Scales.Q b (n+1))^5 * outerRadius b n →
        ‖F.residual w u r x‖ ≤ 1+C * Scales.H b (n+1) * ‖x‖^(1-α)) →
      Control F u w (Scales.Q b (n+1)) (Scales.H b (n+1)) C (outerRadius b n) α := by
  filter_upwards [Scales.transport_scales C, Scales.transport_scales (max 4 (1 + 4*(2*CH))),
    Box.sizes (2*CH), Real.tendsto_log_atTop.eventually_ge_atTop 8, eventually_ge_atTop 1]
    with b hc hbig hsize hb hb1 n M F u w hw hM hnorm hg hsplit
  have hbpos : 0 < b := zero_lt_one.trans_le hb1
  have hp := Scales.one_le_Q b (n+1)
  obtain ⟨h4, hlarge⟩ := max_le_iff.mp
    ((hbig n).2.2.2.trans (Real.rpow_le_self_of_one_le hp (by norm_num)))
  refine ⟨one_le_pow₀ hb1, h4, hw, ha, ha', (hsize n).2, hM, ?_, ?_, ?_, (hc n).2.2.2,
    (Scales.H_pos _ _).le, Scales.H_bound hbpos _, hsplit⟩
  · intro r hr
    have he := FirstStretch.unit_norm (F.unit _ hr)
    have hrate : chi (M r) (F.e r) ≤ 2 * ‖M r‖ := by
      refine (le_abs_self _).trans ((FirstStretch.dot_matrix (M r) (F.e r) (F.e r)).trans ?_)
      exact (mul_le_of_le_one_right (by positivity) he).trans
        (mul_le_of_le_one_right (by positivity) he)
    linarith only [hnorm r hr, (hsize n).1, hrate]
  · intro r hr a ha
    exact (hg r hr a ha).trans (mul_le_mul_of_nonneg_right (Scales.p_bound hb hbpos n)
      (F.positive a ⟨hr.1.trans ha.1, ha.2⟩).le)
  · intro r hr
    apply CenterCell.shear_margin hp (by positivity : 0 ≤ 2*CH) hlarge (Scales.Hp_bound hbpos n)
    linarith only [hnorm r hr, Stretch.shear_opNorm (M r) (F.unit _ hr)]

/-- The transported strip is constant along the full moving-frame path,
including both endpoints of the closed time slab. -/
theorem strip_along (F : Frame T M) (v : StripSource.Family a T) (p : a.space)
    (n : ℕ) (t r : Icc 0 T) (x : Point) :
    v.strip (n+1) (p,r) (F.A (a.width n) r (X (v.solves p) F (a.width n) t x r)) =
      v.strip (n+1) (p,t) (F.A (a.width n) t x) := by
  rw [X, F.A_B (show 0 < a.width n from Real.exp_pos _) r.property]
  exact congrArg (profile p.val (n+1)) (Transport.flow_trans (v.solves p) t r
    ⟨0,left_mem_Icc.mpr (v.solves p).positive.le⟩ _)

/-- Continuity carries the preceding identity to the boundary of the
support. In particular the backward path in ou:spread stays in the
support at each intermediate time, even when its value is zero. -/
theorem support_transport (F : Frame T M) (v : StripSource.Family a T) (p : a.space)
    (n : ℕ) (t r : Icc 0 T) :
    MapsTo (fun x => X (v.solves p) F (a.width n) t x r)
      (tsupport (v.strip (n+1) (p,t) ∘ F.A (a.width n) t))
      (tsupport (v.strip (n+1) (p,r) ∘ F.A (a.width n) r)) := by
  have hc : Continuous (fun x => X (v.solves p) F (a.width n) t x r) := continuousOn_univ.mp
    (ContinuousOn.uncurry_right r.val r.property
      (continuous_X (v.solves p) F (show 0 < a.width n from Real.exp_pos _) t))
  refine Set.MapsTo.closure ?_ hc
  intro x hx
  exact ne_of_eq_of_ne (strip_along F v p n t r x) hx

/-- The support supremum in ou:spread always ranges over a nonempty set. -/
theorem support_zero (F : Frame T M) (v : StripSource.Family a T) (p : a.space)
    (ha : a.α ≤ 1) (n : ℕ) (t : Icc 0 T) :
    0 ∈ tsupport (v.strip (n+1) (p,t) ∘ F.A (a.width n) t) := by
  apply subset_closure
  change v.strip (n+1) (p,t) (F.A (a.width n) t 0) ≠ 0
  rw [map_zero]
  have hb : v.back (p,t) 0 = 0 :=
    Reflection.origin_fixed ha (v.solves p) (a.even_series univ p) t _
  rw [StripSource.Family.strip, hb]
  exact ne_of_eq_of_ne ((a.stripBounds p.property).later n 0
    (by simp only [Prod.fst_zero, abs_zero]; unfold Plateau.horizontal; positivity)
    (by simp only [Prod.snd_zero, abs_zero]; positivity)) one_ne_zero

end Gsqg.TrajectoryBox

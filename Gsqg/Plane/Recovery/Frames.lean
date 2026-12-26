module

public import Gsqg.Plane.Core.Motion
public import Gsqg.TrajectoryBox

/-! # Moving rectangles and changes of variables for the planar flow

The strip argument uses the physical transport map between two prescribed times.
The only input from the equation here is a bound on the residual velocity.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped ContDiff Topology Real ENNReal
namespace Gsqg.Plane.Recovery
open MovingFrame FrameComparison CenterCell

structure Motion (α S : ℝ) (u : Velocity) where
  Φ : Velocity
  Ψ : Velocity
  valid : Core.Motion S u Φ Ψ

namespace Motion
variable {S α w t Q D E : ℝ} {M : ℝ → Mat} {u : Velocity} {F : Frame S M}

theorem positive (h : Motion α S u) : 0 < S := h.valid.positive
theorem velocitySmooth (h : Motion α S u) :
    ContDiffOn ℝ ∞ u.uncurry (Local.Slab S) := h.valid.smooth

def start (h : Motion α S u) : Icc 0 S := ⟨0, left_mem_Icc.mpr h.positive.le⟩
abbrev back (h : Motion α S u) := h.Ψ
theorem back_smooth (h : Motion α S u) :
    ContDiffOn ℝ ∞ h.back.uncurry (Local.Slab S) := h.valid.backward

theorem slice {v : Velocity} (hv : ContDiffOn ℝ ∞ v.uncurry (Local.Slab S)) (a : Icc 0 S) :
    Continuous (v a) :=
  continuousOn_univ.mp (hv.continuousOn.uncurry_left a.val a.property)

def equiv (h : Motion α S u) (a : Icc 0 S) : Point ≃ᵐ Point where
  toFun := h.Φ a
  invFun := h.Ψ a
  left_inv := h.valid.left a a.property
  right_inv := h.valid.right a a.property
  measurable_toFun := (slice h.valid.forward a).measurable
  measurable_invFun := (slice h.valid.backward a).measurable

def flow (h : Motion α S u) (a b : Icc 0 S) : Point ≃ᵐ Point :=
  (h.equiv a).symm.trans (h.equiv b)

theorem preserving (h : Motion α S u) (a b : Icc 0 S) : MeasurePreserving (h.flow a b) := by
  have ha : MeasurePreserving (h.equiv a) := h.valid.preserving a a.property
  have hb : MeasurePreserving (h.equiv b) := h.valid.preserving b b.property
  exact (ha.symm _).trans hb

theorem back_eq (h : Motion α S u) (ht : t ∈ Icc 0 S) :
    h.back t = h.flow ⟨t,ht⟩ h.start := by
  funext z
  change h.Ψ t z = h.Φ 0 (h.Ψ t z)
  rw [h.valid.initial]
  rfl

def tracePath (h : Motion α S u) (a : Icc 0 S) (z : Point) (r : ℝ) : Point :=
  h.Φ r (h.Ψ a z)

theorem trace_solves (h : Motion α S u) (a : Icc 0 S) (z : Point) :
    Transport.Trajectory S u (h.tracePath a z) :=
  h.valid.trajectory _

theorem trace_start (h : Motion α S u) (a : Icc 0 S) (z : Point) :
    h.tracePath a z a = z :=
  h.valid.right a a.property z

theorem trace_continuous (h : Motion α S u) (a : Icc 0 S) :
    ContinuousOn (fun p : ℝ × Point => h.tracePath a p.2 p.1) (Local.Slab S) := by
  have hg : Continuous fun p : ℝ × Point => (p.1,h.Ψ a p.2) :=
    continuous_fst.prodMk ((slice h.valid.backward a).comp continuous_snd)
  exact h.valid.forward.continuousOn.comp (s := Local.Slab S) hg.continuousOn
    (fun _ hz => ⟨hz.1,trivial⟩)


/-- In the physical plane the flow goes through the terminal point
A(t)ζ. Its pullback stays in the enlarged time-dependent rectangle. -/
theorem backward_box (h : Motion α S u) (F : Frame S M) (hw : 0 < w) (ht : t ∈ Icc 0 S)
    {ξ κ Q : ℝ} (hS : 1 ≤ S) (hκ : 0 ≤ κ) (hκξ : κ < ξ)
    (R : ℝ → ℝ) (hR : ∀ r ∈ Icc 0 t, 1 ≤ R r)
    (hb : ∀ r ∈ Icc 0 t, 2 * |shear (M r) (F.e r)| + 1 ≤ Q ^ 3)
    (dR : ∀ r ∈ Icc 0 t, HasDerivWithinAt R
      (2 * chi (M r) (F.e r) * R r - Q ^ 3) (Icc 0 t) r)
    (hV : ∀ r ∈ Icc 0 t, ∀ x ∈ box (R r) (2 * ξ),
      S * ‖F.residual w u r x‖ ≤ κ)
    (x : Point) (hx : x ∈ box (R t) ξ) (a : Icc 0 S) (ha : a.val ≤ t) :
    F.B w a (flow h ⟨t,ht⟩ a (F.A w t x)) ∈ box (R a) (ξ + κ) ∧
    |(F.B w a (flow h ⟨t,ht⟩ a (F.A w t x))).2 - x.2| ≤ κ := by
  let z := tracePath h ⟨t,ht⟩ (F.A w t x)
  have hz : Transport.Trajectory S u z := trace_solves h _ _
  let y := fun r => F.B w r (z r)
  let V := fun r => F.residual w u r (y r)
  have sub : Icc 0 t ⊆ Icc 0 S := Icc_subset_Icc_right ht.2
  have dy (r : ℝ) (hr : r ∈ Icc 0 t) :
      HasDerivWithinAt y (F.drift r (y r) + V r) (Icc 0 t) r :=
    (F.trajectory h.positive hw hz (sub hr)).mono sub
  have hy : y t = x := by
    have he : z t = F.A w t x := trace_start h ⟨t,ht⟩ _
    rw [show y t = F.B w t (z t) from rfl,he,F.B_A hw ht]
  have h₁ (r : ℝ) (hr : r ∈ Icc 0 t) : HasDerivWithinAt (fun s => (y s).1)
      (2 * chi (M r) (F.e r) * (y r).1 + shear (M r) (F.e r) * (y r).2 + (V r).1)
      (Icc 0 t) r := by
    simpa [Frame.drift] using (dy r hr).hasFDerivWithinAt.fst.hasDerivWithinAt
  have h₂ (r : ℝ) (hr : r ∈ Icc 0 t) :
      HasDerivWithinAt (fun s => (y s).2) (V r).2 (Icc 0 t) r := by
    simpa [Frame.drift] using (dy r hr).hasFDerivWithinAt.snd.hasDerivWithinAt
  have hvel (r : ℝ) (hr : r ∈ Icc 0 t) (hmem : y r ∈ box (R r) (2 * ξ)) :
      S * |(V r).1| ≤ κ ∧ S * |(V r).2| ≤ κ := by
    have he : S * ‖V r‖ ≤ κ := hV r hr (y r) hmem
    rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
    exact ⟨(mul_le_mul_of_nonneg_left (norm_fst_le _) h.positive.le).trans he,
      (mul_le_mul_of_nonneg_left (norm_snd_le _) h.positive.le).trans he⟩
  have he : y a ∈ box (R a) (ξ + κ) ∧ |(y a).2 - (y t).2| ≤ κ :=
    CenterCell.trajectory ht.2 hS hκ hκξ (fun r => (y r).1) (fun r => (y r).2)
      R (fun r => chi (M r) (F.e r)) (fun r => shear (M r) (F.e r))
      (fun r => (V r).1) (fun r => (V r).2)
      hR hb dR h₁ h₂ hvel (show y t ∈ box (R t) ξ by rwa [hy]) a ⟨a.property.1,ha⟩
  rw [hy] at he
  exact he

/-- Strip coordinates at r of a particle ending at x in the t-frame. -/
def X (h : Motion α S u) (F : Frame S M) (w : ℝ) (t : Icc 0 S)
    (x : Point) (r : ℝ) := F.B w r (tracePath h t (F.A w t x) r)

theorem terminal (h : Motion α S u) (F : Frame S M) (hw : 0 < w)
    (t : Icc 0 S) (x : Point) : X h F w t x t = x := by
  rw [X,trace_start,F.B_A hw t.property]

theorem velocity (h : Motion α S u) (F : Frame S M) (hw : 0 < w)
    (t : Icc 0 S) (x : Point) {r : ℝ} (hr : r ∈ Icc 0 S) :
    HasDerivWithinAt (X h F w t x)
      (F.drift r (X h F w t x r) + F.residual w u r (X h F w t x r)) (Icc 0 S) r :=
  F.trajectory h.positive hw (trace_solves h t _) hr

theorem continuous_X (h : Motion α S u) (F : Frame S M) (hw : 0 < w)
    (t : Icc 0 S) :
    ContinuousOn (Function.uncurry (X h F w t)) ((univ : Set Point) ×ˢ Icc 0 S) := by
  have hB : ContinuousOn (F.B w) (Icc 0 S) := fun _ hr => (F.B_diff hw hr).continuousWithinAt
  have ha : Continuous (fun p : Point × ℝ => (p.2,F.A w t p.1)) :=
    continuous_snd.prodMk ((F.A w t).continuous.comp continuous_fst)
  have hb : MapsTo Prod.snd ((univ : Set Point) ×ˢ Icc 0 S) (Icc 0 S) := fun _ h => h.2
  exact (hB.comp continuous_snd.continuousOn hb).clm_apply
    ((trace_continuous h t).comp ha.continuousOn
      (fun _ h => ⟨h.2,trivial⟩))

/-- Actual initial foot of the lifted trajectory. -/
theorem initial_foot (h : Motion α S u) (F : Frame S M) (hw : 0 < w)
    (t : Icc 0 S) (x : Point) :
    w • X h F w t x 0 = flow h t (start h) (F.A w t x) := by
  rw [← F.A_zero]
  exact F.A_B hw (start h).property _

/-- The ou:traj barrier applied to the actual strip trajectories, including
its vertical estimate. -/
theorem backward (h : Motion α S u) (G : Geometry F u w Q D E α) (t : Icc 0 S) {i : ℕ} (hi : i < ⌈E⌉₊)
    {x : Point} (hx : x ∈ layer F Q D E (i+1) t) {r : ℝ} (hr : r ∈ Icc 0 t.val) :
    X h F w t x r ∈ larger F Q D E α (i+1) r ∧
    |(X h F w t x r).2 - x.2| ≤ κ Q D α := by
  have hs : Icc (0:ℝ) t.val ⊆ Icc 0 S := Icc_subset_Icc_right t.property.2
  have hb := radius_bounds G.size (Nat.pos_of_ne_zero (by omega : ⌈E⌉₊ ≠ 0))
    (show i+1 ≤ ⌈E⌉₊ from hi)
  refine backward_box h F G.width t.property G.time G.small.1 (G.small.2.trans_le hb.1)
    (aspect F Q) (fun _ ha => G.lower (hs ha)) (fun a ha => G.margin a (hs ha))
    (fun a ha => ((aspect_solves F Q h.positive.le).2 a (hs ha)).mono hs)
    ?_ x hx ⟨r,hs hr⟩ hr.2
  intro a ha z hz
  exact G.residual a (hs ha) z (box_mono (zero_le_one.trans (G.lower (hs ha)))
    (by linarith only [hb.2]) hz)

/-- The kernel centered on an inverse trajectory only sees the previous
layer, within the central half-radius. -/
theorem neighborhood (h : Motion α S u) (G : Geometry F u w Q D E α) (t : Icc 0 S) {i : ℕ} (hi : i < ⌈E⌉₊)
    {x : Point} (hx : x ∈ layer F Q D E (i+1) t) {r : ℝ} (hr : r ∈ Icc 0 t.val)
    {z : Point} (hz : ‖z - X h F w t x r‖ ≤ D / (100 * E)) :
    z ∈ layer F Q D E i r ∧ z ∈ box (aspect F Q r) (2 * D) ∧
      ‖z‖ ≤ D * Q ^ 1000 / 2 := by
  have hs : r ∈ Icc 0 S := ⟨hr.1,hr.2.trans t.property.2⟩
  have hp := previous_layer (G.lower hs) G.size hi G.gap (backward h G t hi hx hr).1 hz
  exact ⟨hp.1,hp.2,(box_sup_bound (G.lower hs) (G.upper hs) hp.2).trans
    (radius_fits G.size.le (by linarith [G.large]))⟩

/-- The amended initial estimate for the true characteristic. The input profile is
only needed in the original compact chart. -/
theorem initial (h : Motion α S u) (G : Geometry F u w Q D E α) (t : Icc 0 S) {i : ℕ} (hi : i < ⌈E⌉₊)
    {x : Point} (hx : x ∈ layer F Q D E (i+1) t) {R : ℝ} (hR : R = D * Q ^ 1000)
    (hcell : w * R < Real.pi) (q q₀ W : Field)
    (heq : ∀ y : Point, ‖y‖ < Real.pi → q y = q₀ y)
    (hS3 : ∀ y : Point, |y.1| ≤ R / 2 * w →
      |q₀ y - W (w⁻¹ • y)| ≤ Real.exp (-2 * E)) :
    |q (flow h t (start h) (F.A w t x)) - W (X h F w t x 0)| ≤ Real.exp (-2 * E) := by
  rw [← initial_foot h F G.width]
  exact (initial_layer G.large G.size G.depth G.exponent G.scale hi
    (G.lower (start h).property) (G.upper (start h).property) hR G.width hcell q q₀ W heq hS3
      (backward h G t hi hx (left_mem_Icc.mpr t.property.1)).1).1

/-- The scaled flow as an equivalence of the two planes. -/
def stripFlow (h : Motion α S u) (F : Frame S M) (hw : 0 < w)
    (t a : Icc 0 S) : Point ≃ᵐ Point :=
  ((chart F hw t).trans (flow h t a)).trans (chart F hw a).symm

theorem stripFlow_apply (h : Motion α S u) (F : Frame S M) (hw : 0 < w)
    (t a : Icc 0 S) (x : Point) :
    stripFlow h F hw t a x = X h F w t x a := by
  change (chart F hw a).symm (flow h t a (chart F hw t x)) = _
  rw [chart_symm]
  rfl

theorem strip_preserving (h : Motion α S u) (F : Frame S M) (hw : 0 < w)
    (t a : Icc 0 S) :
    MeasurePreserving (stripFlow h F hw t a) (FrameComparison.weight F w t) (FrameComparison.weight F w a) :=
  ((chart_preserving F hw t).trans (preserving h t a)).trans
    ((chart_preserving F hw a).symm _)

/-- Weighted flux estimate along the trajectory ending in layer i+1.
The enlarged integral is the left side of ou:L1 for a nonnegative test
function such as the localized norm of the velocity error. -/
theorem flux (h : Motion α S u) (G : Geometry F u w Q D E α) (t : Icc 0 S) {i : ℕ} (hi : i < ⌈E⌉₊)
    {r : ℝ} (hr : r ∈ Icc 0 t.val)
    (g : Field) (hg : ∀ y, 0 ≤ g y) (hgi : IntegrableOn g (larger F Q D E α (i+1) r)) :
    Integrable (fun x => g (X h F w t x r)) (terminalMeasure F w Q D E (i+1) t) ∧
    (∫ x, g (X h F w t x r) ∂terminalMeasure F w Q D E (i+1) t) ≤
      F.δ w r ^ 2 * ∫ y in larger F Q D E α (i+1) r, g y := by
  let a : Icc 0 S := ⟨r,hr.1,hr.2.trans t.property.2⟩
  let ψ := stripFlow h F G.width t a
  have he : ψ = fun x => X h F w t x r := by
    exact funext (stripFlow_apply h F G.width t a)
  have hψ := strip_preserving h F G.width t a
  have hsub : ψ '' layer F Q D E (i+1) t ⊆ larger F Q D E α (i+1) r := by
    apply MapsTo.image_subset
    rw [he]
    exact fun _ hx => (backward h G t hi hx hr).1
  have hga : IntegrableOn g (larger F Q D E α (i+1) r) (FrameComparison.weight F w a) := by
    rw [FrameComparison.weight,IntegrableOn,Measure.restrict_smul]
    exact hgi.integrable.smul_measure ENNReal.ofReal_ne_top
  have hh := (hψ.integrableOn_image ψ.measurableEmbedding).mp (hga.mono_set hsub)
  have hb := (hψ.setIntegral_image_emb ψ.measurableEmbedding g (layer F Q D E (i+1) t)).symm.trans_le
    (setIntegral_mono_set hga (ae_of_all _ hg) (Filter.Eventually.of_forall hsub))
  change IntegrableOn (g ∘ ⇑ψ) _ _ at hh
  change (∫ x in _, g (ψ x) ∂FrameComparison.weight F w t) ≤ _ at hb
  rw [he] at hh hb
  refine ⟨hh,hb.trans_eq ?_⟩
  rw [FrameComparison.weight,Measure.restrict_smul,integral_smul_measure,
    ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]

open TrajectoryBox

variable {H C L ξ : ℝ}

/-- Lemma 6.18, with the actual trajectory of the given solution and the
choice κ = Q⁸ ξ^(1−α), simultaneously for all allowed radii. -/
theorem control_backward (h : Motion α S u) (G : Control F u w Q H C L α) (hmin : Q ^ (10/α) ≤ ξ) (hmax : ξ ≤ L)
    (t : Icc 0 S) {x : Point} (hx : x ∈ box (aspect F Q t) ξ)
    {r : ℝ} (hr : r ∈ Icc 0 t.val) :
    X h F w t x r ∈ box (aspect F Q r) (ξ + step Q ξ α) ∧
    |(X h F w t x r).2 - x.2| ≤ step Q ξ α := by
  have hs : Icc (0:ℝ) t.val ⊆ Icc 0 S := Icc_subset_Icc_right t.property.2
  obtain ⟨_,hp,_,hlt⟩ := step_bounds G.large G.exponent G.upperExponent hmin
  exact backward_box h F G.width t.property G.time hp.le hlt (aspect F Q)
    (fun _ ha => (G.aspect_bounds (hs ha)).1) (fun a ha => G.margin a (hs ha))
    (fun a ha => ((aspect_solves F Q h.positive.le).2 a (hs ha)).mono hs)
    (fun _ ha => G.step_velocity hmin hmax (hs ha)) x hx ⟨r, hs hr⟩ hr.2

/-- The square of radius ρ lies in Ω_ρ. Its full backward path stays in
the square of radius 2Q⁴ρ used in the dyadic argument. -/
theorem norm_bound (h : Motion α S u) (G : Control F u w Q H C L α) (hmin : Q ^ (10/α) ≤ ξ) (hmax : ξ ≤ L)
    (t : Icc 0 S) {x : Point} (hx : ‖x‖ ≤ ξ) {r : ℝ} (hr : r ∈ Icc 0 t.val) :
    ‖X h F w t x r‖ ≤ 2 * Q ^ 4 * ξ := by
  have ha := step_bounds G.large G.exponent G.upperExponent hmin
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hx
  have hx' : x ∈ box (aspect F Q t) ξ :=
    ⟨hx.1.trans (le_mul_of_one_le_right (by linarith [ha.1])
      (G.aspect_bounds t.property).1), hx.2⟩
  obtain ⟨hb,hb'⟩ := G.aspect_bounds (show r ∈ Icc 0 S from ⟨hr.1, hr.2.trans t.property.2⟩)
  have hm : X h F w t x r ∈ box (aspect F Q r) (2 * ξ) :=
    box_mono (zero_le_one.trans hb) (by linarith [ha.2.2.2]) (control_backward h G hmin hmax t hx' hr).1
  exact (box_sup_bound hb hb' hm).trans_eq (by ring)

/-- All time-dependent terms are continuous on the closed slab. -/
theorem continuous_residual (h : Motion α S u) (G : Control F u w Q H C L α) (t : Icc 0 S) (x : Point) :
    ContinuousOn (fun r => F.residual w u r (X h F w t x r)) (Icc 0 S) := by
  have hX : ContinuousOn (X h F w t x) (Icc 0 S) :=
    fun _ hr => (velocity h F G.width t x hr).continuousWithinAt
  have hA : ContinuousOn (F.A w) (Icc 0 S) :=
    fun _ hr => (F.A_deriv w hr).continuousWithinAt
  have hB : ContinuousOn (F.B w) (Icc 0 S) :=
    fun _ hr => (F.B_diff G.width hr).continuousWithinAt
  have hz := hA.clm_apply hX
  have hv := h.velocitySmooth.continuousOn.comp (continuousOn_id.prodMk hz)
    (fun _ hr => ⟨hr,trivial⟩)
  exact hB.clm_apply (hv.sub (G.matrix.clm_apply hz))

end Motion
end Gsqg.Plane.Recovery

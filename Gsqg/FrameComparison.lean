module

public import Gsqg.FrameExistence
public import Gsqg.Box

@[expose] public section

/-!
# Backward comparison in the real strip coordinates of ou:C3

The physical trajectories are those of `Solves`. The comparison rectangle
uses the solution of the terminal problem ou:Bstar. After pulling back by
the moving frame we verify the layer inclusion, including the whole kernel
neighborhood, the initial error in the central period cell and the weighted
change of variables.
-/

noncomputable section
namespace Gsqg.FrameComparison

open MeasureTheory Set Gsqg.MovingFrame Gsqg.Transport Gsqg.CenterCell Gsqg.FlowJacobian
open scoped Real ENNReal ContDiff Topology

variable {S α w Q D E : ℝ} {M : ℝ → Mat} {f : Field} {θ : Path} {u : Velocity}
  {F : Frame S M}

def aspect (F : Frame S M) (Q : ℝ) : ℝ → ℝ := Box.length S Q F.g

theorem aspect_solves (F : Frame S M) (Q : ℝ) (hS : 0 ≤ S) :
    Box.Solves S Q (fun r => chi (M r) (F.e r)) (aspect F Q) :=
  Box.length_solves hS Q F.positive F.dg

def κ (Q D α : ℝ) := Q ^ 8 * (2 * D) ^ (1 - α)

def layer (F : Frame S M) (Q D E : ℝ) (i : ℕ) (r : ℝ) : Set Point :=
  box (aspect F Q r) (radius D ⌈E⌉₊ i)

def larger (F : Frame S M) (Q D E α : ℝ) (i : ℕ) (r : ℝ) : Set Point :=
  box (aspect F Q r) (radius D ⌈E⌉₊ i + κ Q D α)

/-- Strip coordinates at r of a particle ending at x in the t-frame. -/
def X (h : Solves α f S θ u) (F : Frame S M) (w : ℝ) (t : Icc 0 S)
    (x : Point) (r : ℝ) := F.B w r (tracePath h t (F.A w t x) r)

theorem terminal (h : Solves α f S θ u) (F : Frame S M) (hw : 0 < w)
    (t : Icc 0 S) (x : Point) : X h F w t x t = x := by
  rw [X,trace_start,F.B_A hw t.property]

theorem velocity (h : Solves α f S θ u) (F : Frame S M) (hw : 0 < w)
    (t : Icc 0 S) (x : Point) {r : ℝ} (hr : r ∈ Icc 0 S) :
    HasDerivWithinAt (X h F w t x)
      (F.drift r (X h F w t x r) + F.residual w u r (X h F w t x r)) (Icc 0 S) r :=
  F.trajectory h.positive hw (trace_solves h t _) hr

theorem continuous_X (h : Solves α f S θ u) (F : Frame S M) (hw : 0 < w)
    (t : Icc 0 S) :
    ContinuousOn (Function.uncurry (X h F w t)) ((univ : Set Point) ×ˢ Icc 0 S) := by
  have hB : ContinuousOn (F.B w) (Icc 0 S) := fun _ hr => (F.B_diff hw hr).continuousWithinAt
  have ha : Continuous (fun p : Point × ℝ => (p.2,F.A w t p.1)) :=
    continuous_snd.prodMk ((F.A w t).continuous.comp continuous_fst)
  have hb : MapsTo Prod.snd ((univ : Set Point) ×ˢ Icc 0 S) (Icc 0 S) := fun _ h => h.2
  exact (hB.comp continuous_snd.continuousOn hb).clm_apply
    ((FlowSmooth.trace_smooth h t).continuousOn.comp ha.continuousOn
      (fun _ h => ⟨h.2,trivial⟩))

/-- Actual initial foot of the lifted trajectory. -/
theorem initial_foot (h : Solves α f S θ u) (F : Frame S M) (hw : 0 < w)
    (t : Icc 0 S) (x : Point) :
    w • X h F w t x 0 = flow h t (start h) (F.A w t x) := by
  rw [← F.A_zero]
  exact F.A_B hw (start h).property _

/-- Data entering the geometry part of ou:C3. The velocity hypothesis is
only on the rectangle of radius 4D. -/
structure Geometry (F : Frame S M) (u : Velocity) (w Q D E α : ℝ) : Prop where
  time : 1 ≤ S
  large : 3 ≤ Q
  width : 0 < w
  size : 0 < D
  depth : 1 ≤ E
  exponent : 0 ≤ α
  scale : E * Q ^ 10 ≤ D ^ α
  length : 4 + 4 * S * Q ^ 3 ≤ Q ^ 4
  rate : ∀ r ∈ Icc 0 S, 2 * chi (M r) (F.e r) ≤ Q ^ 3
  growth : ∀ r ∈ Icc 0 S, ∀ a ∈ Icc r S, F.g r ≤ 2 * F.g a
  margin : ∀ r ∈ Icc 0 S, 2 * |shear (M r) (F.e r)| + 1 ≤ Q ^ 3
  residual : ∀ r ∈ Icc 0 S, ∀ x ∈ box (aspect F Q r) (4 * D),
    S * ‖F.residual w u r x‖ ≤ κ Q D α

namespace Geometry

variable (G : Geometry F u w Q D E α)
include G

theorem lower {r : ℝ} (hr : r ∈ Icc 0 S) : 1 ≤ aspect F Q r :=
  Box.lower F.positive F.dg (aspect_solves F Q (hr.1.trans hr.2)) G.rate r hr

theorem upper {r : ℝ} (hr : r ∈ Icc 0 S) : aspect F Q r ≤ Q ^ 4 :=
  (Box.upper (by linarith [G.large]) F.positive F.dg G.growth
    (aspect_solves F Q (hr.1.trans hr.2)) hr).trans G.length

theorem gap : κ Q D α + D / (100 * E) ≤ D / ⌈E⌉₊ :=
  spacing G.large G.size G.depth G.exponent G.scale

theorem gap_pos : 0 < D / (100 * E) :=
  div_pos G.size (mul_pos (by norm_num) (zero_lt_one.trans_le G.depth))

theorem small : 0 ≤ κ Q D α ∧ κ Q D α < D := by
  have hD := G.size
  have hQ : 0 < Q := by linarith [G.large]
  have hn : 1 ≤ (⌈E⌉₊:ℝ) := G.depth.trans (Nat.le_ceil _)
  have hs := G.gap.trans (div_le_self hD.le hn)
  exact ⟨by unfold κ; positivity, by linarith [G.gap_pos]⟩

/-- The ou:traj barrier applied to the actual strip trajectories, including
its vertical estimate. -/
theorem backward (h : Solves α f S θ u) (t : Icc 0 S) {i : ℕ} (hi : i < ⌈E⌉₊)
    {x : Point} (hx : x ∈ layer F Q D E (i+1) t) {r : ℝ} (hr : r ∈ Icc 0 t.val) :
    X h F w t x r ∈ larger F Q D E α (i+1) r ∧
    |(X h F w t x r).2 - x.2| ≤ κ Q D α := by
  have hs : Icc (0:ℝ) t.val ⊆ Icc 0 S := Icc_subset_Icc_right t.property.2
  have hb := radius_bounds G.size (Nat.pos_of_ne_zero (by omega : ⌈E⌉₊ ≠ 0))
    (show i+1 ≤ ⌈E⌉₊ from hi)
  refine F.backward_box h G.width t.property G.time G.small.1 (G.small.2.trans_le hb.1)
    (aspect F Q) (fun _ ha => G.lower (hs ha)) (fun a ha => G.margin a (hs ha))
    (fun a ha => ((aspect_solves F Q h.positive.le).2 a (hs ha)).mono hs)
    ?_ x hx ⟨r,hs hr⟩ hr.2
  intro a ha z hz
  exact G.residual a (hs ha) z (box_mono (zero_le_one.trans (G.lower (hs ha)))
    (by linarith only [hb.2]) hz)

/-- The kernel centered on an inverse trajectory only sees the previous
layer, within the central half-radius. -/
theorem neighborhood (h : Solves α f S θ u) (t : Icc 0 S) {i : ℕ} (hi : i < ⌈E⌉₊)
    {x : Point} (hx : x ∈ layer F Q D E (i+1) t) {r : ℝ} (hr : r ∈ Icc 0 t.val)
    {z : Point} (hz : ‖z - X h F w t x r‖ ≤ D / (100 * E)) :
    z ∈ layer F Q D E i r ∧ z ∈ box (aspect F Q r) (2 * D) ∧
      ‖z‖ ≤ D * Q ^ 1000 / 2 := by
  have hs : r ∈ Icc 0 S := ⟨hr.1,hr.2.trans t.property.2⟩
  have hp := previous_layer (G.lower hs) G.size hi G.gap (G.backward h t hi hx hr).1 hz
  exact ⟨hp.1,hp.2,(box_sup_bound (G.lower hs) (G.upper hs) hp.2).trans
    (radius_fits G.size.le (by linarith [G.large]))⟩

/-- The amended initial estimate for the true characteristic. No
identification with the planar strip outside the period cell is used. -/
theorem initial (h : Solves α f S θ u) (t : Icc 0 S) {i : ℕ} (hi : i < ⌈E⌉₊)
    {x : Point} (hx : x ∈ layer F Q D E (i+1) t) {R : ℝ} (hR : R = D * Q ^ 1000)
    (hcell : w * R < Real.pi) (q q₀ W : Field)
    (heq : ∀ y : Point, ‖y‖ < Real.pi → q y = q₀ y)
    (hS3 : ∀ y : Point, |y.1| ≤ R / 2 * w →
      |q₀ y - W (w⁻¹ • y)| ≤ Real.exp (-2 * E)) :
    |q (flow h t (start h) (F.A w t x)) - W (X h F w t x 0)| ≤ Real.exp (-2 * E) := by
  rw [← initial_foot h F G.width]
  exact (initial_layer G.large G.size G.depth G.exponent G.scale hi
    (G.lower (start h).property) (G.upper (start h).property) hR G.width hcell q q₀ W heq hS3
      (G.backward h t hi hx (left_mem_Icc.mpr t.property.1)).1).1

end Geometry

def weight (F : Frame S M) (w r : ℝ) : Measure Point :=
  ENNReal.ofReal (F.δ w r ^ 2) • volume

def terminalMeasure (F : Frame S M) (w Q D E : ℝ) (i : ℕ) (r : ℝ) : Measure Point :=
  (weight F w r).restrict (layer F Q D E i r)

theorem compact_box (b r : ℝ) : IsCompact (box b r) := by
  have he : box b r = Icc (-(r * b)) (r*b) ×ˢ Icc (-r) r := by
    ext x
    simp only [box,mem_ofPred_eq,mem_prod,mem_Icc,abs_le]
  rw [he]
  exact isCompact_Icc.prod isCompact_Icc

instance terminal_finite {i : ℕ} {r : ℝ} :
    IsFiniteMeasure (terminalMeasure F w Q D E i r) := by
  constructor
  rw [terminalMeasure,Measure.restrict_apply_univ,weight,smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (compact_box _ _).measure_lt_top

theorem terminal_integral (F : Frame S M) (w Q D E : ℝ) (i : ℕ) (r : ℝ) (g : Field) :
    (∫ x, g x ∂terminalMeasure F w Q D E i r) =
    F.δ w r ^ 2 * ∫ x in layer F Q D E i r, g x := by
  rw [terminalMeasure,weight,Measure.restrict_smul,integral_smul_measure,
    ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]

theorem ae_terminal (F : Frame S M) (w Q D E : ℝ) (i : ℕ) (r : ℝ) :
    ∀ᵐ x ∂terminalMeasure F w Q D E i r, x ∈ layer F Q D E i r :=
  ae_restrict_mem (compact_box _ _).measurableSet

def chart (F : Frame S M) (hw : 0 < w) (t : Icc 0 S) : Point ≃ᵐ Point :=
  frame (O := (F.O t).toLinearMap) (F.δ_pos hw t.property) (F.O_det t.property)

theorem chart_apply (F : Frame S M) (hw : 0 < w) (t : Icc 0 S) (x : Point) :
    chart F hw t x = F.A w t x := rfl

theorem chart_symm (F : Frame S M) (hw : 0 < w) (t : Icc 0 S) (x : Point) :
    (chart F hw t).symm x = F.B w t x := by
  apply (chart F hw t).injective
  rw [MeasurableEquiv.apply_symm_apply,chart_apply,F.A_B hw t.property]

theorem chart_preserving (F : Frame S M) (hw : 0 < w) (t : Icc 0 S) :
    MeasurePreserving (chart F hw t) (weight F w t) volume :=
  frame_measure (O := (F.O t).toLinearMap) (F.δ_pos hw t.property) (F.O_det t.property)

/-- The scaled flow as an equivalence of the two planes. -/
def stripFlow (h : Solves α f S θ u) (F : Frame S M) (hw : 0 < w)
    (t a : Icc 0 S) : Point ≃ᵐ Point :=
  ((chart F hw t).trans (measurableFlow h t a)).trans (chart F hw a).symm

theorem stripFlow_apply (h : Solves α f S θ u) (F : Frame S M) (hw : 0 < w)
    (t a : Icc 0 S) (x : Point) :
    stripFlow h F hw t a x = X h F w t x a := by
  change (chart F hw a).symm (flow h t a (chart F hw t x)) = _
  rw [chart_symm]
  rfl

theorem strip_preserving (h : Solves α f S θ u) (F : Frame S M) (hw : 0 < w)
    (t a : Icc 0 S) :
    MeasurePreserving (stripFlow h F hw t a) (weight F w t) (weight F w a) :=
  ((chart_preserving F hw t).trans (measurableFlow_preserving h t a)).trans
    ((chart_preserving F hw a).symm _)

namespace Geometry

variable (G : Geometry F u w Q D E α)
include G

theorem width_upper (t : Icc 0 S) : F.δ w t ≤ 2 * w := by
  have hg := G.growth 0 (left_mem_Icc.mpr (t.property.1.trans t.property.2)) t t.property
  rw [F.g_zero] at hg
  rw [Frame.δ,div_le_iff₀ (F.positive _ t.property)]
  linarith only [mul_le_mul_of_nonneg_left hg G.width.le]

/-- Physical area of every layer, including the outermost one. -/
theorem area (t : Icc 0 S) {i : ℕ} (hi : i ≤ ⌈E⌉₊) :
    terminalMeasure F w Q D E i t univ ≤ ENNReal.ofReal (64 * w ^ 2 * D ^ 2 * Q ^ 4) := by
  have hn : 0 < ⌈E⌉₊ := Nat.ceil_pos.mpr (zero_lt_one.trans_le G.depth)
  have hsub : layer F Q D E i t ⊆ box (aspect F Q t) (2*D) :=
    box_mono (zero_le_one.trans (G.lower t.property)) (radius_bounds G.size hn hi).2
  have hmeas := (chart_preserving F G.width t).symm (chart F G.width t)
  rw [terminalMeasure,Measure.restrict_apply_univ]
  refine (measure_mono hsub).trans ?_
  rw [← hmeas.measure_preimage (compact_box _ _).measurableSet.nullMeasurableSet,
    ← (chart F G.width t).image_eq_preimage_symm]
  exact physical_area (G.lower t.property) (G.upper t.property) G.size.le
    (F.δ_pos G.width t.property).le (G.width_upper t) (F.O t).toLinearMap (F.O_det t.property)

theorem budget (t : Icc 0 S) {i : ℕ} (hi : i ≤ ⌈E⌉₊) {l : ℝ}
    (hQ : 128 ≤ Q) (hT : S ≤ Q) (hα : α ≤ 1)
    (hw : w = Real.exp (-Real.sqrt l)) (hD : D = Real.exp (α / 100 * Real.sqrt l))
    (hsmall : Q ^ 6 ≤ Real.exp (Real.sqrt l)) :
    (terminalMeasure F w Q D E i t).real univ * (1 + S) ≤ 1 := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (G.area t hi)
  rw [ENNReal.toReal_ofReal (by positivity)] at h
  rw [measureReal_def,mul_comm]
  refine (mul_le_mul_of_nonneg_left h (by linarith [G.time] : 0 ≤ 1 + S)).trans ?_
  rw [hw,hD]
  exact area_budget hQ hT hα hsmall

/-- Weighted flux estimate along the trajectory ending in layer i+1.
The enlarged integral is the left side of ou:L1 for a nonnegative test
function such as the localized norm of the velocity error. -/
theorem flux (h : Solves α f S θ u) (t : Icc 0 S) {i : ℕ} (hi : i < ⌈E⌉₊)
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
    exact fun _ hx => (G.backward h t hi hx hr).1
  have hga : IntegrableOn g (larger F Q D E α (i+1) r) (weight F w a) := by
    rw [weight,IntegrableOn,Measure.restrict_smul]
    exact hgi.integrable.smul_measure ENNReal.ofReal_ne_top
  have hh := (hψ.integrableOn_image ψ.measurableEmbedding).mp (hga.mono_set hsub)
  have hb := (hψ.setIntegral_image_emb ψ.measurableEmbedding g (layer F Q D E (i+1) t)).symm.trans_le
    (setIntegral_mono_set hga (ae_of_all _ hg) (Filter.Eventually.of_forall hsub))
  change IntegrableOn (g ∘ ⇑ψ) _ _ at hh
  change (∫ x in _, g (ψ x) ∂weight F w t) ≤ _ at hb
  rw [he] at hh hb
  refine ⟨hh,hb.trans_eq ?_⟩
  rw [weight,Measure.restrict_smul,integral_smul_measure,
    ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]

end Geometry

/-- Turning the split-field estimate of ou:split into the velocity
hypothesis for every comparison layer. The physical constant and the
factor two from the bound for ν are included in C. -/
theorem residual_from_split {C H Dstar : ℝ}
    (hQ : 4 ≤ Q) (hsize : 4 + 4 * S * Q ^ 3 ≤ Q ^ 4)
    (hD : 1 ≤ D) (hDstar : D ≤ Dstar) (hα : 0 ≤ α) (hα' : α ≤ 1)
    (hc : C ≤ Q ^ (2/9 : ℝ))
    (hH : 0 ≤ H) (hh : H ≤ Q ^ (25/9 : ℝ))
    {r : ℝ} (hB : 1 ≤ aspect F Q r) (hB' : aspect F Q r ≤ Q ^ 4)
    (hsplit : ∀ x : Point, ‖x‖ ≤ Q ^ 5 * Dstar →
      ‖F.residual w u r x‖ ≤ 1 + C * H * ‖x‖ ^ (1 - α)) :
    ∀ x ∈ box (aspect F Q r) (4 * D), S * ‖F.residual w u r x‖ ≤ κ Q D α := by
  intro x hx
  have hQ₁ : 1 ≤ Q := by linarith
  have hQp : 0 < Q := by linarith
  have hD₀ : 0 < D := by linarith
  have hT : S ≤ Q / 4 := by
    apply le_of_mul_le_mul_right _ (pow_pos hQp 3)
    linarith only [hsize]
  have hcoeff : C * H ≤ Q ^ 3 := by
    refine (mul_le_mul hc hh hH (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hQp]
    norm_num
  have hx' : ‖x‖ ≤ 2 * Q ^ 4 * (2 * D) := by
    have hmem : x ∈ box (aspect F Q r) (2 * (2 * D)) := by
      rwa [show 2 * (2 * D) = 4 * D by ring]
    exact (box_sup_bound hB hB' hmem).trans_eq (by ring)
  have hdom : ‖x‖ ≤ Q ^ 5 * Dstar := by
    refine hx'.trans ?_
    calc
      _ = 4 * Q ^ 4 * D := by ring
      _ ≤ Q * Q ^ 4 * Dstar := by gcongr
      _ = _ := by ring
  have hβ : 0 ≤ 1 - α := by linarith
  have hp : ‖x‖ ^ (1 - α) ≤ 2 * Q ^ 4 * (2 * D) ^ (1 - α) := by
    refine (Real.rpow_le_rpow (norm_nonneg _) hx' hβ).trans ?_
    rw [Real.mul_rpow (by positivity : 0 ≤ 2 * Q ^ 4) (by positivity : 0 ≤ 2 * D)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_one_le (by linarith [one_le_pow₀ (n := 4) hQ₁]) (by linarith))
      (by positivity)
  have hbase : 1 ≤ Q ^ 7 * (2 * D) ^ (1 - α) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hQ₁)
      (Real.one_le_rpow (by linarith) hβ)
  calc
    _ ≤ Q / 4 * (1 + C * H * ‖x‖ ^ (1 - α)) :=
      mul_le_mul hT (hsplit x hdom) (norm_nonneg _) (by positivity)
    _ ≤ Q / 4 * (1 + Q ^ 3 * (2 * Q ^ 4 * (2 * D) ^ (1 - α))) := by gcongr
    _ ≤ Q / 4 * (4 * Q ^ 7 * (2 * D) ^ (1 - α)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [hbase]
    _ = _ := by unfold κ; ring

end Gsqg.FrameComparison

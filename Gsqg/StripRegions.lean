module

public import Gsqg.StripSource
public import Gsqg.MovingFrame
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-!
# Moving rectangles in the unprojected field of `ou:map`

At fixed index the rotated and scaled rectangles have null boundary.
Their indicators converge in L¹ even when all frame parameters vary.
This handles the domains in `ou:V0o` independently of the field projection.
-/

noncomputable section
open Set Filter Real MeasureTheory
open scoped Topology
open scoped symmDiff

namespace Gsqg.StripRegions

open MovingFrame

local instance planeHaar : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  infer_instance

def box (r s : ℝ) := {z : Point | |z.1| ≤ r ∧ |z.2| ≤ s}

theorem compact_box (r s : ℝ) : IsCompact (box r s) := by
  have he : box r s = Icc (-r,-s) (r,s) := by
    ext z
    simp [box,abs_le,Prod.le_def,and_assoc,and_left_comm,and_comm]
  rw [he]
  exact isCompact_Icc

private theorem axis_null (r : ℝ) : volume {x : ℝ | |x| = r} = 0 := by
  have h : {x : ℝ | |x| = r} ⊆ {r,-r} := by
    intro x hx
    change |x| = r at hx
    by_cases hx' : 0 ≤ x
    · exact Or.inl ((abs_of_nonneg hx').symm.trans hx)
    · exact Or.inr (by simp only [mem_singleton_iff, ← hx, abs_of_neg (lt_of_not_ge hx'),
        neg_neg])
  exact measure_mono_null h ((Set.toFinite _).measure_zero _)

def edges (r s : ℝ) : Set Point := {z | |z.1| = r ∨ |z.2| = s}

theorem edges_null (r s : ℝ) : volume (edges r s) = 0 := by
  have he : edges r s = ({x : ℝ | |x| = r} ×ˢ univ) ∪ (univ ×ˢ {y : ℝ | |y| = s}) := by
    ext z
    simp [edges]
  rw [he, Measure.volume_eq_prod ℝ ℝ]
  apply measure_union_null <;> rw [Measure.prod_prod] <;> simp [axis_null]

variable {X : Type*} [TopologicalSpace X]

/-- Both half-widths can vary, without uniform lower bounds in the index. -/
structure Rect (X : Type*) [TopologicalSpace X] where
  δ : X → ℝ
  e : X → Point
  r : X → ℝ
  s : X → ℝ
  pos : ∀ p, 0 < δ p
  unit : ∀ p, dot (e p) (e p) = 1
  width_cont : Continuous δ
  axis_cont : Continuous e
  r_cont : Continuous r
  s_cont : Continuous s

namespace Rect

variable (d : Rect X)

def forward (p : X) : Mat := d.δ p • rotation (d.e p)

def inverse (p : X) : Mat := (d.δ p)⁻¹ • transpose (d.e p)

theorem forward_inverse (p : X) (z : Point) : d.forward p (d.inverse p z) = z := by
  change d.δ p • rotation (d.e p) ((d.δ p)⁻¹ • transpose (d.e p) z) = z
  rw [map_smul,rotation_transpose (d.unit p),smul_inv_smul₀ (d.pos p).ne']

theorem inverse_forward (p : X) (z : Point) : d.inverse p (d.forward p z) = z := by
  change (d.δ p)⁻¹ • transpose (d.e p) (d.δ p • rotation (d.e p) z) = z
  rw [map_smul,transpose_rotation (d.unit p),inv_smul_smul₀ (d.pos p).ne']

theorem forward_continuous : Continuous d.forward :=
  d.width_cont.smul (rotation.continuous.comp d.axis_cont)

theorem inverse_continuous : Continuous d.inverse :=
  (d.width_cont.inv₀ fun p => (d.pos p).ne').smul (transpose.continuous.comp d.axis_cont)

def region (p : X) : Set Point := d.forward p '' box (d.r p) (d.s p)

theorem compact (p : X) : IsCompact (d.region p) :=
  (compact_box _ _).image (d.forward p).continuous

theorem mem_iff (p : X) (z : Point) :
    z ∈ d.region p ↔ |(d.inverse p z).1| ≤ d.r p ∧ |(d.inverse p z).2| ≤ d.s p := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    rw [d.inverse_forward]
    exact hw
  · intro h
    exact ⟨_,h,d.forward_inverse p z⟩

theorem symm (p : X) (z : Point) : -z ∈ d.region p ↔ z ∈ d.region p := by
  simp only [d.mem_iff,map_neg,Prod.fst_neg,Prod.snd_neg,abs_neg]

/-- Exceptional points for one fixed parameter are contained in the
images of four full lines under an actual linear map. -/
theorem off_edges (p : X) :
    ∀ᵐ z ∂volume, |(d.inverse p z).1| ≠ d.r p ∧ |(d.inverse p z).2| ≠ d.s p := by
  let E := d.forward p '' edges (d.r p) (d.s p)
  have he : volume E = 0 := by
    change volume ((d.forward p).toLinearMap '' edges (d.r p) (d.s p)) = 0
    rw [Measure.addHaar_image_linearMap, edges_null, mul_zero]
  filter_upwards [show ∀ᵐ z ∂volume, z ∉ E from ae_iff.mpr (by simpa using he)] with z hz
  exact ⟨fun h => hz ⟨d.inverse p z,Or.inl h,d.forward_inverse p z⟩,
    fun h => hz ⟨d.inverse p z,Or.inr h,d.forward_inverse p z⟩⟩

private theorem stable_le {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    {p : X} (hne : f p ≠ g p) :
    ∀ᶠ q in 𝓝 p, f q ≤ g q ↔ f p ≤ g p := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact ((isOpen_lt hf hg).eventually_mem h).mono
      fun _ hq => iff_of_true (le_of_lt hq) h.le
  · exact ((isOpen_lt hg hf).eventually_mem h).mono
      fun _ hq => iff_of_false (not_le.mpr hq) (not_le.mpr h)

theorem stable (p : X) : ∀ᵐ z ∂volume, ∀ᶠ q in 𝓝 p, z ∈ d.region q ↔ z ∈ d.region p := by
  filter_upwards [d.off_edges p] with z hz
  have hc : Continuous fun q => d.inverse q z := d.inverse_continuous.clm_apply continuous_const
  filter_upwards [stable_le hc.fst.abs d.r_cont hz.1,stable_le hc.snd.abs d.s_cont hz.2]
    with q h₁ h₂
  rw [d.mem_iff,d.mem_iff,h₁,h₂]


local instance finiteCell : IsFiniteMeasure (volume.restrict cell : Measure Point) := by
  apply isFiniteMeasure_restrict.mpr
  exact ((show IsCompact cell from isCompact_Icc).measure_lt_top (μ := volume)).ne

/-- Indicator of the moving physical region on the period cell. -/
def indicator (p : X) : Field := (d.region p).indicator (fun _ => (1:ℝ))

theorem indicator_bound (p : X) (z : Point) : ‖d.indicator p z‖ ≤ 1 := by
  by_cases hz : z ∈ d.region p <;> simp [indicator,hz]

theorem indicator_integrable (p : X) : IntegrableOn (d.indicator p) cell :=
  (integrable_const (1 : ℝ)).indicator (d.compact p).measurableSet

def path (p : X) : Point →₁[volume.restrict cell] ℝ := (d.indicator_integrable p).toL1 _

theorem path_ae (p : X) : d.path p =ᵐ[volume.restrict cell] d.indicator p :=
  (d.indicator_integrable p).coeFn_toL1

theorem indicator_stable (p : X) :
    ∀ᵐ z ∂volume, ContinuousAt (fun q => d.indicator q z) p := by
  filter_upwards [d.stable p] with z hz
  apply continuousAt_const.congr_of_eventuallyEq
  filter_upwards [hz] with q hq
  change (d.region q).indicator (fun _ => (1:ℝ)) z = d.indicator p z
  by_cases hp : z ∈ d.region p <;> simp [hq,hp,indicator]

theorem dist_eq (p q : X) :
    dist (d.path p) (d.path q) = ∫ z in cell, dist (d.indicator p z) (d.indicator q z) := by
  rw [L1.dist_eq_integral_dist]
  apply integral_congr_ae
  filter_upwards [d.path_ae p,d.path_ae q] with z h₁ h₂
  rw [h₁,h₂]

/-- The L¹ distances are exactly the areas of the symmetric differences. -/
theorem dist_symmDiff (p q : X) :
    dist (d.path p) (d.path q) =
      (volume.restrict cell).real (d.region p ∆ d.region q) := by
  let s := d.region p ∆ d.region q
  have h (z : Point) : dist (d.indicator p z) (d.indicator q z) = s.indicator (fun _ => (1:ℝ)) z := by
    by_cases hp : z ∈ d.region p <;> by_cases hq : z ∈ d.region q <;>
      simp [indicator,s,mem_symmDiff,hp,hq]
  rw [d.dist_eq]
  simp only [h]
  rw [integral_indicator ((d.compact p).measurableSet.symmDiff (d.compact q).measurableSet),
    setIntegral_const,smul_eq_mul,mul_one]

variable [FirstCountableTopology X]

/-- Joint convergence of both indicator arguments in L¹. Only the two
limiting boundaries must be discarded in this argument. -/
theorem continuous_path : Continuous d.path := by
  rw [continuous_iff_continuous_dist]
  simp only [d.dist_eq]
  rw [continuous_iff_continuousAt]
  intro p
  apply continuousAt_of_dominated (bound := fun _ => (2:ℝ))
  · exact Eventually.of_forall fun q => (d.indicator_integrable q.1).aestronglyMeasurable.dist
      (d.indicator_integrable q.2).aestronglyMeasurable
  · refine Eventually.of_forall fun q => Eventually.of_forall fun z => ?_
    rw [Real.norm_of_nonneg dist_nonneg,dist_eq_norm]
    exact (norm_sub_le _ _).trans ((add_le_add (d.indicator_bound q.1 z)
      (d.indicator_bound q.2 z)).trans (by norm_num))
  · exact integrable_const _
  · filter_upwards [ae_restrict_of_ae (d.indicator_stable p.1),
      ae_restrict_of_ae (d.indicator_stable p.2)] with z h₁ h₂
    exact (h₁.comp continuousAt_fst).dist (h₂.comp continuousAt_snd)


section Integral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Parameter-dependent integrals on a fixed cell cut by a moving region.
Spatial integrability near a singular point outside the integration set
is unnecessary. Only measurability is required there. -/
theorem integral_moving {K : X → Set Point}
    (hK : ∀ p, MeasurableSet (K p))
    (he : ∀ p, ∀ᵐ z ∂volume, ∀ᶠ q in 𝓝 p, z ∈ K q ↔ z ∈ K p)
    (F : X → Point → E)
    (hm : ∀ p, AEStronglyMeasurable (F p) (volume.restrict cell))
    {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ p z, z ∈ cell → z ∈ K p → ‖F p z‖ ≤ B)
    (hc : ∀ p z, z ∈ cell → z ∈ K p → ContinuousAt (fun q => F q z) p) :
    Continuous fun p => ∫ z in cell ∩ K p, F p z := by
  simp_rw [← setIntegral_indicator (hK _)]
  rw [continuous_iff_continuousAt]
  intro p
  apply continuousAt_of_dominated (bound := fun _ => B)
  · exact Eventually.of_forall fun q => (hm q).indicator (hK q)
  · refine Eventually.of_forall fun q => ?_
    filter_upwards [ae_restrict_mem (show MeasurableSet cell from measurableSet_Icc)] with z hz
    by_cases hz' : z ∈ K q
    · rw [indicator_of_mem hz']
      exact hb q z hz hz'
    · rw [indicator_of_notMem hz',norm_zero]
      exact hB
  · exact integrable_const _
  · filter_upwards [ae_restrict_of_ae (he p),ae_restrict_mem
      (show MeasurableSet cell from measurableSet_Icc)] with z hez hz
    by_cases h : z ∈ K p
    · apply (hc p z hz h).congr_of_eventuallyEq
      filter_upwards [hez] with q hq
      exact indicator_of_mem (hq.mpr h) _
    · apply (continuousAt_const (y := (0:E))).congr_of_eventuallyEq
      filter_upwards [hez] with q hq
      exact indicator_of_notMem (mt hq.mp h) _

theorem integral_inside (F : X → Point → E)
    (hm : ∀ p, AEStronglyMeasurable (F p) (volume.restrict cell))
    {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ p z, z ∈ cell → z ∈ d.region p → ‖F p z‖ ≤ B)
    (hc : ∀ p z, z ∈ cell → z ∈ d.region p → ContinuousAt (fun q => F q z) p) :
    Continuous fun p => ∫ z in cell ∩ d.region p, F p z :=
  integral_moving (fun p => (d.compact p).measurableSet) d.stable F hm hB hb hc

theorem integral_outside (F : X → Point → E)
    (hm : ∀ p, AEStronglyMeasurable (F p) (volume.restrict cell))
    {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ p z, z ∈ cell → z ∉ d.region p → ‖F p z‖ ≤ B)
    (hc : ∀ p z, z ∈ cell → z ∉ d.region p → ContinuousAt (fun q => F q z) p) :
    Continuous fun p => ∫ z in cell \ d.region p, F p z :=
  integral_moving (K := fun p => (d.region p)ᶜ)
    (fun p => (d.compact p).measurableSet.compl)
    (fun p => (d.stable p).mono fun _ hz => hz.mono fun _ hq => not_congr hq)
    F hm hB hb hc

end Integral

end Rect

namespace Rect

variable (d : Rect X)

theorem square_forward (p : X) (z : Point) :
    Transport.square (d.forward p z) = (d.δ p)^2 * Transport.square z := by
  change Transport.square (d.δ p • rotation (d.e p) z) = _
  calc
    _ = (d.δ p)^2 * dot (d.e p) (d.e p) * Transport.square z := by
      rw [rotation_apply]
      simp only [Transport.square,dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      ring
    _ = _ := by rw [d.unit,mul_one]

theorem forward_norm (p : X) (z : Point) :
    d.δ p * ‖z‖ ≤ 2 * ‖d.forward p z‖ ∧ ‖d.forward p z‖ ≤ 2 * d.δ p * ‖z‖ := by
  have h₀ := d.square_forward p z
  have h₁ := mul_le_mul_of_nonneg_left (Transport.square_bounds z).1 (sq_nonneg (d.δ p))
  have h₂ := mul_le_mul_of_nonneg_left (Transport.square_bounds z).2 (sq_nonneg (d.δ p))
  have h₃ := Transport.square_bounds (d.forward p z)
  have hn := mul_nonneg (d.pos p).le (norm_nonneg z)
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    nlinarith only [h₀,h₁,h₃.2,sq_nonneg ‖d.forward p z‖]
  · apply le_of_sq_le_sq _ (by linarith)
    nlinarith only [h₀,h₂,h₃.1,sq_nonneg (d.δ p * ‖z‖)]

/-- For ζ in the evaluation box and y outside δOΩ, this gives a positive
distance in physical units. It can be uniform in the parameters at fixed j. -/
theorem exterior_separation {D R : ℝ} {p : X} (hr : D ≤ d.r p) (hs : D ≤ d.s p)
    {ζ y : Point} (hζ : ‖ζ‖ ≤ R) (hy : y ∉ d.region p) :
    d.δ p * (D-R) / 2 < ‖d.forward p ζ - y‖ := by
  have hn : D < ‖d.inverse p y‖ := by
    by_contra! h
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at h
    exact hy ((d.mem_iff p y).mpr ⟨h.1.trans hr,h.2.trans hs⟩)
  have h₀ : D - R < ‖ζ - d.inverse p y‖ := by
    rw [norm_sub_rev]
    linarith [norm_sub_norm_le (d.inverse p y) ζ]
  have h₁ := (mul_lt_mul_of_pos_left h₀ (d.pos p)).trans_le
    (d.forward_norm p (ζ - d.inverse p y)).1
  rw [map_sub,d.forward_inverse] at h₁
  linarith

theorem region_in_ball {R : ℝ} {p : X} (hr : d.r p ≤ R) (hs : d.s p ≤ R) {y : Point}
    (hy : y ∈ d.region p) : ‖y‖ ≤ 2 * d.δ p * R := by
  obtain ⟨z,hz,rfl⟩ := hy
  refine (d.forward_norm p z).2.trans (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (by norm_num) (d.pos p).le))
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (hz.1.trans hr) (hz.2.trans hs)

def pull {Y : Type*} [TopologicalSpace Y] (u : C(Y,X)) : Rect Y where
  δ := d.δ ∘ u
  e := d.e ∘ u
  r := d.r ∘ u
  s := d.s ∘ u
  pos p := d.pos (u p)
  unit p := d.unit (u p)
  width_cont := d.width_cont.comp u.continuous
  axis_cont := d.axis_cont.comp u.continuous
  r_cont := d.r_cont.comp u.continuous
  s_cont := d.s_cont.comp u.continuous

/-- Continuity in the datum in C([0,T],L¹) gives uniform control in time,
including both time faces. -/
theorem uniform_time [FirstCountableTopology X] {T : ℝ} (D : Rect (X × Icc 0 T)) :
    ∃ G : C(X, C(Icc 0 T,Point →₁[volume.restrict cell] ℝ)),
      ∀ x t, G x t =ᵐ[volume.restrict cell] D.indicator (x,t) :=
  ⟨(⟨_,D.continuous_path⟩ : C(X × Icc 0 T,Point →₁[volume.restrict cell] ℝ)).curry,
    fun x t => D.path_ae (x,t)⟩

end Rect

section Strip

variable (δ : X → ℝ) (e : X → Point) (hδ : ∀ x, 0 < δ x) (he : ∀ x, dot (e x) (e x) = 1)
  (hc : Continuous δ) (hec : Continuous e)

/-- The older-strip exclusion δOΩ_{D_*}. -/
def older (B : X → ℝ) (hB : Continuous B) (D : ℝ) : Rect X :=
  ⟨δ,e,fun p => D * B p,fun _ => D,hδ,he,hc,hec,continuous_const.mul hB,continuous_const⟩

/-- The later-strip truncation δON. -/
def later (R γ : ℝ) : Rect X :=
  ⟨δ,e,fun _ => 2*R,fun _ => 2*γ,hδ,he,hc,hec,continuous_const,continuous_const⟩

theorem older_region (B : X → ℝ) (hB : Continuous B) (D : ℝ) (p : X) :
    (older δ e hδ he hc hec B hB D).region p =
      (fun z => δ p • rotation (e p) z) '' CenterCell.box (B p) D := rfl

theorem later_region (R γ : ℝ) (p : X) :
    (later δ e hδ he hc hec R γ).region p =
      (fun z => δ p • rotation (e p) z) '' StripSource.region γ R := rfl

theorem older_separation {B : X → ℝ} (hB : Continuous B) {D R : ℝ} (hD : 0 < D)
    (p : X) (hB' : 1 ≤ B p) {ζ y : Point} (hζ : ‖ζ‖ ≤ 2*R)
    (hy : y ∉ (older δ e hδ he hc hec B hB D).region p) :
    δ p * (D-2*R) / 2 < ‖δ p • rotation (e p) ζ - y‖ :=
  (older δ e hδ he hc hec B hB D).exterior_separation
    (le_mul_of_one_le_right hD.le hB') le_rfl hζ hy

end Strip

end Gsqg.StripRegions

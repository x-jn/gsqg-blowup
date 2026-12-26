module

public import Gsqg.Plane.Recovery.Frames
public import Gsqg.Plane.Recovery.SpreadKernel

@[expose] public section

/-!
# Vertical spreading in the true moving plane

We take the union of the transported closed supports over the whole
observation interval. Every nonzero point of this union is the endpoint
of a path whose initial ordinate is bounded by the original packet width.
All estimates refer to the same physical inverse map.
-/

noncomputable section
namespace Gsqg.Plane.Recovery

open MeasureTheory Set Filter Real Gsqg.MovingFrame Gsqg.Spread Gsqg.TrajectoryBox
open scoped Real Topology

variable {S α w Q H C L D R : ℝ} {M : ℝ → Mat} {u : Velocity} {f : Field}
  {F : Frame S M}

namespace SpreadMotion

/-- Including the origin makes the height nonnegative even for a tracer
vanishing identically. -/
def occupied (h : Motion α S u) (F : Frame S M) (w : ℝ) (f : Field) : Set Point :=
  insert 0 (⋃ t : Icc (0:ℝ) S, tsupport (f ∘ h.Ψ t ∘ F.A w t))

variable (h : Motion α S u)

theorem mem_occupied (t : Icc (0:ℝ) S) (x : Point)
    (hx : f (h.Ψ t (F.A w t x)) ≠ 0) : x ∈ occupied h F w f :=
  mem_insert_of_mem _ (mem_iUnion.mpr ⟨t, subset_tsupport _ hx⟩)

theorem transported (hw : 0 < w) (hf : Continuous f) (hc : HasCompactSupport f)
    (F : Frame S M) (t : Icc (0:ℝ) S) :
    Continuous (f ∘ h.Ψ t ∘ F.A w t) ∧ HasCompactSupport (f ∘ h.Ψ t ∘ F.A w t) := by
  have hΦ : Continuous (h.Φ t) :=
    continuousOn_univ.mp (h.valid.forward.continuousOn.uncurry_left t.val t.property)
  have hΨ : Continuous (h.Ψ t) :=
    continuousOn_univ.mp (h.valid.backward.continuousOn.uncurry_left t.val t.property)
  refine ⟨hf.comp (hΨ.comp (F.A w t).continuous),
    HasCompactSupport.of_support_subset_isCompact
      (hc.isCompact.image ((F.B w t).continuous.comp hΦ)) ?_⟩
  intro z hz
  refine ⟨h.Ψ t (F.A w t z),subset_tsupport f hz,?_⟩
  rw [Function.comp_apply,h.valid.right t t.property _,F.B_A hw t.property]

/-- The inverse map gives the initial foot on the entire plane. Extend the
height estimate to boundary points by continuity in the terminal label. -/
theorem support_foot (F : Frame S M) (hw : 0 < w)
    (hs : ∀ y, f y ≠ 0 → |y.2| ≤ 5/4 * w)
    (t : Icc (0:ℝ) S) {x : Point} (hx : x ∈ tsupport (f ∘ h.Ψ t ∘ F.A w t)) :
    |(h.X F w t x 0).2| ≤ 5/4 := by
  have hc : Continuous (fun y => h.X F w t y 0) := continuousOn_univ.mp
    (ContinuousOn.uncurry_right 0 (left_mem_Icc.mpr h.positive.le)
      (h.continuous_X F hw t))
  refine closure_minimal (s := Function.support (f ∘ h.Ψ t ∘ F.A w t))
    ?_ (isClosed_le hc.snd.abs continuous_const) hx
  intro y hy
  have hn : f (w • h.X F w t y 0) ≠ 0 := by
    rw [h.initial_foot F hw,← h.back_eq t.property]
    exact hy
  have hh := hs _ hn
  change |w * (h.X F w t y 0).2| ≤ 5/4 * w at hh
  rw [abs_mul,abs_of_pos hw,mul_comm w] at hh
  exact le_of_mul_le_mul_right hh hw

theorem path (G : Control F u w Q H C L α)
    (hs : ∀ y, f y ≠ 0 → |y.2| ≤ 5/4 * w)
    {ρ : ℝ} (hmin : Q ^ (10/α) ≤ ρ) (hmax : ρ ≤ L)
    (t : Icc (0:ℝ) S) {x : Point}
    (hx : x ∈ tsupport (f ∘ h.Ψ t ∘ F.A w t)) (hρ : ‖x‖ ≤ ρ) :
    let z := h.X F w t x
    let y := fun r => (z r).2
    let V := fun r => (F.residual w u r (z r)).2
    y t = x.2 ∧ |y 0| ≤ 5/4 ∧ ContinuousOn y (Icc 0 t.val) ∧
      (∀ r ∈ Ioo 0 t.val, HasDerivAt y (V r) r) ∧ IntervalIntegrable V volume 0 t.val ∧
      ∀ r ∈ Icc 0 t.val, ‖z r‖ ≤ 2*Q^4*ρ := by
  let z := h.X F w t x
  let V := fun r => (F.residual w u r (z r)).2
  have ht : Icc (0:ℝ) t.val ⊆ Icc 0 S := Icc_subset_Icc_right t.property.2
  have hd (r : ℝ) (hr : r ∈ Icc 0 t.val) :
      HasDerivWithinAt (fun s => (z s).2) (V r) (Icc 0 t.val) r := by
    have hv := h.velocity F G.width t x (ht hr)
    simpa [Frame.drift,z,V] using (hv.hasFDerivWithinAt.snd.hasDerivWithinAt.mono ht)
  exact ⟨congrArg Prod.snd (h.terminal F G.width t x), support_foot h F G.width hs t hx,
    fun r hr => (hd r hr).continuousWithinAt,
    fun r hr => (hd r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2),
    ContinuousOn.intervalIntegrable_of_Icc t.property.1
      ((h.continuous_residual G t x).snd.mono ht),
    fun _ hr => h.norm_bound G hmin hmax t hρ hr⟩

/-- The shell iteration is driven by the actual residual in the moving
frame. The two convolution estimates are applied to the tracer at the
intermediate time on each individual trajectory. -/
theorem physical_recurrence (G : Control F u w Q H C L α) (hu : α < 1)
    (hR : 1 ≤ R) (hRL : R ≤ L)
    (hT : S ≤ Q^(1/10:ℝ)) (hD : 0 < D) (hK : SpreadKernel.Control α D)
    (hcost : 3 + 2 * cost α D ≤ Q^(11/90:ℝ))
    (hf : Continuous f) (hc : HasCompactSupport f) (hb : ∀ y, |f y| ≤ 1)
    (hs : ∀ y, f y ≠ 0 → |y.2| ≤ 5/4 * w)
    (hvelocity : ∀ t : Icc (0:ℝ) S, ∀ x : Point, ‖x‖ ≤ Q^5 * L →
      |(F.residual w u t x).2| ≤ 1 + 2*H *
        ‖Local.K α (f ∘ h.Ψ t ∘ F.A w t) x - Local.K α (f ∘ h.Ψ t ∘ F.A w t) 0‖) :
    ShellRecurrence (height (occupied h F w f)) α Q R := by
  have hU : 0 ∈ occupied h F w f := mem_insert _ _
  have hY (a : ℝ) (ha : 1 ≤ a) := height_spec hU (zero_le_one.trans ha)
  refine recurrence_of_paths (S := heights (occupied h F w f)) G.exponent hu
    (by linarith [G.large]) hR hT G.height G.heightMax hD.le hcost
    (fun a ha _ => (hY a ha).2.1) (fun a ha _ => (hY a ha).1) ?_
  rintro a ha ha' hmin _ ⟨z,hz,hza,rfl⟩
  rcases mem_insert_iff.mp hz with rfl | hz
  · refine ⟨0,left_mem_Icc.mpr h.positive.le,fun _ => 0,?_,?_⟩
    · norm_num
    · simp
  obtain ⟨t,ht⟩ := mem_iUnion.mp hz
  obtain ⟨hy,hy₀,hcont,hder,hint,hpath⟩ := path h G hs hmin (ha'.trans hRL) t ht hza
  refine ⟨t,t.property,_,(congrArg abs hy.symm).trans_le
    (vertical_integral t.property.1 hy₀ hcont hder hint),?_⟩
  intro r hr
  let s : Icc (0:ℝ) S := ⟨r,hr.1.le,hr.2.trans t.property.2⟩
  let x := h.X F w t z r
  let g := f ∘ h.Ψ s ∘ F.A w s
  have hx : ‖x‖ ≤ 2 * Q^4 * a := hpath r (Ioc_subset_Icc_self hr)
  have hdom : 2 * Q^4 * a ≤ Q^5 * L := by
    have hQ₂ : 2 ≤ Q := by linarith [G.large]
    have hL : a ≤ L := ha'.trans hRL
    rw [pow_succ' Q 4]
    gcongr
  obtain ⟨hg,hgc⟩ := transported h G.width hf hc F s
  have hgb (y : Point) : |g y| ≤ 1 := hb _
  have hv := hvelocity s x (hx.trans hdom)
  exact hK G.height hx hg hgc hgb hU (mem_occupied h s) hv

end SpreadMotion
end Gsqg.Plane.Recovery

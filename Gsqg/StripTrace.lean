module

public import Gsqg.StripProjection
public import Gsqg.HeatDivergence

@[expose] public section

/-!
# Parity and divergence of the unprojected field

For `ou:proj`, the old contribution is differentiated only off the excluded
rectangle. The moving error kernels and the regular kernel are smooth on
the whole relevant box. The trace calculation may disregard the one
integration point where the singular kernel decomposition is used.
-/

noncomputable section
open Set Filter Metric MeasureTheory Real
open scoped Topology ContDiff

namespace Gsqg.StripTrace
open MovingFrame StripRegions StripRemainder

variable {α C R D : ℝ} {ρ : ℝ → ℝ} {z : Point}
variable {X : Type*} [TopologicalSpace X]

def trace : Mat →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.apply ℝ Point (show Point from (1,0)))
  + (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.apply ℝ Point (show Point from (0,1)))

theorem trace_apply (A : Mat) : trace A = (A (1,0)).1 + (A (0,1)).2 := rfl

structure Free (f : Point → Point) (x : Point) : Prop where
  diff : DifferentiableAt ℝ f x
  zero : trace (fderiv ℝ f x) = 0

namespace Free
variable {f g : Point → Point} {x : Point}

theorem add (hf : Free f x) (hg : Free g x) : Free (f + g) x := by
  refine ⟨hf.diff.add hg.diff,?_⟩
  rw [fderiv_add hf.diff hg.diff,map_add,hf.zero,hg.zero,add_zero]

theorem sub (hf : Free f x) (hg : Free g x) : Free (f - g) x := by
  refine ⟨hf.diff.sub hg.diff,?_⟩
  rw [fderiv_sub hf.diff hg.diff,map_sub,hf.zero,hg.zero,sub_zero]

theorem smul (hf : Free f x) (c : ℝ) : Free (c • f) x := by
  have hd := hf.diff.hasFDerivAt.const_smul c
  exact ⟨hd.differentiableAt, by rw [hd.fderiv,map_smul,hf.zero,smul_zero]⟩

theorem linear {M : Mat} (hm : traceless M) : Free M x :=
  ⟨M.differentiableAt,by rw [M.hasFDerivAt.fderiv];exact hm⟩

theorem congr (hf : Free f x) (h : g =ᶠ[𝓝 x] f) : Free g x :=
  ⟨hf.diff.congr_of_eventuallyEq h,by rw [h.fderiv_eq,hf.zero]⟩

/-- Similarity by the full scaled frame, including the inverse δ. -/
theorem pull (N : Rect X) (p : X) (ζ : Point) (h : Free f (N.forward p ζ)) :
    Free (fun u => N.inverse p (f (N.forward p u))) ζ := by
  have hd := (N.inverse p).hasFDerivAt.comp ζ (h.diff.hasFDerivAt.comp ζ
    (N.forward p).hasFDerivAt)
  refine ⟨hd.differentiableAt,?_⟩
  change trace (fderiv ℝ (N.inverse p ∘ (f ∘ N.forward p)) ζ) = 0
  rw [hd.fderiv,trace_apply]
  let A := fderiv ℝ f (N.forward p ζ)
  have ht : traceless A := h.zero
  change (N.inverse p (A (N.forward p (1,0)))).1 +
    (N.inverse p (A (N.forward p (0,1)))).2 = 0
  have hc (w : Point) : N.inverse p (A (N.forward p w)) =
      transpose (N.e p) (A (rotation (N.e p) w)) := by
    change (N.δ p)⁻¹ • transpose (N.e p) (A (N.δ p • rotation (N.e p) w)) = _
    rw [map_smul,map_smul,inv_smul_smul₀ (N.pos p).ne']
  rw [hc,hc,conjugation ht,conjugation ht]
  simp

end Free

section Kernels

private def curl : (Point →L[ℝ] ℝ) →L[ℝ] Point :=
  (-(ContinuousLinearMap.apply ℝ ℝ (show Point from (0,1)))).prod
    (ContinuousLinearMap.apply ℝ ℝ (show Point from (1,0)))

theorem curl_free {G : Field} (hs : ContDiffAt ℝ ∞ G z) : Free (Kernel.velocity G) z := by
  have hd := curl.hasFDerivAt.comp z
    ((hs.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  change Free (curl ∘ fderiv ℝ G) z
  refine ⟨hd.differentiableAt,?_⟩
  rw [hd.fderiv,trace_apply]
  change -(fderiv ℝ (fderiv ℝ G) z (1,0) (0,1)) + fderiv ℝ (fderiv ℝ G) z (0,1) (1,0) = 0
  rw [hs.isSymmSndFDerivAt (by simp) (1,0) (0,1),neg_add_cancel]

private theorem no_lattice (hz : z ∈ HeatRegularity.box) (hn : z ≠ 0) : z ∉ range lattice := by
  rintro ⟨k,rfl⟩
  have hk : k ≠ 0 := by intro h; exact hn (by simp [h,lattice])
  apply HeatRegularity.image_ne hz (neg_ne_zero.mpr hk)
  ext <;> simp [lattice]

theorem torus_free (hα : 0 < α) (h1 : α < 1) (hz : z ∈ HeatRegularity.box) (hn : z ≠ 0) :
    Free (HeatVelocity.kernel α) z := by
  have hs : ContDiffAt ℝ ∞ (HeatVelocity.kernel α) z :=
    (HeatRegularity.component_smooth hα h1
      (show HeatBound.UnitDirection (0,-1) by simp [HeatBound.UnitDirection]) hz hn).prodMk
      (HeatRegularity.component_smooth hα h1
        (show HeatBound.UnitDirection (1,0) by simp [HeatBound.UnitDirection]) hz hn)
  have hd := (hs.differentiableAt (by simp)).hasFDerivAt
  have h := HeatDivergence.divergence_zero hα h1 (no_lattice hz hn)
  unfold FourierDeriv.divergence at h
  rw [hd.fst.fderiv,hd.snd.fderiv] at h
  exact ⟨hd.differentiableAt,h⟩

theorem regular_free (hα : 0 < α) (h1 : α < 1) (hz : z ∈ HeatRegularity.box) (hn : z ≠ 0) :
    Free (HeatAnalytic.regular α) z := by
  have hp : Free (HeatAnalytic.plane α) z := curl_free (HeatCutoff.plane_smooth α hn)
  apply ((torus_free hα h1 hz hn).sub hp).congr
  filter_upwards [isOpen_ball.mem_nhds hz,eventually_ne_nhds hn] with y hy hy'
  rw [Pi.sub_apply,HeatAnalytic.kernel_eq hα h1 hy hy',add_sub_cancel_left]

theorem error_free (hα : 0 < α) (h1 : α < 1) (hc : HeatCutoff.Cutoff ρ C)
    (d : ℝ) (A : Mat) (hz : z ∈ HeatRegularity.box) (hn : z ≠ 0) :
    Free (error α ρ d A) z := by
  have hs : ContDiffAt ℝ ∞ (HeatCutoff.matrixPotential α ρ (d⁻¹ • A)) z :=
    (HeatCutoff.matrix_smooth hc α (d⁻¹ • A) hn).comp z (contDiffAt_const.prodMk contDiffAt_id)
  exact (torus_free hα h1 hz hn).sub (curl_free hs)

end Kernels


section Integral

def convolution (s : Set Point) (k : Point → Point) (f : Field) (x : Point) :=
  ∫ y in s, f y • k (x-y)

set_option maxHeartbeats 650000 in
theorem convolution_free {s K U V : Set Point} {x : Point} {k : Point → Point} {f : Field}
    (hK : IsCompact K) (hs : s ⊆ K) (ho : IsOpen V) (hx : x ∈ V)
    (hsub : ∀ z ∈ V, ∀ y ∈ K, z-y ∈ U)
    (hf : ContDiff ℝ ∞ f) (hk : ContDiffOn ℝ ∞ k U)
    (hfree : ∀ u ∈ U, u ≠ 0 → Free k u) :
    Free (convolution s k f) x := by
  let H := fun z y => f y • k (z-y)
  have hH : ContDiffOn ℝ 1 H.uncurry (V ×ˢ K) :=
    ((hf.of_le (by simp)).comp contDiff_snd).contDiffOn.smul
      ((hk.of_le (by simp)).comp (contDiffOn_fst.sub contDiffOn_snd)
        (fun q hq => hsub q.1 hq.1 q.2 hq.2))
  have hi : Integrable (fun y => fderiv ℝ (fun z => H z y) x) (volume.restrict s) := by
    have hH' : ContDiffOn ℝ (0+1) H.uncurry (V ×ˢ K) := by simpa using hH
    have hD := ContDiffOn.fderiv_left (f := H) (n := 0) ho hH'
    have hc : ContinuousOn (fun y => fderiv ℝ (fun z => H z y) x) K :=
      hD.continuousOn.comp (f := fun y : Point => (x,y))
        (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨hx,hy⟩)
    exact (hc.integrableOn_compact hK).mono_set hs
  have hd := hasFDerivAt_integral_of_contDiffOn (μ := volume) (f := H) (ho.mem_nhds hx)
    hK ((measure_mono hs).trans_lt hK.measure_lt_top).ne hs hH
  refine ⟨hd.differentiableAt,?_⟩
  change trace (fderiv ℝ (fun z => ∫ y in s, H z y) x) = _
  rw [hd.fderiv, ← trace.integral_comp_comm hi]
  have hPlane : (volume : Measure Point).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  have hn : ∀ᵐ y : Point, y ≠ x := by simp [ae_iff]
  have ha : ∀ᵐ y ∂volume.restrict s, y ∈ K :=
    ae_restrict_of_ae_restrict_of_subset hs (ae_restrict_mem hK.measurableSet)
  apply integral_eq_zero_of_ae
  filter_upwards [ha,ae_restrict_of_ae hn] with y hy hne
  have ht := hfree _ (hsub _ hx _ hy) (sub_ne_zero.mpr hne.symm)
  have hd' := (ht.diff.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y)).const_smul
    (f y)
  change trace (fderiv ℝ (f y • (k ∘ (fun z => id z - y))) x) = _
  rw [hd'.fderiv,map_smul]
  change f y • trace (fderiv ℝ k (x-y)) = 0
  rw [ht.zero,smul_zero]

private theorem sub_box {x y : Point} (hx : x ∈ ball (0 : Point) (π/2)) (hy : y ∈ cell) :
    x-y ∈ HeatRegularity.box := by
  rw [mem_ball_zero_iff] at hx
  rw [TorusKernel.cell_eq,mem_closedBall_zero_iff] at hy
  exact HeatRegularity.box_mem (by linarith [norm_sub_le x y])

theorem smooth_free {s : Set Point} {x : Point} {k : Point → Point} {f : Field}
    (hs : s ⊆ cell) (hx : ‖x‖ < π/2)
    (hf : ContDiff ℝ ∞ f) (hk : ContDiffOn ℝ ∞ k HeatRegularity.box)
    (hfree : ∀ u ∈ HeatRegularity.box, u ≠ 0 → Free k u) :
    Free (convolution s k f) x :=
  convolution_free (isCompact_Icc : IsCompact cell) hs isOpen_ball (mem_ball_zero_iff.mpr hx)
    (fun _ hx _ hy => sub_box hx hy) hf hk hfree

/-- The kernel is required to be smooth only on x minus the retained
integration region. The same positive gap works in a neighbourhood of x. -/
theorem outside_free {s : Set Point} {x : Point} {f : Field} {r : ℝ}
    (hα : 0 < α) (h1 : α < 1) (hs : s ⊆ cell) (hx : ‖x‖ < π/2)
    (hf : ContDiff ℝ ∞ f) (hr : 0 < r) (h : ∀ y ∈ s, r ≤ ‖x-y‖) :
    Free (convolution s (HeatVelocity.kernel α) f) x := by
  let K := cell ∩ {y : Point | r ≤ ‖x-y‖}
  let U := HeatRegularity.box ∩ {0}ᶜ
  let V := ball (0:Point) (π/2) ∩ ball x r
  have hK : IsCompact K := (isCompact_Icc : IsCompact cell).inter_right
    (isClosed_le continuous_const (continuous_const.sub continuous_id).norm)
  have hsub (z) (hz : z ∈ V) (y) (hy : y ∈ K) : z-y ∈ U := by
    refine ⟨sub_box hz.1 hy.1,sub_ne_zero.mpr ?_⟩
    rintro rfl
    have ht := mem_ball.mp hz.2
    rw [dist_comm,dist_eq_norm] at ht
    exact ht.not_ge hy.2
  refine convolution_free hK (fun y hy => ⟨hs hy,h y hy⟩) (isOpen_ball.inter isOpen_ball)
    ⟨mem_ball_zero_iff.mpr hx,mem_ball_self hr⟩ hsub hf ?_ ?_
  · exact (HeatRegularity.kernel_smooth hα h1).mono fun _ hz => no_lattice hz.1 hz.2
  · exact fun _ hz hn => torus_free hα h1 hz.1 hn

end Integral


section Parity

theorem error_odd (α : ℝ) (he : ∀ x, ρ (-x) = ρ x) (d : ℝ) (A : Mat) (x : Point) :
    error α ρ d A (-x) = -error α ρ d A x := by
  let G := HeatCutoff.matrixPotential α ρ (d⁻¹ • A)
  have h : (fun y => G ((-1:ℝ) • y)) = G := by
    funext y
    simp only [G,neg_one_smul,HeatCutoff.matrixPotential,map_neg,Prod.fst_neg,Prod.snd_neg,he,
      HeatAnalytic.planePotential,Kernel.radius,neg_sq]
  have hd := congrArg (fun g => fderiv ℝ g x) h
  rw [fderiv_comp_smul,neg_one_smul,neg_one_smul] at hd
  have hn := congrArg Neg.neg hd
  rw [neg_neg] at hn
  have hv : Kernel.velocity G (-x) = -Kernel.velocity G x := by
    ext <;> simp [Kernel.velocity,hn]
  change HeatVelocity.kernel α (-x) - Kernel.velocity G (-x) =
    -(HeatVelocity.kernel α x - Kernel.velocity G x)
  rw [hv,HeatVelocity.kernel_odd]
  abel

theorem convolution_odd {s : Set Point} {f : Field} {k : Point → Point}
    (hs : MeasurableSet s) (he : ∀ y, -y ∈ s ↔ y ∈ s)
    (hf : ∀ y, f (-y) = f y) (hk : ∀ y, k (-y) = -k y) (x : Point) :
    convolution s k f (-x) = -convolution s k f x := by
  let g := s.indicator (fun y : Point => f y • k (-x-y))
  have hg : (fun y => g (-y)) = -(s.indicator (fun y => f y • k (x-y))) := by
    funext y
    have hx : -x - -y = -(x-y) := by abel
    have hxk : k (-x - -y) = -k (x-y) := by rw [hx,hk]
    by_cases hy : y ∈ s
    · rw [Pi.neg_apply,indicator_of_mem hy]
      exact (indicator_of_mem ((he y).mpr hy) _).trans (by rw [hf,hxk,smul_neg])
    · rw [Pi.neg_apply,indicator_of_notMem hy,neg_zero]
      exact indicator_of_notMem (mt (he y).mp hy) _
  have hPlane : (volume : Measure Point).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  rw [convolution,convolution,← integral_indicator hs,← integral_indicator hs]
  change (∫ y, g y) = _
  rw [← integral_neg_eq_self g volume,hg]
  exact integral_neg _

theorem cell_even (y : Point) : -y ∈ cell ↔ y ∈ cell := by
  rw [TorusKernel.cell_eq,mem_closedBall_zero_iff,mem_closedBall_zero_iff,norm_neg]

end Parity


section Field
open StripSpace StripSpace.Parameters StripSource StripProjection
variable {a : Parameters} {T : ℝ} (v : Family a T) (j : ℕ)
  (M : a.space × Icc 0 T → Mat) (O N : Rect (a.space × Icc 0 T)) (d : ℝ)
  (p : a.space × Icc 0 T)

/-- The physical bracket before conjugation, with all five terms written
in the same convolution convention. -/
def bracket (ρ : ℝ → ℝ) : Point → Point :=
  convolution (cell \ O.region p) (HeatVelocity.kernel a.α) (v.centeredSum j p)
    - M p + a.amplitude p.1 (j+1) •
      convolution cell (error a.α ρ d (N.inverse p)) (v.strip (j+1) p)
    + convolution (cell \ N.region p) (error a.α ρ d (N.inverse p)) (v.tail (j+1) p)
    + convolution (cell ∩ N.region p) (HeatAnalytic.regular a.α) (v.tail (j+1) p)

theorem raw_eq (ρ : ℝ → ℝ) (h : O.forward p = N.forward p) :
    raw v j M O N ρ d p =
      fun ζ => N.inverse p (bracket v j M O N d p ρ (N.forward p ζ)) := by
  funext ζ
  rw [raw,StripExterior.exterior_eq,h]
  rfl

theorem bracket_odd (h1 : a.α < 1) (he : ∀ x, ρ (-x) = ρ x) (x : Point) :
    bracket v j M O N d p ρ (-x) = -bracket v j M O N d p ρ x := by
  have hc : MeasurableSet cell := measurableSet_Icc
  have hp (y) : v.centeredSum j p (-y) = v.centeredSum j p y := by
    simp only [Family.centeredSum,v.strip_even h1.le]
  have ho := convolution_odd (hc.diff (O.compact p).measurableSet)
    (fun y => by simp only [Set.mem_sdiff,cell_even,O.symm]) hp (HeatVelocity.kernel_odd a.α) x
  have k := error_odd a.α he d (N.inverse p)
  have hq := convolution_odd hc cell_even (v.strip_even h1.le (j+1) p) k x
  have ht := convolution_odd (hc.diff (N.compact p).measurableSet)
    (fun y => by simp only [Set.mem_sdiff,cell_even,N.symm]) (v.tail_even h1.le (j+1) p) k x
  have hu := convolution_odd (hc.inter (N.compact p).measurableSet)
    (fun y => by simp only [mem_inter_iff,cell_even,N.symm]) (v.tail_even h1.le (j+1) p)
    (HeatAnalytic.regular_odd a.α) x
  simp only [bracket,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,ho,hq,ht,hu,map_neg,smul_neg]
  abel

theorem raw_odd (h1 : a.α < 1) (he : ∀ x, ρ (-x) = ρ x)
    (h : O.forward p = N.forward p) (ζ : Point) :
    raw v j M O N ρ d p (-ζ) = -raw v j M O N ρ d p ζ := by
  simp only [raw_eq v j M O N d p ρ h,map_neg,bracket_odd v j M O N d p h1 he]

theorem bracket_free (hα : 0 < a.α) (h1 : a.α < 1) (ha : StripData.Conclusions a)
    (hc : HeatCutoff.Cutoff ρ C) (hm : traceless (M p))
    {x : Point} (hx : ‖x‖ < π/2)
    {r : ℝ} (hr : 0 < r) (hgap : ∀ y ∈ cell \ O.region p, r ≤ ‖x-y‖) :
    Free (bracket v j M O N d p ρ) x := by
  have ho := outside_free hα h1 sdiff_subset hx (StripMatrix.centered_smooth v j p).1 hr hgap
  have hk : ContDiffOn ℝ ∞ (error a.α ρ d (N.inverse p)) HeatRegularity.box :=
    (error_smooth hα h1 hc d).comp (f := fun y : Point => (N.inverse p,y))
      (contDiffOn_const.prodMk contDiffOn_id) (fun _ hy => ⟨mem_univ _,hy⟩)
  have hq := smooth_free (s := cell) (Subset.rfl) hx (StripMatrix.strip_smooth v (j+1) p).1
    hk (fun _ => error_free hα h1 hc d (N.inverse p))
  have hf := (tail_smooth v (j+1) ha p).1
  have ht := smooth_free (s := cell \ N.region p) sdiff_subset hx hf hk
    (fun _ => error_free hα h1 hc d (N.inverse p))
  have hu := smooth_free (s := cell ∩ N.region p) inter_subset_left hx hf
    (HeatAnalytic.regular_smooth hα h1) (fun _ => regular_free hα h1)
  exact ((((ho.sub (Free.linear hm)).add (hq.smul _)).add ht).add hu)

theorem raw_free (hα : 0 < a.α) (h1 : a.α < 1) (ha : StripData.Conclusions a)
    (hc : HeatCutoff.Cutoff ρ C) (hm : traceless (M p)) (h : O.forward p = N.forward p)
    (hr : 2*R < D) (hD : D ≤ O.r p ∧ D ≤ O.s p) (hs : 2*N.δ p*D ≤ π/2)
    {ζ : Point} (hζ : ζ ∈ Compactness.box R) :
    Free (raw v j M O N ρ d p) ζ := by
  have hn := mem_closedBall_zero_iff.mp hζ
  have hx : ‖N.forward p ζ‖ < π/2 :=
    (N.forward_norm p ζ).2.trans_lt ((mul_lt_mul_of_pos_left (hn.trans_lt hr)
      (mul_pos (by norm_num) (N.pos p))).trans_le hs)
  have hgap (y : Point) (hy : y ∈ cell \ O.region p) :
      O.δ p * (D - 2*R)/2 ≤ ‖N.forward p ζ - y‖ := by
    rw [← h]
    exact (O.exterior_separation hD.1 hD.2 hn hy.2).le
  have hp := div_pos (mul_pos (O.pos p) (sub_pos.mpr hr)) (by norm_num : (0:ℝ)<2)
  rw [raw_eq v j M O N d p ρ h]
  exact (bracket_free v j M O N d p hα h1 ha hc hm hx hp hgap).pull N p ζ

/-- For the physical field the mixed derivative estimates are the only
remaining part of (H3) needed to deactivate the projection. -/
theorem raw_admissible {D₀ C₀ : ℝ} (hα : 0 < a.α) (h1 : a.α < 1)
    (ha : StripData.Conclusions a) (hc : HeatCutoff.Cutoff ρ C)
    (he : ∀ x, ρ (-x) = ρ x) (hm : traceless (M p)) (h : O.forward p = N.forward p)
    (hr : 2*R < D) (hD : D ≤ O.r p ∧ D ≤ O.s p) (hs : 2*N.δ p*D ≤ π/2)
    (hb : ∀ w, ∀ ζ ∈ Compactness.box R,
      Kernel.radius (MixedDeriv.jet w (raw v j M O N ρ d p) ζ) ≤
        Compactness.fieldBounds a.α D₀ C₀ d w.length) :
    Admissible a.α D₀ C₀ d R (raw v j M O N ρ d p) :=
  ⟨hb,fun ζ _ => raw_odd v j M O N d p h1 he h ζ,
    fun _ hζ => (raw_free v j M O N d p hα h1 ha hc hm h hr hD hs hζ).zero⟩

end Field

end Gsqg.StripTrace

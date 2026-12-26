module

public import Gsqg.Plane.Recovery.FarIntegral
public import Gsqg.Plane.Recovery.FarSplit

@[expose] public section

/-!
# Moving observation coordinates for the plane remainder

The origin of the true frame has coordinate a in the reference frame.
Center the field at the true origin, then evaluate at Z-a. A moving mask
of the form y+a ∈ s becomes the fixed measurable set s after translation
of the integration variable.
-/

noncomputable section
open Set Filter Metric Real MeasureTheory
open scoped Topology ContDiff

namespace Gsqg.Plane.Recovery.Far

open MixedDeriv StripTrace

variable {α C d : ℝ} {ρ : ℝ → ℝ} {F : Point → Point}

def shifted (F : Point → Point) (a Z : Point) := F (Z-a) - F 0

theorem shifted_center (F : Point → Point) (a : Point) : shifted F a a = 0 := by
  simp [shifted]

theorem shifted_smooth (h : ContDiff ℝ ∞ F) (a : Point) : ContDiff ℝ ∞ (shifted F a) :=
  (h.comp (contDiff_id.sub contDiff_const)).sub contDiff_const

theorem shifted_free (h : ∀ z, Free F z) (a Z : Point) : Free (shifted F a) Z := by
  refine ⟨((h (Z-a)).diff.comp Z (differentiableAt_id.sub_const a)).sub_const _,?_⟩
  unfold shifted
  rw [fderiv_sub_const, fderiv_comp_sub]
  exact (h (Z-a)).zero

theorem jet_shifted (F : Point → Point) (a : Point) (i : Fin 2) (w : List (Fin 2)) :
    jet (i::w) (shifted F a) = fun Z => jet (i::w) F (Z-a) := by
  induction w generalizing i with
  | nil =>
    unfold shifted
    simp only [jet_cons,jet_nil,fderiv_sub_const,fderiv_comp_sub]
  | cons j w ih =>
    rw [jet_cons i,ih j]
    simp only [fderiv_comp_sub,jet_cons i]

def shiftedMask (s : Set Point) (a : Point) := (fun y => y+a) ⁻¹' s

theorem shiftedMask_measurable {s : Set Point} (hs : MeasurableSet s) (a : Point) :
    MeasurableSet (shiftedMask s a) :=
  hs.preimage (measurable_id.add measurable_const)

private theorem translate_mask (α : ℝ) (ρ : ℝ → ℝ) (d ν : ℝ) (s : Set Point) (a : Point)
    (f : Field) (Z : Point) :
    field α ρ d ν ((shiftedMask s a).indicator f) (Z-a) =
      field α ρ d ν (s.indicator (fun y => f (y-a))) Z := by
  let g (y : Point) := (shiftedMask s a).indicator f y • kernel α ρ d (Z-a-y)
  rw [field,field,Pi.smul_apply,Pi.smul_apply,Kernel.convolve_eq,Kernel.convolve_eq]
  apply congrArg (fun z : Point => ν • z)
  change (∫ y, g y) = _
  have : (volume : Measure Point).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  rw [← integral_sub_right_eq_self g a]
  apply integral_congr_ae
  filter_upwards with y
  have he : Z-a-(y-a) = Z-y := by abel
  have h : y-a ∈ shiftedMask s a ↔ y ∈ s := by simp [shiftedMask]
  unfold g
  by_cases hy : y ∈ s
  · rw [indicator_of_mem (h.mpr hy),indicator_of_mem hy,he]
  · rw [indicator_of_notMem (mt h.mp hy),indicator_of_notMem hy,zero_smul,zero_smul]

theorem shifted_field_eq (α : ℝ) (ρ : ℝ → ℝ) (d ν : ℝ) (s : Set Point) (a : Point)
    (f : Field) (Z : Point) :
    shifted (field α ρ d ν ((shiftedMask s a).indicator f)) a Z =
      field α ρ d ν (s.indicator (fun y => f (y-a))) Z -
      field α ρ d ν (s.indicator (fun y => f (y-a))) a := by
  rw [shifted,← translate_mask,← translate_mask,sub_self]

open scoped Pointwise in
theorem continuous_shifted_field {X : Type*} [TopologicalSpace X] {a : X → Point}
    {ν : X → ℝ} {f : X → Field} {K s : Set Point} {B : ℝ}
    (hc : HeatCutoff.Cutoff ρ C) (hd : 0 < d) (α : ℝ)
    (ha : Continuous a) (hb : ∀ p, ‖a p‖ ≤ B) (hν : Continuous ν)
    (hf : Continuous (fun p : X × Point => f p.1 p.2))
    (hK : IsCompact K) (hsub : ∀ p y, f p y ≠ 0 → y ∈ K) (hs : MeasurableSet s) :
    Continuous (fun p : X × Point =>
      shifted (field α ρ d (ν p.1) ((shiftedMask s (a p.1)).indicator (f p.1))) (a p.1) p.2) := by
  let g (p : X) (y : Point) := f p (y-a p)
  have hg : Continuous (fun p : X × Point => g p.1 p.2) :=
    hf.comp (continuous_fst.prodMk (continuous_snd.sub (ha.comp continuous_fst)))
  have hsup (p : X) (y : Point) (h : g p y ≠ 0) : y ∈ K + closedBall (0 : Point) B :=
    ⟨y-a p,hsub p _ h,a p,mem_closedBall_zero_iff.mpr (hb p),sub_add_cancel _ _⟩
  have h := continuous_field hc hd α hν hg (hK.add (isCompact_closedBall _ _)) hsup hs
  simp only [shifted_field_eq]
  exact h.sub (h.comp (continuous_fst.prodMk (ha.comp continuous_fst)))

end Gsqg.Plane.Recovery.Far

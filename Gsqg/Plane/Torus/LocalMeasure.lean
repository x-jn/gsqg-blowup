module

public import Gsqg.Plane.Torus.LocalIntegral

/-!
# The local supremum as a periodic essential supremum

The ball can meet a face of the fundamental cell. Pointwise control is
unchanged by passing to the essential supremum with respect to cell area,
including for observation points on these faces.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace Gsqg.Plane.Torus

open Local

def region (c : Point) (r : ℝ) : Set Point := cell ∩ {x | InBall c r x}

theorem region_open_cover (c : Point) (r : ℝ) : IsOpen {x | InBall c r x} := by
  have h : {x | InBall c r x} = ⋃ k : Mode, {x | ‖L (x-c-lattice k)‖ < r} := by
    ext
    simp only [mem_iUnion,mem_ofPred_eq,InBall]
  rw [h]
  exact isOpen_iUnion fun k => isOpen_lt (by fun_prop) continuous_const

theorem region_measurable (c : Point) (r : ℝ) : MeasurableSet (region c r) :=
  Gradient.cell_compact.measurableSet.inter (region_open_cover c r).measurableSet

theorem region_dense_interior (c : Point) (r : ℝ) :
    region c r ⊆ closure (interior (region c r)) := by
  have ho := region_open_cover c r
  rw [region,interior_inter,ho.interior_eq]
  intro x hx
  have hc : x ∈ closure (interior cell) := by rw [Gradient.cell_closure_interior]; exact hx.1
  refine mem_closure_iff.mpr ?_
  intro V hV hv
  obtain ⟨y,⟨hy,hy'⟩,hy''⟩ :=
    mem_closure_iff.mp hc (V ∩ {z | InBall c r z}) (hV.inter ho) ⟨hv,hx.2⟩
  exact ⟨y,hy,hy'',hy'⟩

def localGradient (c : Point) (r : ℝ) (f : Field) : ℝ≥0∞ :=
  eLpNorm (Gsqg.gradSize f) ⊤ (volume.restrict (region c r))

theorem gradInside_eq_localGradient {f : Field} (hf : SmoothPeriodic f) (c : Point) (r : ℝ) :
    gradInside c r f = localGradient c r f := by
  let F := fun x => ENNReal.ofReal (Gsqg.gradSize f x)
  let μ := volume.restrict (region c r)
  let M := essSup F μ
  have hc := Gradient.gradSize_continuous hf.1
  have hc' : ContinuousOn F (region c r) :=
    (ENNReal.continuous_ofReal.comp hc).continuousOn
  rw [localGradient,eLpNorm_exponent_top hc.aestronglyMeasurable,eLpNormEssSup]
  simp only [Real.eNorm_eq_ofReal (Gradient.gradSize_nonneg _ _)]
  change gradInside c r f = M
  refine le_antisymm ?_ (essSup_le_of_ae_le _ ?_)
  · have hae : (fun x => max (F x) M) =ᵐ[μ] fun _ => M := by
      filter_upwards [ENNReal.ae_le_essSup (μ := μ) F] with x hx
      exact max_eq_right hx
    have he := Measure.eqOn_of_ae_eq hae (hc'.sup (continuousOn_const (c := M)))
      continuousOn_const (region_dense_interior c r)
    exact iSup₂_le fun x hx => iSup_le fun hy => max_eq_right_iff.mp (he (x := x) ⟨hx,hy⟩)
  · filter_upwards [ae_restrict_mem (μ := volume) (region_measurable c r)] with x hx
    exact le_iSup₂_of_le x hx.1 (le_iSup_of_le hx.2 le_rfl)

end Gsqg.Plane.Torus

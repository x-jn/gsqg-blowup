module

public import Gsqg.Plane.Core.Terminal.Formula
public import Gsqg.Plane.Core.General.Packets.Waves
public import Gsqg.Plane.Core.General.Terminal.Regular

/-!
# The velocity gradient of a finite prefix in a moving frame

The translation velocity is constant in space. The absolute convolution
and its centered increment therefore give the same matrix. The scalar
and each directional derivative have convergent velocity integrals.
-/

@[expose] public section
noncomputable section

open Set Function MeasureTheory
open scoped ContDiff

namespace Gsqg.Plane.Core.Plan.Ready

open MovingFrame
open General (Space)

variable {p : Plan} {a : StripSpace.Parameters} {R σ C η T t : ℝ}
  {q : Field} {v Φ Ψ V : Velocity}
  (hr : p.Ready a) (hq : Seed R q) (hσ : 0 < σ) (x : Space p a) (n : ℕ)
  (hf : Motion T v Φ Ψ) (hV : General.Background C η T V) (ht : t ∈ Icc 0 T)
include hr hq hσ hf ht

theorem observe_absolute (z : Point) :
    let u := General.prefixField q σ x n ∘ Ψ t
    Integrable (fun y : E => u (z - Local.L.symm y) • kernel a.α y) ∧
      ∀ e : Point, Integrable
        (fun y : E => fderiv ℝ u (z - Local.L.symm y) e • kernel a.α y) := by
  obtain ⟨hs,hc⟩ := hr.prefix_transported hq hσ x n hf ht
  have hreg := Local.reg_compact 1 hs hc [] 1
  have h₀ : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  exact ⟨(hreg.base.input h₀).integrable hr.box.αpos hr.box.αlt z,
    fun e => ((hreg.directional e).base.input h₀).integrable hr.box.αpos hr.box.αlt z⟩

/-- The actual differential of the centered prefix plus the background.
The integrals are valid everywhere before the center is subtracted. -/
theorem observe_relative :
    observe a.α (General.prefixField q σ x n) Ψ V t =
      fderiv ℝ (relativeK a.α (General.prefixField q σ x n ∘ Ψ t) + V t) 0 := by
  let u : Velocity := fun s => relativeK a.α (General.prefixField q σ x n ∘ Ψ s) + V s
  have h : RelativeLaw a.α T (General.prefixField q σ x n) u V Ψ :=
    ⟨fun s hs z => (hr.observe_absolute hq hσ x n hf hs z).1,fun _ _ => rfl⟩
  exact (h.observe ht).symm

include hV

theorem observe_add :
    observe a.α (General.prefixField q σ x n) Ψ V t =
      fderiv ℝ (V t) 0 + fderiv ℝ (Local.K a.α (General.prefixField q σ x n ∘ Ψ t)) 0 := by
  obtain ⟨hs,hc⟩ := hr.prefix_transported hq hσ x n hf ht
  have hk := Terminal.K_smooth hr.box.αpos hr.box.αlt hs hc
  have hv := Terminal.slice_smooth hV.smooth ht
  rw [observe,fderiv_add (hk.differentiable (by simp) 0)
    (hv.differentiable (by simp) 0),add_comm]

theorem observe_traceless : traceless (observe a.α (General.prefixField q σ x n) Ψ V t) := by
  obtain ⟨hs,hc⟩ := hr.prefix_transported hq hσ x n hf ht
  have hk := Terminal.K_traceless hr.box.αpos hr.box.αlt hs hc 0
  have hv := hV.free _ ht 0
  rw [hr.observe_add hq hσ x n hf hV ht]
  have hadd (M N : Mat) (e : Point) : (M+N) e = M e + N e := rfl
  simp only [traceless,hadd,Prod.fst_add,Prod.snd_add] at hk hv ⊢
  linarith only [hk,hv]

/-- The reference shear and the measured matrix refer to the same
finite sum of physical waves. -/
theorem observe_sum :
    observe a.α (General.prefixField q σ x n) Ψ V t =
      fderiv ℝ (V t) 0 + ∑ i ∈ Finset.range (n+1),
        General.height σ x i • fderiv ℝ (Local.K a.α (General.wave q σ x i ∘ Ψ t)) 0 := by
  have hd (i : ℕ) (_ : i ∈ Finset.range (n+1)) :
      DifferentiableAt ℝ (General.height σ x i • Local.K a.α (General.wave q σ x i ∘ Ψ t)) 0 := by
    obtain ⟨hs,hc⟩ := hf.transported ht (hr.wave_smooth hq σ x i) (hr.wave_compact hq hσ x i)
    exact ((Terminal.K_smooth hr.box.αpos hr.box.αlt hs hc).differentiable (by simp) 0).const_smul _
  rw [hr.observe_add hq hσ x n hf hV ht,hr.prefixField_velocity hq hσ x n hf ht,
    fderiv_sum hd]
  refine congrArg (fderiv ℝ (V t) 0 + ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [fderiv_const_smul_field,Pi.smul_apply]

/-- One physical strip contributes precisely its own velocity gradient. -/
theorem observe_succ :
    observe a.α (General.prefixField q σ x (n+1)) Ψ V t =
      observe a.α (General.prefixField q σ x n) Ψ V t +
        General.amplitude x n • fderiv ℝ (Local.K a.α (General.packet x n ∘ Ψ t)) 0 := by
  rw [hr.observe_sum hq hσ x (n+1) hf hV ht,hr.observe_sum hq hσ x n hf hV ht,
    Finset.sum_range_succ,← add_assoc]
  rfl

end Gsqg.Plane.Core.Plan.Ready

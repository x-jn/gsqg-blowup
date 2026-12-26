module

public import Gsqg.Plane.Core.Terminal.Normalization
public import Gsqg.Plane.Core.Packets.Waves
public import Gsqg.Plane.Local.Divergence

/-!
# The physical matrix of a finite prefix

The differentiated velocity has zero trace. Both the velocity integral
and the integrals obtained by transferring a derivative to the scalar
are absolutely convergent at every observation point.
-/

@[expose] public section
noncomputable section

open Set Function MeasureTheory
open scoped ContDiff

namespace Gsqg.Plane.Core

open MovingFrame

variable {α R σ C η T t : ℝ} {q : Field} {v Φ Ψ V : Velocity}
  {a : StripSpace.Parameters}

theorem Terminal.K_traceless (ha : 0 < α) (hb : α < 1)
    (hs : ContDiff ℝ ∞ q) (hc : HasCompactSupport q) (z : Point) :
    traceless (fderiv ℝ (Local.K α q) z) := by
  let f : Data := (hc.comp_homeomorph Local.L.symm.toHomeomorph).toSchwartzMap
    (hs.comp Local.L.symm.contDiff)
  have he : Local.pull f = q := by
    funext y
    change q (Local.L.symm (Local.L y)) = q y
    rw [Local.L.symm_apply_apply]
  rw [← he]
  exact Local.K_divergence ha hb f z

namespace Box

variable (h : Box a) (hq : Seed R q) (hσ : 0 < σ)
  (x : a.enlarge.space) (n : ℕ) (hf : Flow T v Φ Ψ)
  (hV : Background C η T V) (ht : t ∈ Icc 0 T)
include h hq hσ hf ht

theorem prefix_transported :
    ContDiff ℝ ∞ (prefixField a q σ x n ∘ Ψ t) ∧
      HasCompactSupport (prefixField a q σ x n ∘ Ψ t) := by
  obtain ⟨hu,⟨S,hS,hs⟩,_⟩ := h.prefix_regular hq hσ
  exact hf.transported ht (hu x n)
    (HasCompactSupport.of_support_subset_isCompact hS (hs x n))

theorem observe_absolute (z : Point) :
    let u := prefixField a q σ x n ∘ Ψ t
    Integrable (fun y : E => u (z - Local.L.symm y) • kernel a.α y) ∧
      ∀ e : Point, Integrable
        (fun y : E => fderiv ℝ u (z - Local.L.symm y) e • kernel a.α y) := by
  obtain ⟨hs,hc⟩ := h.prefix_transported hq hσ x n hf ht
  have hreg := Local.reg_compact 1 hs hc [] 1
  have h₀ : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  exact ⟨(hreg.base.input h₀).integrable h.αpos h.αlt z,
    fun e => ((hreg.directional e).base.input h₀).integrable h.αpos h.αlt z⟩

include hV

theorem observe_add :
    observe a.α (prefixField a q σ x n) Ψ V t =
      fderiv ℝ (V t) 0 + fderiv ℝ (Local.K a.α (prefixField a q σ x n ∘ Ψ t)) 0 := by
  obtain ⟨hs,hc⟩ := h.prefix_transported hq hσ x n hf ht
  have hk := Terminal.K_smooth h.αpos h.αlt hs hc
  have hv := Terminal.slice_smooth hV.smooth ht
  rw [observe,fderiv_add (hk.differentiable (by simp) 0)
    (hv.differentiable (by simp) 0),add_comm]

theorem observe_traceless : traceless (observe a.α (prefixField a q σ x n) Ψ V t) := by
  obtain ⟨hs,hc⟩ := h.prefix_transported hq hσ x n hf ht
  have hk := Terminal.K_traceless h.αpos h.αlt hs hc 0
  have hv := hV.free _ ht 0
  rw [h.observe_add hq hσ x n hf hV ht]
  have hadd (M N : Mat) (e : Point) : (M+N) e = M e + N e := rfl
  simp only [traceless,hadd,Prod.fst_add,Prod.snd_add] at hk hv ⊢
  linarith only [hk,hv]

/-- The reference shear and the measured matrix refer to the same
finite sum of physical waves. -/
theorem observe_sum :
    observe a.α (prefixField a q σ x n) Ψ V t =
      fderiv ℝ (V t) 0 + ∑ i ∈ Finset.range (n+1),
        height a σ x i • fderiv ℝ (Local.K a.α (wave a q σ x i ∘ Ψ t)) 0 := by
  have hd (i : ℕ) (_ : i ∈ Finset.range (n+1)) :
      DifferentiableAt ℝ (height a σ x i • Local.K a.α (wave a q σ x i ∘ Ψ t)) 0 := by
    obtain ⟨hs,hc⟩ := hf.transported ht (h.wave_smooth hq σ x i) (h.wave_compact hq hσ x i)
    exact ((Terminal.K_smooth h.αpos h.αlt hs hc).differentiable (by simp) 0).const_smul _
  rw [h.observe_add hq hσ x n hf hV ht,h.prefixField_velocity hq hσ x n hf ht,
    fderiv_sum hd]
  refine congrArg (fderiv ℝ (V t) 0 + ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [fderiv_const_smul_field,Pi.smul_apply]

/-- One physical strip contributes precisely its own velocity gradient. -/
theorem observe_succ :
    observe a.α (prefixField a q σ x (n+1)) Ψ V t =
      observe a.α (prefixField a q σ x n) Ψ V t +
        a.amplitude x.val (n+1) • fderiv ℝ (Local.K a.α (packet a x n ∘ Ψ t)) 0 := by
  rw [h.observe_sum hq hσ x (n+1) hf hV ht,h.observe_sum hq hσ x n hf hV ht,
    Finset.sum_range_succ,← add_assoc]
  rfl

end Box

end Gsqg.Plane.Core

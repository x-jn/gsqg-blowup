module

public import Gsqg.Plane.Insertion.Options
public import Gsqg.Plane.Strong

/-!
# Recovering the short-lifetime and approximation statements
-/

@[expose] public section
noncomputable section

open Set
open scoped ENNReal

namespace Gsqg.Plane

variable {p : Bool} {α s β ε τ : ℝ} {g : Data}

theorem Early.short (h : Early α τ g) : Short α τ g := by
  obtain ⟨T,ht,hpos,heq,θ,u,hm,_⟩ := h
  exact ⟨heq.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hpos.trans ht)).mpr ht),θ,u,hm⟩

theorem JointSmall.bounds (h : JointSmall s β ε g) : Small s ε g ∧ HolderSmall β ε g := by
  obtain ⟨d,hd,hs,⟨F,hF,hf⟩,h₀,h₁⟩ := h
  have he : d < ε := by linarith
  exact ⟨⟨F,hF,hf.trans he⟩,fun x => (h₀ x).trans he,fun x y =>
    (h₁ x y).trans (mul_le_mul_of_nonneg_right he.le (Real.rpow_nonneg (norm_nonneg _) _))⟩

theorem atCenter_zero : AtCenter p 0 g ↔ Parity p g := by
  simp only [AtCenter,Spatial.Translation.EvenAt,zero_sub,zero_add,Parity,Central]

theorem PlacementResult.localB (hp : PlacementResult p) : LocalB p := by
  intro α ha hu f hf s β hs hb hl ε τ r he ht hr m
  obtain ⟨b,⟨_,_,hc,hsm,hend,_⟩,hk,hf',hm,_⟩ :=
    (hp α ha hu f 0 (atCenter_zero.mpr hf) univ isOpen_univ (mem_univ _)
      s β hs hb hl ε τ he ht).2.1 r hr m ∅
  exact ⟨b,atCenter_zero.mp hc,hk,hf',hm,hsm.bounds.1,hsm.bounds.2,hend.short⟩

theorem PlacementResult.jointC (hp : PlacementResult p) : JointC p := by
  intro α ha hu f hf s β hs hb hl ε τ K he ht hk
  obtain ⟨b,⟨_,_,hc,hsm,hend,_⟩,hg,_⟩ :=
    (hp α ha hu f 0 (atCenter_zero.mpr hf) univ isOpen_univ (mem_univ _)
      s β hs hb hl ε τ he ht).2.2 K hk
  exact ⟨b,atCenter_zero.mp hc,hg,hsm.bounds.1,hsm.bounds.2,hend.short⟩

end Gsqg.Plane

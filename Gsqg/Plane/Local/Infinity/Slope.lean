module

public import Gsqg.Plane.Local.Infinity.FirstTime

/-!
# A one-sided estimate at first contact

The comparison uses the norm of a map taking tangent vectors at the
contact point back to the earlier flow. Only the derivative of the
linear map enters, so no differentiability of the operator norm or of
the spatial weight is needed.
-/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology

namespace Gsqg.Plane.Local.Infinity

variable {A R U t s : ℝ} {F : ℝ → E →L[ℝ] E} {J : E →L[ℝ] E} {X : ℝ → E} {x : E}

private theorem slope_bound (hA : 0 ≤ A) (hs : s ∈ Ioo 0 t)
    (hw : 0 < weight A R t x) (hF₀ : F t = ContinuousLinearMap.id ℝ E)
    (hX : ‖X s - x‖ ≤ U * |s-t|)
    (h : weight A R s (X s) ≤ weight A R t x * ‖F s‖) :
    -slope (fun r : ℝ => Real.exp (-A*r)) t s * ‖x‖ ≤ U + weight A R t x * ‖slope F t s‖ := by
  have hh : weight A R s x ≤ weight A R t x * ‖F s‖ + U * (t-s) := by
    rw [abs_of_neg (sub_neg.mpr hs.2),neg_sub] at hX
    exact (weight_step hA hs.1.le x (X s)).trans (add_le_add h hX)
  have hd := norm_sub_norm_le (F s) (F t)
  rw [hF₀,ContinuousLinearMap.norm_id] at hd
  have hm := mul_le_mul_of_nonneg_left hd hw.le
  have hds : 0 < t-s := sub_pos.mpr hs.2
  rw [slope_def_field,slope_def_module,norm_smul,norm_inv,Real.norm_eq_abs,
    abs_of_neg (sub_neg.mpr hs.2),neg_sub,hF₀]
  rw [show s-t = -(t-s) by ring,div_neg,neg_neg]
  field_simp
  unfold weight at hh hm ⊢
  simp only [neg_mul] at hh hm ⊢
  linarith only [hh,hm]

theorem contact_slope (hA : 0 ≤ A) (ht : 0 < t)
    (hw : 0 < weight A R t x) (hF₀ : F t = ContinuousLinearMap.id ℝ E)
    (hF : HasDerivWithinAt F J (Icc 0 t) t)
    (hX : ∀ s ∈ Icc 0 t, ‖X s - x‖ ≤ U * |s-t|)
    (h : ∀ s ∈ Icc 0 t, weight A R s (X s) ≤ weight A R t x * ‖F s‖) :
    A*(weight A R t x + R) ≤ U + weight A R t x * ‖J‖ := by
  have hn : t ∉ Ioo 0 t := by simp
  have : NeBot (𝓝[Ioo 0 t] t) := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    rw [closure_Ioo ht.ne]
    exact right_mem_Icc.mpr ht.le
  have he : HasDerivWithinAt (fun r : ℝ => Real.exp (-A*r)) (Real.exp (-A*t) * (-A))
      (Ioo 0 t) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (-A)).exp.hasDerivWithinAt
  have hL := ((hasDerivWithinAt_iff_tendsto_slope' hn).mp he).neg.mul_const ‖x‖
  have hD := ((hasDerivWithinAt_iff_tendsto_slope' hn).mp (hF.mono Ioo_subset_Icc_self)).norm
  have hR := (hD.const_mul (weight A R t x)).const_add U
  have hle := le_of_tendsto_of_tendsto hL hR (by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact slope_bound hA hs hw hF₀ (hX _ (Ioo_subset_Icc_self hs)) (h _ (Ioo_subset_Icc_self hs)))
  exact le_trans (by unfold weight; linarith) hle

end Gsqg.Plane.Local.Infinity

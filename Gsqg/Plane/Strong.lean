module

public import Gsqg.Plane.Main
public import Gsqg.Plane.Insertion.Prescribe

/-!
# The planar theorems with simultaneous constraints

Here the quantitative continuation conclusion, both smallness conditions
and the extra constraints refer to a single witness. In the frequency
slice we use representatives to specify the condition also for negative
Sobolev orders.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace Gsqg.Plane

section Proofs

variable {α P τ : ℝ} {g : Data} {p : Bool}

theorem AtTime.breakdown (ha : 0 < α) (hu : α < 1) (hp : 0 < P)
    (hg : AtTime α P g) : Breakdown α P g := by
  obtain ⟨ht,θ,u,hm⟩ := hg
  obtain ⟨h1,hq,htop,_⟩ := Local.endpoint ha hu hp hm ht
  refine ⟨hp,ht,θ,u,hm,h1,hq,?_⟩
  simpa only [Local.gradSup_eq, ENNReal.toReal_ofReal (Local.grad_nonneg _)] using htop

theorem Short.early (ha : 0 < α) (hu : α < 1) (h : Short α τ g) : Early α τ g := by
  obtain ⟨ht,θ,u,hm⟩ := h
  have hfin := ht.trans ENNReal.ofReal_lt_top
  have hτ := ENNReal.ofReal_pos.mp (hm.positive.trans ht)
  have hp := ENNReal.toReal_pos hm.positive.ne' hfin.ne
  have htime := (ENNReal.ofReal_toReal hfin.ne).symm
  exact ⟨_,(ENNReal.ofReal_lt_ofReal_iff hτ).mp (htime.symm.trans_lt ht),
    AtTime.breakdown ha hu hp ⟨htime,θ,u,hm⟩⟩

theorem regularity : RegularityResult := by
  intro α ha hu
  have hc := Local.rateConstant_nonneg ha hu
  refine ⟨Local.rateConstant α + 1,by positivity,fun f =>
    ⟨Local.exists_maximal ha hu f,?_,?_⟩⟩
  · intro S
    constructor
    · rintro ⟨θ,u,hθ⟩
      exact ⟨hθ.positive,(Local.existsThrough_iff ha hu f hθ.positive).mp ⟨θ,u,hθ⟩⟩
    exact fun h => (Local.existsThrough_iff ha hu f h.1).mpr h.2
  intro T ht he
  refine ⟨AtTime.breakdown ha hu ht ⟨he,Local.exists_maximal ha hu _⟩,?_⟩
  intro θ u hm t h
  rw [Local.gradSup_eq, ENNReal.toReal_ofReal (Local.grad_nonneg _)]
  apply (Local.gradient_lower_rate ha hu ht hm he h.1 h.2).trans
  have hm0 : 0 ≤ SchwartzMap.seminorm ℝ 0 0 f := apply_nonneg _ _
  have hgt := Local.grad_nonneg (θ t)
  have htime := sub_pos.mpr h.2
  gcongr
  exact le_add_of_nonneg_right zero_le_one

theorem theoremA : PeakResult := by
  intro α ha hu P hp s β hs hb hl ε r he hr
  have hd : 0 < ε / 4 := by positivity
  obtain ⟨g,hg,hloc,hsm,hh,ht⟩ :=
    compact_peak.prescribe_small ha hu hs hb hl hd hp hr
  exact ⟨g,hg,hloc,⟨_,hd,by linarith,hsm,hh⟩,AtTime.breakdown ha hu hp ht⟩

theorem strictly_earlier {S : ℝ} {f b : Data}
    (ha : 0 < α) (hu : α < 1) (hS : ExistsThrough α f S)
    (h : Short α (min τ S) (f + b)) :
    b ≠ 0 ∧ lifetime α (f+b) < lifetime α f ∧ Early α τ (f+b) := by
  have hlt := (h.1.trans_le (ENNReal.ofReal_le_ofReal (min_le_right τ S))).trans_le
    (Local.closed_le_lifetime hS)
  refine ⟨?_,hlt,Short.early ha hu ⟨h.1.trans_le (ENNReal.ofReal_le_ofReal (min_le_left τ S)),h.2⟩⟩
  intro hzero
  rw [hzero,add_zero] at hlt
  exact lt_irrefl _ hlt

theorem LocalB.result (h : LocalB p) : MomentResult p := by
  intro α ha hu f hf s β hs hb hl ε τ r he ht hr m
  have hd : 0 < ε / 4 := by positivity
  obtain ⟨S,hS⟩ := Local.positive_iff.mp (Local.lifetime_pos ha hu f)
  obtain ⟨b,hp,hc,hloc,hm,hsm,hh,hshort⟩ :=
    h α ha hu f hf s β hs hb hl _ (min τ S) r hd (lt_min ht (Local.closed_positive hS)) hr m
  obtain ⟨hne,hlt,hear⟩ := strictly_earlier ha hu hS hshort
  exact ⟨b,hne,hlt,hp,hc,hloc,hm,⟨_,hd,by linarith,hsm,hh⟩,hear⟩

theorem JointC.result (h : JointC p) : GapResult p := by
  intro α ha hu f hf s β hs hb hl ε τ K he ht hk
  have hd : 0 < ε / 4 := by positivity
  obtain ⟨S,hS⟩ := Local.positive_iff.mp (Local.lifetime_pos ha hu f)
  obtain ⟨b,hp,hg,hsm,hh,hshort⟩ := h α ha hu f hf s β hs hb hl _ (min τ S) K hd (lt_min ht (Local.closed_positive hS)) hk
  obtain ⟨hne,hlt,hear⟩ := strictly_earlier ha hu hS hshort
  exact ⟨b,hne,hlt,hp,hg,Frequency.gap_moments hk hg,hg.preserves f,
    ⟨_,hd,by linarith,hsm,hh⟩,hear⟩

theorem prescribed_result (h : BStatement p) (hc : CStatement p) : PrescribedResult p := by
  intro α ha hu P hp s β hs hb hl ε he
  have hd : 0 < ε / 4 := by positivity
  constructor
  · intro r hr m
    obtain ⟨b,hb,hc,hloc,hm,hsm,hh,ht⟩ := h.prescribe_small ha hu hs hb hl hd hp hr m
    exact ⟨b,hb,hc,hloc,hm,⟨_,hd,by linarith,hsm,hh⟩,AtTime.breakdown ha hu hp ht⟩
  intro K hk
  obtain ⟨b,hb,hg,hm,hsm,hh,ht⟩ := hc.prescribe_small ha hu hs hb hl hd hp hk
  exact ⟨b,hb,hg,hm,⟨_,hd,by linarith,hsm,hh⟩,AtTime.breakdown ha hu hp ht⟩

theorem approximation_result (h : BStatement p) (hc : CStatement p) :
    ApproximationResult p := by
  intro α ha hu s hs τ ht F hF ε he
  constructor
  · obtain ⟨g,hp,hcpt,hshort,hclose⟩ :=
      compact_density_of_moments p h α ha hu s hs τ ht F hF ε he
    exact ⟨g,hp,hcpt,Short.early ha hu hshort,_,hsMap_represents _ _,hclose⟩
  intro K hk f₀ hpar hagree
  obtain ⟨g,hp,hshort,hgap,hclose⟩ := affine_density_of_frequency p hc
    α ha hu s hs τ ht K hk f₀ hpar F hF (agreesOnBand_angular.mpr hagree) ε he
  exact ⟨g,hp,Short.early ha hu hshort,hgap,_,hsMap_represents _ _,hclose⟩

theorem theoremB : MomentResult true := local_moments.result
theorem theoremC : GapResult true := joint_gap.result
theorem prescribed_even : PrescribedResult true := prescribed_result moments frequency_gap
theorem density_even : ApproximationResult true := approximation_result moments frequency_gap

end Proofs
end Gsqg.Plane

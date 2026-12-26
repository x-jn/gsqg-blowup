module

public import Gsqg.Plane.Insertion.Localized
public import Gsqg.Plane.GapMoments

/-!
# Prescribing lifetime with no background

This argument needs only a single finite-lifetime datum with the chosen
homogeneous constraints. Once its lifespan has been set, spatial
concentration preserves time while decreasing both subcritical norms.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology ENNReal

namespace Gsqg.Plane

open Spatial

variable {α β s ε τ r P c K : ℝ} {q : Data} {p : Bool}

def AtTime (α P : ℝ) (f : Data) : Prop :=
  lifetime α f = ENNReal.ofReal P ∧ ∃ θ u, Maximal α f θ u

namespace Insertion

theorem prescribed_concentration (ha : 0 < α) (hu : α < 1)
    (hs : s < 1+α) (hβ : 0 < β) (hl : β < α) (hε : 0 < ε)
    (ht : 0 < P) (hr : 0 < r) (hc : 0 < c) (K : ℝ)
    (hfin : lifetime α q < ⊤) (hex : ∃ θ u, Maximal α q θ u) :
    ∃ b : Data, AtTime α P b ∧ Small s ε b ∧ HolderSmall β ε b ∧
      (Peak q → Peak b) ∧ (∀ p, Parity p q → Parity p b) ∧
      (Gap c q → Gap K b) ∧ (∀ m, Moments m q → Moments m b) ∧
      (Compact q → Compact b ∧ tsupport (b : E → ℝ) ⊆ Metric.ball 0 r) := by
  obtain ⟨θ,u,hm⟩ := hex
  let N := (lifetime α q).toReal / P
  have hT := ENNReal.toReal_pos hm.positive.ne' hfin.ne
  have hn : 0 < N := div_pos hT ht
  obtain ⟨D,hD,hj⟩ := twoJets_of_data q
  obtain ⟨C,_,hC⟩ := compact_uniform (isCompact_singleton (x := q))
  have hsup : ∃ R : ℝ, Compact q → tsupport (q : E → ℝ) ⊆ Metric.ball 0 R := by
    by_cases hq : Compact q
    · obtain ⟨R,hR⟩ := (show IsCompact (tsupport (q : E → ℝ)) from hq).isBounded.subset_ball 0
      exact ⟨R,fun _ => hR⟩
    exact ⟨1,fun h => (hq h).elim⟩
  obtain ⟨R,hR⟩ := hsup
  obtain ⟨δ,hd',htest,hh,hδr⟩ :=
    ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)).and
      ((uniform_trials ha hu hs hn hε hc C K).and
        ((uniform_holder ha hu hβ hl hn hD hε).and (shrink_eventually hr R)))).exists
  have hd : 0 < δ := hd'
  obtain ⟨hsmall,hgap,hcomp,hmom,hpar⟩ := htest hd q (hC q (mem_singleton q))
  have hlife : lifetime α (scalar α hd q) = ENNReal.ofReal (lifetime α q).toReal :=
    (lifetime_scale hd α q).trans (ENNReal.ofReal_toReal hfin.ne).symm
  have htime : AtTime α P (perturb α N hd q) :=
    ⟨Amplitude.lifetime_prescribed hT ht hlife,_,_,Amplitude.maximal hn (maximal hd hm)⟩
  refine ⟨perturb α N hd q,htime,hsmall,hh hd q hj,?_,hpar,hgap,hmom,fun hq => ⟨hcomp hq,?_⟩⟩
  · exact fun hq => peak hq (mul_pos hn (Real.rpow_pos_of_pos hd α)) hd (perturb_apply α N hd q)
  · rw [perturb_eq]
    exact support_shrink hd (hR hq) hδr _

end Insertion

open Insertion

theorem AStatement.prescribe_small (h : AStatement) (ha : 0 < α) (hu : α < 1)
    (hs : s < 1+α) (hβ : 0 < β) (hl : β < α) (hε : 0 < ε) (ht : 0 < P) (hr : 0 < r) :
    ∃ b : Data, Peak b ∧ tsupport (b : E → ℝ) ⊆ Metric.ball 0 r ∧
      Small s ε b ∧ HolderSmall β ε b ∧ AtTime α P b := by
  obtain ⟨q,hq,he,hm⟩ := h α ha hu P ht
  obtain ⟨b,htime,hsob,hh,hpeak,_,_,_,hcompact⟩ :=
    prescribed_concentration ha hu hs hβ hl hε ht hr one_pos 1
      (he.trans_lt ENNReal.ofReal_lt_top) hm
  exact ⟨b,hpeak hq,(hcompact hq.compact).2,hsob,hh,htime⟩

theorem BStatement.prescribe_small (h : BStatement p) (ha : 0 < α) (hu : α < 1)
    (hs : s < 1+α) (hβ : 0 < β) (hl : β < α) (hε : 0 < ε)
    (ht : 0 < P) (hr : 0 < r) (m : ℕ) :
    ∃ b : Data, Parity p b ∧ Compact b ∧ tsupport (b : E → ℝ) ⊆ Metric.ball 0 r ∧
      Moments m b ∧ Small s ε b ∧ HolderSmall β ε b ∧ AtTime α P b := by
  obtain ⟨q,hq,hc,hm,_,hshort⟩ := h α ha hu 0 (fun _ _ => rfl) s hs 1 1 one_pos one_pos m
  rw [zero_add] at hshort
  obtain ⟨b,htime,hsob,hh,_,hpar,_,hmom,hcompact⟩ :=
    prescribed_concentration ha hu hs hβ hl hε ht hr one_pos 1
      (hshort.1.trans ENNReal.ofReal_lt_top) hshort.2
  exact ⟨b,hpar p hq,(hcompact hc).1,(hcompact hc).2,hmom m hm,hsob,hh,htime⟩

theorem CStatement.prescribe_small (h : CStatement p) (ha : 0 < α) (hu : α < 1)
    (hs : s < 1+α) (hβ : 0 < β) (hl : β < α) (hε : 0 < ε)
    (ht : 0 < P) (hk : 0 < K) :
    ∃ b : Data, Parity p b ∧ Gap K b ∧ (∀ m : ℕ, Moments m b) ∧
      Small s ε b ∧ HolderSmall β ε b ∧ AtTime α P b := by
  obtain ⟨q,hq,hg,_,hshort⟩ := h α ha hu 0 (fun _ _ => rfl) s hs 1 1 one_pos one_pos 1 one_pos
  rw [zero_add] at hshort
  obtain ⟨b,htime,hsob,hh,_,hpar,hgap,_⟩ :=
    prescribed_concentration ha hu hs hβ hl hε ht one_pos one_pos K
      (hshort.1.trans ENNReal.ofReal_lt_top) hshort.2
  exact ⟨b,hpar p hq,hgap hg,Frequency.gap_moments hk (hgap hg),hsob,hh,htime⟩

end Gsqg.Plane

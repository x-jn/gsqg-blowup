module

public import Gsqg.Plane.Insertion.Assemble

/-!
# Local support and simultaneous smallness

Keep track of the common support radius in the finite-moment construction.
The speed precedes the length, which will meet all the size restrictions
before we choose an individual datum.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology ENNReal

namespace Gsqg.Plane

namespace Insertion

open Spatial Exterior Core

variable {α β s ε τ r : ℝ} {f : Data} {p : Bool}

/-- The parameter c stands either for a support radius or for a frequency
radius. It is fixed before choosing the length δ. -/
def Controlled (p : Bool) (α : ℝ) (f : Data) (Q : ℝ → Data → Prop) : Prop :=
  ∃ T : ℝ, 0 < T ∧ ∃ᶠ N : ℝ in atTop, ∃ c : ℝ, 0 < c ∧
    ∃ D : ℝ, 0 < D ∧ ∃ᶠ δ : ℝ in 𝓝[>] 0, ∃ hd : 0 < δ, ∃ X : Set Data,
      (∀ q ∈ X, Parity p q ∧ Q c q ∧ TwoJets D q ∧ Small 2 D q ∧
        ∃ θ u, Maximal α (background α N hd f + q) θ u) ∧
      ¬ ∀ q ∈ X, ExistsThrough α (background α N hd f + q) T

theorem Controlled.concentrate {Q : ℝ → Data → Prop} (hi : Controlled p α f Q)
    (ha : 0 < α) (hu : α < 1) (hs : s < 1 + α) (hβ : 0 < β) (hl : β < α)
    (hε : 0 < ε) (ht : 0 < τ) (hr : 0 < r) (K : ℝ) :
    ∃ c : ℝ, ∃ q b : Data, Q c q ∧ Parity p b ∧
      Small s ε b ∧ HolderSmall β ε b ∧ Short α τ (f + b) ∧
      (Gap c q → Gap K b) ∧ (Compact q → Compact b) ∧
      (tsupport (q : E → ℝ) ⊆ Metric.ball 0 c → tsupport (b : E → ℝ) ⊆ Metric.ball 0 r) ∧
      (∀ m, Moments m q → Moments m b) := by
  obtain ⟨T,hT,hlarge⟩ := hi
  obtain ⟨N,⟨c,hc,D,hD,hsml⟩,hfast⟩ :=
    (hlarge.and_eventually (eventually_gt_atTop (T / τ))).exists
  have hn := (div_pos hT ht).trans hfast
  have htime : T < τ * N := by
    rw [mul_comm]
    exact (div_lt_iff₀ ht).mp hfast
  obtain ⟨δ,⟨hd,X,hX,hex⟩,htest,hh,hδr⟩ :=
    (hsml.and_eventually ((uniform_trials ha hu hs hn hε hc D K).and
      ((uniform_holder ha hu hβ hl hn hD hε).and (shrink_eventually hr c)))).exists
  have hadm (q : Data) (hq : q ∈ X) :=
    And.intro (htest hd q (hX q hq).2.2.2.1) (hh hd q (hX q hq).2.2.1)
  obtain ⟨q,hnq⟩ := not_forall.mp hex
  obtain ⟨hq,hbad⟩ := not_imp.mp hnq
  obtain ⟨hpar,hQ,_,_,θ,u,hm⟩ := hX q hq
  obtain ⟨⟨hsm,hgap,hcpt,hmom,hsym⟩,hholder⟩ := hadm q hq
  have hshort := Amplitude.short_of_no_through hT htime hm hbad
  refine ⟨c,q,perturb α N hd q,hQ,hsym p hpar,hsm,hholder,
    (short_restore hn hd).mpr hshort,hgap,hcpt,?_,hmom⟩
  intro hloc
  rw [perturb_eq]
  exact support_shrink hd hloc hδr _

theorem localB_of_inputs (h : Inputs) : LocalB true := by
  intro α ha hu f hf s β hs hβ hl ε τ r hε ht hr m
  obtain ⟨C,_,⟨A⟩,htr⟩ := h α ha hu
  let Q := fun c (q : Data) =>
    Compact q ∧ Moments m q ∧ tsupport (q : E → ℝ) ⊆ Metric.ball 0 c
  have hi : Controlled true α f Q :=
    ⟨A.T,A.positive,inner_controlled ha hu A htr (hf rfl) Q
      (fun _ _ _ hR hv hb => moment_trials_confined α hR hv hb m)⟩
  obtain ⟨_,q,b,⟨hc,hm,hloc⟩,hp,hsm,hh,ht',_,hcomp,hball,hmm⟩ :=
    hi.concentrate ha hu hs hβ hl hε ht hr 1
  exact ⟨b,hp,hcomp hc,hball hloc,hmm m hm,hsm,hh,ht'⟩

theorem jointC_of_inputs (h : Inputs) : JointC true := by
  intro α ha hu f hf s β hs hβ hl ε τ K hε ht _
  obtain ⟨C,_,⟨A⟩,htr⟩ := h α ha hu
  have hi : Controlled true α f Gap :=
    ⟨A.T,A.positive,inner_controlled ha hu A htr (hf rfl) Gap
      (fun _ _ _ hR hv hb => gap_trials α hR hv hb)⟩
  obtain ⟨_,q,b,hq,hp,hsm,hh,ht',hg,_⟩ :=
    hi.concentrate ha hu hs hβ hl hε ht one_pos K
  exact ⟨b,hp,hg hq,hsm,hh,ht'⟩

end Insertion

theorem LocalB.basic {p : Bool} (h : LocalB p) : BStatement p := by
  intro α ha hu f hf s hs ε τ hε ht m
  obtain ⟨b,hp,hc,_,hm,hsm,_,ht'⟩ :=
    h α ha hu f hf s _ hs (half_pos ha) (half_lt_self ha) ε τ 1 hε ht one_pos m
  exact ⟨b,hp,hc,hm,hsm,ht'⟩

theorem JointC.basic {p : Bool} (h : JointC p) : CStatement p := by
  intro α ha hu f hf s hs ε τ hε ht K hk
  obtain ⟨b,hp,hg,hsm,_,ht'⟩ :=
    h α ha hu f hf s _ hs (half_pos ha) (half_lt_self ha) ε τ K hε ht hk
  exact ⟨b,hp,hg,hsm,ht'⟩

end Gsqg.Plane

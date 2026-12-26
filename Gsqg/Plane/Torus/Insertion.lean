module

public import Gsqg.Plane.Torus.Transfer
public import Gsqg.Plane.Torus.Trials

/-!
# Local insertion with prescribed angular Fourier modes
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Real ENNReal ContDiff Topology

namespace Gsqg.Plane.Torus

open Local Exterior

variable {α β N δ τ ε s r : ℝ} {e : Bool} {f : Field} {F : Finset Mode}

theorem smooth_add {f g : Field} (hf : SmoothPeriodic f) (hg : SmoothPeriodic g) :
    SmoothPeriodic (f+g) :=
  ⟨hf.1.add hg.1, fun x k => by simp only [Pi.add_apply, hf.2 x k, hg.2 x k]⟩

theorem sym_add {f g : Field} (hf : Symmetry e f) (hg : Symmetry e g) :
    Symmetry e (f+g) := fun h x => by simp only [Pi.add_apply, hf h x, hg h x]

/-- Extension through the rescaled horizon fails for at least one member
of the actual corrected family, irrespective of the correction parameters. -/
theorem Site.obstruct (a : Site e α) (ha : 0 < α) (hu : α < 1)
    (hf : SmoothPeriodic f) (hp : Symmetry e f)
    (hn : 0 < N) (hd : 0 < δ) (q : Trials α a.R a.κ e F s β ε r N δ f a.A) :
    ∃ x, ¬ Gsqg.ExistsThrough α (f + q.b x) (a.T/N) := by
  by_contra! h
  have hc : Continuous fun p : a.X × Point => (f + q.b p.1) p.2 :=
    (hf.1.continuous.comp continuous_snd).add q.joint
  exact a.impossible (transfer ha hu hn hd a.large a.space a.temporal a.control
    a.continuous a.parity q.jp q.jg q.jj hc (fun x => sym_add hp (q.data x).symmetry)
    q.initial q.equation h)

theorem Site.short (a : Site e α) (ha : 0 < α) (hu : α < 1)
    (hf : SmoothPeriodic f) (hp : Symmetry e f) (hs : s < 1 + α)
    (hβ : 0 < β) (hl : β < α) (he : 0 < ε) (ht : 0 < τ) (hr : 0 < r) (F : Finset Mode) :
    ∃ b : Field, Candidate e F s β ε r b ∧
      0 < Gsqg.lifetime α (f+b) ∧ Gsqg.lifetime α (f+b) < ENNReal.ofReal τ := by
  have htr := trials ha hu a.control.radius a.control.tolerance hf hp hs hβ hl he hr F
    a.continuous a.parity a.bound a.support
  obtain ⟨N,hq,hN⟩ := (htr.and (eventually_gt_atTop (a.T/τ))).exists
  have hn : 0 < N := (div_pos a.time ht).trans hN
  have hN' : a.T/N < τ := (div_lt_iff₀ hn).mpr (by
    rw [mul_comm]
    exact (div_lt_iff₀ ht).mp hN)
  obtain ⟨δ,⟨q⟩,hδ⟩ := (hq.and self_mem_nhdsWithin).exists
  obtain ⟨x,hx⟩ := a.obstruct ha hu hf hp hn hδ q
  have hreg := smooth_add hf (q.data x).smooth
  obtain ⟨_,_,hm,_⟩ := Gsqg.LocalTheory.local_theory ha hu _ hreg
  refine ⟨q.b x,q.data x,hm.positive,?_⟩
  refine lt_of_le_of_lt (le_of_not_gt ?_) ((ENNReal.ofReal_lt_ofReal_iff ht).mpr hN')
  exact fun h => hx ((Gsqg.LocalTheory.closed_iff ha hu hreg (div_pos a.time hn)).mpr h)

theorem of_sites (h : ∀ α : ℝ, 0 < α → α < 1 → Nonempty (Site e α)) :
    LineStatement e := by
  intro α ha hu f hf hp s hs ε τ r he ht hr F
  obtain ⟨a⟩ := h α ha hu
  obtain ⟨b,hb,hl,ht'⟩ := a.short ha hu hf hp hs (half_pos ha) (half_lt_self ha) he ht hr F
  exact ⟨b,hb.smooth,hb.symmetry,hb.support,hb.lines,hb.amplitude,hb.summable,hb.small,hl,ht'⟩

theorem even_lines : LineStatement true := of_sites (fun _ ha hu => even_site ha hu)

theorem lines_of_general (h : Core.General.Statement) : LineStatement false :=
  of_sites (fun _ ha hu => moving_site h ha hu)

/-- Local insertion retaining the symmetry of an even periodic background. -/
theorem even : Statement true := even_lines.finite

/-- The same transfer applies to the general core with a moving material
center. All Fourier constraints still concern the initial perturbation. -/
theorem of_general (h : Core.General.Statement) : Statement false :=
  (lines_of_general h).finite

end Gsqg.Plane.Torus

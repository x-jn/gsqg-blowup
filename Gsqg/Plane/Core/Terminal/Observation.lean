module

public import Gsqg.Plane.Core.Terminal.Normalization
public import Gsqg.Plane.Recovery.OldStrip

/-!
# Continuity of the actual observations on the full trial space

At a fixed level, the common small plateau removes the kernel singularity.
Only values of the inverse maps enter the parameter topology.
-/

@[expose] public section
noncomputable section

open Set Function TopologicalSpace

namespace Gsqg.Plane.Core

open Terminal

variable {a : StripSpace.Parameters} {R σ C η T : ℝ} {q : Field}
  {f : a.enlarge.space → Field}

/-- The physical observation used in the frame recursion. -/
theorem Box.observe_continuous (h : Box a) (hq : Seed R q) (hσ : 0 < σ)
    (F : Family a.α C η T f) (n : ℕ) :
    Continuous fun p : a.enlarge.space × Icc (0 : ℝ) T =>
      observe a.α (prefixField a q σ p.1 n) (F.Ψ p.1) (F.V p.1) p.2 := by
  let : MetrizableSpace a.enlarge.space := h.data.metrizable
  obtain ⟨hg,hc,hb,r,hr,hp⟩ := normalized_data h hq hσ F n
  have hk := Recovery.Old.K_derivative_continuous h.αpos h.αlt hr hg hc hb hp
  have h₀ : Continuous (fun p => carried q σ F n p 0) :=
    (carried_continuous h hq hσ F n).comp (continuous_id.prodMk continuous_const)
  exact ((h₀.smul hk).add F.continuous_DV).congr fun p => (observe_restore h hq hσ F n p).symm

/-- Continuity of each matrix path on the closed time slab. -/
theorem Box.observe_on (h : Box a) (hq : Seed R q) (hσ : 0 < σ)
    (F : Family a.α C η T f) (x : a.enlarge.space) (n : ℕ) :
    ContinuousOn (observe a.α (prefixField a q σ x n) (F.Ψ x) (F.V x)) (Icc 0 T) := by
  have hp : Continuous fun t : Icc (0 : ℝ) T => (x,t) :=
    continuous_const.prodMk continuous_id
  have hc := (h.observe_continuous hq hσ F n).comp hp
  exact continuousOn_iff_continuous_domRestrict.mpr hc

end Gsqg.Plane.Core

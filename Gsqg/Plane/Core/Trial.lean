module

public import Gsqg.Plane.Core.Trial.Boxes
public import Gsqg.Plane.Core.Trial.Seed
public import Gsqg.Plane.Core.Packets.Tail

/-!
# The physical compact set used for the even core

Every trial consists of the same fixed first wave and the contracted
sum of all ordinary strips. An impossibility result for this exact family
in product coordinates suffices for the Euclidean core.
-/

@[expose] public section
noncomputable section

open Set
open scoped ContDiff

namespace Gsqg.Plane.Core.Box

variable {a : StripSpace.Parameters} {R σ : ℝ} {q : Field} (h : Box a)
include h

theorem trial_support (hq : Seed R q) (hσ : 0 < σ) (hu : σ ≤ 1)
    (x : a.enlarge.space) (z : Point) (hz : R ≤ ‖z‖) : trial a q σ x z = 0 :=
  hq.contracted_support hσ hu (h.rest_support x 0) a.α z hz

/-- The prescribed family in the topology and coordinates of the planar law. -/
theorem trial_data (hq : Seed R q) (hσ : 0 < σ) (hu : σ ≤ 1) :
    ∃ f : a.enlarge.space → Data, Continuous f ∧
      (∀ x, Local.pull (f x) = trial a q σ x) ∧
      (∀ x, Peak (f x)) ∧ (∀ x z, 3 * R ≤ ‖z‖ → f x z = 0) ∧
      ∀ x, f x 0 ∈ Icc (1 : ℝ) 2 :=
  hq.perturb_data h.αpos hσ hu (v := fun x => rest a x 0)
    (fun x => h.rest_smooth x 0) (h.rest_jets 0) (fun x => h.rest_support x 0)
    (fun x z => ⟨(h.rest_range x 0 z).1,h.rest_le_one x 0 z⟩)
    (fun x => h.rest_even x 0) h.rest_strict h.rest_flat

/-- Transfer the contradiction for the original physical family to the
core used by the insertion argument. -/
theorem evenCore (hq : Seed R q) (hσ : 0 < σ) (hu : σ ≤ 1) {T C η : ℝ}
    (hT : 0 < T) (hη : η ∈ Ioc (0 : ℝ) 1)
    (hfail : ¬ Nonempty (Family a.α C η T (trial a q σ))) :
    Nonempty (EvenCore a.α C) := by
  obtain ⟨f,hc,hf,hp,hs,h₀⟩ := h.trial_data hq hσ hu
  let : CompactSpace a.enlarge.space := isCompact_iff_compactSpace.mp h.data.compact
  let : TopologicalSpace.MetrizableSpace a.enlarge.space := h.data.metrizable
  let : Nonempty a.enlarge.space := h.data.nonempty.to_subtype
  refine ⟨{ T := T, R := R, η := η, positive := hT, large := hq.large, small := hη
            X := a.enlarge.space, f := f, continuous := hc, peak := hp,
            support := hs, center := h₀, impossible := ?_ }⟩
  rw [funext hf]
  exact hfail

end Gsqg.Plane.Core.Box

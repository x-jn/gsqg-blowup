module

public import Gsqg.Plane.Core.General.Trial.Seed
public import Gsqg.Plane.Core.General.Packets.Tail
public import Gsqg.Plane.Core.General.Compact

/-!
# The compact family for the moving-center core

The full planar packet sum is inserted into a fixed first wave.
Each trial is indexed by all three compact coordinates at every level.
Only the amplitude and planar profile enter its initial scalar.
-/

@[expose] public section
noncomputable section

open Set

namespace Gsqg.Plane.Core.General

variable {p : Plan} {a : StripSpace.Parameters} {R σ : ℝ} {q : Field}

theorem trial_support (hr : p.Ready a) (hq : Seed R q) (hσ : 0 < σ) (hu : σ ≤ 1)
    (x : Space p a) (z : Point) (hz : R ≤ ‖z‖) : trial q σ x z = 0 :=
  hq.contracted_support hσ hu (hr.rest_support x 0) a.α z hz

/-- The material trials give a continuous family of Euclidean Schwartz data. -/
theorem trial_data (hr : p.Ready a) (hq : Seed R q) (hσ : 0 < σ) (hu : σ ≤ 1) :
    ∃ f : Space p a → Data, Continuous f ∧
      (∀ x, Local.pull (f x) = trial q σ x) ∧
      (∀ x, Peak (f x)) ∧ (∀ x z, 3 * R ≤ ‖z‖ → f x z = 0) ∧
      ∀ x, f x 0 ∈ Icc (1 : ℝ) 2 :=
  perturb_data hq hr.box.αpos hσ hu (v := fun x : Space p a => rest x 0)
    (fun x => hr.rest_smooth x 0) (hr.rest_jets 0) (fun x => hr.rest_support x 0)
    (fun x => hr.rest_unit x 0) hr.rest_strict hr.rest_flat

/-- A contradiction for these physical trials gives the core needed for insertion. -/
theorem bundle (hr : p.Ready a) (hq : Seed R q) (hσ : 0 < σ) (hu : σ ≤ 1) {C η : ℝ}
    (hη : η ∈ Ioc (0 : ℝ) 1)
    (hfail : ¬ Nonempty (Family a.α C η p.T (trial q σ : Space p a → Field))) :
    Nonempty (Bundle a.α C) := by
  obtain ⟨f,hc,hf,hp,hs,h₀⟩ := trial_data hr hq hσ hu
  let : CompactSpace (Space p a) := hr.compact_space
  let : TopologicalSpace.MetrizableSpace (Space p a) := hr.metrizable_space
  let : Nonempty (Space p a) := hr.nonempty_space
  refine ⟨{ T := p.T, R := R, η := η, positive := hr.time, large := hq.large, small := hη
            X := Space p a, f := f, continuous := hc, peak := hp,
            support := hs, center := h₀, impossible := ?_ }⟩
  rw [funext hf]
  exact hfail

end Gsqg.Plane.Core.General

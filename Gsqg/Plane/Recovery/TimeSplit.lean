module

public import Gsqg.Plane.Core.Packets.Waves
public import Gsqg.Plane.Core.Terminal
public import Gsqg.Plane.Core.Zoom.Trial

/-!
# Velocity decomposition at an arbitrary physical level

Use the same inverse map in every summand. The identity is on the entire
plane and does not require either a plateau or a cutoff.
-/

@[expose] public section
noncomputable section

namespace Gsqg.Plane.Recovery.Time

open Set Core

variable {a : StripSpace.Parameters} {R σ S t : ℝ} {q : Field}
  {u Φ Ψ V : Velocity}

/-- Isolate all the later waves as one transported compact source. -/
theorem split (h : Box a) (hq : Seed R q) (hσ : 0 < σ)
    (x : a.enlarge.space) (n : ℕ) (flow : Flow S u Φ Ψ) (ht : t ∈ Icc 0 S)
    (law : u t = Local.K a.α ((scaledSeed a.α σ q + rest a x 0) ∘ Ψ t) + V t) :
    u t = Local.K a.α (prefixField a q σ x n ∘ Ψ t) +
      Local.K a.α (rest a x n ∘ Ψ t) + V t := by
  obtain ⟨hs,⟨s,hs',hsub⟩,_⟩ := h.prefix_regular hq hσ
  obtain ⟨hp,hp'⟩ := flow.transported ht (hs x n)
    (HasCompactSupport.of_support_subset_isCompact hs' (hsub x n))
  obtain ⟨hr,hr'⟩ := flow.transported ht (h.rest_smooth x n) (h.rest_compact x n)
  rw [law, h.prefixField_rest q σ x n]
  exact congrArg (fun w => w + V t) (Local.K_add h.αpos h.αlt
    (BddInput_of_compact hp.continuous hp') (BddInput_of_compact hr.continuous hr'))

/-- Split also the finite prefix into its individual physical waves. -/
theorem decomposition (h : Box a) (hq : Seed R q) (hσ : 0 < σ)
    (x : a.enlarge.space) (n : ℕ) (flow : Flow S u Φ Ψ) (ht : t ∈ Icc 0 S)
    (law : u t = Local.K a.α ((scaledSeed a.α σ q + rest a x 0) ∘ Ψ t) + V t) :
    u t = (∑ i ∈ Finset.range (n+1),
      height a σ x i • Local.K a.α (wave a q σ x i ∘ Ψ t)) +
      Local.K a.α (rest a x n ∘ Ψ t) + V t := by
  rw [split h hq hσ x n flow ht law, h.prefixField_velocity hq hσ x n flow ht]

end Gsqg.Plane.Recovery.Time

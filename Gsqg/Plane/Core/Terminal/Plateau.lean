module

public import Gsqg.Plane.Core.Terminal

/-!
# Simultaneous small plateaux of transported finite prefixes

For a fixed prefix length, the transported scalars have a common compact
support and are constant on a common disk around the origin. The radius
depends on the length. It is used for continuity of the observations
before recovery of the quantitative strip plateaux.
-/

@[expose] public section
noncomputable section

open Set Function Metric Filter
open scoped ContDiff Topology

namespace Gsqg.Plane.Core

variable {a : StripSpace.Parameters} {R σ C η T : ℝ} {q : Field}
  {f : a.enlarge.space → Field}

/-- Every fixed finite prefix is locally constant on a single neighborhood
valid for all parameters, although its central value can vary. -/
theorem Box.prefix_plateau (h : Box a) (hq : Seed R q) (σ : ℝ) (n : ℕ) :
    ∀ᶠ z in 𝓝 (0 : Point), ∀ x : a.enlarge.space,
      prefixField a q σ x n z = prefixField a q σ x n 0 := by
  induction n with
  | zero =>
    have ht : Tendsto (fun z : Point => σ • z) (𝓝 0) (𝓝 0) := by
      simpa using! (continuous_id.const_smul σ).tendsto (0 : Point)
    filter_upwards [ht.eventually hq.plateau] with z hz
    intro x
    simp [prefixField,scaledSeed,block,hz,hq.plateau.self_of_nhds]
  | succ n ih =>
    have hp : ∀ᶠ z in 𝓝 (0 : Point), ∀ x : a.enlarge.space, packet a x n z = 1 := by
      have h₁ := mul_pos (by norm_num : (0 : ℝ) < 1/2)
        (Plateau.horizontal_pos a.α (a.L n))
      have h₂ := mul_pos (by norm_num : (0 : ℝ) < 3/4)
        (show 0 < a.width n from Real.exp_pos _)
      filter_upwards [closedBall_mem_nhds 0 (lt_min h₁ h₂)] with z hz
      obtain ⟨hX,hY⟩ := le_min_iff.mp (mem_closedBall_zero_iff.mp hz)
      intro x
      exact h.packet_one x n z ((norm_fst_le z).trans hX) ((norm_snd_le z).trans hY)
    filter_upwards [ih,hp] with z hz hpz
    intro x
    simp only [prefixField,h.block_succ,hpz x,h.packet_zero,← add_assoc]
    exact congrArg (· + a.amplitude x.val (n+1) * 1) (hz x)

namespace Terminal

variable {α : ℝ} {v Φ Ψ : Velocity} {t : ℝ}

theorem inverse_zero (hv : Flow T v Φ Ψ) (ht : t ∈ Icc 0 T) : Ψ t 0 = 0 := by
  have h₀ : Φ t 0 = 0 := by
    have he := hv.forward_odd t ht 0
    rw [neg_zero] at he
    ext
    · have hh := congrArg Prod.fst he
      simp only [Prod.fst_neg] at hh
      change (Φ t 0).1 = 0
      linarith
    · have hh := congrArg Prod.snd he
      simp only [Prod.snd_neg] at hh
      change (Φ t 0).2 = 0
      linarith
  simpa only [h₀] using hv.left t ht 0

variable {X : Type} [TopologicalSpace X] {g : X → Field}

theorem joint (v : X → Velocity) (h : Joint T v) :
    Continuous fun p : (X × Icc (0 : ℝ) T) × Point => v p.1.1 p.1.2 p.2 :=
  Continuous.comp h (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))

/-- Transported support is contained in the image of the product compact
set of parameters, times and initial positions. -/
theorem uniform_support [CompactSpace X] (F : Family α C η T g) {u : X → Field}
    {K : Set Point} (hc : IsCompact K) (hs : ∀ x, support (u x) ⊆ K) :
    ∃ S : Set Point, IsCompact S ∧ ∀ p : X × Icc (0 : ℝ) T,
      support (u p.1 ∘ F.Ψ p.1 p.2) ⊆ S := by
  refine ⟨_,(isCompact_univ.prod hc).image (joint F.Φ F.continuous_Φ),fun p z hz => ?_⟩
  exact ⟨(p,F.Ψ p.1 p.2 z),⟨mem_univ _,hs p.1 hz⟩,(F.flow p.1).right _ p.2.property z⟩

/-- Only continuity of the inverse maps, with no derivative in a trial
parameter, enters the transport of the small common disk. -/
theorem uniform_plateau [CompactSpace X] (F : Family α C η T g) {u : X → Field}
    (h : ∀ᶠ z in 𝓝 (0 : Point), ∀ x, u x z = u x 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ p : X × Icc (0 : ℝ) T, ∀ z : Point, ‖z‖ ≤ r →
      u p.1 (F.Ψ p.1 p.2 z) = u p.1 (F.Ψ p.1 p.2 0) := by
  obtain ⟨U,hU,ho,h₀⟩ := _root_.mem_nhds_iff.mp h
  have hp : (univ : Set (X × Icc (0 : ℝ) T)) ×ˢ ({0} : Set Point) ⊆
      (fun p : (X × Icc (0 : ℝ) T) × Point => F.Ψ p.1.1 p.1.2 p.2) ⁻¹' U := by
    rintro ⟨⟨x,t⟩,z⟩ ⟨_,hz⟩
    change z = 0 at hz
    change F.Ψ x t z ∈ U
    rwa [hz,inverse_zero (F.flow x) t.property]
  obtain ⟨A,B,_,hB,hA,h₀B,hAB⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton
      (ho.preimage (joint F.Ψ F.continuous_Ψ)) hp
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp
    (hB.mem_nhds (h₀B (mem_singleton _)))
  refine ⟨r,hr,fun p z hz => ?_⟩
  rw [inverse_zero (F.flow p.1) p.2.property]
  exact hU (hAB (show (p,z) ∈ A ×ˢ B from
    ⟨hA (mem_univ _),hb (mem_closedBall_zero_iff.mpr hz)⟩)) p.1

end Terminal

end Gsqg.Plane.Core

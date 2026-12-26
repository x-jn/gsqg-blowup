module

public import Gsqg.Plane.Local.Endpoint
public import Gsqg.Plane.Local.EuclideanFlow

/-!
# Local theory for the planar equation

The theorem gives a single family of maximal paths for all real Schwartz
data. Its restriction to each open set of regular data has the continuity
properties used for the insertion arguments. Both data of a passive
transport problem can vary independently.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal Topology

namespace Gsqg.Plane.Local

/-- All data admitting a closed solution through the given time. -/
def regularSet (α S : ℝ) : Set Data := {g | ExistsThrough α g S}

/-- The conclusions of the local theory lemma in Section 8. The compact
sets for flow convergence can be arbitrary subsets of the Euclidean plane
with the indicated compactness proof. -/
theorem local_theory {α : ℝ} (ha : 0 < α) (hb : α < 1) :
    ∃ Θ : Data → ScalarPath, ∃ U : Data → VectorPath,
      (∀ f : Data, Maximal α f (Θ f) (U f)) ∧
      (∀ f : Data, ∀ S : ℝ, ExistsThrough α f S ↔
        0 < S ∧ ENNReal.ofReal S < lifetime α f) ∧
      (∀ f : Data, lifetime α f < ⊤ →
        (∫⁻ t in Ico 0 (lifetime α f).toReal, Amplitude.gradSup (Θ f t)) = ⊤) ∧
      ∀ S : ℝ, IsOpen (regularSet α S) ∧
      ∃ h : ∀ a : regularSet α S, Solves α a.val S (Θ a.val) (U a.val),
      Continuous (fun a : regularSet α S =>
        (⟨fun t => Θ a.val t.val, (h a).decay.domRestrict⟩ : C(Icc (0:ℝ) S, Data))) ∧
      (∀ a : regularSet α S, ∀ m : ℕ, ∀ ε > (0:ℝ), ∀ᶠ b in 𝓝 a,
        ∀ t ∈ Icc 0 S, ∀ x : E,
          ‖iteratedFDeriv ℝ m (U b.val t) x - iteratedFDeriv ℝ m (U a.val t) x‖ < ε) ∧
      (∀ a : regularSet α S, ∀ m : ℕ, ∀ K : Set E, IsCompact K → ∀ ε > (0:ℝ),
        ∀ᶠ b in 𝓝 a, ∀ t ∈ Icc 0 S, ∀ x ∈ K,
          ‖iteratedFDeriv ℝ m ((physical ha hb (h b)).forwardE t) x -
            iteratedFDeriv ℝ m ((physical ha hb (h a)).forwardE t) x‖ < ε ∧
          ‖iteratedFDeriv ℝ m ((physical ha hb (h b)).backwardE t) x -
            iteratedFDeriv ℝ m ((physical ha hb (h a)).backwardE t) x‖ < ε) ∧
      ∃ Ψ : (regularSet α S × Data) → C(Icc (0:ℝ) S, Data), Continuous Ψ ∧
        (∀ a t x, Ψ a t x = a.2 ((physical ha hb (h a.1)).backwardE t.val x)) ∧
        ∃ ψ : (regularSet α S × Data) → ScalarPath, (∀ a t, Ψ a t = ψ a t.val) ∧
        (∀ a, ψ a 0 = a.2) ∧
        (∀ a, ContDiffOn ℝ ∞ (fun p : ℝ × E => ψ a p.1 p.2) (Icc 0 S ×ˢ univ)) ∧
        (∀ a, ∀ t ∈ Icc 0 S, ∀ x : E, HasDerivWithinAt (fun r => ψ a r x)
          (-(fderiv ℝ (ψ a t : E → ℝ) x (U a.1.val t x))) (Icc 0 S) t) := by
  choose Θ U hm using exists_maximal ha hb
  refine ⟨Θ,U,hm,?_,fun f => gradient_blowup_of_finite ha hb (hm f),?_⟩
  · intro f S
    exact ⟨fun h => ⟨closed_positive h,(hm f).extendible S h⟩,
      fun h => ⟨_,_,(hm f).solves S h.1 h.2⟩⟩
  intro S
  have h (a : regularSet α S) : Solves α a.val S (Θ a.val) (U a.val) :=
    (hm a.val).solves S (closed_positive a.property) ((hm a.val).extendible S a.property)
  refine ⟨isOpen_existsThrough ha hb S,h,continuous_paths ha hb continuous_subtypeVal h,
    fun a m _ hε => uniform_velocity_derivatives ha hb continuous_subtypeVal h a m hε,
    fun a m _ hK _ hε => uniform_euclidean_flow_derivatives ha hb continuous_subtypeVal h a m hK hε,?_⟩
  exact continuous_passive_pullback ha hb (continuous_subtypeVal.comp continuous_fst)
    continuous_snd (fun a : regularSet α S × Data => h a.1)

end Gsqg.Plane.Local

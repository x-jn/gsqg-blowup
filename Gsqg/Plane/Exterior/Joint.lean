module

public import Gsqg.Plane.Exterior.Estimates
public import Gsqg.Plane.Exterior.InteriorContinuity

/-!
# Joint continuity for the parameter family

Compactness supplies a common scalar amplitude for dominated convergence.
The derivative at the origin can be read from the same integral on the
fixed exterior of a disk.
-/

@[expose] public section
noncomputable section

open Set TopologicalSpace

namespace Gsqg.Plane.Exterior
open Local

variable {X : Type} [TopologicalSpace X] {α R ε T D : ℝ}
  {F G J : X → Data} {u Φ Ψ : X → Velocity}

theorem continuous_shifted (hg : Continuous G) (hΨ : Core.Joint T Ψ) (y : E) :
    Continuous fun p : X × Icc (0:ℝ) T => shifted (G p.1) (Ψ p.1) p.2.val y := by
  have hy : Continuous fun p : X × Icc (0:ℝ) T => Ψ p.1 p.2.val (L.symm y) :=
    hΨ.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  exact (continuous_eval_data.comp
    ((hg.comp continuous_fst).prodMk (L.continuous.comp hy))).sub
    (continuous_eval_data.comp ((hg.comp continuous_fst).prodMk continuous_const))

variable [CompactSpace X] [FirstCountableTopology X]

theorem joint_component (ha : 0 < α) (hu : α < 1) (hg : Continuous G) (hΨ : Core.Joint T Ψ)
    (hm : ∀ x, Core.Motion T (u x) (Φ x) (Ψ x))
    (hz : ∀ x, ∀ t ∈ Icc 0 T, ∀ y, ‖y‖ ≤ 8 → shifted (G x) (Ψ x) t y = 0) :
    Core.Joint T (fun x t => inc α (shifted (G x) (Ψ x) t)) ∧
    Continuous fun p : X × Icc (0:ℝ) T =>
      fderiv ℝ (inc α (shifted (G p.1) (Ψ p.1) p.2.val)) 0 := by
  let H := fun p : X × Icc (0:ℝ) T => shifted (G p.1) (Ψ p.1) p.2.val
  obtain ⟨M,_,hb⟩ := data_uniform hg
  have he (p) : Measurable (H p) := measurable_shifted (hm p.1) p.2.property (G p.1)
  have hc (y) : Continuous (fun p => H p y) := continuous_shifted hg hΨ y
  have hb' (p y) : ‖H p y‖ ≤ M := hb p.1 _
  refine ⟨?_,continuous_inc_deriv ha hu hc he hb' (fun p => hz p.1 p.2 p.2.property)⟩
  exact (continuous_inc ha hu hc he hb').comp
    ((continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd)

theorem joint_exterior (ha : 0 < α) (hu : α < 1) (w : Window α R ε D T)
    (hg : Continuous G) (hj : Continuous J) (hΨ : Core.Joint T Ψ)
    (h : ∀ x, Dynamics α T (F x) (G x) (J x) (u x) (Φ x) (Ψ x))
    (hp : ∀ x, ∃ m l n k, Inputs α R ε (F x) (G x) (J x) m l n k) :
    Core.Joint T (fun x => exterior α (G x) (J x) (Ψ x)) ∧
    Continuous fun p : X × Icc (0:ℝ) T =>
      fderiv ℝ (exterior α (G p.1) (J p.1) (Ψ p.1) p.2.val) 0 := by
  have hm := fun x => (h x).flow
  obtain ⟨c₁,d₁⟩ := joint_component ha hu hg hΨ hm (by
    intro x t ht
    obtain ⟨_,_,_,_,a⟩ := hp x
    exact (a.vacuum ha hu w (h x) t ht).1)
  obtain ⟨c₂,d₂⟩ := joint_component ha hu hj hΨ hm (by
    intro x t ht
    obtain ⟨_,_,_,_,a⟩ := hp x
    exact (a.vacuum ha hu w (h x) t ht).2)
  unfold Core.Joint at c₁ c₂
  refine ⟨c₁.add c₂, (d₁.add d₂).congr ?_⟩
  intro p
  obtain ⟨_,_,_,_,a⟩ := hp p.1
  exact (a.field_deriv ha hu w (h p.1) p.2 p.2.property).symm

end Gsqg.Plane.Exterior

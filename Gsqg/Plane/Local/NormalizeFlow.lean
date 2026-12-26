module

public import Gsqg.Plane.Local.Separated
public import Gsqg.Plane.SobolevScaleTransfer

/-!
# Space, time and center changes for a complete material flow

Every transformation applies to the full solution. After conjugating
both particle maps, the two passive components have the same center and
the original spatial gap scaled by the length factor.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped ContDiff

namespace Gsqg.Plane.Local

open Spatial MomentCorrection

variable {α S N ρ r δ B t : ℝ} {F G f : Data} {x₀ : E}
    {θ : ScalarPath} {u : VectorPath}

def restoreAt (α N : ℝ) (hρ : 0 < ρ) (x₀ : E) : Data →L[ℝ] Data :=
  (shift x₀).comp (perturb α N hρ)

theorem restoreAt_apply (α N : ℝ) (hρ : 0 < ρ) (x₀ : E) (f : Data) (x : E) :
    restoreAt α N hρ x₀ f x = N * ρ ^ α * f (ρ⁻¹ • (x-x₀)) :=
  perturb_apply α N hρ f (x-x₀)

def normalizedVelocity (N ρ : ℝ) (x₀ : E) (u : VectorPath) : VectorPath :=
  fun t => vector ρ⁻¹ (N⁻¹ • Translation.vector (-x₀) (u (N⁻¹*t)))

theorem normalized_solves (hN : 0 < N) (hρ : 0 < ρ)
    (h : Solves α (restoreAt α N hρ x₀ f) S θ u) :
    ∃ ψ, Solves α f (S*N) ψ (normalizedVelocity N ρ x₀ u) := by
  have hi := Translation.solves_inverse (f := perturb α N hρ f) x₀ h
  exact ⟨_, Spatial.solves_inverse hρ (Amplitude.solves_inverse (f := scalar α hρ f) hN hi)⟩

theorem normalized_time (hN : 0 < N) (ht : t ∈ Icc 0 S) : N*t ∈ Icc 0 (S*N) :=
  ⟨mul_nonneg hN.le ht.1,(mul_le_mul_of_nonneg_left ht.2 hN.le).trans_eq (mul_comm _ _)⟩

theorem normalized_forward (hN : 0 < N) (hρ : 0 < ρ)
    (p : SmoothField S (pullVelocity u))
    (q : SmoothField (S*N) (pullVelocity (normalizedVelocity N ρ x₀ u)))
    (ht : t ∈ Icc 0 S) (y : E) :
    p.forwardE t (ρ • y + x₀) = ρ • q.forwardE (N*t) y + x₀ := by
  let X : ℝ → E := fun s => ρ • q.forwardE (N*s) y + x₀
  have hm : MapsTo (fun s => N*s) (Icc 0 S) (Icc 0 (S*N)) :=
    fun _ hs => normalized_time hN hs
  have hd (s : ℝ) (hs : s ∈ Icc 0 S) : HasDerivWithinAt X (u s (X s)) (Icc 0 S) s := by
    have hN' : HasDerivWithinAt (fun z => N*z) N (Icc 0 S) s := by
      simpa using ((hasDerivAt_id' s).const_mul N).hasDerivWithinAt (s := Icc 0 S)
    have hv := (q.forwardE_trajectory y (N*s) (hm hs)).scomp s hN' hm
    refine ((hv.const_smul ρ).add_const x₀).congr_deriv ?_
    simp only [normalizedVelocity,vector,Pi.smul_apply,Translation.vector,inv_inv,sub_neg_eq_add,
      inv_mul_cancel_left₀ hN.ne',X]
    rw [smul_comm N ρ⁻¹,smul_inv_smul₀ hN.ne',smul_inv_smul₀ hρ.ne']
  have hX : Transport.Trajectory S (pullVelocity u) (L.symm ∘ X) := by
    intro s hs
    refine (L.symm.hasFDerivAt.comp_hasDerivWithinAt s (hd s hs)).congr_deriv ?_
    simp only [pullVelocity,Function.comp_apply,L.apply_symm_apply]
    rfl
  have h₀ : p.forward 0 (L.symm (ρ • y + x₀)) = (L.symm ∘ X) 0 := by
    simp [p.forward_zero,X,q.forwardE_zero]
  have he := p.trajectory_unique (left_mem_Icc.mpr p.positive.le)
    (p.forward_trajectory _) hX h₀ ht
  exact (congrArg L he).trans (L.apply_symm_apply _)

theorem normalized_backward (hN : 0 < N) (hρ : 0 < ρ)
    (p : SmoothField S (pullVelocity u))
    (q : SmoothField (S*N) (pullVelocity (normalizedVelocity N ρ x₀ u)))
    (ht : t ∈ Icc 0 S) (x : E) :
    ρ⁻¹ • (p.backwardE t x - x₀) = q.backwardE (N*t) (ρ⁻¹ • (x-x₀)) := by
  have hi := normalized_forward hN hρ p q ht (q.backwardE (N*t) (ρ⁻¹ • (x-x₀)))
  rw [q.inverseE_right (N*t) _,smul_inv_smul₀ hρ.ne',sub_add_cancel] at hi
  rw [← hi,p.inverseE_left t _,add_sub_cancel_right,inv_smul_smul₀ hρ.ne']
  rw [hi]

end Gsqg.Plane.Local

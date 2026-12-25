module

public import Gsqg.WaveTame
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic

@[expose] public section

/-!
# Multilinearity of the nonlinear wave atoms (nl:Dn, nl:N6)

For each signed frequency tuple, the physical integral is complex
multilinear in the vertical jets. We use absolute integrability of the
individual kernels before adding integrals. At vertical order one the
tame estimate supplies continuity with an explicit operator bound.
Restriction of scalars gives the real maps used for the wave series.
-/

noncomputable section
open MeasureTheory Filter Function
open scoped Gsqg.GraphFront

namespace Gsqg.WaveKernel

open Weighted (Front both)
open WaveResolvent (Space)
open WaveBootstrap (weight)
open VerticalJet (coord)

variable (F : Front) (he : F.ε ≤ 1/10) {α : ℝ} (ha : 0 < α) (h1 : α < 1)
  (l : ℝ) (hl : 0 ≤ l) (m : ℕ) (hm : 1 ≤ m) {i : ℕ}

/-- Remove the updated slot before expanding its difference. -/
theorem integrand_update (α : ℝ) (t : Fin i → ℤ) (a : Fin i → Space F m)
    (j : Fin i) (v : Space F m) (y : ℝ) (z : ℝ × ℝ) :
    integrand F l m α t (update a j v) y z =
      kernel F α i y z * ((∏ p ∈ Finset.univ.erase j, diff F l m (t p) (a p) y z)
        * diff F l m (t j) v y z) := by
  unfold integrand
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), update_self]
  congr 2
  apply Finset.prod_congr rfl
  intro p hp
  rw [update_of_ne (Finset.mem_erase.mp hp).1]

theorem diff_smul (k : ℤ) (c : ℂ) (v : Space F m) (y : ℝ) (z : ℝ × ℝ) :
    diff F l m k (c • v) y z = c * diff F l m k v y z := by
  simp only [diff,value,map_smul,VerticalJet.rep_smul,Pi.smul_apply,smul_eq_mul]
  ring

theorem matrix_update_add (hi : 2 ≤ i) (t : Fin i → ℤ) (a : Fin i → Space F m)
    (j : Fin i) (u v : Space F m) :
    matrix F he ha h1 l hl m hm i t (update a j (u+v)) =
      matrix F he ha h1 l hl m hm i t (update a j u) +
      matrix F he ha h1 l hl m hm i t (update a j v) := by
  apply VerticalJet.coord_zero_injective _ _ (GraphFront.both_local F) (GraphFront.unique_diff F)
  apply ContinuousMap.ext
  intro y
  simp only [map_add,add_apply,matrix_apply F he ha h1 l hl m hm hi]
  rw [← integral_add (integrable F he ha h1 l hl m hm hi t (update a j u) y)
    (integrable F he ha h1 l hl m hm hi t (update a j v) y)]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by simp only [integrand_update,diff_add,mul_add]

theorem matrix_update_smul (hi : 2 ≤ i) (t : Fin i → ℤ) (a : Fin i → Space F m)
    (j : Fin i) (c : ℂ) (v : Space F m) :
    matrix F he ha h1 l hl m hm i t (update a j (c • v)) =
      c • matrix F he ha h1 l hl m hm i t (update a j v) := by
  apply VerticalJet.coord_zero_injective _ _ (GraphFront.both_local F) (GraphFront.unique_diff F)
  apply ContinuousMap.ext
  intro y
  simp only [map_smul,smul_apply,smul_eq_mul,matrix_apply F he ha h1 l hl m hm hi]
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  simp only [integrand_update,diff_smul]
  ring

/-- The algebraic identity holds at every positive vertical order. -/
def atomLinear (i : ℕ) (hi : 2 ≤ i) (t : Fin i → ℤ) :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin i => Space F m) (Space F m) :=
  MultilinearMap.mk' (matrix F he ha h1 l hl m hm i t)
    (matrix_update_add F he ha h1 l hl m hm hi t)
    (matrix_update_smul F he ha h1 l hl m hm hi t)

@[simp] theorem atomLinear_apply (i : ℕ) (hi : 2 ≤ i) (t : Fin i → ℤ)
    (a : Fin i → Space F m) :
    atomLinear F he ha h1 l hl m hm i hi t a =
      matrix F he ha h1 l hl m hm i t a := rfl

/-- The input weights are fixed by the tuple. The output weight is at
least one, also for zero output. -/
def atomCost (α : ℝ) (t : Fin i → ℤ) : ℝ :=
  WaveTame.constant F α * ((i:ℝ)^2 * 8^i) * ∏ j, weight l (t j)

theorem atom_bound (hi : 2 ≤ i) (t : Fin i → ℤ) (a : Fin i → Space F 1) :
    ‖atomLinear F he ha h1 l hl 1 le_rfl i hi t a‖ ≤
      atomCost F l α t * ∏ j, ‖a j‖ := by
  have h := (WaveTame.atoms F he ha h1 l hl).estimate i hi t a
  have hw : 1 ≤ weight l (∑ j, t j) := by
    unfold weight
    exact le_add_of_nonneg_right (by positivity)
  rw [Finset.prod_mul_distrib, ← mul_assoc (WaveTame.constant F α * _)] at h
  exact (le_mul_of_one_le_left (norm_nonneg _) hw).trans h

def complexAtom (i : ℕ) (hi : 2 ≤ i) (t : Fin i → ℤ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin i => Space F 1) (Space F 1) :=
  (atomLinear F he ha h1 l hl 1 le_rfl i hi t).mkContinuous (atomCost F l α t)
    (atom_bound F he ha h1 l hl hi t)

def atomMap (i : ℕ) (hi : 2 ≤ i) (t : Fin i → ℤ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin i => Space F 1) (Space F 1) :=
  (complexAtom F he ha h1 l hl i hi t).restrictScalars ℝ

@[simp] theorem atomMap_apply (i : ℕ) (hi : 2 ≤ i) (t : Fin i → ℤ)
    (a : Fin i → Space F 1) :
    atomMap F he ha h1 l hl i hi t a =
      matrix F he ha h1 l hl 1 le_rfl i t a := rfl

theorem atomMap_norm_le (i : ℕ) (hi : 2 ≤ i) (t : Fin i → ℤ) :
    ‖atomMap F he ha h1 l hl i hi t‖ ≤ atomCost F l α t := by
  have hn : 0 ≤ atomCost F l α t :=
    mul_nonneg (mul_nonneg (WaveTame.constant_nonneg F α) (by positivity))
      (Finset.prod_nonneg (fun j _ => WaveBootstrap.weight_nonneg hl (t j)))
  exact ContinuousMultilinearMap.opNorm_le_bound hn (atom_bound F he ha h1 l hl hi t)

theorem multilinear (i : ℕ) (hi : 2 ≤ i) (t : Fin i → ℤ) :
    ∃ f : ContinuousMultilinearMap ℝ (fun _ : Fin i => Space F 1) (Space F 1),
      ∀ u, f u = matrix F he ha h1 l hl 1 le_rfl i t u :=
  ⟨atomMap F he ha h1 l hl i hi t, atomMap_apply F he ha h1 l hl i hi t⟩

end Gsqg.WaveKernel

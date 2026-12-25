module

public import Gsqg.WavePhase
public import Gsqg.WaveProjected
public import Gsqg.ModeIntegral

@[expose] public section

/-!
# The actual multimode kernel for the wave recursion (nl:N6)

For arity at least two use the full infinite-cutoff coefficient of
(nl:Dn), on signed integer modes, as a jet on both closed faces. The
degree-one term is separately represented by the frozen pencil, so that
the nonlinear forms of arities zero and one vanish. At each finite
degree all modal sums are finite. The output at frequency zero is
retained in the forms and in the source.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Gsqg.GraphFront
namespace Gsqg.WaveKernel

open Weighted (Front both)
open GraphFront (lower signed)
open VerticalJet (Jet coord component)
open WaveResolvent (Space Bounds)
open WaveCoefficients (Atoms Forms slots atomic Formal seed Coeff Q)
open Multilinear (phase strip)
open Compactness (rep rep_of_mem)

variable (F : Front) (he : F.ε ≤ 1/10) {α : ℝ} (ha : 0 < α) (h1 : α < 1)
  (l : ℝ) (hl : 0 ≤ l) (m : ℕ) (hm : 1 ≤ m) {i : ℕ}

/-- Constant profiles in the auxiliary frequency variable evaluate the
pointwise multiplier at any prescribed frequency tuple. -/
def family (hi : 2 ≤ i) (a : Fin i → Space F m) :
    ModeIntegral.Family (Fin i) (both F) m where
  α := α
  c := HeatKernel.coefficient α
  ε := F.ε
  lambda := l
  χ := fun _ => 1
  q := signed F
  A j _ := a j
  alpha_pos := ha
  alpha_lt := h1
  scale := hl
  small := F.small.1
  upper := he
  shape := KernelProfile.both_eq F
  nonneg := (HeatKernel.coefficient_pos ha h1).le
  card := by simpa
  order := hm
  cutoff := measurable_const
  cutoff_bound := fun _ => by simp
  regular := (GraphFront.smooth_signed F).of_le (by simp)
  support y hy := by simp [signed,Weighted.p,GraphFront.phi_out F hy]
  measurable _ := stronglyMeasurable_const

def matrix : Atoms (Space F m) := fun i t a =>
  if hi : 2 ≤ i then
    (family F he ha h1 l hl m hm hi a).coefficientJet 0 (fun j => (t j:ℝ))
  else 0

def forms : Forms (Space F m) := atomic (matrix F he ha h1 l hl m hm)

theorem matrix_eq (hi : 2 ≤ i) (t : Fin i → ℤ) (a : Fin i → Space F m) :
    matrix F he ha h1 l hl m hm i t a =
      (family F he ha h1 l hl m hm hi a).coefficientJet 0 (fun j => (t j:ℝ)) :=
  dite_eq_left hi

/-- A single coefficient and the factor appearing in the difference product. -/
def value (u : Space F m) := rep (coord (both F) m 0 u)

def diff (t : ℤ) (u : Space F m) (y : ℝ) (z : ℝ × ℝ) :=
  value F m u y - phase (-(l * (t:ℝ) * z.1)) * value F m u (y-z.2)

def kernel (α : ℝ) (i : ℕ) :=
  CauchyKernel.coefficient (i-1) α (HeatKernel.coefficient α) (fun _ => 1) (signed F)

def integrand (α : ℝ) (t : Fin i → ℤ) (a : Fin i → Space F m) (y : ℝ) (z : ℝ × ℝ) :=
  kernel F α i y z * ∏ j, diff F l m (t j) (a j) y z

/-- Identity with the plane kernel, retaining all coefficients and the
minus sign from the primitive expansion. -/
theorem matrix_apply (hi : 2 ≤ i) (t : Fin i → ℤ) (a : Fin i → Space F m)
    (y : both F) :
    coord (both F) m 0 (matrix F he ha h1 l hl m hm i t a) y =
      ∫ z, integrand F l m α t a y z ∂strip := by
  let P := family F he ha h1 l hl m hm hi a
  let k := fun j => (t j:ℝ)
  have h₀ : component (both F) m 0 = coord (both F) m 0 :=
    VerticalJet.component_eq _ _ (Nat.zero_le _)
  rw [matrix_eq F he ha h1 l hl m hm hi,← h₀,P.coefficientJet_apply (Nat.zero_le _),
    iteratedDerivWithin_zero, mul_zero, show phase 0 = 1 by simp [phase], one_mul]
  change Multilinear.mode
    (CauchyKernel.coefficient (Fintype.card (Fin i)-1) α (HeatKernel.coefficient α)
      (fun _ => 1) (signed F) y) l y
    (fun j _ => rep (component (both F) m 0 (a j))) k = _
  rw [Fintype.card_fin,h₀]
  rfl

include he ha h1 hl hm in
/-- Pointwise absolute integrability before the modal integration.
The two free indices and their derivative requirements are handled by
the control lemma for the actual vertical Leibniz formula. -/
theorem integrable (hi : 2 ≤ i) (t : Fin i → ℤ) (a : Fin i → Space F m)
    (y : both F) : Integrable (integrand F l m α t a y) strip := by
  let P := family F he ha h1 l hl m hm hi a
  let k := fun j => (t j:ℝ)
  let D := P.data k
  have h₀ : component (both F) m 0 = coord (both F) m 0 :=
    VerticalJet.component_eq _ _ (Nat.zero_le _)
  have hA : D.A 0 = fun j _ => value F m (a j) := by
    funext j s v
    change (ModeLeibniz.profile F.ε).indicator
      (iteratedDerivWithin 0 (rep (component (both F) m 0 (a j)))
        (ModeLeibniz.profile F.ε)) v = _
    rw [iteratedDerivWithin_zero,← KernelProfile.both_eq F,h₀]
    by_cases hv : v ∈ both F
    · rw [indicator_of_mem hv]
      rfl
    rw [indicator_of_notMem hv,value,GraphExistence.rep_out _ hv]
  have hL : D.L 0 = kernel F α i := by
    rw [ModeLeibniz.Data.L, Pi.zero_apply, iteratedDeriv_zero, Fintype.card_fin]
    rfl
  obtain ⟨b,hb,h⟩ := D.control (a := 0) (by simp)
  have hy : (y:ℝ) ∈ ModeLeibniz.profile D.ε := (KernelProfile.both_eq F).le y.property
  have hI := (h y hy).1
  rw [hL,hA] at hI
  apply hI.congr
  refine Eventually.of_forall fun z => ?_
  change kernel F α i y z *
    ∏ j, Multilinear.delta l 0 y (fun _ => value F m (a j)) (t j) z = _
  simp only [Multilinear.delta_factored, mul_zero, show phase 0 = 1 by simp [phase],one_mul]
  rfl

theorem zero (i : ℕ) (hi : 2 ≤ i) (t : Fin i → ℤ) (a : Fin i → Space F m)
    (hz : ∃ j, a j = 0) : matrix F he ha h1 l hl m hm i t a = 0 := by
  obtain ⟨j,hj⟩ := hz
  apply VerticalJet.coord_zero_injective _ _ (GraphFront.both_local F) (GraphFront.unique_diff F)
  apply ContinuousMap.ext
  intro y
  rw [matrix_apply F he ha h1 l hl m hm hi, map_zero]
  have h : integrand F l m α t a y = 0 := by
    funext z
    unfold integrand
    rw [Finset.prod_eq_zero (Finset.mem_univ j),mul_zero]
    · rfl
    simp [diff,value,hj,VerticalJet.rep_zero]
  simp [h]

theorem diff_add (k : ℤ) (u v : Space F m) (y : ℝ) (z : ℝ × ℝ) :
    diff F l m k (u+v) y z = diff F l m k u y z + diff F l m k v y z := by
  simp only [diff,value,map_add,VerticalJet.rep_add,Pi.add_apply]
  ring

theorem pair (t : Fin 2 → ℤ) (u v : Space F m) (y : ℝ) (z : ℝ × ℝ) :
    integrand F l m α t (slots u v) y z = kernel F α 2 y z *
      (diff F l m (t 0) u y z * diff F l m (t 1) v y z) := by
  simp [integrand,Fin.prod_univ_two,slots]

theorem left (t : Fin 2 → ℤ) (u v z : Space F m) :
    matrix F he ha h1 l hl m hm 2 t (slots (u+v) z) =
    matrix F he ha h1 l hl m hm 2 t (slots u z) +
    matrix F he ha h1 l hl m hm 2 t (slots v z) := by
  apply VerticalJet.coord_zero_injective _ _ (GraphFront.both_local F) (GraphFront.unique_diff F)
  apply ContinuousMap.ext
  intro y
  simp only [map_add, add_apply, matrix_apply F he ha h1 l hl m hm le_rfl]
  rw [← integral_add (integrable F he ha h1 l hl m hm le_rfl t (slots u z) y)
    (integrable F he ha h1 l hl m hm le_rfl t (slots v z) y)]
  apply integral_congr_ae
  exact Eventually.of_forall fun w => by simp only [pair,diff_add,add_mul,mul_add]

theorem right (t : Fin 2 → ℤ) (u v z : Space F m) :
    matrix F he ha h1 l hl m hm 2 t (slots u (v+z)) =
    matrix F he ha h1 l hl m hm 2 t (slots u v) +
    matrix F he ha h1 l hl m hm 2 t (slots u z) := by
  apply VerticalJet.coord_zero_injective _ _ (GraphFront.both_local F) (GraphFront.unique_diff F)
  apply ContinuousMap.ext
  intro y
  simp only [map_add, add_apply, matrix_apply F he ha h1 l hl m hm le_rfl]
  rw [← integral_add (integrable F he ha h1 l hl m hm le_rfl t (slots u v) y)
    (integrable F he ha h1 l hl m hm le_rfl t (slots u z) y)]
  apply integral_congr_ae
  exact Eventually.of_forall fun w => by simp only [pair,diff_add,mul_add]

theorem adds : WaveCoefficients.AddsModes (forms F he ha h1 l hl m hm) :=
  WaveCoefficients.addsModes_of_sum _ (zero F he ha h1 l hl m hm) _ (fun _ _ _ _ => rfl)

end Gsqg.WaveKernel

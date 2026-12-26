module

public import Gsqg.LateQuadraticReality
public import Gsqg.Plane.RealStrip.LateLinearPotential

@[expose] public section

/-!
# Reality of the nonlinear potential on the late slab

The complete tuple of mixed frequencies is negated, including the atomic
components. The signed kernel and the cutoff remain real in each degree.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped ComplexConjugate Gsqg.GraphFront

namespace Gsqg.Plane.RealStrip.LateQuadraticReality
open Weighted (Front both)
open GraphFront (signed)
open VerticalJet (Jet domain)
open GraphIncrement (profile)
open Mixed (mixed)
open Multilinear (frequencies phase spectral mode)
open CauchyKernel (coefficient)
open KernelTaylor (modeTerm)
open KernelExpansion (form)
open Gsqg.LateQuadraticReality (invariant real_kernel phase_real)

set_option maxHeartbeats 650000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 90000

variable {F : Front} {χ : ℝ → ℝ} {α c L x y : ℝ} {j : ℕ}
    {f : ℝ → Jet (domain F.ε) 1}

def Paired {ε : ℝ} (g : ℝ → Jet (domain ε) 1) (k : ℝ) : Prop :=
  ∀ t, conj (profile (g (-k)) t) = profile (g k) t

theorem real_difference {ε : ℝ} {g : ℝ → Jet (domain ε) 1} {k : ℝ} (h : Paired g k)
    (L r y v : ℝ) :
    conj (profile (g (-k)) y - phase (-(L*(-k)*r)) * profile (g (-k)) (y-v)) =
      profile (g k) y - phase (-(L*k*r)) * profile (g k) (y-v) := by
  rw [map_sub,map_mul,h y,h (y-v),mul_neg,neg_mul,phase_real]

theorem real_mode (χ : ℝ → ℝ) (α c L x y : ℝ) {k : Fin (j+2) → ℝ}
    (hk : ∀ i, Paired f (k i)) :
    conj (modeTerm α c χ (signed F) L x y f j (-k)) =
      modeTerm α c χ (signed F) L x y f j k := by
  rw [modeTerm,modeTerm,spectral,spectral,map_mul]
  simp only [Pi.neg_apply,Finset.sum_neg_distrib,neg_mul,phase_real]
  refine congrArg (phase ((∑ i, k i)*x) * ·) ?_
  rw [mode,mode,← integral_conj]
  apply integral_congr_ae
  filter_upwards with z
  rw [map_mul,real_kernel,map_prod]
  refine congrArg (coefficient (j+1) α c χ (signed F) y z * ·) ?_
  exact Finset.prod_congr rfl fun i _ => real_difference (hk i) L z.1 y z.2

theorem form_symmetry (α c L x y : ℝ)
    (hf : ∀ᵐ k ∂mixed, Paired f k) (j : ℕ) :
    conj (form mixed α c χ (signed F) L x y f j) = form mixed α c χ (signed F) L x y f j := by
  let := invariant (j+2)
  have hk : ∀ᵐ k ∂frequencies (Fin (j+2)) mixed, ∀ i, Paired f (k i) :=
    ae_all_iff.mpr fun i =>
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin (j+2) => mixed) i).ae hf
  unfold form
  rw [← integral_conj]
  conv_lhs => rw [← integral_neg_eq_self]
  apply integral_congr_ae
  filter_upwards [hk] with k h
  exact real_mode χ α c L x y h

section Source
open LateQuadraticLimit (Input backward potential expression frozen)
open EarlySpectral (Scale)
open WaveTrace (Strip)
open LateSymbolLimit (clock)

variable {R T Λ l : ℝ} {u b v : Input (Scale R) F.ε}

theorem paired (hu : LateLinearPotential.Paired (backward (I := Scale R) F u)) (s : Scale R) :
    ∀ᵐ k ∂mixed, Paired (fun k => u k s) k := by
  filter_upwards [hu,LateQuadraticLimit.backward_ae (I := Scale R) F u,
    LateSpace.ae_neg (LateQuadraticLimit.backward_ae (I := Scale R) F u)] with k hk ha hb
  have h (t : ℝ) : WaveKernel.value F 1 (backward (I := Scale R) F u k s) t = profile (u k s) t := by
    rw [ha]
    exact congrFun (LateQuadraticLimit.value_symm F (u k s)) t
  have h' (t : ℝ) : WaveKernel.value F 1 (backward (I := Scale R) F u (-k) s) t = profile (u (-k) s) t := by
    rw [hb]
    exact congrFun (LateQuadraticLimit.value_symm F (u (-k) s)) t
  intro t
  change conj (profile (u (-k) s) t) = profile (u k s) t
  rw [← h' t,← h t,← WaveSymmetry.jet_apply,hk s]

theorem potential_symmetry (α : ℝ) (L : C(Scale R,ℝ))
    (hu : LateLinearPotential.Paired (backward (I := Scale R) F u)) (x : ℝ) (s : Scale R) (y : both F) :
    conj (potential F α χ L u x s y) = potential F α χ L u x s y := by
  unfold potential
  rw [Complex.conj_tsum]
  exact tsum_congr (form_symmetry (F := F) (χ := χ) α
    (HeatKernel.coefficient α) (L s) x y (paired hu s))

theorem symmetry (α d : ℝ) (w : Strip T R Λ l)
    (hu : LateLinearPotential.Paired (backward (I := Scale R) F u))
    (hb : LateLinearPotential.Paired (backward (I := Scale R) F b))
    (hv : LateLinearPotential.Paired (backward (I := Scale R) F v)) (x : ℝ) (s : Scale R) (y : both F) :
    conj (expression F α d w u b v x s y) = expression F α d w u b v x s y := by
  have hg := potential_symmetry (χ := fun r => GevreyBump.ρ (r/d)) α
    (clock w).val hu x s y
  have hs := potential_symmetry (χ := fun r => GevreyBump.ρ (r/d)) α
    (clock w).val hb x s y
  have hf := potential_symmetry (χ := fun _ => 1) α (frozen R l) hv x s y
  unfold expression
  rw [map_sub,map_sub,map_mul,Complex.conj_ofReal,hg,hs,hf]

end Source
end Gsqg.Plane.RealStrip.LateQuadraticReality

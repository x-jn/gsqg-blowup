module

public import Gsqg.UniformDecay
public import Gsqg.Rescale
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.LinearAlgebra.Basis.Fin

@[expose] public section

/-!
# Mixed differentiation up to the endpoints in ou:local

On a closed interval the time derivative is taken within the interval.
For periodic fields we can commute it with a spatial derivative by testing
each Fourier mode, where spatial differentiation multiplies by a constant.
The same argument then applies to every coordinate derivative.
-/

noncomputable section
open Set Module
open scoped ContDiff

namespace Gsqg.MixedDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Point → E}

/-- A word of coordinate derivatives, with the outermost one first. -/
def jet : List (Fin 2) → (Point → E) → (Point → E)
  | [], f => f
  | i :: w, f => fun x => fderiv ℝ (jet w f) x (Basis.finTwoProd ℝ i)

@[simp] theorem jet_nil (f : Point → E) : jet [] f = f := rfl

@[simp] theorem jet_cons (i : Fin 2) (w : List (Fin 2)) (f : Point → E) :
    jet (i :: w) f = fun x => fderiv ℝ (jet w f) x (Basis.finTwoProd ℝ i) := rfl

theorem jet_smooth (hf : ContDiff ℝ ∞ f) (w : List (Fin 2)) :
    ContDiff ℝ ∞ (jet w f) := by
  induction w with
  | nil => exact hf
  | cons i w ih =>
    exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem jet_periodic (hp : Periodic f) (w : List (Fin 2)) : Periodic (jet w f) := by
  induction w with
  | nil => exact hp
  | cons i w ih =>
    intro x k
    simp only [jet_cons, Quotient.periodic_fderiv ih x k]

theorem swap_spatial (hf : ContDiff ℝ ∞ f) (v u x : Point) :
    fderiv ℝ (fun y => fderiv ℝ f y v) x u = fderiv ℝ (fun y => fderiv ℝ f y u) x v := by
  have d := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  rw [fderiv_clm_apply d (differentiableAt_const _),
    fderiv_clm_apply d (differentiableAt_const _)]
  simpa using (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) u v

theorem jet_spatial (hf : ContDiff ℝ ∞ f) (w : List (Fin 2)) (v : Point) :
    jet w (fun x => fderiv ℝ f x v) = fun x => fderiv ℝ (jet w f) x v := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [jet_cons, ih, jet_cons]
    exact funext (swap_spatial (jet_smooth hf w) v _)

/-- The directional derivative has symbol i k⋅v with the unsqueezed angular frequencies. -/
theorem fourier_spatial {g : Field} (hg : SmoothPeriodic g) (v : Point) (k : Mode) :
    fourier (fun x => fderiv ℝ g x v) k =
      Complex.I * ((k.1 : ℂ) * v.1 + (k.2 : ℂ) * v.2) * fourier g k := by
  let a : Field := fun x => fderiv ℝ g x (1,0)
  let b : Field := fun x => fderiv ℝ g x (0,1)
  have h₁ : Continuous a := (Decay.smooth_periodic_deriv hg _).1.continuous
  have h₂ : Continuous b := (Decay.smooth_periodic_deriv hg _).1.continuous
  have h₃ : (fun x => fderiv ℝ g x v) =
      (fun x => (v.1 • a) x + (v.2 • b) x) := by
    funext x
    change fderiv ℝ g x v = v.1 • fderiv ℝ g x (1,0) + v.2 • fderiv ℝ g x (0,1)
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  have hg' : ContDiff ℝ 1 g := hg.1.of_le (by simp)
  rw [h₃, FourierDeriv.fourier_add (h₁.const_smul v.1) (h₂.const_smul v.2),
    Rescale.fourier_smul, Rescale.fourier_smul]
  unfold a b
  rw [FourierDeriv.fourier_fst hg' hg.2, FourierDeriv.fourier_snd hg' hg.2]
  ring

end Gsqg.MixedDeriv

namespace Gsqg.UniformDecay.Regular

open Gsqg.MixedDeriv
variable {S t : ℝ} {θ : Path}

/-- Directional differentiation commutes with time differentiation on the
whole closed interval. No derivatives of an extension are required. -/
theorem time_spatial (h : Regular S θ) (ht : t ∈ Icc 0 S) (x v : Point) :
    time S (spatial v θ) t x = fderiv ℝ (time S θ t) x v := by
  have h₁ := (h.spatial_reg v).time_reg.slice ht
  have h₂ := (h.time_reg.spatial_reg v).slice ht
  refine congrFun (FourierUnique.fourier_injective h₁.1.continuous h₂.1.continuous
    h₁.2 h₂.2 ?_) x
  intro k
  let z := Complex.I * ((k.1 : ℂ) * v.1 + (k.2 : ℂ) * v.2)
  have hd : HasDerivWithinAt (fun r => fourier (spatial v θ r) k)
      (z * fourier (time S θ t) k) (Icc 0 S) t :=
    ((h.coeff_deriv k ht).const_mul z).congr_of_mem
      (fun _ hr => fourier_spatial (h.slice hr) v k) ht
  have hu := uniqueDiffOn_Icc h.positive t ht
  exact (((h.spatial_reg v).coeff_deriv k ht).derivWithin hu).symm.trans
    ((hd.derivWithin hu).trans (fourier_spatial (h.time_reg.slice ht) v k).symm)

/-- Regularity of all coordinate jets without shrinking the interval. -/
theorem jet_reg (h : Regular S θ) (w : List (Fin 2)) :
    Regular S (fun t => jet w (θ t)) := by
  induction w with
  | nil => exact h
  | cons i w ih => exact ih.spatial_reg (Basis.finTwoProd ℝ i)

theorem time_jet (h : Regular S θ) (ht : t ∈ Icc 0 S) (w : List (Fin 2)) :
    time S (fun r => jet w (θ r)) t = jet w (time S θ t) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    funext x
    rw [jet_cons i w (time S θ t), ← ih]
    exact (h.jet_reg w).time_spatial ht x (Basis.finTwoProd ℝ i)

end Gsqg.UniformDecay.Regular

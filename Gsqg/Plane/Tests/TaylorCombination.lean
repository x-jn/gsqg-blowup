module

public import Gsqg.Plane.Statement
public import Mathlib.Analysis.Analytic.Constructions

/-!
# Linear combinations of real analytic tests

We use the same coefficients for the functions and their local expansions.
The degree-n coefficient map takes values in scalar functions on the plane,
by evaluating the n-linear term on the diagonal.
-/

@[expose] public section
noncomputable section

namespace Gsqg.Plane.Tests

variable {ι : Type} [Fintype ι]

def mix (φ : ι → E → ℝ) (c : ι → ℝ) : E → ℝ :=
  fun x => ∑ i, c i * φ i x

def series (p : ι → FormalMultilinearSeries ℝ E ℝ) (c : ι → ℝ) :
    FormalMultilinearSeries ℝ E ℝ :=
  ∑ i, c i • p i

def mixL (φ : ι → E → ℝ) : (ι → ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun := mix φ
  map_add' c d := by
    funext x
    simp only [mix, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a c := by
    funext x
    simp only [mix, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem mixL_apply (φ : ι → E → ℝ) (c : ι → ℝ) :
    mixL φ c = mix φ c := rfl

theorem mix_coordinate [DecidableEq ι] (φ : ι → E → ℝ) (i : ι) :
    mix φ (Pi.single i 1) = φ i := by
  funext x
  rw [mix, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, one_mul]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, zero_mul]
  · simp

theorem mix_hasSeries {φ : ι → E → ℝ} {p : ι → FormalMultilinearSeries ℝ E ℝ}
    (h : ∀ i, HasFPowerSeriesAt (φ i) (p i) 0) (c : ι → ℝ) :
    HasFPowerSeriesAt (mix φ c) (series p c) 0 := by
  classical
  have hs (s : Finset ι) :
      HasFPowerSeriesAt (∑ i ∈ s, c i • φ i) (∑ i ∈ s, c i • p i) 0 := by
    induction s using Finset.induction_on with
    | empty =>
      have hzero := hasFPowerSeriesAt_const (𝕜 := ℝ) (e := (0 : E)) (c := (0 : ℝ))
      simpa only [Finset.sum_empty, sub_self] using hzero.sub hzero
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact ((h i).const_smul (c := c i)).add ih
  have he : mix φ c = ∑ i, c i • φ i := by
    funext x
    simp only [mix, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [he]
  exact hs Finset.univ

theorem series_add (p : ι → FormalMultilinearSeries ℝ E ℝ) (c d : ι → ℝ) :
    series p (c + d) = series p c + series p d := by
  simp only [series, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem series_smul (p : ι → FormalMultilinearSeries ℝ E ℝ) (a : ℝ) (c : ι → ℝ) :
    series p (a • c) = a • series p c := by
  simp only [series, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

def diagonal (p : ι → FormalMultilinearSeries ℝ E ℝ) (n : ℕ) :
    (ι → ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun c x := series p c n (fun _ => x)
  map_add' c d := funext fun x =>
    congrArg (fun q : FormalMultilinearSeries ℝ E ℝ => q n (fun _ => x)) (series_add p c d)
  map_smul' a c := funext fun x =>
    congrArg (fun q : FormalMultilinearSeries ℝ E ℝ => q n (fun _ => x)) (series_smul p a c)

theorem diagonal_apply (p : ι → FormalMultilinearSeries ℝ E ℝ)
    (n : ℕ) (c : ι → ℝ) (x : E) :
    diagonal p n c x = series p c n (fun _ => x) := rfl

theorem diagonal_homogeneous (p : ι → FormalMultilinearSeries ℝ E ℝ)
    (n : ℕ) (c : ι → ℝ) (r : ℝ) (x : E) :
    diagonal p n c (r • x) = r ^ n * diagonal p n c x := by
  simpa only [diagonal_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    using (series p c n).map_smul_univ (fun _ => r) (fun _ => x)

theorem diagonal_continuous (p : ι → FormalMultilinearSeries ℝ E ℝ)
    (n : ℕ) (c : ι → ℝ) :
    Continuous (diagonal p n c) :=
  (series p c n).coe_continuous.comp
    (show Continuous (fun (x : E) (_ : Fin n) => x) from continuous_pi fun _ => continuous_id)

end Gsqg.Plane.Tests

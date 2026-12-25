module

public import Gsqg.Spec
public import Gsqg.Plateau
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.TangentCone.Real

@[expose] public section

/-!
# A semantic test for the initial data in `in:main`

A flat maximum can be strict on the torus. We construct an explicit smooth
example satisfying all the initial shape and normalization requirements.
Nothing in this example asserts a finite lifetime for the constructed datum.
-/

noncomputable section
open Set Real
open scoped ContDiff Topology

namespace Gsqg.DatumExample

/-- A smooth function vanishing on the negative half-line has zero Taylor
coefficients of every order at zero, including order zero. -/
theorem jet_zero_of_nonpos {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (h : ∀ t, t ≤ 0 → g t = 0) (n : ℕ) : iteratedFDeriv ℝ n g 0 = 0 := by
  have he : EqOn g 0 (Iic 0) := fun t ht => h t ht
  have hc : ContDiffAt ℝ n g 0 := (hg.of_le (by simp)).contDiffAt
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Iic 0) hc self_mem_Iic,
    iteratedFDerivWithin_congr he self_mem_Iic n, iteratedFDerivWithin_zero]
  rfl

/-- The chain rule at every order. Every summand contains a vanishing
Taylor coefficient of the outer function at the image of the base point. -/
theorem jet_zero_comp {g : ℝ → ℝ} {f : Field} (hg : ContDiff ℝ ∞ g)
    (hf : ContDiff ℝ ∞ f) {x : Point} (hx : f x = 0)
    (h : ∀ n, iteratedFDeriv ℝ n g 0 = 0) (n : ℕ) :
    iteratedFDeriv ℝ n (g ∘ f) x = 0 := by
  rw [iteratedFDeriv_comp hg.contDiffAt hf.contDiffAt (by simp), hx,
    FormalMultilinearSeries.taylorComp]
  apply Finset.sum_eq_zero
  intro c _
  ext v
  simp [ftaylorSeries, h]

/-- Nonnegative, with zero set the lattice of periods. -/
def phase (x : Point) : ℝ := (1 - cos x.1) + (1 - cos x.2)

theorem phase_smooth : ContDiff ℝ ∞ phase :=
  (contDiff_const.sub contDiff_fst.cos).add (contDiff_const.sub contDiff_snd.cos)

@[simp] theorem phase_zero : phase 0 = 0 := by simp [phase]

theorem phase_even (x : Point) : phase (-x) = phase x := by simp [phase]

theorem phase_periodic : Periodic phase := by
  intro x k
  simp only [phase, lattice, Prod.fst_add, Prod.snd_add, mul_comm (2 * π) (k.1 : ℝ),
    mul_comm (2 * π) (k.2 : ℝ), cos_add_int_mul_two_pi]

theorem phase_pos {x : Point} (hx : x ∉ range lattice) : 0 < phase x := by
  have h₁ := sub_nonneg.mpr (cos_le_one x.1)
  have h₂ := sub_nonneg.mpr (cos_le_one x.2)
  refine lt_of_le_of_ne (add_nonneg h₁ h₂) ?_
  intro he
  obtain ⟨hu, hv⟩ := (add_eq_zero_iff_of_nonneg h₁ h₂).mp he.symm
  obtain ⟨j, hj⟩ := (cos_eq_one_iff x.1).mp (sub_eq_zero.mp hu).symm
  obtain ⟨k, hk⟩ := (cos_eq_one_iff x.2).mp (sub_eq_zero.mp hv).symm
  exact hx ⟨(j,k), Prod.ext ((mul_comm _ _).trans hj) ((mul_comm _ _).trans hk)⟩

/-- Before normalization, the maximum equals zero. -/
def peak : Field := -(expNegInvGlue ∘ phase)

theorem peak_smooth : ContDiff ℝ ∞ peak :=
  (expNegInvGlue.contDiff.comp phase_smooth).neg

theorem peak_strict (x : Point) (hx : x ∉ range lattice) : peak x < peak 0 := by
  simpa only [peak, Pi.neg_apply, Function.comp_apply, phase_zero, expNegInvGlue.zero,
    neg_zero, neg_lt_zero] using expNegInvGlue.pos_of_pos (phase_pos hx)

theorem peak_flat (n : ℕ) : iteratedFDeriv ℝ n peak 0 = 0 := by
  have hg : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff
  rw [peak, iteratedFDeriv_neg_apply, jet_zero_comp hg phase_smooth phase_zero
    (jet_zero_of_nonpos hg fun _ ht => expNegInvGlue.zero_of_nonpos ht), neg_zero]

/-- The mean is taken in the same angular cell used by the Fourier law. -/
def exampleField : Field := fun x => peak x - mean peak

theorem example_datum : Datum exampleField where
  regular := by
    refine ⟨peak_smooth.sub contDiff_const, ?_⟩
    intro x k
    simp only [exampleField, peak, Pi.neg_apply, Function.comp_apply, phase_periodic x k]
  mean_zero := Plateau.mean_sub_mean peak_smooth.continuous
  even x := by simp only [exampleField, peak, Pi.neg_apply, Function.comp_apply, phase_even]
  strict x hx := (sub_lt_sub_iff_right (mean peak)).mpr (peak_strict x hx)
  flat n hn := by
    unfold exampleField
    rw [iteratedFDeriv_sub_const_apply hn, peak_flat]

theorem datum_nonempty : ∃ f, Datum f := ⟨exampleField, example_datum⟩

/-- Even though a datum is flat at the origin, it cannot have a plateau
there. This rules out a common plateau for all the summands of the witness. -/
theorem no_plateau {f : Field} (hf : Datum f) :
    ¬ ∀ᶠ x in 𝓝 (0 : Point), f x = f 0 := by
  intro he
  have ht : Filter.Tendsto (fun t : ℝ => (t, (0 : ℝ))) (𝓝 0) (𝓝 (0 : Point)) :=
    continuousAt_id.prodMk_nhds continuousAt_const
  obtain ⟨t, ht₀, hft, htπ⟩ := ((ht.eventually he).and (eventually_lt_nhds two_pi_pos)).exists_gt
  apply (hf.strict (t, 0) _).ne hft
  rintro ⟨k, hk⟩
  have hcos : cos t = 1 := (cos_eq_one_iff _).mpr ⟨k.1, (mul_comm _ _).trans (congrArg Prod.fst hk)⟩
  exact ht₀.ne' ((cos_eq_one_iff_of_lt_of_lt ((neg_neg_of_pos two_pi_pos).trans ht₀) htπ).mp hcos)

end Gsqg.DatumExample

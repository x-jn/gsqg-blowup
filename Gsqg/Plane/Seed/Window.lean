module

public import Gsqg.Plane.Seed.Cutoff
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Spatial bounds uniform in the initial cutoff radius

The scalar and all its derivatives are supported in the same rectangle.
Each fixed derivative order has a bound independent of the horizontal
radius. The L² cost is proportional to the square root of that radius.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff

namespace Gsqg.Plane.Seed

variable {δ B : ℝ} {q f : Field}

theorem taper_bound (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ δ ∈ Ioc (0:ℝ) 1, ∀ z : Point,
      ‖iteratedFDeriv ℝ k (fun x : Point => taper (δ * x.1)) z‖ ≤ M := by
  obtain ⟨M,hM,hm⟩ := taper.hasCompactSupport.exists_bound_iteratedFDeriv taper.contDiff k
  refine ⟨M,hM,?_⟩
  intro a ha z
  let P : Point →L[ℝ] ℝ := a • ContinuousLinearMap.fst ℝ ℝ ℝ
  have hp : ‖P‖ ≤ 1 := by
    rw [show P = a • ContinuousLinearMap.fst ℝ ℝ ℝ from rfl,norm_smul,
      Real.norm_of_nonneg ha.1.le]
    exact (mul_le_of_le_one_right ha.1.le (ContinuousLinearMap.norm_fst_le ..)).trans ha.2
  change ‖iteratedFDeriv ℝ k (taper ∘ P) z‖ ≤ M
  rw [P.iteratedFDeriv_comp_right (n := ∞) taper.contDiff z (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hm k le_rfl _)
  simpa using (show ‖P‖ ^ k ≤ 1 from pow_le_one₀ (norm_nonneg P) hp)

/-- Smoothness of the uncut initial wave, together with bounded spatial
derivatives, gives uniform bounds for the entire family of cutoffs. -/
theorem launch_bound (hf : ContDiff ℝ ∞ f)
    (hb : ∀ n : ℕ, ∃ M : ℝ, ∀ z, ‖iteratedFDeriv ℝ n f z‖ ≤ M) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ} {q : Field}, Launch δ q f →
      ∀ z, ‖iteratedFDeriv ℝ k q z‖ ≤ C := by
  choose M hM hbound using taper_bound
  choose N hN using hb
  have hn (i : ℕ) : 0 ≤ N i := (norm_nonneg _).trans (hN i 0)
  refine ⟨∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * M i * N (k-i),
    Finset.sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hM i))
      (hn (k-i))),?_⟩
  intro δ q h z
  have hw : ContDiff ℝ ∞ (fun x : Point => taper (δ * x.1)) :=
    taper.contDiff.comp (contDiff_const.mul contDiff_fst)
  rw [show q = (fun x : Point => taper (δ * x.1)) * f from funext h.profile]
  refine (norm_iteratedFDeriv_mul_le hw hf z (n := k) (by simp)).trans (Finset.sum_le_sum ?_)
  intro i _
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (hbound i δ ⟨h.positive,h.small.trans (by norm_num)⟩ z)
      (Nat.cast_nonneg _)) (hN _ z) (norm_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (hM i))

def rectangle (δ : ℝ) : Set Point :=
  Icc (-(2 * δ⁻¹)) (2 * δ⁻¹) ×ˢ Icc (-2) 2

theorem Launch.support_rectangle (h : Launch δ q f) : tsupport q ⊆ rectangle δ := by
  apply closure_minimal _ (isClosed_Icc.prod isClosed_Icc)
  intro z hz
  have hz' : ‖z‖ ≤ 2 * δ⁻¹ := le_of_not_ge fun h' => hz (h.seed.support z h')
  exact ⟨abs_le.mp ((norm_fst_le z).trans hz'),
    abs_le.mp (le_of_not_ge fun h' => hz (h.narrow.support z h'))⟩

theorem volume_rectangle (hd : 0 < δ) : volume.real (rectangle δ) = 16 * δ⁻¹ := by
  rw [measureReal_def,rectangle,Measure.volume_eq_prod,Measure.prod_prod,
    Real.volume_Icc,Real.volume_Icc,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (neg_le_self (by positivity))),
    ENNReal.toReal_ofReal (by norm_num)]
  ring

theorem Launch.derivative_mass (h : Launch δ q f) (k : ℕ)
    (hb : ∀ z, ‖iteratedFDeriv ℝ k q z‖ ≤ B) :
    Integrable (fun z => ‖iteratedFDeriv ℝ k q z‖ ^ 2) ∧
      (∫ z, ‖iteratedFDeriv ℝ k q z‖ ^ 2) ≤ 16 * δ⁻¹ * B^2 := by
  let g := fun z => ‖iteratedFDeriv ℝ k q z‖ ^ 2
  let H := (rectangle δ).indicator (fun _ => B^2)
  have hm : MeasurableSet (rectangle δ) := measurableSet_Icc.prod measurableSet_Icc
  have hc : IsCompact (rectangle δ) := isCompact_Icc.prod isCompact_Icc
  have hi : Integrable H :=
    (integrable_indicator_iff hm).mpr (integrableOn_const hc.measure_lt_top.ne)
  have hg : Continuous g :=
    (h.seed.smooth.continuous_iteratedFDeriv (show (k:ℕ∞ω) ≤ ∞ by simp)).norm.pow 2
  have hh (z : Point) : g z ≤ H z := by
    by_cases hz : z ∈ rectangle δ
    · rw [show H z = B^2 from indicator_of_mem hz _]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb z) _
    · have he : iteratedFDeriv ℝ k q z = 0 := by
        by_contra he
        exact hz (h.support_rectangle (support_iteratedFDeriv_subset (𝕜 := ℝ) (f := q) k he))
      simp [g,H,hz,he]
  have hi' : Integrable g :=
    hi.mono' hg.aestronglyMeasurable (.of_forall fun z => by
      rw [Real.norm_of_nonneg (show 0 ≤ g z by unfold g; positivity)]
      exact hh z)
  refine ⟨hi',(integral_mono hi' hi hh).trans_eq ?_⟩
  unfold H
  rw [integral_indicator_const _ hm, volume_rectangle h.positive,smul_eq_mul]

/-- Every fixed finite sum of the squared spatial derivative integrals
costs at most a constant times the horizontal radius. -/
theorem launch_energy (hf : ContDiff ℝ ∞ f)
    (hb : ∀ n : ℕ, ∃ M : ℝ, ∀ z, ‖iteratedFDeriv ℝ n f z‖ ≤ M) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ} {q : Field}, Launch δ q f →
      Real.sqrt (∑ i ∈ Finset.range (m+1), ∫ z, ‖iteratedFDeriv ℝ i q z‖ ^ 2)
        ≤ C * Real.sqrt δ⁻¹ := by
  choose B _ hbound using launch_bound hf hb
  let D := ∑ i ∈ Finset.range (m+1), 16 * (B i)^2
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨Real.sqrt D,Real.sqrt_nonneg _,?_⟩
  intro δ q h
  rw [← Real.sqrt_mul hD]
  apply Real.sqrt_le_sqrt
  unfold D
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => (h.derivative_mass i (hbound i h)).2.trans_eq (by ring)

end Gsqg.Plane.Seed

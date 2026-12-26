module

public import Gsqg.Plane.Core.Basic
public import Gsqg.Plane.Core.Trial.Schwartz
public import Gsqg.Plane.Local.Weights
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Adding a contracted tail to a fixed first wave

The scale is chosen before the trial parameter. The plateau of the first
wave preserves flatness and the later strips enforce strict maximality.
-/

@[expose] public section
noncomputable section

open Set Filter Metric
open scoped Topology ContDiff

namespace Gsqg.Plane.Core.Seed

variable {R α σ : ℝ} {q : Field}

/-- The support bound in Euclidean coordinates is uniform in the contraction. -/
private theorem outside {z : E} (hp : 2 < R) (hz : 3 * R ≤ ‖z‖) :
    R ≤ ‖Local.L.symm z‖ := by
  have hb := (Local.Q_bounds (Local.L.symm z)).2
  rw [Local.Q_eq,Local.L.apply_symm_apply] at hb
  by_contra! h
  nlinarith [norm_nonneg (Local.L.symm z),norm_nonneg z]

/-- The jets at every order of a contracted perturbation. -/
theorem contracted_jet (hq : Seed R q) {u : Field} (hu : ContDiff ℝ ∞ u)
    (α σ : ℝ) (n : ℕ) (z : Point) :
    iteratedFDeriv ℝ n (fun w => q w + σ ^ α * u (σ⁻¹ • w)) z =
      iteratedFDeriv ℝ n q z + σ ^ α • (σ⁻¹ ^ n • iteratedFDeriv ℝ n u (σ⁻¹ • z)) := by
  have hd : ContDiff ℝ n u := hu.of_le (by simp)
  have hc : ContDiff ℝ n (fun w : Point => u (σ⁻¹ • w)) :=
    hd.comp (contDiff_id.const_smul σ⁻¹)
  change iteratedFDeriv ℝ n (q + (fun w => σ ^ α • u (σ⁻¹ • w))) z = _
  rw [iteratedFDeriv_add_apply (hq.smooth.of_le (by simp)).contDiffAt
    (hc.const_smul (σ ^ α)).contDiffAt,iteratedFDeriv_const_smul_apply' hc.contDiffAt]
  rw [iteratedFDeriv_comp_const_smul _ hd]

theorem contracted_support (hq : Seed R q) (hσ : 0 < σ) (hu : σ ≤ 1)
    {v : Field} (hs : ∀ z, v z ≠ 0 → ‖z‖ ≤ Real.pi / 2)
    (α : ℝ) (z : Point) (hz : R ≤ ‖z‖) : q z + σ ^ α * v (σ⁻¹ • z) = 0 := by
  have he : v (σ⁻¹ • z) = 0 := by
    by_contra hn
    have h := hs _ hn
    rw [norm_smul_of_nonneg (inv_pos.mpr hσ).le] at h
    have hl := le_mul_of_one_le_left (norm_nonneg z) ((one_le_inv₀ hσ).mpr hu)
    linarith [hq.large,Real.pi_lt_four]
  rw [hq.support z hz,he,mul_zero,add_zero]

variable {Y : Type*} [TopologicalSpace Y]

/-- The fixed wave plus an arbitrary continuous family of compact smooth
peaks, at one common contracted length. The conclusion includes pointwise
agreement with the product-coordinate formula on the entire plane. -/
theorem perturb_data (hq : Seed R q) (ha : 0 < α) (hσ : 0 < σ) (hu : σ ≤ 1)
    {v : Y → Field} (hs : ∀ x, ContDiff ℝ ∞ (v x))
    (hc : ∀ n : ℕ, Continuous fun p : Y × Point => iteratedFDeriv ℝ n (v p.1) p.2)
    (hsup : ∀ x z, v x z ≠ 0 → ‖z‖ ≤ Real.pi / 2)
    (hr : ∀ x z, v x z ∈ Icc (0 : ℝ) 1)
    (he : ∀ x z, v x (-z) = v x z)
    (hmax : ∀ x z, z ≠ 0 → v x z < v x 0)
    (hflat : ∀ x n, 0 < n → iteratedFDeriv ℝ n (v x) 0 = 0) :
    ∃ f : Y → Data, Continuous f ∧
      (∀ x, Local.pull (f x) = fun z => q z + σ ^ α * v x (σ⁻¹ • z)) ∧
      (∀ x, Peak (f x)) ∧ (∀ x z, 3 * R ≤ ‖z‖ → f x z = 0) ∧
      ∀ x, f x 0 ∈ Icc (1 : ℝ) 2 := by
  let u : Y → Field := fun x z => q z + σ ^ α * v x (σ⁻¹ • z)
  have us (x) : ContDiff ℝ ∞ (u x) :=
    hq.smooth.add (contDiff_const.mul ((hs x).comp (contDiff_id.const_smul σ⁻¹)))
  have uj (n : ℕ) : Continuous fun p : Y × Point => iteratedFDeriv ℝ n (u p.1) p.2 := by
    have hj : Continuous fun p : Y × Point =>
        iteratedFDeriv ℝ n (v p.1) (σ⁻¹ • p.2) :=
      (hc n).comp (continuous_fst.prodMk (continuous_snd.const_smul σ⁻¹))
    have hqj : Continuous fun p : Y × Point => iteratedFDeriv ℝ n q p.2 :=
      (hq.smooth.continuous_iteratedFDeriv (by simp)).comp continuous_snd
    exact (hqj.add ((hj.const_smul (σ⁻¹ ^ n)).const_smul (σ ^ α))).congr
      (fun p => (hq.contracted_jet (hs p.1) α σ n p.2).symm)
  have uz (x z) (hz : R ≤ ‖z‖) : u x z = 0 :=
    hq.contracted_support hσ hu (hsup x) α z hz
  obtain ⟨f,hfc,hf⟩ := exists_data_of_jets us uj uz
  have hfv (x : Y) (z : E) : f x z = u x (Local.L.symm z) := by
    rw [← hf,Local.pull,Local.L.apply_symm_apply]
  have hq₀ := hq.plateau.self_of_nhds
  have hp := Real.rpow_pos_of_pos hσ α
  have hcenter (x : Y) : u x 0 ∈ Icc (1 : ℝ) 2 := by
    simp only [u,smul_zero,hq₀,mem_Icc]
    have h := mul_le_mul (Real.rpow_le_one hσ.le hu ha.le) (hr x 0).2
      (hr x 0).1 zero_le_one
    exact ⟨le_add_of_nonneg_right (mul_nonneg hp.le (hr x 0).1), by linarith⟩
  refine ⟨f,hfc,hf,fun x => ?_,fun x z hz => (hfv x z).trans
    (uz x _ (outside hq.large hz)),fun x => ?_⟩
  · have hk : HasCompactSupport (u x) := by
      apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
      intro z hz
      exact mem_closedBall_zero_iff.mpr (le_of_not_ge (fun h => hz (uz x z h)))
    refine peak_of_pull (hf x) hk ?_ ?_ (zero_lt_one.trans_le (hcenter x).1) ?_ ?_
    · intro z
      simp only [u,smul_neg,hq.even,he]
    · intro z
      exact add_nonneg (hq.range z).1 (mul_nonneg hp.le (hr x _).1)
    · intro z hz
      simp only [u,smul_zero,hq₀]
      exact add_lt_add_of_le_of_lt (hq.range z).2 (mul_lt_mul_of_pos_left
        (hmax x _ (smul_ne_zero (inv_pos.mpr hσ).ne' hz)) hp)
    · intro n hn
      have eq : q =ᶠ[𝓝 0] fun _ => 1 := hq.plateau
      unfold u
      rw [hq.contracted_jet (hs x),smul_zero,hflat x n hn,smul_zero,smul_zero,
        add_zero,(eq.iteratedFDeriv ℝ n).eq_of_nhds,iteratedFDeriv_const_of_ne hn.ne']
      rfl
  · rw [hfv,map_zero]
    exact hcenter x

end Gsqg.Plane.Core.Seed

module

public import Gsqg.Plane.Core.General.Basic
public import Gsqg.Plane.Core.Trial.Seed

/-!
# A compact peak in the moving frame

The tail can be asymmetric. Only its full-plane support, amplitude and
strict flat maximum at the initial material center enter the peak proof.
The change of coordinates preserves these statements for each trial.
-/

@[expose] public section
noncomputable section

open Set Filter Metric
open scoped Topology ContDiff

namespace Gsqg.Plane.Core.General

variable {Y : Type*} [TopologicalSpace Y] {R α σ : ℝ} {q : Field}

/-- Uniform spatial contraction of a compact family and addition of the
fixed first wave. Every tail is allowed to depend on all the offsets. -/
theorem perturb_data (hq : Seed R q) (ha : 0 < α) (hσ : 0 < σ) (hu : σ ≤ 1)
    {v : Y → Field} (hs : ∀ x, ContDiff ℝ ∞ (v x))
    (hc : ∀ n : ℕ, Continuous fun p : Y × Point => iteratedFDeriv ℝ n (v p.1) p.2)
    (hsup : ∀ x z, v x z ≠ 0 → ‖z‖ ≤ Real.pi / 2)
    (hr : ∀ x z, v x z ∈ Icc (0 : ℝ) 1)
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
  have supp (x : Y) (z : E) (hz : 3 * R ≤ ‖z‖) : f x z = 0 := by
    rw [hfv]
    apply uz
    have hb := (Local.Q_bounds (Local.L.symm z)).2
    rw [Local.Q_eq,Local.L.apply_symm_apply] at hb
    by_contra! h
    nlinarith [hq.large,norm_nonneg (Local.L.symm z),norm_nonneg z]
  have hq₀ := hq.plateau.self_of_nhds
  have hp := Real.rpow_pos_of_pos hσ α
  have center (x : Y) : f x 0 ∈ Icc (1 : ℝ) 2 := by
    rw [hfv,map_zero]
    simp only [u,smul_zero,hq₀,mem_Icc]
    have h := mul_le_mul (Real.rpow_le_one hσ.le hu ha.le) (hr x 0).2
      (hr x 0).1 zero_le_one
    exact ⟨le_add_of_nonneg_right (mul_nonneg hp.le (hr x 0).1), by linarith⟩
  refine ⟨f,hfc,hf,fun x => ?_,supp,center⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact HasCompactSupport.intro (isCompact_closedBall 0 (3*R)) fun z hz =>
      supp x z (le_of_not_ge (fun h => hz (mem_closedBall_zero_iff.mpr h)))
  · intro z
    rw [hfv]
    exact add_nonneg (hq.range _).1 (mul_nonneg hp.le (hr x _).1)
  · intro h
    have h₀ := zero_lt_one.trans_le (center x).1
    rw [h] at h₀
    exact (lt_irrefl (0 : ℝ)) h₀
  · intro z hz
    have hne : Local.L.symm z ≠ 0 :=
      fun h => hz (Local.L.symm.injective (h.trans (map_zero _).symm))
    rw [hfv,hfv,map_zero]
    simp only [u,smul_zero,hq₀]
    exact add_lt_add_of_le_of_lt (hq.range _).2 (mul_lt_mul_of_pos_left
      (hmax x _ (smul_ne_zero (inv_pos.mpr hσ).ne' hne)) hp)
  · intro n hn
    have hconst : q =ᶠ[𝓝 0] fun _ => 1 := hq.plateau
    have hf₀ : iteratedFDeriv ℝ n (u x) 0 = 0 := by
      unfold u
      rw [hq.contracted_jet (hs x),smul_zero,hflat x n hn,smul_zero,smul_zero,
        add_zero,(hconst.iteratedFDeriv ℝ n).eq_of_nhds,iteratedFDeriv_const_of_ne hn.ne']
      rfl
    have he : (f x : E → ℝ) = u x ∘ Local.L.symm.toContinuousLinearMap := funext (hfv x)
    rw [he,Local.L.symm.toContinuousLinearMap.iteratedFDeriv_comp_right (us x) _ (by simp),
      map_zero,hf₀]
    rfl

end Gsqg.Plane.Core.General

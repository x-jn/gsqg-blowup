module

public import Gsqg.Plane.Local.Basic

/-!
# Compact families of plane data in Schwartz space

Joint continuity of the spatial jets suffices on a single compact support.
The argument uses the whole Schwartz topology, including every polynomial
weight. The linear change from product to Euclidean coordinates preserves
the peak, including the vanishing of every positive-order derivative.
-/

@[expose] public section
noncomputable section

open Set Filter Metric
open scoped ContDiff Topology

namespace Gsqg.Plane.Core

variable {Y : Type*} [TopologicalSpace Y]

/-- A family with a common compact support is continuous in the Schwartz
topology if all its spatial jets are jointly continuous. -/
theorem continuous_schwartz_of_jets
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {K : Set D} (hK : IsCompact K) {f : Y → SchwartzMap D ℝ}
    (hs : ∀ y z, z ∉ K → f y z = 0)
    (hc : ∀ n : ℕ, Continuous fun p : Y × D =>
      iteratedFDeriv ℝ n (f p.1 : D → ℝ) p.2) :
    Continuous f := by
  refine continuous_iff_continuousAt.mpr fun y₀ => ?_
  rw [ContinuousAt, (schwartz_withSeminorms ℝ D ℝ).tendsto_nhds]
  rintro ⟨k,n⟩ ε hε
  let F := fun p : Y × D => ‖p.2‖ ^ k * ‖iteratedFDeriv ℝ n (f p.1 : D → ℝ) p.2 -
    iteratedFDeriv ℝ n (f y₀ : D → ℝ) p.2‖
  have hF : Continuous F := (continuous_snd.norm.pow k).mul
    ((hc n).sub ((hc n).comp (continuous_const.prodMk continuous_snd))).norm
  have hnear : ∀ᶠ y in 𝓝 y₀, ∀ z ∈ K, F (y,z) < ε / 2 := by
    apply hK.eventually_forall_of_forall_eventually
    intro z _
    exact hF.continuousAt.eventually (gt_mem_nhds (by
      simpa [F] using half_pos hε : F (y₀,z) < ε / 2))
  filter_upwards [hnear] with y hy
  refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℝ k n (f y - f y₀)
    (half_pos hε).le ?_) (half_lt_self hε)
  intro z
  change ‖z‖ ^ k * ‖iteratedFDeriv ℝ n ((f y : D → ℝ) - (f y₀ : D → ℝ)) z‖ ≤ _
  by_cases hz : z ∈ K
  · rw [iteratedFDeriv_sub_apply ((f y).smooth n).contDiffAt ((f y₀).smooth n).contDiffAt]
    exact (hy z hz).le
  · have he : ((f y : D → ℝ) - (f y₀ : D → ℝ)) =ᶠ[𝓝 z] 0 := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hz] with w hw
      rw [Pi.sub_apply,hs y w hw,hs y₀ w hw,sub_self,Pi.zero_apply]
    rw [(he.iteratedFDeriv ℝ n).eq_of_nhds,iteratedFDeriv_zero,Pi.zero_apply,norm_zero,mul_zero]
    exact (half_pos hε).le

/-- Package compactly supported product-coordinate scalars as Euclidean
Schwartz data without changing their pointwise values. -/
theorem exists_data_of_jets {R : ℝ} {u : Y → Field}
    (hs : ∀ y, ContDiff ℝ ∞ (u y))
    (hc : ∀ n : ℕ, Continuous fun p : Y × Point => iteratedFDeriv ℝ n (u p.1) p.2)
    (hz : ∀ y z, R ≤ ‖z‖ → u y z = 0) :
    ∃ f : Y → Data, Continuous f ∧ ∀ y, Local.pull (f y) = u y := by
  have hK := isCompact_closedBall (0 : Point) R
  have hzero (y : Y) (z : Point) (h : z ∉ closedBall (0 : Point) R) : u y z = 0 :=
    hz y z (not_le.mp (mt mem_closedBall_zero_iff.mpr h)).le
  have hcomp (y : Y) : HasCompactSupport (u y) :=
    HasCompactSupport.of_support_subset_isCompact hK fun z h => by
      by_contra hn
      exact h (hzero y z hn)
  let g := fun y => (hcomp y).toSchwartzMap (hs y)
  have hg : Continuous g := continuous_schwartz_of_jets hK hzero hc
  let C : SchwartzMap Point ℝ →L[ℝ] Data :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ Local.L.symm
  refine ⟨C ∘ g, C.continuous.comp hg, fun y => funext fun z => ?_⟩
  change u y (Local.L.symm (Local.L z)) = _
  rw [Local.L.symm_apply_apply]

/-- Every component of `Peak` is verified on the same Euclidean datum. -/
theorem peak_of_pull {f : Data} {u : Field} (hu : Local.pull f = u)
    (hs : HasCompactSupport u) (he : ∀ z, u (-z) = u z) (hn : ∀ z, 0 ≤ u z)
    (hp : 0 < u 0) (hmax : ∀ z : Point, z ≠ 0 → u z < u 0)
    (hf : ∀ n : ℕ, 0 < n → iteratedFDeriv ℝ n u 0 = 0) : Peak f := by
  have hval (z : E) : f z = u (Local.L.symm z) := by
    rw [← hu,Local.pull,Local.L.apply_symm_apply]
  have hfun : (f : E → ℝ) = u ∘ Local.L.symm := funext hval
  refine ⟨?_,?_,fun z => (hval z).symm ▸ hn _,?_,?_,?_⟩
  · rw [Compact,hfun]
    exact hs.comp_homeomorph Local.L.symm.toHomeomorph
  · intro z
    rw [hval,hval,map_neg,he]
  · intro h
    have h₀ : 0 < f 0 := by rw [hval,map_zero]; exact hp
    rw [h] at h₀
    exact (lt_irrefl (0 : ℝ)) h₀
  · intro z hz
    rw [hval,hval,map_zero]
    exact hmax _ (fun h => hz (Local.L.symm.injective (h.trans (map_zero _).symm)))
  · intro n hn'
    have hd : ContDiff ℝ n u := by
      rw [← hu]
      exact (f.smooth n).comp Local.L.contDiff
    rw [hfun]
    change iteratedFDeriv ℝ n (u ∘ Local.L.symm.toContinuousLinearMap) 0 = 0
    rw [Local.L.symm.toContinuousLinearMap.iteratedFDeriv_comp_right hd _ le_rfl,
      map_zero,hf n hn']
    rfl

end Gsqg.Plane.Core

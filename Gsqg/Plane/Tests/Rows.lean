module

public import Gsqg.Plane.Tests.Adapted
public import Gsqg.Plane.Tests.Taylor
public import Gsqg.Plane.Tests.TaylorCombination

/-!
# Reduction of an arbitrary list of tests

Only the leading terms of the reduced rows are used to pick the fixed
correcting functions. The equations to be solved use the original
analytic functions at each positive scale.
-/

@[expose] public section
noncomputable section

open Set Metric Filter
open scoped Topology

namespace Gsqg.Plane.Tests

variable {ι : Type} [Fintype ι]

structure Rows (φ : ι → E → ℝ) (J : Type) [Fintype J] where
  P : J → E → ℝ
  W : ℝ → J → E → ℝ
  cont : ∀ i, Continuous (P i)
  indep : ∀ c : J → ℝ, (∀ x : E, 7 < ‖x‖ → ‖x‖ < 8 →
    ∑ i, c i * P i x = 0) → ∀ i, c i = 0
  regular : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, ContinuousOn (W t i) (closedBall 0 8)
  limit : ∀ i, TendstoUniformlyOn (fun t => W t i) (P i) (𝓝[>] (0:ℝ)) (closedBall 0 8)
  spans : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, ∃ c : J → ℝ, ∀ x ∈ closedBall (0:E) 8,
    φ i (t • x) = ∑ j, c j * W t j x

private theorem eventually_on_disk {Q : E → Prop} (h : ∀ᶠ x in 𝓝 (0:E), Q x) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ closedBall (0:E) 8, Q (t • x) := by
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff_ball.mp h
  filter_upwards [Ioo_mem_nhdsGT (div_pos hr (by norm_num : (0:ℝ) < 8))] with t ht
  intro x hx
  refine he _ (mem_ball_zero_iff.mpr ?_)
  rw [norm_smul,Real.norm_of_nonneg ht.1.le]
  rw [mem_closedBall,dist_zero_right] at hx
  exact (mul_le_mul_of_nonneg_left hx ht.1.le).trans_lt
    ((lt_div_iff₀ (by norm_num : (0:ℝ) < 8)).mp ht.2)

private theorem eventual_combination [DecidableEq ι] {φ : ι → E → ℝ}
    {p : ι → FormalMultilinearSeries ℝ E ℝ}
    (hp : ∀ i, HasFPowerSeriesAt (φ i) (p i) 0) (N : ℕ)
    (hN : ∀ c ∈ Jets.layer (diagonal p) N, ∀ k, diagonal p k c = 0) (i : ι) :
    ∃ d : Jets.Index (diagonal p) N → ℝ, ∀ᶠ x in 𝓝 (0:E),
      φ i x = ∑ j, d j * mix φ (Jets.chosen (diagonal p) j) x := by
  obtain ⟨d,hd⟩ := Jets.subtract_all (diagonal p) N (Pi.single i 1)
  let a := Pi.single i (1:ℝ) - ∑ j, d j • Jets.chosen (diagonal p) j
  have hz := vanishing_germ (mix_hasSeries hp a) (fun k x => congrFun (hN a hd k) x)
  refine ⟨d,?_⟩
  filter_upwards [hz] with x hx
  change mixL φ a x = 0 at hx
  unfold a at hx
  simp only [map_sub,map_sum,map_smul,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,sub_eq_zero] at hx
  simp only [mixL_apply,mix_coordinate] at hx
  exact hx

theorem exists_rows (φ : ι → E → ℝ) (hφ : ∀ i, AnalyticAt ℝ (φ i) 0) :
    ∃ (J : Type) (hJ : Fintype J), Nonempty (@Rows ι φ J hJ) := by
  classical
  choose p hp using (show ∀ i, ∃ p, HasFPowerSeriesAt (φ i) p 0 from hφ)
  obtain ⟨N,hN⟩ := Jets.finite_cutoff (diagonal p)
  let J := Jets.Index (diagonal p) N
  let a (j : J) := Jets.chosen (diagonal p) j
  let W (t : ℝ) (j : J) (x : E) := (t ^ j.1.val)⁻¹ * mix φ (a j) (t • x)
  refine ⟨J,inferInstance,⟨⟨fun j : J => diagonal p j.1 (a j),W,
    fun j => diagonal_continuous p _ _, Jets.heads_independent (diagonal p) N
      (diagonal_homogeneous p), ?_, ?_, ?_⟩⟩⟩
  · have he : ∀ᶠ x in 𝓝 (0:E), ∀ j, ContinuousAt (mix φ (a j)) x :=
      Filter.eventually_all.mpr fun j =>
        (mix_hasSeries hp (a j)).analyticAt.eventually_continuousAt
    filter_upwards [eventually_on_disk he] with t ht
    intro j x hx
    have ht' : ContinuousAt (fun y : E => t • y) x := by fun_prop
    have hg : ContinuousAt (fun y : E => mix φ (a j) (t • y)) x :=
      (ht x hx j).comp ht'
    exact (hg.const_mul _).continuousWithinAt
  · intro j
    have hm : a j ∈ Jets.layer (diagonal p) j.1 :=
      Jets.lift_mem (diagonal p) j.1 j.2
    exact rescaled_tendsto (mix_hasSeries hp (a j)) (n := j.1.val)
      (fun k hk x => congrFun (hm k hk) x) (by norm_num : (0:ℝ) < 8)
  · choose d hd using eventual_combination hp N hN
    have he := Filter.eventually_all.mpr hd
    filter_upwards [eventually_on_disk he, self_mem_nhdsWithin] with t ht ht'
    have hp' : 0 < t := ht'
    intro i
    refine ⟨fun j => d i j * t ^ j.1.val,fun x hx => ?_⟩
    rw [ht x hx i]
    refine Finset.sum_congr rfl ?_
    intro j _
    dsimp only [W,a]
    rw [mul_assoc, mul_inv_cancel_left₀ (pow_ne_zero j.1.val hp'.ne')]

end Gsqg.Plane.Tests

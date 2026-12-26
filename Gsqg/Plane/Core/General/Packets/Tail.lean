module

public import Gsqg.Plane.Core.General.Packets.Single
public import Gsqg.Plane.Core.Packets.Geometry

/-!
# Common majorants for the physical planar trials

Only the scalar intervals are inherited from the original product.
The functions and their derivatives are those of the planar profiles,
with bounds uniform in all components including the offsets.
-/

@[expose] public section
noncomputable section

open Set Filter Real Metric
open scoped Topology ContDiff

namespace Gsqg.Plane.Core

open StripSpace (Parameters)

def General.weighted {p : Plan} {a : Parameters} (x : General.Space p a) (n : ℕ) (z : Point) :=
  General.amplitude x n * General.packet x n z

namespace Plan.Ready

open General (Space amplitude mass)
variable {p : Plan} {a : Parameters} (hr : p.Ready a) (x : Space p a) (n : ℕ)
include hr

theorem weighted_smooth : ContDiff ℝ ∞ (General.weighted x n) :=
  (hr.packet_smooth x n).const_smul (amplitude x n)

theorem weighted_jets (k : ℕ) : Continuous fun y : Space p a × Point =>
    iteratedFDeriv ℝ k (General.weighted y.1 n) y.2 := by
  refine (((hr.amplitude_continuous n).comp continuous_fst).smul (hr.packet_jets n k)).congr ?_
  intro y
  change amplitude y.1 n • iteratedFDeriv ℝ k (General.packet y.1 n) y.2 =
    iteratedFDeriv ℝ k (fun z => amplitude y.1 n • General.packet y.1 n z) y.2
  rw [iteratedFDeriv_const_smul_apply' ((hr.packet_smooth y.1 n).of_le (by simp)).contDiffAt]

private theorem individual_bound (k j : ℕ) : ∃ B : ℝ, ∀ (y : Space p a) z,
    |amplitude y j| * ‖iteratedFDeriv ℝ k (General.packet y j) z‖ ≤ B := by
  refine ⟨exp (-a.c * a.L j) * a.enlarge.laterBound j k, ?_⟩
  intro y z
  rw [hr.packet_derivatives, abs_of_pos (hr.amplitude_pos y j)]
  exact mul_le_mul (y j).1.property.2 ((y j).2.1.property.1.1 k z)
    (norm_nonneg _) (exp_pos _).le

theorem packet_common_bound (k : ℕ) (hk : k ≤ a.enlarge.cap n) (z : Point) :
    a.width n ^ k * ‖iteratedFDeriv ℝ k (General.packet x n) z‖ ≤ |a.enlarge.commonBound k| := by
  rw [hr.packet_derivatives,mul_comm]
  have h := (x n).2.1.property.1.1 k z
  rw [StripSpace.Parameters.laterBound, ite_eq_left hk] at h
  have hw : 0 < a.enlarge.width n := exp_pos _
  exact ((le_div_iff₀ (pow_pos hw k)).mp h).trans
    ((min_le_right _ _).trans (le_abs_self _))

theorem packet_majorants : ∃ v : ℕ → ℕ → ℝ, (∀ k, Summable (v k)) ∧
    ∀ k j (y : Space p a) z, ‖iteratedFDeriv ℝ k (General.weighted y j) z‖ ≤ v k j := by
  refine FlatSum.uniform_strip_majorants (A := fun y : Space p a => amplitude y)
    (Q := fun y : Space p a => General.packet y)
    hr.packet_smooth hr.individual_bound hr.box.cpos (L := a.L) ?_ ?_ ?_
  · filter_upwards [Plateau.scale_eventually_linear hr.box.large hr.box.step] with j hj
    exact le_trans (le_add_of_nonneg_right zero_le_one) hj
  · exact Eventually.of_forall fun j y => ⟨(hr.amplitude_pos y j).le,(y j).1.property.2⟩
  · intro k
    refine ⟨|a.enlarge.commonBound k|, abs_nonneg _, ?_⟩
    have hcap := (FlatSum.orderCap_tendsto a.enlarge.threshold
      (Plateau.scale_tendsto hr.box.large hr.box.step)).comp (tendsto_add_atTop_nat 1)
    filter_upwards [hcap.eventually_ge_atTop k] with j hj y
    exact hr.packet_common_bound y j k hj

omit hr in
private def indexFrom (j : ℕ) : ℕ ≃ Ici j where
  toFun n := ⟨j+n,Nat.le_add_right j n⟩
  invFun i := i.val - j
  left_inv n := by dsimp; omega
  right_inv i := Subtype.ext (Nat.add_sub_of_le i.property)

omit hr in
theorem mass_series (_hr : p.Ready a) (x : Space p a) (j : ℕ) :
    mass x j = ∑' n : ℕ, amplitude x (j+n) :=
  ((indexFrom j).tsum_eq (fun i : Ici j => amplitude x i)).symm

omit hr in
theorem rest_series (_hr : p.Ready a) (x : Space p a) (j : ℕ) (z : Point) :
    General.rest x j z = ∑' n : ℕ, amplitude x (j+n) * General.packet x (j+n) z :=
  ((indexFrom j).tsum_eq (fun i : Ici j => amplitude x i * General.packet x i z)).symm

/-- Reuse only the numerical amplitude estimates on the original box.
The auxiliary profiles witnessing membership play no role in the sum. -/
private theorem encode_amplitudes :
    ∃ y : a.enlarge.space, (∀ i, a.enlarge.amplitude y.val (i+1) = amplitude x i) ∧
      ∀ j, mass x j = VelocitySplit.mass y j := by
  obtain ⟨y,hy⟩ := hr.box.data.nonempty
  let u : a.enlarge.space := ⟨(y.1, fun i => (amplitude x i,(y.2 i).2)),
    hy.1, fun i hi => ⟨(x i).1.property,(hy.2 i hi).2⟩⟩
  refine ⟨u,fun _ => rfl,fun j => ?_⟩
  rw [hr.mass_series,VelocitySplit.mass]
  refine tsum_congr fun i => ?_
  rw [Nat.add_right_comm j 1 i]
  rfl

theorem tail_summable : Summable fun j : ℕ => amplitude x (n+j) := by
  obtain ⟨y,he,_⟩ := hr.encode_amplitudes x
  refine (hr.box.data.tails y n).1.congr fun j => ?_
  rw [Nat.add_right_comm n 1 j,he]

theorem mass_pos : 0 < mass x n := by
  obtain ⟨y,_,hm⟩ := hr.encode_amplitudes x
  rw [hm]
  exact (VelocitySplit.mass_bounds hr.box.data y n).1

theorem mass_le : mass x (n+1) ≤ amplitude x n := by
  obtain ⟨y,he,hm⟩ := hr.encode_amplitudes x
  rw [hm,← he n]
  exact (VelocitySplit.mass_bounds hr.box.data y (n+1)).2

theorem relative_mass :
    mass x (n+1) / amplitude x n ∈ Icc (0:ℝ) (exp (-(a.c/2) * a.L (n+1))) := by
  obtain ⟨y,he,hm⟩ := hr.encode_amplitudes x
  rw [hm,← he n]
  exact VelocityPhysical.relative_mass y hr.box.data n

theorem tail_le : mass x n ≤ 2 * exp (-a.c * a.L n) := by
  obtain ⟨y,_,hm⟩ := hr.encode_amplitudes x
  rw [hm]
  exact (hr.box.data.tails y n).2.1

theorem mass_zero_le : mass x 0 ≤ 1 := by
  obtain ⟨y,he,_⟩ := hr.encode_amplitudes x
  rw [hr.mass_series]
  simp only [Nat.zero_add,← he]
  exact hr.box.sum_le y

theorem rest_summable (z : Point) :
    Summable fun j : ℕ => amplitude x (n+j) * General.packet x (n+j) z :=
  (hr.tail_summable x n).of_nonneg_of_le
    (fun j => mul_nonneg (hr.amplitude_pos x _).le (hr.packet_range x (n+j) z).1)
    (fun j => mul_le_of_le_one_right (hr.amplitude_pos x _).le (hr.packet_range x (n+j) z).2)

theorem rest_range (z : Point) : General.rest x n z ∈ Icc (0:ℝ) (mass x n) := by
  rw [hr.rest_series,hr.mass_series]
  exact ⟨tsum_nonneg fun j => mul_nonneg (hr.amplitude_pos x _).le (hr.packet_range x _ z).1,
    (hr.rest_summable x n z).tsum_le_tsum
      (fun j => mul_le_of_le_one_right (hr.amplitude_pos x _).le (hr.packet_range x _ z).2)
      (hr.tail_summable x n)⟩

theorem rest_mass (z : Point) : General.rest x n z ∈ Icc (0:ℝ) (mass x n) :=
  hr.rest_range x n z

theorem rest_zero : General.rest x n 0 = mass x n := by
  simp only [General.rest,mass,hr.packet_zero,mul_one]

theorem rest_split (z : Point) : General.rest x n z =
    amplitude x n * General.packet x n z + General.rest x (n+1) z := by
  rw [hr.rest_series,(hr.rest_summable x n z).tsum_eq_zero_add,hr.rest_series]
  simp only [Nat.add_zero,Nat.add_left_comm,Nat.add_comm]

theorem rest_mono (z : Point) : Antitone (fun j => General.rest x j z) := by
  apply antitone_nat_of_succ_le
  intro j
  rw [hr.rest_split x j z]
  exact le_add_of_nonneg_left (mul_nonneg (hr.amplitude_pos x _).le (hr.packet_range x j z).1)

theorem rest_le_one (z : Point) : General.rest x n z ≤ 1 :=
  (hr.rest_mono x z (Nat.zero_le n)).trans ((hr.rest_range x 0 z).2.trans (hr.mass_zero_le x))

theorem rest_unit (z : Point) : General.rest x n z ∈ Icc (0:ℝ) 1 :=
  ⟨(hr.rest_range x n z).1,hr.rest_le_one x n z⟩

theorem rest_current (z : Point) : General.rest x n z ≤ 2 * amplitude x n := by
  rw [hr.rest_split,two_mul]
  exact add_le_add
    (mul_le_of_le_one_right (hr.amplitude_pos x n).le (hr.packet_range x n z).2)
    ((hr.rest_range x (n+1) z).2.trans (hr.mass_le x n))

theorem rest_strict_all (z : Point) (hz : z ≠ 0) :
    General.rest x n z < General.rest x n 0 := by
  rw [hr.rest_zero,hr.mass_series,hr.rest_series]
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hr.packet_eventually_zero x z hz)
  exact Plateau.strict_tsum (b := fun j => General.packet x (n+j) z)
    (fun _ => hr.amplitude_pos x _) (hr.tail_summable x n)
    (fun _ => hr.packet_range x _ _) ⟨N,hN _ (Nat.le_add_left _ _)⟩

theorem rest_strict (z : Point) (hz : z ≠ 0) :
    General.rest x 0 z < General.rest x 0 0 :=
  hr.rest_strict_all x 0 z hz

theorem rest_height (z : Point) (hz : General.rest x n z ≠ 0) : |z.2| ≤ 5/4 * a.width n := by
  by_contra hn
  apply hz
  rw [General.rest]
  refine (tsum_congr ?_).trans tsum_zero
  intro i
  apply mul_eq_zero_of_right
  by_contra hi
  exact hn (((hr.packet_support x _ z hi).2).trans
    (mul_le_mul_of_nonneg_left (hr.box.width_anti i.property) (by norm_num)))

theorem rest_support (z : Point) (hz : General.rest x n z ≠ 0) : ‖z‖ ≤ π / 2 := by
  by_contra hn
  apply hz
  rw [General.rest]
  refine (tsum_congr ?_).trans tsum_zero
  intro i
  exact mul_eq_zero_of_right _ (by_contra fun he => hn (hr.packet_size x _ z he))

theorem rest_compact : HasCompactSupport (General.rest x n) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (π/2))
    fun z hz => mem_closedBall_zero_iff.mpr (hr.rest_support x n z hz)

theorem rest_smooth : ContDiff ℝ ∞ (General.rest x n) := by
  obtain ⟨v,hv,hb⟩ := hr.packet_majorants
  exact contDiff_tsum (fun j : Ici n => hr.weighted_smooth x j)
    (fun k _ => (hv k).subtype (fun j => j ∈ Ici n)) (fun k j z _ => hb k j x z)

theorem rest_jets (k : ℕ) : Continuous fun y : Space p a × Point =>
    iteratedFDeriv ℝ k (General.rest y.1 n) y.2 := by
  obtain ⟨v,hv,hb⟩ := hr.packet_majorants
  obtain ⟨G,hG⟩ := FlatSum.continuous_derivatives (f := fun (x : Space p a) (j : Ici n) => General.weighted x j)
    (fun x j => hr.weighted_smooth x j) (fun m => (hv m).subtype (fun j => j ∈ Ici n))
    (fun m j x z => hb m j x z) k (fun j => hr.weighted_jets j k)
  exact ((G.continuous.comp continuous_fst).eval continuous_snd).congr fun y => hG y.1 y.2

theorem rest_continuous :
    Continuous fun y : Space p a × Point => General.rest y.1 n y.2 :=
  Packets.values (F := fun y => General.rest y n) (hr.rest_jets n 0)

theorem mass_continuous : Continuous fun y : Space p a => mass y n :=
  ((hr.rest_continuous n).comp (continuous_id.prodMk (continuous_const (y := (0:Point))))).congr
    fun y => hr.rest_zero y n

theorem rest_flat_all (k : ℕ) (hk : 0 < k) :
    iteratedFDeriv ℝ k (General.rest x n) 0 = 0 := by
  obtain ⟨v,hv,hb⟩ := hr.packet_majorants
  change iteratedFDeriv ℝ k (fun y => ∑' i : Ici n, General.weighted x i y) 0 = 0
  rw [iteratedFDeriv_tsum_apply (fun i : Ici n => hr.weighted_smooth x i)
    (fun m _ => (hv m).subtype (fun i => i ∈ Ici n))
    (fun m i z _ => hb m i x z) le_top]
  refine (tsum_congr ?_).trans tsum_zero
  intro i
  have hp : General.weighted x i =ᶠ[𝓝 0] fun _ => amplitude x i := by
    filter_upwards [hr.packet_germ x i] with y hy
    rw [General.weighted,hy,mul_one]
  rw [(hp.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_const_of_ne hk.ne']
  rfl

theorem rest_flat (k : ℕ) (hk : 0 < k) :
    iteratedFDeriv ℝ k (General.rest x 0) 0 = 0 :=
  hr.rest_flat_all x 0 k hk

end Plan.Ready

end Gsqg.Plane.Core

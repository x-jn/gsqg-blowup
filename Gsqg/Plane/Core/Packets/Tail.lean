module

public import Gsqg.Plane.Core.Packets.Single

/-!
# Planar tails on the compact strip space

The tail after index `j` is the sum of the free coordinates `n ≥ j`.
In particular the tail after zero contains every free coordinate and
does not use the artificial first profile.
-/

@[expose] public section
noncomputable section

open Set Filter Real
open scoped Topology ContDiff

namespace Gsqg.Plane.Core.Box

open StripSpace StripSpace.Parameters

variable {a : Parameters} (h : Box a) (x : a.enlarge.space) (j : ℕ)

/-- Reindex a tail by natural numbers, starting with its first member. -/
private def tailIndex (j : ℕ) : ℕ ≃ Ioi j where
  toFun n := ⟨j+1+n,by rw [mem_Ioi]; omega⟩
  invFun i := i.val - (j+1)
  left_inv n := by dsimp; omega
  right_inv i := Subtype.ext (Nat.add_sub_of_le (Nat.succ_le_of_lt i.property))

private theorem enlarged (i : ℕ) :
    a.enlarge.amplitude x.val i = a.amplitude x.val i := by cases i <;> rfl

include h

theorem amplitude_pos (i : ℕ) : 0 < a.amplitude x.val i := by
  rw [← enlarged x]
  exact h.data.amplitudes _ _

theorem tail_summable : Summable (fun n : ℕ => a.amplitude x.val (j+1+n)) := by
  simpa only [enlarged] using (h.data.tails x j).1

theorem tail_le : (∑' n : ℕ, a.amplitude x.val (j+1+n)) ≤ 2 * exp (-a.c * a.L j) := by
  simpa only [enlarged, show a.enlarge.c = a.c from rfl,
    show a.enlarge.L = a.L from rfl] using (h.data.tails x j).2.1

theorem rest_series (z : Point) :
    rest a x j z = ∑' n : ℕ, a.amplitude x.val (j+1+n) * packet a x (j+n) z := by
  by_cases hz : z ∈ cell
  · rw [rest,indicator_of_mem hz,series,← (tailIndex j).tsum_eq]
    apply tsum_congr
    intro n
    change a.enlarge.amplitude x.val (j+1+n) * profile x.val (j+1+n) z = _
    rw [h.packet_cell x (j+n) z hz,enlarged x,Nat.add_right_comm j 1 n]
  · simp [rest,packet,indicator_of_notMem hz]

theorem rest_summable (z : Point) :
    Summable fun n : ℕ => a.amplitude x.val (j+1+n) * packet a x (j+n) z :=
  (h.tail_summable x j).of_nonneg_of_le
    (fun n => mul_nonneg (h.amplitude_pos x _).le (h.packet_range x (j+n) z).1)
    (fun n => mul_le_of_le_one_right (h.amplitude_pos x _).le (h.packet_range x (j+n) z).2)

theorem rest_range (z : Point) : rest a x j z ∈ Icc (0 : ℝ) (∑' n : ℕ, a.amplitude x.val (j+1+n)) := by
  rw [h.rest_series]
  exact ⟨tsum_nonneg fun n => mul_nonneg (h.amplitude_pos x _).le (h.packet_range x (j+n) z).1,
    (h.rest_summable x j z).tsum_le_tsum
      (fun n => mul_le_of_le_one_right (h.amplitude_pos x _).le (h.packet_range x (j+n) z).2)
      (h.tail_summable x j)⟩

theorem rest_zero : rest a x j 0 = ∑' n : ℕ, a.amplitude x.val (j+1+n) := by
  simp only [h.rest_series,h.packet_zero,mul_one]

theorem rest_split (z : Point) : rest a x j z =
    a.amplitude x.val (j+1) * packet a x j z + rest a x (j+1) z := by
  rw [h.rest_series, (h.rest_summable x j z).tsum_eq_zero_add,h.rest_series]
  simp only [Nat.add_zero, Nat.add_left_comm, Nat.add_comm]

theorem rest_mono (z : Point) : Antitone (fun i => rest a x i z) := by
  apply antitone_nat_of_succ_le
  intro i
  rw [h.rest_split x i z]
  exact le_add_of_nonneg_left (mul_nonneg (h.amplitude_pos x _).le (h.packet_range x i z).1)

theorem rest_le_one (z : Point) : rest a x j z ≤ 1 := by
  refine (h.rest_mono x z (Nat.zero_le j)).trans ((h.rest_range x 0 z).2.trans ?_)
  simpa only [Nat.zero_add,Nat.add_comm 1] using h.sum_le x

theorem rest_strict (z : Point) (hz : z ≠ 0) : rest a x 0 z < rest a x 0 0 := by
  rw [h.rest_series,h.rest_zero]
  obtain ⟨i,hi⟩ := (h.packet_eventually_zero x z hz).exists
  exact Plateau.strict_tsum (b := fun n => packet a x (0+n) z)
    (fun _ => h.amplitude_pos x _) (h.tail_summable x 0)
    (fun _ => h.packet_range x _ _) ⟨i,by simpa only [Nat.zero_add]⟩

theorem rest_support (z : Point) (hz : rest a x j z ≠ 0) : ‖z‖ ≤ π / 2 := by
  by_contra hn
  apply hz
  rw [h.rest_series]
  refine (tsum_congr ?_).trans tsum_zero
  intro n
  rw [show packet a x (j+n) z = 0 by exact by_contra fun he => hn (h.packet_size x _ z he),
    mul_zero]

omit h in
private theorem rest_cell : EqOn (rest a x j) (a.enlarge.series (Ioi j) x) cell :=
  fun _ hz => indicator_of_mem hz _

theorem rest_even (z : Point) : rest a x j (-z) = rest a x j z :=
  Packets.even (rest_cell x j) (h.rest_support x j) (h.data.even _ x) z

theorem rest_smooth : ContDiff ℝ ∞ (rest a x j) :=
  Packets.smooth (rest_cell x j) (h.rest_support x j) (h.data.smooth _ x).1

theorem rest_jets (k : ℕ) : Continuous fun p : a.enlarge.space × Point =>
    iteratedFDeriv ℝ k (rest a p.1 j) p.2 := by
  apply Packets.jets (G := a.enlarge.series (Ioi j)) (fun y => rest_cell y j)
    (fun y => h.rest_support y j)
  obtain ⟨G,hG⟩ := h.data.continuous (Ioi j) k
  exact ((G.continuous.comp continuous_fst).eval continuous_snd).congr fun p => hG p.1 p.2

theorem rest_continuous :
    Continuous fun p : a.enlarge.space × Point => rest a p.1 j p.2 :=
  Packets.values (F := fun y => rest a y j) (h.rest_jets j 0)

/-- Each term of each tail is constant near the origin. The neighborhoods
need not contain a single common ball of positive radius. -/
theorem rest_flat_all (k : ℕ) (hk : 0 < k) : iteratedFDeriv ℝ k (rest a x j) 0 = 0 := by
  have he := Packets.near (rest_cell x j) (show ‖(0:Point)‖ < π by simpa using pi_pos)
  obtain ⟨v,hv,hb⟩ := a.enlarge.majorants h.cpos h.large h.step
  rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]
  unfold series
  rw [iteratedFDeriv_tsum_apply (fun i : Ioi j => a.enlarge.smooth_term x i)
      (fun m _ => (hv m).subtype (fun i => i ∈ Ioi j))
      (fun m i z _ => hb m i x z) le_top]
  refine (tsum_congr ?_).trans tsum_zero
  rintro ⟨_|n,hi⟩
  · exact (Nat.not_lt_zero j hi).elim
  have hp : a.enlarge.term x (n+1) =ᶠ[𝓝 0] fun _ => a.amplitude x.val (n+1) := by
    have hnear := Packets.near
      (show EqOn (packet a x n) (profile x.val (n+1)) cell from
        fun z hz => h.packet_cell x n z hz) (show ‖(0:Point)‖ < π by simpa using pi_pos)
    filter_upwards [hnear.symm.trans (h.packet_plateau x n)] with y hy
    rw [term,hy,mul_one]
    rfl
  change iteratedFDeriv ℝ k (a.enlarge.term x (n+1)) 0 = 0
  rw [(hp.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_const_of_ne hk.ne']
  rfl

theorem rest_flat (k : ℕ) (hk : 0 < k) : iteratedFDeriv ℝ k (rest a x 0) 0 = 0 :=
  h.rest_flat_all x 0 k hk

end Gsqg.Plane.Core.Box

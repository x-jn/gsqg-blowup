module

public import Gsqg.FrozenSmooth

@[expose] public section

/-!
# The periodic modulation example after Lemma 4.1

This tuning is outside the monotone shear hypotheses. The frequency is
chosen before the profile thickness, while the period can depend on the
actual low frequency in a given profile.
-/

noncomputable section
open Set Real Filter Gsqg.FrozenKernel
open scoped Topology

namespace Gsqg.PeriodicResonance

def V (α : ℝ) := 1 - G α 0 2
def d (α κ : ℝ) := V α - G α κ 0 - G α κ 2
def b (α κ : ℝ) := V α - G α κ 0 + G α κ 2
def a (α κ : ℝ) := Real.sqrt (d α κ / b α κ)

structure Tuning (α κ : ℝ) : Prop where
  hz : 0 < κ
  hV : 0 < V α
  hd : 0 < d α κ
  hb : d α κ < b α κ
  he : d α κ * b α κ = (V α) ^ 2 / 4

variable {α κ : ℝ}

theorem tune (ha : 0 < α) (h1 : α < 1) : ∃ κ : ℝ, Tuning α κ := by
  have hp : 0 < V α := by
    have hn := G_strictAntiOn ha h1 (show (0:ℝ) ≤ 0 from le_rfl)
      (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by norm_num : (0:ℝ) ≤ 2)) (by norm_num)
    rw [G_origin] at hn
    unfold V
    linarith
  let f := fun k => max (d α k) 0 * b α k
  have ht := (tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr h1)).const_mul_atTop (g_pos h1)
  obtain ⟨l,hl,h0⟩ := ((ht.eventually (eventually_gt_atTop (V α))).and
    (self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0))).exists
  have hlp : 0 < l := h0
  have hfl : f l = 0 := by
    have hg : V α < G α l 0 := by rw [G_zero h1 hlp]; exact hl
    have hd : d α l ≤ 0 := by unfold d; linarith [G_pos h1 hlp 2]
    simp [f, max_eq_right hd]
  have hu := (tendsto_rpow_neg_atTop (sub_pos.mpr h1)).const_mul (g α)
  rw [mul_zero, neg_sub] at hu
  obtain ⟨u,hu',hlu⟩ := ((hu.eventually (gt_mem_nhds
    (show 0 < V α / 4 by positivity))).and (eventually_gt_atTop l)).exists
  have hup := hlp.trans hlu
  have hfu : V α ^ 2 / 4 ≤ f u := by
    have hq : g α * u ^ (α-1) < V α / 4 := hu'
    have h2 := (abs_le.mp (G_high ha h1 hup 2)).2
    have h0' := G_zero h1 hup
    have hd : V α / 2 ≤ d α u := by unfold d; linarith
    have hb : V α / 2 ≤ b α u := by unfold b; linarith [G_pos h1 hup 2]
    rw [show V α ^ 2 / 4 = (V α / 2) * (V α / 2) by ring]
    exact mul_le_mul (hd.trans (le_max_left _ _)) hb (by positivity) (le_max_right _ _)
  have hg (v : ℝ) : ContinuousOn (fun k => G α k v) (Icc l u) :=
    fun _ hk => (G_frequency_deriv h1 (hlp.trans_le hk.1) v).continuousAt.continuousWithinAt
  have hc : ContinuousOn f (Icc l u) :=
    let h := (continuousOn_const (c := V α)).sub (hg 0)
    ((h.sub (hg 2)).sup (continuousOn_const (c := (0:ℝ)))).mul (h.add (hg 2))
  obtain ⟨k,hk,he⟩ := intermediate_value_Icc hlu.le hc
    (show V α ^ 2 / 4 ∈ Icc _ _ from ⟨by rw [hfl]; positivity,hfu⟩)
  have hkp := hlp.trans_le hk.1
  have hd : 0 < d α k := by
    by_contra! hn
    simp [f,max_eq_right hn] at he
    nlinarith [sq_pos_of_pos hp]
  refine ⟨k,hkp,hp,hd,?_,?_⟩
  · unfold d b
    linarith [G_pos h1 hkp 2]
  · simpa only [f,max_eq_left hd.le] using he

end Gsqg.PeriodicResonance

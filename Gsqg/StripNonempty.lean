module

public import Gsqg.StripSpace
public import Gsqg.Cutoff
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section

/-!
# Nonemptiness of the strip data space

In `ou:X` (i), enlarge only the freely chosen derivative bounds. Use the
chord of the circle in each coordinate for the periodic cutoff, with the same
plateau and vanishing regions as in the definition of the compact class.
-/

noncomputable section
open Set Real Filter
open scoped ContDiff

namespace Gsqg.StripSpace.Parameters

def productCut (r w : ℝ) (z : Point) : ℝ := Cutoff.bump r z.1 * Cutoff.bump w z.2

def productBound (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * Cutoff.bound i * Cutoff.bound (k-i)

variable {r w : ℝ}

theorem smooth_productCut (hr : 0 < r) (hr' : r ≤ 1) (hw : 0 < w) (hw' : w ≤ 1) :
    ContDiff ℝ ∞ (productCut r w) :=
  ((Cutoff.smooth hr hr').comp contDiff_fst).mul ((Cutoff.smooth hw hw').comp contDiff_snd)

/-- Uniform at every derivative order, independent of the two widths. -/
theorem product_bound (hw : 0 < w) (hwr : w ≤ r) (hr' : r ≤ 1) (k : ℕ) (z : Point) :
    w ^ k * ‖iteratedFDeriv ℝ k (productCut r w) z‖ ≤ productBound k := by
  have hr := hw.trans_le hwr
  have hw' := hwr.trans hr'
  have hf : ContDiff ℝ ∞ (fun x : Point => Cutoff.bump r x.1) :=
    (Cutoff.smooth hr hr').comp contDiff_fst
  have hg : ContDiff ℝ ∞ (fun x : Point => Cutoff.bump w x.2) :=
    (Cutoff.smooth hw hw').comp contDiff_snd
  apply le_trans (mul_le_mul_of_nonneg_left
    (norm_iteratedFDeriv_mul_le hf hg z (n := k) (by simp)) (pow_nonneg hw.le k))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hik := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have h₁ := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw.le hwr i) (norm_nonneg _)).trans
    (Cutoff.deriv_fst hr hr' i z)
  have h₂ := Cutoff.deriv_snd hw hw' (k-i) z
  have hchoose : 0 ≤ (k.choose i : ℝ) := by positivity
  apply le_trans _ (mul_le_mul (mul_le_mul_of_nonneg_left h₁ hchoose) h₂
    (mul_nonneg (pow_nonneg hw.le _) (norm_nonneg _)) (mul_nonneg hchoose (Cutoff.bound_nonneg i)))
  rw [show w ^ k = w ^ i * w ^ (k-i) by rw [← pow_add, Nat.add_sub_of_le hik]]
  exact le_of_eq (by ring)

variable (b : Parameters)

/-- No change to any geometric condition, scale or amplitude interval. -/
def enlarge : Parameters :=
  {b with
    fixedBound := fun j k => max (b.fixedBound j k)
      (if j = 0 then Cutoff.bound k / b.δ ^ k else productBound k)
    commonBound := fun k => max (b.commonBound k) (productBound k)}

theorem width_le_horizontal (hα : 0 < b.α) (n : ℕ) :
    b.width n ≤ Plateau.horizontal b.α (b.L n) := by
  unfold width Plateau.horizontal
  apply le_mul_of_one_le_left (exp_pos _).le
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity))
    (Real.one_le_exp (by positivity))

private theorem profiles_mono {U V : ℕ → ℝ} (h : ∀ k, U k ≤ V k)
    (A B : Set Point) : profiles U A B ⊆ profiles V A B :=
  fun _ hp => ⟨⟨fun k z => (hp.1.1 k z).trans (h k), hp.1.2⟩,hp.2⟩

theorem space_subset : b.space ⊆ b.enlarge.space := by
  intro x hx
  refine ⟨profiles_mono (V := b.enlarge.fixedBound 0) (fun k => le_max_left _ _) _ _ hx.1, ?_⟩
  intro n hn
  refine ⟨(hx.2 n hn).1, profiles_mono ?_ _ _ (hx.2 n hn).2⟩
  intro k
  rw [laterBound, laterBound]
  have hw : 0 < b.width n := exp_pos _
  apply div_le_div_of_nonneg_right _ (pow_nonneg hw.le _)
  change _ ≤ if k ≤ b.cap n then _ else _
  split
  · exact min_le_min (le_max_left _ _) (le_max_left _ _)
  · exact le_max_left _ _

theorem first_nonempty (hδ : 0 < b.δ) (hδ' : b.δ ≤ 1) : b.enlarge.first.Nonempty := by
  let f : Field := fun z => Cutoff.bump b.δ z.2
  have hf : ContDiff ℝ ∞ f := (Cutoff.smooth hδ hδ').comp contDiff_snd
  refine ⟨ofSmooth f hf, ofSmooth_mem f hf _ ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k z
    apply le_trans _ (le_max_right _ _)
    rw [ite_eq_left rfl, le_div_iff₀ (pow_pos hδ k), mul_comm]
    exact Cutoff.deriv_snd hδ hδ' k z
  · exact fun z k => Cutoff.periodic hδ hδ' z.2 k.2
  · exact fun z => Cutoff.even hδ hδ' z.2
  · exact fun z => Cutoff.range hδ hδ' z.2
  · exact fun _ hz => Cutoff.one hδ hδ' hz
  · intro z hz
    have hs : b.δ ≤ |z.2| := le_trans (by linarith : b.δ ≤ 5 / 4 * b.δ) hz.2
    exact Cutoff.zero hδ hδ' hs (abs_le.mpr ⟨hz.1.1.2,hz.1.2.2⟩)

theorem later_nonempty (hα : 0 < b.α) (n : ℕ)
    (hr' : Plateau.horizontal b.α (b.L n) ≤ 1) : (b.enlarge.later n).Nonempty := by
  let r := Plateau.horizontal b.α (b.L n)
  let w := b.width n
  have hw : 0 < w := exp_pos _
  have hwr : w ≤ r := b.width_le_horizontal hα n
  have hr := hw.trans_le hwr
  have hw' := hwr.trans hr'
  have hf := smooth_productCut hr hr' hw hw'
  refine ⟨ofSmooth (productCut r w) hf, ofSmooth_mem _ hf _ ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k z
    rw [laterBound, le_div_iff₀ (pow_pos (show 0 < b.enlarge.width n from hw) k), mul_comm]
    refine (product_bound hw hwr hr' k z).trans ?_
    have hfixed : productBound k ≤ b.enlarge.fixedBound (n+1) k := by
      apply le_trans _ (le_max_right _ _)
      rw [ite_eq_right (Nat.succ_ne_zero n)]
    split
    · exact le_min hfixed (le_max_right _ _)
    · exact hfixed
  · intro z k
    exact congrArg₂ (· * ·) (Cutoff.periodic hr hr' z.1 k.1) (Cutoff.periodic hw hw' z.2 k.2)
  · intro z
    exact congrArg₂ (· * ·) (Cutoff.even hr hr' z.1) (Cutoff.even hw hw' z.2)
  · intro z
    have h₁ := Cutoff.range hr hr' z.1
    have h₂ := Cutoff.range hw hw' z.2
    exact ⟨mul_nonneg h₁.1 h₂.1, (mul_le_of_le_one_left h₂.1 h₁.2).trans h₂.2⟩
  · intro z hz
    have h₁ : |z.1| ≤ 1/2 * r := hz.1
    change Cutoff.bump r z.1 * Cutoff.bump w z.2 = 1
    rw [Cutoff.one hr hr' (show |z.1| ≤ 3/4 * r by linarith),
      Cutoff.one hw hw' hz.2, one_mul]
  · intro z hz
    change Cutoff.bump r z.1 * Cutoff.bump w z.2 = 0
    by_cases h : r ≤ |z.1|
    · rw [Cutoff.zero hr hr' h (abs_le.mpr ⟨hz.1.1.1,hz.1.2.1⟩), zero_mul]
    · have h₂ : 5/4 * w < |z.2| := lt_of_not_ge fun h' => hz.2 ⟨le_of_not_ge h,h'⟩
      rw [Cutoff.zero hw hw' (show w ≤ |z.2| by linarith)
        (abs_le.mpr ⟨hz.1.1.2,hz.1.2.2⟩), mul_zero]

/-- A single lower threshold for the first scale suffices for every later
strip. The choice of cutoff derivative bounds itself has no threshold. -/
theorem nonempty_enlarged :
    ∃ N : ℝ, ∀ a : Parameters, 0 < a.α → a.α < 1 → 0 < a.δ → a.δ ≤ 1 →
      a.c ≤ a.C → N ≤ a.L 0 → (∀ n, a.L (n+1) = a.L n ^ (5/4 : ℝ)) →
        a.enlarge.space.Nonempty := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp Plateau.horizontal_bound
  refine ⟨max 1 N, ?_⟩
  intro a hα hα' hδ hδ' hC hL hstep
  have hscale (n : ℕ) : max 1 N ≤ a.L n := by
    induction n with
    | zero => exact hL
    | succ n ih =>
      rw [hstep]
      exact ih.trans (Real.self_le_rpow_of_one_le ((le_max_left _ _).trans ih) (by norm_num))
  have hprofile (n : ℕ) : (a.enlarge.later n).Nonempty := by
    apply a.later_nonempty hα
    refine (hN (a.L n) ((le_max_right _ _).trans (hscale n)) a.α hα').trans ?_
    rw [Real.exp_le_one_iff]
    exact neg_nonpos.mpr (by positivity)
  choose p hp using hprofile
  obtain ⟨q,hq⟩ := a.first_nonempty hδ hδ'
  refine ⟨(q, fun n => (exp (-a.c * a.L n), p n)), hq, ?_⟩
  intro n _
  have hl := zero_le_one.trans ((le_max_left _ _).trans (hscale n))
  exact ⟨⟨Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hC) hl), le_rfl⟩,hp n⟩

end Gsqg.StripSpace.Parameters

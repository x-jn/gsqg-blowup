module

public import Gsqg.StripSpace

@[expose] public section

/-!
# Summation on the outer data space

Lemma `ou:X` (ii). All estimates are uniform over the actual product of the
amplitude intervals and strip classes. The index set can be all strips or any
tail, and continuity is in every derivative order separately.
-/

noncomputable section
open Set Filter Real
open scoped Topology ContDiff

namespace Gsqg.StripSpace.Parameters

variable (b : Parameters)

def term (x : b.space) (j : ℕ) (z : Point) : ℝ := b.amplitude x j * profile x j z

def series (s : Set ℕ) (x : b.space) (z : Point) : ℝ := ∑' j : s, b.term x j z

theorem smooth_term (x : b.space) (j : ℕ) : ContDiff ℝ ∞ (b.term x j) :=
  ((b.stripBounds x.property).regular j).1.const_smul (b.amplitude x j)

theorem even_series (s : Set ℕ) (x : b.space) (z : Point) :
    b.series s x (-z) = b.series s x z := by
  apply tsum_congr
  intro j
  simp only [term, (b.stripBounds x.property).even]

theorem periodic_series (s : Set ℕ) (x : b.space) : Periodic (b.series s x) := by
  intro z k
  apply tsum_congr
  intro j
  simp only [term, ((b.stripBounds x.property).regular j).2 z k]

theorem component_derivatives (x : b.space) (j k : ℕ) :
    iteratedFDeriv ℝ k (profile x j) = component x j k := by
  cases j with
  | zero => exact value_derivatives x.property.1.1 k
  | succ n => exact value_derivatives (x.property.2 n (mem_univ _)).2.1 k

theorem term_derivatives (x : b.space) (j k : ℕ) (z : Point) :
    iteratedFDeriv ℝ k (b.term x j) z = b.amplitude x j • component x j k z := by
  change iteratedFDeriv ℝ k (fun y => b.amplitude x j • profile x j y) z = _
  rw [iteratedFDeriv_const_smul_apply'
    ((((b.stripBounds x.property).regular j).1).of_le (by simp)).contDiffAt,
    b.component_derivatives x j k]

theorem continuous_amplitude (j : ℕ) : Continuous fun x : b.space => b.amplitude x j := by
  cases j with
  | zero => exact continuous_const
  | succ n => exact ((continuous_apply n).comp continuous_subtypeVal.snd).fst

theorem continuous_component (j : ℕ) : Continuous fun x : b.space => component x j := by
  cases j with
  | zero => exact continuous_subtypeVal.fst
  | succ n => exact ((continuous_apply n).comp continuous_subtypeVal.snd).snd

theorem continuous_term_derivatives (j k : ℕ) :
    Continuous (fun p : b.space × Point => iteratedFDeriv ℝ k (b.term p.1 j) p.2) := by
  simp only [term_derivatives]
  exact ((b.continuous_amplitude j).comp continuous_fst).smul
    (((continuous_apply k).comp ((b.continuous_component j).comp continuous_fst)).eval
      continuous_snd)

theorem amplitudes_later (x : b.space) (n : ℕ) :
    0 ≤ b.amplitude x (n+1) ∧ b.amplitude x (n+1) ≤ exp (-b.c * b.L n) := by
  have h := (b.stripBounds x.property).amp_later n
  exact ⟨(exp_pos _).le.trans h.1, h.2⟩

theorem fixed_bound (k j : ℕ) :
    ∃ B : ℝ, ∀ (x : b.space) z,
      |b.amplitude x j| * ‖iteratedFDeriv ℝ k (profile x j) z‖ ≤ B := by
  cases j with
  | zero =>
    refine ⟨|b.δ ^ b.α| * b.fixedBound 0 k, ?_⟩
    intro x z
    rw [b.component_derivatives]
    exact mul_le_mul_of_nonneg_left (x.property.1.1.1 k z) (abs_nonneg _)
  | succ n =>
    refine ⟨exp (-b.c * b.L n) * b.laterBound n k, ?_⟩
    intro x z
    obtain ⟨ha,ha'⟩ := b.amplitudes_later x n
    rw [b.component_derivatives, abs_of_nonneg ha]
    exact mul_le_mul ha' ((x.property.2 n (mem_univ _)).2.1.1 k z)
      (norm_nonneg _) (exp_pos _).le

theorem common_bound (k n : ℕ) (hk : k ≤ b.cap n) (x : b.space) (z : Point) :
    b.width n ^ k * ‖iteratedFDeriv ℝ k (profile x (n+1)) z‖ ≤ |b.commonBound k| := by
  rw [b.component_derivatives, mul_comm]
  have h := (x.property.2 n (mem_univ _)).2.1.1 k z
  rw [laterBound, ite_eq_left hk] at h
  have hw : 0 < b.width n := exp_pos _
  exact ((le_div_iff₀ (pow_pos hw k)).mp h).trans
    ((min_le_right _ _).trans (le_abs_self _))

private theorem shift {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P (n+1)) :
    ∀ᶠ j in atTop, P j := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine eventually_atTop.mpr ⟨N+1,?_⟩
  rintro (_|n) hn
  · exact (Nat.not_succ_le_zero _ hn).elim
  · exact hN n (Nat.le_of_succ_le_succ hn)

variable (hc : 0 < b.c) (hL : 1 < b.L 0) (hstep : ∀ n, b.L (n+1) = b.L n ^ (5/4 : ℝ))
include hc hL hstep

/-- The fixed order bounds are needed at only finitely many exceptional indices. -/
theorem majorants : ∃ v : ℕ → ℕ → ℝ, (∀ k, Summable (v k)) ∧
    ∀ k j (x : b.space) z, ‖iteratedFDeriv ℝ k (b.term x j) z‖ ≤ v k j := by
  let prev := fun n => b.L (n-1)
  refine FlatSum.uniform_strip_majorants (A := fun x : b.space => b.amplitude x)
    (Q := fun x : b.space => profile x)
    (fun x j => ((b.stripBounds x.property).regular j).1) b.fixed_bound hc
    (L := prev) ?_ ?_ ?_
  · apply shift
    simpa only [prev, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using
      Plateau.scale_eventually_linear hL hstep
  · exact shift (Eventually.of_forall fun n x => b.amplitudes_later x n)
  · intro k
    refine ⟨|b.commonBound k|, abs_nonneg _, shift ?_⟩
    have hcap := (FlatSum.orderCap_tendsto b.threshold (Plateau.scale_tendsto hL hstep)).comp
      (tendsto_add_atTop_nat 1)
    filter_upwards [hcap.eventually_ge_atTop k] with n hn
    exact b.common_bound k n hn

theorem smooth_series (s : Set ℕ) (x : b.space) : SmoothPeriodic (b.series s x) := by
  obtain ⟨v,hv,hb⟩ := b.majorants hc hL hstep
  exact ⟨contDiff_tsum (fun j : s => b.smooth_term x j)
    (fun k _ => (hv k).subtype (fun j => j ∈ s)) (fun k j z _ => hb k j x z), b.periodic_series s x⟩

/-- All derivatives of the strip sum depend continuously on x, uniformly on
compact sets of space including the period cell. -/
theorem continuous_series (s : Set ℕ) (k : ℕ) :
    ∃ G : C(b.space,C(Point,Tensor k)), ∀ x z,
      G x z = iteratedFDeriv ℝ k (b.series s x) z := by
  obtain ⟨v,hv,hb⟩ := b.majorants hc hL hstep
  exact FlatSum.continuous_derivatives (f := fun x (j : s) => b.term x j)
    (fun x j => b.smooth_term x j) (fun m => (hv m).subtype (fun j => j ∈ s))
    (fun m j x z => hb m j x z) k (fun j => b.continuous_term_derivatives j k)

theorem uniform_series (s : Set ℕ) (k : ℕ) :
    TendstoUniformly (fun (r : Finset s) (p : b.space × Point) =>
        iteratedFDeriv ℝ k (fun y => ∑ j ∈ r, b.term p.1 j y) p.2)
      (fun p => iteratedFDeriv ℝ k (b.series s p.1) p.2) atTop := by
  obtain ⟨v,hv,hb⟩ := b.majorants hc hL hstep
  exact FlatSum.uniform_derivatives (f := fun x (j : s) => b.term x j)
    (fun x j => b.smooth_term x j) (fun m => (hv m).subtype (fun j => j ∈ s))
    (fun m j x z => hb m j x z) k

/-- The partial sum estimate used in the contradiction of §6. -/
theorem partial_sums (k : ℕ) :
    ∃ B : ℝ, ∀ (s : Finset ℕ) (x : b.space) (z : Point),
      ‖iteratedFDeriv ℝ k (fun y => ∑ j ∈ s, b.term x j y) z‖ ≤ B := by
  obtain ⟨v,hv,hb⟩ := b.majorants hc hL hstep
  exact ⟨∑' j, v k j, FlatSum.partial_bound b.smooth_term hv hb k⟩

local instance : CompactSpace cell := isCompact_iff_compactSpace.mp isCompact_Icc

/-- Sum of the supremum norms up to and including order k. -/
def profileNorm (k : ℕ) (p : Profile) : ℝ :=
  ∑ m ∈ Finset.range (k+1), ‖(p m).restrict cell‖

/-- Uniform summability of the full Cᵏ norms as asserted in `ou:X` (ii). -/
theorem uniform_norms (k : ℕ) :
    ∃ B : ℝ, ∀ x : b.space,
      Summable (fun j => |b.amplitude x j| * profileNorm k (component x j)) ∧
      (∑' j, |b.amplitude x j| * profileNorm k (component x j)) ≤ B := by
  obtain ⟨v,hv,hb⟩ := b.majorants hc hL hstep
  let g := fun j => ∑ m ∈ Finset.range (k+1), v m j
  have hg : Summable g := summable_sum (s := Finset.range (k+1)) (fun m _ => hv m)
  refine ⟨∑' j, g j, ?_⟩
  intro x
  let f := fun j => |b.amplitude x j| * profileNorm k (component x j)
  have hn (j) : 0 ≤ f j := mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun m _ => norm_nonneg ((component x j m).restrict cell))
  have hl (j) : f j ≤ g j := by
    unfold f g profileNorm
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    have hv₀ := (norm_nonneg _).trans (hb m j x 0)
    rcases (abs_nonneg (b.amplitude x j)).eq_or_lt with hzero | hpos
    · rw [← hzero, zero_mul]
      exact hv₀
    rw [mul_comm, ← le_div_iff₀ hpos]
    apply (ContinuousMap.norm_le _ (div_nonneg hv₀ hpos.le)).mpr
    intro z
    rw [le_div_iff₀ hpos, mul_comm]
    have h := hb m j x z
    rw [term_derivatives, norm_smul, Real.norm_eq_abs] at h
    exact h
  have hf := hg.of_nonneg_of_le hn hl
  exact ⟨hf, hf.tsum_le_tsum hl hg⟩

end Gsqg.StripSpace.Parameters

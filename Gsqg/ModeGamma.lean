module

public import Gsqg.ModeSmooth
public import Gsqg.FrontGainBounds

@[expose] public section

/-!
# Uniform derivatives of γ in Lemma 2.6(ii)

Oddness cancels the constant Gκ(0) before differentiation. After this
cancellation we can put every derivative on the fixed compactly supported
profile and estimate the undifferentiated correction on a fixed interval.
This gives (fr:dgamma) also for n = 0, uniformly up to both endpoints.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff

namespace Gsqg.ModeGamma

open Weighted WeightedBlock FrontGainBounds
open ModeSmooth (γ)
open FrozenKernel (R G)

variable (F : Front) (r : Regime)

theorem profile_eq : p F = extension F (-1) (fun _ => 1) := by
  funext y
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · simp [p, extension, bump, Real.sign_of_neg hy, hy.not_gt, neg_pos.mpr hy, F.even]
  · simp [p, extension, bump]
  · simp [p, extension, bump, Real.sign_of_pos hy, hy, not_lt.mpr (neg_nonpos.mpr hy.le)]

theorem p_smooth : ContDiff ℝ ∞ (p F) := by
  rw [profile_eq,contDiff_infty]
  exact fun n => extension_smooth F (-1) (n := n) contDiffOn_const

theorem p_support : tsupport (p F) ⊆ both F := by
  rw [profile_eq]
  exact extension_support ..

theorem p_compact : HasCompactSupport (p F) :=
  (GraphFront.both_compact F).of_isClosed_subset isClosed_closure (p_support F)

theorem p_integral : ∫ y, p F y = 0 := by
  have h := integral_neg_eq_self (μ := volume) (p F)
  simp only [p_odd, integral_neg] at h
  linarith

theorem signed_row (j : ℝ) (hj : 0 ≤ j) (x : ℝ) :
    average F (M (physicalKernel r hj) (-1) x) =
      ∫ y, G r.α j (x-y) * p F y := by
  rw [profile_eq, ← congrFun (folded_eq F r.hα r.h1 hj (-1) (n := 0)
    (f := fun _ => 1) contDiffOn_const) x]
  simp [WeightedBlock.average,M,physicalKernel,folded,μ]

def correction (x : ℝ) := ∫ y, R r.α r.κ y * p F (x-y)

theorem gamma_eq :
    γ F (physical r) = fun x => r.B*x + correction F r x := by
  funext x
  change r.B*x + average F (M (physicalKernel r (le_refl 0)) (-1) x) -
    average F (M (physicalKernel r r.hk.le) (-1) x) = _
  rw [signed_row,signed_row,add_sub_assoc]
  congr 1
  have hi (j : ℝ) (hj : 0 ≤ j) : Integrable (fun y => G r.α j (x-y) * p F y) :=
    (((FrozenKernel.G_continuous r.hα r.h1 hj).comp
      (continuous_const.sub continuous_id)).mul (p_smooth F).continuous
      ).integrable_of_hasCompactSupport (p_compact F).mul_left
  have hc : Integrable (fun y => G r.α r.κ 0 * p F y) :=
    ((p_smooth F).continuous.integrable_of_hasCompactSupport (p_compact F)).const_mul _
  have hs : correction F r x = ∫ y, R r.α r.κ (x-y) * p F y :=
    convolution_mul_swap (f := R r.α r.κ) (g := p F) (μ := volume) (x := x)
  simp only [hs,R,add_mul,sub_mul]
  have hi₀ : Integrable (fun y => G r.α 0 (x-y) * p F y - G r.α r.κ (x-y) * p F y) :=
    (hi 0 le_rfl).sub (hi _ r.hk.le)
  rw [integral_add hi₀ hc,
    integral_sub (hi 0 le_rfl) (hi _ r.hk.le), integral_const_mul,p_integral,mul_zero,add_zero]

theorem correction_smooth : ContDiff ℝ ∞ (correction F r) :=
  (p_compact F).contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (FrozenKernel.R_C1 r.hα r.h1 r.hk).continuous.locallyIntegrable (p_smooth F)

theorem smooth : ContDiff ℝ ∞ (γ F (physical r)) := by
  rw [gamma_eq]
  exact (contDiff_const.mul contDiff_id).add (correction_smooth F r)

theorem formula (n : ℕ) (x : ℝ) :
    iteratedDeriv n (γ F (physical r)) x =
    r.B * iteratedDeriv n id x + ∫ y, R r.α r.κ y * iteratedDeriv n (p F) (x-y) := by
  have hi : ContDiff ℝ n (fun y : ℝ => r.B * id y) := contDiff_const.mul contDiff_id
  have hs : ContDiff ℝ n (correction F r) := (correction_smooth F r).of_le (by simp)
  rw [gamma_eq]
  change iteratedDeriv n (fun i => r.B * id i + correction F r i) x = _
  rw [iteratedDeriv_fun_add hi.contDiffAt hs.contDiffAt,iteratedDeriv_const_mul_field]
  unfold correction
  rw [source_jet (FrozenKernel.R_C1 r.hα r.h1 r.hk).continuous.locallyIntegrable
      ((p_smooth F).of_le (by simp)) (p_compact F)]


variable {α : ℝ}

/-- Low frequency uses the small derivative of R on a compact window.
At high frequency the Hölder bounds on the two increments suffice. -/
theorem correction_bound (ha : 0 < α) (h1 : α < 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ t : Regime, t.α = α → ∀ v : ℝ, |v| ≤ 3 →
      |R t.α t.κ v| ≤ A * low (physical t) := by
  obtain ⟨a,b,ha',hb,hR⟩ := FrozenKernel.R_bounds ha h1
  have hc := FrozenKernel.C_pos ha h1
  refine ⟨max (2 * FrozenKernel.C α * 3 ^ (1-α)) (9*b),by positivity,?_⟩
  intro t ht v hv
  subst α
  by_cases hh : 1 ≤ t.κ ^ (1+t.α)
  · rw [show low (physical t) = 1 from min_eq_left hh,mul_one]
    refine le_trans ?_ (le_max_left _ _)
    have hh' (j : ℝ) (hj : 0 ≤ j) :
        |G t.α j v - G t.α j 0| ≤ FrozenKernel.C t.α * 3 ^ (1-t.α) := by
      refine (FrozenKernel.G_holder ha h1 hj v 0).trans ?_
      rw [sub_zero]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) hv (sub_nonneg.mpr h1.le)) hc.le
    have he : R t.α t.κ v =
        (G t.α 0 v - G t.α 0 0) - (G t.α t.κ v - G t.α t.κ 0) := by
      rw [R,FrozenKernel.G_origin]
      ring
    rw [he]
    refine (abs_sub _ _).trans ?_
    linarith only [hh' 0 le_rfl, hh' _ t.hk.le]
  · rw [show low (physical t) = t.κ ^ (1+t.α) from min_eq_right (le_of_not_ge hh)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by
      have := t.hk
      positivity))
    have h := ModeScale.correction_lip t ha' hb hR
      (show |v| ∈ Icc (0:ℝ) 3 from ⟨abs_nonneg _,hv⟩)
      (show (0:ℝ) ∈ Icc (0:ℝ) 3 by norm_num)
    have h₀ : R t.α t.κ 0 = 0 := by simp [R]
    have he : R t.α t.κ |v| = R t.α t.κ v := by simp only [R,FrozenKernel.G_abs]
    rw [sub_zero, abs_abs,h₀,sub_zero,he] at h
    have := t.hk
    linarith only [h,mul_le_mul_of_nonneg_left hv
      (show 0 ≤ b * t.κ ^ (1+t.α) * 3 by positivity)]

theorem jet_integrable (n : ℕ) : Integrable (iteratedDeriv n (p F)) :=
  ((p_smooth F).continuous_iteratedDeriv (m := n) (by simp)).integrable_of_hasCompactSupport
    (IsCompact.of_isClosed_subset (p_compact F) isClosed_closure (support_jet n (p F)))

theorem convolution_bound (n : ℕ) {A : ℝ}
    (hr : ∀ v : ℝ, |v| ≤ 3 → |R r.α r.κ v| ≤ A * low (physical r))
    (x : ℝ) (hx : x ∈ plus F) :
    |∫ y, R r.α r.κ y * iteratedDeriv n (p F) (x-y)| ≤
      A * low (physical r) * ∫ y, ‖iteratedDeriv n (p F) y‖ := by
  have he : (∫ y, R r.α r.κ y * iteratedDeriv n (p F) (x-y)) =
      ∫ y, R r.α r.κ (x-y) * iteratedDeriv n (p F) y :=
    convolution_mul_swap (f := R r.α r.κ) (g := iteratedDeriv n (p F)) (μ := volume) (x := x)
  rw [he,← Real.norm_eq_abs,← integral_const_mul]
  refine norm_integral_le_of_norm_le ((jet_integrable F n).norm.const_mul _) ?_
  filter_upwards with y
  rw [norm_mul,Real.norm_eq_abs]
  by_cases hy : y ∈ tsupport (iteratedDeriv n (p F))
  · have ht := GraphFront.both_small F (p_support F (support_jet n (p F) hy))
    have hx' := slab F hx
    have hd : |x-y| ≤ 3 := abs_le.mpr (by constructor <;> linarith [ht.1,ht.2])
    exact mul_le_mul_of_nonneg_right (hr _ hd) (norm_nonneg _)
  · rw [image_eq_zero_of_notMem_tsupport hy,norm_zero,mul_zero,mul_zero]

theorem bound (ha : 0 < α) (h1 : α < 1) (n : ℕ) :
    ∃ J : ℝ, 0 < J ∧ ∀ t : Regime, t.α = α → ∀ x ∈ plus F,
      |iteratedDeriv n (γ F (physical t)) x| ≤ J * θ (physical t) := by
  obtain ⟨A,hA,hR⟩ := correction_bound ha h1
  let I := ∫ y, ‖iteratedDeriv n (p F) y‖
  have hI : 0 ≤ I := integral_nonneg fun _ => norm_nonneg _
  refine ⟨2 + A*I, by positivity, ?_⟩
  intro t ht x hx
  have hh : |iteratedDeriv n (id : ℝ → ℝ) x| ≤ 2 := by
    rw [iteratedDeriv_id]
    split_ifs
    · exact abs_le.mpr (by constructor <;> linarith [(slab F hx).1,(slab F hx).2])
    · norm_num
    · norm_num
  rw [formula]
  refine (abs_add_le _ _).trans ((add_le_add (b := t.B * 2) ?_ (convolution_bound F t n
    (hR t ht) x hx)).trans ?_)
  · rw [abs_mul, abs_of_nonneg t.hB]
    exact mul_le_mul_of_nonneg_left hh t.hB
  · change t.B * 2 + A * low (physical t) * I ≤ (2+A*I) * (t.B + low (physical t))
    linarith only [low_pos (physical t),mul_nonneg (mul_nonneg hA.le hI) t.hB]


end Gsqg.ModeGamma

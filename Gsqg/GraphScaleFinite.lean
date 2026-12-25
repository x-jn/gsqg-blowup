module

public import Gsqg.GraphScale
public import Gsqg.TruncatedGeneral
public import Gsqg.KernelAssembly

@[expose] public section

/-!
# Uniform frequency modulus for the finite strip

The finite-cutoff case of Lemma 3.20(b). A smooth partition at the
inverse frequency removes the inner boundary terms in the two integrations
by parts. All constants are independent of d.
-/

noncomputable section

open MeasureTheory Set Filter Finset
open Gsqg.CauchyKernel
open Gsqg.VerticalJet (Jet)
namespace Gsqg.GraphScaleFinite
open GraphScale (linear linearCost linearCost_nonneg linear_sub)
variable {α c l l' : ℝ}

open scoped Topology ContDiff
open TruncatedDrift (Window)

variable {ρ : ℝ → ℝ} {d κ v x a b : ℝ}

/-- Weighted derivative estimates at a point away from the singularity.
This formulation is invariant under dilation of a smooth window. -/
structure Two (f : ℝ → ℝ) (x A : ℝ) : Prop where
  smooth : ContDiffAt ℝ ∞ f x
  bound : ∀ i ≤ 2, |iteratedDeriv i f x| * |x|^i ≤ A

theorem Two.mul {f g : ℝ → ℝ} (hf : Two f x a) (hg : Two g x b) :
    Two (fun r => f r * g r) x (4*(a*b)) := by
  refine ⟨hf.smooth.mul hg.smooth, fun i hi => ?_⟩
  rw [iteratedDeriv_fun_mul (n := i) (hf.smooth.of_le (by simp)) (hg.smooth.of_le (by simp))]
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) (by positivity)).trans ?_
  rw [sum_mul]
  have ha := (mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) 0)).trans
    (hf.bound 0 (by omega))
  have hb := (mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) 0)).trans
    (hg.bound 0 (by omega))
  calc
    _ ≤ ∑ j ∈ range (i+1), (i.choose j : ℝ) * (a*b) := by
      refine sum_le_sum fun j hj => ?_
      have hji := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [abs_mul,abs_mul,Nat.abs_cast]
      have he : |x|^i = |x|^j * |x|^(i-j) := by rw [← pow_add, Nat.add_sub_of_le hji]
      rw [he]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (mul_le_mul
        (hf.bound j (hji.trans hi)) (hg.bound (i-j) (by omega)) (by positivity) ha)
        (Nat.cast_nonneg (i.choose j)))
      ring
    _ ≤ _ := by
      rw [← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      exact mul_le_mul_of_nonneg_right (by interval_cases i <;> norm_num) (by positivity)

theorem Two.identity (x : ℝ) : Two (fun r => r) x |x| := by
  refine ⟨contDiffAt_id, fun i hi => ?_⟩
  interval_cases i <;> simp [iteratedDeriv_fun_id]

theorem Two.radial (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hx : x ≠ 0) (v : ℝ) :
    Two (potential α c v) x (64*c*|x|^(-α)) := by
  have he : (v,x) ≠ (0,0) := by simp [hx]
  refine ⟨?_, fun i hi => ?_⟩
  · unfold potential
    apply contDiffAt_const.mul
    exact (contDiffAt_const.add (contDiffAt_id.pow 2)).rpow_const_of_ne
      (by dsimp; positivity)
  have h := vertical_bound i h₀ h₁ hc he
  have hp := abs_pos.mpr hx
  have hw := Real.rpow_le_rpow_of_nonpos hp (abs_second_le_radius v x)
    (by linarith [Nat.cast_nonneg (α := ℝ) i] : -α - (i:ℝ) ≤ 0)
  have hd := h.trans (mul_le_mul_of_nonneg_left hw (by positivity))
  refine (mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ |x|^i)).trans ?_
  rw [mul_assoc, ← Real.rpow_natCast |x| i, ← Real.rpow_add hp, sub_add_cancel]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  interval_cases i <;> norm_num [Nat.factorial] <;> linarith

theorem window_cost (hρ : Window ρ) (hs : ContDiff ℝ ∞ ρ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ u x : ℝ, Two (fun r => ρ (u*r)) x A ∧
      Two (fun r => 1-ρ (u*r)) x A := by
  have hc : HasCompactSupport ρ :=
    HasCompactSupport.of_support_subset_isCompact (K := Icc (-1:ℝ) 1) isCompact_Icc
      (fun x hx => abs_le.mp (le_of_not_ge fun h => hx (hρ.support x h)))
  have hi (i : ℕ) : HasCompactSupport (fun x => iteratedDeriv i ρ x * x^i) :=
    (show HasCompactSupport (iteratedDeriv i ρ) from
      IsCompact.of_isClosed_subset hc isClosed_closure (FrontGainBounds.support_jet i ρ)).mul_right
  choose M hM using fun i : ℕ => (hi i).exists_bound_of_continuous
    ((hs.continuous_iteratedDeriv i (by simp)).mul (by fun_prop))
  have hp (i) := (norm_nonneg _).trans (hM i 0)
  let A := 1 + ∑ i ∈ range 3, M i
  have hA : 1 ≤ A := le_add_of_nonneg_right (sum_nonneg fun i _ => hp i)
  refine ⟨A,hA, fun u x => ?_⟩
  have hw : Two (fun r => ρ (u*r)) x A := by
    refine ⟨(hs.comp (show ContDiff ℝ ∞ (fun t => u*t) by fun_prop)).contDiffAt, fun i hi => ?_⟩
    rw [iteratedDeriv_comp_const_mul (n := i) (hs.of_le (by simp))]
    have h : M i ≤ A := (single_le_sum (f := M) (fun j _ => hp j)
      (mem_range.mpr (by omega : i < 3))).trans (le_add_of_nonneg_left zero_le_one)
    refine (le_of_eq ?_).trans ((hM i (u*x)).trans h)
    simp only [Real.norm_eq_abs, abs_mul, abs_pow, mul_pow]
    ring
  refine ⟨hw,contDiffAt_const.sub hw.smooth, fun i hi => ?_⟩
  rcases eq_or_ne i 0 with rfl|h
  · rw [iteratedDeriv_zero, pow_zero,mul_one, abs_sub_comm, ← Real.norm_eq_abs]
    exact (hρ.error _).trans hA
  · rw [iteratedDeriv_const_sub (Nat.pos_of_ne_zero h),iteratedDeriv_neg,abs_neg]
    exact hw.bound i hi

/-- The far part of the frequency derivative. Its smoothness at the
origin is a consequence of the plateau of the window. -/
def far (ρ : ℝ → ℝ) (α c d κ v x : ℝ) :=
  (1-ρ (κ*x)) * (x * (ρ (d⁻¹*x) * potential α c v x))

theorem far_zero (hρ : Window ρ) (hx : |κ*x| < 1/2) (α c d v : ℝ) :
    far ρ α c d κ v =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [(show Continuous (fun r => |κ*r|) by fun_prop).continuousAt.eventually
    (gt_mem_nhds hx)] with r hr
  have hh : |κ*r| < 1/2 := hr
  rw [far, hρ.plateau (κ*r) hh.le, sub_self, zero_mul]

theorem far_compact (hρ : Window ρ) (hd : 0 < d) (α c κ v : ℝ) :
    HasCompactSupport (far ρ α c d κ v) := by
  refine HasCompactSupport.of_support_subset_isCompact (K := Icc (-d) d) isCompact_Icc ?_
  intro x hx
  refine abs_le.mp (le_of_not_ge fun h => hx ?_)
  have he : 1 ≤ |d⁻¹*x| := by
    rw [abs_mul,abs_inv,abs_of_pos hd, ← div_eq_inv_mul,one_le_div hd]
    exact h
  simp [far,hρ.support _ he]

def farCost (A c : ℝ) := 4*(A*(4*(4*(A*(64*c)))))

theorem far_two {A : ℝ} (hA : ∀ u x : ℝ, Two (fun r => ρ (u*r)) x A ∧
      Two (fun r => 1-ρ (u*r)) x A)
    (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c) (hx : x ≠ 0) (d κ v : ℝ) :
    Two (far ρ α c d κ v) x (farCost A c * |x|^(-α) * |x|) := by
  have h := (hA κ x).2.mul
    ((Two.identity x).mul ((hA d⁻¹ x).1.mul (Two.radial h₀ h₁ hc hx v)))
  unfold far farCost
  convert h using 1
  ring


def oneTail (α R : ℝ) := (Ioi R).indicator (fun x : ℝ => x^(-α-1))

def exterior (α R x : ℝ) := oneTail α R x + oneTail α R (-x)

theorem exterior_i (h₀ : 0 < α) {R : ℝ} (hR : 0 < R) :
    Integrable (exterior α R) ∧
    (∫ x, exterior α R x) = 2 * R^(-α) / α := by
  have h : Integrable (oneTail α R) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -α-1 < -1) hR).integrable_indicator
      measurableSet_Ioi
  refine ⟨h.add h.comp_neg,?_⟩
  unfold exterior
  rw [integral_add h h.comp_neg,integral_neg_eq_self]
  unfold oneTail
  rw [integral_indicator measurableSet_Ioi,
    integral_Ioi_rpow_of_lt (by linarith : -α-1 < -1) hR,
    show -α-1+1 = -α by ring]
  ring

theorem exterior_pos {R : ℝ} (hR : 0 < R) (α x : ℝ) : 0 ≤ exterior α R x := by
  have h (t : ℝ) : 0 ≤ oneTail α R t := by
    unfold oneTail
    by_cases ht : t ∈ Ioi R
    · rw [indicator_of_mem ht]
      exact Real.rpow_nonneg (hR.trans (Set.mem_Ioi.mp ht)).le _
    · rw [indicator_of_notMem ht]
  exact add_nonneg (h _) (h _)

theorem exterior_on {R : ℝ} (hR : 0 < R) (h : R < |x|) (α : ℝ) :
    exterior α R x = |x|^(-α-1) := by
  unfold exterior oneTail
  rcases le_total 0 x with hp|hp
  · rw [abs_of_nonneg hp] at h ⊢
    rw [indicator_of_mem (Set.mem_Ioi.mpr h),
      indicator_of_notMem (show -x ∉ Ioi R by simp only [Set.mem_Ioi, not_lt]; linarith),add_zero]
  · rw [abs_of_nonpos hp] at h ⊢
    rw [indicator_of_notMem (show x ∉ Ioi R by simp only [Set.mem_Ioi, not_lt]; linarith),
      indicator_of_mem (Set.mem_Ioi.mpr h),zero_add]

variable {A : ℝ} (hp : 1 ≤ A)
    (hA : ∀ u x : ℝ, Two (fun r => ρ (u*r)) x A ∧ Two (fun r => 1-ρ (u*r)) x A)

include hp hA in
theorem far_bound (hρ : Window ρ) (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hk : 0 < κ) (d v x : ℝ) :
    ‖iteratedDeriv 2 (far ρ α c d κ v) x‖ ≤ farCost A c * exterior α (4*κ)⁻¹ x := by
  have hR : 0 < (4*κ)⁻¹ := by positivity
  have hp' : 0 < A := by linarith
  have hC : 0 ≤ farCost A c := by unfold farCost; positivity
  by_cases hx : |x| ≤ (4*κ)⁻¹
  · have hz : |κ*x| < 1/2 := by
      rw [abs_mul, abs_of_pos hk]
      exact (mul_le_mul_of_nonneg_left hx hk.le).trans_lt (by field_simp; linarith)
    rw [(far_zero hρ hz α c d v).iteratedDeriv_eq,iteratedDeriv_const, ite_eq_right (by norm_num : 2 ≠ 0),
      norm_zero]
    exact mul_nonneg hC (exterior_pos hR _ _)
  · have hx' := hR.trans (lt_of_not_ge hx)
    rw [Real.norm_eq_abs, exterior_on hR (lt_of_not_ge hx)]
    have h := (far_two hA h₀ h₁ hc (abs_pos.mp hx') d κ v).bound 2 le_rfl
    apply le_of_mul_le_mul_right _ (by positivity : 0 < |x|^2)
    refine h.trans_eq ?_
    rw [Real.rpow_sub_one hx'.ne']
    field_simp

def farFactor (α c A : ℝ) := farCost A c * (2 * 4^α / α)

include hp hA in
theorem far_integral (hρ : Window ρ) (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hd : 0 < d) (hk : 0 < κ) (v : ℝ) :
    |∫ x, far ρ α c d κ v x * (-Real.sin (κ*x))| ≤ farFactor α c A * κ^(α-2) := by
  have hs : ContDiff ℝ ∞ (far ρ α c d κ v) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases h : x = 0
    · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
      exact far_zero hρ (by rw [h]; norm_num) α c d v
    · exact (far_two hA h₀ h₁ hc h d κ v).smooth
  obtain ⟨hi, he⟩ := exterior_i h₀ (show 0 < (4*κ)⁻¹ by positivity)
  have ht : Integrable (iteratedDeriv 2 (far ρ α c d κ v)) :=
    (hs.continuous_iteratedDeriv 2 (by simp)).integrable_of_hasCompactSupport
      (IsCompact.of_isClosed_subset (far_compact hρ hd α c κ v)
        isClosed_closure (FrontGainBounds.support_jet 2 _))
  have h := KernelTailGeneral.rapid hs (far_compact hρ hd α c κ v) κ (Real.pi/2) 2
  simp only [Real.cos_add_pi_div_two,abs_of_pos hk] at h
  apply le_of_mul_le_mul_left _ (pow_pos hk 2)
  refine h.trans ((integral_mono ht.norm (hi.const_mul (farCost A c))
    (far_bound hp hA hρ h₀ h₁ hc hk d v)).trans_eq ?_)
  rw [integral_const_mul,he,Real.inv_rpow (by positivity),
    Real.rpow_neg (by positivity),inv_inv,Real.mul_rpow (by norm_num) hk.le,
    Real.rpow_sub hk,Real.rpow_two]
  unfold farFactor
  field_simp


/-- The near part costs support length times an L∞ bound. The derivative
of the cosine supplies the factor of x at the singularity. -/
def near (ρ : ℝ → ℝ) (α c d κ v x : ℝ) :=
  ρ (κ*x) * (x * (ρ (d⁻¹*x) * potential α c v x)) * (-Real.sin (κ*x))

theorem near_integral (hρ : Window ρ) (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hk : 0 < κ) (d v : ℝ) :
    |∫ x, near ρ α c d κ v x| ≤ 2*c * κ^(α-2) := by
  let B := c * (κ⁻¹)^(1-α)
  let I := Icc (-κ⁻¹) κ⁻¹
  have hb : 0 ≤ B := by unfold B; positivity
  have hi : Integrable (I.indicator (fun _ => B)) :=
    (integrableOn_const (s := I) measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have he : (∫ x, I.indicator (fun _ => B) x) = 2*c*κ^(α-2) := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul]
    unfold B
    rw [Real.volume_real_Icc_of_le (by linarith [inv_pos.mpr hk]), Real.inv_rpow hk.le,
      ← Real.rpow_neg hk.le, show -(1-α)=α-1 by ring,Real.rpow_sub_one hk.ne',
      Real.rpow_sub hk,Real.rpow_two]
    field_simp; ring
  rw [← he, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hi (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ I
  · rw [indicator_of_mem hx]
    by_cases h : x = 0
    · simpa [near,h] using hb
    have hp := abs_pos.mpr h
    have H := Real.rpow_le_rpow_of_nonpos hp (abs_second_le_radius v x) (neg_nonpos.mpr h₀.le)
    have hG : |potential α c v x| ≤ c * |x|^(-α) := by
      rw [potential,rpow_radius,abs_of_nonneg (by unfold radius; positivity)]
      exact mul_le_mul_of_nonneg_left H hc
    have hR : |x| ≤ κ⁻¹ := abs_le.mpr hx
    rw [near, Real.norm_eq_abs, abs_mul,abs_neg,abs_mul,abs_mul,abs_mul]
    refine (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans ?_
    refine (mul_le_of_le_one_left (by positivity) (hρ.bound _)).trans ?_
    refine (mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (abs_nonneg _) (hρ.bound _)).trans hG) (abs_nonneg _)).trans ?_
    rw [mul_left_comm, mul_comm |x|, ← Real.rpow_add_one hp.ne', add_comm (-α), ← sub_eq_add_neg]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp.le hR (by linarith)) hc
  · have h : 1 ≤ |κ*x| := by
      rw [abs_mul,abs_of_pos hk, ← inv_le_iff_one_le_mul₀' hk]
      exact le_of_not_ge (fun hu => hx (abs_le.mp hu))
    simp [indicator_of_notMem hx,near,hρ.support _ h]

def slope (ρ : ℝ → ℝ) (α d v κ x : ℝ) :=
  -(Real.sin (κ*x)) * x * cutoff ρ d α (HeatKernel.coefficient α) x v

theorem finite_derivative (hρ : Window ρ) (h₀ : 0 < α) (h₁ : α < 1) (hd : 0 < d)
    (v κ : ℝ) :
    Integrable (slope ρ α d v κ) ∧
    HasDerivAt (fun t => TruncatedGeneral.finite ρ α d t v)
      (∫ x, slope ρ α d v κ x) κ := by
  let K := fun x => cutoff ρ d α (HeatKernel.coefficient α) x v
  let f := fun t x => Real.cos (t*x) * K x
  have hi : Integrable K := TruncatedGeneral.finite_int hρ h₀ h₁ hd v
  have hm (t : ℝ) : Integrable (f t) := TruncatedGeneral.finite_cos_int hρ h₀ h₁ hd t v
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := slope ρ α d v)
    Filter.univ_mem (.of_forall fun t => (hm t).1) (hm κ) ?_ ?_ (hi.norm.const_mul d) ?_
  · exact (show Continuous (fun x => -(Real.sin (κ*x)) * x) by fun_prop
      ).aestronglyMeasurable.mul hi.1
  · refine ae_of_all _ fun x t _ => ?_
    change ‖-(Real.sin (t*x)) * x * K x‖ ≤ _
    rw [norm_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_neg]
    rcases le_total |x| d with h|h
    · exact mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans h) (norm_nonneg _)
    · have he : K x = 0 := by
        have hh : 1 ≤ |x/d| := by rw [abs_div,abs_of_pos hd,one_le_div hd]; exact h
        simp [K,cutoff,hρ.support _ hh]
      simp [he]
  · refine ae_of_all _ fun x t _ => ?_
    simpa only [one_mul, f, slope,K] using
      (((hasDerivAt_id' t).mul_const x).cos.mul_const (K x))


def finiteCost (α A : ℝ) :=
  2*HeatKernel.coefficient α + farFactor α (HeatKernel.coefficient α) A

include hp in
theorem finiteCost_pos (h₀ : 0 < α) (h₁ : α < 1) : 0 < finiteCost α A := by
  have hc := HeatKernel.coefficient_pos h₀ h₁
  have ha : 0 < A := by linarith
  unfold finiteCost farFactor farCost
  positivity

include hp hA in
/-- Uniform in d. The singularity is integrated directly on the small
interval, and the remaining smooth compactly supported term uses two
integrations by parts. -/
theorem slope_bound (hρ : Window ρ) (h₀ : 0 < α) (h₁ : α < 1)
    (hd : 8 ≤ d) (hk : 0 < κ) (hv : |v| ≤ 3) :
    ‖deriv (fun t => TruncatedGeneral.finite ρ α d t v) κ‖ ≤ finiteCost α A * κ^(α-2) := by
  let c := HeatKernel.coefficient α
  have hc : 0 < c := HeatKernel.coefficient_pos h₀ h₁
  have hd' : 0 < d := by linarith
  obtain ⟨hi,hh⟩ := finite_derivative hρ h₀ h₁ hd' v κ
  let f := fun x => far ρ α c d κ v x * (-Real.sin (κ*x))
  have hs : Continuous (far ρ α c d κ v) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases h : x = 0
    · exact continuousAt_const.congr (far_zero hρ (by rw [h]; norm_num : |κ*x| < 1/2) α c d v).symm
    · exact (far_two hA h₀ h₁ hc.le h d κ v).smooth.continuousAt
  have hf : Integrable f :=
    (hs.mul (by fun_prop)).integrable_of_hasCompactSupport (far_compact hρ hd' α c κ v).mul_right
  have he : slope ρ α d v κ - f = near ρ α c d κ v := by
    funext x
    have hvx : potential α (HeatKernel.coefficient α) x v = potential α c v x := by
      unfold potential c
      rw [add_comm]
    rw [Pi.sub_apply,slope,cutoff_eq _ _ _ hρ.plateau hd (by linarith),hvx,div_eq_inv_mul]
    unfold f far near
    ring
  rw [hh.deriv,Real.norm_eq_abs,finiteCost,add_mul]
  have h := near_integral hρ h₀ h₁ hc.le hk d v
  rw [← he, show (∫ x, (slope ρ α d v κ - f) x) = _ from integral_sub hi hf] at h
  refine le_trans ?_ (add_le_add h (far_integral hp hA hρ h₀ h₁ hc.le hd' hk v))
  simpa only [sub_add_cancel] using
    abs_add_le ((∫ x, slope ρ α d v κ x) - (∫ x, f x)) (∫ x, f x)

include hp hA in
theorem finite_lip_ordered (hρ : Window ρ) (h₀ : 0 < α) (h₁ : α < 1)
    (hd : 8 ≤ d) (ha : 0 < a) (hb : a ≤ b) (hv : |v| ≤ 3) :
    |TruncatedGeneral.finite ρ α d a v - TruncatedGeneral.finite ρ α d b v| ≤
      finiteCost α A * a^(α-2) * (b-a) := by
  have hdif (t : ℝ) (_ : t ∈ Icc a b) :
      DifferentiableAt ℝ (fun u => TruncatedGeneral.finite ρ α d u v) t :=
    (finite_derivative hρ h₀ h₁ (by linarith : 0 < d) v t).2.differentiableAt
  have hbound (t : ℝ) (ht : t ∈ Icc a b) :
      ‖deriv (fun u => TruncatedGeneral.finite ρ α d u v) t‖ ≤ finiteCost α A * a^(α-2) :=
    (slope_bound hp hA hρ h₀ h₁ hd (ha.trans_le ht.1) hv).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha ht.1 (by linarith))
        (finiteCost_pos hp h₀ h₁).le)
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le hdif hbound
    (left_mem_Icc.mpr hb) (right_mem_Icc.mpr hb)
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hb), abs_sub_comm] at h

variable (hρ : Window ρ) (h₀ : 0 < α) (h₁ : α < 1) (hd : 8 ≤ d)

def finiteKernel (κ : ℝ) : C(GraphExistence.Window,ℂ) :=
  ⟨fun v => TruncatedGeneral.finite ρ α d κ v, by
    rw [continuous_iff_continuousAt]
    intro v
    have hv : |(v : ℝ)| ≤ 3 := abs_le.mpr v.property
    exact Complex.continuous_ofReal.continuousAt.comp
      ((TruncatedGeneral.finite_continuousAt hρ h₀ h₁ hd κ
        (by linarith : |(v : ℝ)| < 4)).comp continuous_subtypeVal.continuousAt)⟩

include hp hA in
theorem finite_lip {k : ℝ} (hl : 0 < l) (hl' : 0 < l') (hk : k ≠ 0) :
    ‖finiteKernel hρ h₀ h₁ hd (l*|k|) - finiteKernel hρ h₀ h₁ hd (l'*|k|)‖ ≤
      finiteCost α A * |l-l'| * |k| * (min l l' * |k|)^(α-2) := by
  have hk' := abs_pos.mpr hk
  have hc := finiteCost_pos hp h₀ h₁
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro v
  have hv : |(v : ℝ)| ≤ 3 := abs_le.mpr v.property
  change ‖(TruncatedGeneral.finite ρ α d (l*|k|) v : ℂ) -
    TruncatedGeneral.finite ρ α d (l'*|k|) v‖ ≤ _
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rcases le_total l l' with h|h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    exact (finite_lip_ordered hp hA hρ h₀ h₁ hd (mul_pos hl hk')
      (mul_le_mul_of_nonneg_right h hk'.le) hv).trans_eq (by ring)
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h), abs_sub_comm]
    exact (finite_lip_ordered hp hA hρ h₀ h₁ hd (mul_pos hl' hk')
      (mul_le_mul_of_nonneg_right h hk'.le) hv).trans_eq (by ring)

open scoped Gsqg.GraphFront
open Weighted (Front both)

/-- Lemma 3.20(b) at finite cutoff. The same constant works for every
d ≥ 8 and for both signs of k. -/
theorem nl_lam_b_finite (hs : ContDiff ℝ ∞ ρ) (F : Front) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {d : ℝ} (hd : 8 ≤ d) {l l' k : ℝ},
      0 < l → 0 < l' → k ≠ 0 →
      ∀ (D : Jet (both F) m →L[ℂ] Jet (both F) m) (u : Jet (both F) m),
      ‖linear F m (finiteKernel hρ h₀ h₁ hd (l*|k|)) D u -
        linear F m (finiteKernel hρ h₀ h₁ hd (l'*|k|)) D u‖ ≤
        C * |l-l'| * |k| * (min l l' * |k|)^(α-2) * ‖u‖ := by
  obtain ⟨A,hp,hA⟩ := window_cost hρ hs
  refine ⟨linearCost F m * finiteCost α A,
    mul_nonneg (linearCost_nonneg F m) (finiteCost_pos hp h₀ h₁).le,?_⟩
  intro d hd l l' k hl hl' hk D u
  refine (linear_sub F m D _ _ u).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (finite_lip hp hA hρ h₀ h₁ hd hl hl' hk)
      (linearCost_nonneg F m)) (norm_nonneg u)).trans_eq ?_
  ring


open Compactness (rep)
open VerticalJet (coord)
open GraphFront (signed)

variable {m : ℕ} (F : Front)

/-- Lift the original finite-strip Fourier row, including the whole
product cutoff, into the nonlocal part of the jet operator. -/
def finiteRow (ρ : ℝ → ℝ) (α d κ : ℝ) (u : Jet (both F) m) (y : both F) :=
  KernelAssembly.finiteSymbol ρ d α (HeatKernel.coefficient α) (signed F)
    (both F) κ y (rep (coord (both F) m 0 u))

include hρ h₀ h₁ hd in
theorem finite_row (hen : ∀ x, ρ (-x) = ρ x) (κ : ℝ)
    (u : Jet (both F) m) (y : both F) :
    finiteRow F ρ α d κ u y =
      -KernelAssembly.finiteShear ρ d α (HeatKernel.coefficient α) (signed F) (both F) y *
        rep (coord (both F) m 0 u) y +
      coord (both F) m 0 (linear F m (finiteKernel hρ h₀ h₁ hd |κ|) 0 u) y := by
  rw [finiteRow, KernelAssembly.finiteSymbol, GraphScale.linear_zero]
  simp only [zero_apply, map_zero, sub_zero]
  congr 1
  refine setIntegral_congr_fun (GraphFront.both_compact F).measurableSet ?_
  intro t ht
  dsimp only
  have hz : (y:ℝ)-t ∈ GraphExistence.Window := by
    obtain ⟨hy₁,hy₂⟩ := GraphFront.both_small F y.property
    obtain ⟨ht₁,ht₂⟩ := GraphFront.both_small F ht
    exact ⟨by linarith,by linarith⟩
  rw [TruncatedGeneral.finite_transform hρ hen h₀ h₁ (by linarith : 0 < d),
    GraphExistence.extend,projIcc_of_mem _ hz,mul_assoc]
  change _ = (TruncatedGeneral.finite ρ α d |κ| (y-t) : ℂ) * _
  rcases le_total 0 κ with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,TruncatedGeneral.finite_frequency_even]

include hρ h₀ h₁ in
/-- The norm estimate for the symbol from section 3, directly as a
witness for the C^m sum norm. The two physical shear terms cancel. -/
theorem finite_symbol_bound (hs : ContDiff ℝ ∞ ρ) (hen : ∀ x, ρ (-x) = ρ x) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {d l l' k : ℝ},
      8 ≤ d → 0 < l → 0 < l' → k ≠ 0 → ∀ u : Jet (both F) m,
      ∃ w : Jet (both F) m, (∀ y : both F, coord (both F) m 0 w y =
        finiteRow F ρ α d (l*k) u y - finiteRow F ρ α d (l'*k) u y) ∧
      ‖w‖ ≤ C * |l-l'| * |k| * (min l l' * |k|)^(α-2) * ‖u‖ := by
  obtain ⟨C,hC,h⟩ := nl_lam_b_finite hρ h₀ h₁ hs F m
  refine ⟨C,hC,?_⟩
  intro d l l' k hd hl hl' hk u
  refine ⟨_, ?_, h hd hl hl' hk 0 u⟩
  intro y
  rw [map_sub,sub_apply,finite_row hρ h₀ h₁ hd F hen,finite_row hρ h₀ h₁ hd F hen,
    add_sub_add_left_eq_sub, abs_mul, abs_mul, abs_of_pos hl, abs_of_pos hl']


/-- The punctured-frequency symbol with the full mass restored. The
subtraction in the horizontal variable only enters the shear. -/
def fullRow (α κ : ℝ) (u : Jet (both F) m) (y : both F) :=
  -KernelExpansion.shear α (HeatKernel.coefficient α) (fun _ => 1)
    (KernelInfinity.offset α) (signed F) (both F) y * rep (coord (both F) m 0 u) y +
    ∫ t in both F, (FrozenKernel.G α |κ| (y-t) : ℂ) *
      signed F t * rep (coord (both F) m 0 u) t

theorem full_row (κ : ℝ) (u : Jet (both F) m) (y : both F) :
    fullRow F α κ u y =
      -KernelExpansion.shear α (HeatKernel.coefficient α) (fun _ => 1)
        (KernelInfinity.offset α) (signed F) (both F) y * rep (coord (both F) m 0 u) y +
      coord (both F) m 0 (linear F m (GraphScale.infiniteKernel h₀ h₁ |κ|) 0 u) y := by
  rw [fullRow, GraphScale.linear_zero]
  simp only [zero_apply, map_zero, sub_zero]
  congr 1
  refine setIntegral_congr_fun (GraphFront.both_compact F).measurableSet ?_
  intro t ht
  dsimp only
  rw [GraphScale.infiniteKernel, GraphExistence.extend_diff (GraphFront.both_small F)
    _ y.property ht, GraphFront.kernel_apply _ _ (abs_nonneg κ), mul_assoc]

include h₀ h₁ in
theorem full_symbol_bound {k : ℝ} (hl : 0 < l) (hl' : 0 < l') (hk : k ≠ 0)
    (u : Jet (both F) m) :
    ∃ w : Jet (both F) m, (∀ y : both F, coord (both F) m 0 w y =
      fullRow F α (l*k) u y - fullRow F α (l'*k) u y) ∧
      ‖w‖ ≤ linearCost F m * FrozenKernel.frequencyConstant α 0 * |l-l'| * |k| *
        (min l l' * |k|)^(α-2) * ‖u‖ := by
  refine ⟨_, ?_, GraphScale.nl_lam_b_infinite F m h₀ h₁ hl hl' hk 0 u⟩
  intro y
  rw [map_sub,sub_apply,full_row h₀ h₁ F,full_row h₀ h₁ F,
    add_sub_add_left_eq_sub, abs_mul, abs_mul, abs_of_pos hl, abs_of_pos hl']

end Gsqg.GraphScaleFinite

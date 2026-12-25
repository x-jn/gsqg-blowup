module

public import Gsqg.ModeGamma
public import Gsqg.LevelGraph
public import Gsqg.StripVelocityCore

@[expose] public section

/-!
# Profile identities on the entire width range in Section 2.1

The signed primitive and the derivative of the frozen shear at zero
use only the bounds 0 < ε ≤ 1/4. No smallness threshold from the
nonlinear estimates is imposed here.
-/

noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Gsqg.Weighted Gsqg.ModeGamma
open Gsqg.WeightedBlock (Regime physical physicalKernel)
open Gsqg.LevelGraph (tail)
open Gsqg.FrozenKernel (G C)

namespace Gsqg.WideProfile

variable (F : Front) {α : ℝ}

def b := tail (p F)

theorem primitive_deriv (y : ℝ) : HasDerivAt (b F) (-p F y) y :=
  LevelGraph.tail_deriv ((p_smooth F).continuous.integrable_of_hasCompactSupport
    (p_compact F)) (p_smooth F).continuous y

theorem primitive_smooth : ContDiff ℝ ∞ (b F) := by
  rw [contDiff_infty_iff_deriv,show deriv (b F) = fun y => -p F y from
    funext fun y => (primitive_deriv F y).deriv]
  exact ⟨fun y => (primitive_deriv F y).differentiableAt,(p_smooth F).neg⟩

theorem even (y : ℝ) : b F (-y) = b F y := by
  let f := fun x => b F (-x) - b F x
  have hd (x : ℝ) : HasDerivAt f 0 x := by
    have h := ((primitive_deriv F (-x)).comp x (hasDerivAt_id' x).neg).sub
      (primitive_deriv F x)
    rw [p_odd,neg_neg,mul_neg_one,sub_self] at h
    exact h
  have he := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) y 0
  simpa [f,sub_eq_zero] using he

theorem plateau {y : ℝ} (hy : |y| ≤ 1 - F.ε) : b F y = 1 := by
  have h : ∫ u in plus F, (Ioi y).indicator (p F) u = b F y := by
    rw [b,tail,← integral_indicator measurableSet_Ioi]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro u hu
    by_cases hv : y < u
    · rw [indicator_of_mem (mem_Ioi.mpr hv)]
      apply image_eq_zero_of_notMem_tsupport
      intro hm
      have hn : -u ∈ plus F := (p_support F hm).resolve_left hu
      linarith [hn.1,(abs_le.mp hy).1]
    · exact indicator_of_notMem (fun hh => hv hh) _
  rw [← h,← F.mass]
  apply integral_congr_ae
  filter_upwards [ae_interior F] with u hu
  have hu' : 0 < u := (left_pos F).trans hu.1
  rw [indicator_of_mem (mem_Ioi.mpr ((abs_le.mp hy).2.trans_lt hu.1)),
    p,Real.sign_of_pos hu',one_mul]

theorem exterior {y : ℝ} (hy : 1 + F.ε ≤ |y|) : b F y = 0 := by
  have h : b F |y| = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro u hu
    apply image_eq_zero_of_notMem_tsupport
    intro hm
    have hv : |y| < u := hu
    rcases p_support F hm with hr|hl
    · linarith [hr.2]
    · change -u ∈ plus F at hl
      linarith [hl.1,left_pos F,abs_nonneg y]
  rcases le_total 0 y with hp|hn
  · rwa [abs_of_nonneg hp] at h
  · rwa [abs_of_nonpos hn,even] at h

def drift (α x : ℝ) := ∫ y, G α 0 (x-y) * p F y

theorem field (r : Regime) (x : ℝ) :
    (WeightedBlock.U F (physical r)).value x = drift F r.α x + r.B*x := by
  rw [drift,← signed_row F r 0 le_rfl x,add_comm]
  rfl

variable (ha : 0 < α) (h1 : α < 1)
include ha h1

theorem smooth : ContDiff ℝ ∞ (drift F α) := by
  let r : Regime := ⟨α,1,0,ha,h1,zero_lt_one,le_rfl⟩
  have h : (WeightedBlock.U F (physical r)).value = drift F α := by
    ext x
    rw [field]
    change drift F α x + 0*x = _
    ring
  rw [← h]
  exact ModeSmooth.U_smooth F r

theorem fold (x : ℝ) :
    drift F α x = C α * ∫ y in plus F,
      F.φ y ^ 2 * (|x+y| ^ (1-α) - |x-y| ^ (1-α)) := by
  let r : Regime := ⟨α,1,0,ha,h1,zero_lt_one,le_rfl⟩
  have hr : drift F α x = WeightedBlock.average F
      (WeightedBlock.M (physicalKernel r (le_refl 0)) (-1) x) := (signed_row F r 0 le_rfl x).symm
  rw [hr,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  change (G α 0 (x-y) + (-1) * G α 0 (x+y)) * F.φ y ^ 2 = _
  rw [FrozenKernel.G_zero_mode ha h1,FrozenKernel.G_zero_mode ha h1]
  ring

theorem odd (x : ℝ) : drift F α (-x) = -drift F α x := by
  rw [fold F ha h1,fold F ha h1,← mul_neg,← integral_neg]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  rw [show -x+y = -(x-y) by ring,show -x-y = -(x+y) by ring,abs_neg,abs_neg]
  ring

def slope (α : ℝ) := 2 * (1-α) * C α * ∫ y in plus F, F.φ y ^ 2 * y ^ (-α)

theorem slope_pos : 0 < slope F α := by
  let c := (5/4:ℝ) ^ (-α)
  have hc : 0 < c := by unfold c; positivity
  have hn (u : ℝ) (hu : u ∈ plus F) : 0 < u := (left_pos F).trans_le hu.1
  have hφ := F.smooth.continuous.pow 2
  have hcont : ContinuousOn (fun u => F.φ u ^ 2 * u ^ (-α)) (plus F) :=
    hφ.continuousOn.mul
      (continuousOn_id.rpow_const fun u hu => Or.inl (hn u hu).ne')
  have hle : c ≤ ∫ u in plus F, F.φ u ^ 2 * u ^ (-α) := by
    calc
      c = ∫ u in plus F, F.φ u ^ 2 * c := by rw [integral_mul_const,plus,F.mass,one_mul]
      _ ≤ _ := by
        refine setIntegral_mono_on (hφ.integrableOn_Icc.mul_const c)
          (hcont.integrableOn_compact isCompact_Icc) measurableSet_Icc ?_
        intro u hu
        exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (hn u hu)
          (by linarith [hu.2,F.small.2] : u ≤ 5/4) (neg_nonpos.mpr ha.le))
          (sq_nonneg _)
  exact mul_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr h1))
    (FrozenKernel.C_pos ha h1)) (hc.trans_le hle)

/-- Both bases of the real powers stay positive uniformly for |x| ≤ 1/4.
The derivative under the integral is bounded on a compact rectangle. -/
theorem drift_deriv : HasDerivAt (drift F α) (slope F α) 0 := by
  let S := Icc (-(1/4:ℝ)) (1/4)
  let f := fun y u : ℝ => F.φ u ^ 2 * ((u+y) ^ (1-α) - (u-y) ^ (1-α))
  let D := fun y u : ℝ => (1-α) * F.φ u ^ 2 * ((u+y) ^ (-α) + (u-y) ^ (-α))
  have hS : S ∈ 𝓝 (0:ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have hn (y : ℝ) (hy : y ∈ S) (u : ℝ) (hu : u ∈ plus F) :
      0 < u+y ∧ 0 < u-y := by
    constructor <;> linarith [hu.1,F.small.2,hy.1,hy.2]
  have hd : ContinuousOn D.uncurry (S ×ˢ plus F) := by
    refine (continuousOn_const.mul ((F.smooth.continuous.pow 2).comp continuous_snd).continuousOn).mul
      (((continuous_snd.add continuous_fst).continuousOn.rpow_const ?_).add
        ((continuous_snd.sub continuous_fst).continuousOn.rpow_const ?_))
    · exact fun z hz => Or.inl (hn _ hz.1 _ hz.2).1.ne'
    · exact fun z hz => Or.inl (hn _ hz.1 _ hz.2).2.ne'
  obtain ⟨M,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hd
  have hc := F.smooth.continuous.measurable
  have h₀ : f 0 = 0 := by funext u; simp [f]
  have hi : IntegrableOn (f 0) (plus F) := by rw [h₀]; exact integrable_zero _ _ _
  have hμ : MeasurableSet (plus F) := measurableSet_Icc
  have hder : HasDerivAt (fun y => ∫ u in plus F, f y u) (∫ u in plus F, D 0 u) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := D)
      (bound := fun _ => M) hS (.of_forall fun _ => by unfold f; fun_prop) hi
      (by unfold D; fun_prop) ?_ (integrableOn_const measure_Icc_lt_top.ne) ?_).2
    · filter_upwards [ae_restrict_mem hμ] with u hu y hy
      exact hC (y,u) ⟨hy,hu⟩
    · filter_upwards [ae_restrict_mem hμ] with u hu y hy
      have h₁ := ((hasDerivAt_id' y).const_add u).rpow_const (p := 1-α)
        (Or.inl (hn y hy u hu).1.ne')
      have h₂ := ((hasDerivAt_id' y).const_sub u).rpow_const (p := 1-α)
        (Or.inl (hn y hy u hu).2.ne')
      refine ((h₁.sub h₂).const_mul (F.φ u ^ 2)).congr_deriv ?_
      unfold D
      rw [show 1-α-1 = -α by ring]
      ring
  have heq : drift F α =ᶠ[𝓝 (0:ℝ)] fun y => C α * ∫ u in plus F, f y u := by
    filter_upwards [hS] with y hy
    rw [fold F ha h1]
    congr 1
    refine setIntegral_congr_fun hμ ?_
    intro u hu
    have h := hn y hy u hu
    dsimp only [f]
    rw [add_comm y u,abs_of_pos h.1,abs_sub_comm,abs_of_pos h.2]
  refine ((hder.const_mul (C α)).congr_of_eventuallyEq heq).congr_deriv ?_
  have hD (u : ℝ) : D 0 u = (2*(1-α)) * (F.φ u ^ 2 * u ^ (-α)) := by
    unfold D
    rw [add_zero,sub_zero]
    ring
  simp_rw [hD,integral_const_mul]
  unfold slope
  ring

/-- On the smaller widths of Section 3 the doubly integrated drift
is precisely the same convolution. -/
theorem nonlinear_drift (he : F.ε ≤ 1/10) :
    TruncatedDrift.U α F.ε (p F) = drift F α := by
  funext y
  have hs := KernelProfile.Signed.front F he
  rw [TruncatedDrift.U_frozen ha h1 hs]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun u hu => by rw [hs.supported u hu,zero_mul])]
  apply integral_congr_ae
  filter_upwards with u
  exact mul_comm _ _

end Gsqg.WideProfile

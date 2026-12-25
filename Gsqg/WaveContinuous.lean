module

public import Gsqg.FrozenVertical
public import Gsqg.GraphEnergy
public import Gsqg.TruncatedDrift
public import Gsqg.WeightedCenter

@[expose] public section

/-!
# Continuous resolvent on the closed faces (nl:res)

The weighted equation determines a continuous representative by division
by z + i x U. The estimate of the inverse uses the actual weighted source
p w and the frozen kernel at positive frequency x. Here z may have either
sign, so reversing both the generator and the shift is allowed.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace Gsqg.WaveContinuous

open Weighted (Front both W p ν mulProfile)
open GraphFront (graphOperator)
open scoped GraphFront
open GraphEnergy (embed)
open VerticalJet (Jet coord)
open WeightedConjugacy (scalar background conv)
open FrozenKernel (G)
open TruncatedDrift (cU U)
open Dispersion (input)

variable {α x z L R : ℝ}

/-- The unscaled operator on C⁰, with zero shear. -/
def T (F : Front) (ha : 0 < α) (h1 : α < 1) (x z : ℝ) (u : Jet (both F) 0) :=
  (z:ℂ) • u - graphOperator F ha h1 0 x 0 u

theorem divisor (F : Front) (hε : F.ε ≤ 1/10) (ha : 0 < α) (h1 : α < 1)
    {x : ℝ} (hx : 0 < x) (z : ℝ) (y : both F) :
    x * cU α ≤ ‖(z:ℂ) + Complex.I * (x:ℂ) * (U α F.ε (p F) y : ℂ)‖ := by
  have hy : (y:ℝ) ∈ ModeLeibniz.profile F.ε := KernelProfile.both_eq F ▸ y.property
  have hb := TruncatedDrift.U_lower ha h1 (KernelProfile.Signed.front F hε) hy
  have hu : cU α ≤ |U α F.ε (p F) y| := by
    refine hb.trans ((le_abs_self _).trans ?_)
    rw [abs_mul]
    apply mul_le_of_le_one_left (abs_nonneg _)
    rcases Real.sign_apply_eq y with h|h|h <;> norm_num [h]
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, mul_zero, one_mul, zero_add]
  rw [abs_mul, abs_of_pos hx]
  exact mul_le_mul_of_nonneg_left hu hx.le

theorem physical_input (ha : 0 < α) (h1 : α < 1) (hx : 0 < x) :
    input ha h1 (le_refl 0) x =
      WeightedBlock.physical ⟨α,x,0,ha,h1,hx,le_rfl⟩ := by
  simp [Dispersion.input, Dispersion.regime, hx]

theorem drift (F : Front) (hε : F.ε ≤ 1/10) (ha : 0 < α) (h1 : α < 1)
    (hx : 0 < x) (y : ℝ) :
    background F (input ha h1 (le_refl 0) x) y = (U α F.ε (p F) y : ℂ) := by
  rw [physical_input ha h1 hx, WeightedConjugacy.background_pos,
    TruncatedDrift.physical_drift F hε]
  simp

theorem intertwine (F : Front) (ha : 0 < α) (h1 : α < 1)
    (hx : 0 < x) (z : ℝ) (u : Jet (both F) 0) :
    embed F 0 (T F ha h1 x z u) =
      (z:ℂ) • embed F 0 u - scalar F (input ha h1 (le_refl 0) x) (embed F 0 u) := by
  rw [T, map_sub, map_smul, physical_input ha h1 hx]
  exact congrArg (fun w => (z:ℂ) • embed F 0 u - w)
    (GraphEnergy.embed_generator F 0 ⟨α,x,0,ha,h1,hx,le_rfl⟩ u)

/-- The continuous convolution is defined directly on the weighted class. -/
def K (F : Front) (α x : ℝ) (w : W F) (y : ℝ) :=
  ∫ t, (G α x (y-t) : ℂ) * ((p F t : ℂ) * w t) ∂ν F

theorem K_eq (F : Front) (ha : 0 < α) (h1 : α < 1)
    (hx : 0 < x) (w : W F) (y : ℝ) :
    conv F (input ha h1 (le_refl 0) x).G (fun t => (p F t : ℂ) * w t) y =
      K F α x w y := by
  rw [GraphEnergy.conv_eq, physical_input ha h1 hx]
  rfl

theorem source_bound (F : Front) (w : W F) :
    (∫ t, ‖(p F t : ℂ) * w t‖ ∂ν F) ≤ Real.sqrt 2 * ‖w‖ := by
  have hφ : MemLp (GraphFront.phi F) 2 (ν F) := (GraphFront.phi_mem F).restrict _
  have hw := (Weighted.weighted_mem_iff F (Lp.stronglyMeasurable w).measurable).mp (Lp.memLp w)
  have hm : (∫ t, ‖GraphFront.phi F t‖^2 ∂ν F) = 2 := by
    rw [Weighted.ν, setIntegral_eq_integral_of_forall_compl_eq_zero (by
      intro t ht
      simp [GraphFront.phi, GraphFront.phi_out F ht])]
    exact GraphFront.mass F
  have hcs := integral_mul_norm_le_Lp_mul_Lq (μ := ν F) (f := GraphFront.phi F)
    (g := mulProfile F w) Real.HolderConjugate.two_two (by simpa using hφ) (by simpa using hw)
  simp only [Real.rpow_two, hm, ← Real.sqrt_eq_rpow, ← Weighted.weighted_norm,
    Real.sqrt_sq (norm_nonneg _)] at hcs
  refine le_trans (integral_mono (Weighted.source_mem F w).norm
    (hφ.norm.integrable_mul hw.norm) ?_) hcs
  intro t
  have hs : |Real.sign t| ≤ 1 := by
    rcases Real.sign_apply_eq t with h|h|h <;> norm_num [h]
  simp only [Weighted.p, GraphFront.phi, mulProfile, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, Pi.mul_apply, abs_pow]
  rw [← mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (sq_nonneg _) hs) (norm_nonneg _)

theorem pointwise (F : Front) (ha : 0 < α) (h1 : α < 1) (hL : 0 < L) (hx : L ≤ x)
    (w : W F) (y t : ℝ) :
    ‖(G α x (y-t) : ℂ) * ((p F t : ℂ) * w t)‖ ≤
      G α L 0 * ‖(p F t : ℂ) * w t‖ := by
  have hx' := hL.trans_le hx
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (FrozenKernel.G_high ha h1 hx' _).trans ?_
  rw [← FrozenKernel.G_zero h1 hx']
  exact (FrozenKernel.G_frequency_strictAntiOn h1 0).antitoneOn hL hx' hx

theorem K_continuous (F : Front) (ha : 0 < α) (h1 : α < 1) (hx : 0 < x)
    (w : W F) : Continuous (K F α x w) := by
  have hg : Continuous (fun t => (G α x t : ℂ)) := (FrozenKernel.G_continuous ha h1 hx.le).ofReal
  refine continuous_of_dominated
    (F := fun y t => (G α x (y-t) : ℂ) * ((p F t : ℂ) * w t))
    (fun _ => (hg.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
      (Weighted.source_mem F w).aestronglyMeasurable)
    (fun y => .of_forall (pointwise F ha h1 hx le_rfl w y))
    ((Weighted.source_mem F w).norm.const_mul (G α x 0)) ?_
  exact ae_of_all _ fun t => (hg.comp (continuous_id.sub continuous_const)).mul continuous_const

theorem K_bound (F : Front) (ha : 0 < α) (h1 : α < 1) (hL : 0 < L) (hx : L ≤ x)
    (w : W F) (y : ℝ) :
    ‖K F α x w y‖ ≤ G α L 0 * (Real.sqrt 2 * ‖w‖) := by
  refine le_trans (norm_integral_le_of_norm_le
    ((Weighted.source_mem F w).norm.const_mul (G α L 0))
    (ae_of_all _ (pointwise F ha h1 hL hx w y))) ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (source_bound F w) (FrozenKernel.G_pos h1 hL _).le

/-- The shifted equation holds pointwise on both faces. -/
theorem elliptic (F : Front) (hε : F.ε ≤ 1/10) (ha : 0 < α) (h1 : α < 1)
    (hx : 0 < x) (z : ℝ) (u : Jet (both F) 0) (y : both F) :
    ((z:ℂ) + Complex.I * (x:ℂ) * (U α F.ε (p F) y : ℂ)) * coord (both F) 0 0 u y =
      coord (both F) 0 0 (T F ha h1 x z u) y +
        Complex.I * (x:ℂ) * K F α x (embed F 0 u) y := by
  let r : WeightedBlock.Regime := ⟨α,x,0,ha,h1,hx,le_rfl⟩
  have he := GraphEnergy.convolution_eq F 0 r u y.property
  have hu := GraphEnergy.background_eq F r y
  rw [T, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
    GraphFront.graphOperator_zero, ← K_eq F ha h1 hx, ← drift F hε ha h1 hx,
    physical_input ha h1 hx]
  rw [hu]
  conv_rhs => rhs; rhs; rw [← he]
  dsimp only [r, GraphEnergy.toFun]
  ring

/-- Every weighted solution with continuous source lifts to a continuous
solution, including the homogeneous equation for the eigenspace. -/
theorem lift (F : Front) (hε : F.ε ≤ 1/10) (ha : 0 < α) (h1 : α < 1)
    (hx : 0 < x) (z : ℝ) (w : W F) (f : Jet (both F) 0)
    (he : (z:ℂ) • w - scalar F (input ha h1 (le_refl 0) x) w = embed F 0 f) :
    ∃ u : Jet (both F) 0, embed F 0 u = w ∧ T F ha h1 x z u = f := by
  let D (y : both F) := (z:ℂ) + Complex.I * (x:ℂ) * (U α F.ε (p F) y : ℂ)
  have hD (y : both F) : D y ≠ 0 := norm_pos_iff.mp
    (lt_of_lt_of_le (mul_pos hx (TruncatedDrift.cU_pos ha h1)) (divisor F hε ha h1 hx z y))
  have hdc : Continuous D := by
    have h := (TruncatedDrift.U_smooth ha h1 (KernelProfile.Signed.front F hε)).continuous
    unfold D
    fun_prop
  let a : C(both F,ℂ) :=
    ⟨fun y => (coord (both F) 0 0 f y + Complex.I * (x:ℂ) * K F α x w y) / D y,
      ((coord (both F) 0 0 f).continuous.add
        (continuous_const.mul ((K_continuous F ha h1 hx w).comp continuous_subtypeVal))).div hdc hD⟩
  let u := VerticalJet.ofPieces (both F) 0 (fun _ => a) (fun i => Fin.elim0 i)
  have hwu : embed F 0 u = w := by
    let P := input ha h1 (le_refl 0) x
    have hE : (z:ℂ) • w - scalar F P w = embed F 0 f := he
    have hcoe := Lp.coeFn_sub ((z:ℂ) • w) (scalar F P w)
    rw [hE] at hcoe
    have hgen := WeightedConjugacy.scalar_ae F P w
    have hκ : P.κ = x := by simp [P, input, Dispersion.regime, WeightedBlock.physical, hx]
    apply Lp.ext
    apply (Weighted.ae_weighted F).mpr
    filter_upwards [GraphEnergy.embed_ae F 0 u, GraphEnergy.embed_ae F 0 f,
      (Weighted.ae_weighted F).mp hcoe, (Weighted.ae_weighted F).mp (Lp.coeFn_smul (z:ℂ) w),
      (Weighted.ae_weighted F).mp hgen, ae_restrict_mem (μ := volume)
        (GraphFront.both_compact F).measurableSet] with t htu htf ht hs hg htE
    rw [Pi.sub_apply, hs, Pi.smul_apply, smul_eq_mul, hg, hκ, drift F hε ha h1 hx,
      K_eq F ha h1 hx, htf, GraphEnergy.toFun, Compactness.rep_of_mem _ htE] at ht
    rw [htu, GraphEnergy.toFun, Compactness.rep_of_mem _ htE]
    change (coord (both F) 0 0 f ⟨t,htE⟩ + Complex.I * (x:ℂ) * K F α x w t) / D ⟨t,htE⟩ = w t
    rw [div_eq_iff (hD _), ht]
    dsimp only [D]
    ring
  refine ⟨u,hwu,GraphEnergy.embed_injective F 0 ?_⟩
  rw [intertwine F ha h1 hx, hwu, he]

theorem bijective (F : Front) (hε : F.ε ≤ 1/10) (ha : 0 < α) (h1 : α < 1)
    (hx : 0 < x) (hz : (z:ℂ) ∉ spectrum ℂ (scalar F (input ha h1 (le_refl 0) x))) :
    Function.Bijective (T F ha h1 x z) := by
  obtain ⟨hi,hs⟩ := WeightedCenter.regular.mp hz
  constructor
  · intro u v he
    apply GraphEnergy.embed_injective F 0
    apply hi
    dsimp only
    rw [← intertwine F ha h1 hx, ← intertwine F ha h1 hx, he]
  · intro f
    obtain ⟨w,hw⟩ := hs (embed F 0 f)
    obtain ⟨u,_,hu⟩ := lift F hε ha h1 hx z w f hw
    exact ⟨u,hu⟩

/-- Uniform cancellation of the factor x. The right-hand side may use
any available bound for the convolution, including one involving ‖u‖. -/
theorem sup_bound (F : Front) (hε : F.ε ≤ 1/10) (ha : 0 < α) (h1 : α < 1)
    (hx : 0 < x) (z : ℝ) (u f : Jet (both F) 0)
    (he : T F ha h1 x z u = (Complex.I * (x:ℂ)) • f)
    {B : ℝ} (hb : ∀ y : both F, ‖K F α x (embed F 0 u) y‖ ≤ B) :
    cU α * ‖u‖ ≤ ‖f‖ + B := by
  have hc := TruncatedDrift.cU_pos ha h1
  rw [mul_comm, ← le_div_iff₀ hc, VerticalJet.norm_eq_sum, Fin.sum_univ_one,
    ContinuousMap.norm_le_of_nonempty]
  intro y
  rw [le_div_iff₀ hc, mul_comm]
  apply (mul_le_mul_iff_right₀ hx).mp
  rw [← mul_assoc, mul_add]
  refine (mul_le_mul_of_nonneg_right (divisor F hε ha h1 hx z y) (norm_nonneg _)).trans ?_
  rw [← norm_mul, elliptic F hε ha h1 hx, he, map_smul, smul_apply, smul_eq_mul]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
  exact add_le_add (mul_le_mul_of_nonneg_left (VerticalJet.norm_coordCLM_le _ _ 0 y f) hx.le)
    (mul_le_mul_of_nonneg_left (hb y) hx.le)

theorem weighted_bound (F : Front) (ha : 0 < α) (h1 : α < 1)
    (hx : 0 < x) (hz : (z:ℂ) ∉ spectrum ℂ (scalar F (input ha h1 (le_refl 0) x)))
    (hR : ‖resolvent (scalar F (input ha h1 (le_refl 0) x)) (z:ℂ)‖ ≤ R)
    (u f : Jet (both F) 0) (he : T F ha h1 x z u = (Complex.I * (x:ℂ)) • f) :
    ‖embed F 0 u‖ ≤ R * (x * (Real.sqrt 2 * ‖f‖)) := by
  let A := scalar F (input ha h1 (le_refl 0) x)
  have hr := (spectrum.resolvent_eq_iff_mul_right_eq_one (spectrum.notMem_iff.mp hz)).mp rfl
  rw [Algebra.algebraMap_eq_smul_one] at hr
  have h : resolvent A (z:ℂ) ((z:ℂ) • embed F 0 u - A (embed F 0 u)) = embed F 0 u :=
    congrArg (fun B : W F →L[ℂ] W F => B (embed F 0 u)) hr
  unfold A at h
  rw [← intertwine F ha h1 hx, he, map_smul] at h
  rw [← h]
  refine (ContinuousLinearMap.le_of_opNorm_le _ hR _).trans ?_
  rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hx]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (GraphEnergy.norm_le F 0 f) hx.le) ((norm_nonneg _).trans hR)

/-- Transfer a quantitative weighted inverse to C⁰. Uniform for x ≥ L > 0. -/
theorem transfer (F : Front) (hε : F.ε ≤ 1/10) (ha : 0 < α) (h1 : α < 1)
    (hL : 0 < L) :
    ∃ A : ℝ, 0 < A ∧ ∀ x z R : ℝ, L ≤ x →
      (z:ℂ) ∉ spectrum ℂ (scalar F (input ha h1 (le_refl 0) x)) →
      ‖resolvent (scalar F (input ha h1 (le_refl 0) x)) (z:ℂ)‖ ≤ R →
      Function.Bijective (T F ha h1 x z) ∧ ∀ u f : Jet (both F) 0,
        T F ha h1 x z u = (Complex.I * (x:ℂ)) • f → ‖u‖ ≤ A * (1+x*R) * ‖f‖ := by
  have hg := FrozenKernel.G_pos h1 hL 0
  have hc := TruncatedDrift.cU_pos ha h1
  refine ⟨(1+2*G α L 0) / cU α, by positivity, ?_⟩
  intro x z R hx hz hR
  have hx' := hL.trans_le hx
  have hR' : 0 ≤ R := (norm_nonneg _).trans hR
  refine ⟨bijective F hε ha h1 hx' hz, ?_⟩
  intro u f he
  have hw := weighted_bound F ha h1 hx' hz hR u f he
  have hb := sup_bound F hε ha h1 hx' z u f he
    (fun y => K_bound F ha h1 hL hx (embed F 0 u) y)
  apply (mul_le_mul_iff_right₀ hc).mp
  refine hb.trans ?_
  calc
    _ ≤ ‖f‖ + G α L 0 * (Real.sqrt 2 * (R * (x * (Real.sqrt 2 * ‖f‖)))) := by gcongr
    _ = (1+2*G α L 0 * (x*R)) * ‖f‖ := by
      linear_combination (G α L 0 * x * R * ‖f‖) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    _ ≤ (1+2*G α L 0) * (1+x*R) * ‖f‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      nlinarith [mul_nonneg hx'.le hR']
    _ = _ := by
      rw [← mul_assoc (cU α), ← mul_assoc (cU α), mul_div_cancel₀ _ hc.ne']

/-- The high-frequency bound uses the full mass x^(α−2), so no extra
power of x is required in the weighted hypothesis. -/
theorem K_mass (F : Front) (h1 : α < 1) (hx : 0 < x) (u : Jet (both F) 0)
    {M : ℝ} (hM : ∀ t ∈ both F, ‖(p F t : ℂ)‖ ≤ M) (y : ℝ) :
    ‖K F α x (embed F 0 u) y‖ ≤ x ^ (α-2) * M * ‖u‖ := by
  obtain ⟨hi,hm⟩ := FrozenVertical.mass_G h1 hx
  have h : Integrable (fun t => G α x (y-t) * (M * ‖u‖)) :=
    (hi.comp_sub_left y).mul_const _
  refine (norm_integral_le_of_norm_le h.integrableOn ?_).trans ?_
  · filter_upwards [GraphEnergy.embed_ae F 0 u,
      ae_restrict_mem (μ := volume) (GraphFront.both_compact F).measurableSet] with t ht he
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (FrozenKernel.G_pos h1 hx _), ht]
    have hM' := (norm_nonneg _).trans (hM t he)
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hM t he) (GraphBounds.rep_norm u t)
      (norm_nonneg _) hM') (FrozenKernel.G_pos h1 hx _).le
  · have hM' : 0 ≤ M := by
      obtain ⟨t⟩ := (inferInstance : Nonempty (both F))
      exact (norm_nonneg _).trans (hM t t.property)
    refine (setIntegral_le_integral h (ae_of_all _ fun t =>
      mul_nonneg (FrozenKernel.G_pos h1 hx _).le (by positivity))).trans_eq ?_
    rw [integral_mul_const, integral_sub_left_eq_self, hm, mul_assoc]

/-- High frequencies absorb the convolution directly in the uniform norm. -/
theorem high (F : Front) (hε : F.ε ≤ 1/10) (ha : 0 < α) (h1 : α < 1) :
    ∃ H C : ℝ, 0 < H ∧ 0 < C ∧ ∀ x : ℝ, H ≤ x → ∀ (z : ℝ) (u f : Jet (both F) 0),
      T F ha h1 x z u = (Complex.I * (x:ℂ)) • f → ‖u‖ ≤ C * ‖f‖ := by
  obtain ⟨M,hM⟩ := (GraphFront.both_compact F).exists_bound_of_continuousOn
    (GraphFront.smooth_signed F).continuous.continuousOn
  have hc := TruncatedDrift.cU_pos ha h1
  have hlim : Tendsto (fun x : ℝ => x ^ (α-2) * M) atTop (𝓝 0) := by
    have ht := tendsto_rpow_neg_atTop (by linarith : 0 < 2-α)
    rw [show -(2-α) = α-2 by ring] at ht
    simpa using ht.mul_const M
  obtain ⟨a,ha'⟩ := eventually_atTop.mp (hlim.eventually
    (gt_mem_nhds (by positivity : 0 < cU α / 2)))
  refine ⟨max 1 a, 2 / cU α, zero_lt_one.trans_le (le_max_left ..), by positivity, ?_⟩
  intro x hx z u f he
  have hx' : 0 < x := zero_lt_one.trans_le ((le_max_left _ _).trans hx)
  have hsmall : x ^ (α-2) * M < cU α / 2 := ha' x ((le_max_right _ _).trans hx)
  have h := sup_bound F hε ha h1 hx' z u f he (fun y => K_mass F h1 hx' u hM y)
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  nlinarith [mul_le_mul_of_nonneg_right hsmall.le (norm_nonneg u)]

theorem eigen_iff (F : Front) (ha : 0 < α) (h1 : α < 1)
    (hx : 0 < x) (z : ℝ) (u : Jet (both F) 0) :
    T F ha h1 x z u = 0 ↔
      scalar F (input ha h1 (le_refl 0) x) (embed F 0 u) = (z:ℂ) • embed F 0 u := by
  rw [← (GraphEnergy.embed_injective F 0).eq_iff, map_zero, intertwine F ha h1 hx,
    sub_eq_zero, eq_comm]

/-- The weighted simplicity assumption before Lemma 3.17 supplies (H1),
with the norm of the continuous eigenfunction exactly one. -/
theorem eigen_transfer (F : Front) (hε : F.ε ≤ 1/10) (ha : 0 < α) (h1 : α < 1)
    (hx : 0 < x) (z : ℝ) (w : W F) (hw : w ≠ 0)
    (he : scalar F (input ha h1 (le_refl 0) x) w = (z:ℂ) • w)
    (hs : ∀ v : W F, scalar F (input ha h1 (le_refl 0) x) v = (z:ℂ) • v →
      ∃ q : ℂ, v = q • w) :
    ∃ u : Jet (both F) 0, ‖u‖ = 1 ∧ T F ha h1 x z u = 0 ∧
      ∀ v : Jet (both F) 0, T F ha h1 x z v = 0 → ∃ q : ℂ, v = q • u := by
  obtain ⟨u,hu,_⟩ := lift F hε ha h1 hx z w 0 (by rw [he, sub_self, map_zero])
  have hu' : u ≠ 0 := fun h => hw (by rw [← hu,h,map_zero])
  have hn := norm_ne_zero_iff.mpr hu'
  refine ⟨(‖u‖ : ℂ)⁻¹ • u, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ hn]
  · rw [eigen_iff F ha h1 hx, map_smul, map_smul, hu, he, smul_comm]
  · intro v hv
    obtain ⟨q,hq⟩ := hs _ ((eigen_iff F ha h1 hx z v).mp hv)
    refine ⟨q * (‖u‖ : ℂ), GraphEnergy.embed_injective F 0 ?_⟩
    rw [map_smul, map_smul, hu, hq, smul_smul, mul_inv_cancel_right₀ (Complex.ofReal_ne_zero.mpr hn)]

/-- The C⁰ estimate for either weighted hypothesis (H2) or (H3).
The constant depends only on F, α, the frequency floor L and V. -/
theorem weighted (F : Front) (hε : F.ε ≤ 1/10) (ha : 0 < α) (h1 : α < 1)
    {L V : ℝ} (hL : 0 < L) (hV : 0 < V) :
    ∃ A : ℝ, 0 < A ∧ ∀ x z θ : ℝ, L ≤ x → 1 ≤ θ →
      (z:ℂ) ∉ spectrum ℂ (scalar F (input ha h1 (le_refl 0) x)) →
      ‖resolvent (scalar F (input ha h1 (le_refl 0) x)) (z:ℂ)‖ ≤ V * θ →
      Function.Bijective (T F ha h1 x z) ∧ ∀ u f : Jet (both F) 0,
        T F ha h1 x z u = (Complex.I * (x:ℂ)) • f → ‖u‖ ≤ A * θ * ‖f‖ := by
  obtain ⟨H,C,hH,hC,hc⟩ := high F hε ha h1
  obtain ⟨B,hB,hb⟩ := transfer F hε ha h1 hL
  refine ⟨max C (B * (1 + H*V)), hC.trans_le (le_max_left ..), ?_⟩
  intro x z θ hx hθ hz hr
  obtain ⟨hi,hu⟩ := hb x z (V*θ) hx hz hr
  refine ⟨hi, ?_⟩
  intro u f he
  have ht : 0 < θ := zero_lt_one.trans_le hθ
  rcases le_total H x with h|h
  · refine (hc x h z u f he).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (le_max_left _ _).trans (le_mul_of_one_le_right (hC.le.trans (le_max_left ..)) hθ)
  · refine (hu u f he).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right C _) ht.le)
    rw [mul_assoc B, add_mul, one_mul, mul_assoc H]
    exact mul_le_mul_of_nonneg_left
      (add_le_add hθ (mul_le_mul_of_nonneg_right h (mul_nonneg hV.le ht.le))) hB.le

/-- In particular the actual unstable spectral conclusion of Section 2
furnishes the normalized eigenvector at the positive real eigenvalue. -/
theorem growing (F : Front) (hε : F.ε ≤ 1/10) (ha : 0 < α) (h1 : α < 1)
    (hx : 0 < x) {d c C τ : ℝ}
    (hs : WeightedBlock.Unstable F (input ha h1 (le_refl 0) x) d c C τ) :
    ∃ u : Jet (both F) 0, ‖u‖ = 1 ∧ T F ha h1 x (x*τ) u = 0 ∧
      ∀ v : Jet (both F) 0, T F ha h1 x (x*τ) v = 0 → ∃ q : ℂ, v = q • u := by
  let P := input ha h1 (le_refl 0) x
  have hz : ((x*τ : ℝ) : ℂ) ∈ spectrum ℂ (scalar F P) := by
    rw [WeightedConjugacy.spectrum_scalar]
    apply (hs.real _).mpr
    exact Or.inl (by simp [input, Dispersion.regime, WeightedBlock.physical, hx])
  obtain ⟨w,hw,he,hq⟩ := WeightedConjugacy.scalar_algebraic F P hs hz
  apply eigen_transfer F hε ha h1 hx (x*τ) w hw he
  intro v hv
  apply hq 1 v
  rw [pow_one]
  exact sub_eq_zero.mpr hv

end Gsqg.WaveContinuous

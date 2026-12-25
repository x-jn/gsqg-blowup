module

public import Gsqg.GraphScale
public import Gsqg.KernelLinearCutoff

@[expose] public section

/-!
# The linear analytic norm in Lemma 3.20(c)

All constants are uniform in the lower-bounded scale and in the cutoff.
The proof works with the two physical Fourier symbols and the finite and
infinite drifts. The linear estimate does not require the nonlinear
smallness hypothesis.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff

namespace Gsqg.GraphScaleLinear

open VerticalJet GraphIncrement KernelInfinity KernelLinearCutoff
open KernelAssembly (finiteSymbol near_diameter)
open TruncatedDrift (Window)
open FrozenKernel (G frequencyConstant frequencyConstant_pos)

variable {ε α l f L d k : ℝ} {p ρ : ℝ → ℝ} {m : ℕ}

theorem high (hp : KernelProfile.Signed ε p) (h₀ : 0 < α) (h₁ : α < 1)
    (hL : 0 < L) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, L ≤ |a| → ∀ u : Jet (domain ε) m,
      Controlled ε m (fun y => full α (weight p) a y u) (C * ‖u‖) := by
  obtain ⟨A,hA,ha⟩ := full_drift_jet hp h₀ h₁ m
  obtain ⟨B,hB,hb⟩ := action_bound hp m
  have hg := FrozenKernel.g_pos h₁
  refine ⟨2^(m+1)*A + B*(FrozenKernel.g α * L^(α-1)),by positivity,fun a h u => ?_⟩
  have he := hb (G α |a|) (FrozenKernel.g α * L^(α-1)) (by positivity)
    (FrozenKernel.G_continuous h₀ h₁ (abs_nonneg _)).continuousOn
    (fun v _ => (FrozenKernel.G_high h₀ h₁ (hL.trans_le h) v).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hL h (by linarith)) hg.le)) u
  rw [add_mul]
  refine ((ha.mul_profile u).add he).congr ?_
  intro y _
  dsimp only
  unfold full weight
  rw [KernelIdentification.infinite_shear h₀ h₁ hp]
  rfl

theorem subtract (hp : KernelProfile.Signed ε p) (h₀ : 0 < α) (h₁ : α < 1)
    (a b : ℝ) (u : Jet (domain ε) m) :
    EqOn (action (fun v => G α |a| v - G α |b| v) p u)
      (fun y => full α (weight p) a y u - full α (weight p) b y u) (domain ε) := by
  intro y _
  have hi (j : ℝ) : IntegrableOn (fun t => (G α |j| (y-t) : ℂ) * weight p t * profile u t)
      (domain ε) := by
    have hg := FrozenKernel.G_continuous h₀ h₁ (abs_nonneg j)
    have hw := weight_continuous hp
    exact ((show Continuous (fun t => (G α |j| (y-t) : ℂ) * weight p t) by fun_prop
      ).continuousOn.mul (profile_on u)).integrableOn_compact (μ := volume) (domain_compact ε)
  dsimp only
  rw [full, full, add_sub_add_left_eq_sub, ← integral_sub (hi a) (hi b)]
  simp only [action,Complex.ofReal_sub,sub_mul]

theorem full_lip (hp : KernelProfile.Signed ε p) (h₀ : 0 < α) (h₁ : α < 1) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b r : ℝ, 0 < r → r ≤ |a| → r ≤ |b| →
      ∀ u : Jet (domain ε) m,
        Controlled ε m (fun y => full α (weight p) a y u - full α (weight p) b y u)
          (C * (r^(α-2) * |a-b|) * ‖u‖) := by
  obtain ⟨B,hB,hb⟩ := action_bound hp m
  have hc := frequencyConstant_pos h₁ 0
  refine ⟨B * frequencyConstant α 0,by positivity,fun a b r hr ha hb' u => ?_⟩
  have hk (v : ℝ) : |G α |a| v - G α |b| v| ≤ frequencyConstant α 0 * r^(α-2) * |a-b| := by
    rcases le_total |a| |b| with h|h
    · have ht := abs_sub_abs_le_abs_sub b a
      rw [abs_sub_comm b a] at ht
      exact (ModeRowDiff.kernel_lip h₁ hr ha h v).trans
        (mul_le_mul_of_nonneg_left ht (by positivity))
    · rw [abs_sub_comm]
      exact (ModeRowDiff.kernel_lip h₁ hr hb' h v).trans
        (mul_le_mul_of_nonneg_left (abs_sub_abs_le_abs_sub _ _) (by positivity))
  have he := hb (fun v => G α |a| v - G α |b| v)
    (frequencyConstant α 0 * r^(α-2) * |a-b|) (by positivity)
    (((FrozenKernel.G_continuous h₀ h₁ (abs_nonneg a)).sub
      (FrozenKernel.G_continuous h₀ h₁ (abs_nonneg b))).continuousOn)
    (fun v _ => hk v) u
  refine (he.congr (subtract hp h₀ h₁ a b u)).mono (le_of_eq ?_)
  ring

/-- Conversion of the threshold for d in Lemma 3.20(c) to the high
frequency threshold used in (nl:N5high). -/
theorem threshold (hL : 0 < L) (hl : L/2 ≤ |l*k|) (hd : 8 ≤ d)
    (hd' : 4 ≤ d*L^2) : Real.sqrt d ≤ |l*k| * d := by
  have hd₀ : 0 < d := by linarith
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,le_trans ?_ (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right hl hd₀.le) 2)⟩
  nlinarith only [mul_le_mul_of_nonneg_right hd' hd₀.le]

theorem frequency (hL : 0 < L) (hf : L ≤ f) (hl : |l-f| ≤ f/2) (hk : 1 ≤ |k|) :
    0 < l ∧ |l*k| ≤ 2*(f*|k|) ∧ L/2 ≤ L/2*|k| ∧ L/2*|k| ≤ |l*k| ∧
    L/2*|k| ≤ |f*k| := by
  have hf' := hL.trans_le hf
  have hh := abs_le.mp hl
  have hl' : 0 < l := by linarith
  rw [abs_mul, abs_mul, abs_of_pos hf', abs_of_pos hl', ← mul_assoc]
  refine ⟨hl',?_,le_mul_of_one_le_right (by positivity) hk,?_,?_⟩ <;>
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg k)

theorem exponent (h₁ : α < 1) (hL : 0 < L) (hk : 1 ≤ |k|) :
    (L/2*|k|)^(α-2) * |f*k-l*k| ≤ (L/2)^(α-2) * |l-f| := by
  have hk' := zero_lt_one.trans_le hk
  have ht : |k|^(α-2) * |k| ≤ 1 := by
    rw [← Real.rpow_add_one hk'.ne']
    exact Real.rpow_le_one_of_one_le_of_nonpos hk (by linarith)
  rw [Real.mul_rpow (by positivity) hk'.le, ← sub_mul, abs_mul,abs_sub_comm f l]
  calc
    _ = (L/2)^(α-2) * |l-f| * (|k|^(α-2) * |k|) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ht

def output (ρ : ℝ → ℝ) (α d f l k : ℝ) (p : ℝ → ℝ) (u : Jet (domain ε) m) (y : ℝ) :=
  (↑(f*k) * Complex.I) * full α (weight p) (f*k) y u -
    (↑(l*k) * Complex.I) *
      finiteSymbol ρ d α (coeff α) (weight p) (domain ε) (l*k) y (profile u)

def uncut (α f l k : ℝ) (p : ℝ → ℝ) (u : Jet (domain ε) m) (y : ℝ) :=
  (↑(f*k) * Complex.I) * full α (weight p) (f*k) y u -
    (↑(l*k) * Complex.I) * full α (weight p) (l*k) y u

/-- First two terms in the three-term decomposition. All regularity
comes from the product p f. There is no derivative of a singular
kernel in the vertical direction. -/
theorem uncut_bound (hp : KernelProfile.Signed ε p) (h₀ : 0 < α) (h₁ : α < 1)
    (hL : 0 < L) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f l k : ℝ}, L ≤ f → |l-f| ≤ f/2 → 1 ≤ |k| →
      ∀ u : Jet (domain ε) m,
        Controlled ε m (uncut α f l k p u) (C * |l-f| * (‖u‖ * (1+f*|k|))) := by
  obtain ⟨A,hA,ha⟩ := high hp h₀ h₁ hL m
  obtain ⟨B,hB,hb⟩ := full_lip hp h₀ h₁ m
  let R := (L/2)^(α-2)
  have hr : 0 < R := by unfold R; positivity
  refine ⟨A/L + 2*B*R,by positivity,?_⟩
  intro f l k hf hl hk u
  have hf' := hL.trans_le hf
  obtain ⟨hl',ht,hw,hk₁,hk₂⟩ := frequency hL hf hl hk
  have hu : L ≤ |f*k| := by
    rw [abs_mul,abs_of_pos hf']
    exact hf.trans (le_mul_of_one_le_right hf'.le hk)
  have h := ha (f*k) hu u
  have h' := hb (f*k) (l*k) _ ((by positivity : 0 < L/2).trans_le hw) hk₂ hk₁ u
  have h'' := h'.mono (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exponent h₁ hL hk (f := f) (l := l)) hB.le) (norm_nonneg _))
  refine ((h.scale (↑((f-l)*k) * Complex.I)).add
    (h''.scale (↑(l*k) * Complex.I))).congr (W := uncut α f l k p u) ?_ |>.mono ?_
  · intro y _
    simp only [uncut,Complex.ofReal_mul,Complex.ofReal_sub]
    ring
  · simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    rw [abs_sub_comm f l,← abs_mul l k]
    have ht' := mul_le_mul_of_nonneg_right ht
      (show 0 ≤ B * (R * |l-f|) * ‖u‖ by positivity)
    have hk' : |k| ≤ (1+f*|k|)/L := by
      rw [le_div_iff₀ hL]
      nlinarith [mul_le_mul_of_nonneg_right hf (abs_nonneg k)]
    have hu' := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hk' (abs_nonneg (l-f)))
      (mul_nonneg hA.le (norm_nonneg u))
    refine (add_le_add hu' ht').trans ?_
    calc
      _ = A/L * |l-f| * (‖u‖ * (1+f*|k|)) +
          2*B*R * |l-f| * (‖u‖ * (f*|k|)) := by ring
      _ ≤ _ := by rw [add_mul, add_mul]; gcongr; linarith

theorem finite_bound (hp : KernelProfile.Signed ε p) (hρ : Window ρ)
    (hs : ContDiff ℝ ∞ ρ) (hen : ∀ x, ρ (-x) = ρ x) (h₀ : 0 < α) (h₁ : α < 1)
    (hL : 0 < L) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f l d k : ℝ}, L ≤ f → |l-f| ≤ f/2 →
      8 ≤ d → 4 ≤ d*L^2 → 1 ≤ |k| → ∀ u : Jet (domain ε) m,
        Controlled ε m (output ρ α d f l k p u)
          (C * (|l-f| + d^(-1-α)) * (‖u‖ * (1+f*|k|))) := by
  obtain ⟨A,hA,ha⟩ := uncut_bound hp h₀ h₁ hL m
  obtain ⟨B,hB,hb⟩ := nl_N5_cm hp hρ hs hen h₀ h₁ m
  refine ⟨A+2*B,by positivity,?_⟩
  intro f l d k hf hl hd hd' hk u
  have hf' := hL.trans_le hf
  have hd₀ : 0 < d := by linarith
  obtain ⟨hl',ht,hw,hk₁,_⟩ := frequency hL hf hl hk
  have h := (hb d (l*k) hd u).2.1 (threshold hL (hw.trans hk₁) hd hd')
  refine ((ha hf hl hk u).add
    (h.scale (-(↑(l*k) * Complex.I)))).congr (W := output ρ α d f l k p u) ?_ |>.mono ?_
  · intro y _
    simp only [uncut,output,changeSymbol]
    ring
  · rw [norm_neg,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    refine (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (ht.trans
        (show 2*(f*|k|) ≤ 2*(1+f*|k|) by linarith))
        (by positivity : 0 ≤ B*d^(-1-α)*‖u‖))).trans ?_
    calc
      _ = (A*|l-f| + 2*B*d^(-1-α)) * (‖u‖ * (1+f*|k|)) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

theorem kernel_measurable (α a y : ℝ) :
    Measurable (fun z : ℝ × ℝ => G α |a*z.1| (y-z.2)) := by
  unfold G
  refine Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const) ?_ ?_
  · apply Measurable.const_mul
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    unfold Function.uncurry FrozenKernel.correction FrozenKernel.D
    fun_prop
  · apply Measurable.const_mul
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    unfold Function.uncurry FrozenKernel.density FrozenKernel.F FrozenKernel.D
    fun_prop

theorem finite_measurable (hρ : Window ρ) (α d a y : ℝ) :
    Measurable (fun z : ℝ × ℝ => TruncatedGeneral.finite ρ α d (a*z.1) (y-z.2)) := by
  have hm := hρ.measurable
  unfold TruncatedGeneral.finite
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  unfold Function.uncurry CauchyKernel.cutoff CauchyKernel.potential
  fun_prop

variable {u : ℝ → Jet (domain ε) m}

theorem row_measurable (hp : KernelProfile.Signed ε p)
    (hu : StronglyMeasurable u) (y : ℝ)
    {K : ℝ → ℝ → ℝ} (hK : Measurable (fun z : ℝ × ℝ => K z.1 (y-z.2))) :
    Measurable (fun k => action (K k) p (u k) y) := by
  have hv := KernelFubini.rep_uncurry
    ((coord (domain ε) m 0).continuous.comp_stronglyMeasurable hu)
  have hw := weight_continuous hp
  unfold action
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  exact (((Complex.continuous_ofReal.measurable.comp hK).fun_mul
    (hw.measurable.comp measurable_snd)).fun_mul hv).stronglyMeasurable

theorem profile_measurable (hu : StronglyMeasurable u) (y : ℝ) :
    Measurable (fun k => profile (u k) y) :=
  (KernelFubini.rep_uncurry ((coord (domain ε) m 0).continuous.comp_stronglyMeasurable hu)
    ).comp (measurable_id.prodMk measurable_const)

theorem full_measurable (hp : KernelProfile.Signed ε p) (hu : StronglyMeasurable u)
    (α a y : ℝ) :
    Measurable (fun k => full α (weight p) (a*k) y (u k)) :=
  (measurable_const.fun_mul (profile_measurable hu y)).fun_add
    (row_measurable hp hu y (K := fun k => G α |a*k|) (kernel_measurable α a y))

theorem output_measurable (hp : KernelProfile.Signed ε p) (hρ : Window ρ)
    (hen : ∀ x, ρ (-x) = ρ x) (h₀ : 0 < α) (h₁ : α < 1) (hd : 8 ≤ d)
    (hu : StronglyMeasurable u) (f l y : ℝ) :
    Measurable (fun k => output ρ α d f l k p (u k) y) := by
  have hc (a : ℝ) : Measurable (fun k : ℝ => (↑(a*k) * Complex.I : ℂ)) := by fun_prop
  unfold output finiteSymbol coeff
  simp_rw [TruncatedGeneral.finite_transform hρ hen h₀ h₁ (by linarith : 0 < d)]
  exact ((hc f).fun_mul (full_measurable hp hu α f y)).fun_sub
    ((hc l).fun_mul ((measurable_const.fun_mul (profile_measurable hu y)).fun_add
      (row_measurable hp hu y (K := fun k => TruncatedGeneral.finite ρ α d (l*k))
        (finite_measurable hρ α d l y))))

open AnalyticGraph (mass IsGraph)

variable {μ : Measure ℝ} {r C : ℝ}

/-- A family of bounds on the separate modes determines one strongly
measurable jet and the bound on its exponentially weighted mass. -/
theorem aggregate (hp : KernelProfile.Signed ε p)
    {F : ℝ → ℝ → ℂ} (hf : 0 ≤ f) (hC : 0 ≤ C)
    (hM : ∀ y, Measurable (fun k => F k y))
    (h : ∀ k, Controlled ε m (F k) (C * (‖u k‖ * (1+f*|k|)))) :
    ∃ H : ℝ → Jet (domain ε) m, StronglyMeasurable H ∧
      (∀ k (y : domain ε), coord (domain ε) m 0 (H k) y = F k y) ∧
      mass μ 0 r f H ≤ ENNReal.ofReal C * mass μ 1 r f u := by
  unfold Controlled at h
  choose H he hb using h
  refine ⟨H,?_,he,?_⟩
  · obtain ⟨hl,hu⟩ := domain_geometry hp.small.1 hp.small.2
    apply ModeVarying.measurable_lift hl hu
    apply Measurable.stronglyMeasurable
    apply ContinuousMap.measurable_iff_eval.mpr
    intro y
    simp only [component_eq _ _ (Nat.zero_le m)]
    change Measurable (fun k => coord (domain ε) m 0 (H k) y)
    simp_rw [he]
    exact hM _
  · rw [mass,mass,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro k
    have h' := ENNReal.ofReal_le_ofReal (hb k)
    rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_mul (norm_nonneg _),
      ENNReal.ofReal_add zero_le_one (by positivity), ofReal_norm, ofReal_norm,
      ENNReal.ofReal_one] at h'
    simp only [Wiener.joint,Wiener.horizontal,pow_zero,pow_one,mul_one]
    refine (mul_le_mul' h' (le_refl (Wiener.analytic r k))).trans_eq ?_
    ac_rfl



theorem output_zero (ρ : ℝ → ℝ) (α d f l k : ℝ) (p : ℝ → ℝ) (y : ℝ) :
    output ρ α d f l k p (0 : Jet (domain ε) m) y = 0 := by
  simp [output,full,finiteSymbol,profile,rep_zero]

theorem uncut_zero (α f l k : ℝ) (p : ℝ → ℝ) (y : ℝ) :
    uncut α f l k p (0 : Jet (domain ε) m) y = 0 := by
  simp [uncut,full,profile,rep_zero]

theorem zero_control (v : ℝ → ℂ) (hv : ∀ y, v y = 0) {B : ℝ} (hb : 0 ≤ B) :
    Controlled ε m v B :=
  ⟨0,fun y => by rw [hv,map_zero,zero_apply],by simpa using hb⟩

/-- Representation of the difference and the analytic mass in the
reference scale. -/
def Estimate (μ : Measure ℝ) (r f C : ℝ) (u : ℝ → Jet (domain ε) m)
    (F : ℝ → ℝ → ℂ) : Prop :=
  ∃ H : ℝ → Jet (domain ε) m, StronglyMeasurable H ∧
    (∀ k (y : domain ε), coord (domain ε) m 0 (H k) y = F k y) ∧
    mass μ 0 r f H ≤ ENNReal.ofReal C * mass μ 1 r f u

theorem Estimate.mono {F : ℝ → ℝ → ℂ} {B : ℝ} (h : Estimate μ r f C u F) (hB : C ≤ B) :
    Estimate μ r f B u F := by
  obtain ⟨H,h₁,h₂,h₃⟩ := h
  exact ⟨H,h₁,h₂,h₃.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hB) le_rfl)⟩

theorem Estimate.finite {F : ℝ → ℝ → ℂ} (h : Estimate μ r f C u F)
    (hu : IsGraph μ 1 r f u) :
    ∃ H : ℝ → Jet (domain ε) m, IsGraph μ 0 r f H ∧
      (∀ k (y : domain ε), coord (domain ε) m 0 (H k) y = F k y) ∧
      mass μ 0 r f H ≤ ENNReal.ofReal C * mass μ 1 r f u := by
  obtain ⟨H,h₁,h₂,h₃⟩ := h
  exact ⟨H,⟨h₁.aestronglyMeasurable,h₃.trans_lt (ENNReal.mul_lt_top
    ENNReal.ofReal_lt_top hu.finite)⟩,h₂,h₃⟩

/-- Lemma 3.20(c), first inequality for d finite and d infinite, with
a common constant. The two cases use the same scale in the norm. -/
theorem nl_lam_c_linear (hp : KernelProfile.Signed ε p) (hρ : Window ρ)
    (hs : ContDiff ℝ ∞ ρ) (hen : ∀ x, ρ (-x) = ρ x) (h₀ : 0 < α) (h₁ : α < 1)
    (hL : 0 < L) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure ℝ) (r : ℝ) {f l : ℝ},
      L ≤ f → |l-f| ≤ f/2 → ∀ u : ℝ → Jet (domain ε) m,
      StronglyMeasurable u → (∀ k, |k| < 1 → u k = 0) →
      Estimate μ r f (C * |l-f|) u (fun k => uncut α f l k p (u k)) ∧
      ∀ d : ℝ, 8 ≤ d → 4*L⁻¹^2 ≤ d →
        Estimate μ r f (C * (|l-f| + d^(-1-α))) u (fun k => output ρ α d f l k p (u k)) := by
  obtain ⟨A,hA,ha⟩ := uncut_bound hp h₀ h₁ hL m
  obtain ⟨B,hB,hb⟩ := finite_bound hp hρ hs hen h₀ h₁ hL m
  refine ⟨A+B,by positivity,?_⟩
  intro μ r f l hf hl u hu hz
  have hf' := hL.trans_le hf
  constructor
  · refine Estimate.mono (C := A * |l-f|) ?_
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB.le) (abs_nonneg _))
    apply aggregate hp hf'.le (by positivity)
    · intro y
      have hc (a : ℝ) : Measurable (fun k : ℝ => (↑(a*k) * Complex.I : ℂ)) := by fun_prop
      exact ((hc f).fun_mul (full_measurable hp hu α f y)).fun_sub
        ((hc l).fun_mul (full_measurable hp hu α l y))
    · intro k
      rcases lt_or_ge |k| 1 with hk|hk
      · rw [hz k hk]
        exact zero_control _ (fun y => uncut_zero _ _ _ _ _ y) (by positivity)
      · exact ha hf hl hk (u k)
  · intro d hd hd'
    have hd₀ : 0 < d := by linarith
    have hd₁ : 4 ≤ d*L^2 := by
      rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at hd'
      exact hd'
    refine Estimate.mono (C := B * (|l-f| + d^(-1-α))) ?_
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le) (by positivity))
    apply aggregate hp hf'.le (by positivity)
    · exact output_measurable hp hρ hen h₀ h₁ hd hu f l
    · intro k
      rcases lt_or_ge |k| 1 with hk|hk
      · rw [hz k hk]
        exact zero_control _ (fun y => output_zero _ _ _ _ _ _ _ y) (by positivity)
      · exact hb hf hl hd hd₁ hk (u k)



/-- Formulation invariant under null changes of the input. The equality
at a given frequency holds simultaneously for every vertical point. -/
def OnGraph (μ : Measure ℝ) (r f C : ℝ) (u : ℝ → Jet (domain ε) m)
    (F : ℝ → Jet (domain ε) m → ℝ → ℂ) : Prop :=
  ∃ H : ℝ → Jet (domain ε) m, IsGraph μ 0 r f H ∧
    (∀ᵐ k ∂μ, ∀ y : domain ε, coord (domain ε) m 0 (H k) y = F k (u k) y) ∧
    mass μ 0 r f H ≤ ENNReal.ofReal C * mass μ 1 r f u

theorem lift {F : ℝ → Jet (domain ε) m → ℝ → ℂ} {v : ℝ → Jet (domain ε) m}
    (hu : IsGraph μ 1 r f u) (he : u =ᵐ[μ] v)
    (h : Estimate μ r f C v (fun k => F k (v k))) :
    OnGraph μ r f C u F := by
  have hm : mass μ 1 r f u = mass μ 1 r f v := by
    apply lintegral_congr_ae
    filter_upwards [he] with k hk
    rw [hk]
  have hv : IsGraph μ 1 r f v :=
    ⟨hu.measurable.congr he,hm ▸ hu.finite⟩
  obtain ⟨H,hH,h₁,h₂⟩ := h.finite hv
  refine ⟨H,hH,?_,hm.symm ▸ h₂⟩
  filter_upwards [he] with k hk
  exact fun y => by rw [hk,h₁]

theorem nl_lam_c_linear_graph (hp : KernelProfile.Signed ε p) (hρ : Window ρ)
    (hs : ContDiff ℝ ∞ ρ) (hen : ∀ x, ρ (-x) = ρ x) (h₀ : 0 < α) (h₁ : α < 1)
    (hL : 0 < L) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure ℝ) (r : ℝ) {f l : ℝ},
      L ≤ f → |l-f| ≤ f/2 → ∀ u : ℝ → Jet (domain ε) m,
      IsGraph μ 1 r f u → (∀ᵐ k ∂μ, |k| < 1 → u k = 0) →
      OnGraph μ r f (C * |l-f|) u (fun k => uncut α f l k p) ∧
      ∀ d : ℝ, 8 ≤ d → 4*L⁻¹^2 ≤ d →
        OnGraph μ r f (C * (|l-f| + d^(-1-α))) u (fun k => output ρ α d f l k p) := by
  obtain ⟨C,hC,h⟩ := nl_lam_c_linear hp hρ hs hen h₀ h₁ hL m
  refine ⟨C,hC,?_⟩
  intro μ r f l hf hl u hu hz
  let S := {k : ℝ | 1 ≤ |k|}
  let v := S.indicator (hu.measurable.mk u)
  have hv : StronglyMeasurable v :=
    hu.measurable.stronglyMeasurable_mk.indicator (measurableSet_le measurable_const
      (show Measurable (fun k : ℝ => |k|) by fun_prop))
  have he : u =ᵐ[μ] v := by
    filter_upwards [hu.measurable.ae_eq_mk,hz] with k hk hz'
    by_cases hs' : k ∈ S
    · exact hk.trans (indicator_of_mem hs' _).symm
    · exact (hz' (lt_of_not_ge hs')).trans (indicator_of_notMem hs' _).symm
  have hlow (k) (hk : |k| < 1) : v k = 0 :=
    indicator_of_notMem (show k ∉ S from not_le.mpr hk) _
  obtain ⟨h₁,h₂⟩ := h μ r hf hl v hv hlow
  exact ⟨lift hu he h₁,fun d hd hd' => lift hu he (h₂ d hd hd')⟩

end Gsqg.GraphScaleLinear

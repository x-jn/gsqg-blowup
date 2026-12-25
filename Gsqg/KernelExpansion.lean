module

public import Gsqg.KernelTaylor
public import Gsqg.FrozenTransform

@[expose] public section

/-!
# The physical expansion and its Fourier symbol

In Proposition 3.9 (nl:N0), treat the finite kernel and the subtracted
kernel in one argument. In the latter case, dominance at every height
in the slab follows from the difference at height 3, whose integral is
known exactly by the zero-frequency calculation.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Gsqg.KernelExpansion
open CauchyKernel Multilinear KernelTaylor

variable {α c d r v : ℝ} {χ b ρ : ℝ → ℝ}

/-- The integrable potential after selecting either a finite horizontal
cutoff or the infinite-cutoff subtraction. -/
def G (α c : ℝ) (χ b : ℝ → ℝ) (r v : ℝ) :=
  χ r * (potential α c r v - b r)

/-- A common integrable horizontal majorant controls the kernel and
its primitive at all heights in the slab. -/
structure Controlled (α c : ℝ) (χ b : ℝ → ℝ) : Prop where
  measurable : Measurable χ
  bounded : ∀ r, |χ r| ≤ 1
  offset : Measurable b
  envelope : ∃ H : ℝ → ℝ, Integrable H ∧
    ∀ᵐ r ∂volume, ∀ v : ℝ, |v| ≤ 3 → |G α c χ b r v| ≤ H r

theorem potential_mono (h₀ : 0 < α) (hc : 0 ≤ c) (hr : r ≠ 0)
    {u : ℝ} (h : |u| ≤ |v|) : potential α c r v ≤ potential α c r u := by
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ?_ ?_ (by linarith)) hc
  · positivity
  · exact add_le_add_right (sq_le_sq.mpr h) _

theorem finite_controlled (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hρ : Measurable ρ) (hb : ∀ t, |ρ t| ≤ 1)
    (hs : ∀ t, 1 ≤ |t| → ρ t = 0) (hd : 8 ≤ d) :
    Controlled α c (fun r => ρ (r/d)) (fun _ => 0) := by
  have hp : 0 < d := by linarith
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : -d ≤ d)).mp
    (potential_integrable 0 (-d) d h₀ h₁ hc)
  refine ⟨hρ.comp (by fun_prop), fun r => hb _, measurable_const,
    (Icc (-d) d).indicator (potential α c 0), hi.integrable_indicator measurableSet_Icc, ?_⟩
  filter_upwards [Measure.ae_ne volume (0:ℝ)] with r hr
  intro v _
  rw [G, sub_zero]
  by_cases h : r ∈ Icc (-d) d
  · rw [indicator_of_mem h, abs_mul,
      abs_of_nonneg (by unfold potential; positivity : 0 ≤ potential α c r v)]
    refine (mul_le_mul_of_nonneg_right (hb _) (by unfold potential; positivity :
      0 ≤ potential α c r v)).trans ?_
    rw [one_mul]
    exact (potential_mono h₀ hc hr (by simp : |(0:ℝ)| ≤ |v|)).trans_eq
      (by simp [potential])
  · have h' : 1 ≤ |r/d| := by
      rw [abs_div, abs_of_pos hp, one_le_div hp]
      exact le_of_not_ge (fun hu => h (abs_le.mp hu))
    rw [indicator_of_notMem h, hs _ h', zero_mul, abs_zero]

theorem horizontal_zero (h₀ : 0 < α) (h₁ : α < 1) (v : ℝ) :
    let c := HeatKernel.coefficient α
    Integrable (fun r => potential α c r 0 - potential α c r v) ∧
      (∫ r, potential α c r 0 - potential α c r v) = FrozenKernel.C α * |v| ^ (1-α) := by
  have h := FrozenTransform.horizontal_zero h₀ h₁ v
  rw [FrozenKernel.G_zero_mode h₀ h₁, neg_mul, neg_neg] at h
  simpa only [potential, rpow_radius, radius, Kernel.radius] using h

theorem infinite_controlled (h₀ : 0 < α) (h₁ : α < 1) :
    let c := HeatKernel.coefficient α
    Controlled α c (fun _ => 1) (fun r => potential α c r 0) := by
  intro c
  have hc := (HeatKernel.coefficient_pos h₀ h₁).le
  refine ⟨measurable_const, by simp, by unfold potential; fun_prop,
    _, (horizontal_zero h₀ h₁ 3).1, ?_⟩
  filter_upwards [Measure.ae_ne volume (0:ℝ)] with r hr
  intro v hv
  rw [G, one_mul, abs_sub_comm, abs_of_nonneg
    (sub_nonneg.mpr (potential_mono h₀ hc hr (by simp : |(0:ℝ)| ≤ |v|)))]
  exact sub_le_sub_left (potential_mono h₀ hc hr (by simpa using hv : |v| ≤ |(3:ℝ)|)) _

/-- The primitive includes exactly the same subtraction as the kernel. -/
def P (α c : ℝ) (χ b : ℝ → ℝ) (r v : ℝ) :=
  χ r * (primitive α c r v - v * b r)

theorem P_eq (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c) (χ b : ℝ → ℝ) (r v : ℝ) :
    P α c χ b r v = ∫ t in (0:ℝ)..v, G α c χ b r t := by
  unfold P G primitive
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (potential_integrable r 0 v h₀ h₁ hc) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]

theorem P_finite (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hρ : ∀ t, |t| ≤ 1/2 → ρ t = 1) (hd : 8 ≤ d) (r : ℝ) (hv : |v| ≤ 3) :
    P α c (fun r => ρ (r/d)) (fun _ => 0) r v =
      ∫ t in (0:ℝ)..v, cutoff ρ d α c r t := by
  rw [P, mul_zero, sub_zero, (cutoff_primitive r h₀ h₁ hc hρ hd (by linarith : |v| ≤ 4)).2]
  rfl

theorem Controlled.measurable_G (hC : Controlled α c χ b) :
    Measurable (Function.uncurry (G α c χ b)) := by
  exact (hC.measurable.comp measurable_fst).mul
    ((show Measurable (fun z : ℝ × ℝ => potential α c z.1 z.2) by unfold potential; fun_prop).sub
      (hC.offset.comp measurable_fst))

theorem Controlled.measurable_P (hC : Controlled α c χ b)
    (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c) :
    Measurable (Function.uncurry (P α c χ b)) := by
  let F := fun z : (ℝ × ℝ) × ℝ => G α c χ b z.1.1 z.2
  have hf : Measurable F := hC.measurable_G.comp
    (f := fun z : (ℝ × ℝ) × ℝ => (z.1.1,z.2)) (by fun_prop)
  let S := {z : (ℝ × ℝ) × ℝ | z.2 ∈ Ioc 0 z.1.2}
  let T := {z : (ℝ × ℝ) × ℝ | z.2 ∈ Ioc z.1.2 0}
  have hS : MeasurableSet S := by
    change MeasurableSet ({z : (ℝ × ℝ) × ℝ | 0 < z.2} ∩ {z | z.2 ≤ z.1.2})
    exact (measurableSet_lt (measurable_const (a := (0:ℝ))) measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_snd.comp measurable_fst))
  have hT : MeasurableSet T := by
    change MeasurableSet ({z : (ℝ × ℝ) × ℝ | z.1.2 < z.2} ∩ {z | z.2 ≤ 0})
    exact (measurableSet_lt (measurable_snd.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have h := ((hf.indicator hS).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.sub
    ((hf.indicator hT).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  convert h using 1
  funext z
  rw [Function.uncurry_apply_pair, P_eq h₀ h₁ hc, intervalIntegral,
    ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
  rfl

theorem slab_ae : ∀ᵐ z ∂strip, |z.2| ≤ 3 := by
  have h : ∀ᵐ v ∂(volume.restrict (Icc (-3:ℝ) 3)), |v| ≤ 3 :=
    (ae_restrict_mem measurableSet_Icc).mono fun _ hv => abs_le.mpr hv
  exact Measure.quasiMeasurePreserving_snd.ae h

theorem Controlled.integrable_G (hC : Controlled α c χ b) :
    Integrable (Function.uncurry (G α c χ b)) strip := by
  obtain ⟨H, hI, hH⟩ := hC.envelope
  have hi : Integrable (fun _ => (1:ℝ)) (volume.restrict (Icc (-3:ℝ) 3)) :=
    integrable_const _
  refine (hI.mul_prod hi).mono' hC.measurable_G.aestronglyMeasurable ?_
  have h : ∀ᵐ z ∂strip, ∀ v, |v| ≤ 3 → |G α c χ b z.1 v| ≤ H z.1 :=
    Measure.quasiMeasurePreserving_fst.ae hH
  filter_upwards [h, slab_ae] with z hz hv
  change ‖G α c χ b z.1 z.2‖ ≤ H z.1 * 1
  rw [Real.norm_eq_abs, mul_one]
  exact hz z.2 hv

theorem Controlled.integrable_P (hC : Controlled α c χ b)
    (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c) :
    Integrable (Function.uncurry (P α c χ b)) strip := by
  obtain ⟨H, hI, hH⟩ := hC.envelope
  have hi : Integrable (fun _ => (3:ℝ)) (volume.restrict (Icc (-3:ℝ) 3)) :=
    integrable_const _
  refine (hI.mul_prod hi).mono' (hC.measurable_P h₀ h₁ hc).aestronglyMeasurable ?_
  have h : ∀ᵐ z ∂strip, ∀ v, |v| ≤ 3 → |G α c χ b z.1 v| ≤ H z.1 :=
    Measure.quasiMeasurePreserving_fst.ae hH
  filter_upwards [h, slab_ae] with z hz hv
  rw [Function.uncurry_apply_pair, P_eq h₀ h₁ hc]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := H z.1) ?_).trans ?_
  · intro t ht
    rw [Real.norm_eq_abs]
    exact hz _ (abs_le.mpr
      (uIcc_subset_Icc (by norm_num : (0:ℝ) ∈ Icc (-3:ℝ) 3) (abs_le.mp hv)
        (uIoc_subset_uIcc ht)))
  · rw [sub_zero]
    exact mul_le_mul_of_nonneg_left hv ((abs_nonneg _).trans (hz _ hv))

variable {q : ℝ → ℂ} {Q y : ℝ} {E : Set ℝ} {Δ : ℝ × ℝ → ℝ}

/-- The minus sign is part of the definition of the level-set operator. -/
def pair (B : ℝ → ℝ → ℝ) (q : ℝ → ℂ) (y : ℝ) (z : ℝ × ℝ) : ℂ :=
  -q (y-z.2) * ↑(B z.1 z.2)

theorem integrable_pair {B : ℝ → ℝ → ℝ} (hB : Integrable (Function.uncurry B) strip)
    (hq : Continuous q) (hqb : ∀ t, ‖q t‖ ≤ Q) (y : ℝ) :
    Integrable (pair B q y) strip := by
  have hg : Integrable (fun z : ℝ × ℝ => (B z.1 z.2 : ℂ)) strip := hB.ofReal (𝕜 := ℂ)
  have hm : Continuous (fun z : ℝ × ℝ => -q (y-z.2)) := by fun_prop
  exact hg.bdd_mul (c := Q) hm.aestronglyMeasurable
    (ae_of_all _ fun z => by rw [norm_neg]; exact hqb _)

/-- The full physical integrand of the finite operator, or the
regularized double integral in (nl:Dreg) when χ=1 and b(r)=G(r,0). -/
def integrand (α c : ℝ) (χ b : ℝ → ℝ) (q : ℝ → ℂ) (y : ℝ)
    (Δ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℂ :=
  -q (y-z.2) * ↑(P α c χ b z.1 (z.2 + Δ z))

def linear (α c : ℝ) (χ b : ℝ → ℝ) (q : ℝ → ℂ) (y : ℝ)
    (Δ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℂ :=
  pair (G α c χ b) q y z * ↑(Δ z)

theorem integrand_split (α c : ℝ) (χ b : ℝ → ℝ) (q : ℝ → ℂ) (y : ℝ)
    (Δ : ℝ × ℝ → ℝ) :
    integrand α c χ b q y Δ =
      (pair (P α c χ b) q y + linear α c χ b q y Δ) + residual α c χ q y Δ := by
  funext z
  simp only [integrand, linear, pair, P, G, KernelTaylor.residual, remainder, Pi.add_apply,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub]
  ring

theorem integrable_linear (hC : Controlled α c χ b) (hq : Continuous q)
    (hqb : ∀ t, ‖q t‖ ≤ Q) (hs : ∀ t ∉ E, q t = 0)
    (hΔ : Measurable Δ) (h : Small E y Δ) :
    Integrable (linear α c χ b q y Δ) strip := by
  have hi := integrable_pair hC.integrable_G hq hqb y
  refine hi.norm.mono' (hi.1.mul (Complex.measurable_ofReal.comp hΔ).aestronglyMeasurable) ?_
  refine ae_of_all _ fun z => ?_
  change ‖linear α c χ b q y Δ z‖ ≤ ‖pair (G α c χ b) q y z‖
  by_cases hz : y-z.2 ∈ E
  · rw [linear, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (norm_nonneg _) ((h.bound _ hz).trans (by norm_num))
  · simp [linear, pair, hs _ hz]

theorem integral_split (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hC : Controlled α c χ b) (hq : Continuous q)
    (hqb : ∀ t, ‖q t‖ ≤ Q) (hs : ∀ t ∉ E, q t = 0)
    (hΔ : Measurable Δ) (h : Small E y Δ) :
    Integrable (integrand α c χ b q y Δ) strip ∧
      (∫ z, integrand α c χ b q y Δ z ∂strip) =
        (∫ z, pair (P α c χ b) q y z ∂strip) +
        (∫ z, linear α c χ b q y Δ z ∂strip) + ∫ z, residual α c χ q y Δ z ∂strip := by
  have hp := integrable_pair (hC.integrable_P h₀ h₁ hc) hq hqb y
  have hl := integrable_linear hC hq hqb hs hΔ h
  have hr := (nonlinear_expansion h₀ h₁ hc hC.measurable hC.bounded hq hqb hs hΔ h).2.2.1
  rw [integrand_split]
  refine ⟨(hp.add hl).add hr, ?_⟩
  rw [integral_add' (hp.add hl) hr, integral_add' hp hl]

theorem original_coordinates (hs : ∀ t ∉ E, q t = 0)
    (hdiam : ∀ t ∈ E, |y-t| ≤ 3)
    (hi : Integrable (integrand α c χ b q y Δ) strip) :
    (∫ z, integrand α c χ b q y Δ z ∂strip) =
      ∫ r : ℝ, ∫ t in E, -q t * ↑(P α c χ b r (y-t + Δ (r,y-t))) := by
  have hs' : ∀ z, integrand α c χ b q y Δ z ≠ 0 → y-z.2 ∈ E := by
    intro z hz
    by_contra h
    exact hz (by simp [integrand, hs _ h])
  simpa only [integrand, sub_sub_cancel] using physical_coordinates hi hs' hdiam

/-- Horizontal integration followed by the substitution v=y-t. The
support hypothesis only concerns the integrand, not its factors. -/
theorem horizontal_first {F : ℝ × ℝ → ℂ} (hi : Integrable F strip)
    (hs : ∀ z, F z ≠ 0 → y-z.2 ∈ E) (hdiam : ∀ t ∈ E, |y-t| ≤ 3) :
    (∫ z, F z ∂strip) = ∫ t in E, ∫ r : ℝ, F (r,y-t) := by
  have h₁ : ∀ v ∉ Icc (-3 : ℝ) 3, (∫ r : ℝ, F (r,v)) = 0 := by
    intro v hv
    have he : ∀ r, F (r,v) = 0 := by
      intro r
      by_contra h
      apply hv
      exact abs_le.mp (by simpa using hdiam _ (hs (r,v) h))
    simp [he]
  have h₂ : ∀ t ∉ E, (∫ r : ℝ, F (r,y-t)) = 0 := by
    intro t ht
    have he : ∀ r, F (r,y-t) = 0 := by
      intro r
      by_contra h
      exact ht (by simpa using hs (r,y-t) h)
    simp [he]
  rw [integral_prod_symm _ hi, setIntegral_eq_integral_of_forall_compl_eq_zero h₁,
    setIntegral_eq_integral_of_forall_compl_eq_zero h₂]
  exact (integral_sub_left_eq_self (fun v => ∫ r : ℝ, F (r,v)) volume y).symm

/-- The zeroth-order term is an integral only over the vertical support. -/
theorem horizontal_pair {B : ℝ → ℝ → ℝ} (hi : Integrable (pair B q y) strip)
    (hs : ∀ t ∉ E, q t = 0) (hdiam : ∀ t ∈ E, |y-t| ≤ 3) :
    (∫ z, pair B q y z ∂strip) =
      ∫ t in E, -q t * ↑(∫ r : ℝ, B r (y-t)) := by
  have hs' : ∀ z, pair B q y z ≠ 0 → y-z.2 ∈ E := by
    intro z hz
    by_contra h
    exact hz (by simp [pair, hs _ h])
  rw [horizontal_first hi hs' hdiam]
  simp only [pair, sub_sub_cancel, integral_const_mul, integral_complex_ofReal]

theorem integral_abs_pow (h₁ : α < 1) (v : ℝ) :
    (∫ t in (0:ℝ)..v, |t| ^ (1-α)) = v * |v| ^ (1-α) / (2-α) := by
  have hp (s : ℝ) (hs : 0 ≤ s) :
      (∫ t in (0:ℝ)..s, |t| ^ (1-α)) = s * s ^ (1-α) / (2-α) := by
    have he : EqOn (fun t : ℝ => |t| ^ (1-α)) (fun t => t ^ (1-α)) (uIcc 0 s) := by
      rw [uIcc_of_le hs]
      exact fun t ht => by simp [abs_of_nonneg ht.1]
    rw [intervalIntegral.integral_congr he, integral_rpow (Or.inl (by linarith : -1 < 1-α)),
      Real.zero_rpow (by linarith : 1-α+1 ≠ 0), sub_zero,
      Real.rpow_add' hs (by linarith : 1-α+1 ≠ 0), Real.rpow_one]
    ring
  rcases le_total 0 v with hv|hv
  · rw [hp v hv, abs_of_nonneg hv]
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := -v) (fun t : ℝ => |t| ^ (1-α))
  simp only [abs_neg, neg_neg, neg_zero, hp (-v) (neg_nonneg.mpr hv)] at h
  rw [intervalIntegral.integral_symm, ← h, abs_of_nonpos hv]
  ring

/-- The subtracted primitive has the signed power law of (nl:N0)(a).
The exchange of integrals uses the common horizontal majorant. -/
theorem horizontal_infinite_P (h₀ : 0 < α) (h₁ : α < 1) (hv : |v| ≤ 3) :
    let c := HeatKernel.coefficient α
    (∫ r : ℝ, P α c (fun _ => 1) (fun r => potential α c r 0) r v) =
      -(FrozenKernel.C α / (2-α) * v * |v| ^ (1-α)) := by
  intro c
  let B := G α c (fun _ => 1) (fun r => potential α c r 0)
  have hi : Integrable (Function.uncurry B) strip := (infinite_controlled h₀ h₁).integrable_G
  have hsub : uIoc 0 v ⊆ Icc (-3:ℝ) 3 :=
    uIoc_subset_uIcc.trans (uIcc_subset_Icc (by norm_num) (abs_le.mp hv))
  have hi' : Integrable (Function.uncurry (fun t r => B r t))
      ((volume.restrict (uIoc 0 v)).prod volume) :=
    hi.swap.mono_measure (Measure.prod_mono (Measure.restrict_mono_set _ hsub) le_rfl)
  have hb (t : ℝ) : (∫ r : ℝ, B r t) = -FrozenKernel.C α * |t| ^ (1-α) := by
    have h := (horizontal_zero h₀ h₁ t).2
    simp only [B, G, one_mul, neg_mul, ← h, ← integral_neg, neg_sub]
    rfl
  have hc : 0 ≤ c := (HeatKernel.coefficient_pos h₀ h₁).le
  simp_rw [P_eq h₀ h₁ hc]
  rw [← intervalIntegral_integral_swap hi']
  simp_rw [hb]
  rw [intervalIntegral.integral_const_mul, integral_abs_pow h₁]
  ring

/-- Proposition 3.9(a), the explicit zero graph for d=∞, with the
normalization fixed by the heat representation. -/
theorem nl_N0_zero_infinite (h₀ : 0 < α) (h₁ : α < 1)
    (hq : Continuous q) (hqb : ∀ t, ‖q t‖ ≤ Q) (hs : ∀ t ∉ E, q t = 0)
    (hE : MeasurableSet E) (hdiam : ∀ t ∈ E, |y-t| ≤ 3) :
    let c := HeatKernel.coefficient α
    (∫ z, pair (P α c (fun _ => 1) (fun r => potential α c r 0)) q y z ∂strip) =
      ↑(FrozenKernel.C α / (2-α)) *
      ∫ t in E, q t * (↑(y-t) : ℂ) * ↑(|y-t| ^ (1-α)) := by
  intro c
  have hi := integrable_pair ((infinite_controlled h₀ h₁).integrable_P h₀ h₁
    (HeatKernel.coefficient_pos h₀ h₁).le) hq hqb y
  rw [horizontal_pair hi hs hdiam, ← integral_const_mul]
  refine setIntegral_congr_fun hE fun t ht => ?_
  rw [horizontal_infinite_P h₀ h₁ (hdiam t ht), Complex.ofReal_neg,
    Complex.ofReal_mul, Complex.ofReal_mul]
  ring

section OriginalVariables

/-- Physical measure in the variables (r,y'). -/
abbrev slab (E : Set ℝ) : Measure (ℝ × ℝ) :=
  (volume : Measure ℝ).prod (volume.restrict E)

def row (B : ℝ → ℝ → ℝ) (q : ℝ → ℂ) (y : ℝ) (z : ℝ × ℝ) : ℂ :=
  -q z.2 * ↑(B z.1 (y-z.2))

theorem row_measurable {B : ℝ → ℝ → ℝ} (hm : Measurable (Function.uncurry B))
    (hq : Continuous q) (y : ℝ) : Measurable (row B q y) :=
  (hq.measurable.comp measurable_snd).neg.mul (Complex.measurable_ofReal.comp
    (hm.comp (f := fun z : ℝ × ℝ => (z.1,y-z.2)) (by fun_prop)))

theorem row_bound {B : ℝ → ℝ → ℝ} {H : ℝ → ℝ}
    (hH : ∀ᵐ r ∂volume, ∀ v : ℝ, |v| ≤ 3 → |B r v| ≤ H r)
    (hqb : ∀ t, ‖q t‖ ≤ Q) :
    ∀ᵐ z ∂slab E, ∀ u, |u-z.2| ≤ 3 → ‖row B q u z‖ ≤ H z.1 * Q := by
  have h : ∀ᵐ z ∂slab E, ∀ v, |v| ≤ 3 → |B z.1 v| ≤ H z.1 :=
    Measure.quasiMeasurePreserving_fst.ae hH
  filter_upwards [h] with z hz
  intro u hu
  rw [row, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul (hz _ hu) (hqb _) (norm_nonneg _) ((abs_nonneg _).trans (hz _ hu))

variable [IsFiniteMeasure (volume.restrict E)]

theorem row_integrable {B : ℝ → ℝ → ℝ} {H : ℝ → ℝ}
    (hm : Measurable (Function.uncurry B)) (hI : Integrable H)
    (hH : ∀ᵐ r ∂volume, ∀ v : ℝ, |v| ≤ 3 → |B r v| ≤ H r)
    (hq : Continuous q) (hqb : ∀ t, ‖q t‖ ≤ Q) (hE : MeasurableSet E)
    (hd : ∀ t ∈ E, |y-t| ≤ 3) : Integrable (row B q y) (slab E) := by
  have hi : Integrable (fun _ : ℝ => Q) (volume.restrict E) := integrable_const _
  refine (hI.mul_prod hi).mono' (row_measurable hm hq y).aestronglyMeasurable ?_
  have he : ∀ᵐ z ∂slab E, z.2 ∈ E := Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE)
  filter_upwards [row_bound (E := E) hH hqb, he] with z hz he'
  exact hz y (hd _ he')

theorem Controlled.row_G (hC : Controlled α c χ b)
    (hq : Continuous q) (hqb : ∀ t, ‖q t‖ ≤ Q) (hE : MeasurableSet E)
    (hd : ∀ t ∈ E, |y-t| ≤ 3) : Integrable (row (G α c χ b) q y) (slab E) := by
  obtain ⟨_, hI, hH⟩ := hC.envelope
  exact row_integrable hC.measurable_G hI hH hq hqb hE hd

theorem Controlled.row_P (hC : Controlled α c χ b)
    (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hq : Continuous q) (hqb : ∀ t, ‖q t‖ ≤ Q) (hE : MeasurableSet E)
    (hd : ∀ t ∈ E, |y-t| ≤ 3) : Integrable (row (P α c χ b) q y) (slab E) := by
  obtain ⟨H, hI, hH⟩ := hC.envelope
  refine row_integrable (hC.measurable_P h₀ h₁ hc) (hI.mul_const 3) ?_ hq hqb hE hd
  filter_upwards [hH] with r hr
  intro v hv
  rw [← Real.norm_eq_abs, P_eq h₀ h₁ hc]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := H r) ?_).trans ?_
  · intro t ht
    rw [Real.norm_eq_abs]
    exact hr _ (abs_le.mpr
      (uIcc_subset_Icc (by norm_num : (0:ℝ) ∈ Icc (-3:ℝ) 3) (abs_le.mp hv)
        (uIoc_subset_uIcc ht)))
  · rw [sub_zero]
    exact mul_le_mul_of_nonneg_left hv ((abs_nonneg _).trans (hr _ hv))

omit [IsFiniteMeasure (volume.restrict E)] in
theorem pair_eq_row {B : ℝ → ℝ → ℝ} (hi : Integrable (pair B q y) strip)
    (hi' : Integrable (row B q y) (slab E))
    (hs : ∀ t ∉ E, q t = 0) (hd : ∀ t ∈ E, |y-t| ≤ 3) :
    (∫ z, pair B q y z ∂strip) = ∫ z, row B q y z ∂slab E := by
  rw [horizontal_pair hi hs hd, integral_prod_symm _ hi']
  simp only [row, integral_const_mul, integral_complex_ofReal]

theorem P_derivative (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (χ b : ℝ → ℝ) (hr : r ≠ 0) (v : ℝ) :
    HasDerivAt (P α c χ b r) (G α c χ b r v) v := by
  have hne : (r,v) ≠ (0,0) := fun h => hr (congrArg Prod.fst h)
  have hm : Measurable (potential α c r) := by unfold potential; fun_prop
  have hp : HasDerivAt (primitive α c r) (potential α c r v) v :=
    intervalIntegral.integral_hasDerivAt_right (potential_integrable r 0 v h₀ h₁ hc)
      hm.stronglyMeasurable.stronglyMeasurableAtFilter (potential_hasDerivAt α c hne).continuousAt
  unfold P G
  simpa only [one_mul, Pi.sub_apply] using
    (hp.sub ((hasDerivAt_id' v).mul_const (b r))).const_mul (χ r)

/-- The shear in the same variables as the physical graph integral. -/
def shear (α c : ℝ) (χ b : ℝ → ℝ) (q : ℝ → ℂ) (E : Set ℝ) (y : ℝ) :=
  ∫ z, q z.2 * ↑(G α c χ b z.1 (y-z.2)) ∂slab E

/-- At the zero graph differentiate in the original coordinates.
The integrable bound is uniform in a full neighborhood of the height. -/
theorem nl_N0_zero_derivative (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hC : Controlled α c χ b)
    (hq : Continuous q) (hqb : ∀ t, ‖q t‖ ≤ Q) (hs : ∀ t ∉ E, q t = 0)
    (hE : MeasurableSet E) (hd : ∀ t ∈ E, |y-t| ≤ 5/2) :
    HasDerivAt (fun u => ∫ z, pair (P α c χ b) q u z ∂strip)
      (-shear α c χ b q E y) y := by
  let F := row (P α c χ b) q
  let D := row (G α c χ b) q
  let S := Metric.ball y (1/2)
  have hS : S ∈ 𝓝 y := Metric.ball_mem_nhds _ (by norm_num)
  have hu (u : ℝ) (hu : u ∈ S) (t : ℝ) (ht : t ∈ E) : |u-t| ≤ 3 := by
    have hm : |u-y| < 1/2 := by simpa [S, Real.dist_eq] using hu
    have hh := hd t ht
    rw [abs_lt] at hm
    rw [abs_le] at hh ⊢
    constructor <;> linarith
  have hy := hu y (Metric.mem_ball_self (by norm_num))
  obtain ⟨H, hI, hH⟩ := hC.envelope
  have hi : Integrable (fun _ : ℝ => Q) (volume.restrict E) := integrable_const _
  have he : ∀ᵐ z ∂slab E, z.2 ∈ E := Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE)
  have hr : ∀ᵐ z ∂slab E, z.1 ≠ 0 :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume (0:ℝ))
  have hbound : ∀ᵐ z ∂slab E, ∀ u ∈ S, ‖D u z‖ ≤ H z.1 * Q := by
    filter_upwards [he, row_bound (E := E) hH hqb] with z hz hb
    exact fun u h => hb u (hu u h z.2 hz)
  have hdiff : ∀ᵐ z ∂slab E, ∀ u ∈ S, HasDerivAt (fun t => F t z) (D u z) u := by
    filter_upwards [hr] with z hz
    intro u _
    have h := (P_derivative h₀ h₁ hc χ b hz (u-z.2)).comp u
      ((hasDerivAt_id' u).sub_const z.2)
    rw [mul_one] at h
    exact h.ofReal_comp.const_mul _
  have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D) hS
    (Eventually.of_forall fun u => (row_measurable (hC.measurable_P h₀ h₁ hc) hq u).aestronglyMeasurable)
    (hC.row_P h₀ h₁ hc hq hqb hE hy) (hC.row_G hq hqb hE hy).1
    hbound (hI.mul_prod hi) hdiff).2
  have heq : (∫ z, D y z ∂slab E) = -shear α c χ b q E y := by
    simp only [D, row, shear, neg_mul, integral_neg]
  rw [← heq]
  refine hder.congr_of_eventuallyEq ?_
  filter_upwards [hS] with u h
  exact pair_eq_row (integrable_pair (hC.integrable_P h₀ h₁ hc) hq hqb u)
    (hC.row_P h₀ h₁ hc hq hqb hE (hu _ h)) hs (hu _ h)

end OriginalVariables

section Symbol

open Compactness VerticalJet AnalyticGraph GraphIncrement

variable {ε L : ℝ} {μ : Measure ℝ} {m : ℕ} {f : ℝ → Jet (domain ε) m}

/-- Horizontal transform of an integrable kernel with angular frequency κ. -/
def transform (B : ℝ → ℝ → ℝ) (κ v : ℝ) : ℂ :=
  ∫ r : ℝ, phase (-(κ*r)) * ↑(B r v)

/-- The symbol with the coefficient of the integral carrying the plus
sign. For d=∞ the regularized symbol still needs the scalar γ term. -/
def symbol (α c : ℝ) (χ b : ℝ → ℝ) (q : ℝ → ℂ) (E : Set ℝ)
    (κ y : ℝ) (a : ℝ → ℂ) : ℂ :=
  -shear α c χ b q E y * a y +
    ∫ t in E, transform (G α c χ b) κ (y-t) * q t * a t

/-- The integrand before Fubini in the linear term. -/
def wave (K : ℝ × ℝ → ℂ) (L x y : ℝ) (f : ℝ → Jet (domain ε) m)
    (k : ℝ) (z : ℝ × ℝ) : ℂ :=
  K z * Multilinear.delta L x y (fun k => profile (f k)) k z

theorem profile_bound (u : Jet (domain ε) m) (t : ℝ) : ‖profile u t‖ ≤ ‖u‖ := by
  by_cases h : t ∈ domain ε
  · exact norm_profile u h
  · rw [profile, rep, dite_eq_right h, norm_zero]
    exact norm_nonneg _

theorem profile_joint {a : ℝ → Jet (domain ε) m} (h : StronglyMeasurable a) :
    Measurable (Function.uncurry (fun k => profile (a k))) :=
  KernelFubini.rep_uncurry ((coord (domain ε) m 0).continuous.comp_stronglyMeasurable h)

theorem measurable_wave {K : ℝ × ℝ → ℂ} (hK : Measurable K)
    (hf : StronglyMeasurable f) (L x y : ℝ) :
    Measurable (Function.uncurry (wave K L x y f)) := by
  have h₁ : Measurable (fun z : ℝ × (ℝ × ℝ) => profile (f z.1) y) :=
    (profile_joint hf).comp (f := fun z : ℝ × (ℝ × ℝ) => (z.1,y)) (by fun_prop)
  have h₂ : Measurable (fun z : ℝ × (ℝ × ℝ) => profile (f z.1) (y-z.2.2)) :=
    (profile_joint hf).comp (f := fun z : ℝ × (ℝ × ℝ) => (z.1,y-z.2.2)) (by fun_prop)
  have h₃ : Measurable (fun z : ℝ × (ℝ × ℝ) => phase (z.1*x)) := by unfold phase; fun_prop
  have h₄ : Measurable (fun z : ℝ × (ℝ × ℝ) => phase (z.1*(x-L*z.2.1))) := by
    unfold phase; fun_prop
  exact (hK.comp measurable_snd).mul ((h₃.mul h₁).sub (h₄.mul h₂))

theorem profile_phase_integrable (hf : Integrable f μ) (x t : ℝ) :
    Integrable (fun k => phase (k*x) * profile (f k) t) μ := by
  have h : AEStronglyMeasurable (fun k => profile (f k) t) μ := by
    have hm : Measurable (fun k => profile (hf.1.mk f k) t) :=
      (profile_joint hf.1.stronglyMeasurable_mk).comp (f := fun k => (k,t)) (by fun_prop)
    refine hm.aestronglyMeasurable.congr ?_
    filter_upwards [hf.1.ae_eq_mk] with k hk
    exact congrArg (fun u => profile u t) hk.symm
  exact (hf.norm.mono' h (ae_of_all _ fun k => profile_bound (f k) t)).bdd_mul
    (c := 1) (by unfold phase; fun_prop) (ae_of_all _ fun k => (norm_phase _).le)

theorem wave_integrable {K : ℝ × ℝ → ℂ} (hK : Measurable K)
    (hi : Integrable K strip) (hf : Integrable f μ) (L x y : ℝ) :
    Integrable (Function.uncurry (wave K L x y f)) (μ.prod strip) := by
  have hm : AEStronglyMeasurable (Function.uncurry (wave K L x y f)) (μ.prod strip) := by
    have he : ∀ᵐ z ∂μ.prod strip, f z.1 = hf.1.mk f z.1 :=
      Measure.quasiMeasurePreserving_fst.ae hf.1.ae_eq_mk
    refine (measurable_wave hK hf.1.stronglyMeasurable_mk L x y).aestronglyMeasurable.congr ?_
    filter_upwards [he] with z hz
    simp only [Function.uncurry, wave, Multilinear.delta, hz]
  refine ((hf.norm.const_mul 2).mul_prod hi.norm).mono' hm (ae_of_all _ fun ⟨k,z⟩ => ?_)
  rw [Function.uncurry_apply_pair, wave, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (delta_free (profile_bound _ _) (profile_bound _ _)) (norm_nonneg _)

theorem wave_physical {K : ℝ × ℝ → ℂ} (hf : Integrable f μ)
    (L x y : ℝ) (z : ℝ × ℝ) :
    (∫ k, wave K L x y f k z ∂μ) = K z *
      (Multilinear.inverse μ (fun k => profile (f k)) x y -
        Multilinear.inverse μ (fun k => profile (f k)) (x-L*z.1) (y-z.2)) := by
  unfold wave Multilinear.delta Multilinear.inverse
  rw [integral_const_mul, integral_sub (profile_phase_integrable hf _ _)
    (profile_phase_integrable hf _ _)]

theorem domain_diameter (he : ε ≤ 1/10) (hy : y ∈ domain ε) :
    ∀ t ∈ domain ε, |y-t| ≤ 3 := by
  intro t ht
  linarith [abs_sub y t, abs_vertical he hy, abs_vertical he ht]

theorem pair_measurable {B : ℝ → ℝ → ℝ} (hB : Measurable (Function.uncurry B))
    (hq : Continuous q) (y : ℝ) : Measurable (pair B q y) :=
  (hq.measurable.comp (f := fun z : ℝ × ℝ => y-z.2) (by fun_prop)).neg.mul
    (Complex.measurable_ofReal.comp hB)

theorem shear_eq (hC : Controlled α c χ b)
    (hq : Continuous q) (hqb : ∀ t, ‖q t‖ ≤ Q) (hs : ∀ t ∉ domain ε, q t = 0)
    (he : ε ≤ 1/10) (hy : y ∈ domain ε) :
    (∫ z, pair (G α c χ b) q y z ∂strip) = -shear α c χ b q (domain ε) y := by
  have hE : IsCompact (domain ε) := isCompact_iff_compactSpace.mpr inferInstance
  have : IsFiniteMeasure (volume.restrict (domain ε)) :=
    isFiniteMeasure_restrict.mpr hE.measure_lt_top.ne
  have hd := domain_diameter he hy
  rw [pair_eq_row (integrable_pair hC.integrable_G hq hqb y)
    (hC.row_G hq hqb hE.measurableSet hd) hs hd]
  simp only [row, shear, neg_mul, integral_neg]

/-- Integration at a fixed frequency gives precisely the signed two terms
of (nl:symbol) for the integrable kernel. -/
theorem wave_frequency (hC : Controlled α c χ b)
    (hq : Continuous q) (hqb : ∀ t, ‖q t‖ ≤ Q) (hs : ∀ t ∉ domain ε, q t = 0)
    (he : ε ≤ 1/10) (hy : y ∈ domain ε)
    (f : ℝ → Jet (domain ε) m) (L x k : ℝ) :
    (∫ z, wave (pair (G α c χ b) q y) L x y f k z ∂strip) =
      phase (k*x) * symbol α c χ b q (domain ε) (L*k) y (profile (f k)) := by
  let K := pair (G α c χ b) q y
  let a := profile (f k)
  let A : ℝ × ℝ → ℂ := fun z => phase (-(L*k*z.1)) * a (y-z.2)
  have hK : Integrable K strip := integrable_pair hC.integrable_G hq hqb y
  have hm : Measurable (fun z : ℝ × ℝ => a (y-z.2)) :=
    (profile_joint (a := fun _ => f k) stronglyMeasurable_const).comp
      (f := fun z : ℝ × ℝ => (k,y-z.2)) (by fun_prop)
  have hA : Integrable (fun z => K z * A z) strip := by
    refine hK.mul_bdd (c := ‖f k‖) ?_ (ae_of_all _ fun z => ?_)
    · have hm' : Measurable (fun z : ℝ × ℝ => phase (-(L*k*z.1))) := by unfold phase; fun_prop
      exact (hm'.mul hm).aestronglyMeasurable
    · unfold A
      rw [norm_mul, norm_phase, one_mul]
      exact profile_bound (f k) _
  have hS : ∀ z, K z * A z ≠ 0 → y-z.2 ∈ domain ε := by
    intro z hz
    by_contra h
    exact hz (by simp [K, pair, hs _ h])
  have ha : (∫ z, K z * A z ∂strip) =
      -(∫ t in domain ε, transform (G α c χ b) (L*k) (y-t) * q t * a t) := by
    rw [horizontal_first hA hS (domain_diameter he hy), ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [K, pair, A, sub_sub_cancel, transform]
    rw [← integral_mul_const, ← integral_mul_const, ← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun r => by ring)
  have heq (z : ℝ × ℝ) :
      wave K L x y f k z = phase (k*x) * (K z * a y - K z * A z) := by
    rw [wave, delta_factored]
    unfold A a
    ring
  change (∫ z, wave K L x y f k z ∂strip) = _
  simp_rw [heq]
  rw [integral_const_mul, integral_sub (hK.mul_const _) hA, integral_mul_const, ha, sub_neg_eq_add]
  exact congrArg (fun w => phase (k*x) * (w * a y +
    ∫ t in domain ε, transform (G α c χ b) (L*k) (y-t) * q t * a t))
      (shear_eq hC hq hqb hs he hy)

/-- Fubini for the linear term of (nl:exp), with the sign of the Fourier
character fixed by x−λr. The inversion works for every integrable real
graph, without a low-frequency condition on the subtracted integral. -/
theorem nl_N0_linear [SigmaFinite μ] (hC : Controlled α c χ b)
    (hq : Continuous q) (hqb : ∀ t, ‖q t‖ ≤ Q) (hs : ∀ t ∉ domain ε, q t = 0)
    (he : ε ≤ 1/10) (hy : y ∈ domain ε)
    (hf : Integrable f μ) (hr : RealGraph μ f) (L x : ℝ) :
    let F := fun k => phase (k*x) * symbol α c χ b q (domain ε) (L*k) y (profile (f k))
    Integrable F μ ∧
      (∫ k, F k ∂μ) = ∫ z, linear α c χ b q y (fun z => (GraphIncrement.delta μ L f x z.1 y (y-z.2)).re) z ∂strip := by
  intro F
  let K := pair (G α c χ b) q y
  have hK : Integrable K strip := integrable_pair hC.integrable_G hq hqb y
  have hI := wave_integrable (pair_measurable hC.measurable_G hq y) hK hf L x y
  have hfr : (fun k => ∫ z, wave K L x y f k z ∂strip) = F :=
    funext fun k => wave_frequency hC hq hqb hs he hy f L x k
  rw [← hfr]
  refine ⟨hI.integral_prod_left, (integral_integral_swap hI).trans ?_⟩
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [wave_physical hf, linear]
  by_cases ht : y-z.2 ∈ domain ε
  · rw [inverse_profile hf hy, inverse_profile hf ht, hr.delta_real hy ht]
    rfl
  · simp [pair, hs _ ht]

/-- The diagonal Fourier form of order j+2 in the expansion. -/
def form (μ : Measure ℝ) (α c : ℝ) (χ : ℝ → ℝ) (q : ℝ → ℂ)
    (L x y : ℝ) (f : ℝ → Jet (domain ε) 1) (j : ℕ) : ℂ :=
  ∫ k, modeTerm α c χ q L x y f j k ∂frequencies (Fin (j+2)) μ

/-- Expansion of the integral in its original variables. In the finite
case this includes every frequency, including the zero atom. At infinity
the equation is for the physical part of (nl:Dreg). -/
theorem nl_N0_expansion [SigmaFinite μ] {f : ℝ → Jet (domain ε) 1}
    (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c) (hC : Controlled α c χ b)
    (hq : Continuous q) (hqb : ∀ t, ‖q t‖ ≤ Q) (hs : ∀ t ∉ domain ε, q t = 0)
    (he : ε ≤ 1/10) (hf : IsGraph μ 1 0 L f) (hL : 0 ≤ L)
    (hsmall : mass μ 1 0 L f ≤ ENNReal.ofReal (1/32))
    (hr : RealGraph μ f) (hy : y ∈ domain ε) (x : ℝ) :
    let D := displacement μ L f x y
    let F := fun k => phase (k*x) * symbol α c χ b q (domain ε) (L*k) y (profile (f k))
    Integrable (integrand α c χ b q y D) strip ∧ Integrable F μ ∧
    Summable (fun j => ‖form μ α c χ q L x y f j‖) ∧
      (∫ r : ℝ, ∫ t in domain ε,
        -q t * ↑(P α c χ b r (y-t + (GraphIncrement.delta μ L f x r y t).re))) =
        (∫ z, pair (P α c χ b) q y z ∂strip) +
        (∫ k, F k ∂μ) + ∑' j, form μ α c χ q L x y f j := by
  intro D F
  have hD : Measurable D := measurable_delta (hf.integrable le_rfl) L x y
  have hd := domain_diameter he hy
  obtain ⟨hi, hsplit⟩ := integral_split h₀ h₁ hc hC hq hqb hs hD
    (displacement_small he hf hL hsmall hy x)
  obtain ⟨hl, hlin⟩ := nl_N0_linear hC hq hqb hs he hy (hf.integrable le_rfl) hr L x
  obtain ⟨_, _, ha, hn⟩ :=
    nl_N0_nonlinear h₀ h₁ hc hC.measurable hC.bounded hq hqb hs he hf hL hsmall hr hy x
  refine ⟨hi, hl, ha, ?_⟩
  rw [original_coordinates hs hd hi] at hsplit
  simp only [D, displacement, sub_sub_cancel] at hsplit
  exact hsplit.trans (congrArg₂ (· + ·) (congrArg (_ + ·) hlin.symm) hn.tsum_eq.symm)

end Symbol

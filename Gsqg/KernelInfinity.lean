module

public import Gsqg.KernelExpansion

@[expose] public section

/-!
# The infinite-cutoff expansion

In (nl:Dreg) the subtracted physical kernel and its missing constant
in the vertical variable have different Fourier meanings. We first
identify the absolutely integrable difference at nonzero frequencies.
The scalar term is restored only where the data allow it.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Gsqg.KernelInfinity
open Multilinear CauchyKernel KernelExpansion

variable {α κ : ℝ}

/-- The heat-kernel coefficient fixes the normalization of the potential. -/
abbrev coeff := HeatKernel.coefficient

def plane (α v r : ℝ) := potential α (coeff α) r v

/-- The physical offset, before taking a Fourier transform. -/
def offset (α : ℝ) := plane α 0

def subtracted (α : ℝ) := G α (coeff α) (fun _ => 1) (offset α)

theorem subtracted_eq (α r v : ℝ) :
    subtracted α r v = plane α v r - plane α 0 r := by
  simp [subtracted, G, offset, plane]

theorem subtracted_integrable (h₀ : 0 < α) (h₁ : α < 1) (v : ℝ) :
    Integrable (fun r => subtracted α r v) := by
  refine (horizontal_zero h₀ h₁ v).1.neg.congr (ae_of_all _ fun r => ?_)
  dsimp only
  rw [Pi.neg_apply, neg_sub, subtracted_eq]
  rfl

/-- The cosine integral equals the complex transform of an integrable
even real kernel. No transform of its separate divergent summands is used. -/
theorem transform_cos {B : ℝ → ℝ → ℝ} {v : ℝ}
    (hi : Integrable (fun r => B r v)) (he : ∀ r, B (-r) v = B r v) (κ : ℝ) :
    transform B κ v = ↑(∫ r : ℝ, B r v * Real.cos (|κ| * r)) := by
  let F := fun r : ℝ => phase (-(κ*r)) * (B r v : ℂ)
  have hm : Measurable (fun r : ℝ => phase (-(κ*r))) := by unfold phase; fun_prop
  have hF : Integrable F := (hi.ofReal (𝕜 := ℂ)).bdd_mul hm.aestronglyMeasurable
    (ae_of_all _ fun r => (norm_phase _).le)
  have hcos (r : ℝ) : Real.cos (|κ| * r) = Real.cos (κ*r) := by
    rcases le_total 0 κ with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, neg_mul, Real.cos_neg]
  have hp (r : ℝ) : F (-r) + F r = 2 * ↑(B r v * Real.cos (|κ| * r)) := by
    unfold F
    rw [he, hcos, mul_neg, neg_neg, ← add_mul, phase, phase, Complex.ofReal_neg,
      Complex.ofReal_mul (B r v), Complex.ofReal_cos,
      mul_comm Complex.I, mul_comm Complex.I, ← Complex.two_cos]
    ring
  apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
  change 2 * (∫ r : ℝ, F r) = _
  rw [two_mul]
  calc
    _ = (∫ r : ℝ, F (-r)) + ∫ r : ℝ, F r := by rw [integral_neg_eq_self F volume]
    _ = _ := by
      rw [← integral_add hF.comp_neg hF, ← integral_complex_ofReal, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ hp)

theorem cos_integrable {μ : Measure ℝ} {f : ℝ → ℝ} (hf : Integrable f μ) (κ : ℝ) :
    Integrable (fun r => f r * Real.cos (κ*r)) μ :=
  hf.mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun r => by
    rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)

theorem truncated_integrable (h₀ : 0 < α) (h₁ : α < 1) {R : ℝ}
    (hR : 0 ≤ R) (v κ : ℝ) :
    IntegrableOn (fun r => plane α v r * Real.cos (κ*r)) (Icc (-R) R) := by
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le (neg_le_self hR)).mp
    (potential_integrable v (-R) R h₀ h₁ (HeatKernel.coefficient_pos h₀ h₁).le)
  have he : plane α v = potential α (coeff α) v := by
    funext r
    rw [plane, potential, potential, add_comm (r^2)]
  rw [he]
  exact cos_integrable hi κ

theorem horizontal_limit (h₀ : 0 < α) (h₁ : α < 1) (hk : κ ≠ 0) (v : ℝ) :
    Tendsto (fun R => ∫ r in Icc (-R) R, plane α v r * Real.cos (|κ| * r))
      atTop (𝓝 (FrozenKernel.G α |κ| v)) := by
  simpa only [plane, potential, rpow_radius, radius, Kernel.radius, coeff] using
    FrozenTransform.horizontal_limit h₀ h₁ (abs_pos.mpr hk) v

/-- The linearized regularized double integral contributes Gκ(v)−γκ.
This proof uses convergence of the symmetric truncations, while the
left hand side itself is a Lebesgue integral over the full line. -/
theorem transform_subtracted (h₀ : 0 < α) (h₁ : α < 1) (hk : κ ≠ 0) (v : ℝ) :
    transform (subtracted α) κ v =
      ↑(FrozenKernel.G α |κ| v - FrozenKernel.G α |κ| 0) := by
  have hi := subtracted_integrable h₀ h₁ v
  have he (r : ℝ) : subtracted α (-r) v = subtracted α r v := by
    simp only [subtracted_eq, plane, potential, neg_sq]
  rw [transform_cos hi he]
  congr 1
  have ht := intervalIntegral_tendsto_integral (cos_integrable hi |κ|)
    tendsto_neg_atTop_atBot tendsto_id
  apply tendsto_nhds_unique ht
  refine ((horizontal_limit h₀ h₁ hk v).sub (horizontal_limit h₀ h₁ hk 0)).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
  rw [← integral_sub (truncated_integrable h₀ h₁ hR v |κ|)
    (truncated_integrable h₀ h₁ hR 0 |κ|), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (neg_le_self hR)]
  simp only [subtracted_eq, sub_mul, id_eq]

open Compactness VerticalJet GraphIncrement AnalyticGraph

variable {ε L Q y : ℝ} {q : ℝ → ℂ} {μ : Measure ℝ} {m : ℕ}
    {f : ℝ → Jet (domain ε) m}

/-- The part of the linearized integral left after subtracting G(r,0). -/
def regular (α : ℝ) (q : ℝ → ℂ) (κ y : ℝ) (u : Jet (domain ε) m) : ℂ :=
  KernelExpansion.symbol α (coeff α) (fun _ => 1) (offset α) q (domain ε) κ y (profile u)

/-- The full Fourier coefficient (nl:symbol), evaluated only for κ≠0
in the infinite-cutoff operator. -/
def full (α : ℝ) (q : ℝ → ℂ) (κ y : ℝ) (u : Jet (domain ε) m) : ℂ :=
  -shear α (coeff α) (fun _ => 1) (offset α) q (domain ε) y * profile u y +
    ∫ t in domain ε, (FrozenKernel.G α |κ| (y-t) : ℂ) * q t * profile u t

/-- Only the C⁰ component of the data is used for the scalar integral. -/
def pairing (q : ℝ → ℂ) (u : Jet (domain ε) m) : ℂ :=
  ∫ t in domain ε, q t * profile u t

def correction (α : ℝ) (q : ℝ → ℂ) (κ : ℝ) (u : Jet (domain ε) m) : ℂ :=
  (FrozenKernel.G α |κ| 0 : ℂ) * pairing q u

theorem domain_compact (ε : ℝ) : IsCompact (domain ε) :=
  isCompact_iff_compactSpace.mpr inferInstance

theorem profile_on (u : Jet (domain ε) m) : ContinuousOn (profile u) (domain ε) := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert (coord (domain ε) m 0 u).continuous using 1
  funext t
  exact rep_of_mem _ t.2

theorem regular_add_correction (h₀ : 0 < α) (h₁ : α < 1) (hk : κ ≠ 0)
    (hq : Continuous q) (y : ℝ) (u : Jet (domain ε) m) :
    regular α q κ y u + correction α q κ u = full α q κ y u := by
  let V := fun t => (FrozenKernel.G α |κ| (y-t) : ℂ) * q t * profile u t
  let W := fun t => (FrozenKernel.G α |κ| 0 : ℂ) * (q t * profile u t)
  have hg := FrozenKernel.G_continuous h₀ h₁ (abs_nonneg κ)
  have hv : IntegrableOn V (domain ε) :=
    (((show Continuous (fun t => (FrozenKernel.G α |κ| (y-t) : ℂ) * q t) by fun_prop).continuousOn.mul
      (profile_on u))).integrableOn_compact (domain_compact ε)
  have hw : IntegrableOn W (domain ε) :=
    (continuousOn_const.mul (hq.continuousOn.mul (profile_on u))).integrableOn_compact
      (domain_compact ε)
  have he : (∫ t in domain ε, transform (subtracted α) κ (y-t) * q t * profile u t) =
      (∫ t in domain ε, V t) - ∫ t in domain ε, W t := by
    rw [← integral_sub hv hw]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only [V, W]
    rw [transform_subtracted h₀ h₁ hk, Complex.ofReal_sub]
    ring
  have he' : (∫ t in domain ε, W t) = correction α q κ u := by
    unfold W correction pairing
    rw [integral_const_mul]
  unfold regular KernelExpansion.symbol full
  rw [add_assoc, ← he', show G α (coeff α) (fun _ => 1) (offset α) = subtracted α from rfl,
    he, sub_add_cancel]

/-- Domain of the undifferentiated operator at d=∞. The zero coefficient
is specified independently because it may be an atom of the measure. -/
structure LowFrequency (μ : Measure ℝ) (α L : ℝ) (f : ℝ → Jet (domain ε) m) : Prop where
  zero : coord (domain ε) m 0 (f 0) = 0
  finite : IntegrableOn
    (fun k => |L*k| ^ (-(1-α)) * ‖coord (domain ε) m 0 (f k)‖) ({0}ᶜ : Set ℝ) μ

theorem pairing_bound (hqb : ∀ t, ‖q t‖ ≤ Q) (u : Jet (domain ε) m) :
    ‖pairing q u‖ ≤ Q * ‖coord (domain ε) m 0 u‖ * volume.real (domain ε) := by
  refine norm_setIntegral_le_of_norm_le_const (domain_compact ε).measure_lt_top ?_
  intro t ht
  rw [norm_mul, profile, rep_of_mem _ ht]
  exact mul_le_mul (hqb t) ((coord (domain ε) m 0 u).norm_coe_le_norm ⟨t,ht⟩)
    (norm_nonneg _) ((norm_nonneg _).trans (hqb t))

theorem pairing_measurable (hq : Continuous q) (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun k => pairing q (f k)) μ := by
  have hm : Measurable (Function.uncurry (fun k t => q t * profile (hf.mk f k) t)) :=
    (hq.measurable.comp measurable_snd).mul (profile_joint hf.stronglyMeasurable_mk)
  refine (hm.stronglyMeasurable.integral_prod_right
    (ν := volume.restrict (domain ε))).aestronglyMeasurable.congr ?_
  filter_upwards [hf.ae_eq_mk] with k hk
  exact congrArg (pairing q) hk.symm

theorem correction_measurable (h₁ : α < 1) (hL : 0 < L) (hq : Continuous q)
    (hf : AEStronglyMeasurable f μ) (x : ℝ) :
    AEStronglyMeasurable (fun k => phase (k*x) * correction α q (L*k) (f k))
      (μ.restrict ({0}ᶜ : Set ℝ)) := by
  have hm : Measurable (fun k : ℝ => (↑(FrozenKernel.g α * |L*k| ^ (α-1)) : ℂ)) := by
    fun_prop
  have hu : Measurable (fun k : ℝ => phase (k*x)) := by unfold phase; fun_prop
  refine (hu.aestronglyMeasurable.mul (hm.aestronglyMeasurable.mul
    (pairing_measurable hq hf.restrict))).congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_singleton (0:ℝ)).compl] with k hk
  have h : k ≠ 0 := hk
  rw [correction, FrozenKernel.G_zero h₁ (abs_pos.mpr (mul_ne_zero hL.ne' h))]
  rfl

theorem correction_integrable (h₁ : α < 1) (hL : 0 < L) (hq : Continuous q)
    (hqb : ∀ t, ‖q t‖ ≤ Q) (hf : AEStronglyMeasurable f μ) (hl : LowFrequency μ α L f)
    (x : ℝ) :
    IntegrableOn (fun k => phase (k*x) * correction α q (L*k) (f k)) ({0}ᶜ : Set ℝ) μ := by
  refine (hl.finite.integrable.const_mul (FrozenKernel.g α * Q * volume.real (domain ε))).mono'
    (correction_measurable h₁ hL hq hf x) ?_
  filter_upwards [ae_restrict_mem (measurableSet_singleton (0:ℝ)).compl] with k hk
  have h : k ≠ 0 := hk
  have hp := FrozenKernel.g_pos h₁
  rw [correction, norm_mul, norm_phase, one_mul, norm_mul, Complex.norm_real,
    FrozenKernel.G_zero h₁ (abs_pos.mpr (mul_ne_zero hL.ne' h)), Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (pairing_bound hqb _) (by positivity)).trans_eq ?_
  rw [show -(1-α) = α-1 by ring]
  ring

end Gsqg.KernelInfinity

module

public import Gsqg.KernelAssembly
public import Gsqg.TruncatedGeneral

@[expose] public section

/-!
# The domain of the regularized integral in §3

The definition in (nl:Dreg) has a larger domain than the Taylor expansion.
The physical integral requires only the C⁰ graph norm, with threshold 1/4.
No vertical derivative is used. The two parts of the infinite-cutoff
operator have separate integrability arguments.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Gsqg.KernelDomain
open CauchyKernel KernelExpansion KernelInfinity Compactness VerticalJet
open AnalyticGraph GraphIncrement StarProduct Multilinear

variable {α c d ε Q L x y r v : ℝ} {q : ℝ → ℂ} {ρ χ b : ℝ → ℝ}
    {μ : Measure ℝ} {m : ℕ} {f : ℝ → Jet (domain ε) m}

/-- The two powers in the horizontal majorant of (nl:Gammareg). -/
def decay (α r : ℝ) := min (|r| ^ (-α)) (|r| ^ (-α-2))

theorem subtracted_bound (h₀ : 0 < α) (h₁ : α < 1) (hr : r ≠ 0) (hv : |v| ≤ 3) :
    |subtracted α r v| ≤ 16 * coeff α * decay α r := by
  have hc : 0 ≤ coeff α := (HeatKernel.coefficient_pos h₀ h₁).le
  have hp := abs_pos.mpr hr
  have hbase : |subtracted α r v| ≤ coeff α * |r| ^ (-α) := by
    rw [subtracted_eq, plane, plane, abs_sub_comm, abs_of_nonneg
      (sub_nonneg.mpr (potential_mono h₀ hc hr (by simp : |(0:ℝ)| ≤ |v|)))]
    refine (sub_le_self _ (by unfold potential; positivity :
      0 ≤ potential α (coeff α) r v)).trans_eq ?_
    rw [potential, rpow_radius, radius, zero_pow (by norm_num : 2 ≠ 0), add_zero,
      Real.sqrt_sq_eq_abs]
  rw [decay, mul_min_of_nonneg _ _ (by positivity : 0 ≤ 16 * coeff α)]
  refine le_min (hbase.trans (by nlinarith [show 0 ≤ coeff α * |r| ^ (-α) by positivity])) ?_
  rcases le_total 4 |r| with h|h
  · rw [subtracted_eq]
    exact (difference_far h₀ h₁ hc h hv).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · refine hbase.trans ?_
    have he : |r| ^ (-α) = |r| ^ (-α-2) * |r|^2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hp]
      norm_num
    rw [he, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_left (show |r| ^ 2 ≤ 16 by nlinarith)
      (by positivity : 0 ≤ coeff α * |r| ^ (-α-2))).trans_eq ?_
    ring

/-- The signed primitive bound permits V of either sign. -/
theorem nl_Gammareg (h₀ : 0 < α) (h₁ : α < 1) (hr : r ≠ 0) (hv : |v| ≤ 3) :
    |KernelTaylor.primitive α (coeff α) r v - v * offset α r| ≤
      48 * coeff α * decay α r := by
  have hc := (HeatKernel.coefficient_pos h₀ h₁).le
  have he : KernelTaylor.primitive α (coeff α) r v - v * offset α r =
      ∫ t in (0:ℝ)..v, subtracted α r t := by
    simpa only [P, one_mul, subtracted, coeff] using P_eq h₀ h₁ hc (fun _ => 1) (offset α) r v
  rw [he, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := 16 * coeff α * decay α r) ?_).trans ?_
  · intro t ht
    rw [Real.norm_eq_abs]
    exact subtracted_bound h₀ h₁ hr (abs_le.mpr (uIcc_subset_Icc
      (by norm_num : (0:ℝ) ∈ Icc (-3:ℝ) 3) (abs_le.mp hv) (uIoc_subset_uIcc ht)))
  · rw [sub_zero]
    have hn := (abs_nonneg _).trans (subtracted_bound h₀ h₁ hr hv)
    exact (mul_le_mul_of_nonneg_left hv hn).trans_eq (by ring)

/-- The displacement in the original variables z=(r,t). -/
def shift (μ : Measure ℝ) (L x y : ℝ) (f : ℝ → Jet (domain ε) m) (z : ℝ × ℝ) :=
  (GraphIncrement.delta μ L f x z.1 y z.2).re

def height (μ : Measure ℝ) (L x y : ℝ) (f : ℝ → Jet (domain ε) m) (z : ℝ × ℝ) :=
  y-z.2 + shift μ L x y f z

theorem height_measurable (hf : Integrable f μ) (L x y : ℝ) :
    Measurable (height μ L x y f) := by
  have h := (measurable_delta hf L x y).comp
    (f := fun z : ℝ × ℝ => (z.1,y-z.2)) (by fun_prop)
  have hm : Measurable (shift μ L x y f) := by
    unfold shift
    simpa only [Function.comp_def, sub_sub_cancel] using h
  exact (measurable_const.sub measurable_snd).add hm

theorem height_bound (he : ε ≤ 1/10) (hf : IsGraph μ 0 0 L f)
    (hsmall : mass μ 0 0 L f ≤ ENNReal.ofReal (1/4)) (hy : y ∈ domain ε)
    {z : ℝ × ℝ} (ht : z.2 ∈ domain ε) (x : ℝ) :
    |height μ L x y f z| ≤ 3 := by
  unfold height shift
  simpa only [Complex.add_re, Complex.ofReal_re] using
    (Complex.abs_re_le_norm _).trans (nl_Dreg_height he hf hsmall hy ht x z.1)

def physical (μ : Measure ℝ) (B : ℝ → ℝ → ℝ) (q : ℝ → ℂ) (L x y : ℝ)
    (f : ℝ → Jet (domain ε) m) (z : ℝ × ℝ) : ℂ :=
  -q z.2 * ↑(B z.1 (height μ L x y f z))

theorem physical_measurable {B : ℝ → ℝ → ℝ} (hB : Measurable (Function.uncurry B))
    (hq : Continuous q) (hf : Integrable f μ) (L x y : ℝ) :
    Measurable (physical μ B q L x y f) :=
  (hq.measurable.comp measurable_snd).neg.mul (Complex.measurable_ofReal.comp
    (hB.comp (measurable_fst.prodMk (height_measurable hf L x y))))

theorem physical_integrable (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hC : Controlled α c χ b) (hq : Continuous q) (hqb : ∀ t, ‖q t‖ ≤ Q)
    (he : ε ≤ 1/10) (hf : IsGraph μ 0 0 L f)
    (hsmall : mass μ 0 0 L f ≤ ENNReal.ofReal (1/4))
    (hy : y ∈ domain ε) (x : ℝ) :
    Integrable (physical μ (P α c χ b) q L x y f) (slab (domain ε)) := by
  have hE := domain_compact ε
  have : IsFiniteMeasure (volume.restrict (domain ε)) :=
    isFiniteMeasure_restrict.mpr hE.measure_lt_top.ne
  have hi : Integrable (fun _ : ℝ => 3*Q) (volume.restrict (domain ε)) := integrable_const _
  obtain ⟨H,hI,hH⟩ := hC.envelope
  refine (hI.mul_prod hi).mono' (physical_measurable (hC.measurable_P h₀ h₁ hc) hq
    (hf.integrable le_rfl) L x y).aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hH,
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE.measurableSet)] with z hz ht
  have hv := height_bound he hf hsmall hy (z := z) ht x
  have hn := (abs_nonneg _).trans (hz _ hv)
  rw [physical, norm_mul, norm_neg, Complex.norm_real, P_eq h₀ h₁ hc]
  change _ ≤ H z.1 * (3*Q)
  rw [mul_comm ‖q z.2‖, ← mul_assoc]
  refine mul_le_mul ?_ (hqb _) (norm_nonneg _) (by positivity)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := H z.1) ?_).trans ?_
  · intro t hu
    rw [Real.norm_eq_abs]
    exact hz _ (abs_le.mpr (uIcc_subset_Icc
      (by norm_num : (0:ℝ) ∈ Icc (-3:ℝ) 3) (abs_le.mp hv) (uIoc_subset_uIcc hu)))
  · rw [sub_zero]
    exact mul_le_mul_of_nonneg_left hv hn

/-- The graph domain in the paragraph defining (nl:Dreg). -/
structure Data (μ : Measure ℝ) (α L y : ℝ) (q : ℝ → ℂ) (Q : ℝ)
    (f : ℝ → Jet (domain ε) m) : Prop where
  positive : 0 < α
  subcritical : α < 1
  scale : 0 < L
  support : ε ≤ 1/10
  point : y ∈ domain ε
  continuous : Continuous q
  bound : ∀ t, ‖q t‖ ≤ Q
  real : RealGraph μ f
  graph : IsGraph μ 0 0 L f
  small : mass μ 0 0 L f ≤ ENNReal.ofReal (1/4)

theorem data_of_signed {p : ℝ → ℝ} (hp : KernelProfile.Signed ε p)
    (h₀ : 0 < α) (h₁ : α < 1) (hL : 0 < L) (hy : y ∈ domain ε)
    (hr : RealGraph μ f) (hf : IsGraph μ 0 0 L f)
    (hsmall : mass μ 0 0 L f ≤ ENNReal.ofReal (1/4)) :
    ∃ Q, Data μ α L y (fun t => (p t : ℂ)) Q f := by
  have H := KernelSeries.of_signed hp h₀ h₁ (HeatKernel.coefficient_pos h₀ h₁).le hL.le
    (χ := fun _ => 1) measurable_const (by simp)
  exact ⟨_,h₀,h₁,hL,hp.small.2,hy,H.regular.continuous,H.profile_bound,hr,hf,hsmall⟩

def regular (μ : Measure ℝ) (α : ℝ) (q : ℝ → ℂ) (L x y : ℝ)
    (f : ℝ → Jet (domain ε) m) :=
  physical μ (KernelAssembly.regularPrimitive α) q L x y f

def infinite (μ : Measure ℝ) (α : ℝ) (q : ℝ → ℂ) (L x y : ℝ)
    (f : ℝ → Jet (domain ε) m) : ℂ :=
  (∫ z, regular μ α q L x y f z ∂slab (domain ε)) +
    ∫ k in {0}ᶜ, phase (k*x) * correction α q (L*k) (f k) ∂μ

/-- The larger domain and the Taylor domain use the identical operator. -/
theorem infinite_one (μ : Measure ℝ) (α : ℝ) (q : ℝ → ℂ) (L x y : ℝ)
    (f : ℝ → Jet (domain ε) 1) :
    infinite μ α q L x y f = KernelAssembly.infinite μ α q L x y f := rfl

variable (h : Data μ α L y q Q f)
include h

theorem Data.regular_integrable (x : ℝ) :
    Integrable (regular μ α q L x y f) (slab (domain ε)) :=
  physical_integrable h.positive h.subcritical (HeatKernel.coefficient_pos h.positive h.subcritical).le
    (infinite_controlled h.positive h.subcritical) h.continuous h.bound h.support
    h.graph h.small h.point x

theorem Data.infinite_integrable (hl : LowFrequency μ α L f) (x : ℝ) :
    Integrable (regular μ α q L x y f) (slab (domain ε)) ∧
      IntegrableOn (fun k => phase (k*x) * correction α q (L*k) (f k)) ({0}ᶜ : Set ℝ) μ :=
  ⟨h.regular_integrable x, correction_integrable h.subcritical h.scale h.continuous h.bound
    h.graph.measurable hl x⟩

/-- The differentiated data automatically belong to the low-frequency
domain, even without vertical differentiability. -/
theorem Data.low_dx (hf : IsGraph μ 1 0 L f) : LowFrequency μ α L (dX L f) := by
  have hd := (hf.dx h.scale.le).1
  let T := coord (domain ε) m 0
  have hm : Measurable (fun k : ℝ => |L*k| ^ (-(1-α))) := by fun_prop
  have hu := (T.continuous.comp_aestronglyMeasurable hd.measurable).norm
  refine ⟨by simp [dX], ?_⟩
  have hi := (hf.integrable le_rfl).norm.add (hd.integrable le_rfl).norm
  refine hi.integrableOn.mono' (hm.aestronglyMeasurable.mul hu.restrict) ?_
  filter_upwards [ae_restrict_mem (measurableSet_singleton (0:ℝ)).compl] with k hk
  have hp := abs_pos.mpr (mul_ne_zero h.scale.ne' (show k ≠ 0 from hk))
  rw [Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (norm_coord_le _ _ _ _) (by positivity)).trans ?_
  rw [Pi.add_apply, norm_dX h.scale.le,
    ← show |L*k| = L * |k| by rw [abs_mul, abs_of_pos h.scale],
    show -(1-α) = α-1 by ring, Real.rpow_sub_one hp.ne', ← mul_assoc, div_mul_cancel₀ _ hp.ne',
    ← one_add_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rcases le_total |L*k| 1 with h'|h'
  · exact (Real.rpow_le_one hp.le h' h.positive.le).trans (by linarith)
  · refine (Real.rpow_le_rpow_of_exponent_le h' h.subcritical.le).trans ?_
    rw [Real.rpow_one]
    linarith

theorem Data.height_deriv (hf : IsGraph μ 1 0 L f) {z : ℝ × ℝ}
    (ht : z.2 ∈ domain ε) (x s : ℝ) :
    HasDerivAt (fun u => height μ L (x+L*u) y f z)
      (shift μ L (x+L*s) y (dX L f) z) s := by
  have hd (w v : ℝ) (hv : v ∈ domain ε) :
      HasDerivAt (fun u => profile (synth μ f (w+L*u)) v)
        (profile (synth μ (dX L f) (w+L*s)) v) s := by
    let A := (coordCLM (domain ε) m 0 ⟨v,hv⟩).restrictScalars ℝ
    simp only [profile, rep_of_mem _ hv]
    exact A.hasFDerivAt.comp_hasDerivAt s (hf.synth_deriv le_rfl h.scale.le w s)
  have hu := (hd x y h.point).sub (hd (x-L*z.1) z.2 ht)
  have he : ∀ u, x-L*z.1+L*u = x+L*u-L*z.1 := fun u => by ring
  simp_rw [he] at hu
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hu).const_add (y-z.2)

def regularDx (μ : Measure ℝ) (α : ℝ) (q : ℝ → ℂ) (L x y : ℝ)
    (f : ℝ → Jet (domain ε) m) (z : ℝ × ℝ) :=
  physical μ (subtracted α) q L x y f z * (shift μ L x y (dX L f) z : ℂ)

def scalarDx (α : ℝ) (q : ℝ → ℂ) (L x : ℝ) (f : ℝ → Jet (domain ε) m) (k : ℝ) : ℂ :=
  phase (k*x) * ((↑(k*L) * Complex.I) * correction α q (L*k) (f k))

def operatorDx (μ : Measure ℝ) (α : ℝ) (q : ℝ → ℂ) (L x y : ℝ)
    (f : ℝ → Jet (domain ε) m) : ℂ :=
  (∫ z, regularDx μ α q L x y f z ∂slab (domain ε)) + ∫ k, scalarDx α q L x f k ∂μ

omit h in
theorem operatorDx_one (μ : Measure ℝ) (α : ℝ) (q : ℝ → ℂ) (L x y : ℝ)
    (f : ℝ → Jet (domain ε) 1) :
    operatorDx μ α q L x y f = KernelAssembly.operatorDx μ α q L x y f := rfl

theorem Data.regular_derivative (hf : IsGraph μ 1 0 L f) (x : ℝ) :
    Integrable (regularDx μ α q L x y f) (slab (domain ε)) ∧
      HasDerivAt (fun s => ∫ z, regular μ α q L (x+L*s) y f z ∂slab (domain ε))
        (∫ z, regularDx μ α q L x y f z ∂slab (domain ε)) 0 := by
  let F := fun s => regular μ α q L (x+L*s) y f
  let D := fun s => regularDx μ α q L (x+L*s) y f
  let M := 2 * (mass μ 0 0 L (dX L f)).toReal
  have hd := (hf.dx h.scale.le).1
  have hE := domain_compact ε
  have hC := infinite_controlled h.positive h.subcritical
  have : IsFiniteMeasure (volume.restrict (domain ε)) :=
    isFiniteMeasure_restrict.mpr hE.measure_lt_top.ne
  have hm : Integrable (fun _ : ℝ => Q*M) (volume.restrict (domain ε)) := integrable_const _
  obtain ⟨H, hi, hH⟩ := hC.envelope
  have haz : ∀ᵐ z ∂slab (domain ε), z.2 ∈ domain ε :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE.measurableSet)
  have hH' : ∀ᵐ z ∂slab (domain ε), ∀ v, |v| ≤ 3 → |subtracted α z.1 v| ≤ H z.1 :=
    Measure.quasiMeasurePreserving_fst.ae hH
  have hb : ∀ᵐ z ∂slab (domain ε), ∀ s ∈ (univ : Set ℝ), ‖D s z‖ ≤ H z.1 * (Q*M) := by
    filter_upwards [haz,hH'] with z hz hm'
    intro s _
    have hv := height_bound h.support h.graph h.small h.point (z := z) hz (x+L*s)
    have hu := (Complex.abs_re_le_norm _).trans
      (delta_uniform (x := x+L*s) (r := z.1) hd le_rfl h.point hz)
    unfold D regularDx physical
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_comm ‖q z.2‖, mul_assoc]
    exact mul_le_mul (hm' _ hv) (mul_le_mul (h.bound _) hu (abs_nonneg _)
      ((norm_nonneg _).trans (h.bound z.2))) (by positivity) ((abs_nonneg _).trans (hm' _ hv))
  have hdiff : ∀ᵐ z ∂slab (domain ε), ∀ s ∈ (univ : Set ℝ),
      HasDerivAt (fun u => F u z) (D s z) s := by
    have hz : ∀ᵐ z ∂slab (domain ε), z.1 ≠ 0 :=
      Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume (0:ℝ))
    filter_upwards [haz,hz] with z ht hne
    intro s _
    have hp := (P_derivative h.positive h.subcritical
      (HeatKernel.coefficient_pos h.positive h.subcritical).le (fun _ => 1)
      (offset α) hne (height μ L (x+L*s) y f z)).comp s (h.height_deriv hf ht x s)
    have he := hp.ofReal_comp.const_mul (-q z.2)
    rw [Complex.ofReal_mul, ← mul_assoc] at he
    exact he
  have hd0 : Measurable (D 0) := by
    have hb' := physical_measurable hC.measurable_G h.continuous (hf.integrable le_rfl) L (x+L*0) y
    have hs := (measurable_delta (hd.integrable le_rfl) L (x+L*0) y).comp
      (f := fun z : ℝ × ℝ => (z.1,y-z.2)) (by fun_prop)
    simp only [Function.comp_def, sub_sub_cancel] at hs
    exact hb'.mul (Complex.measurable_ofReal.comp hs)
  have he := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (x₀ := 0) (s := univ) univ_mem (Eventually.of_forall fun s => (h.regular_integrable _).1)
    (h.regular_integrable _) hd0.aestronglyMeasurable hb (hi.mul_prod hm) hdiff
  simpa only [F, D, mul_zero, add_zero] using he

omit h in
theorem correction_dx (α : ℝ) (q : ℝ → ℂ) (L k : ℝ) (f : ℝ → Jet (domain ε) m) :
    correction α q (L*k) (dX L f k) =
      (↑(k*L) * Complex.I) * correction α q (L*k) (f k) := by
  simp only [correction, pairing, dX, profile, map_smul, rep_smul, Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm (↑(k*L) * Complex.I), ← integral_const_mul (↑(k*L) * Complex.I)]
  exact congrArg (_ * ·) (integral_congr_ae (ae_of_all _ fun t => by ring))

theorem Data.scalar_integrable (hf : IsGraph μ 1 0 L f) (x : ℝ) :
    Integrable (scalarDx α q L x f) μ := by
  have h' := correction_integrable h.subcritical h.scale h.continuous h.bound
    (hf.dx h.scale.le).1.measurable (h.low_dx hf) x
  simp_rw [correction_dx] at h'
  exact (KernelAssembly.remove_zero (a := scalarDx α q L x f) h' (by simp [scalarDx])).1

/-- Existence of both integrals in the directly defined horizontal derivative
with no cancellation assumption on the input at frequency zero. -/
theorem Data.nl_Dreg_dx (hf : IsGraph μ 1 0 L f) (x : ℝ) :
    Integrable (regularDx μ α q L x y f) (slab (domain ε)) ∧
      Integrable (scalarDx α q L x f) μ :=
  ⟨(h.regular_derivative hf x).1, h.scalar_integrable hf x⟩

/-- On the common domain the definition using the multiplied symbol is
the actual scaled horizontal derivative. -/
theorem Data.nl_Dreg_agreement (hf : IsGraph μ 1 0 L f) (hl : LowFrequency μ α L f) (x : ℝ) :
    HasDerivAt (fun s => infinite μ α q L (x+L*s) y f) (operatorDx μ α q L x y f) 0 := by
  have hD := (h.regular_derivative hf x).2
  have hC : IntegrableOn (fun k => correction α q (L*k) (f k)) ({0}ᶜ : Set ℝ) μ := by
    simpa only [phase, mul_zero, Complex.ofReal_zero, Complex.exp_zero, one_mul] using
      (h.infinite_integrable hl 0).2
  have hC' : IntegrableOn (fun k => correction α q (L*k) (dX L f k)) ({0}ᶜ : Set ℝ) μ := by
    simpa only [phase, mul_zero, Complex.ofReal_zero, Complex.exp_zero, one_mul] using
      correction_integrable h.subcritical h.scale h.continuous h.bound
        (hf.dx h.scale.le).1.measurable (h.low_dx hf) 0
  have hd := KernelAssembly.phase_deriv hC hC' (fun k => correction_dx α q L k f) x
  have he := (KernelAssembly.remove_zero (a := scalarDx α q L x f)
    (h.scalar_integrable hf x).integrableOn (by simp [scalarDx])).2
  simp_rw [correction_dx] at hd
  rw [operatorDx, ← he]
  exact hD.add hd


omit h

section Finite

open TruncatedDrift (Window)

/-- The vertical pairing can be interchanged with synthesis by a
bounded linear map. -/
def pairingCLM (ε : ℝ) (m : ℕ) (hq : Continuous q) (hqb : ∀ t, ‖q t‖ ≤ Q) :
    Jet (domain ε) m →L[ℂ] ℂ := by
  let E := domain ε
  have hi (u : Jet (domain ε) m) :
      IntegrableOn (fun t => q t * profile u t) (domain ε) :=
    (hq.continuousOn.mul (profile_on u)).integrableOn_compact (domain_compact ε)
  let T : Jet (domain ε) m →ₗ[ℂ] ℂ := {
    toFun := pairing q
    map_add' := by
      intro u v
      unfold pairing
      rw [← integral_add (hi u) (hi v)]
      exact integral_congr_ae (ae_of_all _ fun t => by
        simp only [profile, map_add, rep_add, Pi.add_apply, mul_add])
    map_smul' := by
      intro a u
      simp only [pairing, profile, map_smul, rep_smul, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun t => by ring) }
  refine T.mkContinuous (Q * volume.real E) fun u => (pairing_bound hqb u).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_left (norm_coord_le _ _ _ _)
    (mul_nonneg ((norm_nonneg _).trans (hqb 0)) (by positivity))

theorem pairing_synthesis (hq : Continuous q) (hqb : ∀ t, ‖q t‖ ≤ Q)
    (hf : Integrable f μ) (x : ℝ) :
    pairing q (synth μ f x) = ∫ k, phase (k*x) * pairing q (f k) ∂μ := by
  let T := pairingCLM ε m hq hqb
  change T (synth μ f x) = _
  rw [← synth_map T hf]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  dsimp only
  rw [phase, mul_comm Complex.I, smul_eq_mul]
  rfl

/-- Fourier inversion of the one-dimensional scalar kernel on a general
σ-finite frequency measure. -/
theorem scalar_inversion [SigmaFinite μ] {K : ℝ → ℝ} {a : ℝ → ℂ}
    (hK : Integrable K) (ha : Integrable a μ) (L x : ℝ) :
    let U := fun r => (K r : ℂ) * ∫ k, phase (k*(x-L*r)) * a k ∂μ
    let V := fun k => phase (k*x) * (∫ r, phase (-(L*k*r)) * ↑(K r)) * a k
    Integrable U ∧ Integrable V μ ∧ (∫ r, U r) = ∫ k, V k ∂μ := by
  intro U V
  let M := fun r k => phase (k*(x-L*r)) * ((K r : ℂ) * a k)
  have hm : Measurable (fun z : ℝ × ℝ => phase (z.2*(x-L*z.1))) := by unfold phase; fun_prop
  have hi : Integrable (Function.uncurry M) (volume.prod μ) :=
    ((hK.ofReal (𝕜 := ℂ)).mul_prod ha).bdd_mul hm.aestronglyMeasurable
      (ae_of_all _ fun _ => (norm_phase _).le)
  have he (r : ℝ) : (∫ k, M r k ∂μ) = U r := by
    unfold U
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun k => by unfold M; ring)
  have he' (k : ℝ) : (∫ r, M r k) = V k := by
    unfold V
    rw [← integral_const_mul, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    dsimp only [M]
    rw [show k*(x-L*r) = k*x + -(L*k*r) by ring, phase_add]
    ring
  refine ⟨hi.integral_prod_left.congr (ae_of_all _ he),
    hi.integral_prod_right.congr (ae_of_all _ he'), ?_⟩
  simpa only [he, he'] using integral_integral_swap hi

def moment (ε : ℝ) (q : ℝ → ℂ) := ∫ t in domain ε, q t * (t:ℂ)

theorem zero_mean {p : ℝ → ℝ} (hp : KernelProfile.Signed ε p) :
    (∫ t in domain ε, (p t : ℂ)) = 0 := by
  rw [integral_complex_ofReal, show domain ε = ModeLeibniz.profile ε from union_comm _ _,
    hp.zero_mean, Complex.ofReal_zero]

include h in
/-- The constant and the profile pairing come from different parts
of the same vertical integral. -/
theorem Data.vertical_identity (hzero : (∫ t in domain ε, q t) = 0) (x r : ℝ) :
    (∫ t in domain ε, -q t * ↑(height μ L x y f (r,t))) =
      moment ε q + pairing q (synth μ f (x-L*r)) := by
  let u := synth μ f (x-L*r)
  let w := (y:ℂ) + profile (synth μ f x) y
  have ht : IntegrableOn (fun t => q t * (t:ℂ)) (domain ε) :=
    (h.continuous.mul Complex.continuous_ofReal).continuousOn.integrableOn_compact
      (domain_compact ε)
  have hu : IntegrableOn (fun t => q t * profile u t) (domain ε) :=
    (h.continuous.continuousOn.mul (profile_on u)).integrableOn_compact (domain_compact ε)
  have ht' : IntegrableOn (fun t => q t * (t:ℂ) + q t * profile u t) (domain ε) :=
    ht.integrable.add hu
  have hw : IntegrableOn (fun t => q t * w) (domain ε) :=
    (h.continuous.continuousOn.integrableOn_compact (domain_compact ε)).integrable.mul_const w
  have hv : (∫ t in domain ε, -q t * ↑(height μ L x y f (r,t))) =
      ∫ t in domain ε, q t * (t:ℂ) + q t * profile u t - q t * w := by
    refine setIntegral_congr_fun (domain_compact ε).measurableSet fun t ht' => ?_
    simp only [height, shift, Complex.ofReal_add, Complex.ofReal_sub,
      h.real.delta_real h.point ht']
    unfold GraphIncrement.delta u w
    ring
  rw [hv, integral_sub ht' hw, integral_add ht hu,
    integral_mul_const, hzero, zero_mul, sub_zero]
  rfl

open TruncatedGeneral (gamma finite_transform finite_int)

def finiteCorrection (ρ : ℝ → ℝ) (d α : ℝ) (q : ℝ → ℂ) (L x : ℝ)
    (f : ℝ → Jet (domain ε) m) (k : ℝ) : ℂ :=
  phase (k*x) * ↑(gamma ρ α d (L*k)) * pairing q (f k)

include h

theorem Data.scalar_inversion [SigmaFinite μ] (hρ : Window ρ) (hen : ∀ r, ρ (-r) = ρ r)
    (hd : 0 < d) (x : ℝ) :
    let K := fun r => cutoff ρ d α (coeff α) r 0
    let U := fun r => (K r : ℂ) * pairing q (synth μ f (x-L*r))
    Integrable U ∧ Integrable (finiteCorrection ρ d α q L x f) μ ∧
      (∫ r, U r) = ∫ k, finiteCorrection ρ d α q L x f k ∂μ := by
  intro K U
  have hK : Integrable K := finite_int hρ h.positive h.subcritical hd 0
  have ha : Integrable (fun k => pairing q (f k)) μ :=
    (pairingCLM ε m h.continuous h.bound).integrable_comp (h.graph.integrable le_rfl)
  have h' := KernelDomain.scalar_inversion hK ha L x
  have he (r : ℝ) := pairing_synthesis h.continuous h.bound (h.graph.integrable le_rfl) (x-L*r)
  have he' (k : ℝ) : (∫ r, phase (-(L*k*r)) * (K r : ℂ)) = ↑(gamma ρ α d (L*k)) :=
    finite_transform hρ hen h.positive h.subcritical hd (L*k) 0
  simp_rw [← he, he'] at h'
  exact h'

def finiteRegular (μ : Measure ℝ) (ρ : ℝ → ℝ) (d α : ℝ) (q : ℝ → ℂ) (L x y : ℝ)
    (f : ℝ → Jet (domain ε) m) (z : ℝ × ℝ) : ℂ :=
  (ρ (z.1/d) : ℂ) * regular μ α q L x y f z

def finiteOriginal (μ : Measure ℝ) (ρ : ℝ → ℝ) (d α : ℝ) (q : ℝ → ℂ) (L x y : ℝ)
    (f : ℝ → Jet (domain ε) m) :=
  physical μ (KernelAssembly.finitePrimitive ρ d α (coeff α)) q L x y f

theorem Data.regular_finite_integrable (hρ : Window ρ) (d x : ℝ) :
    Integrable (finiteRegular μ ρ d α q L x y f) (slab (domain ε)) := by
  have hm : Measurable (fun z : ℝ × ℝ => (ρ (z.1/d) : ℂ)) :=
    Complex.measurable_ofReal.comp (hρ.measurable.comp (by fun_prop))
  exact (h.regular_integrable x).bdd_mul (c := 1) hm.aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hρ.bound _)

theorem Data.original_integrable (hρ : Window ρ) (hd : 8 ≤ d) (x : ℝ) :
    Integrable (finiteOriginal μ ρ d α q L x y f) (slab (domain ε)) := by
  have hc := (HeatKernel.coefficient_pos h.positive h.subcritical).le
  have hC := finite_controlled h.positive h.subcritical hc hρ.measurable hρ.bound hρ.support hd
  refine (physical_integrable h.positive h.subcritical hc hC h.continuous h.bound h.support
    h.graph h.small h.point x).congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem (domain_compact ε).measurableSet)] with z hz
  have hv := height_bound h.support h.graph h.small h.point (z := z) hz x
  simp only [finiteOriginal, physical, KernelAssembly.finitePrimitive, coeff,
    P_finite h.positive h.subcritical hc hρ.plateau hd z.1 hv]

/-- The scalar, the regularized integral, and the Fourier correction in
(nl:Dreg), with all three integrals proved absolutely convergent. -/
theorem Data.nl_Dreg [SigmaFinite μ] (hρ : Window ρ) (hen : ∀ r, ρ (-r) = ρ r)
    (hd : 8 ≤ d) (hzero : (∫ t in domain ε, q t) = 0) (x : ℝ) :
    let F := finiteOriginal μ ρ d α q L x y f
    let R := finiteRegular μ ρ d α q L x y f
    let C := finiteCorrection ρ d α q L x f
    Integrable F (slab (domain ε)) ∧ Integrable R (slab (domain ε)) ∧ Integrable C μ ∧
      (∫ z, F z ∂slab (domain ε)) = moment ε q * ↑(gamma ρ α d 0) +
        (∫ z, R z ∂slab (domain ε)) + ∫ k, C k ∂μ := by
  intro F R C
  have hpos : 0 < d := by linarith
  have hi := h.original_integrable hρ hd x
  have hr := h.regular_finite_integrable hρ d x
  obtain ⟨hu,hc,he⟩ := h.scalar_inversion hρ hen hpos x
  refine ⟨hi,hr,hc,?_⟩
  let K := fun r => cutoff ρ d α (coeff α) r 0
  have hK : Integrable K := finite_int hρ h.positive h.subcritical hpos 0
  have hk : (∫ r, (K r : ℂ)) = ↑(gamma ρ α d 0) := by
    rw [integral_complex_ofReal]
    simp only [TruncatedGeneral.gamma, TruncatedGeneral.finite, zero_mul, Real.cos_zero, one_mul]
    rfl
  have H (r : ℝ) : (∫ t in domain ε, (F-R) (r,t)) =
      (K r : ℂ) * moment ε q + (K r : ℂ) * pairing q (synth μ f (x-L*r)) := by
    rw [← mul_add, ← h.vertical_identity hzero, ← integral_const_mul]
    refine setIntegral_congr_fun (domain_compact ε).measurableSet fun t ht => ?_
    have hv := height_bound h.support h.graph h.small h.point (z := (r,t)) ht x
    have hp : KernelAssembly.finitePrimitive ρ d α (coeff α) r (height μ L x y f (r,t)) =
        ρ (r/d) * KernelTaylor.primitive α (coeff α) r (height μ L x y f (r,t)) :=
      (cutoff_primitive r h.positive h.subcritical
        (HeatKernel.coefficient_pos h.positive h.subcritical).le hρ.plateau hd
        (hv.trans (by norm_num : (3:ℝ) ≤ 4))).2
    simp only [F, R, Pi.sub_apply, finiteOriginal, physical, finiteRegular, regular,
      KernelAssembly.regularPrimitive, P, hp, K,
      cutoff_eq α (coeff α) r hρ.plateau hd (by norm_num : |(0:ℝ)| ≤ 4), offset, plane,
      Complex.ofReal_mul, Complex.ofReal_sub, one_mul]
    ring
  have ht : (∫ z, F z ∂slab (domain ε)) - (∫ z, R z ∂slab (domain ε)) =
      ↑(gamma ρ α d 0) * moment ε q + ∫ k, C k ∂μ := by
    refine (integral_sub' hi hr).symm.trans ((integral_prod _ (hi.sub hr)).trans ?_)
    change (∫ r : ℝ, ∫ t in domain ε, (F-R) (r,t)) = _
    simp_rw [H]
    have hu' : Integrable (fun r => (K r : ℂ) * pairing q (synth μ f (x-L*r))) := hu
    have ha : Integrable (fun r => (K r : ℂ) * moment ε q) :=
      (hK.ofReal (𝕜 := ℂ)).mul_const _
    rw [integral_add ha hu', integral_mul_const, hk]
    exact congrArg (_ + ·) he
  rw [sub_eq_iff_eq_add.mp ht]
  ring

end Finite


section Limit

open TruncatedGeneral (gamma finite_transform finite_int)
open TruncatedDrift (Window)
open scoped ContDiff

theorem gamma_limit (h₀ : 0 < α) (h₁ : α < 1) (hρ : Window ρ)
    (hsm : ContDiff ℝ ∞ ρ) (hen : ∀ r, ρ (-r) = ρ r) {κ : ℝ} (hk : κ ≠ 0) :
    Tendsto (fun d => gamma ρ α d κ) atTop (𝓝 (FrozenKernel.G α |κ| 0)) := by
  obtain ⟨C,_,hC⟩ := TruncatedGeneral.gdiff hρ hsm hen h₀ h₁ 1
  have ht : Tendsto (fun d => (1+|κ| * d)^1) atTop atTop := by
    simp only [pow_one]
    exact tendsto_atTop_mono (fun d => le_add_of_nonneg_left zero_le_one)
      (tendsto_id.const_mul_atTop (abs_pos.mpr hk))
  have hz := ht.inv_tendsto_atTop.const_mul (C * |κ|^(α-1))
  rw [mul_zero] at hz
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun d => norm_nonneg _) ?_ hz)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd
  rw [Real.norm_eq_abs]
  exact hC _ _ hd hk

theorem gamma_bound (h₀ : 0 < α) (h₁ : α < 1) (hρ : Window ρ)
    (hsm : ContDiff ℝ ∞ ρ) (hen : ∀ r, ρ (-r) = ρ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ d κ : ℝ, 0 < d → κ ≠ 0 →
      |gamma ρ α d κ| ≤ C * |κ| ^ (-(1-α)) := by
  obtain ⟨C,hp,hC⟩ := TruncatedGeneral.gdiff hρ hsm hen h₀ h₁ 0
  refine ⟨C + FrozenKernel.g α, add_pos hp (FrozenKernel.g_pos h₁), ?_⟩
  intro d κ hd hk
  have hb := hC d κ hd hk
  simp only [pow_zero, inv_one, mul_one] at hb
  have he := (abs_le.mp hb).2
  have hs := (abs_le.mp hb).1
  rw [FrozenKernel.G_zero h₁ (abs_pos.mpr hk)] at he hs
  have hnn : 0 ≤ FrozenKernel.g α * |κ| ^ (α-1) :=
    mul_nonneg (FrozenKernel.g_pos h₁).le (by positivity)
  rw [show -(1-α) = α-1 by ring, add_mul, abs_le]
  constructor <;> linarith

variable (h : Data μ α L y q Q f)
include h

theorem Data.regular_limit (hρ : Window ρ) (x : ℝ) :
    Tendsto (fun d => ∫ z, finiteRegular μ ρ d α q L x y f z ∂slab (domain ε)) atTop
      (𝓝 (∫ z, regular μ α q L x y f z ∂slab (domain ε))) := by
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun d => (h.regular_finite_integrable hρ d x).1) ?_
    (h.regular_integrable x).norm ?_
  · exact Eventually.of_forall fun d => ae_of_all _ fun z => by
      rw [finiteRegular, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hρ.bound _)
  · refine ae_of_all _ fun z => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (2*|z.1|+1)] with d hd
    have hd' : 0 < d := by linarith [abs_nonneg z.1]
    have hb : |z.1/d| ≤ 1/2 := by
      rw [abs_div, abs_of_pos hd', div_le_iff₀ hd']
      linarith
    rw [finiteRegular, hρ.plateau _ hb, Complex.ofReal_one, one_mul]

theorem Data.correction_limit [SigmaFinite μ] (hρ : Window ρ)
    (hsm : ContDiff ℝ ∞ ρ) (hen : ∀ r, ρ (-r) = ρ r)
    (hl : LowFrequency μ α L f) (x : ℝ) :
    Tendsto (fun d => ∫ k, finiteCorrection ρ d α q L x f k ∂μ) atTop
      (𝓝 (∫ k in {0}ᶜ, phase (k*x) * correction α q (L*k) (f k) ∂μ)) := by
  have hz : ∀ d, ∀ k ∉ ({0}ᶜ : Set ℝ), finiteCorrection ρ d α q L x f k = 0 := by
    intro d k hk
    simp only [show k = 0 by simpa using hk, finiteCorrection, pairing, profile, hl.zero,
      rep_zero, Pi.zero_apply, mul_zero, integral_zero]
  simp_rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := μ) (hz _)]
  obtain ⟨C,hp,hC⟩ := gamma_bound h.positive h.subcritical hρ hsm hen
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    (hl.finite.integrable.const_mul (C*Q*volume.real (domain ε))) ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd
    exact (h.scalar_inversion hρ hen hd x).2.1.1.restrict
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd
    filter_upwards [ae_restrict_mem (measurableSet_singleton (0:ℝ)).compl] with k hk
    have hk' := mul_ne_zero h.scale.ne' (show k ≠ 0 from hk)
    rw [finiteCorrection, norm_mul, norm_mul, norm_phase, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    exact (mul_le_mul (hC d (L*k) hd hk') (pairing_bound h.bound _)
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  · filter_upwards [ae_restrict_mem (measurableSet_singleton (0:ℝ)).compl] with k hk
    have ht := gamma_limit h.positive h.subcritical hρ hsm hen
      (mul_ne_zero h.scale.ne' (show k ≠ 0 from hk))
    have hu := (Complex.continuous_ofReal.continuousAt.tendsto.comp ht).const_mul (phase (k*x))
    simpa only [finiteCorrection, correction, Function.comp_def, mul_assoc] using
      hu.mul_const (pairing q (f k))

theorem Data.nl_Dreg_limit [SigmaFinite μ] (hρ : Window ρ)
    (hsm : ContDiff ℝ ∞ ρ) (hen : ∀ r, ρ (-r) = ρ r)
    (hzero : (∫ t in domain ε, q t) = 0) (hl : LowFrequency μ α L f) (x : ℝ) :
    Tendsto (fun d => (∫ z, finiteOriginal μ ρ d α q L x y f z ∂slab (domain ε)) -
      moment ε q * ↑(gamma ρ α d 0)) atTop (𝓝 (infinite μ α q L x y f)) := by
  refine ((h.regular_limit hρ x).add (h.correction_limit hρ hsm hen hl x)).congr' ?_
  filter_upwards [eventually_ge_atTop (8:ℝ)] with d hd
  rw [(h.nl_Dreg hρ hen hd hzero x).2.2.2]
  abel

end Limit

section Divergence

open TruncatedGeneral (gamma finite_int)
open TruncatedDrift (Window)

theorem gamma_one_pos (h₀ : 0 < α) (h₁ : α < 1) (hρ : Window ρ) :
    0 < gamma ρ α 1 0 := by
  have hc := HeatKernel.coefficient_pos h₀ h₁
  have hn : 0 ≤ (fun r : ℝ => cutoff ρ 1 α (HeatKernel.coefficient α) r 0) := by
    intro r
    change 0 ≤ cutoff ρ 1 α (HeatKernel.coefficient α) r 0
    rw [TruncatedGeneral.cutoff_zero hρ]
    exact mul_nonneg (hρ.range _).1 (by positivity)
  simp only [TruncatedGeneral.gamma, TruncatedGeneral.finite, zero_mul, Real.cos_zero, one_mul]
  rw [integral_pos_iff_support_of_nonneg hn (finite_int hρ h₀ h₁ zero_lt_one 0)]
  refine lt_of_lt_of_le (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr
    (by norm_num : (0:ℝ) < 1/2))) (measure_mono ?_)
  intro r hr
  change cutoff ρ 1 α (HeatKernel.coefficient α) r 0 ≠ 0
  rw [TruncatedGeneral.cutoff_zero hρ, div_one,
    abs_of_pos hr.1, hρ.plateau r (by rw [abs_of_pos hr.1]; exact hr.2.le), one_mul]
  exact (mul_pos hc (Real.rpow_pos_of_pos hr.1 _)).ne'

theorem gamma_diverges (h₀ : 0 < α) (h₁ : α < 1) (hρ : Window ρ) :
    Tendsto (fun d => gamma ρ α d 0) atTop atTop := by
  refine ((tendsto_rpow_atTop (sub_pos.mpr h₁)).atTop_mul_const
    (gamma_one_pos h₀ h₁ hρ)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd
  rw [TruncatedGeneral.gamma_scale hρ hd α 0, zero_mul]

/-- The first moment cannot cancel the divergent scalar because both
components have the same sign after multiplication by the height. -/
theorem moment_pos {p : ℝ → ℝ} (hp : KernelProfile.Signed ε p) :
    0 < (moment ε (fun t => (p t : ℂ))).re := by
  have hp' := hp.regular.continuous
  have hc : Continuous (fun t : ℝ => p t * t) := hp'.mul continuous_id
  have hm : (1-ε) ≤ ∫ t in ModeLeibniz.plus ε, p t * t := by
    have ht : IntegrableOn (fun t => p t * (1-ε)) (ModeLeibniz.plus ε) :=
      (hp'.mul continuous_const).integrableOn_Icc
    have he := setIntegral_mono_on ht hc.integrableOn_Icc measurableSet_Icc
      (fun t ht' => mul_le_mul_of_nonneg_left ht'.1 (hp.nonnegative t ht'))
    rw [integral_mul_const, hp.mass, one_mul] at he
    exact he
  rw [moment, show domain ε = ModeLeibniz.profile ε from union_comm _ _]
  simp_rw [← Complex.ofReal_mul]
  rw [integral_complex_ofReal, Complex.ofReal_re, hp.split hc]
  simp only [hp.odd, neg_mul_neg]
  linarith [hp.small.2]

theorem constant_diverges {p : ℝ → ℝ} (hp : KernelProfile.Signed ε p)
    (h₀ : 0 < α) (h₁ : α < 1) (hρ : Window ρ) :
    Tendsto (fun d => (moment ε (fun t => (p t : ℂ)) * ↑(gamma ρ α d 0)).re)
      atTop atTop := by
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    using (gamma_diverges h₀ h₁ hρ).const_mul_atTop (moment_pos hp)


open scoped ContDiff

/-- The full regularization statement on the C⁰ domain. For a signed
profile the unrenormalized integral actually diverges to positive
infinity in its real part. The low-frequency condition applies only
to passage to the limit and the comparison with differentiation. -/
theorem regularization [SigmaFinite μ] {p : ℝ → ℝ} (hp : KernelProfile.Signed ε p)
    (h₀ : 0 < α) (h₁ : α < 1) (hL : 0 < L) (hy : y ∈ domain ε)
    (hρ : Window ρ) (hsm : ContDiff ℝ ∞ ρ) (hen : ∀ r, ρ (-r) = ρ r)
    (hr : RealGraph μ f) (hf : IsGraph μ 0 0 L f)
    (hsmall : mass μ 0 0 L f ≤ ENNReal.ofReal (1/4)) (x : ℝ) :
    let q := fun t => (p t : ℂ)
    let F := fun d => finiteOriginal μ ρ d α q L x y f
    let R := fun d => finiteRegular μ ρ d α q L x y f
    let C := fun d => finiteCorrection ρ d α q L x f
    let A := fun d => moment ε q * ↑(gamma ρ α d 0)
    (∀ d, 8 ≤ d →
      Integrable (F d) (slab (domain ε)) ∧ Integrable (R d) (slab (domain ε)) ∧
      Integrable (C d) μ ∧
      (∫ z, F d z ∂slab (domain ε)) = A d + (∫ z, R d z ∂slab (domain ε)) +
        ∫ k, C d k ∂μ) ∧
    (IsGraph μ 1 0 L f →
      Integrable (regularDx μ α q L x y f) (slab (domain ε)) ∧
      Integrable (scalarDx α q L x f) μ) ∧
    (LowFrequency μ α L f →
      Integrable (regular μ α q L x y f) (slab (domain ε)) ∧
      IntegrableOn (fun k => phase (k*x) * correction α q (L*k) (f k)) ({0}ᶜ : Set ℝ) μ ∧
      Tendsto (fun d => (∫ z, F d z ∂slab (domain ε)) - A d) atTop
        (𝓝 (infinite μ α q L x y f)) ∧
      Tendsto (fun d => (∫ z, F d z ∂slab (domain ε)).re) atTop atTop ∧
      (IsGraph μ 1 0 L f → HasDerivAt (fun s => infinite μ α q L (x+L*s) y f)
        (operatorDx μ α q L x y f) 0)) := by
  intro q F R C A
  obtain ⟨Q,H⟩ := data_of_signed hp h₀ h₁ hL hy hr hf hsmall
  refine ⟨fun _ hd => H.nl_Dreg hρ hen hd (zero_mean hp) x,
    fun hg => H.nl_Dreg_dx hg x, fun hl => ?_⟩
  have ht := H.nl_Dreg_limit hρ hsm hen (zero_mean hp) hl x
  obtain ⟨hi,hc⟩ := H.infinite_integrable hl x
  refine ⟨hi,hc,ht,?_,fun hg => H.nl_Dreg_agreement hg hl x⟩
  have hl' := Complex.continuous_re.continuousAt.tendsto.comp ht
  refine (hl'.add_atTop (constant_diverges hp h₀ h₁ hρ)).congr' ?_
  filter_upwards with d
  simp only [Function.comp_apply, Complex.sub_re, sub_add_cancel, F, q]

end Divergence

end Gsqg.KernelDomain

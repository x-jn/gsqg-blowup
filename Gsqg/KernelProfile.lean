module

public import Gsqg.GraphFront
public import Gsqg.KernelFrequency
public import Gsqg.ModeLeibniz
public import Mathlib.Analysis.Calculus.Taylor

@[expose] public section

/-!
# The signed weight and its first derivative

Section 3.1 (`nl:pprime`) and the specializations of `nl:L2`.
A general smooth signed profile need not have a smooth unsigned square
root. We work instead with the smooth absolute value and a second-order
Taylor bound. The data of Section 2 give a profile of this class.
-/

noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology ContDiff
open Gsqg.ModeLeibniz (plus minus profile)
open Gsqg.ModeContinuity Gsqg.KernelFubini Gsqg.KernelFrequency
open Gsqg.VerticalJet (Jet component)

namespace Gsqg.KernelProfile

section Taylor

variable {f : ℝ → ℝ} {C : ℝ}

/-- Taylor upper bound with the exact factor 1/2 in either direction. -/
theorem upper (hf : ContDiff ℝ 2 f) (hb : ∀ x, iteratedDeriv 2 f x ≤ C) (x y : ℝ) :
    f y ≤ f x + (y-x) * deriv f x + C * (y-x)^2 / 2 := by
  by_cases he : x = y
  · subst y; simp
  obtain ⟨z,_,hz⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1)
    he (by simpa [one_add_one_eq_two] using hf.contDiffOn (s := uIcc x y))
  have hd := (hf.differentiable (by norm_num) x).derivWithin
    (uniqueDiffOn_uIcc he x left_mem_uIcc)
  norm_num [taylorWithinEval_succ,hd,Nat.factorial,smul_eq_mul] at hz
  linarith [mul_le_mul_of_nonneg_right (hb z) (sq_nonneg (y-x))]

/-- The optimized derivative estimate in the proof of (nl:pprime). -/
theorem derivative_sq (hf : ContDiff ℝ 2 f) (hf₀ : ∀ x, 0 ≤ f x)
    (hC : 0 < C) (hb : ∀ x, iteratedDeriv 2 f x ≤ C) (x : ℝ) :
    (deriv f x)^2 ≤ 2 * C * f x := by
  have h := (hf₀ _).trans (upper hf hb x (x - deriv f x / C))
  rw [sub_right_comm, sub_self, zero_sub] at h
  field_simp at h
  nlinarith

end Taylor

/-- The hypotheses on p at the start of §3. Both signs are included
in the support, but only the positive branch is normalized. -/
structure Signed (ε : ℝ) (p : ℝ → ℝ) : Prop where
  small : 0 < ε ∧ ε ≤ 1/10
  regular : ContDiff ℝ ∞ p
  odd : ∀ y, p (-y) = -p y
  supported : ∀ y ∉ profile ε, p y = 0
  nonnegative : ∀ y ∈ plus ε, 0 ≤ p y
  mass : (∫ y in plus ε, p y) = 1

theorem both_eq (F : Weighted.Front) : Weighted.both F = profile F.ε := by
  rw [GraphFront.both_eq, profile, plus, minus, union_comm, neg_add, neg_sub]
  congr 2; ring

namespace Signed
variable {ε : ℝ} {p : ℝ → ℝ} (h : Signed ε p)

theorem front (F : Weighted.Front) (he : F.ε ≤ 1/10) : Signed F.ε (Weighted.p F) := by
  have hs := both_eq F
  have hp (y : ℝ) (hy : y ∈ plus F.ε) : Weighted.p F y = F.φ y ^ 2 := by
    rw [Weighted.p,Real.sign_of_pos ((Weighted.left_pos F).trans_le hy.1),one_mul]
  refine ⟨⟨F.small.1,he⟩,Complex.reCLM.contDiff.comp (GraphFront.smooth_signed F),
    Weighted.p_odd F,?_,fun y hy => (hp y hy).symm ▸ sq_nonneg _,?_⟩
  · intro y hy
    rw [← hs] at hy
    simp [Weighted.p,GraphFront.phi_out F hy]
  · exact (setIntegral_congr_fun measurableSet_Icc hp).trans F.mass

include h

omit h in
theorem reflect (y : ℝ) : y ∈ minus ε ↔ -y ∈ plus ε := by
  simp only [plus,minus,mem_Icc]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

theorem nonnegative_on_pos {y : ℝ} (hy : 0 < y) : 0 ≤ p y := by
  by_cases ht : y ∈ plus ε
  · exact h.nonnegative y ht
  rw [h.supported y]
  rintro (he | he)
  · exact ht he
  · have ha : y ≤ -1+ε := he.2
    linarith [h.small.2]

theorem sign_sq (y : ℝ) : p y = Real.sign y * (Real.sqrt |p y|)^2 := by
  rw [Real.sq_sqrt (abs_nonneg _)]
  rcases lt_trichotomy y 0 with hy|hy|hy
  · have ha := h.nonnegative_on_pos (neg_pos.mpr hy)
    rw [h.odd] at ha
    rw [Real.sign_of_neg hy, abs_of_nonpos (by linarith)]
    ring
  · subst y
    have hz := h.odd 0
    rw [neg_zero] at hz
    simp only [Real.sign_zero,zero_mul]
    linarith
  · rw [Real.sign_of_pos hy, abs_of_nonneg (h.nonnegative_on_pos hy),one_mul]

theorem abs_local (y : ℝ) : ∃ b : ℝ, |b| = 1 ∧
    (fun x => |p x|) =ᶠ[𝓝 y] fun x => b * p x := by
  rcases lt_trichotomy y 0 with hy|hy|hy
  · refine ⟨-1,by norm_num,?_⟩
    filter_upwards [Iio_mem_nhds hy] with x hx
    have ha := h.nonnegative_on_pos (neg_pos.mpr hx)
    rw [h.odd] at ha
    rw [abs_of_nonpos (by linarith),neg_one_mul]
  · subst y
    refine ⟨1,by norm_num,?_⟩
    filter_upwards [Ioo_mem_nhds (show -(1/2:ℝ) < 0 by norm_num)
      (show (0:ℝ) < 1/2 by norm_num)] with x hx
    rw [h.supported x,abs_zero,mul_zero]
    rintro (he|he)
    · have ha : 1-ε ≤ x := he.1
      linarith [hx.2,h.small.2]
    · have ha : x ≤ -1+ε := he.2
      linarith [hx.1,h.small.2]
  · refine ⟨1,by norm_num,?_⟩
    filter_upwards [Ioi_mem_nhds hy] with x hx
    rw [abs_of_nonneg (h.nonnegative_on_pos hx),one_mul]

theorem abs_smooth : ContDiff ℝ ∞ (fun x => |p x|) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨b,_,hb⟩ := h.abs_local x
  exact ((contDiff_const.mul h.regular).contDiffAt).congr_of_eventuallyEq hb

theorem abs_deriv (y : ℝ) : |deriv (fun x => |p x|) y| = |deriv p y| := by
  obtain ⟨b,hb,he⟩ := h.abs_local y
  rw [he.deriv_eq,deriv_const_mul _ (h.regular.differentiable (by simp) y),abs_mul,hb,one_mul]

/-- All derivatives, including order zero, vanish at the boundary. -/
theorem flat (n : ℕ) (x : ℝ) (hx : x ∈ frontier (profile ε)) :
    iteratedDeriv n p x = 0 := by
  have hc := h.regular.continuous_iteratedDeriv n (by simp)
  have he : EqOn (iteratedDeriv n p) (fun _ => (0:ℝ)) (profile ε)ᶜ := by
    intro y hy
    have hh : p =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(ModeLeibniz.compact ε).isClosed.isOpen_compl.mem_nhds hy] with z hz
      exact h.supported z hz
    rw [hh.iteratedDeriv_eq]
    simp
  rw [frontier_eq_closure_inter_closure] at hx
  exact he.closure hc continuous_const hx.2

/-- Reflection splits the integral over the two closed branches. -/
theorem split {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ y in profile ε, f y) = (∫ y in plus ε, f y) + (∫ y in plus ε, f (-y)) := by
  have hd : Disjoint (plus ε) (minus ε) := by
    apply disjoint_left.mpr
    intro x hx hx'
    have a : 1-ε ≤ x := hx.1
    have b : x ≤ -1+ε := hx'.2
    linarith [h.small.2]
  rw [profile,setIntegral_union hd measurableSet_Icc hf.integrableOn_Icc hf.integrableOn_Icc]
  congr 1
  rw [show minus ε = Neg.neg ⁻¹' plus ε by ext1 y; exact reflect y]
  conv => lhs; rw [← Measure.map_neg_eq_self (volume : Measure ℝ),
    measurableEmbedding_neg.restrict_map]
  rw [measurableEmbedding_neg.integral_map]
  congr 2
  ext1 y
  simp

theorem zero_mean : (∫ y in profile ε, p y) = 0 := by
  rw [h.split h.regular.continuous]
  simp_rw [h.odd]
  rw [integral_neg,add_neg_cancel]

theorem normalization : (∫ y in profile ε, (Real.sqrt |p y|)^2) = 2 := by
  simp_rw [Real.sq_sqrt (abs_nonneg _)]
  rw [h.split h.regular.continuous.abs]
  simp_rw [h.odd,abs_neg]
  have ha : (∫ y in plus ε, |p y|) = 1 :=
    (setIntegral_congr_fun measurableSet_Icc
      (fun y hy => abs_of_nonneg (h.nonnegative y hy))).trans h.mass
  rw [ha,one_add_one_eq_two]

omit h in
theorem global_bound {f : ℝ → ℝ} (hc : Continuous f) (hs : ∀ x ∉ profile ε, f x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, |f x| ≤ C := by
  obtain ⟨C,hC⟩ := (ModeLeibniz.compact ε).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 1 C,zero_lt_one.trans_le (le_max_left _ _),fun x => ?_⟩
  by_cases hx : x ∈ profile ε
  · rw [← Real.norm_eq_abs]
    exact (hC _ hx).trans (le_max_right _ _)
  · rw [hs _ hx,abs_zero]
    exact zero_le_one.trans (le_max_left _ _)

theorem second_bound : ∃ C : ℝ, 0 < C ∧ ∀ x, iteratedDeriv 2 (fun y => |p y|) x ≤ C := by
  obtain ⟨C,hC,hb⟩ := global_bound (ε := ε)
    (h.abs_smooth.continuous_iteratedDeriv 2 (by simp)) (by
      intro y hy
      have hh : (fun x => |p x|) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [(ModeLeibniz.compact ε).isClosed.isOpen_compl.mem_nhds hy] with z hz
        rw [h.supported z hz,abs_zero]
      rw [hh.iteratedDeriv_eq]
      simp)
  exact ⟨C,hC,fun x => (le_abs_self _).trans (hb x)⟩

/-- Both pointwise inequalities (nl:pprime), with one profile-dependent
constant and no lower bound on the slope of the profile. -/
theorem pprime : ∃ B : ℝ, 0 ≤ B ∧ ∀ y,
    |p y| ≤ B * Real.sqrt |p y| ∧ |deriv p y| ≤ B * Real.sqrt |p y| := by
  obtain ⟨C,hC,hb⟩ := h.second_bound
  obtain ⟨D,hD,hd⟩ := global_bound h.regular.continuous h.supported
  refine ⟨max (Real.sqrt D) (Real.sqrt (2*C)),by positivity,fun y => ⟨?_,?_⟩⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
    rw [← Real.sqrt_mul hD.le]
    exact Real.le_sqrt_of_sq_le (by nlinarith [mul_le_mul_of_nonneg_right (hd y) (abs_nonneg (p y))])
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.le_sqrt_of_sq_le
    rw [← h.abs_deriv,sq_abs]
    exact derivative_sq (h.abs_smooth.of_le (by simp)) (fun _ => abs_nonneg _) hC hb y

/-- δ = 0 and δ = 1 denote p and p′ as complex multipliers. -/
def multiplier (p : ℝ → ℝ) (δ : ℕ) := iteratedDeriv δ (fun t => (p t : ℂ))

theorem regular_multiplier (δ : ℕ) : Continuous (multiplier p δ) :=
  (Complex.ofRealCLM.contDiff.comp h.regular).continuous_iteratedDeriv δ (by simp)

theorem supported_multiplier (δ : ℕ) :
    ∀ y ∉ profile ε, multiplier p δ y = 0 :=
  fun _ hy => ModeLeibniz.weight_vanishes
    ((Complex.ofRealCLM.contDiff.comp h.regular).of_le (by simp : (δ : WithTop ℕ∞) ≤ ∞))
    (fun y ht => by simp [h.supported y ht]) le_rfl (fun ht => hy (interior_subset ht))

theorem first (y : ℝ) : multiplier p 1 y = (↑(deriv p y) : ℂ) := by
  rw [multiplier,iteratedDeriv_one]
  exact (h.regular.differentiable (by simp) y).hasDerivAt.ofReal_comp.deriv

/-- This bound depends only on p, before any scale, cutoff, mode count
or derivative order is chosen. -/
def constant (h : Signed ε p) : ℝ := h.pprime.choose

theorem multiplier_bound {δ : ℕ} (hd : δ ≤ 1) (y : ℝ) :
    ‖multiplier p δ y‖ ≤ h.constant * Real.sqrt |p y| := by
  have hm := h.pprime.choose_spec.2 y
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with rfl|rfl
  · rw [multiplier,iteratedDeriv_zero,Complex.norm_real,Real.norm_eq_abs]
    exact hm.1
  · rw [h.first,Complex.norm_real,Real.norm_eq_abs]
    exact hm.2

variable {E : Set ℝ} [CompactSpace E]

def rootNorm (E : Set ℝ) [CompactSpace E] (h : Signed ε p) :=
  ‖(⟨fun y => Real.sqrt |p y|, h.regular.continuous.abs.sqrt.comp continuous_subtypeVal⟩ : C(E,ℝ))‖

def supNorm (E : Set ℝ) [CompactSpace E] (h : Signed ε p) (δ : ℕ) :=
  ‖(⟨fun y => multiplier p δ y, (h.regular_multiplier δ).comp continuous_subtypeVal⟩ : C(E,ℂ))‖

theorem sup_le (hE : E = profile ε) (δ : ℕ) (t : ℝ) :
    ‖multiplier p δ t‖ ≤ h.supNorm E δ := by
  by_cases ht : t ∈ E
  · exact ContinuousMap.norm_coe_le_norm (⟨fun y => multiplier p δ y,
      (h.regular_multiplier δ).comp continuous_subtypeVal⟩ : C(E,ℂ)) ⟨t,ht⟩
  · rw [h.supported_multiplier δ _ (hE ▸ ht),norm_zero]
    exact norm_nonneg _

theorem profile_weight (hE : E = profile ε) {δ : ℕ} (hd : δ ≤ 1) :
    ProfileWeight (fun y => Real.sqrt |p y|) (multiplier p δ) E (h.rootNorm E) h.constant :=
  sqrt_weight h.regular.continuous (fun y hy => h.supported y (hE ▸ hy))
    h.pprime.choose_spec.1 (h.multiplier_bound hd)

variable {n : ℕ} {s : Finset (Fin n)} {m : Fin n → ℕ}
    (A : ∀ i, ℝ → Jet E (m i)) (d : Fin n → ℕ)
    {l α c : ℝ} {μ : Measure ℝ} [SigmaFinite μ] {χ : ℝ → ℝ}

/-- The two frequency estimates following (3.20) for the precise class
of §3. The second line is specialized to its prescribed weight. The
same functions of p control all dimensions, all frequencies and both
multipliers. -/
theorem frequencies (hE : E = profile ε) (hd : ∀ i ∈ s, d i < m i) (hl : 0 ≤ l)
    (hμ : Push.FrequencyMeasure μ) (hn : s.card + 2 = Fintype.card (Fin n))
    (hA : ∀ i, StronglyMeasurable (A i))
    (hf : ∀ i ∉ s, Integrable (fun k => ‖component E (m i) (d i) (A i k)‖) μ)
    (hw : ∀ i ∈ s, Integrable (fun k => (1+l*|k|) *
      (‖component E (m i) (d i) (A i k)‖ + ‖component E (m i) (d i+1) (A i k)‖)) μ)
    (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hχ : Measurable χ) (hχb : ∀ r, |χ r| ≤ 1) {δ : ℕ} (hδ : δ ≤ 1) :
    ∃ G, Estimates A d μ s l α c (h.supNorm E δ) χ (multiplier p δ) G ∧
      ∀ i ∉ s, ∀ᵐ k ∂μ, ENNReal.ofReal (weighted (fun y => Real.sqrt |p y|) (G k)) ≤
        ENNReal.ofReal (c * 8^n * h.constant * h.rootNorm E *
          ∫ z, Multilinear.majorant α z ∂Multilinear.strip) *
        Push.star μ (fun j t => ENNReal.ofReal
          (energyWeight A d s l (fun y => Real.sqrt |p y|) i j t)) k := by
  let geom : Geometry E (plus ε) (minus ε) :=
    geometry_intervals h.small.1 h.small.2 rfl rfl hE
  have : Nonempty E := by
    refine ⟨⟨1,?_⟩⟩
    rw [hE]
    exact Or.inl ⟨by linarith [h.small.1],by linarith [h.small.1]⟩
  obtain ⟨G,hG⟩ := frequency_estimates A d geom hd hl hμ hn hA hf hw h₀ h₁ hc hχ hχb
    (h.regular_multiplier δ) (h.sup_le hE δ) (fun y hy => h.supported_multiplier δ y (hE ▸ hy))
  exact ⟨G,hG,fun _ hi => hG.energy (h.profile_weight hE hδ) hi⟩

end Signed

section Front
open scoped Gsqg.GraphFront

variable (F : Weighted.Front)

theorem phi_nonneg (y : ℝ) : 0 ≤ F.φ y := by
  have he : F.φ y = F.φ |y| := by
    rcases le_total 0 y with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,F.even]
  by_cases hy : |y| ∈ Icc (1-F.ε) (1+F.ε)
  · rw [he]
    rcases hy.1.eq_or_lt with h₁|h₁
    · rw [← h₁,Weighted.endpoint_left]
    rcases hy.2.eq_or_lt with h₂|h₂
    · rw [h₂,Weighted.endpoint_right]
    exact (F.pos _ ⟨h₁,h₂⟩).le
  · rw [F.vanishes _ hy]

/-- The unsigned weight in §§3–4 equals the actual profile of §2. -/
theorem front_root : (fun y => Real.sqrt |Weighted.p F y|) = F.φ := by
  funext y
  have hz : |Weighted.p F y| = (F.φ y)^2 := by
    rcases lt_trichotomy y 0 with hy|hy|hy
    · rw [Weighted.p,Real.sign_of_neg hy,neg_one_mul,abs_neg,abs_of_nonneg (sq_nonneg _)]
    · subst y
      have h0 := F.vanishes 0 (fun ht => by
        have := ht.1
        rw [abs_zero] at this
        exact (Weighted.left_pos F).not_ge this)
      simp [Weighted.p,h0]
    · rw [Weighted.p,Real.sign_of_pos hy,one_mul,abs_of_nonneg (sq_nonneg _)]
  rw [hz,Real.sqrt_sq (phi_nonneg F y)]

/-- Identify the norm of the actual graph in §4 with τ of its
zeroth-order Fourier amplitude in §3, using the same weight. -/
theorem front_energy {m : ℕ} (u : Jet (Weighted.both F) m) :
    weighted (fun y => Real.sqrt |Weighted.p F y|)
      (component (Weighted.both F) m 0 u) =
    GraphBounds.weightedNorm (GraphFront.phi F) u := by
  rw [front_root, weighted,GraphBounds.weightedNorm,
    VerticalJet.component_eq _ _ (Nat.zero_le _)]
  congr 1
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (by
    intro y hy; simp [GraphFront.phi_out F hy])]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  dsimp only
  rw [ext_eq_rep,norm_mul,GraphFront.phi,Complex.norm_real,Real.norm_of_nonneg (phi_nonneg F y)]
  rfl

end Front

end Gsqg.KernelProfile

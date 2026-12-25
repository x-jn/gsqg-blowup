module

public import Gsqg.CompositionFirst
public import Gsqg.CompositionHigh
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

/-!
# Differentiated exterior fields in the first-order composition bounds

The last two estimates in Proposition 3.14(d), nl:N4. For every i we
compose the actual ith derivative of the exterior potential. We use
Cauchy estimates on the discs around points of E, with no bound on
the derivatives of the field at the outer boundary of its domain.
The mixed first-order norm uses two scale factors. For the horizontal
derivative alone we work on C(E) and recover just one scale factor.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Gsqg.CompositionCauchy

namespace Gsqg.CompositionShift

open AnalyticGraph GraphFrequency StarProduct VerticalJet
open CompositionFirst (size nonneg part graph_part Small)
open CompositionHigh (shifted)
open ModeLeibniz (profile)

set_option maxHeartbeats 650000
set_option maxRecDepth 6000

variable {δ ρ L : ℝ} {μ : Measure ℝ}

def cost (i : ℕ) := (i.factorial:ℝ) * (40/3)^i

def jetCost (i : ℕ) := cost i + cost (i+1)

theorem cost_nonneg (i : ℕ) : 0 ≤ cost i := by unfold cost; positivity

theorem jetCost_nonneg (i : ℕ) : 0 ≤ jetCost i :=
  add_nonneg (cost_nonneg i) (cost_nonneg _)

/-- One binomial estimate absorbs both the offset and the degree. -/
theorem coefficient (i q : ℕ) :
    ((i+q).factorial:ℝ) / q.factorial * (20/3)^(i+q) ≤ cost i * (40/3)^q := by
  have he : ((i+q).factorial:ℝ) / q.factorial =
      ((q+i).choose i:ℝ) * i.factorial := by
    rw [div_eq_iff (by positivity)]
    have hn : (i+q).factorial = (q+i).choose i * i.factorial * q.factorial := by
      rw [Nat.add_comm i q,Nat.mul_right_comm]
      exact (Nat.add_choose_mul_factorial_mul_factorial q i).symm
    exact_mod_cast hn
  rw [he]
  have hc : ((q+i).choose i : ℝ) ≤ 2^(i+q) := by
    rw [Nat.add_comm i q]
    exact_mod_cast Nat.choose_le_two_pow (q+i) i
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc
    (by positivity : (0:ℝ) ≤ i.factorial)) (by positivity)).trans_eq ?_
  rw [cost,show (40/3:ℝ) = 2*(20/3) by norm_num,pow_add,pow_add,mul_pow,mul_pow]
  ring

variable (P : CompositionCauchy.Field) (he : δ ≤ 1/10)

theorem shifted_bound (i q : ℕ) (k : ℝ) :
    ‖shifted P he i q k‖ ≤ cost i * (40/3)^q * P.ψ k := by
  rw [shifted,Pi.smul_apply,norm_smul,norm_div,Complex.norm_natCast,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (P.coeff_bound he _ k) (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (coefficient i q) (P.ψ_nonneg k)

def jet (i q : ℕ) : ℝ → Jet (profile δ) 1 :=
  (((i+q).factorial:ℂ) / q.factorial) • CompositionFirst.coeff P he (i+q)

theorem part_zero (i q : ℕ) : part 0 (jet P he i q) = shifted P he i q := by
  funext k
  rw [part,jet,Pi.smul_apply,map_smul]
  rfl

theorem part_one (i q : ℕ) : part 1 (jet P he i q) = shifted P he (i+1) q := by
  funext k
  rw [part,jet,Pi.smul_apply,map_smul]
  change _ • ((((i+q:ℕ):ℂ)+1) • P.coeff he (i+q+1) k) = _
  rw [smul_smul,shifted,Pi.smul_apply,show i+1+q = i+q+1 by omega,Nat.factorial_succ]
  push_cast
  congr 1
  ring

theorem jet_norm (i q : ℕ) (k : ℝ) :
    ‖jet P he i q k‖ ≤ jetCost i * (40/3)^q * P.ψ k := by
  rw [norm_eq_sum,Fin.sum_univ_two]
  change ‖part 0 (jet P he i q) k‖ + ‖part 1 (jet P he i q) k‖ ≤ _
  rw [part_zero,part_one,jetCost,add_mul,add_mul]
  exact add_le_add (shifted_bound P he i q k) (shifted_bound P he (i+1) q k)

theorem jet_graph (hp : IsGraph μ 1 ρ L P.ψ) (i q : ℕ) :
    IsGraph μ 1 ρ L (jet P he i q) ∧
      size μ ρ L (jet P he i q) ≤ jetCost i * size μ ρ L P.ψ * (40/3)^q := by
  have hm : StronglyMeasurable (jet P he i q) :=
    (CompositionFirst.measurable_coeff P he (i+q)).const_smul _
  have h : ∀ᵐ k ∂μ, ‖jet P he i q k‖ ≤ jetCost i * (40/3)^q * ‖P.ψ k‖ := by
    filter_upwards with k
    rw [Real.norm_of_nonneg (P.ψ_nonneg k)]
    exact jet_norm P he i q k
  have := jetCost_nonneg i
  have hb := mass_map_le (a := 1) (ρ := ρ) (L := L) (by positivity) h
  have hf : ENNReal.ofReal (jetCost i * (40/3)^q) * mass μ 1 ρ L P.ψ < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hp.finite
  refine ⟨⟨hm.aestronglyMeasurable,hb.trans_lt hf⟩,?_⟩
  have h' := ENNReal.toReal_mono hf.ne hb
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at h'
  exact h'.trans_eq (by unfold size; ring)

abbrev Values (δ : ℝ) := ℝ → C(profile δ,ℂ)

def represents (μ : Measure ℝ) (i : ℕ) (z f : Values δ) : Prop :=
  ∀ x (y : profile δ), synth μ f x y =
    iteratedDeriv i (P.value μ x) ((y:ℂ) + synth μ z x y)

theorem identifies {z f : Values δ} (hρ : 0 ≤ ρ) (hp : IsGraph μ 1 ρ L P.ψ)
    (hz : IsGraph μ 1 ρ L z) (hs : mass μ 0 ρ L z ≤ ENNReal.ofReal (1/32))
    (i : ℕ) (hf : ∀ x, HasSum (fun q => synth μ (shifted P he i q) x *
      synth μ z x ^ q) (synth μ f x)) : represents P μ i z f := by
  have hi := hp.integrable hρ
  have ha (q : ℕ) : Integrable (shifted P he i q) μ :=
    (P.coeff_integrable hi he (i+q)).smul _
  have he' : Wiener.bracket μ ρ (fun k => ‖z k‖ₑ) ≤ 1/32 := by
    simpa only [mass_bracket hz.measurable,pow_zero,mul_one,
      ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 32),ENNReal.ofReal_one,
      ENNReal.ofReal_ofNat] using hs
  intro x y
  have h := CompositionSeries.eval_sum ha hf x y
  simp_rw [CompositionHigh.shifted_integral P] at h
  exact h.unique (P.taylor_jet hi he x y (CompositionSeries.small_graph hρ he' x y) i)

variable [SigmaFinite μ]

include he in
/-- The mixed (1,1) bound for Ψᵢ composed with a graph, with smallness
only of its (0,0) norm. -/
theorem mixed (hm : StripMeasure μ) (hρ : 0 ≤ ρ) (hL : 0 ≤ L)
    (hp : mass μ 1 ρ L P.ψ < ⊤) {z : ℝ → Jet (profile δ) 1}
    (hz : IsGraph μ 1 ρ L z) (sz : Small μ ρ L z) (i : ℕ) :
    ∃ f : ℝ → Jet (profile δ) 1, IsGraph μ 1 ρ L f ∧
      represents P μ i (part 0 z) (part 0 f) ∧
      size μ ρ L f ≤ (84 * 256^2 * jetCost i) * size μ ρ L P.ψ * (1 + size μ ρ L z)^2 := by
  have hP : IsGraph μ 1 ρ L P.ψ := ⟨P.ψ_measurable.aestronglyMeasurable,hp⟩
  have hh := jet_graph P he hP i
  have hp' := nonneg μ ρ L P.ψ
  have hi := jetCost_nonneg i
  obtain ⟨f,_,hf,_,ef,_,bf,_⟩ := CompositionFirst.paired hm hρ hL hz hz sz sz
    (mul_nonneg hi hp') (fun q => (hh q).1) (fun q => (hh q).2)
  simp_rw [part_zero] at ef
  refine ⟨f,hf,identifies P he hρ hP (graph_part hz 0) sz i ef,bf.trans ?_⟩
  have hz' := nonneg μ ρ L z
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1+size μ ρ L z+size μ ρ L z)
    (show 1+size μ ρ L z+size μ ρ L z ≤ 2*(1+size μ ρ L z) by linarith) 2
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)

section Horizontal

variable {z f : Values δ} {K : ℝ}

theorem power (hm : StripMeasure μ) (hρ : 0 ≤ ρ) (hL : 0 ≤ L)
    (hf : IsGraph μ 1 ρ L f) (hz : IsGraph μ 1 ρ L z) (q : ℕ) :
    ∃ g : Values δ, IsGraph μ 1 ρ L g ∧
      (∀ x, synth μ g x = synth μ f x * synth μ z x ^ q) ∧
      size μ ρ L g ≤ size μ ρ L f * size μ ρ L z ^ q := by
  induction q with
  | zero => exact ⟨f,hf,by simp,by simp⟩
  | succ q ih =>
    obtain ⟨u,hu,eu,bu⟩ := ih
    obtain ⟨v,hv,ev,bv⟩ := CompositionFirst.cmul hm hρ hL hu hz
    refine ⟨v,hv,fun x => ?_,bv.trans ?_⟩
    · rw [ev,eu,pow_succ,mul_assoc]
    rw [pow_succ,← mul_assoc]
    exact mul_le_mul_of_nonneg_right bu (nonneg ..)

theorem series (hm : StripMeasure μ) (hρ : 0 ≤ ρ) (hL : 0 ≤ L)
    (hz : IsGraph μ 1 ρ L z) (sz : size μ ρ L z ≤ 1/28)
    {A : ℕ → Values δ} (hK : 0 ≤ K)
    (ha : ∀ q, IsGraph μ 1 ρ L (A q)) (ba : ∀ q, size μ ρ L (A q) ≤ K*(40/3)^q) :
    ∃ g : Values δ, IsGraph μ 1 ρ L g ∧
      (∀ x, HasSum (fun q => synth μ (A q) x * synth μ z x ^ q) (synth μ g x)) ∧
      size μ ρ L g ≤ 2*K := by
  choose F hF eF bF using fun q => power hm hρ hL (ha q) hz q
  have h (q : ℕ) : size μ ρ L (F q) ≤ K * (1/2)^q := by
    refine (bF q).trans ?_
    refine (mul_le_mul (ba q) (pow_le_pow_left₀ (nonneg ..) sz q)
      (pow_nonneg (nonneg ..) _) (by positivity)).trans ?_
    rw [mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) q) hK
  have hs : HasSum (fun q : ℕ => K * (1/2:ℝ)^q) (2*K) := by
    convert (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1:ℝ)/2 < 1)).mul_left K using 1
    ring
  have ht : (∑' q, mass μ 1 ρ L (F q)) ≤ ENNReal.ofReal (2*K) := by
    rw [← hs.tsum_eq,ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs.summable]
    refine tsum_le_tsum fun q => ?_
    exact (ENNReal.ofReal_toReal (hF q).finite.ne).symm.le.trans (ENNReal.ofReal_le_ofReal (h q))
  have hw : Wiener.Absolute μ (Wiener.joint 1 ρ L) F :=
    ⟨fun q => (hF q).measurable,ht.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨_,KernelSeries.sum_graph hw hρ,fun x => ?_,?_⟩
  · simpa only [eF] using KernelSeries.synth_hasSum hw hρ x
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((hw.bound (Wiener.measurable_joint ..)).trans ht)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

omit [SigmaFinite μ] in
theorem scaled_coeff (hp : IsGraph μ 1 ρ L P.ψ) (i q : ℕ) :
    IsGraph μ 1 ρ L (shifted P he i q) ∧
      size μ ρ L (shifted P he i q) ≤ jetCost i * size μ ρ L P.ψ * (40/3)^q := by
  obtain ⟨hg,hb⟩ := jet_graph P he hp i q
  rw [← part_zero]
  refine ⟨graph_part hg 0,le_trans ?_ hb⟩
  rw [CompositionFirst.size_parts hg]
  exact le_add_of_nonneg_right (nonneg ..)

include he in
/-- A single horizontal rescaling suffices even for a graph without
any vertical derivative. The analytic radius ρ is unchanged. -/
theorem horizontal (hm : StripMeasure μ) (hρ : 0 ≤ ρ) (hL : 0 ≤ L)
    (hp : mass μ 1 ρ L P.ψ < ⊤) (hz : IsGraph μ 1 ρ L z)
    (sz : mass μ 0 ρ L z ≤ ENNReal.ofReal (1/32)) (i : ℕ) :
    ∃ f : Values δ, IsGraph μ 1 ρ L f ∧ represents P μ i z f ∧
      size μ ρ L f ≤ (512 * jetCost i) * size μ ρ L P.ψ * (1 + size μ ρ L z) := by
  have hP : IsGraph μ 1 ρ L P.ψ := ⟨P.ψ_measurable.aestronglyMeasurable,hp⟩
  have nz := nonneg μ ρ L z
  let R := 256 * (1+size μ ρ L z)
  have hR : 1 ≤ R := by unfold R; linarith
  have hRp := zero_lt_one.trans_le hR
  have hr := inv_pos.mpr hRp
  have hr' := inv_le_one_of_one_le₀ hR
  have hu := (CompositionFirst.shrink hz hL hr.le hr').1
  have hs : size μ ρ (R⁻¹*L) z ≤ 1/28 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top sz
    rw [ENNReal.toReal_ofReal (by norm_num)] at h
    have h' : R⁻¹ * size μ ρ L z ≤ 1/256 :=
      (inv_mul_le_iff₀ hRp).mpr (by unfold R; linarith)
    exact (CompositionFirst.split_weight hz hr.le).trans ((add_le_add h h').trans (by norm_num))
  have ha (q : ℕ) := CompositionFirst.shrink (scaled_coeff P he hP i q).1 hL hr.le hr'
  obtain ⟨f,hf,ef,bf⟩ := series hm hρ (mul_nonneg hr.le hL) hu hs
    (mul_nonneg (jetCost_nonneg i) (nonneg μ ρ L P.ψ)) (fun q => (ha q).1)
    (fun q => (ha q).2.trans (scaled_coeff P he hP i q).2)
  have hc := TameNorm.compare_mass (μ := μ) (ρ := ρ) hL (mul_nonneg hr.le hL)
    hR (by rw [mul_inv_cancel_left₀ hRp.ne']) f
  have hF : IsGraph μ 1 ρ L f := ⟨hf.measurable,hc.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.finite)⟩
  refine ⟨f,hF,identifies P he hρ hP hz sz i ef,?_⟩
  exact ((inv_mul_le_iff₀ hRp).mp
    ((CompositionFirst.rescale hF hL hr hr').trans bf)).trans_eq (by unfold R; ring)

omit [SigmaFinite μ] in
theorem derivative (hρ : 0 ≤ ρ) (hL : 0 ≤ L) (hf : IsGraph μ 1 ρ L f)
    {i : ℕ} (heq : represents P μ i z f) (x : ℝ) (y : profile δ) :
    HasDerivAt (fun t : ℝ => iteratedDeriv i (P.value μ (x+L*t))
      ((y:ℂ) + synth μ z (x+L*t) y)) (synth μ (dX L f) x y) 0 := by
  let A := (ContinuousMap.evalCLM ℂ y : C(profile δ,ℂ) →L[ℂ] ℂ).restrictScalars ℝ
  have h : HasDerivAt (fun s => synth μ f (x+L*s) y)
      (synth μ (dX L f) (x+L*0) y) 0 :=
    A.hasFDerivAt.comp_hasDerivAt 0 (hf.synth_deriv hρ hL x 0)
  simpa only [mul_zero,add_zero,heq _ _] using h

include he in
/-- The pure horizontal derivative bound of Proposition 3.14(d), with
the Fourier multiplier identified as the derivative on x + L t. -/
theorem horizontal_derivative (hm : StripMeasure μ) (hρ : 0 ≤ ρ) (hL : 0 ≤ L)
    (hp : mass μ 1 ρ L P.ψ < ⊤) (hz : IsGraph μ 1 ρ L z)
    (sz : mass μ 0 ρ L z ≤ ENNReal.ofReal (1/32)) (i : ℕ) :
    ∃ f : Values δ, IsGraph μ 1 ρ L f ∧ represents P μ i z f ∧
      IsGraph μ 0 ρ L (dX L f) ∧
      (∀ x (y : profile δ), HasDerivAt (fun t : ℝ => iteratedDeriv i (P.value μ (x+L*t))
        ((y:ℂ) + synth μ z (x+L*t) y)) (synth μ (dX L f) x y) 0) ∧
      (mass μ 0 ρ L (dX L f)).toReal ≤
        (512 * jetCost i) * size μ ρ L P.ψ * (1 + size μ ρ L z) := by
  obtain ⟨g,hg,eg,bg⟩ := horizontal P he hm hρ hL hp hz sz i
  exact ⟨g,hg,eg,(hg.dx hL).1,derivative P hρ hL hg eg,
    (ENNReal.toReal_mono hg.finite.ne (hg.dx hL).2).trans bg⟩

end Horizontal


include he in
/-- Both estimates hold for the same Fourier density, including each
atom of the mixed measure. The horizontal estimate only sees part 0
of the input jet. The constant multiplying ε₁ depends on i alone. -/
theorem nl_N4d_shifted (hm : StripMeasure μ) (hρ : 0 ≤ ρ) (hL : 0 ≤ L)
    (hp : mass μ 1 ρ L P.ψ < ⊤) {z : ℝ → Jet (profile δ) 1}
    (hz : IsGraph μ 1 ρ L z) (sz : Small μ ρ L z) (i : ℕ) :
    ∃ f : ℝ → Jet (profile δ) 1, IsGraph μ 1 ρ L f ∧
      represents P μ i (part 0 z) (part 0 f) ∧
      size μ ρ L f ≤ (84 * 256^2 * jetCost i) * size μ ρ L P.ψ * (1 + size μ ρ L z)^2 ∧
      IsGraph μ 0 ρ L (dX L (part 0 f)) ∧
      (∀ x (y : profile δ), HasDerivAt (fun t : ℝ => iteratedDeriv i (P.value μ (x+L*t))
        ((y:ℂ) + synth μ (part 0 z) (x+L*t) y)) (synth μ (dX L (part 0 f)) x y) 0) ∧
      (mass μ 0 ρ L (dX L (part 0 f))).toReal ≤
        (512 * jetCost i) * size μ ρ L P.ψ * (1 + size μ ρ L (part 0 z)) := by
  obtain ⟨f,hf,ef,bf⟩ := mixed P he hm hρ hL hp hz sz i
  obtain ⟨g,hg,eg,bg⟩ := horizontal P he hm hρ hL hp (graph_part hz 0) sz i
  have hu := graph_part hf 0
  have heq : part 0 f =ᵐ[μ] g := by
    apply hm.injective (hu.integrable hρ) (hg.integrable hρ)
    exact funext fun x => ContinuousMap.ext fun y => (ef x y).trans (eg x y).symm
  have hm' : mass μ 1 ρ L (part 0 f) = mass μ 1 ρ L g := by
    unfold mass
    apply lintegral_congr_ae
    filter_upwards [heq] with k hk
    rw [hk]
  refine ⟨f,hf,ef,bf,(hu.dx hL).1,derivative P hρ hL hu ef,?_⟩
  exact (ENNReal.toReal_mono hu.finite.ne (hu.dx hL).2).trans
    ((congrArg ENNReal.toReal hm').trans_le bg)

end Gsqg.CompositionShift

module

public import Gsqg.GraphTame
public import Gsqg.KernelExpansion
public import Gsqg.KernelProfile
public import Gsqg.WienerConvergence

@[expose] public section

/-!
# Normal convergence of the actual diagonal series in Proposition 3.9

The index j denotes degree j + 2. The product kernels of Lemma 3.8 are
integrated before summation. The convergence is in the full graph norm
including both first derivatives and their mixed derivative.
-/

noncomputable section
open MeasureTheory Filter Set Function
open scoped Topology ENNReal
open Gsqg.AnalyticGraph Gsqg.StarProduct Gsqg.VerticalJet
open Gsqg.GraphFrequency Gsqg.ModeIntegral
open Gsqg.Wiener (Absolute joint analytic horizontal bracket)

namespace Gsqg.KernelSeries

variable {μ : Measure ℝ} {ρ L : ℝ}
    {X : Type*} [NormedAddCommGroup X] {f : ℝ → X} {F : ℕ → ℝ → X}

/-- The integrand of the (1,m) norm before the analytic weight. -/
def density (L : ℝ) (f : ℝ → X) (k : ℝ) : ℝ≥0∞ :=
  ‖f k‖ₑ * (1 + horizontal L k)

theorem measurable_density (hf : StronglyMeasurable f) (L : ℝ) :
    Measurable (density L f) :=
  hf.eNorm.mul (measurable_const.add (Wiener.measurable_horizontal _))

theorem bracket_density (hf : AEStronglyMeasurable f μ) :
    bracket μ ρ (density L f) = mass μ 1 ρ L f := by
  simp only [mass_bracket hf,pow_one]
  rfl

theorem mass_eq (μ : Measure ℝ) (ρ L : ℝ) (f : ℝ → X) :
    mass μ 1 ρ L f = ∫⁻ t, density L f t * analytic ρ t ∂μ := by
  apply lintegral_congr
  intro t
  simp only [density,joint,pow_one]
  ac_rfl

section Summation

/-- Submultiplicativity for the n-fold pushforward. This does not require
a finite measure on the frequency line. -/
theorem bracket_tuple [SigmaFinite μ] (hμ : Push.FrequencyMeasure μ)
    (hρ : 0 ≤ ρ) {n : ℕ} {g : Fin n → ℝ → ℝ≥0∞} (hg : ∀ i, Measurable (g i)) :
    bracket μ ρ (Push.star μ g) ≤ ∏ i, bracket μ ρ (g i) := by
  induction n with
  | zero =>
    rw [bracket,hμ.star_empty,Wiener.mass,lintegral_dirac]
    simp [analytic]
  | succ n ih =>
    rw [bracket,hμ.star_cons hg,Fin.prod_univ_succ]
    exact (Wiener.mass_conv_le hρ _ _).trans
      (mul_le_mul_right (ih (g := fun i => g i.succ) (fun i => hg i.succ)) _)

theorem bracket_product [SigmaFinite μ] (hμ : Push.FrequencyMeasure μ)
    (hρ : 0 ≤ ρ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) (n : ℕ) :
    bracket μ ρ (Push.star μ (fun _ : Fin n => g)) ≤ (bracket μ ρ g)^n := by
  simpa using bracket_tuple hμ hρ (g := fun _ : Fin n => g) (fun _ => hg)

/-- The diagonal estimate summed over j, with the smallness threshold
including equality. -/
theorem diagonal_summable {a K : ℝ≥0∞} (ha : a ≤ ENNReal.ofReal (1/32)) (hK : K < ⊤) :
    (∑' j : ℕ, K * (((j : ℝ≥0∞)+2)^2 * 8^(j+2)) * a^(j+2)) < ⊤ := by
  obtain ⟨C,hC,h⟩ := Wiener.coefficient_bound 2
  have ha' := ha.trans_lt ENNReal.ofReal_lt_top
  have hsmall : 16 * a ≤ 2⁻¹ := by
    refine (mul_le_mul_right ha 16).trans ?_
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv]
  have htotal : (∑' j : ℕ, (K*C*a^2) * (2⁻¹)^j) < ⊤ := by
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
    finiteness
  refine lt_of_le_of_lt (tsum_le_tsum (fun j => ?_)) htotal
  calc
    _ ≤ K * (C*16^j) * a^(j+2) := mul_le_mul_left (mul_le_mul_right (h j) _) _
    _ = K*C*a^2 * (16*a)^j := by rw [pow_add,mul_pow]; ring
    _ ≤ _ := mul_le_mul_right (pow_le_pow_left₀ zero_le hsmall j) _

theorem absolute [SigmaFinite μ] (hμ : Push.FrequencyMeasure μ)
    (hρ : 0 ≤ ρ) (hf : StronglyMeasurable f)
    (hsmall : mass μ 1 ρ L f ≤ ENNReal.ofReal (1/32))
    {K : ℝ≥0∞} (hK : K < ⊤) (hF : ∀ j, AEStronglyMeasurable (F j) μ)
    (hb : ∀ j : ℕ, ∀ᵐ k ∂μ, density L (F j) k ≤
      K * (((j : ℝ≥0∞)+2)^2 * 8^(j+2)) * Push.star μ (fun _ : Fin (j+2) => density L f) k) :
    Absolute μ (joint 1 ρ L) F := by
  refine ⟨hF,lt_of_le_of_lt (tsum_le_tsum fun j => ?_) (diagonal_summable hsmall hK)⟩
  change mass μ 1 ρ L (F j) ≤ _
  rw [mass_eq,← bracket_density hf.aestronglyMeasurable]
  refine le_trans ?_ (mul_le_mul_right
    (bracket_product hμ hρ (measurable_density hf L) (j+2)) _)
  have hstar : Measurable (Push.star μ (fun _ : Fin (j+2) => density L f)) :=
    Measure.measurable_rnDeriv _ _
  rw [Wiener.bracket_eq hstar,
    ← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_mono_ae ?_
  filter_upwards [hb j] with k hk
  rw [← mul_assoc]
  exact mul_le_mul_left hk _

end Summation

section Limit

variable [CompleteSpace X]

/-- Tail estimate for arbitrary finite sets of degrees. -/
theorem tail (h : Absolute μ (joint 1 ρ L) F) (hρ : 0 ≤ ρ) (s : Finset ℕ) :
    mass μ 1 ρ L (fun k => (∑' j, F j k) - ∑ j ∈ s, F j k) ≤
      ∑' j : {j // j ∉ s}, mass μ 1 ρ L (F j) := by
  unfold mass
  rw [← lintegral_tsum (f := fun (j : {j // j ∉ s}) k => ‖F j k‖ₑ * joint 1 ρ L k)
    (fun j => (h.1 j).eNorm.fun_mul (Wiener.measurable_joint 1 ρ L).aemeasurable)]
  refine lintegral_mono_ae ?_
  filter_upwards [h.ae_summable (one_le_joint _ hρ _)] with k hk
  rw [← hk.of_norm.sum_add_tsum_compl (s := s),add_sub_cancel_left,ENNReal.tsum_mul_right]
  exact mul_le_mul_left eNorm_tsum_le_tsum_eNorm _

theorem convergence (h : Absolute μ (joint 1 ρ L) F) (hρ : 0 ≤ ρ) :
    Tendsto (fun s : Finset ℕ => mass μ 1 ρ L
      (fun k => (∑' j, F j k) - ∑ j ∈ s, F j k)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ENNReal.tendsto_tsum_compl_atTop_zero h.2.ne) (fun _ => zero_le) (tail h hρ)

theorem sum_graph (h : Absolute μ (joint 1 ρ L) F) (hρ : 0 ≤ ρ) :
    IsGraph μ 1 ρ L (fun k => ∑' j, F j k) :=
  ⟨(h.integrable (one_le_joint _ hρ _)).1, (h.bound (Wiener.measurable_joint ..)).trans_lt h.2⟩

variable [NormedSpace ℂ X]

theorem synth_hasSum (h : Absolute μ (joint 1 ρ L) F) (hρ : 0 ≤ ρ) (x : ℝ) :
    HasSum (fun j => synth μ (F j) x) (synth μ (fun k => ∑' j, F j k) x) := by
  have hw := one_le_joint 1 hρ L
  rw [h.synthesis hw]
  apply Summable.hasSum
  apply Summable.of_norm
  apply tsum_eNorm_ne_top_iff_summable_norm.mp
  refine (lt_of_le_of_lt (tsum_le_tsum fun j => ?_) (h.unweighted hw)).ne
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun k => ?_)
  apply le_of_eq
  rw [eNorm_eq_iff_norm_eq,norm_smul,Complex.norm_exp_ofReal_mul_I,one_mul]

end Limit

section Derivative

variable [NormedSpace ℂ X]

/-- Normal convergence persists after the scaled horizontal derivative,
without any restriction near the zero frequency. -/
theorem dX_absolute (h : Absolute μ (joint 1 ρ L) F) (hL : 0 ≤ L) :
    Absolute μ (joint 0 ρ L) (fun j => dX L (F j)) := by
  refine ⟨fun j => measurable_dX (h.1 j) _,lt_of_le_of_lt (tsum_le_tsum ?_) h.2⟩
  intro j
  change mass μ 0 ρ L (dX L (F j)) ≤ mass μ (0+1) ρ L (F j)
  rw [mass_succ (h.1 j) hL]
  exact le_add_left le_rfl

theorem derivative_series [CompleteSpace X] (h : Absolute μ (joint 1 ρ L) F)
    (hρ : 0 ≤ ρ) (hL : 0 ≤ L) (x r : ℝ) :
    HasDerivAt (fun s => synth μ (fun k => ∑' j, F j k) (x+L*s))
      (∑' j, synth μ (dX L (F j)) (x+L*r)) r := by
  have he : dX L (fun k => ∑' j, F j k) = fun k => ∑' j, dX L (F j) k := by
    funext k
    simp only [dX, tsum_const_smul'']
  have hd := (sum_graph h hρ).synth_deriv hρ hL x r
  rw [he,(dX_absolute h hL).synthesis (one_le_joint _ hρ _)] at hd
  exact hd

end Derivative

section Terms

open Gsqg.GraphIncrement (RealGraph)
open Gsqg.KernelTaylor (modeTerm residual displacement)
open Gsqg.Multilinear (frequencies strip)
open Gsqg.ModeCount (lowerConstant)

variable {ε α c : ℝ} {χ : ℝ → ℝ} {q : ℝ → ℂ}

/-- Kernel and profile inputs independent of the degree. -/
structure Kernel (ε α c L : ℝ) (χ : ℝ → ℝ) (q : ℝ → ℂ) : Prop where
  small : 0 < ε
  upper : ε ≤ 1/10
  scale : 0 ≤ L
  alpha_pos : 0 < α
  alpha_lt : α < 1
  nonneg : 0 ≤ c
  cutoff : Measurable χ
  cutoff_bound : ∀ r, |χ r| ≤ 1
  regular : ContDiff ℝ 1 q
  support : ∀ t ∉ domain ε, q t = 0

variable (H : Kernel ε α c L χ q) {g f : ℝ → Jet (domain ε) 1}

/-- The actual family at degree j+2, with the same Fourier input
in all j+2 positions. -/
def Kernel.family (hg : StronglyMeasurable g) (j : ℕ) :
    Family (Fin (j+2)) (domain ε) 1 where
  α := α
  c := c
  ε := ε
  lambda := L
  χ := χ
  q := q
  A := fun _ => g
  alpha_pos := H.alpha_pos
  alpha_lt := H.alpha_lt
  scale := H.scale
  small := H.small
  upper := H.upper
  shape := union_comm _ _
  nonneg := H.nonneg
  card := by simp
  order := le_rfl
  cutoff := H.cutoff
  cutoff_bound := H.cutoff_bound
  regular := H.regular
  support := H.support
  measurable := fun _ => hg

open Gsqg.GraphTame (base profileSize lower_finite exists_tame_a)

/-- The constant is fixed before any degree is chosen. -/
def factor (α c : ℝ) (q : ℝ → ℂ) :=
  (3:ℝ≥0∞) * lowerConstant (base α c (profileSize q)) 1

theorem factor_finite (α c : ℝ) (q : ℝ → ℂ) : factor α c q < ⊤ :=
  ENNReal.mul_lt_top (by simp) (lt_top_iff_ne_top.mpr (lower_finite _ _ _ _))

variable [SigmaFinite μ]

theorem family_form (hg : StronglyMeasurable g) (he : f =ᵐ[μ] g) (j : ℕ) (x y : ℝ) :
    (H.family hg j).form μ 0 x y =
      ∫ k, modeTerm α c χ q L x y f j k ∂frequencies (Fin (j+2)) μ := by
  have ha : ∀ᵐ k ∂frequencies (Fin (j+2)) μ, ∀ i, f (k i) = g (k i) :=
    ae_all_iff.mpr fun i =>
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin (j+2) => μ) i).ae he
  apply integral_congr_ae
  filter_upwards [ha] with k hk
  simp only [Family.term,Kernel.family,Fintype.card_fin,Pi.zero_apply,iteratedDeriv_zero,
    modeTerm,Multilinear.spectral,Multilinear.mode,hk,GraphIncrement.profile]
  rfl

/-- All terms are represented by the actual jet-valued output densities.
The identity `inverse` uses the original input at all frequencies. -/
structure Series (μ : Measure ℝ) [SigmaFinite μ] (ρ L α c : ℝ) (χ : ℝ → ℝ)
    (q : ℝ → ℂ) (f : ℝ → Jet (domain ε) 1) (F : ℕ → ℝ → Jet (domain ε) 1) : Prop where
  summable : Absolute μ (joint 1 ρ L) F
  inverse : ∀ j x (y : domain ε), coord (domain ε) 1 0 (synth μ (F j) x) y =
    ∫ k, modeTerm α c χ q L x y f j k ∂frequencies (Fin (j+2)) μ

variable {F : ℕ → ℝ → Jet (domain ε) 1}

theorem Series.graph (h : Series μ ρ L α c χ q f F) (hρ : 0 ≤ ρ) :
    IsGraph μ 1 ρ L (fun k => ∑' j, F j k) := sum_graph h.summable hρ

theorem Series.limit (h : Series μ ρ L α c χ q f F) (hρ : 0 ≤ ρ) :
    Tendsto (fun s : Finset ℕ => mass μ 1 ρ L
      (fun k => (∑' j, F j k) - ∑ j ∈ s, F j k)) atTop (𝓝 0) :=
  convergence h.summable hρ

theorem Series.mode_sum (h : Series μ ρ L α c χ q f F) (hρ : 0 ≤ ρ)
    (x : ℝ) (y : domain ε) :
    HasSum (fun j => ∫ k, modeTerm α c χ q L x y f j k ∂frequencies (Fin (j+2)) μ)
      (coord (domain ε) 1 0 (synth μ (fun k => ∑' j, F j k) x) y) := by
  let ev := coordCLM (domain ε) 1 0 y
  have hs := (synth_hasSum h.summable hρ x).map ev ev.continuous
  simp_rw [← h.inverse]
  exact hs

include H in
theorem Kernel.profile_bound : ∀ t, ‖q t‖ ≤ profileSize q 0 := by
  let g := fun _ : ℝ => (0 : Jet (domain ε) 1)
  have hg : StronglyMeasurable g := stronglyMeasurable_const
  simpa only [Kernel.family,iteratedDeriv_zero] using
    GraphTame.profile_bound (H.family hg 0) 0 zero_le_one

include H in
/-- Identify the limit in the graph norm with the integrated displacement
Taylor residual at every physical point of the strip. -/
theorem identify (h : Series μ 0 L α c χ q f F)
    (hf : IsGraph μ 1 0 L f) (hsmall : mass μ 1 0 L f ≤ ENNReal.ofReal (1/32))
    (hr : RealGraph μ f) (x : ℝ) (y : domain ε) :
    let D := displacement μ L f x y
    Integrable (residual α c χ q y D) strip ∧
      coord (domain ε) 1 0 (synth μ (fun k => ∑' j, F j k) x) y =
        ∫ z, residual α c χ q y D z ∂strip := by
  obtain ⟨_,hi,_,hs⟩ := KernelTaylor.nl_N0_nonlinear H.alpha_pos H.alpha_lt H.nonneg
    H.cutoff H.cutoff_bound H.regular.continuous H.profile_bound H.support H.upper hf H.scale
    hsmall hr y.property x
  exact ⟨hi,(h.mode_sum le_rfl x y).unique hs⟩

include H

/-- Lemma 3.8(a) on the diagonal, with measurable representatives
eliminated in the Fourier identity. -/
theorem diagonal_term (hm : StripMeasure μ) (hρ : 0 ≤ ρ)
    (hg : StronglyMeasurable g) (he : f =ᵐ[μ] g) (hf : IsGraph μ 1 ρ L f) (j : ℕ) :
    ∃ G : ℝ → Jet (domain ε) 1, Integrable G μ ∧
      (∀ x (y : domain ε), coord (domain ε) 1 0 (synth μ G x) y =
        ∫ k, modeTerm α c χ q L x y f j k ∂frequencies (Fin (j+2)) μ) ∧
      ∀ᵐ k ∂μ, density L G k ≤ factor α c q * (((j : ℝ≥0∞)+2)^2 * 8^(j+2)) *
        Push.star μ (fun _ : Fin (j+2) => density L g) k := by
  obtain ⟨G,hi,_,hinv,hb⟩ := exists_tame_a (H.family hg j) hm hρ
    (fun _ => GraphInputs.graph_congr hf he)
  refine ⟨G,hi,fun x y => (hinv x y).trans (family_form H hg he j x y),?_⟩
  filter_upwards [hb] with k hk
  refine hk.trans_eq ?_
  simp only [Kernel.family,factor]
  unfold density
  push_cast
  ring

/-- Proposition 3.9 in the full (1,1) norm, also at positive analytic
radius. The input smallness condition includes the boundary value. -/
theorem nl_N0_absolute (hm : StripMeasure μ) (hρ : 0 ≤ ρ) (hf : IsGraph μ 1 ρ L f)
    (hsmall : mass μ 1 ρ L f ≤ ENNReal.ofReal (1/32)) :
    ∃ F, Series μ ρ L α c χ q f F := by
  let g := hf.measurable.mk f
  have he : f =ᵐ[μ] g := hf.measurable.ae_eq_mk
  have hg : StronglyMeasurable g := hf.measurable.stronglyMeasurable_mk
  have hm' : mass μ 1 ρ L g = mass μ 1 ρ L f := by
    unfold mass
    apply lintegral_congr_ae
    filter_upwards [he] with t ht using by rw [ht]
  choose F hi hinv hb using diagonal_term H hm hρ hg he hf
  exact ⟨F, absolute hm.frequency hρ hg (hm'.trans_le hsmall) (factor_finite α c q)
    (fun j => (hi j).1) hb, hinv⟩

/-- The graph series, its physical limit, and the scaled derivative.
The entire result for the nonlinear residual is independent of any
low-frequency condition used for the linear symbol. -/
theorem nl_N0_series (hm : StripMeasure μ) (hf : IsGraph μ 1 0 L f)
    (hsmall : mass μ 1 0 L f ≤ ENNReal.ofReal (1/32)) (hr : RealGraph μ f) :
    ∃ F, Series μ 0 L α c χ q f F ∧
      IsGraph μ 1 0 L (fun k => ∑' j, F j k) ∧
      Tendsto (fun s : Finset ℕ => mass μ 1 0 L
        (fun k => (∑' j, F j k) - ∑ j ∈ s, F j k)) atTop (𝓝 0) ∧
      (∀ x (y : domain ε),
        let D := displacement μ L f x y
        Integrable (residual α c χ q y D) strip ∧
          coord (domain ε) 1 0 (synth μ (fun k => ∑' j, F j k) x) y =
            ∫ z, residual α c χ q y D z ∂strip) ∧
      Absolute μ (joint 0 0 L) (fun j => dX L (F j)) ∧
      ∀ x r, HasDerivAt (fun s => synth μ (fun k => ∑' j, F j k) (x+L*s))
        (∑' j, synth μ (dX L (F j)) (x+L*r)) r := by
  obtain ⟨F,h⟩ := nl_N0_absolute H hm le_rfl hf hsmall
  exact ⟨F,h,h.graph le_rfl,h.limit le_rfl,identify H h hf hsmall hr,
    dX_absolute h.summable H.scale,derivative_series h.summable le_rfl H.scale⟩

open Gsqg.KernelExpansion (Controlled integrand P pair)

/-- The integral expansion with the actual graph-norm limit. In the
uncut case the linear symbol here is that of the subtracted integrand.
The explicit low-frequency term in (nl:Dreg) is separate. -/
theorem expansion {b : ℝ → ℝ} (hC : Controlled α c χ b)
    (hm : StripMeasure μ) (hf : IsGraph μ 1 0 L f)
    (hsmall : mass μ 1 0 L f ≤ ENNReal.ofReal (1/32)) (hr : RealGraph μ f) :
    ∃ F, Series μ 0 L α c χ q f F ∧
      ∀ x (y : domain ε),
      let D := displacement μ L f x y
      let V := fun k => Multilinear.phase (k*x) *
        KernelExpansion.symbol α c χ b q (domain ε) (L*k) y (GraphIncrement.profile (f k))
      Integrable (integrand α c χ b q y D) strip ∧ Integrable V μ ∧
        (∫ r : ℝ, ∫ t in domain ε, -q t *
          ↑(P α c χ b r (y-t + (GraphIncrement.delta μ L f x r y t).re))) =
          (∫ z, pair (P α c χ b) q y z ∂strip) + (∫ k, V k ∂μ) +
          coord (domain ε) 1 0 (synth μ (fun k => ∑' j, F j k) x) y := by
  obtain ⟨F,h⟩ := nl_N0_absolute H hm le_rfl hf hsmall
  refine ⟨F,h,fun x y => ?_⟩
  obtain ⟨hi,hl,_,he⟩ := KernelExpansion.nl_N0_expansion H.alpha_pos H.alpha_lt H.nonneg
    hC H.regular.continuous H.profile_bound H.support H.upper hf H.scale hsmall hr y.property x
  exact ⟨hi,hl,he.trans (congrArg (_ + ·) (h.mode_sum le_rfl x y).tsum_eq)⟩

omit H in
/-- An actual §3 signed profile supplies all the required profile data. -/
theorem of_signed {p : ℝ → ℝ} (hp : KernelProfile.Signed ε p)
    (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c) (hL : 0 ≤ L)
    (hχ : Measurable χ) (hχb : ∀ t, |χ t| ≤ 1) :
    Kernel ε α c L χ (fun y => (p y : ℂ)) := by
  refine ⟨hp.small.1,hp.small.2,hL,h₀,h₁,hc,hχ,hχb,
    Complex.ofRealCLM.contDiff.comp (hp.regular.of_le (by simp)),?_⟩
  have he : domain ε = ModeLeibniz.profile ε := union_comm _ _
  intro y hy
  simp only [hp.supported y (he ▸ hy),Complex.ofReal_zero]

omit H in
/-- Finite d on the full displacement, with the primitive of the
two-variable cutoff and all frequencies in the linear term. -/
theorem finite_expansion {p : ℝ → ℝ} (hp : KernelProfile.Signed ε p)
    (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c) (hL : 0 ≤ L)
    {d : ℝ} (hd : 8 ≤ d) {η : ℝ → ℝ} (hη : Measurable η) (hb : ∀ t, |η t| ≤ 1)
    (hs : ∀ t, 1 ≤ |t| → η t = 0) (hi : ∀ t, |t| ≤ 1/2 → η t = 1)
    (hm : StripMeasure μ) (hf : IsGraph μ 1 0 L f)
    (hsmall : mass μ 1 0 L f ≤ ENNReal.ofReal (1/32)) (hr : RealGraph μ f) :
    let χ := fun r => η (r/d)
    let q := fun y => (p y : ℂ)
    let b := fun _ : ℝ => (0:ℝ)
    ∃ F, Series μ 0 L α c χ q f F ∧
      ∀ x (y : domain ε),
      let D := displacement μ L f x y
      let V := fun k => Multilinear.phase (k*x) *
        KernelExpansion.symbol α c χ b q (domain ε) (L*k) y (GraphIncrement.profile (f k))
      Integrable (integrand α c χ b q y D) strip ∧ Integrable V μ ∧
        (∫ r : ℝ, ∫ t in domain ε, -q t *
          ↑(∫ u in (0:ℝ)..(y-t + (GraphIncrement.delta μ L f x r y t).re),
            CauchyKernel.cutoff η d α c r u)) =
          (∫ z, pair (P α c χ b) q y z ∂strip) + (∫ k, V k ∂μ) +
          coord (domain ε) 1 0 (synth μ (fun k => ∑' j, F j k) x) y := by
  let hC := KernelExpansion.finite_controlled h₀ h₁ hc hη hb hs hd
  have H := of_signed hp h₀ h₁ hc hL hC.measurable hC.bounded
  obtain ⟨F,h,hF⟩ := expansion H hC hm hf hsmall hr
  refine ⟨F,h,fun x y => ?_⟩
  obtain ⟨ha,hl,he⟩ := hF x y
  refine ⟨ha,hl,Eq.trans ?_ he⟩
  apply integral_congr_ae
  refine ae_of_all _ fun r => setIntegral_congr_fun
    (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace (domain ε))).measurableSet ?_
  intro t ht
  dsimp only
  rw [KernelExpansion.P_finite h₀ h₁ hc hi hd r
    (GraphIncrement.nl_N0_real hp.small.2 hf hL hsmall y.property ht x r).2.2.2]

end Terms

end Gsqg.KernelSeries

module

public import Gsqg.GraphFrequency

@[expose] public section

/-!
# Differentiating a single Cᵐ-valued coefficient

In §3, all the C⁰-valued densities in the mixed Leibniz rule are
components of one vertical jet and of its horizontal Fourier multiplier.
The multiplier is unbounded. The proof uses bounded tests on both sides
of the pushforward, without assuming a moment of the output density.
-/

open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Gsqg.GraphDerivative
open GraphSlots GraphFrequency AnalyticGraph KernelFrequency StarProduct VerticalJet ModeIntegral
open Gsqg.Multilinear (phase frequencies spectral)

variable {n : ℕ} {μ : Measure ℝ}

section Multiplier

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {M : (Fin n → ℝ) → X} {G H : ℝ → X}

omit [CompleteSpace X] in
theorem bounded_test (h : Output μ M G) (w : ℝ → ℂ)
    (hw : Measurable w) (hb : ∀ t, ‖w t‖ ≤ 1) (x : ℝ) :
    synth μ (w • G) x =
      ∫ k, (phase ((∑ i, k i)*x) * w (∑ i, k i)) • M k ∂frequencies (Fin n) μ := by
  have ht := h.tests (fun t => phase (t*x) * w t)
    (by unfold phase; fun_prop) (by intro t; simpa only [norm_mul,Multilinear.norm_phase,one_mul] using hb t)
  rw [ht,synth_phase]
  simp only [mul_smul]
  rfl

/-- If both M and w(Σk) M are integrable, their output densities are
related by multiplication by w. The bounded factors are 1/(1+|w|)
and w/(1+|w|), so this applies to arbitrarily large multipliers. -/
theorem push_multiplier (hm : StripMeasure μ) (h : Output μ M G)
    {w : ℝ → ℂ} (hw : Measurable w)
    (h' : Output μ (fun k => w (∑ i, k i) • M k) H) :
    H =ᵐ[μ] w • G := by
  let b := fun k => ((1 + ‖w k‖ : ℝ) : ℂ)⁻¹
  have hm₁ : Measurable b := by unfold b; fun_prop
  have hm₂ : Measurable (b * w) := hm₁.mul hw
  have hb₁ : ∀ k, ‖b k‖ ≤ 1 := by
    intro k
    rw [show b k = _ from rfl, norm_inv,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by simp)
  have hb₂ : ∀ k, ‖(b*w) k‖ ≤ 1 := by
    intro k
    unfold b
    rw [Pi.mul_apply,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ (by positivity),mul_one]
    simp
  have he : b • H =ᵐ[μ] (b * w) • G := by
    apply hm.injective (h'.result.bdd_smul 1 hm₁.aestronglyMeasurable (ae_of_all _ hb₁))
      (h.result.bdd_smul 1 hm₂.aestronglyMeasurable (ae_of_all _ hb₂))
    funext x
    rw [bounded_test h' b hm₁ hb₁,bounded_test h _ hm₂ hb₂]
    simp only [Pi.mul_apply,mul_smul]
  filter_upwards [he] with k hk
  have hb : b k ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
  change b k • H k = (b k * w k) • G k at hk
  rw [mul_smul] at hk
  exact smul_right_injective X hb hk

end Multiplier

variable {E : Set ℝ} [CompactSpace E] {m : ℕ}
  (P : Family (Fin n) E m)

/-- One horizontal insertion multiplies the whole jet, including its
endpoint derivatives. Only the zeroth component must be compared. -/
theorem shifted_coefficient (i : Fin n) (k : Fin n → ℝ) :
    (shifted P i).coefficientJet 0 k =
      (Complex.I * (P.lambda : ℂ) * k i) • P.coefficientJet 0 k := by
  apply coord_zero_injective E m P.pieces P.unique
  rw [← component_val E m 0]
  ext y
  rw [Fin.val_zero, map_smul, smul_apply, smul_eq_mul,
    Family.coefficientJet_zero, Family.coefficientJet_zero]
  let K := CauchyKernel.coefficient (Fintype.card (Fin n)-1) P.α P.c P.χ
    (iteratedDeriv ((0 : Option (Fin n) → ℕ) none) P.q) y
  change spectral K P.lambda y (applied (insertX (n := fun _ => m) P.lambda P.A i)) 0 k =
    _ * spectral K P.lambda y (applied (n := fun _ => m) P.A) 0 k
  rw [spectral,spectral,insert_mode]
  ring

theorem summed_coefficient (k : Fin n → ℝ) :
    ∑ i, (shifted P i).coefficientJet 0 k =
      (↑((∑ i, k i)*P.lambda) * Complex.I) • P.coefficientJet 0 k := by
  simp_rw [shifted_coefficient]
  rw [← Finset.sum_smul, ← Finset.mul_sum, Complex.ofReal_mul,Complex.ofReal_sum]
  congr 1
  ring

variable [SigmaFinite μ]

theorem derivative_output (hm : StripMeasure μ)
    {G : ℝ → Jet E m} (h : Output μ (P.coefficientJet 0) G)
    (hs : ∀ i, Integrable ((shifted P i).coefficientJet 0) (frequencies (Fin n) μ)) :
    ∃ H, Output μ (fun k => ∑ i, (shifted P i).coefficientJet 0 k) H ∧
      H =ᵐ[μ] dX P.lambda G := by
  obtain ⟨H,hH⟩ := output hm.frequency (integrable_finsetSum Finset.univ
    (f := fun i => (shifted P i).coefficientJet 0) (fun i _ => hs i))
  refine ⟨H,hH,?_⟩
  let w := fun k : ℝ => (↑(k*P.lambda) : ℂ) * Complex.I
  have he : (fun k => ∑ i, (shifted P i).coefficientJet 0 k) =
      fun k => w (∑ i, k i) • P.coefficientJet 0 k := funext (summed_coefficient P)
  rw [he] at hH
  have hmul := push_multiplier hm h (w := w) (by unfold w; fun_prop) hH
  filter_upwards [hmul] with t ht using ht


omit [SigmaFinite μ] in
/-- Restoring the phase gives the coefficient of the form at x. -/
theorem phase_jet (x : ℝ) (k : Fin n → ℝ) :
    phase ((∑ i, k i)*x) • P.coefficientJet 0 k = P.coefficientJet x k := by
  simp only [Family.coefficientJet,mul_zero,phase,Complex.ofReal_zero,Complex.exp_zero,one_smul]

/-- Evaluation of any component of the jet in terms of the
corresponding differentiated modes. -/
theorem jet_formula (hd : ∀ a, (∑ j, a j) ≤ m → P.Domain μ a) (x : ℝ) (y : E)
    {r : ℕ} (hr : r ≤ m) :
    component E m r (∫ k, P.coefficientJet x k ∂frequencies (Fin n) μ) y =
      ∑ a ∈ Finset.piAntidiag (Finset.univ : Finset (Option (Fin n))) r,
        (Nat.multinomial Finset.univ a : ℂ) * P.form μ a x y := by
  have hi := P.coefficientJet_integrable x (hd 0 (by simp)) (fun a ha => hd a ha.le)
  rw [component_integral hi]
  simp_rw [P.coefficientJet_leibniz hr]
  have hterm (a : Option (Fin n) → ℕ) (ha : a ∈ Finset.piAntidiag Finset.univ r) :
      Integrable (fun k => (Nat.multinomial Finset.univ a : ℂ) * P.term a x k y)
        (frequencies (Fin n) μ) := by
    have h := (Finset.mem_piAntidiag.mp ha).1.trans_le hr
    exact (P.term_evaluation x h (hd a h) y).const_mul _
  rw [integral_finsetSum _ hterm]
  simp_rw [integral_const_mul]
  rfl

variable {G H : ℝ → Jet E m} {ρ : ℝ}
  {D : (Option (Fin n) → ℕ) → ℝ → C(E,ℂ)}
  {U : Fin n → (Option (Fin n) → ℕ) → ℝ → C(E,ℂ)}

theorem form_inverse (h : Output μ (P.coefficientJet 0) G)
    (hd : ∀ a, (∑ j, a j) ≤ m → P.Domain μ a) (x : ℝ) (y : E) :
    component E m 0 (synth μ G x) y = P.form μ 0 x y := by
  rw [synth_phase,← h.phase]
  simp_rw [phase_jet P]
  have hi := P.coefficientJet_integrable x (hd 0 (by simp)) (fun a ha => hd a ha.le)
  rw [component_integral hi]
  exact integral_congr_ae (Eventually.of_forall fun k => P.coefficientJet_zero x k y)

theorem components (hm : StripMeasure μ) (h : Output μ (P.coefficientJet 0) G)
    (hd : ∀ a, (∑ j, a j) ≤ m → P.Domain μ a)
    (hDU : Densities P μ D U) (r : ℕ) (hr : r ≤ m) :
    (fun k => component E m r (G k)) =ᵐ[μ] vertical r D := by
  apply hm.injective ((component E m r).integrable_comp h.result)
    (integrable_vertical P hDU hr)
  funext x
  rw [synth_map _ h.result,synth_phase,← h.phase]
  simp_rw [phase_jet P]
  ext y
  rw [jet_formula P hd x y hr,vertical,synth_lc _ _ _ (fun a ha =>
    (hDU.plain a ((Finset.mem_piAntidiag.mp ha).1.trans_le hr)).integrable),sum_apply]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [smul_apply,smul_eq_mul,(hDU.plain a ((Finset.mem_piAntidiag.mp ha).1.trans_le hr)).inverse]

theorem mixed_components (hm : StripMeasure μ)
    (h : Output μ (fun k => ∑ i, (shifted P i).coefficientJet 0 k) H)
    (hd : ∀ i a, (∑ j, a j) ≤ m → (shifted P i).Domain μ a)
    (hDU : Densities P μ D U) (r : ℕ) (hr : r ≤ m) :
    (fun k => component E m r (H k)) =ᵐ[μ] vertical r (total U) := by
  apply hm.injective ((component E m r).integrable_comp h.result)
    (integrable_mixed P hDU hr)
  funext x
  rw [synth_map _ h.result,synth_phase,← h.phase]
  simp_rw [Finset.smul_sum,phase_jet]
  have hi (i : Fin n) (_ : i ∈ Finset.univ) :
      Integrable ((shifted P i).coefficientJet x) (frequencies (Fin n) μ) :=
    (shifted P i).coefficientJet_integrable x (hd i 0 (by simp)) (fun a ha => hd i a ha.le)
  rw [integral_finsetSum _ hi, map_sum]
  ext y
  rw [sum_apply,vertical,synth_lc _ _ _ (fun _ ha =>
    integrable_total P hDU ((Finset.mem_piAntidiag.mp ha).1.trans_le hr)),sum_apply]
  simp_rw [fun i => jet_formula (shifted P i) (hd i) x y hr]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [smul_apply,smul_eq_mul,inverse_total P hDU ((Finset.mem_piAntidiag.mp ha).1.trans_le hr),
    Finset.mul_sum]

/-- The jet represents the original form. Its components are the
vertical Leibniz sums. Taking the horizontal multiplier gives the
sums with one free slot prescribed. -/
structure Realizes (μ : Measure ℝ) [SigmaFinite μ]
    (D : (Option (Fin n) → ℕ) → ℝ → C(E,ℂ))
    (U : Fin n → (Option (Fin n) → ℕ) → ℝ → C(E,ℂ)) (G : ℝ → Jet E m) : Prop where
  integrable : Integrable G μ
  derivative : Integrable (dX P.lambda G) μ
  inverse : ∀ x (y : E), component E m 0 (synth μ G x) y = P.form μ 0 x y
  plain : ∀ r ≤ m, (fun k => component E m r (G k)) =ᵐ[μ] vertical r D
  horizontal : ∀ r ≤ m,
    (fun k => component E m r (dX P.lambda G k)) =ᵐ[μ] vertical r (total U)

theorem realize (hm : StripMeasure μ) (hρ : 0 ≤ ρ)
    (hA : ∀ i, IsGraph μ 1 ρ P.lambda (P.A i))
    (hDU : Densities P μ D U) : ∃ G, Realizes P μ D U G := by
  have hd := fun a ha => vertical_domain P (a := a) hρ (fun i => of_full (hA i)) ha
  have hs := fun i a ha => shifted_domain P (a := a) hρ hA i ha
  have hi := P.coefficientJet_integrable 0 (hd 0 (by simp)) (fun a ha => hd a ha.le)
  obtain ⟨G,h⟩ := output hm.frequency hi
  obtain ⟨H,hH,he⟩ := derivative_output P hm h (fun i =>
    (shifted P i).coefficientJet_integrable 0 (hs i 0 (by simp)) (fun a ha => hs i a ha.le))
  refine ⟨G,h.result,hH.result.congr he,form_inverse P h hd,components P hm h hd hDU,?_⟩
  intro r hr
  refine EventuallyEq.trans ?_ (mixed_components P hm hH hs hDU r hr)
  filter_upwards [he] with k hk
  rw [hk]

theorem jet_exists (hm : StripMeasure μ) (hρ : 0 ≤ ρ)
    (hA : ∀ i, IsGraph μ 1 ρ P.lambda (P.A i)) :
    ∃ D U G, Densities P μ D U ∧ Realizes P μ D U G := by
  obtain ⟨D,U,h⟩ := array_exists P hm hρ hA
  obtain ⟨G,hG⟩ := realize P hm hρ hA h
  exact ⟨D,U,G,h,hG⟩

theorem multiplier (hm : StripMeasure μ) (hρ : 0 ≤ ρ)
    (hA : ∀ i, IsGraph μ 1 ρ P.lambda (P.A i)) (hDU : Densities P μ D U)
    (r : ℕ) (hr : r ≤ m) : vertical r (total U) =ᵐ[μ] dX P.lambda (vertical r D) := by
  obtain ⟨G,hG⟩ := realize P hm hρ hA hDU
  filter_upwards [hG.plain r hr,hG.horizontal r hr] with k hk he
  rw [← he,dX,dX,map_smul,hk]

/-- The output ℓ_m is exactly the sum of the two families estimated in
(nl:tame). No norm equivalence constant is introduced at the top order. -/
theorem ell_eq_sum (h : Realizes P μ D U G) :
    ∀ᵐ k ∂μ, (1+P.lambda*|k|)*‖G k‖ =
      ∑ r ∈ Finset.range (m+1), (‖vertical r D k‖ + ‖vertical r (total U) k‖) := by
  have hd : ∀ᵐ k ∂μ, ∀ i : Fin (m+1), component E m i.val (G k) = vertical i.val D k :=
    ae_all_iff.mpr fun i => h.plain i.val (Nat.le_of_lt_succ i.isLt)
  have hu : ∀ᵐ k ∂μ, ∀ i : Fin (m+1),
      component E m i.val (dX P.lambda G k) = vertical i.val (total U) k :=
    ae_all_iff.mpr fun i => h.horizontal i.val (Nat.le_of_lt_succ i.isLt)
  filter_upwards [hd,hu] with k hk hk'
  rw [add_mul,one_mul,← norm_dX P.scale,norm_eq_sum,norm_eq_sum E m (dX P.lambda G k),
    ← Finset.sum_add_distrib,← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hk,← hk',component_val]

/-- In particular the output belongs to the horizontal weighted space
at radius zero, even before applying the quantitative estimates. -/
theorem graph_zero (h : Realizes P μ D U G) : IsGraph μ 1 0 P.lambda G := by
  refine ⟨h.integrable.aestronglyMeasurable,?_⟩
  rw [mass_succ h.integrable.aestronglyMeasurable P.scale, mass_zero, mass_zero]
  exact ENNReal.add_lt_top.mpr ⟨hasFiniteIntegral_iff_eNorm.mp h.integrable.2,
    hasFiniteIntegral_iff_eNorm.mp h.derivative.2⟩

end Gsqg.GraphDerivative

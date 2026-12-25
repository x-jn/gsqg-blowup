module

public import Gsqg.GraphCouplingNorm
public import Gsqg.GraphRemainder
public import Gsqg.KernelAssembly

@[expose] public section

/-!
# Differentiation of the graph expansion

A real line through a small graph has the derivative in Proposition 3.10.
The proof starts with the actual symmetric kernel integrals. It keeps
the degree q+2 at every stage and uses a quadratic error after summation.
-/

open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Gsqg.GraphDirectional
open GraphFrequency GraphLinearJet StarProduct VerticalJet AnalyticGraph
open GraphLinear (Data)
open GraphCouplingNorm (input input_form linear)
open GraphRemainder (residualTerm polynomial polynomial_lt kernelCost)
open Wiener (joint Absolute)

variable {μ : Measure ℝ} {E : Set ℝ} [CompactSpace E] (P : Data E)
    (x z : space μ P.L E)

def size (x : space μ P.L E) := mass μ 1 0 P.L x.val

theorem size_finite : size P x < ⊤ := (space_graph P.scale x).finite

@[simp] theorem size_zero : size P (0 : space μ P.L E) = 0 := by
  change (∫⁻ k, ‖(0 : Jet E 1)‖ₑ * joint 1 0 P.L k ∂μ) = 0
  rw [← ofReal_norm, norm_zero, ENNReal.ofReal_zero]
  simp

theorem size_smul (t : ℝ) :
    size P (t • z) = ENNReal.ofReal ‖t‖ * size P z := by
  change (∫⁻ k, ‖t • z.val k‖ₑ * joint 1 0 P.L k ∂μ) = _
  simp_rw [eNorm_smul,← ofReal_norm t,mul_assoc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rfl

theorem small_eventually (hx : size P x < 1 / 32) :
    ∀ᶠ t : ℝ in 𝓝 0, size P x + size P (t • z) ≤ 1/32 := by
  have hc : Continuous fun t : ℝ => size P x + ENNReal.ofReal ‖t‖ * size P z :=
    continuous_const.add ((ENNReal.continuous_mul_const (size_finite P z).ne).comp
      (ENNReal.continuous_ofReal.comp continuous_norm))
  simp_rw [size_smul]
  apply (hc.continuousAt.eventually (gt_mem_nhds (show size P x +
    ENNReal.ofReal ‖(0 : ℝ)‖ * size P z < 1/32 by simpa using hx))).mono
  exact fun _ h => le_of_lt h

variable [SigmaFinite μ]

def diagonal (a : ℝ) (y : E) (q : ℕ) :=
  GraphLinearJet.form P μ q a y (fun _ => x)

def first (a : ℝ) (y : E) (q : ℕ) :=
  ((q:ℝ)+2) • GraphLinear.form P x.val z.val μ q a y

variable {G : ℕ → ℝ → Jet E 1}

theorem inverse_linear (he : ∀ q a (y : E), component E 1 0 (synth μ (G q) a) y =
    GraphLinear.form P x.val z.val μ q a y) (q : ℕ) (a : ℝ) (y : E) :
    component E 1 0 (synth μ (linear G q) a) y = first P x z a y q := by
  have h : synth μ (linear G q) a = ((q:ℝ)+2) • synth μ (G q) a := by
    unfold synth linear
    simp_rw [smul_comm _ ((q:ℝ)+2)]
    rw [integral_smul]
  rw [h, RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, smul_apply,
    he, first, RCLike.real_smul_eq_coe_smul (K := ℂ)]

theorem series (he : ∀ q a (y : E), component E 1 0 (synth μ (G q) a) y =
    GraphLinear.form P x.val z.val μ q a y)
    (hs : Absolute μ (joint 1 0 P.L) (linear G)) (a : ℝ) (y : E) :
    HasSum (first P x z a y) (component E 1 0
      (synth μ (fun k => ∑' q, linear G q k) a) y) := by
  have h : first P x z a y = fun q => component E 1 0 (synth μ (linear G q) a) y :=
    funext fun q => (inverse_linear P x z he q a y).symm
  rw [h]
  exact ((KernelSeries.synth_hasSum hs le_rfl a).map (component E 1 0)
    (component E 1 0).continuous).map (ContinuousMap.evalCLM ℂ y)
    (ContinuousMap.evalCLM ℂ y).continuous

theorem summable_first (hm : StripMeasure μ) (hx : size P x ≤ 1/32)
    (a : ℝ) (y : E) : Summable (first P x z a y) := by
  obtain ⟨G,_,he,hs,_⟩ := GraphCouplingNorm.unweighted P x z hm le_rfl hx
  exact (series P x z he hs a y).summable

theorem summable_diag (hm : StripMeasure μ) (hx : size P x ≤ 1/32)
    (a : ℝ) (y : E) : Summable (diagonal P x a y) := by
  refine Summable.of_norm_bounded (summable_first P x x hm hx a y).norm fun q => ?_
  have h : input P x x q = fun _ => x := by funext i; simp [input]
  rw [first,← input_form,h,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [(Nat.cast_nonneg (α := ℝ) q)])

theorem residual_eq (t a : ℝ) (y : E) (q : ℕ) :
    residualTerm P x (t • z) 0 q a y =
      diagonal P (x+t • z) a y q - diagonal P x a y q - t • first P x z a y q := by
  have h : Function.update (fun _ => x) 0 z = input P x z q := by
    funext i
    by_cases he : i = 0 <;> simp [input,he]
  simp only [residualTerm,add_zero,sub_zero,TameNorm.initial,diagonal,first]
  rw [MultilinearMap.map_update_smul,h,input_form, RingHom.id_apply,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_comm _ t]
  norm_cast

def constant (P : Data E) : ℝ≥0∞ := 2 * (kernelCost P * polynomial 4)

omit [CompactSpace E] in
theorem constant_finite : constant P < ⊤ :=
  ENNReal.mul_lt_top (by norm_num) (ENNReal.mul_lt_top
    (KernelSeries.factor_finite P.α P.c (GraphRemainder.profile P)) (polynomial_lt 4))

theorem quadratic (hm : StripMeasure μ) {t : ℝ} (hs : size P x + size P (t • z) ≤ 1/32)
    (a : ℝ) (y : E) :
    ‖(∑' q, diagonal P (x+t • z) a y q) - (∑' q, diagonal P x a y q) -
      t • ∑' q, first P x z a y q‖ ≤
        (constant P).toReal * (size P z).toReal ^ 2 * ‖t‖ ^ 2 := by
  have hx : size P x ≤ 1/32 := (le_self_add.trans hs)
  have hs' : size P x + size P (t • z) + size P (0 : space μ P.L E) ≤ 1/32 := by
    rwa [size_zero,add_zero]
  obtain ⟨G,hG,hR,hB⟩ := GraphRemainder.nl_N2 P x (t • z) 0 hm le_rfl hs'
  have hsmall : mass μ 1 0 P.L G ≤ constant P * size P (t • z)^2 :=
    (GraphRemainder.nl_N2norm P x (t • z) hm le_rfl hs hG hB).2
  have h := ((hR a y).add ((summable_first P x z hm hx a y).hasSum.const_smul t)).add
    (summable_diag P x hm hx a y).hasSum
  simp only [residual_eq,sub_add_cancel] at h
  rw [h.tsum_eq,add_sub_cancel_right,add_sub_cancel_right]
  refine (ContinuousMap.norm_coe_le_norm _ y).trans
    ((norm_component_le E 1 0 _).trans ((hG.synth_bound le_rfl a).trans ?_))
  refine (ENNReal.toReal_mono (ENNReal.mul_lt_top (constant_finite P)
    (ENNReal.pow_lt_top (size_finite P (t • z)))).ne hsmall).trans_eq ?_
  rw [size_smul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (norm_nonneg _)]
  ring

/-- The constant term and the linearised kernel at zero are added
separately when recovering the full graph Hamiltonian. -/
theorem derivative (hm : StripMeasure μ) (hx : size P x < 1/32) (a : ℝ) (y : E) :
    HasDerivAt (fun t : ℝ => ∑' q, diagonal P (x+t • z) a y q)
      (∑' q, first P x z a y q) 0 := by
  rw [hasDerivAt_iff_tendsto]
  simp only [zero_smul,add_zero,sub_zero]
  let C := (constant P).toReal * (size P z).toReal ^ 2
  have ht : Tendsto (fun t : ℝ => C * ‖t‖) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul
      (tendsto_id.norm : Tendsto (fun t : ℝ => ‖t‖) (𝓝 0) (𝓝 ‖(0:ℝ)‖))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [small_eventually P x z hx] with t h
  refine (mul_le_mul_of_nonneg_left (quadratic P x z hm h a y) (by positivity : 0 ≤ ‖t‖⁻¹)).trans_eq ?_
  change ‖t‖⁻¹ * (C * ‖t‖ ^ 2) = _
  by_cases hz : t = 0
  · simp [hz]
  have hn := norm_ne_zero_iff.mpr hz
  field_simp

theorem derivative_affine (hm : StripMeasure μ) (hx : size P x < 1/32)
    (a : ℝ) (y : E) (f : ℝ → ℂ) {b c : ℂ}
    (h : ∀ᶠ t : ℝ in 𝓝 0, f t =
      b + t • c + ∑' q, diagonal P (x+t • z) a y q) :
    HasDerivAt f (c + ∑' q, first P x z a y q) 0 := by
  have hl : HasDerivAt (fun t : ℝ => b + t • c) c 0 := by
    simpa using ((hasDerivAt_id' (𝕜 := ℝ) 0).smul_const c).const_add b
  exact (hl.add (derivative P x z hm hx a y)).congr_of_eventuallyEq h


/-- For degree q+2 there is always at least one background slot.
This identifies the linear symbol at the zero graph. -/
@[simp] theorem first_zero (a : ℝ) (y : E) (q : ℕ) :
    first P (0 : space μ P.L E) z a y q = 0 := by
  have h : input P 0 z q 1 = 0 := by simp [input]
  rw [first,← input_form,(GraphLinearJet.form P μ q a y).map_coord_zero 1 h,smul_zero]

theorem derivative_difference (a : ℝ) (y : E) (c : ℂ) {f g : ℝ → ℂ}
    (hf : HasDerivAt f (c + ∑' j, first P x z a y j) 0)
    (hg : HasDerivAt g (c + ∑' j, first P (0 : space μ P.L E) z a y j) 0) :
    (∑' j, first P x z a y j) = deriv f 0 - deriv g 0 := by
  rw [hf.deriv,hg.deriv]
  simp

end Gsqg.GraphDirectional

end


/-!
# Proposition 3.10, directional derivative in physical variables

The finite symbol is used at every frequency. The regularized
infinite-cutoff formula is split before differentiation so the
additional singular integral is used only off zero.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section

namespace Gsqg.GraphPhysical
open VerticalJet Compactness AnalyticGraph StarProduct GraphLinearJet
open GraphIncrement KernelAssembly KernelInfinity KernelExpansion KernelTaylor
open GraphFrequency GraphDirectional Multilinear CauchyKernel
open GraphLinear (Data)

variable {μ : Measure ℝ} {ε α c d L Q : ℝ} {p : ℝ → ℝ}
    {χ b ρ : ℝ → ℝ} {q : ℝ → ℂ}
    (x z : space μ L (domain ε))

/-- Linear superposition of real Fourier profiles at each point in the strip. -/
theorem line_real (hx : RealGraph μ x.val) (hz : RealGraph μ z.val) (t : ℝ) :
    RealGraph μ (x+t • z).val := by
  intro a y hy
  have h : synth μ (x+t • z).val a = synth μ x.val a + t • synth μ z.val a := by
    unfold synth
    simp only [Submodule.coe_add,Pi.add_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,
      smul_add,smul_comm _ t]
    rw [integral_add,integral_smul]
    · exact Push.integrable_phase (S := fun k => k) x.property.2.1 measurable_id a
    · exact (Push.integrable_phase (S := fun k => k) z.property.2.1 measurable_id a).smul t
  rw [h]
  simp only [GraphIncrement.profile,RCLike.real_smul_eq_coe_smul (K := ℂ),
    map_add,map_smul,rep_add,rep_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Complex.add_im,Complex.mul_im]
  unfold RealGraph GraphIncrement.profile at hx hz
  simp [hx a y hy,hz a y hy]

variable [SigmaFinite μ]

/-- The wave is an integrable representative on the product space.
Its linearity gives the affine formula for the integrated symbol. -/
theorem symbol_affine (hC : Controlled α c χ b)
    (hq : Continuous q) (hqb : ∀ t, ‖q t‖ ≤ Q) (hs : ∀ t ∉ domain ε, q t = 0)
    (he : ε ≤ 1/10) (a : ℝ) (y : domain ε) (t : ℝ) :
    let A := fun u : space μ L (domain ε) =>
      ∫ k, phase (k*a) * KernelExpansion.symbol α c χ b q (domain ε) (L*k) y (profile (u.val k)) ∂μ
    A (x+t • z) = A x + t • A z := by
  intro A
  let K := pair (G α c χ b) q y
  let W := fun u : space μ L (domain ε) => Function.uncurry (wave K L a y u.val)
  have hi (u) : Integrable (W u) (μ.prod strip) :=
    wave_integrable (pair_measurable hC.measurable_G hq y)
      (integrable_pair hC.integrable_G hq hqb y) u.property.2.1 L a y
  have hw (u) : A u = ∫ w, W u w ∂μ.prod strip := by
    rw [integral_prod _ (hi u)]
    exact integral_congr_ae (ae_of_all _ fun k =>
      (wave_frequency hC hq hqb hs he y.property _ L a k).symm)
  rw [hw,hw,hw,← integral_smul]
  refine Eq.trans ?_ (integral_add (hi x) ((hi z).smul t))
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [W,Function.uncurry,wave,Multilinear.delta,GraphIncrement.profile,
    Submodule.coe_add,Pi.add_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,
    RCLike.real_smul_eq_coe_smul (K := ℂ),map_add,map_smul,rep_add,rep_smul,smul_eq_mul]
  ring

omit [SigmaFinite μ] in
theorem correction_affine (h₁ : α < 1) (hL : 0 < L) (hq : Continuous q)
    (hqb : ∀ t, ‖q t‖ ≤ Q) (hx : LowFrequency μ α L x.val)
    (hz : LowFrequency μ α L z.val) (a t : ℝ) :
    let A := fun u : space μ L (domain ε) =>
      ∫ k in {0}ᶜ, phase (k*a) * correction α q (L*k) (u.val k) ∂μ
    A (x+t • z) = A x + t • A z := by
  intro A
  have hi := correction_integrable h₁ hL hq hqb x.property.1.aestronglyMeasurable hx a
  have hj := correction_integrable h₁ hL hq hqb z.property.1.aestronglyMeasurable hz a
  have hp (u : space μ L (domain ε)) (k : ℝ) :
      IntegrableOn (fun r => q r * profile (u.val k) r) (domain ε) :=
    (hq.continuousOn.mul (profile_on (u.val k))).integrableOn_compact (domain_compact ε)
  unfold A
  rw [← integral_smul]
  refine Eq.trans ?_ (integral_add hi (hj.integrable.smul t))
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  have hc : pairing q ((x+t • z).val k) = pairing q (x.val k) + t • pairing q (z.val k) := by
    unfold pairing
    rw [← integral_smul]
    refine Eq.trans ?_ (integral_add (hp x k) ((hp z k).integrable.smul t))
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    simp only [GraphIncrement.profile,Submodule.coe_add,Pi.add_apply,
      Submodule.coe_smul_of_tower,Pi.smul_apply,RCLike.real_smul_eq_coe_smul (K := ℂ),
      map_add,map_smul,rep_add,rep_smul,smul_eq_mul]
    ring
  simp only [correction,hc,
    RCLike.real_smul_eq_coe_smul (K := ℂ),smul_eq_mul]
  ring

variable (P : Data (domain ε)) (u v : space μ P.L (domain ε))

omit [SigmaFinite μ] in
theorem line_small (hu : size P u < 1/32) :
    ∀ᶠ t : ℝ in 𝓝 0, mass μ 1 0 P.L (u+t • v).val ≤ ENNReal.ofReal (1/32) := by
  filter_upwards [small_eventually P u v hu] with t ht
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num only [ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  refine le_trans ?_ ht
  unfold size mass
  rw [← lintegral_add_left' (u.property.1.aestronglyMeasurable.eNorm.fun_mul
    (Wiener.measurable_joint 1 0 P.L).aemeasurable)]
  apply lintegral_mono
  intro k
  dsimp only
  rw [← add_mul]
  exact mul_le_mul_left (eNorm_add_le _ _) _

theorem diagonal_eq (a : ℝ) (y : domain ε) (j : ℕ) :
    diagonal P u a y j = KernelExpansion.form μ P.α P.c P.χ
      (fun s => (P.p s : ℂ)) P.L a y u.val j := by
  rw [GraphDirectional.diagonal,GraphLinearJet.form_eq]
  simp only [ModeIntegral.Family.form,ModeIntegral.Family.term, GraphLinearJet.family,
    Fintype.card_fin, Pi.zero_apply, iteratedDeriv_zero,KernelExpansion.form,modeTerm,
    Multilinear.spectral,Multilinear.mode,GraphIncrement.profile]
  rfl

/-- A convenient package with the two strips in the order used in the
physical formulas. -/
abbrev data (hp : KernelProfile.Signed ε p) (h₀ : 0 < α) (h₁ : α < 1)
    (hc : 0 ≤ c) (hL : 0 ≤ L) (hχ : Measurable χ) (hχb : ∀ r, |χ r| ≤ 1) :
    Data (domain ε) where
  α := α
  c := c
  ε := ε
  L := L
  χ := χ
  p := p
  small := h₀
  upper := h₁
  positive := hc
  scale := hL
  cutoff := hχ
  bounded := hχb
  signed := hp
  shape := union_comm _ _

/-- Finite cutoff. This is the original Hamiltonian, including the
zero atom and the vertical factor in the product cutoff. -/
theorem finite (hp : KernelProfile.Signed ε p) (h₀ : 0 < α) (h₁ : α < 1)
    (hc : 0 ≤ c) (hL : 0 ≤ L) (hρ : ∀ r, |r| ≤ 1/2 → ρ r = 1)
    (hη : Measurable ρ) (hb : ∀ r, |ρ r| ≤ 1) (hs : ∀ r, 1 ≤ |r| → ρ r = 0)
    (hd : 8 ≤ d) (hm : StripMeasure μ)
    (hx : mass μ 1 0 L x.val < 1/32) (hr : RealGraph μ x.val)
    (hz : RealGraph μ z.val) (a : ℝ) (y : domain ε) :
    let C := finite_controlled h₀ h₁ hc hη hb hs hd
    let R := data hp h₀ h₁ hc hL C.measurable C.bounded
    let q := fun s => (p s : ℂ)
    let A := fun k => phase (k*a) * finiteSymbol ρ d α c q (domain ε) (L*k) y (profile (z.val k))
    HasDerivAt (fun t : ℝ => ∫ w, physical μ (finitePrimitive ρ d α c) q L a y
      (x+t • z).val w ∂slab (domain ε))
      ((∫ k, A k ∂μ) + ∑' j, first R x z a y j) 0 := by
  intro C R q A
  have H := KernelSeries.of_signed hp h₀ h₁ hc hL C.measurable C.bounded
  let B := finitePrimitive ρ d α c
  let D := fun u : space μ L (domain ε) =>
    ∫ k, phase (k*a) * finiteSymbol ρ d α c q (domain ε) (L*k) y (profile (u.val k)) ∂μ
  refine derivative_affine R x z hm hx a y _ (b :=
    (∫ w, row B q y w ∂slab (domain ε)) + D x) ?_
  filter_upwards [line_small R x z hx] with t ht
  have hs' := symbol_affine x z C H.regular.continuous H.profile_bound H.support H.upper a y t
  simp_rw [finite_symbol_eq hρ hd H.upper y.property] at hs'
  have he : D (x+t • z) = D x + t • D z := hs'
  have h := (nl_N0_finite h₀ h₁ hc hρ hη hb hs hd H.regular.continuous H.profile_bound
    H.support H.upper (space_graph hL (x+t • z)) hL ht (line_real x z hr hz t) y.property a).2.2.2
  refine h.trans ?_
  change (∫ w, row B q y w ∂slab (domain ε)) + D (x+t • z) + _ = _
  rw [he,← add_assoc]
  exact congrArg (_ + ·) (tsum_congr fun j => (diagonal_eq R (x+t • z) a y j).symm)

/-- Infinite cutoff. Only the regular part is evaluated at k = 0.
Both extra integrals use the two prescribed low-frequency conditions. -/
theorem infinite_derivative (hp : KernelProfile.Signed ε p) (h₀ : 0 < α) (h₁ : α < 1)
    (hL : 0 < L) (hm : StripMeasure μ)
    (hx : mass μ 1 0 L x.val < 1/32) (hr : RealGraph μ x.val)
    (hz : RealGraph μ z.val) (hl : LowFrequency μ α L x.val)
    (hlz : LowFrequency μ α L z.val) (a : ℝ) (y : domain ε) :
    let R := data hp h₀ h₁ (HeatKernel.coefficient_pos h₀ h₁).le hL.le
      (χ := fun _ => 1) measurable_const (by simp)
    let q := fun s => (p s : ℂ)
    let A := fun k => phase (k*a) * full α q (L*k) y (z.val k)
    HasDerivAt (fun t : ℝ => KernelAssembly.infinite μ α q L a y (x+t • z).val)
      ((∫ k in {0}ᶜ, A k ∂μ) + ∑' j, first R x z a y j) 0 := by
  intro R q A
  have C := infinite_controlled h₀ h₁
  have H := KernelSeries.of_signed hp h₀ h₁ (HeatKernel.coefficient_pos h₀ h₁).le hL.le
    (χ := fun _ => 1) measurable_const (by simp)
  let D := fun u : space μ L (domain ε) =>
    ∫ k, phase (k*a) * regular α q (L*k) y (u.val k) ∂μ
  let S := fun u : space μ L (domain ε) =>
    ∫ k in {0}ᶜ, phase (k*a) * correction α q (L*k) (u.val k) ∂μ
  have hi := (nl_N0_linear C H.regular.continuous H.profile_bound H.support H.upper y.property
    z.property.2.1 hz L a).1
  have hA : D z + S z = ∫ k in {0}ᶜ, A k ∂μ :=
    (recover_linear h₀ h₁ hL H.regular.continuous H.profile_bound z.property.1.aestronglyMeasurable
      hlz (x := a) (y := y) hi).2.2
  refine derivative_affine R x z hm hx a y _ (b := zeroTerm α q (domain ε) y + D x + S x) ?_
  filter_upwards [line_small R x z hx] with t ht
  have hd : D (x+t • z) = D x + t • D z :=
    symbol_affine x z C H.regular.continuous H.profile_bound H.support H.upper a y t
  have hs : S (x+t • z) = S x + t • S z :=
    correction_affine x z h₁ hL H.regular.continuous H.profile_bound hl hlz a t
  have h := (regular_expansion h₀ h₁ H.regular.continuous H.profile_bound H.support H.upper
    (space_graph hL.le (x+t • z)) hL.le ht (line_real x z hr hz t) y.property a).2.2.2
  rw [KernelAssembly.infinite,h,← hA]
  change zeroTerm α q (domain ε) y + D (x+t • z) +
    nonlinear μ α q L a y (x+t • z).val + S (x+t • z) = _
  have he : nonlinear μ α q L a y (x+t • z).val =
      ∑' j, diagonal R (x+t • z) a y j :=
    tsum_congr fun j => (diagonal_eq R (x+t • z) a y j).symm
  rw [hd,hs,he,smul_add]
  have shuffle (A B C D E F : ℂ) : A + (B + C) + D + (E + F) =
      A + B + E + (C + F) + D := by abel
  exact shuffle _ _ _ _ _ _

omit [SigmaFinite μ] in
theorem zero_real : RealGraph μ (0 : space μ L (domain ε)).val := by
  intro a y _
  change (profile (synth μ (0 : ℝ → Jet (domain ε) 1) a) y).im = 0
  simp [profile,synth,rep_zero]

omit [SigmaFinite μ] in
theorem zero_low : LowFrequency μ α L (0 : space μ L (domain ε)).val := by
  constructor
  · exact map_zero _
  · change IntegrableOn (fun k => |L*k| ^ (-(1-α)) *
      ‖coord (domain ε) 1 0 (0 : Jet (domain ε) 1)‖) ({0}ᶜ : Set ℝ) μ
    simp

omit [SigmaFinite μ] in
theorem zero_small : mass μ 1 0 L (0 : space μ L (domain ε)).val < 1/32 := by
  change (∫⁻ k, ‖(0 : Jet (domain ε) 1)‖ₑ * Wiener.joint 1 0 L k ∂μ) < 1/32
  rw [← ofReal_norm,norm_zero,ENNReal.ofReal_zero]
  simp only [zero_mul,lintegral_zero]
  norm_num

/-- Formula (nl:T), interpreted as the difference of directional
derivatives of the physical integral at the two graphs. -/
theorem finite_identity (hp : KernelProfile.Signed ε p) (h₀ : 0 < α) (h₁ : α < 1)
    (hc : 0 ≤ c) (hL : 0 ≤ L) (hρ : ∀ r, |r| ≤ 1/2 → ρ r = 1)
    (hη : Measurable ρ) (hb : ∀ r, |ρ r| ≤ 1) (hs : ∀ r, 1 ≤ |r| → ρ r = 0)
    (hd : 8 ≤ d) (hm : StripMeasure μ)
    (hx : mass μ 1 0 L x.val < 1/32) (hr : RealGraph μ x.val)
    (hz : RealGraph μ z.val) (a : ℝ) (y : domain ε) :
    let C := finite_controlled h₀ h₁ hc hη hb hs hd
    let R := data hp h₀ h₁ hc hL C.measurable C.bounded
    let D := fun u : space μ L (domain ε) => ∫ w, physical μ (finitePrimitive ρ d α c)
      (fun s => (p s : ℂ)) L a y u.val w ∂slab (domain ε)
    (∑' j, first R x z a y j) =
      deriv (fun t : ℝ => D (x+t • z)) 0 - deriv (fun t : ℝ => D (t • z)) 0 := by
  intro C R D
  have h := finite x z hp h₀ h₁ hc hL hρ hη hb hs hd hm hx hr hz a y
  have h' := finite 0 z hp h₀ h₁ hc hL hρ hη hb hs hd hm zero_small zero_real hz a y
  simpa only [zero_add] using derivative_difference R x z a y _ h h'

theorem infinite_identity (hp : KernelProfile.Signed ε p) (h₀ : 0 < α) (h₁ : α < 1)
    (hL : 0 < L) (hm : StripMeasure μ)
    (hx : mass μ 1 0 L x.val < 1/32) (hr : RealGraph μ x.val)
    (hz : RealGraph μ z.val) (hl : LowFrequency μ α L x.val)
    (hlz : LowFrequency μ α L z.val) (a : ℝ) (y : domain ε) :
    let R := data hp h₀ h₁ (HeatKernel.coefficient_pos h₀ h₁).le hL.le
      (χ := fun _ => 1) measurable_const (by simp)
    let D := fun u : space μ L (domain ε) =>
      KernelAssembly.infinite μ α (fun s => (p s : ℂ)) L a y u.val
    (∑' j, first R x z a y j) =
      deriv (fun t : ℝ => D (x+t • z)) 0 - deriv (fun t : ℝ => D (t • z)) 0 := by
  intro R D
  have h := infinite_derivative x z hp h₀ h₁ hL hm hx hr hz hl hlz a y
  have h' := infinite_derivative 0 z hp h₀ h₁ hL hm zero_small zero_real hz zero_low hlz a y
  simpa only [zero_add] using derivative_difference R x z a y _ h h'

end Gsqg.GraphPhysical

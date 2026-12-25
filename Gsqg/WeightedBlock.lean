module

public import Gsqg.Weighted
public import Gsqg.FrozenDerivative
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# Frozen spectrum on the weighted fronts

We start with the two even functions G₀ and Gκ of the separation. All
integral operators are constructed on the positive branch of a given
front. The only positivity and oscillation assumptions concern scalar
functions on the front, with no eigenvectors or spectral data supplied.
-/

noncomputable section

open MeasureTheory Set Filter InnerProductSpace
open scoped InnerProductSpace ComplexConjugate ComplexOrder

namespace Gsqg.WeightedBlock

open Weighted

variable (F : Front)

/-- A real kernel at one fixed frequency. In particular the constant in
the bound at positive frequency is allowed to grow as κ tends to zero. -/
structure Kernel where
  V : ℝ → ℝ
  cont : Continuous V
  even : ∀ v, V (-v) = V v

/-- s = 1 selects G⁺, s = −1 selects G⁻. -/
def M (G : Kernel) (s x y : ℝ) := G.V (x - y) + s * G.V (x + y)

lemma M_cont (G : Kernel) (s : ℝ) :
    Continuous (fun z : ℝ × ℝ => M G s z.1 z.2) :=
  (G.cont.comp (continuous_fst.sub continuous_snd)).add
    (continuous_const.mul (G.cont.comp (continuous_fst.add continuous_snd)))

lemma M_symm (G : Kernel) (s x y : ℝ) : M G s y x = M G s x y := by
  rw [M, M, ← neg_sub x y, G.even, add_comm y x]

lemma M_bound (G : Kernel) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ plus F, ∀ y ∈ plus F, |M G s x y| ≤ C := by
  have h : IsCompact (plus F ×ˢ plus F) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C,hC⟩ := h.exists_bound_of_continuousOn (M_cont G s).continuousOn
  refine ⟨max 0 C, le_max_left _ _, fun x hx y hy => ?_⟩
  exact (hC (x,y) ⟨hx,hy⟩).trans (le_max_right _ _)

def kernel (G : Kernel) (s : ℝ) : BoundedKernel F where
  M := fun z => ↑(M G s z.1 z.2)
  measurable := (Complex.continuous_ofReal.comp (M_cont G s)).measurable
  C := (M_bound F G s).choose
  nonneg := (M_bound F G s).choose_spec.1
  bound := fun x hx y hy => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (M_bound F G s).choose_spec.2 _ hx _ hy

lemma kernel_symmetric (G : Kernel) (s : ℝ) : SymmetricReal F (kernel F G s) := by
  intro x _ y _
  simp only [kernel, Complex.ofReal_im, M_symm G s x y, and_self]

def average (f : ℝ → ℝ) := ∫ y, f y * F.φ y ^ 2 ∂μ F

lemma average_const (c : ℝ) : average F (fun _ => c) = c := by
  rw [average, integral_const_mul, μ, plus, F.mass, mul_one]

lemma average_comparison {f g : ℝ → ℝ} {C : ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ y ∈ plus F, f y - g y ≤ C) : average F f - average F g ≤ C := by
  have hi (u : ℝ → ℝ) (hu : Continuous u) :
      Integrable (fun y => u y * F.φ y ^ 2) (μ F) :=
    (hu.mul (F.smooth.continuous.pow 2)).integrableOn_Icc
  conv_rhs => rw [← average_const F C]
  rw [average, average, average, ← integral_sub (hi f hf) (hi g hg)]
  refine integral_mono_ae ((hi f hf).sub (hi g hg)) ((phi_sq_integrable F).const_mul C) ?_
  filter_upwards [ae_plus F] with y hy
  simp only [← sub_mul]
  exact mul_le_mul_of_nonneg_right (h y hy) (sq_nonneg _)

lemma average_bounds {f : ℝ → ℝ} {b C : ℝ} (hf : Continuous f)
    (h : ∀ y ∈ plus F, b ≤ f y ∧ f y ≤ C) : b ≤ average F f ∧ average F f ≤ C := by
  have h1 := average_comparison F (show Continuous (fun _ : ℝ => b) from continuous_const)
    hf (C := 0) (fun y hy => sub_nonpos.mpr (h y hy).1)
  have h2 := average_comparison F hf (show Continuous (fun _ : ℝ => C) from continuous_const)
    (C := 0) (fun y hy => sub_nonpos.mpr (h y hy).2)
  rw [average_const] at h1 h2
  exact ⟨sub_nonpos.mp h1, sub_nonpos.mp h2⟩

lemma average_osc {f g : ℝ → ℝ} {C : ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ y ∈ plus F, |f y - g y| ≤ C) : |average F f - average F g| ≤ C := by
  rw [abs_sub_le_iff]
  exact ⟨average_comparison F hf hg (fun y hy => (abs_sub_le_iff.mp (h y hy)).1),
    average_comparison F hg hf (fun y hy => (abs_sub_le_iff.mp (h y hy)).2)⟩

lemma slab {x : ℝ} (hx : x ∈ plus F) : 3/4 ≤ x ∧ x ≤ 5/4 := by
  have h1 : 1 - F.ε ≤ x := hx.1
  have h2 : x ≤ 1 + F.ε := hx.2
  constructor <;> linarith [F.small.2]

lemma one_mem : (1 : ℝ) ∈ plus F := ⟨by linarith [F.small.1], by linarith [F.small.1]⟩

lemma M_right (G : Kernel) (s x : ℝ) : Continuous (M G s x) :=
  (M_cont G s).comp (continuous_const.prodMk continuous_id)

/-- U_B(x) = Bx + ∫ G₀⁻(x,y)φ(y)²dy. -/
def field (G₀ : Kernel) (B : ℝ) : Weighted.Field F where
  value := fun x => B*x + average F (M G₀ (-1) x)
  measurable := by
    have hm : Measurable (fun z : ℝ × ℝ => M G₀ (-1) z.1 z.2 * F.φ z.2 ^ 2) :=
      (M_cont G₀ (-1)).measurable.mul
        ((F.smooth.continuous.measurable.comp measurable_snd).pow_const 2)
    exact (measurable_const.mul measurable_id).add
      hm.stronglyMeasurable.integral_prod_right'.measurable
  C := |B| * (5/4) + (kernel F G₀ (-1)).C
  nonneg := add_nonneg (by positivity) (kernel F G₀ (-1)).nonneg
  bound := by
    intro x hx
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos (show 0 < x by linarith [(slab F hx).1])]
      exact mul_le_mul_of_nonneg_left (slab F hx).2 (abs_nonneg _)
    · exact abs_le.mpr (average_bounds F (M_right _ _ _)
        (fun y hy => abs_le.mp ((M_bound F G₀ (-1)).choose_spec.2 _ hx _ hy)))

lemma kernel_mass (G : Kernel) (s x : ℝ) :
    massRow F (kernel F G s) x = average F (M G s x) := rfl

lemma gamma_formula (G₀ G : Kernel) (B x : ℝ) :
    gamma F (field F G₀ B) (kernel F G (-1)) x =
      B*x + average F (fun y => M G₀ (-1) x y - M G (-1) x y) := by
  rw [gamma, kernel_mass]
  change B*x + average F (M G₀ (-1) x) - _ = _
  have hi (G : Kernel) : Integrable (fun y => M G (-1) x y * F.φ y ^ 2) (μ F) :=
    ((M_right G _ _).mul (F.smooth.continuous.pow 2)).integrableOn_Icc
  simp only [average, sub_mul]
  rw [integral_sub (hi G₀) (hi G), add_sub_assoc]

/-- Frozen frequency and shear together with the two kernels. -/
structure Data where
  α : ℝ
  κ : ℝ
  B : ℝ
  hα : 0 < α ∧ α < 1
  hk : 0 < κ
  hB : 0 ≤ B
  G₀ : Kernel
  G : Kernel

variable (P : Data)

def low := min 1 (P.κ ^ (1 + P.α))
def θ := P.B + low P

lemma low_pos : 0 < low P := lt_min zero_lt_one (Real.rpow_pos_of_pos P.hk _)
lemma θ_pos : 0 < θ P := add_pos_of_nonneg_of_pos P.hB (low_pos P)

def U := field F P.G₀ P.B
def T (s : ℝ) := operator F (kernel F P.G s)
def K := difference F (U F P) (kernel F P.G (-1))
def D := difference F (U F P) (kernel F P.G 1)
def m := sInf (spectrum ℝ (D F P))
def sandwich {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (K D : E →L[ℂ] E) := CFC.sqrt K ∘L D ∘L CFC.sqrt K
def Hblock := sandwich (K F P) (D F P)
def Ablock := Coercivity.generator (K F P) (D F P) (-Complex.I * P.κ)

lemma K_sa : IsSelfAdjoint (K F P) :=
  difference_selfAdjoint F _ _ (real_symmetry F _ (kernel_symmetric F P.G (-1)))

lemma D_sa : IsSelfAdjoint (D F P) :=
  difference_selfAdjoint F _ _ (real_symmetry F _ (kernel_symmetric F P.G 1))

lemma D_symm : (D F P).toLinearMap.IsSymmetric :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (D_sa F P)

/-- Inputs on E₊², preceding the operator estimates in 2.2. No K, D, or
spectral quantities are part of these bounds. Constants d and c control
the lower bounds for the background and the difference kernel respectively. -/
structure Bounds (d c C δ : ℝ) : Prop where
  hd : 0 < d
  hc : 0 < c
  dc : 4*d ≤ 3/4
  cc : c ≤ 3/4
  hC : 5/4 ≤ C
  thin : F.ε ≤ δ
  small : δ ≤ d
  base : ∀ x ∈ plus F, ∀ y ∈ plus F, 4*d ≤ M P.G₀ (-1) x y
  nonnegative : ∀ x ∈ plus F, ∀ y ∈ plus F, 0 ≤ M P.G (-1) x y
  oscillation₀ : ∀ x ∈ plus F, ∀ y ∈ plus F, |M P.G₀ (-1) x y - M P.G₀ (-1) 1 y| ≤ δ
  oscillation : ∀ x ∈ plus F, ∀ y ∈ plus F, |M P.G 1 x y - M P.G 1 1 y| ≤ δ
  decay : ∀ x ∈ plus F, ∀ y ∈ plus F,
    c * low P ≤ M P.G₀ (-1) x y - M P.G (-1) x y ∧
    M P.G₀ (-1) x y - M P.G (-1) x y ≤ C * low P

variable {d c C δ : ℝ} (h : Bounds F P d c C δ)

include h

lemma U_lower (x : ℝ) (hx : x ∈ plus F) : 4*d * (1 + P.B) ≤ (U F P).value x := by
  have he := average_comparison F (show Continuous (fun _ : ℝ => 4*d) from continuous_const)
    (M_right P.G₀ (-1) x) (C := 0) (fun y hy => sub_nonpos.mpr (h.base x hx y hy))
  rw [average_const] at he
  change _ ≤ P.B*x + average F (M P.G₀ (-1) x)
  nlinarith [mul_le_mul_of_nonneg_left (h.dc.trans (slab F hx).1) P.hB]

lemma U_oscillation (x : ℝ) (hx : x ∈ plus F) :
    |(U F P).value x - (U F P).value 1| ≤ δ * (1 + P.B) := by
  have he := average_osc F (M_right P.G₀ (-1) x) (M_right P.G₀ (-1) 1)
    (h.oscillation₀ x hx)
  have hx' : |x-1| ≤ F.ε :=
    abs_le.mpr ⟨by linarith [show 1 - F.ε ≤ x from hx.1],
      by linarith [show x ≤ 1 + F.ε from hx.2]⟩
  change |P.B*x + average F (M P.G₀ (-1) x) -
    (P.B*1 + average F (M P.G₀ (-1) 1))| ≤ _
  rw [add_sub_add_comm, ← mul_sub]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg P.hB]
  linarith [mul_le_mul_of_nonneg_left (hx'.trans h.thin) P.hB]

lemma gamma_bounds (x : ℝ) (hx : x ∈ plus F) :
    c * θ P ≤ gamma F (U F P) (kernel F P.G (-1)) x ∧
    gamma F (U F P) (kernel F P.G (-1)) x ≤ C * θ P := by
  rw [U, gamma_formula, θ]
  have he := average_bounds F ((M_right P.G₀ (-1) x).sub (M_right P.G (-1) x))
    (h.decay x hx)
  simp only [Pi.sub_def] at he
  constructor
  · nlinarith [he.1, mul_le_mul_of_nonneg_left (h.cc.trans (slab F hx).1) P.hB]
  · nlinarith [he.2, mul_le_mul_of_nonneg_left ((slab F hx).2.trans h.hC) P.hB]

lemma T_bound : ‖Coercivity.cut (profile F) ∘L T F P 1‖ ≤ δ := by
  refine cut_operator_le F _ (F.small.1.le.trans h.thin) ?_
  intro x hx y hy
  simp only [kernel, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact h.oscillation x hx y hy

theorem D_gap : Coercivity.Gap (D F P) (innerSL ℂ (profile F)) (3*d*(1+P.B)) :=
  Coercivity.rankOne_gap (profile F) P.hB h.small h.hd.le (mult_lower F _ (U_lower F P h))
    (T_bound F P h)

theorem K_lower (f : H F) : c * θ P * ‖f‖ ^ 2 ≤ Coercivity.form (K F P) f := by
  have he := dirichlet_lower F (U F P) _ (kernel_symmetric F P.G (-1))
    (a := 0) (b := c * θ P) h.nonnegative (fun x hx => (gamma_bounds F P h x hx).1) f
  rwa [zero_mul, zero_add] at he

theorem K_nonneg : 0 ≤ K F P := by
  refine ContinuousLinearMap.nonneg_iff_isPositive.mpr
    ((ContinuousLinearMap.isPositive_iff_complex _).mpr ?_)
  have hs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (K_sa F P)
  intro f
  have he : ⟪K F P f, f⟫_ℂ = ⟪f, K F P f⟫_ℂ := hs _ _
  rw [he]
  have him : (⟪f, K F P f⟫_ℂ).im = 0 := by
    have hconj := inner_conj_symm (𝕜 := ℂ) f (K F P f)
    rw [he] at hconj
    have hi := congrArg Complex.im hconj
    rw [Complex.conj_im] at hi
    linarith
  constructor
  · apply Complex.ext <;> simp [him]
  · exact (mul_nonneg (mul_pos h.hc (θ_pos P)).le (sq_nonneg _)).trans (K_lower F P h f)

theorem K_unit : IsUnit (K F P) :=
  Coercivity.unit_of_lower (mul_pos h.hc (θ_pos P)) (K_lower F P h)

theorem K_small : Coercivity.form (K F P) (profile F) ≤ C * θ P :=
  (K_profile_bounds F (U F P) _ (kernel_symmetric F P.G (-1)) (gamma_bounds F P h)).2

omit h

section RealModes

lemma star_ae (f : H F) : ∀ᵐ x ∂μ F, star f x = conj (f x) := Lp.coeFn_star f

lemma profile_real : star (profile F) = profile F := by
  apply Lp.ext
  filter_upwards [star_ae F (profile F), profile_ae F] with x hx hu
  rw [hx, hu, Complex.conj_ofReal]

lemma star_scalar (r : ℝ) (f : H F) : star ((r : ℂ) • f) = (r : ℂ) • star f := by
  apply Lp.ext
  filter_upwards [star_ae F ((r : ℂ) • f), Lp.coeFn_smul (r : ℂ) f,
    Lp.coeFn_smul (r : ℂ) (star f), star_ae F f] with x hx hf hg he
  rw [hx, hf, hg, Pi.smul_apply, Pi.smul_apply, he, smul_eq_mul, smul_eq_mul,
    map_mul, Complex.conj_ofReal]

lemma star_inner (f g : H F) : ⟪star f, star g⟫_ℂ = conj ⟪f,g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [star_ae F f, star_ae F g] with x hx hy
  simp only [hx, hy, RCLike.inner_apply, map_mul]

lemma star_mult (V : Weighted.Field F) (f : H F) : star (mult F V f) = mult F V (star f) := by
  apply Lp.ext
  filter_upwards [star_ae F (mult F V f), mult_ae F V f,
    mult_ae F V (star f), star_ae F f] with x hx hf hg he
  rw [hx, hf, hg, he, map_mul, Complex.conj_ofReal]

lemma star_row (s x : ℝ) (f : H F) :
    conj (row F (kernel F P.G s) f x) = row F (kernel F P.G s) (star f) x := by
  rw [row, row, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [star_ae F f] with y hy
  simp only [kernel, hy, mulProfile, map_mul, Complex.conj_ofReal]

lemma star_T (s : ℝ) (f : H F) : star (T F P s f) = T F P s (star f) := by
  apply Lp.ext
  unfold T
  filter_upwards [star_ae F (operator F (kernel F P.G s) f),
    operator_ae F (kernel F P.G s) f, operator_ae F (kernel F P.G s) (star f)] with x hx hf hg
  rw [hx, hf, hg, mulProfile, mulProfile, map_mul, Complex.conj_ofReal, star_row]

lemma star_sub_H (f g : H F) : star (f-g) = star f - star g := by
  apply Lp.ext
  filter_upwards [star_ae F (f-g), star_ae F f, star_ae F g, Lp.coeFn_sub f g,
    Lp.coeFn_sub (star f) (star g)] with x hs hf hg ht hu
  simp only [hs, hu, ht, Pi.sub_apply, hf, hg, map_sub]

lemma star_K (f : H F) : star (K F P f) = K F P (star f) := by
  change star (mult F (U F P) f - T F P (-1) f) = _
  rw [star_sub_H, star_mult, star_T]
  rfl

lemma star_D (f : H F) : star (D F P f) = D F P (star f) := by
  change star (mult F (U F P) f - T F P 1 f) = _
  rw [star_sub_H, star_mult, star_T]
  rfl

def IsReal (f : H F) : Prop := ∀ᵐ x ∂μ F, (f x).im = 0

lemma isReal_of_star {f : H F} (hstar : star f = f) : IsReal F f := by
  filter_upwards [star_ae F f] with x hx
  rw [hstar] at hx
  have hi := congrArg Complex.im hx
  rw [Complex.conj_im] at hi
  linarith

/-- Phase-fixed real eigenvectors in (fr:xieta). -/
def RealPair (τ : ℝ) (p : H F × H F) : Prop :=
  Coercivity.IsMode (K F P) (D F P) (profile F) (-τ^2) p ∧ IsReal F p.1 ∧ IsReal F p.2

include h in
theorem unique_real_pair {τ : ℝ} (ht : 0 < τ)
    (hts : ((-τ^2 : ℝ) : ℂ) ∈ spectrum ℂ (Hblock F P)) : ∃! p, RealPair F P τ p := by
  have hg : 0 < 3*d*(1+P.B) := by have := h.hd; have := P.hB; positivity
  have he := Coercivity.unique_mode (K_nonneg F P h) (mul_pos h.hc (θ_pos P))
    (K_lower F P h) (D_symm F P) (D_gap F P h) hg (neg_neg_of_pos (pow_pos ht 2)) hts
  obtain ⟨p,hp⟩ := he.exists
  have hreal := Coercivity.mode_real he hp star (profile_real F) (star_scalar F _)
    (star_inner F) (star_K F P) (star_D F P)
  exact ⟨p, ⟨hp, isReal_of_star F hreal.1, isReal_of_star F hreal.2⟩,
    fun _ hq => he.unique hq.1 hp⟩

end RealModes

/-- All the spectral conclusions at a single unstable frequency, with
quantitative constants inherited from the pointwise input bounds. -/
structure Unstable (d c C τ : ℝ) : Prop where
  positive : 0 < τ
  low_spectrum : ∀ s : ℝ, s < 3*d*(1+P.B)*(c*θ P) →
    ((s : ℂ) ∈ spectrum ℂ (Hblock F P) ↔ s = -τ^2)
  simple : ∃ v : H F, v ≠ 0 ∧ Hblock F P v = ((-τ^2 : ℝ) : ℂ) • v ∧
    (∀ y, Hblock F P y = ((-τ^2 : ℝ) : ℂ) • y → ∃ q : ℂ, y = q • v) ∧
    Coercivity.Gap (Hblock F P) (innerSL ℂ v) (3*d*(1+P.B)*(c*θ P))
  full : ∀ z : ℂ, z ∈ spectrum ℂ (Ablock F P) ↔
    (z = P.κ * (τ : ℂ) ∨ z = -(P.κ * (τ : ℂ))) ∨
    ∃ s : ℝ, 0 < s ∧ (s : ℂ) ∈ spectrum ℂ (Hblock F P) ∧
      (z = (P.κ : ℂ) * (Complex.I * Real.sqrt s) ∨
       z = -((P.κ : ℂ) * (Complex.I * Real.sqrt s)))
  real : ∀ z : ℝ, (z : ℂ) ∈ spectrum ℂ (Ablock F P) ↔ z = P.κ * τ ∨ z = -(P.κ * τ)
  algebraic : ∀ z : ℝ, (z : ℂ) ∈ spectrum ℂ (Ablock F P) →
    ∃ w : H F × H F, w ≠ 0 ∧ Ablock F P w = (z : ℂ) • w ∧
      ∀ (n : ℕ) (y : H F × H F), ((Ablock F P - (z : ℂ) • 1) ^ n) y = 0 →
        ∃ q : ℂ, y = q • w
  lower : c * |m F P| * θ P ≤ τ^2
  upper : τ^2 ≤ 2*C * |m F P| * θ P
  mode : ∃! p, RealPair F P τ p

include h in
/-- Lemma 2.5(i), (ii), and the phase fixing and uniqueness in (iii). -/
theorem spectrum_of_negative (hm : m F P < 0) : ∃ τ, Unstable F P d c C τ := by
  have he := mult_oscillation F (U F P) (U_oscillation F P h) (profile F)
  rw [unit, mul_one] at he
  obtain ⟨τ,ht,hl,hs,hfull,hr,ha,hlo,hhi⟩ :=
    Coercivity.rankOne_spectrum P.hk (unit F) P.hB h.hd h.small
      (mult_lower F (U F P) (U_lower F P h)) he (T_bound F P h)
      (K_nonneg F P h) (mul_pos h.hc (θ_pos P)) (K_lower F P h) (D_symm F P) hm
  refine ⟨τ,ht,hl,hs,hfull,hr,ha,?_,?_,?_⟩
  · rw [mul_right_comm]
    exact hlo
  · refine hhi.trans ?_
    change 2 * Coercivity.form (K F P) (profile F) * |m F P| ≤ _
    rw [show 2*C * |m F P| * θ P = 2 * (C * θ P) * |m F P| by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (K_small F P h)
      (by norm_num)) (abs_nonneg _)
  · apply unique_real_pair F P h ht
    have hg : 0 < 3 * d * (1 + P.B) * (c * θ P) := by
      have := P.hB
      have := h.hd
      exact mul_pos (by positivity) (mul_pos h.hc (θ_pos P))
    exact (hl _ ((neg_neg_of_pos (pow_pos ht 2)).trans hg)).mpr rfl

section Physical

/-- Physical inputs for (fr:eq), separating them from the device constants. -/
structure Regime where
  α : ℝ
  κ : ℝ
  B : ℝ
  hα : 0 < α
  h1 : α < 1
  hk : 0 < κ
  hB : 0 ≤ B

variable (r : Regime)

def physicalKernel {k : ℝ} (hk : 0 ≤ k) : Kernel :=
  ⟨FrozenKernel.G r.α k, FrozenKernel.G_continuous r.hα r.h1 hk,
    FrozenKernel.G_even r.α k⟩

def physical : Data :=
  ⟨r.α, r.κ, r.B, ⟨r.hα,r.h1⟩, r.hk, r.hB, physicalKernel r (le_refl 0),
    physicalKernel r r.hk.le⟩

def d₀ (α : ℝ) := min (3/16) ((FrozenKernel.G α 0 (1/2) - FrozenKernel.G α 0 (3/2)) / 4)
def D₀ (α : ℝ) := FrozenKernel.G α 0 0 - FrozenKernel.G α 0 3
def error (α ε : ℝ) := ε + 2 * FrozenKernel.C α * ε ^ (1-α)

lemma d₀_pos {α : ℝ} (ha : 0 < α) (h1 : α < 1) : 0 < d₀ α := by
  have hx := FrozenKernel.G_strictAntiOn ha h1 (le_refl 0)
    (show (1/2 : ℝ) ∈ Ici 0 by norm_num) (show (3/2 : ℝ) ∈ Ici 0 by norm_num) (by norm_num)
  exact lt_min (by norm_num) (div_pos (sub_pos.mpr hx) (by norm_num))

lemma separation {x y : ℝ} (hx : x ∈ plus F) (hy : y ∈ plus F) :
    |x-y| ≤ 1/2 ∧ 3/2 ≤ x+y ∧ x+y ≤ 5/2 := by
  obtain ⟨hx₁,hx₂⟩ := slab F hx
  obtain ⟨hy₁,hy₂⟩ := slab F hy
  rw [abs_le]
  constructor <;> constructor <;> linarith

lemma minus_eq {k : ℝ} (hk : 0 ≤ k) (x y : ℝ) :
    M (physicalKernel r hk) (-1) x y =
      FrozenKernel.G r.α k |x-y| - FrozenKernel.G r.α k (x+y) := by
  simp [M, physicalKernel, FrozenKernel.G_abs, sub_eq_add_neg]

lemma minus_bounds {k x y : ℝ} (hk : 0 ≤ k) (hx : x ∈ plus F) (hy : y ∈ plus F) :
    0 ≤ M (physicalKernel r hk) (-1) x y ∧
    M (physicalKernel r hk) (-1) x y ≤ M (physical r).G₀ (-1) x y := by
  have hw := separation F hx hy
  have hv : |x-y| ≤ x+y := by linarith [hw.1, hw.2.1]
  change _ ∧ _ ≤ M (physicalKernel r (le_refl 0)) (-1) x y
  rw [minus_eq, minus_eq]
  exact ⟨sub_nonneg.mpr (FrozenKernel.G_antitoneOn r.hα r.h1 hk
    (mem_Ici.mpr (abs_nonneg _)) (mem_Ici.mpr ((abs_nonneg _).trans hv)) hv),
    FrozenKernel.G_diff_antitone r.hα r.h1 (abs_nonneg _) hv
      (mem_Ici.mpr (le_refl 0)) (mem_Ici.mpr hk) hk⟩

lemma base_bounds {x y : ℝ} (hx : x ∈ plus F) (hy : y ∈ plus F) :
    4*d₀ r.α ≤ M (physical r).G₀ (-1) x y ∧
    M (physical r).G₀ (-1) x y ≤ D₀ r.α := by
  have hw := separation F hx hy
  have ha := FrozenKernel.G_antitoneOn r.hα r.h1 (le_refl 0)
  have hs : 0 ≤ x+y := by linarith [hw.2.1]
  have h₀ := ha (mem_Ici.mpr (le_refl 0)) (mem_Ici.mpr (abs_nonneg (x-y))) (abs_nonneg _)
  have h₁ := ha (mem_Ici.mpr (abs_nonneg _)) (show (1/2 : ℝ) ∈ Ici 0 by norm_num) hw.1
  have h₂ := ha (show (3/2 : ℝ) ∈ Ici 0 by norm_num) (mem_Ici.mpr hs) hw.2.1
  have h₃ := ha (mem_Ici.mpr hs) (show (3 : ℝ) ∈ Ici 0 by norm_num) (by linarith [hw.2.2])
  simp only [physical, minus_eq, D₀, d₀]
  constructor
  · linarith [min_le_right (3/16 : ℝ)
      ((FrozenKernel.G r.α 0 (1/2) - FrozenKernel.G r.α 0 (3/2)) / 4)]
  · linarith

lemma thin_error : F.ε ≤ error r.α F.ε := by
  have := F.small.1
  have := FrozenKernel.C_pos r.hα r.h1
  exact le_add_of_nonneg_right (by positivity)

lemma oscillation {k s x : ℝ} (hk : 0 ≤ k) (hs : |s| ≤ 1) (hx : x ∈ plus F) (y : ℝ) :
    |M (physicalKernel r hk) s x y - M (physicalKernel r hk) s 1 y| ≤ error r.α F.ε := by
  have he : |x-1| ≤ F.ε := abs_le.mpr ⟨by linarith [show 1 - F.ε ≤ x from hx.1],
    by linarith [show x ≤ 1 + F.ε from hx.2]⟩
  have hp := Real.rpow_le_rpow (abs_nonneg _) he (sub_nonneg.mpr r.h1.le)
  have h (v w : ℝ) (hv : v-w = x-1) :
      |FrozenKernel.G r.α k v - FrozenKernel.G r.α k w| ≤
        FrozenKernel.C r.α * F.ε ^ (1-r.α) := by
    refine (FrozenKernel.G_holder r.hα r.h1 hk v w).trans ?_
    rw [hv]
    exact mul_le_mul_of_nonneg_left hp (FrozenKernel.C_pos r.hα r.h1).le
  simp only [M, physicalKernel, add_sub_add_comm, ← mul_sub]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  have h' := mul_le_mul_of_nonneg_right hs (abs_nonneg
    (FrozenKernel.G r.α k (x+y) - FrozenKernel.G r.α k (1+y)))
  unfold error
  linarith [h (x-y) (1-y) (by ring), h (x+y) (1+y) (by ring), F.small.1]

/-- The thinness imposed when picking the profile is possible independently
of shear, frequency, and the shape of the bump. -/
theorem admissible_thickness {α : ℝ} (ha : 0 < α) (h1 : α < 1) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1/4 ∧ ∀ ε ∈ Ioc (0 : ℝ) a, error α ε ≤ d₀ α := by
  have hc : Continuous (error α) := continuous_id.add
    (continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr (sub_nonneg.mpr h1.le))))
  have h0 : error α 0 = 0 := by simp [error, Real.zero_rpow (sub_pos.mpr h1).ne']
  have hm := hc.continuousAt (x := 0) (gt_mem_nhds (show error α 0 < d₀ α by
    rw [h0]; exact d₀_pos ha h1))
  obtain ⟨η,hη,hη'⟩ := Metric.mem_nhds_iff.mp hm
  refine ⟨min (1/4) (η/2), lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
  intro ε he
  have hε : ε < η := by linarith [he.2.trans (min_le_right _ _)]
  have hi : ε ∈ Metric.ball (0 : ℝ) η := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg he.1.le]
    exact hε
  exact (show error α ε < d₀ α from hη' hi).le

/-- The only derivative input needed for the frozen spectral calculation. -/
def CorrectionBounds (α c₁ C₁ : ℝ) : Prop :=
  ∀ k v : ℝ, 0 < k → 0 ≤ v → v ≤ 3 →
    c₁ * min 1 (k ^ (1+α)) * v ≤ -deriv (FrozenKernel.R α k) v ∧
    -deriv (FrozenKernel.R α k) v ≤ C₁ * k ^ (1+α) * v

variable {c₁ C₁ : ℝ}

lemma correction_slope (hc : 0 < c₁) (hC : 0 < C₁)
    (hr : Differentiable ℝ (FrozenKernel.R r.α r.κ)) (hd : CorrectionBounds r.α c₁ C₁)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 3) :
    c₁ * low (physical r) * a * (b-a) ≤ FrozenKernel.R r.α r.κ a - FrozenKernel.R r.α r.κ b ∧
    FrozenKernel.R r.α r.κ a - FrozenKernel.R r.α r.κ b ≤ C₁ * r.κ ^ (1+r.α) * 3 * (b-a) := by
  obtain ⟨v,hv,hv'⟩ := exists_deriv_eq_slope (FrozenKernel.R r.α r.κ) hab
    hr.continuous.continuousOn hr.differentiableOn
  have he : -deriv (FrozenKernel.R r.α r.κ) v * (b-a) =
      FrozenKernel.R r.α r.κ a - FrozenKernel.R r.α r.κ b := by
    rw [neg_mul, hv', div_mul_cancel₀ _ (sub_pos.mpr hab).ne', neg_sub]
  have hle := hv.2.le.trans hb
  obtain ⟨hl,hu⟩ := hd r.κ v r.hk (ha.trans hv.1.le) hle
  rw [← he]
  refine ⟨mul_le_mul_of_nonneg_right (le_trans ?_ hl) (sub_nonneg.mpr hab.le),
    mul_le_mul_of_nonneg_right (hu.trans ?_) (sub_nonneg.mpr hab.le)⟩
  · exact mul_le_mul_of_nonneg_left hv.1.le (mul_pos hc (low_pos (physical r))).le
  · exact mul_le_mul_of_nonneg_left hle (mul_pos hC (Real.rpow_pos_of_pos r.hk _)).le

def c₀ (c₁ : ℝ) := min (3/4) (c₁/2)
def C₀ (α C₁ : ℝ) := max (5/4) (max (D₀ α) (C₁ * 9))

lemma decay_bounds (hc : 0 < c₁) (hC : 0 < C₁)
    (hr : Differentiable ℝ (FrozenKernel.R r.α r.κ)) (hd : CorrectionBounds r.α c₁ C₁)
    (x : ℝ) (hx : x ∈ plus F) (y : ℝ) (hy : y ∈ plus F) :
    let P := physical r
    c₀ c₁ * low P ≤ M P.G₀ (-1) x y - M P.G (-1) x y ∧
      M P.G₀ (-1) x y - M P.G (-1) x y ≤ C₀ r.α C₁ * low P := by
  intro P
  let a := |x-y|
  let b := x+y
  have ha : 0 ≤ a := abs_nonneg _
  have hab : a ≤ 1/2 ∧ 3/2 ≤ b ∧ b ≤ 5/2 := separation F hx hy
  have hb : b ≤ 3 := by linarith [hab.2.2]
  have he : M P.G₀ (-1) x y - M P.G (-1) x y =
      FrozenKernel.R r.α r.κ a - FrozenKernel.R r.α r.κ b := by
    simp only [P, physical, minus_eq, FrozenKernel.R, a, b]
    ring
  have hp := low_pos P
  constructor
  · have h₁ := (correction_slope r hc hC hr hd ha (b := 1) (by linarith [hab.1])
      (by norm_num)).1
    have h₂ := (correction_slope r hc hC hr hd zero_le_one (b := b)
      (by linarith [hab.2.1]) hb).1
    have h₁' := (mul_nonneg (mul_nonneg (mul_pos hc hp).le ha)
      (show 0 ≤ 1-a by linarith [hab.1])).trans h₁
    have h₂' := (mul_le_mul_of_nonneg_left (show (1/2 : ℝ) ≤ b - 1 by linarith [hab.2.1])
      (mul_nonneg (mul_pos hc hp).le zero_le_one)).trans h₂
    rw [he]
    refine le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hp.le) ?_
    linarith
  · by_cases hk : 1 ≤ r.κ ^ (1+r.α)
    · have he' : low P = 1 := min_eq_left hk
      rw [he', mul_one]
      refine le_trans (sub_le_self _ (minus_bounds F r r.hk.le hx hy).1) ?_
      exact (base_bounds F r hx hy).2.trans ((le_max_left _ _).trans (le_max_right _ _))
    · have he' : low P = r.κ ^ (1+r.α) := min_eq_right (le_of_not_ge hk)
      have h₃ := (correction_slope r hc hC hr hd ha (b := b)
        (by linarith [hab.1,hab.2.1]) hb).2
      have h₃' := h₃.trans (mul_le_mul_of_nonneg_left (show b-a ≤ 3 by linarith)
        (mul_nonneg (mul_pos hC (Real.rpow_pos_of_pos r.hk _)).le (by norm_num)))
      rw [he]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) hp.le)
      rw [he']
      linarith

theorem physical_bounds (hc : 0 < c₁) (hC : 0 < C₁)
    (hr : Differentiable ℝ (FrozenKernel.R r.α r.κ)) (hd : CorrectionBounds r.α c₁ C₁)
    (hε : error r.α F.ε ≤ d₀ r.α) :
    Bounds F (physical r) (d₀ r.α) (c₀ c₁) (C₀ r.α C₁) (error r.α F.ε) := by
  refine ⟨d₀_pos r.hα r.h1, lt_min (by norm_num) (by positivity), ?_,
    min_le_left _ _, le_max_left _ _, thin_error F r, hε,
    fun _ hx _ hy => (base_bounds F r hx hy).1,
    fun _ hx _ hy => (minus_bounds F r r.hk.le hx hy).1,
    fun _ hx y _ => oscillation F r (le_refl 0) (s := -1) (by norm_num) hx y,
    fun _ hx y _ => oscillation F r r.hk.le (s := 1) (by norm_num) hx y,
    decay_bounds F r hc hC hr hd⟩
  unfold d₀
  linarith [min_le_left (3/16 : ℝ)
    ((FrozenKernel.G r.α 0 (1/2) - FrozenKernel.G r.α 0 (3/2)) / 4)]

lemma inf_negative {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {L : E →L[ℂ] E} (hs : IsSelfAdjoint L) {f : E} (hf : Coercivity.form L f < 0) :
    sInf (spectrum ℝ L) < 0 := by
  have hn : ¬ 0 ≤ L := fun h0 => hf.not_ge
    ((ContinuousLinearMap.nonneg_iff_isPositive.mp h0).re_inner_nonneg_right f)
  rw [StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) L hs] at hn
  push Not at hn
  obtain ⟨x,hx,hx'⟩ := hn
  exact (csInf_le (spectrum.isCompact ℝ L).bddBelow hx).trans_lt hx'

/-- A profile test avoids any appeal to a preexisting unstable eigenpair. -/
theorem m_negative_of_test (f : H F) (hf : Coercivity.form (D F P) f < 0) : m F P < 0 :=
  inf_negative (D_sa F P) hf

/-- The zero-mode row is bounded, whereas Gκ⁺ is bounded below by
2Gκ(3). This is the small-frequency side of (fr:mbounds). -/
theorem m_negative (hfreq : 5/4*r.B + D₀ r.α < 2*FrozenKernel.G r.α r.κ 3) :
    m F (physical r) < 0 := by
  let A := kernel F (physical r).G 1
  let V := U F (physical r)
  let L := 5/4*r.B + D₀ r.α - 2*FrozenKernel.G r.α r.κ 3
  have hL : L < 0 := sub_neg.mpr hfreq
  have hbound (x : ℝ) (hx : x ∈ plus F) : gamma F V A x ≤ L := by
    have hplus (y : ℝ) (hy : y ∈ plus F) : 2 * FrozenKernel.G r.α r.κ 3 ≤
        M (physical r).G 1 x y := by
      have hs := separation F hx hy
      have ha := FrozenKernel.G_antitoneOn r.hα r.h1 r.hk.le
      have ht := ha (mem_Ici.mpr (abs_nonneg (x-y))) (show (3:ℝ) ∈ Ici 0 by norm_num)
        (by linarith [hs.1])
      have ht' := ha (show x+y ∈ Ici 0 from by rw [mem_Ici]; linarith [hs.2.1])
        (show (3:ℝ) ∈ Ici 0 by norm_num) (by linarith [hs.2.2])
      rw [FrozenKernel.G_abs] at ht
      simp only [M, physical, physicalKernel, one_mul]
      linarith
    have he := average_comparison F (M_right (physical r).G₀ (-1) x) (M_right (physical r).G 1 x)
      (C := D₀ r.α - 2*FrozenKernel.G r.α r.κ 3) (fun y hy =>
        sub_le_sub (base_bounds F r hx hy).2 (hplus y hy))
    change r.B*x + average F (M (physical r).G₀ (-1) x) -
      average F (M (physical r).G 1 x) ≤ _
    unfold L
    linarith [mul_le_mul_of_nonneg_left (slab F hx).2 r.hB]
  apply m_negative_of_test F _ (profile F)
  let u := profile F
  have hu : ‖u‖ = 1 := unit F
  have he : Coercivity.form (D F (physical r)) u =
      ∫ x, gamma F V A x * ‖u x‖ ^ 2 ∂μ F := by
    change RCLike.re ⟪u, difference F V A u⟫_ℂ = _
    rw [L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) _ _)]
    apply integral_congr_ae
    filter_upwards [K_profile F V A (kernel_symmetric F _ _)] with x hx
    change difference F V A u x = (gamma F V A x : ℂ) * u x at hx
    rw [hx, ← smul_eq_mul, inner_smul_right, RCLike.re_eq_complex_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact congrArg (gamma F V A x * ·) (norm_sq_eq_re_inner (𝕜 := ℂ) (u x)).symm
  change Coercivity.form (D F (physical r)) u < 0
  rw [he]
  refine lt_of_le_of_lt ?_ hL
  have hconst : (∫ x, L * ‖u x‖ ^ 2 ∂μ F) = L := by
    rw [integral_const_mul, ← norm_sq_integral, hu]
    ring
  refine le_trans ?_ hconst.le
  apply integral_mono_ae (gamma_integrable F V A _) ((sq_integrable F _).const_mul L)
  filter_upwards [ae_plus F] with x hx using
    mul_le_mul_of_nonneg_right (hbound x hx) (sq_nonneg _)

open scoped Topology

theorem low_frequency {α B : ℝ} (ha : 0 < α) (h1 : α < 1) :
    ∀ᶠ k : ℝ in 𝓝[>] 0, 5/4 * B + D₀ α < 2*FrozenKernel.G α k 3 := by
  let L := (5/4 * B + D₀ α)/2 + FrozenKernel.C α * |(3:ℝ)-0| ^ (1-α)
  have h := (tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr h1)).eventually
    (eventually_gt_atTop (L / FrozenKernel.g α))
  filter_upwards [h, self_mem_nhdsWithin] with k hk hk'
  have hpos : 0 < k := hk'
  have hl := (div_lt_iff₀ (FrozenKernel.g_pos h1)).mp hk
  have he := (abs_le.mp (FrozenKernel.G_holder ha h1 hpos.le 3 0)).1
  rw [FrozenKernel.G_zero h1 hpos] at he
  change L < k ^ (α-1) * FrozenKernel.g α at hl
  rw [mul_comm] at hl
  unfold L at hl
  have aux {x y z w : ℝ} (ha : x/2 + y < z) (hb : -y ≤ w-z) : x < 2*w := by linarith
  exact aux hl he

/-- Uniform constants for all fronts of admissible thickness, all
nonnegative shears, and all positive frequencies of a fixed exponent. -/
theorem uniform_bounds {α : ℝ} (ha : 0 < α) (h1 : α < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ F : Front, error α F.ε ≤ d₀ α →
      ∀ r : Regime, r.α = α →
        Bounds F (physical r) (d₀ α) c C (error α F.ε) := by
  obtain ⟨a,b,ha',hb',hR⟩ := FrozenKernel.R_bounds ha h1
  refine ⟨c₀ a, C₀ α b, lt_min (by norm_num) (by positivity),
    lt_of_lt_of_le (by norm_num : (0:ℝ) < 5/4) (le_max_left _ _), ?_⟩
  intro F he r hr
  subst α
  exact physical_bounds F r ha' hb'
    ((FrozenKernel.R_C1 r.hα r.h1 r.hk).differentiable one_ne_zero) hR he

/-- Lemma 2.5(i)–(ii) and phase-fixed real modes for the gSQG kernel.
There are no remaining operator bounds in the hypotheses. -/
theorem physical_spectrum {α : ℝ} (ha : 0 < α) (h1 : α < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ F : Front, error α F.ε ≤ d₀ α →
      ∀ r : Regime, r.α = α → m F (physical r) < 0 →
        ∃ τ, Unstable F (physical r) (d₀ α) c C τ := by
  obtain ⟨a,b,ha',hb',hR⟩ := uniform_bounds ha h1
  exact ⟨a,b,ha',hb',fun F he r hr => spectrum_of_negative F _ (hR F he r hr)⟩

/-- The unstable regime is nonempty at each shear and each exponent. -/
theorem unstable_front {α : ℝ} (ha : 0 < α) (h1 : α < 1) :
    ∃ (F : Front) (c C : ℝ), error α F.ε ≤ d₀ α ∧ 0 < c ∧ 0 < C ∧
      ∀ B : ℝ, ∀ hb : 0 ≤ B, ∀ᶠ k : ℝ in 𝓝[>] 0, ∀ hk : 0 < k,
        let r : Regime := ⟨α,k,B,ha,h1,hk,hb⟩
        m F (physical r) < 0 ∧ ∃ τ, Unstable F (physical r) (d₀ α) c C τ := by
  obtain ⟨ε,hε,hs,he⟩ := admissible_thickness ha h1
  obtain ⟨F,hF⟩ := front_exists ε hε hs
  have ht := he F.ε (hF.symm ▸ (show ε ∈ Ioc 0 ε from ⟨hε, le_rfl⟩))
  obtain ⟨c,C,hc,hC,hfreq⟩ := physical_spectrum ha h1
  refine ⟨F,c,C,ht,hc,hC,?_⟩
  intro B hb
  filter_upwards [low_frequency (B := B) ha h1] with k hk'
  intro hk r
  have hm := m_negative F r hk'
  exact ⟨hm,hfreq F ht r rfl hm⟩

end Physical

end Gsqg.WeightedBlock

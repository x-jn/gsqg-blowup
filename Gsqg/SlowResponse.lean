module

public import Gsqg.SlowProjection

@[expose] public section

/-!
# Horizontal derivative of the physical linear part in st:slow

At finite cutoff we keep the undifferentiated inverse transform in
one integral. For the derivative we use the already split bounded
multipliers as an integrable majorant. In particular the unsplit
negative power at zero is never used as an integrable bound.
-/

noncomputable section
open Set Filter MeasureTheory
namespace Gsqg.SlowResponse
open VerticalJet SlowStrip SlowSynthesis
open Scales (Symbol)
open SlowLinear (LinearPart)

variable {p : Scales} {m : ℕ} {α C r : ℝ}

section Derivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (a : LinearPart p E α C) (hr : 0 < r) (hr₁ : r ≤ 1)
    (L : E →L[ℂ] ℂ) (f : p.Space E) (t : p.I)

def density (i : ℕ) (x k : ℝ) : ℂ :=
  factor i x k * L (a.M (k,t) (Symbol.raw f k t))

omit [CompleteSpace E] in
theorem recover :
    ∀ᵐ k : ℝ, ∀ x, density a L f t 1 x k =
      ((p.scale t : ℂ)⁻¹ * L (wave 0 ((a.low hr hr₁).op f) t x k)) +
      L (wave 1 ((a.high hr hr₁).op f) t x k) := by
  have hp : 0 < p.scale t := (p.bar_pos _).trans_le (p.lower _ t.property)
  have hn : (p.scale t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  filter_upwards [a.recover_ae hr hr₁ f] with k hk
  intro x
  have hh := congrArg L (hk t)
  simp only [map_add,map_smul,smul_eq_mul] at hh
  simp only [density,wave,p.clamp_eq,map_smul,smul_eq_mul,factor,pow_zero,pow_one,mul_one]
  rw [show L (Symbol.raw ((a.low hr hr₁).op f) k t) = _ from eq_sub_of_add_eq hh]
  field_simp
  ring

theorem derivative (h : p.L ≤ p.c) (hf : ∀ x, Integrable (density a L f t 0 x)) (x : ℝ) :
    HasDerivAt (fun z => ∫ k, density a L f t 0 z k)
      ((p.scale t : ℂ)⁻¹ * L (synthesis 0 ((a.low hr hr₁).op f) t x) +
        L (synthesis 1 ((a.high hr hr₁).op f) t x)) x := by
  let u := (a.low hr hr₁).op f
  let v := (a.high hr hr₁).op f
  have hu := wave_integrable h 0 u t x
  have hv := wave_integrable h 1 v t x
  have hs : (∫ k, density a L f t 1 x k) =
      ((p.scale t : ℂ)⁻¹ * L (synthesis 0 u t x) + L (synthesis 1 v t x)) := by
    unfold synthesis
    rw [← L.integral_comp_comm hu,← L.integral_comp_comm hv,← integral_const_mul,
      ← integral_add ((L.integrable_comp hu).const_mul _) (L.integrable_comp hv)]
    exact integral_congr_ae ((recover a hr hr₁ L f t).mono fun _ hk => hk x)
  rw [← hs,← hasDerivWithinAt_univ]
  refine deriv_integral (D := density a L f t 1) (F := density a L f t 0) convex_univ
    (mem_univ _) (fun z _ => hf z)
    (((hu.norm.const_mul ‖L‖).const_mul ‖(p.scale t : ℂ)⁻¹‖).add
      (hv.norm.const_mul ‖L‖)) ?_
  filter_upwards [recover a hr hr₁ L f t] with k hk
  intro z _
  refine ⟨((factor_deriv 0 z k).mul_const _).hasDerivWithinAt,?_⟩
  rw [hk]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (L.le_opNorm _).trans_eq (by simp only [wave_norm,u])
  · exact (L.le_opNorm _).trans_eq (by simp only [wave_norm,v])

end Derivative
section Identification

open GraphIncrement (profile)
open GraphFront (signed)
open Weighted (Front)
open GevreyBump (ρ)
open KernelAssembly (finiteSymbol)
open KernelInfinity (coeff)

variable {B : Front} {d : ℝ} {ν β : C(p.I,ℝ)}
    {a : LinearPart p (Jet (domain B.ε) m) α C}
    (f : p.Fourier (domain B.ε) m) (t : p.I) (y : domain B.ε)

def term (B : Front) (α d : ℝ) (f : p.Fourier (domain B.ε) m) (t : p.I)
    (y : domain B.ε) (x k : ℝ) : ℂ :=
  Multilinear.phase (k*x) * finiteSymbol ρ d α (coeff α) (signed B)
    (domain B.ε) (p.scale t*k) y (profile (Symbol.raw f k t))

theorem density_eq (hs : SlowProjection.Symbol B d ν β a) (x k : ℝ) :
    density a (coordCLM (domain B.ε) m 0 y) f t 0 x k =
      (ν t : ℂ) * term B α d f t y x k -
        (β t : ℂ) * (y:ℂ) * coordCLM (domain B.ε) m 0 y (wave 0 f t x k) := by
  simp only [density,wave,p.clamp_eq,map_smul,smul_eq_mul,coordCLM_apply,hs k t,term,
    profile,Compactness.rep_of_mem _ y.property,Multilinear.phase,factor,pow_zero,mul_one,
    mul_comm Complex.I]
  ring

theorem identify (hs : SlowProjection.Symbol B d ν β a)
    (hi : ∀ x, Integrable (term B α d f t y x)) (x : ℝ) :
    Integrable (density a (coordCLM (domain B.ε) m 0 y) f t 0 x) ∧
    (∫ k, density a (coordCLM (domain B.ε) m 0 y) f t 0 x k) =
      (ν t : ℂ) * (∫ k, term B α d f t y x k) -
        (β t : ℂ) * (y:ℂ) * coordCLM (domain B.ε) m 0 y (synthesis 0 f t x) := by
  let L := coordCLM (domain B.ε) m 0 y
  have hh := SlowProduct.Product.integrable_wave f t x
  have ht := (hi x).const_mul (ν t : ℂ)
  have hw := (L.integrable_comp hh).const_mul ((β t : ℂ) * (y:ℂ))
  have he := funext (density_eq f t y hs x)
  rw [he]
  refine ⟨ht.sub hw,?_⟩
  rw [integral_sub ht hw,integral_const_mul,integral_const_mul,(coordCLM (domain B.ε) m 0 y).integral_comp_comm hh]
  rfl

end Identification
section Total
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (a : LinearPart p E α C) (hr : 0 < r) (hr₁ : r ≤ 1)
    (P : p.Space E →L[ℝ] p.Space E) (Q : SlowStrip.Series (p.Space E)) (g : p.Space E)
    (L : E →L[ℂ] ℂ) (f : p.Space E) (t : p.I)

/-- Horizontal primitive, apart from an arbitrary additive constant.
The exterior term at the bare height is kept separate. -/
def primitive (x : ℝ) : ℂ :=
  (∫ k, density a L f t 0 x k) + L (synthesis 0 (P f + Q.sum f) t x)

theorem primitive_derivative (h : p.L ≤ p.c) (hf : ∀ x, Integrable (density a L f t 0 x))
    (x : ℝ) : HasDerivAt (primitive a P Q L f t)
      ((p.scale t : ℂ)⁻¹ * (L (rhs (a.flux hr hr₁ P Q g) 0 f t x) -
        L (synthesis 0 g t x))) x := by
  let u := (a.low hr hr₁).op f
  let v := (a.high hr hr₁).op f
  let w := P f + Q.sum f
  have hsum : synthesis 1 (v+w) t x = synthesis 1 v t x + synthesis 1 w t x := by
    have hd := horizontal_deriv h 0 (v+w) t x
    have he : synthesis 0 (v+w) t = fun z => synthesis 0 v t z + synthesis 0 w t z :=
      funext (SlowProduct.Product.synthesis_add v w t)
    rw [he] at hd
    exact hd.unique ((horizontal_deriv h 0 v t x).add (horizontal_deriv h 0 w t x))
  refine ((derivative a hr hr₁ L f t h hf x).add
    ((L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x (horizontal_deriv h 0 w t x))).congr_deriv ?_
  have hp : 0 < p.scale t := (p.bar_pos _).trans_le (p.lower _ t.property)
  have hn : (p.scale t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  change (p.scale t : ℂ)⁻¹ * L (synthesis 0 u t x) + L (synthesis 1 v t x) +
    L (synthesis 1 w t x) = _
  change _ = (p.scale t : ℂ)⁻¹ * (L (synthesis 0 (u+g) t x +
    p.scale (p.clamp t) • synthesis 1 (v + P f + Q.sum f) t x) - L (synthesis 0 g t x))
  rw [p.clamp_eq,add_assoc v,hsum,SlowProduct.Product.synthesis_add,← Complex.coe_smul,
    map_add,map_smul,smul_eq_mul,map_add,map_add]
  field_simp
  ring

theorem response_eq (h : p.L ≤ p.c) (hf : ∀ x, Integrable (density a L f t 0 x))
    {A : ℝ → ℂ} {D : ℝ → ℝ} {c : ℂ}
    (he : ∀ z, (D z : ℂ) = primitive a P Q L f t z + A z + c)
    (x : ℝ) (hA : HasDerivAt A ((p.scale t : ℂ)⁻¹ * L (synthesis 0 g t x)) x) :
    L (rhs (a.flux hr hr₁ P Q g) 0 f t x) = (p.scale t * deriv D x : ℝ) := by
  let scale := (p.scale t : ℂ)
  let v := L (rhs (a.flux hr hr₁ P Q g) 0 f t x)
  have hv : HasDerivAt (fun z => (D z : ℂ)) (scale⁻¹ * v) x := by
    rw [funext he]
    exact (((primitive_derivative a hr hr₁ P Q g L f t h hf x).add hA).add_const c).congr_deriv
      (by unfold scale v; ring)
  have hr' : HasDerivAt D (scale⁻¹ * v).re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hv
  have heq : scale⁻¹ * v = Complex.ofReal (deriv D x) :=
    hv.unique (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hr'.differentiableAt.hasDerivAt)
  have hn : scale ≠ 0 := Complex.ofReal_ne_zero.mpr
    ((p.bar_pos _).trans_le (p.lower _ t.property)).ne'
  rw [Complex.ofReal_mul]
  change v = scale * Complex.ofReal (deriv D x)
  rw [← heq,← mul_assoc,mul_inv_cancel₀ hn,one_mul]

end Total
section RealGraph
open Weighted (Front)
open GraphIncrement (profile)
open SlowSymmetry (Valid Represents)
open SlowProfile (output)
open LevelGraph (graphOp bracket)
open GevreyBump (ρ)
open LevelVelocity (Gd)
open KernelInfinity (coeff)

variable {B : Front} {d R : ℝ} {ν β : ℝ → ℝ} {Ψ : ℝ → Point → ℝ}
    {a : LinearPart p (Jet (domain B.ε) m) α C}
    {P : p.Fourier (domain B.ε) m →L[ℝ] p.Fourier (domain B.ε) m}
    {Q : SlowStrip.Series (p.Fourier (domain B.ε) m)}
    {g : p.Fourier (domain B.ε) m}

/-- The pointwise identity required of the nonlinear part. The graph
term at zero is independent of x and is retained with its sign. -/
def nonlinear (B : Front) (α d : ℝ) (ν β : ℝ → ℝ) (Ψ : ℝ → Point → ℝ)
    (f : p.Fourier (domain B.ε) m) (t : p.I) (y : domain B.ε) (x : ℝ) : ℂ :=
  (ν t : ℂ) * ((graphOp (Gd ρ α d) (Weighted.p B) p.scale (output f) t x y : ℂ) -
    graphOp (Gd ρ α d) (Weighted.p B) p.scale 0 t 0 y - ∫ k, term B α d f t y x k) -
  (β t : ℂ) / 2 * (output f ((t,x),y) : ℂ)^2 +
  Ψ t (x / p.scale t, y + output f ((t,x),y)) - Ψ t (x / p.scale t, y)

theorem represents (hr : 0 < r) (hr₁ : r ≤ 1) (h : p.L ≤ p.c)
    {v b : C(p.I,ℝ)} (hs : SlowProjection.Symbol B d v b a)
    (hv : ∀ t : p.I, v t = ν t) (hb : ∀ t : p.I, b t = β t)
    (hn : ∀ f : p.Fourier (domain B.ε) m, Valid f → ‖f‖ ≤ R →
      ∀ t : p.I, ∀ y : domain B.ε, ∀ x : ℝ,
      Integrable (term B α d f t y x) ∧
      coord (domain B.ε) m 0 (synthesis 0 (P f + Q.sum f) t x) y =
        nonlinear B α d ν β Ψ f t y x)
    (hg : ∀ t : p.I, ∀ y : domain B.ε, ∀ x : ℝ,
      HasDerivAt (fun z => (Ψ t (z/p.scale t,y) : ℂ))
        ((p.scale t : ℂ)⁻¹ * coord (domain B.ε) m 0 (synthesis 0 g t x) y) x) :
    Represents B (Gd ρ α d) ν β Ψ (a.flux hr hr₁ P Q g) R := by
  intro f hf hR t x y hy
  let z : domain B.ε := ⟨y,SlowSymmetry.mem hy⟩
  have hi := identify f t z hs (fun s => (hn f hf hR t z s).1)
  let K : ℂ := (ν t : ℂ) * graphOp (Gd ρ α d) (Weighted.p B) p.scale 0 t 0 z -
    (β t : ℂ) / 2 * (z:ℂ)^2
  unfold SlowSymmetry.response profile
  rw [Compactness.rep_of_mem _ (SlowSymmetry.mem hy)]
  refine response_eq a hr hr₁ P Q g (coordCLM (domain B.ε) m 0 z) f t h
    (fun s => (hi s).1) (D := bracket (Gd ρ α d) (Weighted.p B) p.scale
      (output f) (ν t) (β t) (Ψ t) t z) (c := K) ?_ x (hg t z x)
  intro s
  have hval : coord (domain B.ε) m 0 (synthesis 0 f t s) z = (output f ((t,s),z) : ℂ) :=
    (SlowSymmetry.value_mem f _ _ (y := z.val) hy).symm.trans (hf.eq t s hy)
  rw [primitive,(hi s).2,hv,hb,coordCLM_apply,coordCLM_apply,hval,(hn f hf hR t z s).2]
  simp only [K,nonlinear,bracket,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_ofNat]
  ring

end RealGraph


end Gsqg.SlowResponse

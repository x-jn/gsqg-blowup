module

public import Gsqg.SlowPotential
public import Gsqg.SlowResponse
public import Gsqg.SlowDiagonal
public import Gsqg.SlowExternal

@[expose] public section

/-!
# The finite physical flux for Lemma 5.5

We identify the slow ODE with the actual nonlinear equation before
invoking invariance of the real and centrally odd class. The cutoff,
the shear and the vertical jet order used below are shared by the
operator estimate and the physical formula.
-/

noncomputable section
open Set MeasureTheory
namespace Gsqg.SlowFlux
open VerticalJet SlowStrip SlowSynthesis SlowProduct
open SlowSymmetry (Valid Equation Represents)
open SlowProfile (output)
open SlowExternal (Coefficients)
open SlowLinear (LinearPart)
open SlowResponse (term nonlinear)
open ExteriorSmooth (Jets sharp Family Cut)
open LevelVelocity (Gd)
open LevelGraph (graphOp)
open GevreyBump (ρ)
open Weighted (Front)

variable {p : Scales} {m N : ℕ} {B : Front}
    {α d R A C r : ℝ} {v b : C(p.I,ℝ)} {ν β χ : ℝ → ℝ}
    {F : p.I → Jets} {Ψ : ℝ → Point → ℝ}
    {a : LinearPart p (Jet (domain B.ε) m) α C}

section Internal

theorem linear_eq (hm : 1 ≤ m) (f : p.Fourier (domain B.ε) m)
    (t : p.I) (x : ℝ) (y : domain B.ε) :
    SlowDiagonal.linear B hm α d f t x y = term B α d f t y x := by
  funext k
  rw [SlowDiagonal.linear,SlowDiagonal.profile_slice,term]
  rfl

theorem internal (he : B.ε ≤ 1/10) (ha : 0 < α) (h₁ : α < 1) (hd : 8 ≤ d)
    (hm : 1 ≤ m) (v : C(p.I,ℝ)) (hs : p.L * R ≤ 1/32)
    {f : p.Fourier (domain B.ε) m} (hf : ‖f‖ ≤ R) (hv : Valid f)
    (t : p.I) (x : ℝ) (y : domain B.ε) :
    Integrable (term B α d f t y x) ∧
    coord (domain B.ε) m 0 (synthesis 0 ((SlowInternal.series B he ha h₁ d hm v).sum f) t x) y =
      (v t : ℂ) * ((graphOp (Gd ρ α d) (Weighted.p B) p.scale (output f) t x y : ℂ) -
        graphOp (Gd ρ α d) (Weighted.p B) p.scale 0 t 0 y - ∫ k, term B α d f t y x k) := by
  obtain ⟨hi,hF,h⟩ := SlowDiagonal.physical B he ha h₁ hd hm v hs hf hv t x y y.property
  rw [linear_eq hm f t x y] at hF h
  rw [SlowPotential.perturbed (SlowDiagonal.synth_slice hm f t) hi,
    SlowPotential.zero he ha h₁ TruncatedDrift.gevrey_window hd y.property p.scale t 0] at h
  exact ⟨hF,h⟩

end Internal

def shear (b : C(p.I,ℝ)) : C(p.I,ℂ) := ⟨fun t => -(b t : ℂ) / 2,by fun_prop⟩

def feedback (Y : Coefficients p (domain B.ε) m N χ F A) :
    p.Fourier (domain B.ε) m →L[ℝ] p.Fourier (domain B.ε) m :=
  Coefficients.realOp ((jetProduct (domain B.ε) m p).op (Y.P 0))

def higher (he : B.ε ≤ 1/10) (ha : 0 < α) (h₁ : α < 1) (d : ℝ)
    (hm : 1 ≤ m) (v b : C(p.I,ℝ)) (Y : Coefficients p (domain B.ε) m N χ F A) :=
  assemble (jetProduct (domain B.ε) m p).op (SlowInternal.series B he ha h₁ d hm v)
    (profiles (domain B.ε) m (shear b)).op Y.P

set_option maxHeartbeats 700000 in
theorem nonlinear_eq (he : B.ε ≤ 1/10) (ha : 0 < α) (h₁ : α < 1) (hd : 8 ≤ d)
    (hm : 1 ≤ m) (Y : Coefficients p (domain B.ε) m N χ F A)
    (hR : R < 3/4) (hs : p.L * R ≤ 1/32)
    (hc : (jetProduct (domain B.ε) m p).C * (8/3) * R ≤ 1/4)
    (hv : ∀ t : p.I, v t = ν t) (hb : ∀ t : p.I, b t = β t)
    (hΨ : ∀ t : p.I, ∀ X Y : ℝ, sharp N χ (F t) X Y = (Ψ t (X,Y) : ℂ))
    (f : p.Fourier (domain B.ε) m) (hf : Valid f) (hf' : ‖f‖ ≤ R)
    (t : p.I) (y : domain B.ε) (x : ℝ) :
    Integrable (term B α d f t y x) ∧
    coord (domain B.ε) m 0
      (synthesis 0 (feedback Y f + (higher he ha h₁ d hm v b Y).sum f) t x) y =
      nonlinear B α d ν β Ψ f t y x := by
  have h0 := (norm_nonneg _).trans hf'
  obtain ⟨hi,hq⟩ := internal he ha h₁ hd hm v hs hf' hf t x y
  refine ⟨hi,?_⟩
  have hval : coord (domain B.ε) m 0 (synthesis 0 f t x) y = (output f ((t,x),y) : ℂ) := by
    have hy : (y:ℝ) ∈ LevelGraph.bands B.ε := by
      rw [← LevelVelocity.domain_eq]; exact y.property
    exact (SlowSymmetry.value_mem f _ _ hy).symm.trans (hf.eq t x hy)
  have hh := Y.flux (SlowInternal.series B he ha h₁ d hm v) (shear b)
    (SlowInternal.major B he ha h₁ d hm v h0 hs) hc hR hf' t x y
  refine hh.trans ?_
  rw [hq,hval,hv,← Complex.ofReal_add,hΨ,hΨ,nonlinear]
  simp only [shear,ContinuousMap.coe_mk,hb]
  ring

/-- A single Fourier vector field implements the nonlinear PDE for
every real, centrally odd input in the small ball. -/
theorem represents (he : B.ε ≤ 1/10) (ha : 0 < α) (h₁ : α < 1) (hd : 8 ≤ d)
    (hm : 1 ≤ m) (Y : Coefficients p (domain B.ε) m N χ F A)
    (hR : R < 3/4) (hs : p.L * R ≤ 1/32)
    (hc : (jetProduct (domain B.ε) m p).C * (8/3) * R ≤ 1/4)
    (hv : ∀ t : p.I, v t = ν t) (hb : ∀ t : p.I, b t = β t)
    (hΨ : ∀ t : p.I, ∀ X Y : ℝ, sharp N χ (F t) X Y = (Ψ t (X,Y) : ℂ))
    {C₀ V D₀ R₀ Ξ : ℝ} (hF : Family C₀ V D₀ R₀ N F) (hχ : Cut Ξ χ)
    (hr : 0 < r) (hr₁ : r ≤ 1) (h : p.L ≤ p.c)
    (hl : SlowProjection.Symbol B d v b a) :
    Represents B (Gd ρ α d) ν β Ψ
      (a.flux hr hr₁ (feedback Y) (higher he ha h₁ d hm v b Y) Y.g) R := by
  refine SlowResponse.represents hr hr₁ h hl hv hb
    (nonlinear_eq he ha h₁ hd hm Y hR hs hc hv hb hΨ) ?_
  intro t y x
  have hD := Y.drive_deriv hF hχ t y x
  simp_rw [hΨ t] at hD
  exact hD

/-- Explicit numerical tests used for contraction and the nonlinear
term. The internal norm depends on the same front, vertical order, and
coefficient ν as the actual internal operator. -/
structure Bounds (B : Front) (v b : C(p.I,ℝ)) (m : ℕ) (α r A C R : ℝ) : Prop where
  radius : 0 ≤ R
  small : R ≤ 1/32
  internal : p.L * R ≤ 1/32
  product : (jetProduct (domain B.ε) m p).C * (8/3) * R ≤ 1/4
  drive : p.T * (A * m.factorial) ≤ R / 4
  low : p.T * (2*C*r^α) ≤ 1/4
  high : p.T * (p.L / p.c) *
    ((2*C*r^(α-1) + (jetProduct (domain B.ε) m p).C * (A * m.factorial)) +
      2 * (SlowInternal.cost B v α m + 2*(profiles (domain B.ε) m (shear b)).C +
        2*(prefactor m A*(8/3))*(jetProduct (domain B.ε) m p).C^2) * R) ≤ 1/4

set_option maxHeartbeats 600000 in
theorem small (he : B.ε ≤ 1/10) (ha : 0 < α) (h₁ : α < 1) (d : ℝ)
    (hm : 1 ≤ m) (Y : Coefficients p (domain B.ε) m N χ F A)
    (hr : 0 < r) (hr₁ : r ≤ 1) (hB : Bounds B v b m α r A C R) :
    (a.flux hr hr₁ (feedback Y) (higher he ha h₁ d hm v b Y) Y.g).Small R :=
  Y.small a (shear b) (SlowInternal.series B he ha h₁ d hm v) hr hr₁ hB.radius
    (SlowInternal.major B he ha h₁ d hm v hB.radius hB.internal)
    hB.product hB.drive hB.low hB.high

/-- The flux is constructed before solving the equation. This record
is useful when the reference graph is later restricted to early times. -/
structure Realization (B : Front) (p : Scales) (m : ℕ) (α d R : ℝ)
    (ν β : ℝ → ℝ) (Ψ : ℝ → Point → ℝ) where
  flux : p.Flux (Jet (domain B.ε) m)
  small : flux.Small R
  representation : Represents B (Gd ρ α d) ν β Ψ flux R

def realize (he : B.ε ≤ 1/10) (ha : 0 < α) (h₁ : α < 1) (hd : 8 ≤ d)
    (hm : 1 ≤ m) (Y : Coefficients p (domain B.ε) m N χ F A)
    (hB : Bounds B v b m α r A C R)
    (hv : ∀ t : p.I, v t = ν t) (hb : ∀ t : p.I, b t = β t)
    (hΨ : ∀ t : p.I, ∀ X Y : ℝ, sharp N χ (F t) X Y = (Ψ t (X,Y) : ℂ))
    {C₀ V D₀ R₀ Ξ : ℝ} (hF : Family C₀ V D₀ R₀ N F) (hχ : Cut Ξ χ)
    (hr : 0 < r) (hr₁ : r ≤ 1) (h : p.L ≤ p.c)
    (hl : SlowProjection.Symbol B d v b a) : Realization B p m α d R ν β Ψ where
  flux := a.flux hr hr₁ (feedback Y) (higher he ha h₁ d hm v b Y) Y.g
  small := small he ha h₁ d hm Y hr hr₁ hB
  representation := represents he ha h₁ hd hm Y (hB.small.trans_lt (by norm_num))
    hB.internal hB.product hv hb hΨ hF hχ hr hr₁ h hl

theorem Realization.solve (u : Realization B p m α d R ν β Ψ) (he : B.ε ≤ 1/10)
    (h : p.L ≤ p.c) (hΨ : ∀ t : p.I, ∀ X Y : ℝ, Ψ t (-X,-Y) = Ψ t (X,Y)) :
    ∃! f : p.Fourier (domain B.ε) m, Valid f ∧ ‖f‖ ≤ R ∧
      Equation B (Gd ρ α d) ν β Ψ f :=
  SlowSymmetry.solve he h u.small u.representation
    (SlowSymmetry.kernel_neg GevreyBump.even α d) hΨ

section Exterior

open ExteriorPotential (constant potential projectedReal)
open ExteriorSmooth (bandwidth order window evalJets)
open StripProjection (Class)
open scoped GraphFront

variable {D M C₀ R₀ : ℝ}

/-- Extend time by clamping, so the equation can be written on real
coordinates while the projection remains a family on the closed slab. -/
def stream (V : p.I → Class α D C₀ (D/(100*M)) R₀) (t : ℝ) :=
  projectedReal (V (p.clamp t)) M

theorem stream_eq (V : p.I → Class α D C₀ (D/(100*M)) R₀)
    (hR : 2 ≤ R₀) (hC : 1 ≤ C₀) (hD : 0 < D) (hM : 1 ≤ M)
    (t : p.I) (X Y : ℝ) :
    ExteriorPotential.projected (V t) M X Y = (stream V t (X,Y) : ℂ) := by
  rw [stream,p.clamp_eq]
  exact (Complex.conj_eq_iff_re.mp
    (ExteriorPotential.real_and_even (V t) hR hC hD hM X Y).1).symm

theorem stream_even (V : p.I → Class α D C₀ (D/(100*M)) R₀)
    (hR : 2 ≤ R₀) (hC : 1 ≤ C₀) (hD : 0 < D) (hM : 1 ≤ M)
    (t : p.I) (X Y : ℝ) :
    stream V t (-X,-Y) = stream V t (X,Y) := by
  simp only [stream,p.clamp_eq,projectedReal,Complex.ofReal_neg]
  exact congrArg Complex.re
    (ExteriorPotential.real_and_even (V t) hR hC hD hM X Y).2

theorem uniform_symbol (B : Front) (he : B.ε ≤ 1/10) (ha : 0 < α) (h₁ : α < 1) (m : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (p : Scales) (d H : ℝ), 8 ≤ d → 0 ≤ H →
    ∀ v b : C(p.I,ℝ), (∀ t, ‖v t‖ ≤ H) → (∀ t, ‖b t‖ ≤ H) →
    ∃ a : LinearPart p (Jet (domain B.ε) m) α (H*c), SlowProjection.Symbol B d v b a := by
  obtain ⟨A,hA,h⟩ := SlowSymbol.symbol_bound ha h₁ B m
  let Y := prodCLM (Weighted.both B) m (GraphFront.axis B m)
  refine ⟨A+‖Y‖,by positivity,?_⟩
  intro p d H hd hH v b hv hb
  let a := SlowLinear.assemble ha h₁ hA hH (SlowSymbol.symbol ha h₁ hd B m) Y v b
    (h d hd) hv hb
  exact ⟨_,SlowProjection.transfer_symbol (a := a) (ν := v) (β := b) B he ha h₁ hd (fun _ _ => rfl)⟩

/-- Use the very same field and coefficient family in the smallness
test and in the physical graph equation. The uniform constant c is
chosen before the cutoff, frequency scale and data. -/
theorem physical (B : Front) (he : B.ε ≤ 1/10) (ha : 0 < α) (h₁ : α < 1)
    (m : ℕ) (hm : 1 ≤ m) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (p : Scales) (d H : ℝ), 8 ≤ d → 0 ≤ H →
    ∀ v b : C(p.I,ℝ), (∀ t, ‖v t‖ ≤ H) → (∀ t, ‖b t‖ ≤ H) →
    ∀ ν β : ℝ → ℝ, (∀ t : p.I, v t = ν t) → (∀ t : p.I, b t = β t) →
    ∀ D M C₀ R₀ : ℝ, 2 ≤ R₀ → 1 ≤ C₀ → 0 < D → 1 ≤ M →
    ∀ V : p.I → Class α D C₀ (D/(100*M)) R₀,
    let Ξ := bandwidth (constant C₀) M D
    Cut Ξ (window Ξ) →
    Family (constant C₀) (R₀*D^(-α/2)) (D/(100*M)) R₀ (order M)
      (fun t => evalJets (potential (V t))) →
    ∀ A r R : ℝ, 0 < r → r ≤ 1 → p.L ≤ p.c →
    Nonempty (Coefficients p (domain B.ε) m (order M) (window Ξ)
      (fun t => evalJets (potential (V t))) A) →
    Bounds B v b m α r A (H*c) R →
    Nonempty (Realization B p m α d R ν β (stream V)) ∧
      ∃! f : p.Fourier (domain B.ε) m, Valid f ∧ ‖f‖ ≤ R ∧
        Equation B (Gd ρ α d) ν β (stream V) f := by
  obtain ⟨c,hc,hl⟩ := uniform_symbol B he ha h₁ m
  refine ⟨c,hc,?_⟩
  intro p d H hd hH v b hv hb ν β hν hβ D M C₀ R₀ hR hC hD hM V Ξ hχ hF A r R hr hr₁ h Y hB
  obtain ⟨Y⟩ := Y
  obtain ⟨a,ha'⟩ := hl p d H hd hH v b hv hb
  let u := realize he ha h₁ hd hm Y hB hν hβ (stream_eq V hR hC hD hM) hF hχ hr hr₁ h ha'
  exact ⟨⟨u⟩,u.solve he h (stream_even V hR hC hD hM)⟩


open MatrixContinuity (rotatedGradient)

theorem velocity (V : p.I → Class α D C₀ (D/(100*M)) R₀)
    (h : ∀ t : p.I, ContDiff ℝ 1 (stream V t)) (t : p.I) (x : Point) :
    ExteriorPotential.velocity (V t) M x = rotatedGradient (stream V t) x := by
  have hd := ((h t).differentiable one_ne_zero x).hasFDerivAt
  have hx := hd.comp_hasDerivAt x.1 ((hasDerivAt_id' x.1).prodMk (hasDerivAt_const x.1 x.2))
  have hy := hd.comp_hasDerivAt x.2 ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' x.2))
  simp only [stream,p.clamp_eq] at hx hy ⊢
  exact Prod.ext (congrArg Neg.neg hy.deriv) hx.deriv

end Exterior
end Gsqg.SlowFlux

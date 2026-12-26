module

public import Gsqg.SlowFlux
public import Gsqg.Plane.RealStrip.SlowResponse
public import Gsqg.Plane.RealStrip.SlowDiagonal
public import Gsqg.Plane.RealStrip.SlowExternal

@[expose] public section

/-!
# Physical realization of the slow flux on real graphs

The signed kernel, the linear symbol and all numerical contraction
bounds are those of the original flux. The interior expansion acts on
any real graph. The exterior stream only has to be real valued.
-/

noncomputable section
open Set MeasureTheory
namespace Gsqg.Plane.RealStrip.SlowFlux
open VerticalJet SlowStrip SlowSynthesis SlowProduct
open Gsqg.Plane.RealStrip.SlowSymmetry (Valid Represents)
open Gsqg.SlowSymmetry (Equation)
open SlowProfile (output)
open Gsqg.SlowExternal (Coefficients)
open SlowLinear (LinearPart)
open Gsqg.SlowResponse (term nonlinear)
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

export Gsqg.SlowFlux (linear_eq feedback higher shear Bounds small uniform_symbol)

theorem internal (he : B.ε ≤ 1/10) (ha : 0 < α) (h₁ : α < 1) (hd : 8 ≤ d)
    (hm : 1 ≤ m) (v : C(p.I,ℝ)) (hs : p.L * R ≤ 1/32)
    {f : p.Fourier (domain B.ε) m} (hf : ‖f‖ ≤ R) (hv : Valid f)
    (t : p.I) (x : ℝ) (y : domain B.ε) :
    Integrable (term B α d f t y x) ∧
    VerticalJet.coord (domain B.ε) m 0 (synthesis 0 ((SlowInternal.series B he ha h₁ d hm v).sum f) t x) y =
      (v t : ℂ) * ((graphOp (Gd ρ α d) (Weighted.p B) p.scale (output f) t x y : ℂ) -
        graphOp (Gd ρ α d) (Weighted.p B) p.scale 0 t 0 y - ∫ k, term B α d f t y x k) := by
  obtain ⟨hi,hF,h⟩ := SlowDiagonal.physical B he ha h₁ hd hm v hs hf hv t x y y.property
  rw [linear_eq hm f t x y] at hF h
  rw [SlowPotential.perturbed (Gsqg.SlowDiagonal.synth_slice hm f t) hi,
    SlowPotential.zero he ha h₁ TruncatedDrift.gevrey_window hd y.property p.scale t 0] at h
  exact ⟨hF,h⟩

end Internal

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
    VerticalJet.coord (domain B.ε) m 0
      (synthesis 0 (feedback Y f + (higher he ha h₁ d hm v b Y).sum f) t x) y =
      nonlinear B α d ν β Ψ f t y x := by
  have h0 := (norm_nonneg _).trans hf'
  obtain ⟨hi,hq⟩ := internal he ha h₁ hd hm v hs hf' hf t x y
  refine ⟨hi,?_⟩
  have hval : VerticalJet.coord (domain B.ε) m 0 (synthesis 0 f t x) y = (output f ((t,x),y) : ℂ) := by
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
every real input in the small ball. -/
theorem represents (he : B.ε ≤ 1/10) (ha : 0 < α) (h₁ : α < 1) (hd : 8 ≤ d)
    (hm : 1 ≤ m) (Y : Coefficients p (domain B.ε) m N χ F A)
    (hR : R < 3/4) (hs : p.L * R ≤ 1/32)
    (hc : (jetProduct (domain B.ε) m p).C * (8/3) * R ≤ 1/4)
    (hv : ∀ t : p.I, v t = ν t) (hb : ∀ t : p.I, b t = β t)
    (hΨ : ∀ t : p.I, ∀ X Y : ℝ, sharp N χ (F t) X Y = (Ψ t (X,Y) : ℂ))
    {C₀ V D₀ R₀ Ξ : ℝ} (hF : Family C₀ V D₀ R₀ N F) (hχ : Cut Ξ χ)
    (hr : 0 < r) (hr₁ : r ≤ 1) (h : p.L ≤ p.c)
    (hl : Gsqg.SlowProjection.Symbol B d v b a) :
    Represents B (Gd ρ α d) ν β Ψ
      (a.flux hr hr₁ (feedback Y) (higher he ha h₁ d hm v b Y) Y.g) R := by
  refine SlowResponse.represents hr hr₁ h hl hv hb
    (nonlinear_eq he ha h₁ hd hm Y hR hs hc hv hb hΨ) ?_
  intro t y x
  have hD := Y.drive_deriv hF hχ t y x
  simp_rw [hΨ t] at hD
  exact hD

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
    (hl : Gsqg.SlowProjection.Symbol B d v b a) : Realization B p m α d R ν β Ψ where
  flux := a.flux hr hr₁ (feedback Y) (higher he ha h₁ d hm v b Y) Y.g
  small := small he ha h₁ d hm Y hr hr₁ hB
  representation := represents he ha h₁ hd hm Y (hB.small.trans_lt (by norm_num))
    hB.internal hB.product hv hb hΨ hF hχ hr hr₁ h hl

theorem Realization.solve (u : Realization B p m α d R ν β Ψ) (he : B.ε ≤ 1/10)
    (h : p.L ≤ p.c) :
    ∃! f : p.Fourier (domain B.ε) m, Valid f ∧ ‖f‖ ≤ R ∧
      Equation B (Gd ρ α d) ν β Ψ f :=
  SlowSymmetry.solve he h u.small u.representation

section Exterior

open Gsqg.Plane.RealStrip.ExteriorPotential (constant potential projectedReal)
open ExteriorSmooth (bandwidth order window evalJets)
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
    (ExteriorPotential.projected_real (V t) hR hC hD hM X Y)).symm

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
  exact ⟨⟨u⟩,u.solve he h⟩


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
end Gsqg.Plane.RealStrip.SlowFlux

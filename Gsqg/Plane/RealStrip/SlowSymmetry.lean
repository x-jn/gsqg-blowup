module

public import Gsqg.SlowSymmetry

@[expose] public section

/-!
# Real trajectories for the slow graph equation

Reality is imposed on the synthesized function. The common weighted
Fourier space and the physical equation are unchanged. The imaginary
part of the Picard response vanishes because the physical force is real.
-/

noncomputable section
open Set Filter Topology MeasureTheory
namespace Gsqg.Plane.RealStrip.SlowSymmetry
open VerticalJet SlowStrip SlowSynthesis
open LevelGraph (bands)
open SlowProfile (output)

export Gsqg.SlowSymmetry (value value_re mem value_mem value_zero derivative
  response start vanish force Equation)

section Basic
variable {m : ℕ} {p : Scales} {ε R : ℝ}
    {a : p.Flux (Jet (domain ε) m)} {f g : p.Fourier (domain ε) m}

def Valid (f : p.Fourier (domain ε) m) : Prop :=
  ∀ t : p.I, ∀ x, ∀ y ∈ bands ε,
    (value f t x y).im = 0

theorem Valid.real (h : Valid f) (t : p.I) :
    GraphIncrement.RealGraph volume (fun k => Scales.Symbol.raw f k t) := by
  intro x y hy
  rw [LevelVelocity.domain_eq] at hy
  have hs : synthesis 0 f t x = StarProduct.synth volume (fun k => Scales.Symbol.raw f k t) x := by
    simp only [synthesis,StarProduct.synth,wave,factor,pow_zero,mul_one,p.clamp_eq]
  rw [← hs]
  exact h t x y hy

theorem Valid.eq (h : Valid f) (t : p.I) (x : ℝ) {y : ℝ} (hy : y ∈ bands ε) :
    value f t x y = (output f ((t,x),y) : ℂ) :=
  Complex.ext (value_re f t x y) (h t x y hy)

theorem Valid.ext (hf : Valid f) (hg : Valid g) (he : 0 < ε) (he' : ε ≤ 1/10)
    (h : EqOn (output f) (output g) (LevelGraph.shape p.I (bands ε))) : f = g := by
  apply Gsqg.SlowSymmetry.ext he he'
  intro t x y hy
  rw [hf.eq t x hy,hg.eq t x hy,h (show ((t.val,x),y) ∈ LevelGraph.shape p.I (bands ε)
    from ⟨⟨t.property,trivial⟩,hy⟩)]

theorem zero : Valid (0 : p.Fourier (domain ε) m) := by
  intro t x y hy
  rw [value_zero t x hy,Complex.zero_im]

theorem closed : IsClosed {f : p.Fourier (domain ε) m | Valid f} := by
  simp only [Valid,Set.ofPred_forall]
  refine isClosed_iInter fun t => isClosed_iInter fun x => isClosed_iInter fun y =>
    isClosed_iInter fun hy => ?_
  exact isClosed_eq (Complex.continuous_im.comp
    (Gsqg.SlowSymmetry.continuous_value t x hy)) continuous_const

theorem invariant (h : p.L ≤ p.c) (hg : a.Evolves f g)
    (hr : ∀ t : p.I, ∀ x, ∀ y ∈ bands ε, (response a f t x y).im = 0) :
    Valid g := by
  intro t x y hy
  apply vanish (w := fun s => (value g s x y).im) (by rw [start hg x hy]; rfl) _ t
  intro s
  exact (Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt s.val
    (derivative h hg s x hy)).congr_deriv (hr s x y hy)

end Basic
section Solution
variable {p : Scales} {m : ℕ} {R : ℝ}

variable (B : Weighted.Front) (G : Point → ℝ) (ν β : ℝ → ℝ) (Ψ : ℝ → Point → ℝ)

/-- Required flux identification. It concerns arbitrary inputs on the
ball, and in particular does not assume the existence of a solution. -/
def Represents (a : p.Flux (Jet (domain B.ε) m)) (R : ℝ) : Prop :=
  ∀ f : p.Fourier (domain B.ε) m, Valid f → ‖f‖ ≤ R → ∀ t : p.I, ∀ x, ∀ y ∈ bands B.ε,
    response a f t x y = (force B G ν β Ψ f t x y : ℂ)

variable {B G ν β Ψ} {a : p.Flux (Jet (domain B.ε) m)} {f : p.Fourier (domain B.ε) m}

theorem Represents.update (ha : Represents B G ν β Ψ a R)
    (h : p.L ≤ p.c) (hf : Valid f) (hb : ‖f‖ ≤ R) :
    Valid (a.update f) := by
  apply invariant h (a.update_evolves f)
  intro t x y hy
  rw [ha f hf hb t x y hy, Complex.ofReal_im]

theorem Represents.equation (ha : Represents B G ν β Ψ a R)
    (h : p.L ≤ p.c) (hf : Valid f) (hb : ‖f‖ ≤ R) (hu : a.Evolves f f) :
    Equation B G ν β Ψ f := by
  intro x y hy
  refine ⟨SlowProfile.initial hu x y,?_⟩
  intro t
  simp_rw [← value_re]
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t.val
    (derivative h hu t x hy)).congr_deriv (by rw [ha f hf hb t x y hy]; rfl)

/-- Recover Fourier evolution from the physical equation by comparing
with one Picard step, first for values, then for all vertical jets. -/
theorem Represents.evolves (ha : Represents B G ν β Ψ a R)
    (he : B.ε ≤ 1/10) (h : p.L ≤ p.c) (hf : Valid f) (hb : ‖f‖ ≤ R)
    (hu : Equation B G ν β Ψ f) : a.Evolves f f := by
  apply (a.differential f).mp
  apply Gsqg.SlowSymmetry.ext B.small.1 he
  intro t x y hy
  obtain ⟨h0,hd⟩ := hu x y hy
  rw [hf.eq t x hy]
  apply sub_eq_zero.mp
  apply vanish (w := fun s => value (a.update f) s x y - (output f ((s,x),y) : ℂ))
    (by rw [start (a.update_evolves f) x hy,h0,Complex.ofReal_zero,sub_zero]) _ t
  intro s
  exact ((derivative h (a.update_evolves f) s x hy).sub
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt s.val (hd s))).congr_deriv
      (sub_eq_zero.mpr (ha f hf hb s x y hy))

theorem Represents.iff (ha : Represents B G ν β Ψ a R)
    (he : B.ε ≤ 1/10) (h : p.L ≤ p.c) (hf : Valid f) (hb : ‖f‖ ≤ R) :
    Equation B G ν β Ψ f ↔ a.Evolves f f :=
  ⟨ha.evolves he h hf hb,ha.equation h hf hb⟩

/-- The closed ball contains exactly one real solution. -/
theorem solve (he : B.ε ≤ 1/10) (h : p.L ≤ p.c) (hs : a.Small R)
    (ha : Represents B G ν β Ψ a R) :
    ∃! f : p.Fourier (domain B.ε) m, Valid f ∧ ‖f‖ ≤ R ∧ Equation B G ν β Ψ f := by
  obtain ⟨f,hf,hb,hu,ht⟩ := a.invariant hs closed zero
    (fun _ hv hsize => ha.update h hv hsize)
  exact ⟨f,⟨hf,hb,ha.equation h hf hb hu⟩,
    fun g hg => ht g hg.2.1 (ha.evolves he h hg.1 hg.2.1 hg.2.2)⟩

end Solution
end Gsqg.Plane.RealStrip.SlowSymmetry

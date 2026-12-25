module

public import Gsqg.SlowProfile
public import Gsqg.EarlyGraph
public import Gsqg.SlowProduct
public import Mathlib.Analysis.Calculus.Deriv.Shift

@[expose] public section

/-!
# The real, centrally odd class in st:slow

Imposing reality on the individual Fourier coefficients would be incorrect.
The conditions here are on the synthesized value in the physical variables.
The zeroth coordinate determines the full vertical jet. This allows us to
use the uniqueness of the complex Fourier fixed point for solutions of
the scalar real equation, even with no time derivative of the higher jets.
-/

noncomputable section
open Set Filter Topology MeasureTheory
namespace Gsqg.SlowSymmetry
open VerticalJet SlowStrip SlowSynthesis
open LevelGraph (bands bracket graphOp)
open SlowProfile (output)
open GraphIncrement (profile)

section Basic
variable {m : ℕ} {p : Scales} {ε R : ℝ}
    {a : p.Flux (Jet (domain ε) m)} {f g : p.Fourier (domain ε) m}

/-- Complex zeroth coordinate of the synthesized function. -/
def value (f : p.Fourier (domain ε) m) (t x y : ℝ) : ℂ :=
  profile (synthesis 0 f t x) y

theorem value_re (f : p.Fourier (domain ε) m) (t x y : ℝ) :
    (value f t x y).re = output f ((t,x),y) :=
  (SlowProfile.output_eq f t x y).symm

theorem mem {y : ℝ} (hy : y ∈ bands ε) : y ∈ domain ε := by
  rw [LevelVelocity.domain_eq]; exact hy

theorem neg_mem {y : ℝ} (hy : y ∈ bands ε) : -y ∈ bands ε := by
  rcases hy with hy|hy
  · right; constructor <;> linarith [hy.1,hy.2]
  · left; constructor <;> linarith [hy.1,hy.2]

theorem value_mem (f : p.Fourier (domain ε) m) (t x : ℝ) {y : ℝ} (hy : y ∈ bands ε) :
    value f t x y = coordCLM (domain ε) m 0 ⟨y,mem hy⟩ (synthesis 0 f t x) :=
  Compactness.rep_of_mem _ (mem hy)

def Valid (f : p.Fourier (domain ε) m) : Prop :=
  ∀ t : p.I, ∀ x, ∀ y ∈ bands ε,
    (value f t x y).im = 0 ∧ value f t (-x) (-y) = -value f t x y

theorem Valid.real (h : Valid f) (t : p.I) :
    GraphIncrement.RealGraph volume (fun k => Scales.Symbol.raw f k t) := by
  intro x y hy
  rw [LevelVelocity.domain_eq] at hy
  have hs : synthesis 0 f t x = StarProduct.synth volume (fun k => Scales.Symbol.raw f k t) x := by
    simp only [synthesis,StarProduct.synth,wave,factor,pow_zero,mul_one,p.clamp_eq]
  rw [← hs]
  exact (h t x y hy).1

theorem Valid.odd (h : Valid f) (t : p.I) (x : ℝ) {y : ℝ} (hy : y ∈ bands ε) :
    output f ((t,-x),-y) = -output f ((t,x),y) := by
  rw [← value_re,← value_re,(h t x y hy).2,Complex.neg_re]

theorem Valid.eq (h : Valid f) (t : p.I) (x : ℝ) {y : ℝ} (hy : y ∈ bands ε) :
    value f t x y = (output f ((t,x),y) : ℂ) :=
  Complex.ext (value_re f t x y) (h t x y hy).1

theorem ext (he : 0 < ε) (he' : ε ≤ 1/10)
    (h : ∀ t : p.I, ∀ x, ∀ y ∈ bands ε, value f t x y = value g t x y) : f = g := by
  obtain ⟨h₁,h₂⟩ := domain_geometry he he'
  apply synthesis_injective
  intro t x
  apply coord_zero_injective _ _ h₁ h₂
  apply ContinuousMap.ext
  intro y
  have hy : y.val ∈ bands ε := by rw [← LevelVelocity.domain_eq]; exact y.property
  have hh := h t x _ hy
  rw [value_mem _ _ _ hy,value_mem _ _ _ hy] at hh
  exact hh

theorem Valid.ext (hf : Valid f) (hg : Valid g) (he : 0 < ε) (he' : ε ≤ 1/10)
    (h : EqOn (output f) (output g) (LevelGraph.shape p.I (bands ε))) : f = g := by
  apply Gsqg.SlowSymmetry.ext he he'
  intro t x y hy
  rw [hf.eq t x hy,hg.eq t x hy,h (show ((t.val,x),y) ∈ LevelGraph.shape p.I (bands ε)
    from ⟨⟨t.property,trivial⟩,hy⟩)]

section Parity

variable {G : Point → ℝ} {ν β : ℝ}

/-- Reflection reverses the orientation of the vertical integration. -/
theorem primitive_neg (hG : ∀ r z, G (-r,-z) = G (r,z)) (r d : ℝ) :
    (∫ v in (0:ℝ)..-d, G (-r,v)) = -(∫ v in (0:ℝ)..d, G (r,v)) := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := d) (fun v => G (-r,v))
  simp only [hG,neg_zero] at h
  rw [h,intervalIntegral.integral_symm]

theorem graphOp_neg (B : Weighted.Front) {f : p.Fourier (domain B.ε) m}
    (hf : Valid f) (hG : ∀ r z, G (-r,-z) = G (r,z))
    (t : p.I) (x : ℝ) {y : ℝ} (hy : y ∈ bands B.ε) :
    graphOp G (Weighted.p B) p.scale (output f) t (-x) (-y) =
      graphOp G (Weighted.p B) p.scale (output f) t x y := by
  unfold graphOp
  apply congrArg Neg.neg
  conv_lhs => rw [← integral_neg_eq_self]
  apply integral_congr_ae
  filter_upwards with r
  conv_lhs => rw [← integral_neg_eq_self]
  apply integral_congr_ae
  filter_upwards with z
  rw [Weighted.p_odd]
  by_cases hz : z ∈ bands B.ε
  · rw [show -x - p.scale t * -r = -(x - p.scale t * r) by ring,
      hf.odd t x hy,hf.odd t _ hz]
    rw [show -y - -z + -output f ((t,x),y) - -output f ((t,x-p.scale t*r),z) =
          -(y-z+output f ((t,x),y)-output f ((t,x-p.scale t*r),z)) by ring,
        primitive_neg hG,neg_mul_neg]
  · have hzero : Weighted.p B z = 0 := LevelVelocity.support_p B z (fun hu =>
      hz (hu.elim (fun h => Or.inl (interior_subset h)) (fun h => Or.inr (interior_subset h))))
    simp only [hzero,neg_zero,zero_mul]

theorem bracket_neg (B : Weighted.Front) {f : p.Fourier (domain B.ε) m}
    (hf : Valid f) (hG : ∀ r z, G (-r,-z) = G (r,z))
    {Ψ : Point → ℝ} (hΨ : ∀ X Y, Ψ (-X,-Y) = Ψ (X,Y))
    (t : p.I) {y : ℝ} (hy : y ∈ bands B.ε) (x : ℝ) :
    bracket G (Weighted.p B) p.scale (output f) ν β Ψ t (-y) (-x) =
      bracket G (Weighted.p B) p.scale (output f) ν β Ψ t y x := by
  rw [bracket,bracket,graphOp_neg B hf hG t x hy,hf.odd t x hy,neg_div,← neg_add,neg_sq,hΨ]

theorem deriv_neg (B : Weighted.Front) {f : p.Fourier (domain B.ε) m}
    (hf : Valid f) (hG : ∀ r z, G (-r,-z) = G (r,z))
    {Ψ : Point → ℝ} (hΨ : ∀ X Y, Ψ (-X,-Y) = Ψ (X,Y))
    (t : p.I) {y : ℝ} (hy : y ∈ bands B.ε) (x : ℝ) :
    deriv (bracket G (Weighted.p B) p.scale (output f) ν β Ψ t (-y)) (-x) =
      -deriv (bracket G (Weighted.p B) p.scale (output f) ν β Ψ t y) x := by
  have he := funext (bracket_neg (ν := ν) (β := β) B hf hG hΨ t hy)
  rw [← he,deriv_comp_neg,neg_neg]

theorem kernel_neg {ρ : ℝ → ℝ} (he : ∀ r, ρ (-r) = ρ r) (α d r z : ℝ) :
    LevelVelocity.Gd ρ α d (-r,-z) = LevelVelocity.Gd ρ α d (r,z) := by
  simp only [LevelVelocity.Gd_eq,CauchyKernel.cutoff,CauchyKernel.potential,neg_div,he,neg_sq]

end Parity
section Closed

theorem continuous_value (t : p.I) (x : ℝ) {y : ℝ} (hy : y ∈ bands ε) :
    Continuous (fun f : p.Fourier (domain ε) m => value f t x y) := by
  simp_rw [value_mem _ _ _ hy]
  exact (coordCLM (domain ε) m 0 ⟨y,mem hy⟩).continuous.comp
    (SlowProduct.Product.evalSpace _ t x).continuous

theorem closed : IsClosed {f : p.Fourier (domain ε) m | Valid f} := by
  simp only [Valid,Set.ofPred_forall,Set.ofPred_and]
  refine isClosed_iInter fun t => isClosed_iInter fun x => isClosed_iInter fun y =>
    isClosed_iInter fun hy => ?_
  have h := continuous_value (m := m) t x hy
  exact (isClosed_eq (Complex.continuous_im.comp h) continuous_const).inter
    (isClosed_eq (continuous_value t (-x) (neg_mem hy)) h.neg)

theorem value_zero (t : p.I) (x : ℝ) {y : ℝ} (hy : y ∈ bands ε) :
    value (0 : p.Fourier (domain ε) m) t x y = 0 := by
  rw [value_mem _ _ _ hy]
  have hs : synthesis 0 (0 : p.Fourier (domain ε) m) t x = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero C(p.I,Jet (domain ε) m) 1 (volume : Measure ℝ)] with k hk
    simp only [wave,Scales.Symbol.raw,hk,Pi.zero_apply,zero_apply,smul_zero]
  rw [hs,map_zero]

theorem zero : Valid (0 : p.Fourier (domain ε) m) := by
  intro t x y hy
  rw [value_zero t x hy,value_zero t (-x) (neg_mem hy),neg_zero,Complex.zero_im]
  exact ⟨rfl,rfl⟩

end Closed
section Dynamics

/-- The complex right-hand side supplied by the Fourier ODE. -/
def response (a : p.Flux (Jet (domain ε) m)) (f : p.Fourier (domain ε) m)
    (t : p.I) (x y : ℝ) : ℂ := profile (rhs a 0 f t x) y

theorem start (hg : a.Evolves f g) (x : ℝ) {y : ℝ} (hy : y ∈ bands ε) :
    value g 0 x y = 0 := by
  rw [value_mem g 0 x hy,SlowSynthesis.initial a hg,map_zero]

theorem derivative (h : p.L ≤ p.c) (hg : a.Evolves f g)
    (t : p.I) (x : ℝ) {y : ℝ} (hy : y ∈ bands ε) :
    HasDerivWithinAt (fun s => value g s x y) (response a f t x y) p.I t := by
  simp_rw [value_mem g _ x hy,response,profile,Compactness.rep_of_mem _ (mem hy)]
  exact ((coordCLM (domain ε) m 0 ⟨y,mem hy⟩).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt
    t.val (time_deriv a h hg 0 t x)

theorem vanish {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : ℝ → E} (h0 : w 0 = 0) (hd : ∀ t : p.I, HasDerivWithinAt w 0 p.I t)
    (t : p.I) : w t = 0 := by
  have h := (convex_Icc 0 p.T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := w) (f' := fun _ => 0) (C := 0) (fun s hs => hd ⟨s,hs⟩)
    (by simp) (left_mem_Icc.mpr p.time_pos.le) t.property
  rw [h0,sub_zero,zero_mul,norm_le_zero_iff] at h
  exact h

theorem invariant (h : p.L ≤ p.c) (hg : a.Evolves f g)
    (hr : ∀ t : p.I, ∀ x, ∀ y ∈ bands ε, (response a f t x y).im = 0 ∧
      response a f t (-x) (-y) = -response a f t x y) :
    Valid g := by
  intro t x y hy
  constructor
  · apply vanish (w := fun s => (value g s x y).im) (by rw [start hg x hy]; rfl) _ t
    intro s
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt s.val
      (derivative h hg s x hy)).congr_deriv (hr s x y hy).1
  · apply sub_eq_zero.mp
    apply vanish (w := fun s => value g s (-x) (-y) - -value g s x y)
      (by rw [start hg (-x) (neg_mem hy),start hg x hy,neg_zero,sub_zero]) _ t
    intro s
    exact ((derivative h hg s (-x) (neg_mem hy)).sub
      (derivative h hg s x hy).neg).congr_deriv (sub_eq_zero.mpr (hr s x y hy).2)

end Dynamics
end Basic
section Solution
variable {p : Scales} {m : ℕ} {R : ℝ}

variable (B : Weighted.Front) (G : Point → ℝ) (ν β : ℝ → ℝ) (Ψ : ℝ → Point → ℝ)

/-- The real physical right-hand side of (st:slowe). -/
def force (f : p.Fourier (domain B.ε) m) (t : p.I) (x y : ℝ) :=
  p.scale t * deriv (bracket G (Weighted.p B) p.scale (output f) (ν t) (β t) (Ψ t) t y) x

/-- Required flux identification. It concerns arbitrary inputs on the
ball, and in particular does not assume the existence of a solution. -/
def Represents (a : p.Flux (Jet (domain B.ε) m)) (R : ℝ) : Prop :=
  ∀ f : p.Fourier (domain B.ε) m, Valid f → ‖f‖ ≤ R → ∀ t : p.I, ∀ x, ∀ y ∈ bands B.ε,
    response a f t x y = (force B G ν β Ψ f t x y : ℂ)

/-- No derivative of the higher vertical jets is in this specification. -/
def Equation (f : p.Fourier (domain B.ε) m) : Prop :=
  ∀ x, ∀ y ∈ bands B.ε, output f ((0,x),y) = 0 ∧
    ∀ t : p.I, HasDerivWithinAt (fun s => output f ((s,x),y)) (force B G ν β Ψ f t x y) p.I t

variable {B G ν β Ψ} {a : p.Flux (Jet (domain B.ε) m)} {f : p.Fourier (domain B.ε) m}

theorem Represents.update (ha : Represents B G ν β Ψ a R)
    (hG : ∀ r z, G (-r,-z) = G (r,z))
    (hΨ : ∀ t : p.I, ∀ X Y, Ψ t (-X,-Y) = Ψ t (X,Y))
    (h : p.L ≤ p.c) (hf : Valid f) (hb : ‖f‖ ≤ R) :
    Valid (a.update f) := by
  apply invariant h (a.update_evolves f)
  intro t x y hy
  rw [ha f hf hb t x y hy,ha f hf hb t (-x) (-y) (neg_mem hy),force,force,
    deriv_neg B hf hG (hΨ t) t hy,mul_neg,Complex.ofReal_neg]
  exact ⟨rfl,rfl⟩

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
  apply ext B.small.1 he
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

/-- Existence and uniqueness among all real, centrally odd solutions
with the prescribed norm bound. -/
theorem solve (he : B.ε ≤ 1/10) (h : p.L ≤ p.c) (hs : a.Small R)
    (ha : Represents B G ν β Ψ a R) (hG : ∀ r z, G (-r,-z) = G (r,z))
    (hΨ : ∀ t : p.I, ∀ X Y, Ψ t (-X,-Y) = Ψ t (X,Y)) :
    ∃! f : p.Fourier (domain B.ε) m, Valid f ∧ ‖f‖ ≤ R ∧ Equation B G ν β Ψ f := by
  obtain ⟨f,hf,hb,hu,ht⟩ := a.invariant hs closed zero
    (fun _ hv hsize => ha.update hG hΨ h hv hsize)
  exact ⟨f,⟨hf,hb,ha.equation h hf hb hu⟩,
    fun g hg => ht g hg.2.1 (ha.evolves he h hg.1 hg.2.1 hg.2.2)⟩

end Solution
section Connection

open MatrixContinuity (rotatedGradient)
open LevelVelocity (Gd)
open StripTimes (epsilon)
open EarlyHigher (Time)
open EarlyKernel (Domain)

variable {m : ℕ} {p : Scales} {B : Weighted.Front} {ν β χ ρ : ℝ → ℝ}
    {Ψ : ℝ → Point → ℝ} {C α d T l : ℝ} {V : Domain T → Point}
    {a : p.Flux (Jet (domain B.ε) (m+2))} {f : p.Fourier (domain B.ε) (m+2)}

/-- Feed the very same physical solution into the early transport argument.
The exterior velocity is used only on its two transition bands. -/
theorem slow (he : B.ε ≤ 1/10) (h : p.L ≤ p.c)
    (hρ : HeatCutoff.Cutoff ρ C) (hα : 0 < α) (ha : α < 1) (hd : 0 < d)
    (hs : Icc 0 T ⊆ p.I) (hl : ContDiffOn ℝ 1 p.scale p.I)
    (hl' : ∀ t ∈ p.I, HasDerivWithinAt p.scale (-2*χ t*p.scale t) p.I t)
    (hΨ : ∀ t ∈ p.I, ∀ X Y : ℝ, 3/4 < |Y| → |Y| < 5/4 →
      DifferentiableAt ℝ (Ψ t) (X,Y))
    (hV : ∀ t : Time T, ∀ x : Point, 3/4 < |x.2| → |x.2| < 5/4 →
      V (t,x) = rotatedGradient (Ψ t) x)
    (hsmall : epsilon l ^ 3 ≤ 1/32) (hf : Valid f) (hb : ‖f‖ ≤ epsilon l ^ 3)
    (hr : Represents B (Gd ρ α d) ν β Ψ a (epsilon l ^ 3))
    (hu : Equation B (Gd ρ α d) ν β Ψ f) :
    EarlyGraph.Slow m B l (m+2).factorial p.I (output f) p.scale ν χ β
      (Kernel.velocity (Kernel.potential α (HeatKernel.coefficient α) ρ d⁻¹)) V := by
  have hev := hr.evolves he h hf hb hu
  have hi : UniqueDiffOn ℝ p.I := uniqueDiffOn_Icc p.time_pos
  have had := SlowProfile.admissible B he (by omega) h hev (hb.trans hsmall)
  have hp (t : ℝ) (ht : t ∈ p.I) : p.scale t ≠ 0 := ((p.bar_pos t).trans_le (p.lower t ht)).ne'
  obtain ⟨hw,ht⟩ := LevelVelocity.level (ν := ν) (β := β) hρ hα ha hd had hi isClosed_Icc
    hl hl' hp hΨ (fun t ht x y hy => (hu x y hy).2 ⟨t,ht⟩)
  refine ⟨hs,hi,had,fun t x _ hy => hf.odd ⟨t,hs t.property⟩ x hy,
    fun x y hy => (hu x y hy).1,fun t => SlowProfile.spatial B.small.1 he h ⟨t,hs t.property⟩,
    fun t => SlowProfile.physical B.small.1 he h hb ⟨t,hs t.property⟩,hw,?_⟩
  intro t x
  exact ht t (hs t.property) x.1 x.2 (V (t,x)) (hV t x)

end Connection
end Gsqg.SlowSymmetry

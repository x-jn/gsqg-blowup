module

public import Gsqg.SourceCouplingRealizes
public import Gsqg.SourceTailInitial
public import Gsqg.SourceCouplingSlow

@[expose] public section

/-!
# The assembled nonlinear potential in the physical closed ball

The wave inside Q is the evolving pair and its frozen tail. Only the
subtracted frozen potential carries the factor λ_f/λ. The same cutoff
function and slow graph occur in every application of the estimates.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Gsqg.GraphFront
namespace Gsqg.SourceCouplingPaid
open GraphLinear (Data)
open Weighted (Front both)
open LateSpace (Params)
open LateSourceScale (Initial)
open LateSourcePhysical (Potential)
open SourceQuadraticWindows (Physical)
open SourceCouplingInputs (Stage Slice Packet FieldPath packet size)
open SourceCouplingPrice (bound)
open SourceCouplingRealizes (wave quadratic)
open SourceTailInitial (output Paid)
open StripWave (mu)
open StripWaveTail (coeff)
open WaveAssembly (seed)
open StripTimes (nextScale)

set_option maxHeartbeats 700000
set_option maxRecDepth 6000

variable {p : Params} {F : Front} {P : Data (both F)}
    {α c₀ d f K G l L M U V N : ℝ}
    {ha : 0 < α} {h1 : α < 1} {he : F.ε ≤ 1/10} {hl : 0 ≤ f}
    {g : WaveCone.Frozen F ha h1 f (mu L) K G (WaveAssembly.pair F ha h1 f)}
    {w : WaveHigh.Series F he ha h1 f (mu L) hl (seed g 0)}
    {hd : 8 ≤ d} {z : ℝ → Slice F} {lam : ℝ → ℝ}

def frozen (p : Params) (lam : ℝ → ℝ)
    (w : WaveHigh.Series F he ha h1 f (mu L) hl (seed g 0)) : LateSourceScale.Field F p :=
  fun s x y => (f/lam s) • output (Mixed.assemble 0 (StripWaveEquation.nonlinear w s)) x y

theorem fifth {u : FieldPath F} (x : Packet p lam u z (coeff w) f M U V N)
    (hL : p.L = L) (h : Paid hd lam w p z)
    (hP : P.p = Weighted.p F) (hc : P.c = HeatKernel.coefficient α)
    (hα : P.α = α) (hχ : P.χ = fun r => GevreyBump.ρ (r/d)) :
    Initial p lam (wave (x.background P) - frozen p lam w) := by
  let a := x.background P
  refine h.2.2 a.K (fun _ => hP) (fun t => ?_) (fun _ => hα)
    (fun _ => rfl) (fun _ => hχ) a.pair.z (fun t => ?_)
  · change P.c = HeatKernel.coefficient P.α
    rw [hα,hc]
  · refine Eventually.of_forall fun k => ?_
    change WaveVarying.modes z t k + StripWaveAssembly.mode p.L f (coeff w) t k = _
    rw [hL]

/-- The leading constant is chosen before the scale and is independent
of the clock, the physical cutoff length and the selected waveform. -/
theorem actual {lo : ℝ} (hc : 0 < c₀) (hlo : 0 < lo) (n₆ n₇ : ℕ) (Λ B : ℝ)
    (P₀ : Data (both F)) (hp : P₀.p = Weighted.p F)
    (hc' : P₀.c = HeatKernel.coefficient P₀.α) (M U V N : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ {p : Params}, ∀ hL : p.L = nextScale l,
      ∀ {f : ℝ}, f ∈ Icc lo B → ∀ {lam shear : ℝ → ℝ},
      ∀ y : Physical p c₀ f Λ n₆ n₇ lam shear,
      ∀ (P : Data (both F)), P.α = P₀.α → P.c = P₀.c → P.ε = P₀.ε → P.p = P₀.p →
      ∀ {d : ℝ} {hd : 8 ≤ d}, P.χ = (fun r => GevreyBump.ρ (r/d)) →
      ∀ {K G : ℝ} {he : F.ε ≤ 1/10} {hl : 0 ≤ f}
        {g : WaveCone.Frozen F P₀.small P₀.upper f (mu p.L) K G
          (WaveAssembly.pair F P₀.small P₀.upper f)}
        {w : WaveHigh.Series F he P₀.small P₀.upper f (mu p.L) hl (seed g 0)}
        {u : FieldPath F} {z : ℝ → Slice F} {C : ℝ},
        Paid hd lam w p z →
        ∀ h : Stage p lam u z (coeff w) (seed g 1) f M U V C N Λ l,
        ∀ t : Potential F p,
          t.quadratic = quadratic ((packet hL y h).background P) (frozen p lam w) →
          Potential.Quadratic p lam (2*bound P₀ (size M U V N)) t := by
  filter_upwards [SourceCouplingRealizes.actual hc hlo n₆ n₇ Λ B P₀ hp M U V N] with l hr
  intro p hL f hf lam shear y P hα hC hε hP d hd hχ K G he hl g w u z C h₅ h t ht
  exact hr hL hf y P hα hC hε hP h _ t ht
    (fifth (packet hL y h) rfl h₅ (hP.trans hp) (hC.trans hc') hα hχ)


open SourceCouplingSlow (loss)

/-- Fixed reference for the universal coupling constant. Neither λ
nor χ of this reference is used to evaluate the physical graph. -/
def base (ha : 0 < α) (hu : α < 1) (F : Front) (he : F.ε ≤ 1/10) :
    Data (both F) where
  α := α
  c := HeatKernel.coefficient α
  ε := F.ε
  L := 1
  χ := fun _ => 1
  p := Weighted.p F
  small := ha
  upper := hu
  positive := (HeatKernel.coefficient_pos ha hu).le
  scale := zero_le_one
  cutoff := measurable_const
  bounded := by simp
  signed := KernelProfile.Signed.front F he
  shape := KernelProfile.both_eq F

def A (ha : 0 < α) (hu : α < 1) (F : Front) (he : F.ε ≤ 1/10)
    (lo U V N : ℝ) := 2*bound (base ha hu F he) (size (loss lo) U V N)

theorem A_nonneg (ha : 0 < α) (hu : α < 1) (F : Front) (he : F.ε ≤ 1/10)
    (lo U V N : ℝ) : 0 ≤ A ha hu F he lo U V N :=
  mul_nonneg (by norm_num) ENNReal.toReal_nonneg

def Actual (ha : 0 < α) (hu : α < 1) (F : Front) (he : F.ε ≤ 1/10)
    (lo c₀ U V N Λ : ℝ) (n₆ n₇ : ℕ) (l : ℝ) : Prop :=
  ∀ {p : Params}, ∀ hL : p.L = nextScale l,
    ∀ {f : ℝ}, f ∈ Icc lo U → ∀ {lam shear : ℝ → ℝ},
    ∀ y : Physical p c₀ f Λ n₆ n₇ lam shear,
    ∀ (P : Data (both F)), P.α = α → P.c = HeatKernel.coefficient α →
    P.ε = F.ε → P.p = Weighted.p F →
    ∀ {d : ℝ} {hd : 8 ≤ d}, P.χ = (fun r => GevreyBump.ρ (r/d)) →
    ∀ {K G : ℝ} {hl : 0 ≤ f}
      {g : WaveCone.Frozen F ha hu f (mu p.L) K G (WaveAssembly.pair F ha hu f)}
      {w : WaveHigh.Series F he ha hu f (mu p.L) hl (seed g 0)}
      {u : FieldPath F} {z : ℝ → Slice F} {C : ℝ},
      Paid hd lam w p z →
      ∀ h : Stage p lam u z (coeff w) (seed g 1) f (loss lo) U V C N Λ l,
      ∀ t : Potential F p,
        t.quadratic = quadratic ((packet hL y h).background P) (frozen p lam w) →
        Potential.Quadratic p lam (A ha hu F he lo U V N) t

theorem actual_atTop {lo : ℝ} (ha : 0 < α) (hu : α < 1) (F : Front) (he : F.ε ≤ 1/10)
    (hlo : 0 < lo) (hc₀ : 0 < c₀) (U V N Λ : ℝ) (n₆ n₇ : ℕ) :
    ∀ᶠ l : ℝ in atTop, Actual ha hu F he lo c₀ U V N Λ n₆ n₇ l := by
  filter_upwards [actual hc₀ hlo n₆ n₇ Λ U (base ha hu F he) rfl rfl (loss lo) U V N]
    with l h
  intro p hL f hf lam shear y P hα hc hε hp d hd hχ K G hl g w u z C hw hx t ht
  exact h hL hf y P hα hc hε hp hχ hw hx t ht

end Gsqg.SourceCouplingPaid

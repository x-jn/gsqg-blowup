module

public import Gsqg.StripData
public import Gsqg.InverseTrace
public import Gsqg.PartialGradient

@[expose] public section

/-!
# The last contradiction in the outer induction

Index zero is the first strip. We use the derivative-on-the-scalar version
of the last estimate in §6. The only Lipschitz constant required is for the
one smooth solution associated with a single fixed datum. It may depend on
this datum, even if a whole family of solutions exists.
-/

noncomputable section
namespace Gsqg.Outer

open Set StripSpace StripSpace.Parameters
open scoped ContDiff

variable {b : Parameters} {x : b.space} {T C : ℝ} {θ : Path} {u : Velocity}

/-- The passive scalars used to form the partial sums. Their active velocity
is prescribed separately and is the same for every index. -/
structure Passives (b : Parameters) (x : b.space) (T : ℝ) (u : Velocity)
    (q : ℕ → Path) : Prop where
  initial : ∀ j, q j 0 = profile x j
  smooth : ∀ j, ContDiffOn ℝ ∞ (Function.uncurry (q j)) (Icc 0 T ×ˢ (univ : Set Point))
  periodic : ∀ j, ∀ t ∈ Icc 0 T, Periodic (q j t)
  transport : ∀ j, ∀ r ∈ Icc 0 T, ∀ z, HasDerivWithinAt (fun t => q j t z)
    (-(fderiv ℝ (q j r) z (u r z))) (Icc 0 T) r

/-- The physical scalar P at the terminal time, before taking its velocity. -/
def terminal (b : Parameters) (x : b.space) (T : ℝ) (q : ℕ → Path)
    (s : Finset ℕ) (z : Point) : ℝ :=
  ∑ j ∈ s, b.amplitude x j * (q j T z - 1)

variable {q : ℕ → Path} (h : Solves b.α (b.series univ x) T θ u)
  (hq : Passives b x T u q)

def endpoint (h : Solves b.α (b.series univ x) T θ u) : Icc 0 T :=
  ⟨T, right_mem_Icc.mpr h.positive.le⟩

include hq in
theorem pullback (s : Finset ℕ) :
    terminal b x T q s = fun z =>
      (b.partialSum s x ∘ InverseTrace.back h (endpoint h)) z - ∑ j ∈ s, b.amplitude x j := by
  funext z
  simp only [terminal, mul_sub, mul_one, Finset.sum_sub_distrib]
  congr 1
  have e := InverseTrace.finite_sum h (endpoint h) hq.smooth hq.transport (b.amplitude x) s z
  simp only [hq.initial] at e
  exact e

include hq in
theorem smooth_pullback (s : Finset ℕ) :
    SmoothPeriodic (b.partialSum s x ∘ InverseTrace.back h (endpoint h)) := by
  have eq : b.partialSum s x ∘ InverseTrace.back h (endpoint h) =
      fun z => ∑ j ∈ s, b.amplitude x j * q j T z := by
    funext z
    have e := InverseTrace.finite_sum h (endpoint h) hq.smooth hq.transport (b.amplitude x) s z
    simp only [hq.initial] at e
    exact e.symm
  rw [eq]
  have hT : T ∈ Icc 0 T := (endpoint h).property
  constructor
  · apply ContDiff.sum
    intro j _
    apply contDiff_const.mul
    exact (hq.smooth j).comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun z => ⟨hT, mem_univ z⟩)
  · intro z k
    simp only [fun j => hq.periodic j T hT z k]

theorem velocity_sub_const {α : ℝ} (hα : α ≤ 2) {f : Field} (hf : SmoothPeriodic f) (c : ℝ) :
    Synthesis.velocity α (fun z => f z - c) = Synthesis.velocity α f := by
  have hg : SmoothPeriodic (fun z => f z - c) :=
    ⟨hf.1.sub contDiff_const, fun z k => by simp only [hf.2 z k]⟩
  exact FourierUnique.velocity_unique (Synthesis.velocity_smooth hα hg).continuous
    (Synthesis.velocity_smooth hα hf).continuous (Synthesis.velocity_periodic _ _)
    (Synthesis.velocity_periodic _ _) (Synthesis.velocity_law hα hg)
    (Shift.velocity_sub_const hf.1.continuous (Synthesis.velocity_law hα hf) c)

variable (hc : 0 < b.c) (hL : 1 < b.L 0)
  (hstep : ∀ n, b.L (n+1) = b.L n ^ (5/4 : ℝ))
  (hα : b.α < 1) (hC : 0 ≤ C) (hb : Uniqueness.OperatorBound b.α C)

include hc hL hstep hα hC hb h hq in
theorem uniform_terminal :
    ∃ B : ℝ, ∀ s, ‖fderiv ℝ (Synthesis.velocity b.α (terminal b x T q s)) 0‖ ≤ B := by
  have hα' : b.α ≤ 2 := by linarith
  obtain ⟨K,hK⟩ := InverseTrace.lipschitz h
  obtain ⟨B,hB⟩ := b.transported_velocity_bound hc hL hstep hα' hC hb K
  refine ⟨B, fun s => ?_⟩
  have hs := smooth_pullback h hq s
  rw [pullback h hq, velocity_sub_const hα' hs]
  exact hB s x _ (hK (endpoint h)) hs

include hc hL hstep hα hC hb h hq in
theorem no_growth {c : ℝ} (hpos : 0 < c) :
    ¬∀ n : ℕ, c * Scales.H (b.L 0) n ≤
      ‖fderiv ℝ (Synthesis.velocity b.α (terminal b x T q (Finset.range (n+1)))) 0‖ := by
  intro grow
  obtain ⟨B,hB⟩ := uniform_terminal h hq hc hL hstep hα hC hb
  exact Scales.no_uniform_bound hL hpos grow ⟨B, fun n => hB (Finset.range (n+1))⟩

end Gsqg.Outer

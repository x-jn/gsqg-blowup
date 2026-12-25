module

public import Gsqg.Constant
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Gsqg.Transport
public import Gsqg.EnergyUnique
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Prod

@[expose] public section

/-!
# Central symmetry in ou:local (iii)

In both spatial coordinates simultaneously, reflection preserves the
frequency lattice and conjugates the velocity operator to its negative.
Uniqueness of the actual closed solutions then yields symmetry of the
active scalar, of the flow and of every even scalar transported by it.
-/
noncomputable section

open MeasureTheory Set Gsqg.Transport
open scoped ContDiff

namespace Gsqg.Reflection

variable {α S : ℝ} {f : Field} {θ : Path} {u : Velocity}

theorem cell_reflected : Neg.neg ⁻¹' cell = cell := by
  ext z
  rw [mem_preimage, cell, neg_mem_Icc_iff]
  simp

theorem integral_reflect (F : Point → ℂ) :
    (∫ z in cell, F (-z)) = ∫ z in cell, F z := by
  have hp : MeasurePreserving Neg.neg (volume : Measure Point) volume := by
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (Measure.measurePreserving_neg (volume : Measure ℝ))
  have h := hp.setIntegral_preimage_emb measurableEmbedding_neg F cell
  rwa [cell_reflected] at h

theorem phase_reflect (k : Mode) (x : Point) : Shift.phase (-k) (-x) = Shift.phase k x := by
  simp [Shift.phase]

theorem fourier_reflect (g : Field) (k : Mode) :
    fourier (fun x => g (-x)) k = fourier g (-k) := by
  change _ • (∫ x in cell, (g (-x) : ℂ) * Shift.phase k x) =
    _ • (∫ x in cell, (g x : ℂ) * Shift.phase (-k) x)
  rw [← integral_reflect (fun x => (g x : ℂ) * Shift.phase (-k) x)]
  simp_rw [phase_reflect]

theorem fourier_neg_reflect (g : Field) (k : Mode) :
    fourier (fun x => -g (-x)) k = -fourier g (-k) := by
  rw [← fourier_reflect]
  simp only [fourier, Complex.ofReal_neg, neg_mul, integral_neg, smul_neg]

theorem velocity_reflect {v : Point → Point} (h : VelocityLaw α f v) :
    VelocityLaw α (fun x => f (-x)) (fun x => -v (-x)) := by
  intro k
  simp only [Prod.fst_neg, Prod.snd_neg, fourier_neg_reflect (fun z => (v z).1),
    fourier_neg_reflect (fun z => (v z).2), fourier_reflect,
    (h (-k)).1, (h (-k)).2, Constant.symbol_neg, Int.cast_neg]
  constructor <;> ring

theorem periodic_reflect {E : Type*} {g : Point → E} (h : Periodic g) :
    Periodic (fun x => g (-x)) := by
  intro x k
  have hk : lattice (-k) = -lattice k := by simp [lattice]
  simpa only [neg_add, hk] using h (-x) (-k)

/-- Invariance of the whole one-sided closed-cylinder problem, without
any symmetry hypothesis on the datum. -/
theorem solves_reflect (h : Solves α f S θ u) :
    Solves α (fun x => f (-x)) S (fun t x => θ t (-x)) (fun t x => -u t (-x)) where
  positive := h.positive
  initial := by simp only [h.initial]
  smooth := h.smooth.comp (contDiffOn_fst.prodMk contDiffOn_snd.neg)
    (fun _ hp => ⟨hp.1, trivial⟩)
  velocitySmooth := (h.velocitySmooth.comp (s := Icc 0 S ×ˢ (univ : Set Point))
    (contDiffOn_fst.prodMk contDiffOn_snd.neg)
    (fun _ hp => ⟨hp.1, trivial⟩)).neg
  periodic t ht := periodic_reflect (h.periodic t ht)
  velocityPeriodic t ht x k := congrArg Neg.neg (periodic_reflect (h.velocityPeriodic t ht) x k)
  law t ht := velocity_reflect (h.law t ht)
  transport t ht x := by
    have hd : HasFDerivAt (fun z => θ t (-z))
        ((fderiv ℝ (θ t) (-x)).comp (-ContinuousLinearMap.id ℝ Point)) x :=
      (((Lifetime.slice h ht).1.differentiable (by simp) (-x)).hasFDerivAt).comp x
        (hasFDerivAt_id (𝕜 := ℝ) x).neg
    rw [hd.fderiv, ContinuousLinearMap.comp_apply,
      show (-ContinuousLinearMap.id ℝ Point) (-u t (-x)) = u t (-x) from neg_neg _]
    exact h.transport t ht (-x)

/-- The active scalar remains even, and the velocity is odd. -/
theorem symmetry (hα : α ≤ 1) (h : Solves α f S θ u) (hf : ∀ x, f (-x) = f x)
    {t : ℝ} (ht : t ∈ Icc 0 S) (x : Point) :
    θ t (-x) = θ t x ∧ u t (-x) = -u t x := by
  have hs := solves_reflect h
  rw [show (fun x => f (-x)) = f from funext hf] at hs
  obtain ⟨hθ, hu⟩ := EnergyUnique.unique_closed hα hs h
  have he : -u t (-x) = u t x := congrFun (hu ht) x
  exact ⟨congrFun (hθ ht) x, by rw [← he, neg_neg]⟩

theorem flow_reflect (hα : α ≤ 1) (h : Solves α f S θ u) (hf : ∀ x, f (-x) = f x)
    (a b : Icc 0 S) (x : Point) : flow h a b (-x) = -flow h a b x := by
  have hn : Trajectory S u (fun r => -tracePath h a x r) := by
    intro r hr
    rw [(symmetry hα h hf hr _).2]
    exact (trace_solves h a x r hr).neg
  exact trajectory_unique h a.property (trace_solves h a _) hn
    (by rw [trace_start, trace_start]) b.property

theorem origin_fixed (hα : α ≤ 1) (h : Solves α f S θ u) (hf : ∀ x, f (-x) = f x)
    (a b : Icc 0 S) : flow h a b 0 = 0 := by
  apply flow_zero
  intro t ht
  have he := (symmetry hα h hf ht 0).2
  rw [neg_zero] at he
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  rw [Prod.fst_neg] at h₁
  rw [Prod.snd_neg] at h₂
  exact Prod.ext (by change (u t 0).1 = 0; linarith) (by change (u t 0).2 = 0; linarith)

theorem origin_value (hα : α ≤ 1) (h : Solves α f S θ u) (hf : ∀ x, f (-x) = f x)
    {t : ℝ} (ht : t ∈ Icc 0 S) : θ t 0 = f 0 := by
  have he := flow_transport h ⟨0,left_mem_Icc.mpr h.positive.le⟩ ⟨t,ht⟩ 0
  rw [origin_fixed hα h hf] at he
  exact he.trans (congrFun h.initial 0)

/-- An even passive scalar transported by the very same velocity stays even. -/
theorem passive_even (hα : α ≤ 1) (h : Solves α f S θ u) (hf : ∀ x, f (-x) = f x)
    {q : Path} (hs : ContDiffOn ℝ ∞ (Function.uncurry q) (Icc 0 S ×ˢ (univ : Set Point)))
    (hp : ∀ r ∈ Icc 0 S, ∀ x, HasDerivWithinAt (fun z => q z x)
      (-(fderiv ℝ (q r) x (u r x))) (Icc 0 S) r)
    (hq : ∀ x, q 0 (-x) = q 0 x) {t : ℝ} (ht : t ∈ Icc 0 S) (x : Point) :
    q t (-x) = q t x := by
  let a : Icc 0 S := ⟨0,left_mem_Icc.mpr h.positive.le⟩
  let b : Icc 0 S := ⟨t,ht⟩
  have he : q t = q 0 ∘ flow h b a := passive_pullback h a b hs hp
  rw [he, Function.comp_apply, Function.comp_apply, flow_reflect hα h hf, hq]

end Gsqg.Reflection

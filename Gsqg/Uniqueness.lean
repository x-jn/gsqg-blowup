module

public import Gsqg.Lifetime
public import Gsqg.Quotient
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Smooth uniqueness by the maximum principle

A comparison argument for `ou:local` (i) and (ii) that uses the integrable
velocity kernel when α < 1. A single reference solution supplies the gradient
bound. We work on the closed time interval, without imposing any equation at
negative times or beyond the right endpoint.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace Gsqg.Uniqueness

variable {α S C L t : ℝ} {f g : Field} {θ ψ : Path} {u v : Velocity} {x : Point}

/-- The L∞ estimate required of the spatial multiplier alone. -/
def OperatorBound (α C : ℝ) : Prop :=
  ∀ {f g : Field} {u v : Point → Point}, SmoothPeriodic f → SmoothPeriodic g →
    Continuous u → Continuous v → Periodic u → Periodic v →
    VelocityLaw α f u → VelocityLaw α g v →
    ∀ M : ℝ, (∀ y ∈ cell, |f y - g y| ≤ M) → ∀ x ∈ cell, ‖u x - v x‖ ≤ C * M

/-- Physical version of Lemma 6.2. Integration is with respect to cell area,
so the kernel Fourier coefficients include the area normalization. -/
def Represents (α : ℝ) (K : Point → Point) : Prop :=
  ∀ {f : Field} {u : Point → Point}, SmoothPeriodic f → Continuous u → Periodic u →
    VelocityLaw α f u → ∀ x ∈ cell, u x = ∫ z in cell, f (x - z) • K z

theorem lift_bound (hf : Periodic f) (hg : Periodic g) {M : ℝ}
    (hM : ∀ x ∈ cell, |f x - g x| ≤ M) (y : Point) : |f y - g y| ≤ M := by
  obtain ⟨x, hx, k, rfl⟩ := Quotient.exists_cell y
  rw [hf, hg]
  exact hM x hx

theorem operator_of_kernel {K : Point → Point} (hK : IntegrableOn K cell)
    (hrep : Represents α K) : OperatorBound α (∫ z in cell, ‖K z‖) := by
  intro f g u v hf hg hu hv hpu hpv hlu hlv M hM x hx
  have hInt (a : Field) (ha : SmoothPeriodic a) :
      IntegrableOn (fun z => a (x - z) • K z) cell := by
    have hc : Continuous (fun z => a (x - z)) :=
      ha.1.continuous.comp (continuous_const.sub continuous_id)
    obtain ⟨B, hb⟩ := Gradient.cell_compact.exists_bound_of_continuousOn hc.continuousOn
    exact hK.integrable.bdd_smul B hc.aestronglyMeasurable
      ((ae_restrict_mem Gradient.cell_compact.measurableSet).mono hb)
  rw [hrep hf hu hpu hlu x hx, hrep hg hv hpv hlv x hx,
    ← integral_sub (hInt f hf) (hInt g hg), ← integral_mul_const]
  apply norm_integral_le_of_norm_le (hK.integrable.norm.mul_const M)
  apply Eventually.of_forall
  intro z
  rw [← sub_smul, norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_left (lift_bound hf.2 hg.2 hM (x - z)) (norm_nonneg _)

theorem velocity_continuous (h : Solves α f S θ u) (ht : t ∈ Icc 0 S) :
    Continuous (u t) :=
  h.velocitySmooth.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
    (fun _ => ⟨ht, trivial⟩)

theorem velocity_bound (hb : OperatorBound α C) (h : Solves α f S θ u)
    (k : Solves α g S ψ v) (ht : t ∈ Icc 0 S) (M : ℝ)
    (hM : ∀ y ∈ cell, |θ t y - ψ t y| ≤ M) (x : Point) (hx : x ∈ cell) :
    ‖u t x - v t x‖ ≤ C * M :=
  hb (Lifetime.slice h ht) (Lifetime.slice k ht)
    (velocity_continuous h ht) (velocity_continuous k ht)
    (h.velocityPeriodic t ht) (k.velocityPeriodic t ht) (h.law t ht) (k.law t ht) M hM x hx

/-- At a positive-time maximum the derivative from the left is nonnegative,
including when the maximum occurs at the terminal time. -/
theorem time_deriv_nonneg {F : ℝ → ℝ} {d : ℝ} (ht : t ∈ Icc 0 S) (ht0 : 0 < t)
    (hm : IsMaxOn F (Icc 0 S) t) (hd : HasDerivWithinAt F d (Icc 0 S) t) : 0 ≤ d := by
  have hseg := (convex_Icc (𝕜 := ℝ) (0 : ℝ) S).segment_subset ht
    (left_mem_Icc.mpr (ht.1.trans ht.2))
  have hn := hm.isLocalMaxOn.hasFDerivWithinAt_nonpos hd.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset hseg)
  rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, zero_sub, neg_mul, neg_nonpos] at hn
  exact nonneg_of_mul_nonneg_right hn ht0

/-- At a spatial maximum on the torus the two differentials agree. This
also handles maxima on the edges of the square by lifting them to the plane. -/
theorem spatial_match (hf : SmoothPeriodic f) (hg : SmoothPeriodic g)
    (hm : ∀ y ∈ cell, |f y - g y| ≤ f x - g x) : fderiv ℝ f x = fderiv ℝ g x := by
  have hh : IsMaxOn (f - g) univ x :=
    fun y _ => (le_abs_self _).trans (lift_bound hf.2 hg.2 hm y)
  have hd := (hh.isLocalMax univ_mem).fderiv_eq_zero
  rw [fderiv_sub (hf.1.differentiable (by simp) x) (hg.1.differentiable (by simp) x)] at hd
  exact sub_eq_zero.mp hd

/-- A strictly positive signed maximum of the weighted absolute difference
cannot occur at a positive time. -/
private theorem no_positive_max (hb : OperatorBound α C) (h : Solves α f S θ u)
    (k : Solves α g S ψ v) (ht : t ∈ Icc 0 S) (ht0 : 0 < t) (hx : x ∈ cell)
    (hL : min ‖fderiv ℝ (θ t) x‖ ‖fderiv ℝ (ψ t) x‖ ≤ L)
    (hp : 0 < θ t x - ψ t x)
    (hm : ∀ s ∈ Icc 0 S, ∀ y ∈ cell,
      |θ s y - ψ s y| * Real.exp (-(L * C + 1) * s) ≤
      (θ t x - ψ t x) * Real.exp (-(L * C + 1) * t)) : False := by
  let B := L * C + 1
  let D := θ t x - ψ t x
  have hM (y : Point) (hy : y ∈ cell) : |θ t y - ψ t y| ≤ D :=
    le_of_mul_le_mul_right (hm t ht y hy) (Real.exp_pos _)
  have hd := spatial_match (Lifetime.slice h ht) (Lifetime.slice k ht) hM
  rw [← hd, min_self] at hL
  have hv := velocity_bound hb h k ht D hM x hx
  let P := fderiv ℝ (θ t) x
  have hF : P (v t x - u t x) ≤ L * C * D := by
    calc
      _ ≤ ‖P (v t x - u t x)‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
      _ ≤ ‖P‖ * ‖v t x - u t x‖ := P.le_opNorm _
      _ ≤ L * (C * D) := by
        rw [norm_sub_rev]
        exact mul_le_mul hL hv (norm_nonneg _) ((norm_nonneg _).trans hL)
      _ = _ := (mul_assoc ..).symm
  have hD : HasDerivWithinAt (fun s => θ s x - ψ s x)
      (P (v t x - u t x)) (Icc 0 S) t := by
    apply ((h.transport t ht x).sub (k.transport t ht x)).congr_deriv
    rw [← hd, map_sub]
    dsimp [P]
    ring
  have he : HasDerivWithinAt (fun s => Real.exp (-B * s))
      (Real.exp (-B * t) * -B) (Icc 0 S) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (-B)).exp.hasDerivWithinAt
  have hmax : IsMaxOn (fun s => (θ s x - ψ s x) * Real.exp (-B * s)) (Icc 0 S) t :=
    fun s hs => (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
      (hm s hs x hx)
  have hn := time_deriv_nonneg ht ht0 hmax (hD.mul he)
  have hstrict : P (v t x - u t x) < B * D := by
    dsimp [B, D] at *
    linarith
  have hneg := mul_lt_mul_of_pos_right hstrict (Real.exp_pos (-B * t))
  change 0 ≤ P (v t x - u t x) * Real.exp (-B * t) + D * (Real.exp (-B * t) * -B) at hn
  linarith

/-- A quantitative comparison on [0,S]. The gradient estimate is required
only on the first solution. The one extra unit in the exponent makes every
possible positive maximum at positive time strict. -/
theorem compare (hb : OperatorBound α C) (h : Solves α f S θ u)
    (k : Solves α g S ψ v)
    (hL : ∀ t ∈ Icc 0 S, ∀ x ∈ cell, ‖fderiv ℝ (θ t) x‖ ≤ L)
    {M : ℝ} (hM : ∀ y ∈ cell, |f y - g y| ≤ M)
    (t : ℝ) (ht : t ∈ Icc 0 S) (x : Point) :
    |θ t x - ψ t x| ≤ M * Real.exp ((L * C + 1) * t) := by
  let B := L * C + 1
  let F : ℝ × Point → ℝ := fun z => |θ z.1 z.2 - ψ z.1 z.2| * Real.exp (-B * z.1)
  have hF : ContinuousOn F (Icc 0 S ×ˢ cell) := by
    have hsub := h.smooth.continuousOn.sub k.smooth.continuousOn
    have he : Continuous (fun z : ℝ × Point => Real.exp (-B * z.1)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_fst)
    exact (hsub.abs.mono (prod_mono_right (subset_univ cell))).mul he.continuousOn
  have hne : (Icc 0 S ×ˢ cell).Nonempty :=
    (nonempty_Icc.mpr h.positive.le).prod Gradient.cell_nonempty
  obtain ⟨⟨r,y⟩, ⟨hr, hy⟩, hm⟩ :=
    (isCompact_Icc.prod Gradient.cell_compact).exists_isMaxOn hne hF
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM y hy)
  have htop : F (r,y) ≤ M := by
    by_contra! hgt
    have hr0 : 0 < r := by
      rcases (show 0 ≤ r from hr.1).eq_or_lt with heq | hlt
      · subst r
        exact False.elim (hgt.not_ge (by simpa [F, h.initial, k.initial] using hM y hy))
      · exact hlt
    have hd : θ r y - ψ r y ≠ 0 := by
      intro heq
      exact hgt.not_ge (by simpa [F, heq] using hM0)
    rcases lt_or_gt_of_ne hd with hneg | hpos
    · have hp := sub_pos.mpr (sub_neg.mp hneg)
      apply no_positive_max hb k h hr hr0 hy ((min_le_right ..).trans (hL r hr y hy)) hp
      intro s hs z hz
      have hzy : F (s,z) ≤ F (r,y) := hm ⟨hs, hz⟩
      rw [abs_sub_comm]
      simpa only [F, B, abs_of_neg hneg, neg_sub] using hzy
    · apply no_positive_max hb h k hr hr0 hy ((min_le_left ..).trans (hL r hr y hy)) hpos
      intro s hs z hz
      have hzy : F (s,z) ≤ F (r,y) := hm ⟨hs, hz⟩
      simpa only [F, B, abs_of_pos hpos] using hzy
  apply lift_bound (h.periodic t ht) (k.periodic t ht) _ x
  intro z hz
  have hfin : F (t,z) ≤ M := (hm (show (t,z) ∈ Icc 0 S ×ˢ cell from ⟨ht,hz⟩)).trans htop
  change |θ t z - ψ t z| * Real.exp (-B * t) ≤ M at hfin
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv] at hfin
  exact (div_le_iff₀ (Real.exp_pos _)).mp hfin

/-- The comparison constant exists and is uniform over all comparison
solutions on the same closed interval. -/
theorem comparison_constant (hb : OperatorBound α C) (h : Solves α f S θ u) :
    ∃ B : ℝ, ∀ {g : Field} {ψ : Path} {v : Velocity}, Solves α g S ψ v →
      ∀ M : ℝ, (∀ y ∈ cell, |f y - g y| ≤ M) →
      ∀ t ∈ Icc 0 S, ∀ x : Point, |θ t x - ψ t x| ≤ M * Real.exp (B * t) := by
  obtain ⟨L,hL⟩ := (isCompact_Icc.prod Gradient.cell_compact).exists_bound_of_continuousOn
    ((Gradient.continuousOn_spatial _ h.smooth).mono (prod_mono_right (subset_univ cell)))
  exact ⟨L * C + 1, fun {_} {_} {_} k _ hM =>
    compare hb h k (fun t ht x hx => hL (t,x) ⟨ht,hx⟩) hM⟩

theorem unique_closed (hb : OperatorBound α C) : Lifetime.UniqueClosed α := by
  intro f S θ ψ u v h k
  obtain ⟨_, hB⟩ := comparison_constant hb h
  have hzero (t : ℝ) (ht : t ∈ Icc 0 S) (x : Point) : |θ t x - ψ t x| ≤ 0 := by
    simpa using hB k 0 (fun _ _ => by simp) t ht x
  constructor
  · intro t ht
    exact funext fun x => sub_eq_zero.mp (abs_nonpos_iff.mp (hzero t ht x))
  · intro t ht
    funext x
    obtain ⟨y, hy, l, rfl⟩ := Quotient.exists_cell x
    rw [h.velocityPeriodic t ht, k.velocityPeriodic t ht]
    have hv := velocity_bound hb h k ht 0 (fun z _ => hzero t ht z) y hy
    rw [mul_zero, norm_le_zero_iff, sub_eq_zero] at hv
    exact hv

/-- Uniqueness on overlaps from the physical kernel representation alone. -/
theorem unique_of_kernel {K : Point → Point} (hK : IntegrableOn K cell)
    (hrep : Represents α K) : Lifetime.UniqueClosed α :=
  unique_closed (operator_of_kernel hK hrep)

/-- The three remaining inputs concern the spatial multiplier, local
existence on bounded energy sets, and the differential energy inequality. -/
theorem local_theory {K : Point → Point} {A : Field → ℝ}
    (hK : IntegrableOn K cell) (hrep : Represents α K)
    (h0 : Lifetime.UniformDuration α A) (ha : Lifetime.EnergyEstimate α A) :
    LocalTheory α :=
  Lifetime.local_theory_of_energy (unique_of_kernel hK hrep) h0 ha

end Gsqg.Uniqueness

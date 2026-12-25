module

public import Gsqg.Velocity
public import Gsqg.UniformDecay
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Normed.Operator.Prod

@[expose] public section

/-!
# Joint smoothness up to both time endpoints

For the velocity in `in:eq` and Lemma 6.3, sum the Fourier series on the
closed time slab. Differentiate first on its open interior and pass to the
boundary using the continuous sum of the derivatives there. No regularity of
the input outside the closed time interval enters this argument.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section
namespace Gsqg.JointSmooth

section Series

variable {ι : Type*} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {s : Set E} {f : ι → E → F}

/-- Termwise first derivative on the closure of an open convex domain. -/
theorem hasFDerivWithinAt_sum
    (ho : IsOpen s) (hc : Convex ℝ s) (hu : UniqueDiffOn ℝ (closure s))
    (hf : ∀ j, ContDiffOn ℝ ∞ (f j) (closure s))
    {u v : ι → ℝ} (hu₀ : Summable u) (hv : Summable v)
    (hb : ∀ j x, x ∈ closure s → ‖f j x‖ ≤ u j)
    (hd : ∀ j x, x ∈ closure s → ‖fderivWithin ℝ (f j) (closure s) x‖ ≤ v j)
    (x : E) (hx : x ∈ closure s) :
    HasFDerivWithinAt (fun y => ∑' j, f j y)
      (∑' j, fderivWithin ℝ (f j) (closure s) x) (closure s) x := by
  let d (j : ι) := fderivWithin ℝ (f j) (closure s)
  have h₀ : ContinuousOn (fun y => ∑' j, f j y) (closure s) :=
    continuousOn_tsum (fun j => (hf j).continuousOn) hu₀ hb
  have h₁ : ContinuousOn (fun y => ∑' j, d j y) (closure s) :=
    continuousOn_tsum (fun j => (hf j).continuousOn_fderivWithin hu (by simp)) hv hd
  have h (y : E) (hy : y ∈ s) :
      HasFDerivAt (fun z => ∑' j, f j z) (∑' j, d j y) y := by
    refine hasFDerivAt_tsum_of_isPreconnected (f' := d) hv ho hc.isPreconnected
      (fun j z hz => ?_) (fun j z hz => hd j z (subset_closure hz))
      hy (.of_norm_bounded hu₀ fun j => hb j y (subset_closure hy)) hy
    exact (((hf j).differentiableOn (by simp)) z
      (subset_closure hz)).hasFDerivWithinAt.hasFDerivAt
        (mem_of_superset (ho.mem_nhds hz) subset_closure)
  refine hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun y hy => (h y hy).differentiableAt.differentiableWithinAt) hc ho
    (fun y hy => (h₀ y hy).mono subset_closure) ?_
  exact ((h₁ x hx).mono subset_closure).tendsto.congr'
    (eventuallyEq_of_mem self_mem_nhdsWithin fun y hy => (h y hy).fderiv.symm)

/-- Uniform summable bounds on all within-derivatives suffice on a closed slab.
The induction also applies to operator-valued summands at each derivative order. -/
theorem smooth_sum
    (ho : IsOpen s) (hc : Convex ℝ s) (hu : UniqueDiffOn ℝ (closure s))
    (hf : ∀ j, ContDiffOn ℝ ∞ (f j) (closure s))
    (hb : ∀ n : ℕ, ∃ b : ι → ℝ, Summable b ∧
      ∀ j x, x ∈ closure s → ‖iteratedFDerivWithin ℝ n (f j) (closure s) x‖ ≤ b j) :
    ContDiffOn ℝ ∞ (fun x => ∑' j, f j x) (closure s) := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing F with
  | zero =>
    obtain ⟨b, hbs, h⟩ := hb 0
    simp only [norm_iteratedFDerivWithin_zero] at h
    rw [Nat.cast_zero, contDiffOn_zero]
    exact continuousOn_tsum (fun j => (hf j).continuousOn) hbs h
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hu]
    let d (j : ι) := fderivWithin ℝ (f j) (closure s)
    have hfd (j : ι) : ContDiffOn ℝ ∞ (d j) (closure s) :=
      (hf j).fderivWithin hu (by simp)
    have hbd (m : ℕ) : ∃ b : ι → ℝ, Summable b ∧
        ∀ j x, x ∈ closure s → ‖iteratedFDerivWithin ℝ m (d j) (closure s) x‖ ≤ b j := by
      obtain ⟨b, hbs, h⟩ := hb (m + 1)
      refine ⟨b, hbs, fun j x hx => ?_⟩
      unfold d
      rw [norm_iteratedFDerivWithin_fderivWithin hu hx]
      exact h j x hx
    obtain ⟨u, hus, hv₀⟩ := hb 0
    obtain ⟨v, hvs, hv₁⟩ := hbd 0
    simp only [norm_iteratedFDerivWithin_zero] at hv₀ hv₁
    exact ⟨by simp, _, ih hfd hbd,
      hasFDerivWithinAt_sum ho hc hu hf hus hvs hv₀ hv₁⟩

end Series

section Slab

open Synthesis

/-- Closed slab used in the definition of `Solves`. -/
def slab (S : ℝ) : Set (ℝ × Point) := Icc 0 S ×ˢ (univ : Set Point)

variable {S : ℝ}

theorem slab_unique (hS : 0 < S) : UniqueDiffOn ℝ (slab S) :=
  (uniqueDiffOn_Icc hS).prod uniqueDiffOn_univ

theorem smooth_sum_slab {f : Mode → ℝ × Point → ℂ} (hS : 0 < S)
    (hf : ∀ k, ContDiffOn ℝ ∞ (f k) (slab S))
    (hb : ∀ n : ℕ, ∃ b : Mode → ℝ, Summable b ∧
      ∀ k p, p ∈ slab S → ‖iteratedFDerivWithin ℝ n (f k) (slab S) p‖ ≤ b k) :
    ContDiffOn ℝ ∞ (fun p => ∑' k, f k p) (slab S) := by
  have he : closure (Ioo 0 S ×ˢ (univ : Set Point)) = slab S := by
    rw [closure_prod_eq, closure_Ioo hS.ne, closure_univ, slab]
  have hu := slab_unique hS
  rw [← he] at hu hf hb ⊢
  exact smooth_sum (isOpen_Ioo.prod isOpen_univ)
    ((convex_Ioo _ _).prod convex_univ) hu hf hb

/-- Lifting a time coefficient to the slab incurs no derivative cost. -/
theorem time_bound (hS : 0 < S) {a : ℝ → ℂ} (ha : ContDiffOn ℝ ∞ a (Icc 0 S))
    {p : ℝ × Point} (hp : p ∈ slab S) (n : ℕ) :
    ‖iteratedFDerivWithin ℝ n (fun z : ℝ × Point => a z.1) (slab S) p‖ ≤
      ‖iteratedDerivWithin n a (Icc 0 S) p.1‖ := by
  let T := ContinuousLinearMap.fst ℝ ℝ Point
  have he : T ⁻¹' Icc 0 S = slab S := by
    ext r
    simp [slab, T]
  have hu : UniqueDiffOn ℝ (T ⁻¹' Icc 0 S) := he.symm ▸ slab_unique hS
  have hcomp := T.iteratedFDerivWithin_comp_right ha (uniqueDiffOn_Icc hS)
    hu (x := p) hp.1 (by simp : (n : WithTop ℕ∞) ≤ ∞)
  rw [he] at hcomp
  change ‖iteratedFDerivWithin ℝ n (a ∘ T) (slab S) p‖ ≤ _
  rw [hcomp]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ ℝ Point))

/-- Twice-periodic Fourier characters, lifted as functions of space-time. -/
theorem space_bound (hS : 0 < S) (k : Mode)
    {p : ℝ × Point} (hp : p ∈ slab S) (n : ℕ) :
    ‖iteratedFDerivWithin ℝ n (fun z : ℝ × Point => basis k z.2) (slab S) p‖ ≤
      weight k ^ n := by
  let X := ContinuousLinearMap.snd ℝ ℝ Point
  have hs : ContDiff ℝ ∞ (basis k ∘ X) := (basis_smooth k).comp_continuousLinearMap
  change ‖iteratedFDerivWithin ℝ n (basis k ∘ X) (slab S) p‖ ≤ _
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (slab_unique hS)
    (hs.of_le (by simp)).contDiffAt hp, X.iteratedFDeriv_comp_right (basis_smooth k) p
    (by simp : (n : WithTop ℕ∞) ≤ ∞)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ ℝ Point))).trans
      (basis_bound k n _)

/-- Joint derivatives of the real synthesis under a bounded Fourier multiplier.
The order `i` in the binomial sum counts time derivatives. Every spatial
derivative costs at most one power of the weight. -/
theorem smooth_realSeries
    (hS : 0 < S) {a : Mode → ℝ → ℂ} (ha : ∀ k, ContDiffOn ℝ ∞ (a k) (Icc 0 S))
    (hm : ∀ m n : ℕ, ∃ B : Mode → ℝ, Summable B ∧ ∀ k, ∀ t ∈ Icc 0 S,
      weight k ^ m * ‖iteratedDerivWithin n (a k) (Icc 0 S) t‖ ≤ B k)
    {c : Mode → ℂ} (hc : ∀ k, ‖c k‖ ≤ 1) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Point => realSeries (fun k => c k * a k p.1) p.2)
      (slab S) := by
  let F := fun (k : Mode) (p : ℝ × Point) => a k p.1
  let G := fun (k : Mode) (p : ℝ × Point) => basis k p.2
  let U := fun k p => c k * F k p * G k p
  have hf (k) : ContDiffOn ℝ ∞ (F k) (slab S) :=
    (ha k).comp contDiffOn_fst (fun _ hp => hp.1)
  have hg (k) : ContDiffOn ℝ ∞ (G k) (slab S) :=
    (basis_smooth k).comp_contDiffOn contDiffOn_snd
  have hcf (k) : ContDiffOn ℝ ∞ (fun p => c k * F k p) (slab S) :=
    contDiffOn_const.mul (hf k)
  refine Complex.reCLM.contDiff.comp_contDiffOn (smooth_sum_slab (f := U)
    hS (fun k => (hcf k).mul (hg k)) ?_)
  intro n
  choose B hB hb using hm
  refine ⟨fun k => ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * B (n-i) i k,
    summable_sum (f := fun i k => (n.choose i : ℝ) * B (n-i) i k)
      (fun i _ => (hB (n-i) i).mul_left _), ?_⟩
  intro k p hp
  have hu := slab_unique hS
  refine (norm_iteratedFDerivWithin_mul_le (hcf k) (hg k) hu hp (n := n)
    (by simp)).trans (Finset.sum_le_sum fun i _ => ?_)
  have ht : ‖iteratedFDerivWithin ℝ i (fun y => c k * F k y) (slab S) p‖ ≤
      ‖iteratedDerivWithin i (a k) (Icc 0 S) p.1‖ := by
    change ‖iteratedFDerivWithin ℝ i (c k • F k) (slab S) p‖ ≤ _
    rw [iteratedFDerivWithin_const_smul_apply (((hf k).of_le (by simp)) p hp)
      hu hp, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hc k)).trans
      (time_bound hS (ha k) hp i)
  rw [mul_assoc, mul_comm _ (‖iteratedFDerivWithin ℝ (n - i) (G k) (slab S) p‖)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact (mul_le_mul (space_bound hS k hp (n - i)) ht (norm_nonneg _)
    (pow_nonneg (weight_pos _).le _)).trans (hb (n - i) i k p.1 hp.1)

end Slab

section Path

open Synthesis UniformDecay

variable {S α : ℝ} {θ : Path}

/-- Every component of the prescribed velocity is a bounded multiplier
acting on the regular time-dependent scalar. -/
theorem component_smooth (h : Regular S θ)
    {d : Mode → ℝ} (hd : ∀ k, |d k * symbol α k| ≤ 1) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Point => realSeries (coeff α (θ p.1) d) p.2)
      (slab S) := by
  refine smooth_realSeries (a := fun k t => fourier (θ t) k)
    (c := fun k => (d k : ℂ) * Complex.I * symbol α k)
    h.positive h.coeff_smooth h.moments ?_
  intro k
  simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_I, mul_one, abs_mul] using hd k

/-- The canonical velocity is smooth jointly, with one-sided time derivatives
at both ends of the closed interval in `Solves.velocitySmooth`. -/
theorem velocity_smooth (hα : α ≤ 1) (h : Regular S θ) :
    ContDiffOn ℝ ∞ (Function.uncurry (fun t => velocity α (θ t)))
      (Icc 0 S ×ˢ (univ : Set Point)) := by
  have hw (k) : |west k * symbol α k| ≤ 1 := by
    simpa only [west, neg_mul, abs_neg] using Decay.snd_symbol_bound hα k
  have hn (k) : |north k * symbol α k| ≤ 1 := Decay.fst_symbol_bound hα k
  exact (component_smooth h hw).prodMk (component_smooth h hn)

/-- Reconstruct a velocity on the entire closed time slab. Uniqueness is
only asserted where the law is imposed, even for competitors with arbitrary
values outside that interval. -/
theorem exists_velocity (hα : α ≤ 1) (h : Regular S θ) :
    ∃ u : Velocity, ContDiffOn ℝ ∞ (Function.uncurry u) (Icc 0 S ×ˢ (univ : Set Point)) ∧
      (∀ t ∈ Icc 0 S, Periodic (u t)) ∧ (∀ t ∈ Icc 0 S, VelocityLaw α (θ t) (u t)) ∧
      ∀ v : Velocity, (∀ t ∈ Icc 0 S, Continuous (v t)) →
        (∀ t ∈ Icc 0 S, Periodic (v t)) → (∀ t ∈ Icc 0 S, VelocityLaw α (θ t) (v t)) →
        EqOn v u (Icc 0 S) := by
  have hα' : α ≤ 2 := hα.trans (by norm_num)
  refine ⟨fun t => velocity α (θ t), velocity_smooth hα h,
    fun _ _ => velocity_periodic _ _, fun _ ht => velocity_law hα' (h.slice ht), ?_⟩
  intro v hc hp hl t ht
  exact FourierUnique.velocity_unique (hc t ht)
    (Synthesis.velocity_smooth hα' (h.slice ht)).continuous (hp t ht) (velocity_periodic _ _)
    (hl t ht) (velocity_law hα' (h.slice ht))

/-- Eliminating the velocity witness does not change the set of closed
existence times. Both formulations use the very same scalar trajectory. -/
theorem solves_iff_scalar {f : Field} (hα : α ≤ 1) :
    (∃ u, Solves α f S θ u) ↔
      Regular S θ ∧ θ 0 = f ∧ ∀ t ∈ Icc 0 S, ∀ x,
        HasDerivWithinAt (fun r => θ r x)
          (-(fderiv ℝ (θ t) x (velocity α (θ t) x))) (Icc 0 S) t := by
  have hα' : α ≤ 2 := hα.trans (by norm_num)
  constructor
  · rintro ⟨u, hu⟩
    have h : Regular S θ := ⟨hu.positive, hu.smooth, hu.periodic⟩
    refine ⟨h, hu.initial, fun t ht x => ?_⟩
    have hc : Continuous (u t) :=
      hu.velocitySmooth.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
        (fun _ => ⟨ht, trivial⟩)
    have he := FourierUnique.velocity_unique hc
      (Synthesis.velocity_smooth hα' (h.slice ht)).continuous (hu.velocityPeriodic t ht)
      (velocity_periodic _ _) (hu.law t ht) (velocity_law hα' (h.slice ht))
    rw [← he]
    exact hu.transport t ht x
  · rintro ⟨h, hi, ht⟩
    exact ⟨fun t => velocity α (θ t), h.positive, hi, h.smooth, velocity_smooth hα h,
      h.periodic, fun _ _ => velocity_periodic _ _, fun _ hs => velocity_law hα' (h.slice hs), ht⟩

/-- The zero-mode-normalized stream function is regular on the same slab.
This only uses the symbol estimate for the potential. -/
theorem potential_regular (hα : α ≤ 2) (h : Regular S θ) :
    Regular S (fun t => potential α (θ t)) := by
  refine ⟨h.positive, ?_, fun _ ht => (Synthesis.potential_regular hα (h.slice ht)).2⟩
  refine smooth_realSeries (a := fun k t => fourier (θ t) k)
    (c := fun k => (symbol α k : ℂ)) h.positive h.coeff_smooth h.moments ?_
  intro k
  simpa only [Complex.norm_real, Real.norm_eq_abs] using Synthesis.symbol_bound α hα k

/-- The constitutive law commutes with a time derivative, including both
endpoints. Differentiation is performed at each fixed frequency. -/
theorem velocity_time_deriv (hα : α ≤ 1) (h : Regular S θ)
    {t : ℝ} (ht : t ∈ Icc 0 S) (x : Point) :
    HasDerivWithinAt (fun r => velocity α (θ r) x)
      (velocity α (time S θ t) x) (Icc 0 S) t := by
  have hα' : α ≤ 2 := hα.trans (by norm_num)
  let a : Path := fun r y => (velocity α (θ r) y).1
  let b : Path := fun r y => (velocity α (θ r) y).2
  have ha : Regular S a := ⟨h.positive, (velocity_smooth hα h).fst,
    fun _ _ y k => congrArg Prod.fst (velocity_periodic α _ y k)⟩
  have hb : Regular S b := ⟨h.positive, (velocity_smooth hα h).snd,
    fun _ _ y k => congrArg Prod.snd (velocity_periodic α _ y k)⟩
  let D : Point → Point := fun y => (time S a t y, time S b t y)
  have hD (k : Mode) (g : Path) (hg : Regular S g) (c : ℂ)
      (hc : ∀ r ∈ Icc 0 S, fourier (g r) k = c * fourier (θ r) k) :
      fourier (time S g t) k = c * fourier (time S θ t) k := by
    have h₁ := hg.coeff_deriv k ht
    have h₂ : HasDerivWithinAt (fun r => fourier (g r) k)
        (c * fourier (time S θ t) k) (Icc 0 S) t :=
      ((h.coeff_deriv k ht).const_mul c).congr_of_mem hc ht
    have hu := uniqueDiffOn_Icc h.positive t ht
    exact (h₁.derivWithin hu).symm.trans (h₂.derivWithin hu)
  have hl : VelocityLaw α (time S θ t) D := fun k =>
    ⟨hD k a ha _ (fun _ hr => (velocity_law hα' (h.slice hr) k).1),
     hD k b hb _ (fun _ hr => (velocity_law hα' (h.slice hr) k).2)⟩
  have fa := ha.time_reg.slice ht
  have fb := hb.time_reg.slice ht
  have hc : Continuous D := fa.1.continuous.prodMk fb.1.continuous
  have hp : Periodic D := fun y k => Prod.ext (fa.2 y k) (fb.2 y k)
  have he := FourierUnique.velocity_unique hc
    (Synthesis.velocity_smooth hα' (h.time_reg.slice ht)).continuous hp
    (velocity_periodic _ _) hl (velocity_law hα' (h.time_reg.slice ht))
  rw [← he]
  exact (ha.time_deriv ht x).prodMk (hb.time_deriv ht x)

/-- The preceding commutation holds at every time derivative order. -/
theorem velocity_time_iterated (hα : α ≤ 1) (h : Regular S θ) (n : ℕ)
    {t : ℝ} (ht : t ∈ Icc 0 S) (x : Point) :
    iteratedDerivWithin n (fun r => velocity α (θ r) x) (Icc 0 S) t =
      velocity α (((time S)^[n] θ) t) x := by
  induction n generalizing θ with
  | zero => rw [iteratedDerivWithin_zero]; rfl
  | succ n ih =>
    rw [iteratedDerivWithin_succ', Function.iterate_succ_apply]
    refine (iteratedDerivWithin_congr ?_ ht).trans (ih h.time_reg)
    exact fun _ hr => (velocity_time_deriv hα h hr x).derivWithin
      (uniqueDiffOn_Icc h.positive _ hr)

end Path

end Gsqg.JointSmooth

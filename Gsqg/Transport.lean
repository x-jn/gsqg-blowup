module

public import Gsqg.Lifetime
public import Gsqg.Quotient
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

/-!
# Trajectories of a smooth periodic velocity on a closed time interval

The characteristics in ou:local and ou:main are constructed for the actual
lifted velocity of any closed solution. Periodic bounds put the whole time
interval in the Picard–Lindelöf domain, even when starting at the final time.
-/

noncomputable section
namespace Gsqg.Transport

open MeasureTheory Set Filter
open scoped ContDiff ENNReal NNReal Topology

variable {α s t S : ℝ} {θ : Path} {u : Velocity} {f : Field} {X Y : ℝ → Point}

def Trajectory (S : ℝ) (u : Velocity) (X : ℝ → Point) : Prop :=
  ∀ t ∈ Icc 0 S, HasDerivWithinAt X (u t (X t)) (Icc 0 S) t

theorem velocity_slice (h : Solves α f S θ u) (ht : t ∈ Icc 0 S) :
    ContDiff ℝ ∞ (u t) :=
  h.velocitySmooth.comp_contDiff
    ((contDiff_const (c := t)).prodMk contDiff_id) (fun _ => ⟨ht, trivial⟩)

theorem velocity_derivative (h : Solves α f S θ u) :
    ContinuousOn (fun p : ℝ × Point => fderiv ℝ (u p.1) p.2)
      (Icc 0 S ×ˢ (univ : Set Point)) := by
  let A := Icc 0 S ×ˢ (univ : Set Point)
  have hc : ContDiffOn ℝ ∞ (Function.uncurry fun p : ℝ × Point => u p.1)
      (A ×ˢ (univ : Set Point)) :=
    h.velocitySmooth.comp ((contDiffOn_fst.fst).prodMk contDiffOn_snd)
      (fun _ hx => ⟨hx.1.1, hx.2⟩)
  intro x hx
  have hd := ContDiffWithinAt.fderivWithin (m := 0)
    (f := fun p : ℝ × Point => u p.1) (g := Prod.snd)
    (hc (x, x.2) ⟨hx, trivial⟩) contDiffWithinAt_snd uniqueDiffOn_univ
    (by simp) hx (by simp)
  simpa only [fderivWithin_univ] using hd.continuousWithinAt

theorem compact_bound {E : Type*} [NormedAddCommGroup E] {v : ℝ → Point → E}
    (hc : ContinuousOn (Function.uncurry v) (Icc 0 S ×ˢ (univ : Set Point)))
    (hp : ∀ r ∈ Icc 0 S, Periodic (v r)) :
    ∃ C : ℝ≥0, ∀ r ∈ Icc 0 S, ∀ x, ‖v r x‖ ≤ C := by
  obtain ⟨K, hk⟩ := (isCompact_Icc.prod Gradient.cell_compact).bddAbove_image
    (hc.norm.mono (prod_mono_right (subset_univ cell)))
  refine ⟨K.toNNReal, fun r hr x => ?_⟩
  obtain ⟨y, hy, k, rfl⟩ := Quotient.exists_cell x
  rw [hp r hr]
  exact le_trans (hk ⟨(r,y), ⟨hr,hy⟩, rfl⟩) (Real.le_coe_toNNReal K)

theorem uniform_lipschitz (h : Solves α f S θ u) :
    ∃ K : ℝ≥0, ∀ r ∈ Icc 0 S, LipschitzWith K (u r) := by
  obtain ⟨K, hK⟩ := compact_bound (v := fun r => fderiv ℝ (u r)) (velocity_derivative h)
    (fun r hr => Quotient.periodic_fderiv (h.velocityPeriodic r hr))
  exact ⟨K, fun r hr => lipschitzWith_of_nnNorm_fderiv_le
    ((velocity_slice h hr).differentiable (by simp)) (fun x => hK r hr x)⟩

/-- There is a trajectory through every point at every reference time. -/
theorem exists_trajectory (h : Solves α f S θ u) (hs : s ∈ Icc 0 S) (x : Point) :
    ∃ X, X s = x ∧ Trajectory S u X := by
  obtain ⟨K, hK⟩ := uniform_lipschitz h
  obtain ⟨L, hL⟩ := compact_bound h.velocitySmooth.continuousOn h.velocityPeriodic
  have hp : IsPicardLindelof u ⟨s,hs⟩ x (L * S.toNNReal) 0 L K := by
    refine ⟨fun r hr => (hK r hr).lipschitzOnWith,
      fun z _ => h.velocitySmooth.continuousOn.uncurry_right z trivial,
      fun r hr z _ => hL r hr z, ?_⟩
    change (L : ℝ) * max (S - s) (s - 0) ≤ (↑(L * S.toNNReal) : ℝ) - ↑(0 : ℝ≥0)
    rw [NNReal.coe_mul, Real.coe_toNNReal S h.positive.le, NNReal.coe_zero, sub_zero, sub_zero]
    exact mul_le_mul_of_nonneg_left (max_le (sub_le_self _ hs.1) hs.2) L.coe_nonneg
  exact hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

theorem trajectory_unique (h : Solves α f S θ u) (hs : s ∈ Icc 0 S)
    (hX : Trajectory S u X) (hY : Trajectory S u Y) (he : X s = Y s) :
    EqOn X Y (Icc 0 S) := by
  obtain ⟨K, hK⟩ := uniform_lipschitz h
  have hXC := HasDerivWithinAt.continuousOn hX
  have hYC := HasDerivWithinAt.continuousOn hY
  have h1 : Icc 0 s ⊆ Icc 0 S := Icc_subset_Icc_right hs.2
  have h2 : Icc s S ⊆ Icc 0 S := Icc_subset_Icc_left hs.1
  rw [← Icc_union_Icc_eq_Icc hs.1 hs.2]
  refine EqOn.union ?_ ?_
  · exact ODE_solution_unique_of_mem_Icc_left (s := fun _ => univ) (v := u)
      (fun r hr => (hK r (h1 (Ioc_subset_Icc_self hr))).lipschitzOnWith)
      (hXC.mono h1)
      (fun r hr => (hX r (h1 (Ioc_subset_Icc_self hr))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ⟨hr.1, hr.2.trans hs.2⟩))
      (fun _ _ => trivial) (hYC.mono h1)
      (fun r hr => (hY r (h1 (Ioc_subset_Icc_self hr))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ⟨hr.1, hr.2.trans hs.2⟩))
      (fun _ _ => trivial) he
  · exact ODE_solution_unique_of_mem_Icc_right (s := fun _ => univ) (v := u)
      (fun r hr => (hK r (h2 (Ico_subset_Icc_self hr))).lipschitzOnWith)
      (hXC.mono h2)
      (fun r hr => (hX r (h2 (Ico_subset_Icc_self hr))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨hs.1.trans hr.1, hr.2⟩))
      (fun _ _ => trivial) (hYC.mono h2)
      (fun r hr => (hY r (h2 (Ico_subset_Icc_self hr))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨hs.1.trans hr.1, hr.2⟩))
      (fun _ _ => trivial) he

/-- Chain rule on the cylinder. The derivative at an endpoint is one-sided. -/
theorem passive_along (hS : 0 < S)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry θ) (Icc 0 S ×ˢ (univ : Set Point)))
    (hp : ∀ r ∈ Icc 0 S, ∀ x, HasDerivWithinAt (fun z => θ z x)
      (-(fderiv ℝ (θ r) x (u r x))) (Icc 0 S) r) (hX : Trajectory S u X)
    (ht : t ∈ Icc 0 S) : HasDerivWithinAt (fun r => θ r (X r)) 0 (Icc 0 S) t := by
  let A := Icc 0 S ×ˢ (univ : Set Point)
  let D := fderivWithin ℝ (Function.uncurry θ) A (t, X t)
  have hD : HasFDerivWithinAt (Function.uncurry θ) D A (t, X t) :=
    (hs.differentiableOn (by simp) (t, X t) ⟨ht, trivial⟩).hasFDerivWithinAt
  have htime : D (1,0) = -fderiv ℝ (θ t) (X t) (u t (X t)) := by
    have hp₀ : HasDerivWithinAt (fun r => θ r (X t)) (D (1,0)) (Icc 0 S) t :=
      hD.comp_hasDerivWithinAt (l := Function.uncurry θ) (l' := D) (t := A) t
        ((hasDerivWithinAt_id t (Icc 0 S)).prodMk (hasDerivWithinAt_const t (Icc 0 S) (X t)))
        (fun _ hx => ⟨hx, trivial⟩)
    exact (hp₀.derivWithin (uniqueDiffOn_Icc hS _ ht)).symm.trans
      ((hp _ ht _).derivWithin (uniqueDiffOn_Icc hS _ ht))
  have hspace : D (0, u t (X t)) = fderiv ℝ (θ t) (X t) (u t (X t)) := by
    have hp : HasFDerivAt (θ t)
        (D.comp ((0 : Point →L[ℝ] ℝ).prod (.id ℝ Point))) (X t) :=
      hD.comp_hasFDerivAt (X t)
        ((hasFDerivAt_const (𝕜 := ℝ) t (X t)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (X t)))
        (Eventually.of_forall fun _ => ⟨ht, trivial⟩)
    rw [hp.fderiv]
    rfl
  have hz : D (1, u t (X t)) = 0 := by
    rw [show (1, u t (X t)) = (1, (0 : Point)) + ((0 : ℝ), u t (X t)) by simp,
      map_add, htime, hspace, neg_add_cancel]
  have hd := hD.comp_hasDerivWithinAt (l := Function.uncurry θ) (l' := D) (t := A) t ((hasDerivWithinAt_id t (Icc 0 S)).prodMk (hX t ht))
    (fun _ hx => ⟨hx, trivial⟩)
  rw [hz] at hd
  exact hd

theorem along_derivative (h : Solves α f S θ u) (hX : Trajectory S u X)
    (ht : t ∈ Icc 0 S) : HasDerivWithinAt (fun r => θ r (X r)) 0 (Icc 0 S) t :=
  passive_along h.positive h.smooth h.transport hX ht

theorem transported (h : Solves α f S θ u) (hX : Trajectory S u X)
    (ht : t ∈ Icc 0 S) : θ t (X t) = f (X 0) := by
  have he := (convex_Icc (0 : ℝ) S).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => θ r (X r)) (f' := fun _ => (0 : ℝ))
    (C := 0) (fun _ hr => along_derivative h hX hr)
    (by simp) (left_mem_Icc.mpr h.positive.le) ht
  simpa [h.initial, sub_eq_zero] using he


/-- A genuine two-time flow on periodic lifts. Its inverse is the same flow
with the time arguments interchanged. -/
def tracePath (h : Solves α f S θ u) (a : Icc 0 S) (x : Point) : ℝ → Point :=
  (exists_trajectory h a.property x).choose

theorem trace_start (h : Solves α f S θ u) (a : Icc 0 S) (x : Point) :
    tracePath h a x a = x :=
  (exists_trajectory h a.property x).choose_spec.1

theorem trace_solves (h : Solves α f S θ u) (a : Icc 0 S) (x : Point) :
    Trajectory S u (tracePath h a x) :=
  (exists_trajectory h a.property x).choose_spec.2

theorem trace_comp (h : Solves α f S θ u) (a b c : Icc 0 S) (x : Point) :
    tracePath h b (tracePath h a x b) c = tracePath h a x c :=
  trajectory_unique h b.property (trace_solves h b _) (trace_solves h a _)
    (trace_start h b _) c.property

def flow (h : Solves α f S θ u) (a b : Icc 0 S) : Point ≃ Point where
  toFun x := tracePath h a x b
  invFun x := tracePath h b x a
  left_inv x := (trace_comp h a b a x).trans (trace_start h a x)
  right_inv x := (trace_comp h b a b x).trans (trace_start h b x)

theorem flow_trans (h : Solves α f S θ u) (a b c : Icc 0 S) (x : Point) :
    flow h b c (flow h a b x) = flow h a c x :=
  trace_comp h a b c x

theorem flow_lattice (h : Solves α f S θ u) (a b : Icc 0 S) (x : Point) (k : Mode) :
    flow h a b (x + lattice k) = flow h a b x + lattice k := by
  have hZ : Trajectory S u (fun r => tracePath h a x r + lattice k) := by
    intro r hr
    rw [h.velocityPeriodic r hr]
    exact (trace_solves h a x r hr).add_const _
  exact trajectory_unique h a.property (trace_solves h a _) hZ
    (by rw [trace_start, trace_start]) b.property

theorem flow_zero (h : Solves α f S θ u) (a b : Icc 0 S)
    (h0 : ∀ r ∈ Icc 0 S, u r 0 = 0) : flow h a b 0 = 0 := by
  have hZ : Trajectory S u (fun _ => 0) := by
    intro r hr
    rw [h0 r hr]
    exact hasDerivWithinAt_const _ _ _
  exact trajectory_unique h a.property (trace_solves h a _) hZ
    (trace_start h a 0) b.property

theorem flow_transport (h : Solves α f S θ u) (a b : Icc 0 S) (x : Point) :
    θ b (flow h a b x) = θ a x := by
  refine (transported h (trace_solves h a x) b.property).trans ?_
  simpa only [trace_start] using (transported h (trace_solves h a x) a.property).symm

theorem pullback (h : Solves α f S θ u) (a b : Icc 0 S) :
    θ b = θ a ∘ (flow h a b).symm :=
  funext fun x => (flow_transport h b a x).symm

theorem passive_pullback (h : Solves α f S θ u) (a b : Icc 0 S)
    {q : Path} (hs : ContDiffOn ℝ ∞ (Function.uncurry q) (Icc 0 S ×ˢ (univ : Set Point)))
    (hp : ∀ r ∈ Icc 0 S, ∀ x, HasDerivWithinAt (fun z => q z x)
      (-(fderiv ℝ (q r) x (u r x))) (Icc 0 S) r) :
    q b = q a ∘ (flow h a b).symm := by
  funext x
  have he := (convex_Icc (0 : ℝ) S).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => q r (tracePath h b x r)) (f' := fun _ => (0 : ℝ))
    (C := 0) (fun _ hr => passive_along h.positive hs hp (trace_solves h b x) hr)
    (by simp) a.property b.property
  change q b x = q a (tracePath h b x a)
  simpa only [trace_start, zero_mul, norm_le_zero_iff, sub_eq_zero] using he

/-! ## Quantitative estimates on the inverse map -/

/-- The square of the Euclidean magnitude, unlike the sup norm on a product,
is differentiable across coordinate ties and at the origin. -/
def square (x : Point) : ℝ := x.1 ^ 2 + x.2 ^ 2

theorem square_bounds (x : Point) : ‖x‖ ^ 2 ≤ square x ∧ square x ≤ 2 * ‖x‖ ^ 2 := by
  have h1 : x.1 ^ 2 ≤ ‖x‖ ^ 2 := by
    simpa using pow_le_pow_left₀ (norm_nonneg x.1) (norm_fst_le x) 2
  have h2 : x.2 ^ 2 ≤ ‖x‖ ^ 2 := by
    simpa using pow_le_pow_left₀ (norm_nonneg x.2) (norm_snd_le x) 2
  unfold square
  refine ⟨?_, by linarith⟩
  rw [Prod.norm_def]
  rcases le_total ‖x.1‖ ‖x.2‖ with hh|hh
  · rw [max_eq_right hh, Real.norm_eq_abs, sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [max_eq_left hh, Real.norm_eq_abs, sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)

theorem square_rate {x v : Point} {k : ℝ} (hk : 0 ≤ k) (hv : ‖v‖ ≤ k * ‖x‖) :
    2 * x.1 * v.1 + 2 * x.2 * v.2 ≤ 4 * k * square x := by
  have hb (y z : ℝ) (hy : ‖y‖ ≤ ‖x‖) (hz : ‖z‖ ≤ ‖v‖) :
      y * z ≤ k * square x := by
    calc
      _ ≤ ‖y‖ * ‖z‖ := by rw [← norm_mul, Real.norm_eq_abs]; exact le_abs_self _
      _ ≤ ‖x‖ * (k * ‖x‖) := mul_le_mul hy (hz.trans hv) (norm_nonneg _) (norm_nonneg _)
      _ = k * ‖x‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (square_bounds x).1 hk
  linarith [hb x.1 v.1 (norm_fst_le _) (norm_fst_le _),
    hb x.2 v.2 (norm_snd_le _) (norm_snd_le _)]

theorem square_derivative {v : Point} (h : HasDerivAt X v t) :
    HasDerivAt (fun r => square (X r))
      (2 * (X t).1 * v.1 + 2 * (X t).2 * v.2) t := by
  have hf : HasDerivAt (fun r => (X r).1) v.1 t := by
    simpa using h.hasFDerivAt.fst.hasDerivAt
  have hs : HasDerivAt (fun r => (X r).2) v.2 t := by
    simpa using h.hasFDerivAt.snd.hasDerivAt
  simpa [square] using! (hf.fun_pow 2).fun_add (hs.fun_pow 2)

/-- A time-dependent Lipschitz envelope suffices. The proof uses the integral
of this envelope instead of its supremum, needed in the continuation criterion. -/
theorem inverse_distance (hS : 0 ≤ S) (hX : Trajectory S u X) (hY : Trajectory S u Y)
    {b : ℝ → ℝ} (hb : ContinuousOn b (Icc 0 S)) (hb0 : ∀ r ∈ Icc 0 S, 0 ≤ b r)
    (hlip : ∀ r ∈ Icc 0 S, ∀ x y, ‖u r x - u r y‖ ≤ b r * ‖x - y‖) :
    ‖X 0 - Y 0‖ ≤ Real.sqrt (2 * Real.exp (4 * ∫ r in (0 : ℝ)..S, b r)) * ‖X S - Y S‖ := by
  let Z := fun r => X (S-r) - Y (S-r)
  have hrev : MapsTo (fun r => S-r) (Icc 0 S) (Icc 0 S) :=
    fun _ hr => ⟨sub_nonneg.mpr hr.2, sub_le_self _ hr.1⟩
  have hr : ContinuousOn (fun r => S-r) (Icc 0 S) :=
    continuousOn_const.sub continuousOn_id
  have hZ : ContinuousOn Z (Icc 0 S) :=
    ((HasDerivWithinAt.continuousOn hX).comp hr hrev).sub
      ((HasDerivWithinAt.continuousOn hY).comp hr hrev)
  have hE : ContinuousOn (fun r => square (Z r)) (Icc 0 S) :=
    (hZ.fst.pow 2).add (hZ.snd.pow 2)
  have hg : ContinuousOn (fun r => 4 * b (S-r)) (Icc 0 S) :=
    continuousOn_const.mul (hb.comp hr hrev)
  have hbound : square (Z S) ≤ square (Z 0) * Real.exp (∫ r in (0 : ℝ)..S, 4 * b (S-r)) := by
    apply Lifetime.gronwall hS hE hg
    intro r hr'
    have hx : S-r ∈ Ioo 0 S := ⟨sub_pos.mpr hr'.2, sub_lt_self _ hr'.1⟩
    have ht := Ioo_subset_Icc_self hx
    let v := -(u (S-r) (X (S-r)) - u (S-r) (Y (S-r)))
    have hd : HasDerivAt Z v r := by
      have hd₁ := ((hX _ ht).sub (hY _ ht)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
      simpa [Function.comp_def, v, Z] using hd₁.scomp r ((hasDerivAt_id r).const_sub S)
    refine ⟨_, square_derivative hd, square_rate (hb0 _ ht) ?_⟩
    unfold v
    rw [norm_neg]
    exact hlip _ ht _ _
  simp only [Z, sub_self, sub_zero, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left] at hbound
  have hsq := (square_bounds (X 0 - Y 0)).1.trans
    (hbound.trans (mul_le_mul_of_nonneg_right (square_bounds (X S - Y S)).2
      (Real.exp_pos _).le))
  rw [mul_right_comm] at hsq
  simpa only [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)] using
    Real.le_sqrt_of_sq_le hsq

end Gsqg.Transport

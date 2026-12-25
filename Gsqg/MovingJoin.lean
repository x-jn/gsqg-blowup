module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Antilipschitz
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

@[expose] public section

/-!
# Moving physical joining times in §5.11

In Steps 4–5 of the proof of (S5), fix the spatial compact set first. The metric
space can then be its space of continuous profiles with the uniform distance.
The two time bounds hold on *different intervals* for each index. No ordering
of the varying joins relative to their limit is assumed. All endpoints are
included, and the left and right derivatives need not coincide.

This file concerns passage from the graph and early transport limits to
uniform convergence in physical time. It does not assume any control of an
early solution past its own joining time.
-/

open Set Filter Topology
open scoped NNReal

namespace Gsqg.MovingJoin

variable {E : Type*} [MetricSpace E]
variable {C : ℝ≥0} {a b c : ℝ} {s : ℕ → ℝ} {F : ℕ → ℝ → E} {f : ℝ → E}

/-- A time estimate across a join incurs no loss in the Lipschitz constant. -/
theorem lipschitz_join (hc : c ∈ Icc a b)
    (hl : LipschitzOnWith C f (Icc a c)) (hr : LipschitzOnWith C f (Icc c b)) :
    LipschitzOnWith C f (Icc a b) := by
  have ordered (x : ℝ) (hx : x ∈ Icc a b) (y : ℝ) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
      dist (f x) (f y) ≤ (C : ℝ) * dist x y := by
    rcases le_total c x with h | h
    · exact hr.dist_le_mul x ⟨h, hx.2⟩ y ⟨h.trans hxy, hy.2⟩
    rcases le_total y c with k | k
    · exact hl.dist_le_mul x ⟨hx.1, h⟩ y ⟨hy.1, k⟩
    have heq : dist x c + dist c y = dist x y := by
      rw [Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h),
        abs_of_nonpos (sub_nonpos.mpr k), abs_of_nonpos (sub_nonpos.mpr hxy)]
      linarith
    exact (dist_triangle (f x) (f c) (f y)).trans <| by
      rw [← heq, mul_add]
      exact add_le_add (hl.dist_le_mul x ⟨hx.1, h⟩ c ⟨hc.1, le_rfl⟩)
        (hr.dist_le_mul c ⟨le_rfl, hc.2⟩ y ⟨k, hy.2⟩)
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rcases le_total x y with h | h
  · exact ordered x hx y hy h
  · rw [dist_comm, dist_comm x y]
    exact ordered y hy x hx h

/-- Step 5. Only the early time bound is used to identify the terminal trace
of an early subsequential limit. In particular this argument precedes the
backward uniqueness comparison with the actual early solution. -/
theorem early_trace {v : E} (hs : Tendsto s atTop (𝓝 c))
    (hl : ∀ n, LipschitzOnWith C (F n) (Icc a (s n)))
    (hjoin : Tendsto (fun n ↦ F n (s n)) atTop (𝓝 v))
    (hearly : ∀ x ∈ Ico a c, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x))) :
    Tendsto f (𝓝[Ico a c] c) (𝓝 v) := by
  have bound (x) (hx : x ∈ Ico a c) : dist (f x) v ≤ (C : ℝ) * dist x c := by
    refine le_of_tendsto_of_tendsto ((hearly x hx).dist hjoin)
      (tendsto_const_nhds.mul (tendsto_const_nhds.dist hs)) ?_
    filter_upwards [hs.eventually (lt_mem_nhds hx.2)] with n hn
    have hxn : x ≤ s n := le_of_lt hn
    exact (hl n).dist_le_mul x ⟨hx.1, hxn⟩ (s n) ⟨hx.1.trans hxn, le_rfl⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h := fun x ↦ (C : ℝ) * dist x c) ?_
    (Eventually.of_forall fun _ ↦ dist_nonneg)
    (eventually_mem_nhdsWithin.mono bound)
  simpa using (tendsto_const_nhds (x := (C : ℝ))).mul
    (tendsto_nhdsWithin_of_tendsto_nhds (a := c) (s := Ico a c) (tendsto_id.dist (tendsto_const_nhds (x := c))))

/-- The moving band between the joins, in both directions, is controlled by
the mismatch of the joining values and the lengths of two time segments. -/
theorem band_estimate {g : ℝ → E} {d t : ℝ} (hc : c ∈ Icc a b) (hd : d ∈ Icc a b)
    (ht : t ∈ uIcc c d) (hf : LipschitzOnWith C f (Icc a b))
    (hg : LipschitzOnWith C g (Icc a b)) :
    dist (f t) (g t) ≤ dist (f c) (g d) + (C : ℝ) * dist c d := by
  have ht' : t ∈ Icc a b := uIcc_subset_Icc hc hd ht
  have heq : dist t c + dist d t = dist c d := by
    rcases mem_uIcc.mp ht with ⟨h, k⟩ | ⟨h, k⟩
    · rw [Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h),
        abs_of_nonneg (sub_nonneg.mpr k), abs_of_nonpos (sub_nonpos.mpr (h.trans k))]
      linarith
    · rw [Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr k),
        abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonneg (sub_nonneg.mpr (h.trans k))]
      linarith
  rw [← heq, mul_add]
  linarith [dist_triangle4 (f t) (f c) (g d) (g t), hf.dist_le_mul t ht' c hc,
    hg.dist_le_mul d hd t ht']

/-- The compactness argument needs only convergence at fixed times. -/
theorem uniform_of_lipschitz (h : ∀ n, LipschitzOnWith C (F n) (Icc a b))
    (hp : ∀ x ∈ Icc a b, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x))) :
    TendstoUniformlyOn F f atTop (Icc a b) := by
  have limLip : LipschitzOnWith C f (Icc a b) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    exact le_of_tendsto ((hp x hx).dist (hp y hy))
      (Eventually.of_forall fun n ↦ (h n).dist_le_mul x hx y hy)
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).mp
  refine Metric.tendstoLocallyUniformlyOn_iff.mpr fun ε hε x hx ↦ ?_
  have pos : 0 < ε / 3 := by linarith
  have hs : ∀ᶠ y in 𝓝[Icc a b] x, (C : ℝ) * dist y x < ε / 3 := by
    have hc : Continuous (fun y : ℝ ↦ (C : ℝ) * dist y x) :=
      continuous_const.mul (continuous_id.dist continuous_const)
    exact (hc.continuousWithinAt.eventually (gt_mem_nhds (by simpa using pos)))
  refine ⟨{y | y ∈ Icc a b ∧ (C : ℝ) * dist y x < ε / 3},
    eventually_mem_nhdsWithin.and hs, ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (hp x hx) _ pos] with n hn y hy
  obtain ⟨hy, hnear⟩ := hy
  rw [dist_comm] at hn
  have h1 := (limLip.dist_le_mul y hy x hx).trans_lt hnear
  have h2 := ((h n).dist_le_mul y hy x hx).trans_lt hnear
  rw [dist_comm] at h2
  linarith [dist_triangle4 (f y) (f x) (F n x) (F n y)]

/-- Steps 4–5 in physical time. The proof includes the endpoints even if
the limit join is an endpoint. No continuity hypothesis on the limit is needed. -/
theorem uniform_of_moving_join (hc : c ∈ Icc a b) (hs : Tendsto s atTop (𝓝 c))
    (hs' : ∀ n, s n ∈ Icc a b)
    (hl : ∀ n, LipschitzOnWith C (F n) (Icc a (s n)))
    (hr : ∀ n, LipschitzOnWith C (F n) (Icc (s n) b))
    (hj : Tendsto (fun n ↦ F n (s n)) atTop (𝓝 (f c)))
    (he : ∀ t ∈ Ico a c, Tendsto (fun n ↦ F n t) atTop (𝓝 (f t)))
    (ht : ∀ t ∈ Ioc c b, Tendsto (fun n ↦ F n t) atTop (𝓝 (f t))) :
    TendstoUniformlyOn F f atTop (Icc a b) := by
  have h n := lipschitz_join (hs' n) (hl n) (hr n)
  apply uniform_of_lipschitz h
  intro t htb
  rcases lt_trichotomy t c with htc | rfl | hct
  · exact he _ ⟨htb.1, htc⟩
  · apply tendsto_iff_dist_tendsto_zero.mpr
    have hlim := ((tendsto_const_nhds (x := (C : ℝ))).mul
      ((tendsto_const_nhds (x := t)).dist hs)).add (tendsto_iff_dist_tendsto_zero.mp hj)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [dist_self, mul_zero, add_zero] using hlim)
      (fun n ↦ dist_nonneg) fun n ↦ ?_
    exact (dist_triangle (F n t) (F n (s n)) (f t)).trans
      (add_le_add ((h n).dist_le_mul t htb (s n) (hs' n)) le_rfl)
  · exact ht _ ⟨hct, htb.2⟩

/-- Banach-valued version of the time argument. The bounds can be proved
separately on the two closed intervals, using one-sided endpoint derivatives. -/
theorem uniform_of_deriv_bounds
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W U L : ℕ → ℝ → V} {w : ℝ → V}
    (hc : c ∈ Icc a b) (hs : Tendsto s atTop (𝓝 c)) (hs' : ∀ n, s n ∈ Icc a b)
    (hearly : ∀ n, ∀ x ∈ Icc a (s n),
      HasDerivWithinAt (W n) (U n x) (Icc a (s n)) x ∧ ‖U n x‖₊ ≤ C)
    (hlate : ∀ n, ∀ x ∈ Icc (s n) b,
      HasDerivWithinAt (W n) (L n x) (Icc (s n) b) x ∧ ‖L n x‖₊ ≤ C)
    (hj : Tendsto (fun n ↦ W n (s n)) atTop (𝓝 (w c)))
    (he : ∀ t ∈ Ico a c, Tendsto (fun n ↦ W n t) atTop (𝓝 (w t)))
    (ht : ∀ t ∈ Ioc c b, Tendsto (fun n ↦ W n t) atTop (𝓝 (w t))) :
    TendstoUniformlyOn W w atTop (Icc a b) := by
  apply uniform_of_moving_join (C := C) hc hs hs' _ _ hj he ht
  · exact fun n ↦ (convex_Icc _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun x hx ↦ (hearly n x hx).1) (fun x hx ↦ (hearly n x hx).2)
  · exact fun n ↦ (convex_Icc _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun x hx ↦ (hlate n x hx).1) (fun x hx ↦ (hlate n x hx).2)

/-- Step 3 with the rescaled time, or Step 4 with physical time.
Uniform comparison on the common late interval gives uniform comparison of
the two constant extensions. The cutoff times may cross repeatedly. -/
theorem constant_extension (hc : c ≤ b) (hs : Tendsto s atTop (𝓝 c))
    (hs' : ∀ n, s n ≤ b) (hf : LipschitzOnWith C f (Icc c b))
    (hr : ∀ n, LipschitzOnWith C (F n) (Icc (s n) b))
    (ho : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ t ∈ Icc (max (s n) c) b, dist (f t) (F n t) < ε) :
    TendstoUniformlyOn (fun n t ↦ F n (max (s n) t))
      (fun t ↦ f (max c t)) atTop (Iic b) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
  have hm : Tendsto (fun n ↦ (C : ℝ) * dist (s n) c) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (C : ℝ))).mul (tendsto_iff_dist_tendsto_zero.mp hs)
  have pos : 0 < ε / 2 := by linarith
  filter_upwards [ho _ pos, hm.eventually (gt_mem_nhds pos)] with n hn hsmall t ht
  let u := max c t
  let v := max (s n) t
  have hu : u ∈ Icc c b := ⟨le_max_left _ _, max_le hc ht⟩
  have hv : v ∈ Icc (s n) b := ⟨le_max_left _ _, max_le (hs' n) ht⟩
  have hbound : (C : ℝ) * dist v u < ε / 2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (show dist v u ≤ dist (s n) c from abs_max_sub_max_le_abs (s n) c t) C.coe_nonneg) hsmall
  change dist (f u) (F n v) < ε
  rcases le_total u v with h | h
  · have h₁ := hn v ⟨max_le hv.1 (hu.1.trans h), hv.2⟩
    have h₂ := hf.dist_le_mul u hu v ⟨hu.1.trans h, hv.2⟩
    rw [dist_comm v u] at hbound
    linarith [dist_triangle (f u) (f v) (F n v)]
  · have h₁ := hn u ⟨max_le (hv.1.trans h) hu.1, hu.2⟩
    have h₂ := (hr n).dist_le_mul u ⟨hv.1.trans h, hu.2⟩ v hv
    rw [dist_comm v u] at hbound
    linarith [dist_triangle (f u) (F n u) (F n v)]

/-- Step 4. It suffices to have comparison on the overlap in the original
form of Step 4. Apply the constant extension lemma at the left endpoint
to compare the two profiles at their respective joining times. -/
theorem join_from_overlap (hc : c ∈ Icc a b) (hs : Tendsto s atTop (𝓝 c))
    (hs' : ∀ n, s n ∈ Icc a b) (hf : LipschitzOnWith C f (Icc c b))
    (hr : ∀ n, LipschitzOnWith C (F n) (Icc (s n) b))
    (ho : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ t ∈ Icc (max (s n) c) b, dist (f t) (F n t) < ε) :
    Tendsto (fun n ↦ F n (s n)) atTop (𝓝 (f c)) := by
  have he := constant_extension hc.2 hs (fun n ↦ (hs' n).2) hf hr ho
  simpa only [max_eq_left hc.1, max_eq_left (hs' _).1] using
    he.tendsto_at (show a ∈ Iic b from hc.1.trans hc.2)

/-- Direct variant using the output of Step 4, without any claim of
convergence at varying times as a separate assumption. -/
theorem uniform_from_overlap (hc : c ∈ Icc a b) (hs : Tendsto s atTop (𝓝 c))
    (hs' : ∀ n, s n ∈ Icc a b)
    (hl : ∀ n, LipschitzOnWith C (F n) (Icc a (s n)))
    (hr : ∀ n, LipschitzOnWith C (F n) (Icc (s n) b))
    (hf : LipschitzOnWith C f (Icc c b))
    (he : ∀ t ∈ Ico a c, Tendsto (fun n ↦ F n t) atTop (𝓝 (f t)))
    (ho : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ t ∈ Icc (max (s n) c) b, dist (f t) (F n t) < ε) :
    TendstoUniformlyOn F f atTop (Icc a b) := by
  apply uniform_of_moving_join hc hs hs' hl hr (join_from_overlap hc hs hs' hf hr ho) he
  intro t ht
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [ho ε hε, hs.eventually (gt_mem_nhds ht.1)] with n hn hnt
  rw [dist_comm]
  exact hn t ⟨max_le (le_of_lt hnt) ht.1.le, ht.2⟩

/-- A second way to get the joining values, before comparing on the late
overlap. Here `p` ranges over any fixed compact set of spatial points,
`Z n p` and `z p` are the extended vertical displacements at the common
horizontal argument, and `Y p` is the vertical coordinate. Uniform control
of the inverse is needed only for the limit graph. -/
theorem join_from_graphs {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {Z : ℕ → P → ℝ → ℝ} {z : P → ℝ → ℝ} {Y : P → ℝ}
    {η : ℕ → P → ℝ} {η₀ : P → ℝ} {B : ℝ → E} {D : ℝ≥0}
    {W : ℕ → ℝ → C(P, E)} {w : ℝ → C(P, E)}
    (hB : LipschitzWith D B)
    (hInv : ∀ p, AntilipschitzWith C (fun y ↦ y + z p y))
    (hZ : TendstoUniformly (fun n (q : P × ℝ) ↦ Z n q.1 q.2)
      (fun q ↦ z q.1 q.2) atTop)
    (hη : ∀ n p, η n p + Z n p (η n p) = Y p)
    (hη₀ : ∀ p, η₀ p + z p (η₀ p) = Y p)
    (hW : ∀ n p, W n (s n) p = B (η n p)) (hw : ∀ p, w c p = B (η₀ p)) :
    Tendsto (fun n ↦ W n (s n)) atTop (𝓝 (w c)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hsmall⟩ := exists_pos_mul_lt hε ((D : ℝ) * (C : ℝ))
  filter_upwards [Metric.tendstoUniformly_iff.mp hZ _ hδ] with n hn
  refine (ContinuousMap.dist_lt_iff hε).mpr fun p ↦ ?_
  rw [hW, hw]
  have hg := (hInv p).le_mul_dist (η n p) (η₀ p)
  change dist (η n p) (η₀ p) ≤ (C : ℝ) *
    dist (η n p + z p (η n p)) (η₀ p + z p (η₀ p)) at hg
  rw [hη₀, ← hη n p, dist_add_left] at hg
  refine (hB.dist_le_mul _ _).trans_lt <| (mul_le_mul_of_nonneg_left hg D.coe_nonneg).trans_lt ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hn (p, η n p)).le
    (mul_nonneg D.coe_nonneg C.coe_nonneg)).trans_lt hsmall

/-- Step 5 supplies pointwise bounds for the time derivative, uniform on
each compact spatial region. This gives the time estimate in the uniform
metric even without assuming differentiability as a map into a Banach space. -/
theorem profile_lipschitz_of_deriv {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {W : ℝ → C(P, ℝ)} {U : ℝ → P → ℝ}
    (h : ∀ t ∈ Icc a b, ∀ p, HasDerivWithinAt (fun r ↦ W r p) (U t p) (Icc a b) t ∧
      ‖U t p‖₊ ≤ C) :
    LipschitzOnWith C W (Icc a b) := by
  have hL (p : P) : LipschitzOnWith C (fun r ↦ W r p) (Icc a b) :=
    (convex_Icc _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun t ht ↦ (h t ht p).1) (fun t ht ↦ (h t ht p).2)
  refine LipschitzOnWith.of_dist_le_mul fun t ht u hu ↦ ?_
  exact (ContinuousMap.dist_le (mul_nonneg C.coe_nonneg dist_nonneg)).mpr
    (fun p ↦ (hL p).dist_le_mul t ht u hu)

section Indicators

open MeasureTheory
open scoped ENNReal

/-- The vertical integral in (st:W), for a signed density extended by zero.
Here `g y` means `y + Z(x,y)` at a fixed horizontal argument. -/
noncomputable def profile (p g : ℝ → ℝ) (Y : ℝ) : ℝ :=
  ∫ y, {y | Y < g y}.indicator p y

/-- Vertical length estimate on *one* component of E. -/
theorem strip_volume {S : Set ℝ} {g : ℝ → ℝ} {δ : ℝ} (Y : ℝ)
    (h : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ C * dist (g x) (g y)) :
    volume {x ∈ S | dist (g x) Y ≤ δ} ≤ ENNReal.ofReal ((C : ℝ) * (δ + δ)) := by
  refine (Real.volume_le_diam _).trans <| Metric.ediam_le_of_forall_dist_le fun x hx y hy ↦ ?_
  exact (h x hx.1 y hy.1).trans (mul_le_mul_of_nonneg_left
    ((dist_triangle_right _ _ Y).trans (add_le_add hx.2 hy.2)) C.coe_nonneg)

/-- Indicator comparison in the proof of Lemma 5.11(ii).
Neither a common inverse domain nor a sign condition on the density is needed.
For C = 32/31 on both components of E the length factor is 4 (32/31) δ. -/
theorem profile_estimate {S T : Set ℝ} {p g k : ℝ → ℝ} {δ B : ℝ} (Y : ℝ)
    (hp : Integrable p) (hsupp : ∀ x, x ∉ S ∪ T → p x = 0)
    (hB : ∀ x, |p x| ≤ B) (hg : Measurable g) (hk : Measurable k)
    (hS : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ C * dist (g x) (g y))
    (hT : ∀ x ∈ T, ∀ y ∈ T, dist x y ≤ C * dist (g x) (g y))
    (hδ : 0 ≤ δ) (hclose : ∀ x ∈ S ∪ T, dist (g x) (k x) ≤ δ) :
    dist (profile p g Y) (profile p k Y) ≤ 4 * B * (C : ℝ) * δ := by
  let U := {x ∈ S | dist (g x) Y ≤ δ}
  let V := {x ∈ T | dist (g x) Y ≤ δ}
  let G := {x | Y < g x}.indicator p
  let K := {x | Y < k x}.indicator p
  let D := (C : ℝ) * (δ + δ)
  have hD : 0 ≤ D := mul_nonneg C.coe_nonneg (add_nonneg hδ hδ)
  have hvol : volume (U ∪ V) ≤ ENNReal.ofReal (D + D) := by
    rw [ENNReal.ofReal_add hD hD]
    exact (measure_union_le U V).trans (add_le_add (strip_volume Y hS) (strip_volume Y hT))
  have hfin : volume (U ∪ V) < ∞ := hvol.trans_lt ENNReal.ofReal_lt_top
  have hGb : ∀ x, x ∉ U ∪ V → G x - K x = 0 := by
    intro x hx
    by_cases hmem : x ∈ S ∪ T
    · have big : δ < dist (g x) Y := by
        by_contra! h
        exact hx (hmem.elim (fun hs ↦ Or.inl ⟨hs, h⟩) (fun ht ↦ Or.inr ⟨ht, h⟩))
      have hsub := hclose x hmem
      rw [Real.dist_eq] at hsub big
      have heq : Y < g x ↔ Y < k x := by
        obtain ⟨h1,h2⟩ := abs_le.mp hsub
        rcases lt_abs.mp big with h | h <;> constructor <;> intro h' <;> linarith
      simp only [G, K, indicator, mem_ofPred_eq, heq, sub_self]
    · simp [G, K, indicator, hsupp x hmem]
  have hnorm (x : ℝ) : ‖G x - K x‖ ≤ B := by
    simp only [G, K, indicator, mem_ofPred_eq, Real.norm_eq_abs]
    split <;> split <;> simp only [sub_self, zero_sub, sub_zero, abs_neg, abs_zero]
      <;> first | exact hB x | exact (abs_nonneg _).trans (hB x)
  have hgi : Integrable G := hp.indicator (measurableSet_lt measurable_const hg)
  have hki : Integrable K := hp.indicator (measurableSet_lt measurable_const hk)
  have hBp : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  rw [dist_eq_norm, profile, profile, ← integral_sub hgi hki,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hGb]
  calc
    _ ≤ B * volume.real (U ∪ V) :=
      norm_setIntegral_le_of_norm_le_const hfin (fun x _ ↦ hnorm x)
    _ ≤ B * (D + D) :=
      mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (add_nonneg hD hD) hvol) hBp
    _ = _ := by unfold D; ring

/-- The inverse bound on one component follows from the admissibility
derivative bound. The derivative is only required on the interior. -/
theorem graph_lower_bound {S : Set ℝ} {z : ℝ → ℝ}
    (hS : Convex ℝ S) (hz : ContinuousOn z S)
    (hd : ∀ y ∈ interior S, DifferentiableAt ℝ z y ∧ |deriv z y| ≤ 1 / 32) :
    ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ (32 / 31 : ℝ) * dist (x + z x) (y + z y) := by
  have hdiff : DifferentiableOn ℝ z (interior S) :=
    fun y hy ↦ (hd y hy).1.differentiableWithinAt
  have hlo : ∀ y ∈ interior S, -(1 / 32 : ℝ) ≤ deriv z y :=
    fun y hy ↦ (abs_le.mp (hd y hy).2).1
  have hord (x) (hx : x ∈ S) (y) (hy : y ∈ S) (hxy : x ≤ y) :
      dist x y ≤ (32 / 31 : ℝ) * dist (x + z x) (y + z y) := by
    have h := hS.mul_sub_le_image_sub_of_le_deriv hz hdiff hlo x hx y hy hxy
    rw [dist_comm, dist_comm (x + z x), Real.dist_eq, Real.dist_eq, abs_of_nonneg
      (sub_nonneg.mpr hxy)]
    linarith [le_abs_self (y + z y - (x + z x))]
  intro x hx y hy
  rcases le_total x y with h | h
  · exact hord x hx y hy h
  · rw [dist_comm, dist_comm (x + z x)]
    exact hord y hy x hx h

/-- Uniform profile convergence from the vertical integral itself. At a
moving physical join, index by the common horizontal argument. At a fixed
late time, index by the physical coordinate after comparing the rescalings.
The conclusion holds simultaneously for all vertical coordinates. -/
theorem uniform_profiles {P : Type*} {S T : Set ℝ}
    {p : ℝ → ℝ} {B : ℝ} {g : P → ℝ → ℝ} {G : ℕ → P → ℝ → ℝ}
    (hp : Integrable p) (hsupp : ∀ x, x ∉ S ∪ T → p x = 0)
    (hB : ∀ x, |p x| ≤ B) (hg : ∀ u, Measurable (g u)) (hG : ∀ n u, Measurable (G n u))
    (hS : ∀ u, ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ C * dist (g u x) (g u y))
    (hT : ∀ u, ∀ x ∈ T, ∀ y ∈ T, dist x y ≤ C * dist (g u x) (g u y))
    (hclose : TendstoUniformlyOn (fun n (q : P × ℝ) ↦ G n q.1 q.2)
      (fun q ↦ g q.1 q.2) atTop (univ ×ˢ (S ∪ T))) :
    TendstoUniformly (fun n (q : P × ℝ) ↦ profile p (G n q.1) q.2)
      (fun q ↦ profile p (g q.1) q.2) atTop := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hsmall⟩ := exists_pos_mul_lt hε (4 * B * (C : ℝ))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hclose _ hδ] with n hn q
  exact (profile_estimate q.2 hp hsupp hB (hg q.1) (hG n q.1) (hS q.1) (hT q.1)
    hδ.le (fun x hx ↦ (hn (q.1, x) ⟨mem_univ _, hx⟩).le)).trans_lt hsmall

/-- Physical-time conclusion from the graph comparison on the common
late interval and the identified limit on the open-ended early interval.
The compact parameter space can be a closed rectangle in (X,Y). The maps
`g t u` and `G n t u` include their respective horizontal rescalings.
The time bound C and inverse bound D are independent of the index.
No inverse or differentiability of the profiles at moving edges is assumed. -/
theorem uniform_from_late_graphs {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {W : ℕ → ℝ → C(P, ℝ)} {w : ℝ → C(P, ℝ)}
    {S T : Set ℝ} {p : ℝ → ℝ} {B : ℝ} {D : ℝ≥0} {Y : P → ℝ}
    {g : ℝ → P → ℝ → ℝ} {G : ℕ → ℝ → P → ℝ → ℝ}
    (hc : c ∈ Icc a b) (hs : Tendsto s atTop (𝓝 c))
    (hs' : ∀ n, s n ∈ Icc a b)
    (hl : ∀ n, LipschitzOnWith C (W n) (Icc a (s n)))
    (hr : ∀ n, LipschitzOnWith C (W n) (Icc (s n) b))
    (hw : LipschitzOnWith C w (Icc c b))
    (he : ∀ t ∈ Ico a c, Tendsto (fun n ↦ W n t) atTop (𝓝 (w t)))
    (hp : Integrable p) (hsupp : ∀ x, x ∉ S ∪ T → p x = 0)
    (hB : ∀ x, |p x| ≤ B)
    (hlim : ∀ t ∈ Icc c b, ∀ u, w t u = profile p (g t u) (Y u) ∧ Measurable (g t u))
    (hseq : ∀ n, ∀ t ∈ Icc (s n) b, ∀ u,
      W n t u = profile p (G n t u) (Y u) ∧ Measurable (G n t u))
    (hS : ∀ t ∈ Icc c b, ∀ u, ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D * dist (g t u x) (g t u y))
    (hT : ∀ t ∈ Icc c b, ∀ u, ∀ x ∈ T, ∀ y ∈ T, dist x y ≤ D * dist (g t u x) (g t u y))
    (hclose : ∀ δ > (0 : ℝ), ∀ᶠ n in atTop, ∀ t ∈ Icc (max (s n) c) b,
      ∀ u, ∀ x ∈ S ∪ T, dist (g t u x) (G n t u x) ≤ δ) :
    TendstoUniformlyOn W w atTop (Icc a b) := by
  apply uniform_from_overlap hc hs hs' hl hr hw he
  intro ε hε
  obtain ⟨δ, hδ, hsmall⟩ := exists_pos_mul_lt hε (4 * B * (D : ℝ))
  filter_upwards [hclose δ hδ] with n hn t ht
  have h₁ : t ∈ Icc c b := ⟨(le_max_right _ _).trans ht.1, ht.2⟩
  have h₂ : t ∈ Icc (s n) b := ⟨(le_max_left _ _).trans ht.1, ht.2⟩
  refine (ContinuousMap.dist_lt_iff hε).mpr fun u ↦ ?_
  rw [(hlim t h₁ u).1, (hseq n t h₂ u).1]
  exact (profile_estimate (Y u) hp hsupp hB (hlim t h₁ u).2 (hseq n t h₂ u).2
    (hS t h₁ u) (hT t h₁ u) hδ.le (hn t ht u)).trans_lt hsmall

end Indicators

end Gsqg.MovingJoin

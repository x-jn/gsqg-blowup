module

public import Gsqg.Plane.Local.PhysicalFlow
public import Gsqg.Plane.Exterior.TimeMeasure
public import Gsqg.Plane.Exterior.Coordinates

/-!
# Conservation laws and bounds independent of the solution interval

The backward flow conjugated by the Euclidean coordinate map is a
measure-preserving equivalence. The scalar is therefore an exact
rearrangement of the datum. Both the supremum and the integral used
in the velocity estimate are invariant.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal

namespace Gsqg.Plane.Local

variable {α S t : ℝ} {f g : Data} {θ : ScalarPath} {u : VectorPath}

/-- A common bound for the transported scalar and the velocity. -/
def datumSize (α : ℝ) (f : Data) : ℝ :=
  max (SchwartzMap.seminorm ℝ 0 0 f)
    (velocityConstant α * (SchwartzMap.seminorm ℝ 0 0 f + ∫ x, ‖f x‖))

theorem datumSize_nonneg (ha : 0 < α) (hb : α < 1) (f : Data) :
    0 ≤ datumSize α f :=
  le_max_of_le_right (mul_nonneg (velocityConstant_pos ha hb).le
    (add_nonneg (apply_nonneg _ _) (integral_nonneg fun _ => norm_nonneg _)))

theorem continuous_datumSize (α : ℝ) : Continuous (datumSize α) := by
  unfold datumSize
  simp_rw [← SchwartzMap.norm_toLp_one]
  fun_prop

theorem scalar_le_datumSize (α : ℝ) (f : Data) (x : E) : ‖f x‖ ≤ datumSize α f :=
  (f.norm_le_seminorm ℝ x).trans (le_max_left _ _)

theorem velocity_le_datumSize (ha : 0 < α) (hb : α < 1) (f : Data) (x : E) :
    ‖velocity α f x‖ ≤ datumSize α f :=
  (norm_velocity_le ha hb f (f.norm_le_seminorm ℝ) x).trans (le_max_right _ _)

/-- A pointwise rearrangement by a measurable, area preserving bijection. -/
def Rearranged (g f : Data) : Prop :=
  ∃ T : E ≃ᵐ E, MeasurePreserving T ∧ (g : E → ℝ) = f ∘ T

theorem rearranged_of_flow (h : Solves α f S θ u) (hv : SmoothField S (pullVelocity u))
    (hd : DivergenceFree S (pullVelocity u)) (ht : t ∈ Icc 0 S) :
    Rearranged (θ t) f := by
  let e := L.toHomeomorph.toMeasurableEquiv
  let T := e.symm.trans ((hv.measurableFlow ⟨t,ht⟩ hv.start).trans e)
  refine ⟨T, Exterior.measurePreserving_conj (hv.flow_preserving hd ⟨t,ht⟩ hv.start), ?_⟩
  funext x
  have hp := congrFun (hv.pullback (ofSolves h) ht) (L.symm x)
  rw [hv.backward_eq ht, pull, L.apply_symm_apply] at hp
  exact hp

namespace Rearranged

theorem range_eq (h : Rearranged g f) : Set.range g = Set.range f := by
  obtain ⟨T,_,he⟩ := h
  rw [he]
  exact T.surjective.range_comp _

theorem integrable_iff (h : Rearranged g f) (Φ : ℝ → ℝ) :
    Integrable (fun x => Φ (g x)) ↔ Integrable (fun x => Φ (f x)) := by
  obtain ⟨T,hm,he⟩ := h
  rw [he]
  exact hm.integrable_comp_emb T.measurableEmbedding (g := fun x => Φ (f x))

theorem integral_eq (h : Rearranged g f) (Φ : ℝ → ℝ) :
    (∫ x, Φ (g x)) = ∫ x, Φ (f x) := by
  obtain ⟨T,hm,he⟩ := h
  rw [he]
  exact hm.integral_comp' (fun x => Φ (f x))

theorem eLpNorm_eq (h : Rearranged g f) (p : ℝ≥0∞) :
    eLpNorm g p volume = eLpNorm f p volume := by
  obtain ⟨T,hm,he⟩ := h
  rw [he]
  exact eLpNorm_comp_measurePreserving f.continuous.aestronglyMeasurable hm

theorem norm_toLp_eq (h : Rearranged g f) (p : ℝ≥0∞) :
    ‖g.toLp p volume‖ = ‖f.toLp p volume‖ := by
  rw [SchwartzMap.norm_toLp, SchwartzMap.norm_toLp, h.eLpNorm_eq]

private theorem seminorm_le (he : Set.range g = Set.range f) :
    SchwartzMap.seminorm ℝ 0 0 g ≤ SchwartzMap.seminorm ℝ 0 0 f := by
  refine SchwartzMap.seminorm_le_bound ℝ 0 0 g (apply_nonneg _ _)
    (fun x => ?_)
  have hx : g x ∈ Set.range f := he ▸ Set.mem_range_self x
  obtain ⟨y,hy⟩ := hx
  rw [pow_zero, one_mul, norm_iteratedFDeriv_zero, ← hy]
  exact f.norm_le_seminorm ℝ y

theorem seminorm_eq (h : Rearranged g f) :
    SchwartzMap.seminorm ℝ 0 0 g = SchwartzMap.seminorm ℝ 0 0 f :=
  le_antisymm (seminorm_le h.range_eq) (seminorm_le h.range_eq.symm)

theorem datumSize_eq (h : Rearranged g f) (α : ℝ) : datumSize α g = datumSize α f := by
  rw [datumSize, datumSize, h.seminorm_eq, h.integral_eq (fun z => ‖z‖)]

end Rearranged

/-- Change of coordinates for a spatial derivative in operator norm. -/
theorem pullVelocity_deriv_bound {u : E → E} (hu : ContDiff ℝ ∞ u) {M : ℝ}
    (_hM : 0 ≤ M) (h : ∀ x : E, ‖fderiv ℝ u x‖ ≤ M) (x : Point) :
    ‖fderiv ℝ (fun y => L.symm (u (L y))) x‖ ≤ 2 * M := by
  have hd := Exterior.inChart_deriv (z := x)
    ((hu.differentiable (by simp) (L x)).hasFDerivAt)
  change ‖fderiv ℝ (Exterior.inChart u) x‖ ≤ _
  rw [hd.fderiv]
  exact (Exterior.inChartD_bound _).trans (mul_le_mul_of_nonneg_left (h _) zero_le_two)

/-- The scalar at any time is the rearrangement obtained from the backward flow. -/
theorem scalar_rearranged (ha : 0 < α) (hb : α < 1) (h : Solves α f S θ u)
    (ht : t ∈ Icc 0 S) : Rearranged (θ t) f :=
  rearranged_of_flow h (physical ha hb h) (physical_div ha hb h) ht

/-- Every scalar integral that converges for the datum also converges at
time `t` and takes the same value there. -/
theorem scalar_integral (ha : 0 < α) (hb : α < 1) (h : Solves α f S θ u)
    (ht : t ∈ Icc 0 S) {Φ : ℝ → ℝ} (hΦ : Integrable (fun x => Φ (f x))) :
    Integrable (fun x => Φ (θ t x)) ∧ (∫ x, Φ (θ t x)) = ∫ x, Φ (f x) := by
  have hr := scalar_rearranged ha hb h ht
  exact ⟨(hr.integrable_iff Φ).mpr hΦ, hr.integral_eq Φ⟩

theorem scalar_mass (ha : 0 < α) (hb : α < 1) (h : Solves α f S θ u)
    (ht : t ∈ Icc 0 S) : (∫ x, θ t x) = ∫ x, f x :=
  (scalar_integral ha hb h ht (Φ := id) f.integrable).2

theorem scalar_L1 (ha : 0 < α) (hb : α < 1) (h : Solves α f S θ u)
    (ht : t ∈ Icc 0 S) : (∫ x, ‖θ t x‖) = ∫ x, ‖f x‖ :=
  (scalar_integral ha hb h ht (Φ := fun z => ‖z‖) f.integrable.norm).2

theorem scalar_L2_sq (ha : 0 < α) (hb : α < 1) (h : Solves α f S θ u)
    (ht : t ∈ Icc 0 S) : (∫ x, θ t x ^ 2) = ∫ x, f x ^ 2 :=
  (scalar_integral ha hb h ht (Φ := fun z => z ^ 2)
    (f.memLp 2 (by norm_num) volume).integrable_sq).2

/-- Conservation holds for all Lebesgue exponents, including infinity. -/
theorem scalar_Lp (ha : 0 < α) (hb : α < 1) (h : Solves α f S θ u)
    (ht : t ∈ Icc 0 S) (p : ℝ≥0∞) (hp : p ≠ 0) :
    MemLp (θ t) p volume ∧ ‖(θ t).toLp p volume‖ = ‖f.toLp p volume‖ :=
  ⟨(θ t).memLp p hp volume, (scalar_rearranged ha hb h ht).norm_toLp_eq p⟩

theorem datumSize_conserved (ha : 0 < α) (hb : α < 1) (h : Solves α f S θ u)
    (ht : t ∈ Icc 0 S) : datumSize α (θ t) = datumSize α f :=
  (scalar_rearranged ha hb h ht).datumSize_eq α

theorem physical_velocity_bound (ha : 0 < α) (hb : α < 1) (h : Solves α f S θ u)
    (ht : t ∈ Icc 0 S) (x : E) : ‖u t x‖ ≤ datumSize α f := by
  rw [(h.law t ht).eq_velocity, ← datumSize_conserved ha hb h ht]
  exact velocity_le_datumSize ha hb _ _

/-- The splitting radius is arbitrary. Both coefficients are initial data,
so the same radius may be used throughout the time interval. -/
theorem physical_velocity_split (ha : 0 < α) (hb : α < 1) (h : Solves α f S θ u)
    (ht : t ∈ Icc 0 S) {r : ℝ} (hr : 0 < r) (x : E) :
    ‖u t x‖ ≤ SchwartzMap.seminorm ℝ 0 0 f * (∫ z, kernelNear α r z) +
      (α * rieszConstant α * r ^ (-(1 + α))) * ∫ y, ‖f y‖ := by
  rw [(h.law t ht).eq_velocity, ← (scalar_rearranged ha hb h ht).seminorm_eq,
    ← scalar_L1 ha hb h ht]
  exact norm_velocity_le_split ha hb hr (θ t) ((θ t).norm_le_seminorm ℝ) x

/-- The optimized amplitude and mass estimate along a physical solution. -/
theorem physical_velocity_interpolation (ha : 0 < α) (hb : α < 1) (h : Solves α f S θ u)
    (ht : t ∈ Icc 0 S) (x : E) :
    ‖u t x‖ ≤ velocityConstant α * (SchwartzMap.seminorm ℝ 0 0 f) ^ ((1 + α) / 2) *
      (∫ y, ‖f y‖) ^ ((1 - α) / 2) := by
  rw [(h.law t ht).eq_velocity, ← (scalar_rearranged ha hb h ht).seminorm_eq,
    ← scalar_L1 ha hb h ht]
  exact norm_velocity_le_interpolation ha hb (θ t) ((θ t).norm_le_seminorm ℝ) x

/-- No norm of the evolving solution enters the two pointwise bounds. -/
theorem velocity_bounds (ha : 0 < α) (hb : α < 1) (h : Solves α f S θ u) :
    SmoothField S (pullVelocity u) ∧
    (∀ t ∈ Icc 0 S, ∀ x, ‖pullVelocity u t x‖ ≤ datumSize α f) ∧
    (∀ t ∈ Icc 0 S, ∀ x : E, ‖θ t x‖ ≤ datumSize α f) := by
  refine ⟨physical ha hb h, fun t ht x => ?_, fun t ht x => ?_⟩
  · exact (Exterior.norm_L_symm _).trans (physical_velocity_bound ha hb h ht (L x))
  · exact (scalar_le_datumSize α _ x).trans_eq (datumSize_conserved ha hb h ht)

/-- Both directions of the two-time flow satisfy the same displacement
bound. No spatial derivative of the velocity enters this estimate. -/
theorem physical_flow_displacement (ha : 0 < α) (hb : α < 1) (h : Solves α f S θ u)
    (a b : Icc 0 S) (x : Point) :
    ‖(physical ha hb h).flow a b x - x‖ ≤ datumSize α f * |b.val - a.val| := by
  let hv := physical ha hb h
  have hm := (convex_Icc (0 : ℝ) S).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := datumSize α f) (hv.trace_solves a x)
    (fun t ht => (velocity_bounds ha hb h).2.1 t ht _) a.property b.property
  rw [hv.trace_start, Real.norm_eq_abs] at hm
  exact hm

/-- Propagation of a polynomial weight costs only a polynomial in the
distance travelled. Swapping the two times also controls the inverse flow. -/
theorem physical_flow_weight (ha : 0 < α) (hb : α < 1) (h : Solves α f S θ u)
    (a b : Icc 0 S) (k : ℕ) (x : Point) :
    W k x ≤ (2 * (1 + 2 * (datumSize α f * |b.val - a.val|)^2))^k *
      W k ((physical ha hb h).flow a b x) := by
  let y := (physical ha hb h).flow a b x
  have hd : ‖y - x‖ ≤ datumSize α f * |b.val - a.val| :=
    physical_flow_displacement ha hb h a b x
  have hq : Q (y - x) ≤ 1 + 2 * (datumSize α f * |b.val - a.val|)^2 := by
    exact (Q_bounds _).2.trans (by gcongr)
  have hw := W_triangle k x (y - x)
  rw [show x + (y - x) = y by abel] at hw
  refine hw.trans (mul_le_mul_of_nonneg_right ?_ (W_nonneg _ _))
  exact pow_le_pow_left₀ (mul_nonneg zero_le_two (Q_pos _).le)
    (mul_le_mul_of_nonneg_left hq zero_le_two) k

/-- A polynomial bound for the weighted scalar at any time in the slab. -/
theorem physical_scalar_weight (ha : 0 < α) (hb : α < 1) (h : Solves α f S θ u)
    (ht : t ∈ Icc 0 S) (k : ℕ) {A : ℝ} (hA : ∀ y, W k y * |pull f y| ≤ A) (x : Point) :
    W k x * |pull (θ t) x| ≤ (2 * (1 + 2 * (datumSize α f * t)^2))^k * A := by
  let hv := physical ha hb h
  have hw := physical_flow_weight ha hb h ⟨t,ht⟩ hv.start k x
  change W k x ≤ (2 * (1 + 2 * (datumSize α f * |0 - t|)^2))^k *
    W k (hv.flow ⟨t,ht⟩ hv.start x) at hw
  rw [zero_sub, abs_neg, abs_of_nonneg ht.1] at hw
  have hp := congrFun (hv.pullback (ofSolves h) ht) x
  rw [hv.backward_eq ht] at hp
  rw [hp]
  refine (mul_le_mul_of_nonneg_right hw (abs_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hA _) (by positivity)

end Gsqg.Plane.Local

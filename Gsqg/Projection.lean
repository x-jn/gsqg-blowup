module

public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Two projections used in the outer fixed point argument

The continuous scalar retraction in §6 uses the final interval
`Ici a` in the ordered metric space `D` of times (in the paper `D = [0,T]`).
Its continuity constant in the uniform norm is at most three. The separate
nearest-point construction in `ou:proj` works on compact convex
sets of a real inner product space, in particular in the real Hilbert space of
square-integrable vector fields.
-/

noncomputable section

open Set
open scoped NNReal

namespace Gsqg.Projection

def clip (ρ : ℝ≥0) (x : ℝ) : ℝ := min (ρ : ℝ) (max (-(ρ : ℝ)) x)

theorem clip_lipschitz (ρ : ℝ≥0) : LipschitzWith 1 (clip ρ) :=
  (LipschitzWith.id.const_max (-(ρ : ℝ))).const_min (ρ : ℝ)

theorem clip_bound (ρ : ℝ≥0) (x : ℝ) : |clip ρ x| ≤ ρ := by
  exact abs_le.mpr ⟨le_min (neg_le_self ρ.coe_nonneg) (le_max_left _ _), min_le_left _ _⟩

theorem clip_eq {ρ : ℝ≥0} {x : ℝ} (hx : |x| ≤ ρ) : clip ρ x = x := by
  rw [clip, max_eq_right (abs_le.mp hx).1, min_eq_right (abs_le.mp hx).2]

section Time
variable {D : Type*} [MetricSpace D] [LinearOrder D]
variable (a : D) (ρ L : ℝ≥0) (f : C(D, ℝ))

/-- The infimum of the cones with vertices at clipped values on the final interval. -/
def envelope (t : D) : ℝ := ⨅ u : Ici a, clip ρ (f u) + (L : ℝ) * dist t u

theorem envelope_le (t u : D) (hu : a ≤ u) :
    envelope a ρ L f t ≤ clip ρ (f u) + (L : ℝ) * dist t u := by
  apply ciInf_le (f := fun v : Ici a => clip ρ (f v) + (L : ℝ) * dist t v) _ ⟨u, hu⟩
  refine ⟨-(ρ : ℝ), forall_mem_range.mpr fun v => ?_⟩
  exact le_add_of_le_of_nonneg (abs_le.mp (clip_bound ρ _)).1
    (mul_nonneg L.coe_nonneg dist_nonneg)

theorem envelope_bound {t : D} (ht : a ≤ t) : |envelope a ρ L f t| ≤ ρ := by
  refine abs_le.mpr ⟨le_ciInf fun u => ?_, ?_⟩
  · exact le_add_of_le_of_nonneg (abs_le.mp (clip_bound ρ _)).1
      (mul_nonneg L.coe_nonneg dist_nonneg)
  · have h := envelope_le a ρ L f t t ht
    rw [dist_self, mul_zero, add_zero] at h
    exact h.trans (abs_le.mp (clip_bound ρ _)).2

theorem envelope_lipschitz : LipschitzWith L (envelope a ρ L f) := by
  have step : ∀ s t, envelope a ρ L f s - envelope a ρ L f t ≤ (L : ℝ) * dist s t := by
    intro s t
    rw [sub_le_comm]
    apply le_ciInf
    intro u
    have h := mul_le_mul_of_nonneg_left (dist_triangle s t (u : D)) L.coe_nonneg
    rw [mul_add] at h
    linarith only [h, envelope_le a ρ L f s u u.property]
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨step s t, (dist_comm t s) ▸ step t s⟩

/-- Both bounds are needed. The envelope of an admissible function is the
function itself on the whole final interval, including its left endpoint. -/
theorem envelope_eq (hρ : ∀ t, |f t| ≤ ρ) (hL : LipschitzOnWith L f (Ici a))
    {t : D} (ht : a ≤ t) : envelope a ρ L f t = f t := by
  apply le_antisymm
  · simpa only [clip_eq (hρ t), dist_self, mul_zero, add_zero] using envelope_le a ρ L f t t ht
  · apply le_ciInf
    intro u
    rw [clip_eq (hρ u)]
    have h := hL.dist_le_mul t ht u u.property
    rw [Real.dist_eq] at h
    exact sub_le_iff_le_add'.mp (le_trans (le_abs_self _) h)

variable [OrderClosedTopology D]

/-- The correction at the seam is applied before the second clipping. -/
def retract : C(D, ℝ) where
  toFun t := if a ≤ t then envelope a ρ L f t
    else clip ρ (clip ρ (f t) + envelope a ρ L f a - clip ρ (f a))
  continuous_toFun := by
    refine continuous_if_le continuous_const continuous_id
      (envelope_lipschitz a ρ L f).continuous.continuousOn ?_ ?_
    · exact ((clip_lipschitz ρ).continuous.comp ((((clip_lipschitz ρ).continuous.comp
        f.continuous).add continuous_const).sub continuous_const)).continuousOn
    · intro t ht
      subst t
      rw [add_sub_cancel_left, clip_eq (envelope_bound a ρ L f le_rfl)]

theorem retract_bound (t : D) : |retract a ρ L f t| ≤ ρ := by
  change |if a ≤ t then envelope a ρ L f t else _| ≤ _
  split
  · exact envelope_bound a ρ L f ‹_›
  · exact clip_bound ρ _

theorem retract_lipschitzOn : LipschitzOnWith L (retract a ρ L f) (Ici a) := by
  intro s hs t ht
  have h (u : D) (hu : a ≤ u) : retract a ρ L f u = envelope a ρ L f u := ite_eq_left hu
  rw [h s hs, h t ht]
  exact envelope_lipschitz a ρ L f s t

/-- Formula `ou:Pi`. -/
theorem retract_eq (hρ : ∀ t, |f t| ≤ ρ) (hL : LipschitzOnWith L f (Ici a)) :
    retract a ρ L f = f := by
  ext t
  change (if a ≤ t then envelope a ρ L f t else _) = _
  split
  · exact envelope_eq a ρ L f hρ hL ‹_›
  · rw [envelope_eq a ρ L f hρ hL le_rfl, clip_eq (hρ a), add_sub_cancel_right,
      clip_eq (hρ t), clip_eq (hρ t)]

variable [CompactSpace D]

omit [OrderClosedTopology D] in
theorem envelope_stable (g : C(D, ℝ)) (t : D) :
    |envelope a ρ L f t - envelope a ρ L g t| ≤ dist f g := by
  have step : ∀ p q : C(D, ℝ), envelope a ρ L p t - envelope a ρ L q t ≤ dist p q := by
    intro p q
    rw [sub_le_comm]
    apply le_ciInf
    intro u
    have h := (clip_lipschitz ρ).dist_le_mul (p u) (q u)
    rw [NNReal.coe_one, one_mul] at h
    have hk := h.trans (ContinuousMap.dist_apply_le_dist (f := p) (g := q) (u : D))
    rw [Real.dist_eq] at hk
    linarith only [le_abs_self (clip ρ (p u) - clip ρ (q u)), hk, envelope_le a ρ L p t u u.property]
  exact abs_sub_le_iff.mpr ⟨step f g, (dist_comm g f) ▸ step g f⟩

/-- Supremum norm continuity for the step defining the matrix entries in `ou:map`. -/
theorem retract_lipschitz : LipschitzWith 3 (fun g => retract a ρ L g) := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  have hclip (x y : ℝ) : |clip ρ x - clip ρ y| ≤ |x-y| := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using (clip_lipschitz ρ).dist_le_mul x y
  have hc (t : D) : |clip ρ (p t) - clip ρ (q t)| ≤ dist p q := by
    apply (hclip _ _).trans
    rw [← Real.dist_eq]
    exact ContinuousMap.dist_apply_le_dist _
  rw [NNReal.coe_ofNat]
  refine (ContinuousMap.dist_le (mul_nonneg (by norm_num) dist_nonneg)).mpr fun t => ?_
  rw [Real.dist_eq]
  change |(if a ≤ t then envelope a ρ L p t else _) - (if a ≤ t then envelope a ρ L q t else _)| ≤ _
  split
  · linarith only [envelope_stable a ρ L p q t, dist_nonneg (x := p) (y := q)]
  · apply (hclip _ _).trans
    have h₁ := abs_le.mp (hc t)
    have h₂ := abs_le.mp (envelope_stable a ρ L p q a)
    have h₃ := abs_le.mp (hc a)
    apply abs_le.mpr
    constructor <;> linarith

/-- On the compact time interval the infimum in the formula is attained. -/
theorem envelope_attained (t : D) :
    ∃ u : D, a ≤ u ∧ envelope a ρ L f t = clip ρ (f u) + (L : ℝ) * dist t u := by
  have hc : Continuous (fun u => clip ρ (f u) + (L : ℝ) * dist t u) :=
    ((clip_lipschitz ρ).continuous.comp f.continuous).add
      (continuous_const.mul (continuous_const.dist continuous_id))
  obtain ⟨u, hu, h⟩ := isClosed_Ici.isCompact.exists_isMinOn (s := Ici a) ⟨a, le_rfl⟩
    hc.continuousOn
  exact ⟨u, hu, le_antisymm (envelope_le a ρ L f t u hu) (le_ciInf fun v => h v.property)⟩

/-- Trace-free matrix paths, represented by their four continuous entries.
The projection computes just three entries and recovers the last using the trace. -/
abbrev Paths (D : Type*) [TopologicalSpace D] := Fin 2 → Fin 2 → C(D, ℝ)

def traceFree (R : Paths D) : Prop := R 1 1 = -R 0 0

def matrixRetract (R : Paths D) : Paths D := fun i j =>
  if i = 1 ∧ j = 1 then -retract a ρ L (R 0 0) else retract a ρ L (R i j)

omit [CompactSpace D] in
theorem matrixRetract_trace (R : Paths D) : traceFree (matrixRetract a ρ L R) := by
  simp [traceFree, matrixRetract]

omit [CompactSpace D] in
/-- Conditions on the error matrix used in both parts of `ou:stretch`. -/
theorem matrixRetract_bounds (R : Paths D) (i j : Fin 2) :
    (∀ t, |matrixRetract a ρ L R i j t| ≤ ρ) ∧
    LipschitzOnWith L (matrixRetract a ρ L R i j) (Ici a) := by
  unfold matrixRetract
  split
  · refine ⟨fun t => ?_, (retract_lipschitzOn a ρ L (R 0 0)).neg⟩
    simpa only [neg_apply, abs_neg] using retract_bound a ρ L (R 0 0) t
  · exact ⟨retract_bound a ρ L (R i j), retract_lipschitzOn a ρ L (R i j)⟩

theorem matrixRetract_continuous : Continuous (matrixRetract a ρ L) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  by_cases h : i = 1 ∧ j = 1
  · simp only [matrixRetract, ite_eq_left h]
    exact ((retract_lipschitz a ρ L).continuous.comp
      ((continuous_apply 0).comp (continuous_apply 0))).neg
  · simp only [matrixRetract, ite_eq_right h]
    exact (retract_lipschitz a ρ L).continuous.comp
      ((continuous_apply j).comp (continuous_apply i))

omit [CompactSpace D] in
theorem matrixRetract_eq (R : Paths D) (hR : traceFree R)
    (hρ : ∀ i j t, |R i j t| ≤ ρ)
    (hL : ∀ i j, LipschitzOnWith L (R i j) (Ici a)) :
    matrixRetract a ρ L R = R := by
  funext i j
  unfold matrixRetract
  split
  · next h =>
      rw [retract_eq a ρ L _ (hρ 0 0) (hL 0 0), h.1, h.2]
      exact hR.symm
  · exact retract_eq a ρ L _ (hρ i j) (hL i j)

omit [CompactSpace D] in
/-- Step 4 of `ou:end`. The two Lipschitz constants add, so the estimates
for both matrix paths must be made small relative to the final cap. -/
theorem correction_inactive (M₀ Mhat : Paths D) (h₀ : traceFree M₀) (hh : traceFree Mhat)
    (hρ : ∀ i j t, |M₀ i j t - Mhat i j t| ≤ ρ)
    (K₀ Kh : ℝ≥0) (hK : K₀ + Kh ≤ L)
    (hL₀ : ∀ i j, LipschitzOnWith K₀ (M₀ i j) (Ici a))
    (hLh : ∀ i j, LipschitzOnWith Kh (Mhat i j) (Ici a)) :
    Mhat + matrixRetract a ρ L (M₀ - Mhat) = M₀ := by
  rw [matrixRetract_eq a ρ L (M₀ - Mhat) _ hρ _, add_sub_cancel]
  · unfold traceFree at *
    simp only [Pi.sub_apply, h₀, hh, neg_sub_neg, neg_sub]
  · intro i j
    exact ((hL₀ i j).sub (hLh i j)).weaken hK

end Time

section Caps
open Filter Real

/-- The threshold in `ou:end` is chosen only after fixing α. The exponents
use ℓ = L_{j-1} and L_j = ℓ^(5/4). The Lipschitz scale controls the sum of
the two constants before multiplying by the common factor H_j². -/
theorem eventually_caps {α : ℝ} (hα : 0 < α) (C₀ Ch : ℝ) :
    ∀ᶠ ℓ : ℝ in atTop,
      2 * Real.exp (-(α^2 / 200) * ℓ ^ (1/2 : ℝ)) ≤
        (1/2 : ℝ) * Real.exp (-((ℓ ^ (5/4 : ℝ)) ^ (1/10 : ℝ))) ∧
      C₀ + Ch ≤ ℓ ^ (5/4 : ℝ) := by
  have hc : 0 < α^2 / 200 := by positivity
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop (show (0 : ℝ) < 1/8 by norm_num)).eventually
      (eventually_ge_atTop (Real.log 4)),
    (tendsto_rpow_atTop (show (0 : ℝ) < 3/8 by norm_num)).eventually
      (eventually_ge_atTop (2 / (α^2 / 200))),
    (tendsto_rpow_atTop (show (0 : ℝ) < 5/4 by norm_num)).eventually
      (eventually_ge_atTop (C₀ + Ch))] with ℓ hℓ h₁ h₂ hL
  refine ⟨?_, hL⟩
  have hmul : 2 * ℓ ^ (1/8 : ℝ) ≤ (α^2 / 200) * ℓ ^ (1/2 : ℝ) := by
    rw [show (1/2 : ℝ) = 3/8 + 1/8 by norm_num, Real.rpow_add hℓ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀' hc).mp h₂) (Real.rpow_nonneg hℓ.le _)
  rw [← Real.rpow_mul hℓ.le, show (5/4 : ℝ) * (1/10 : ℝ) = 1/8 by norm_num]
  have hexp : Real.exp (Real.log 4 + -(α^2 / 200) * ℓ ^ (1/2 : ℝ)) ≤
      Real.exp (-(ℓ ^ (1/8 : ℝ))) := by
    apply Real.exp_le_exp.mpr
    rw [neg_mul]
    linarith
  rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4)] at hexp
  linarith

/-- Applying `eventually_caps` gives the exact retraction in `ou:Mjdef`
for all sufficiently large previous scales, independently of the data and H. -/
theorem eventually_inactive {α : ℝ} (hα : 0 < α) (C₀ Ch : ℝ≥0)
    {D : Type*} [MetricSpace D] [LinearOrder D] [OrderClosedTopology D] :
    ∀ᶠ ℓ : ℝ in atTop, ∀ (a : D) (H : ℝ≥0) (M₀ Mhat : Paths D),
      traceFree M₀ → traceFree Mhat →
      (∀ i j t, |M₀ i j t - Mhat i j t| ≤
        2 * Real.exp (-(α^2 / 200) * ℓ ^ (1/2 : ℝ))) →
      (∀ i j, LipschitzOnWith (C₀ * H^2) (M₀ i j) (Ici a)) →
      (∀ i j, LipschitzOnWith (Ch * H^2) (Mhat i j) (Ici a)) →
      Mhat + matrixRetract a
        (Real.toNNReal ((1/2 : ℝ) * Real.exp (-((ℓ ^ (5/4 : ℝ)) ^ (1/10 : ℝ)))))
        (H^2 * Real.toNNReal (ℓ ^ (5/4 : ℝ))) (M₀ - Mhat) = M₀ := by
  filter_upwards [eventually_caps hα C₀ Ch] with ℓ h
  intro a H M₀ Mhat h₀ hh he hL₀ hLh
  refine correction_inactive a _ _ _ _ h₀ hh (fun i j t => ?_) _ _ ?_ hL₀ hLh
  · exact ((he i j t).trans h.1).trans (Real.le_coe_toNNReal _)
  · rw [← add_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mp (h.2.trans (Real.le_coe_toNNReal _)))
      zero_le

end Caps

section Nearest

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}

theorem nearest_dist_le (hK : Convex ℝ K) {x y p q : E}
    (hp : p ∈ K) (hq : q ∈ K)
    (hx : ‖x - p‖ = ⨅ w : K, ‖x - w‖)
    (hy : ‖y - q‖ = ⨅ w : K, ‖y - w‖) :
    dist p q ≤ dist x y := by
  have h₁ := (norm_eq_iInf_iff_real_inner_le_zero hK hp).mp hx q hq
  have h₂ := (norm_eq_iInf_iff_real_inner_le_zero hK hq).mp hy p hp
  rw [← neg_sub p q, inner_neg_right] at h₁
  have h : ‖p - q‖ ^ 2 ≤ inner ℝ (x - y) (p - q) := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left] at h₁ h₂ ⊢
    linarith
  rw [dist_eq_norm, dist_eq_norm]
  by_cases hzero : p = q
  · simp [hzero]
  · apply le_of_mul_le_mul_right _ (norm_sub_pos_iff.mpr hzero)
    rw [← sq]
    exact h.trans (real_inner_le_norm _ _)

variable (hne : K.Nonempty) (hcmp : IsCompact K) (hK : Convex ℝ K)

/-- The field projection of `ou:proj`, with its value in the admissible set. -/
def nearest (x : E) : K :=
  let h := exists_norm_eq_iInf_of_complete_convex hne hcmp.isComplete hK x
  ⟨h.choose, h.choose_spec.1⟩

theorem nearest_minimizes (x : E) :
    ‖x - (nearest hne hcmp hK x : E)‖ = ⨅ w : K, ‖x - w‖ :=
  (exists_norm_eq_iInf_of_complete_convex hne hcmp.isComplete hK x).choose_spec.2

theorem nearest_unique (x p : E) (hp : p ∈ K) (h : ‖x - p‖ = ⨅ w : K, ‖x - w‖) :
    (nearest hne hcmp hK x : E) = p := by
  apply dist_le_zero.mp
  simpa only [dist_self] using nearest_dist_le hK (nearest hne hcmp hK x).property hp
    (nearest_minimizes hne hcmp hK x) h

theorem nearest_lipschitz : LipschitzWith 1 (nearest hne hcmp hK) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul]
  exact nearest_dist_le hK (nearest hne hcmp hK x).property (nearest hne hcmp hK y).property
    (nearest_minimizes hne hcmp hK x) (nearest_minimizes hne hcmp hK y)

theorem nearest_eq {x : E} (hx : x ∈ K) : (nearest hne hcmp hK x : E) = x := by
  apply nearest_unique hne hcmp hK x x hx
  exact (norm_eq_iInf_iff_real_inner_le_zero hK hx).mpr fun z _ => by simp

/-- For the smooth field class in `ou:map`, let `X` have its smooth uniformity
and let `ι` be the injection into the real Hilbert space. The projected field
depends uniformly continuously on the input even in the finer uniformity. -/
theorem nearest_lift {X : Type*} [UniformSpace X] [CompactSpace X] [Nonempty X]
    (ι : X → E) (hc : Continuous ι) (hi : Function.Injective ι)
    (hconv : Convex ℝ (range ι)) :
    ∃ P : E → X, UniformContinuous P ∧ (∀ p, P (ι p) = p) ∧
      (∀ x, ‖x - ι (P x)‖ = ⨅ w : range ι, ‖x - w‖) ∧
      (∀ x y, dist (ι (P x)) (ι (P y)) ≤ dist x y) := by
  have hcomp := isCompact_range hc
  let : CompactSpace (range ι) := isCompact_iff_compactSpace.mp hcomp
  let e : X ≃ range ι := Equiv.ofInjective ι hi
  have he : Continuous e := hc.subtype_mk (fun x => mem_range_self x)
  have he' := CompactSpace.uniformContinuous_of_continuous he.continuous_symm_of_equiv_compact_to_t2
  let q := nearest (range_nonempty ι) hcomp hconv
  let P := e.symm ∘ q
  have hP (x : E) : ι (P x) = (q x : E) := congrArg Subtype.val (e.apply_symm_apply (q x))
  have hq := nearest_lipschitz (range_nonempty ι) hcomp hconv
  refine ⟨P, he'.comp hq.uniformContinuous, ?_, ?_, ?_⟩
  · intro p
    exact hi ((hP _).trans (nearest_eq (range_nonempty ι) hcomp hconv (mem_range_self p)))
  · intro x
    rw [hP]
    exact nearest_minimizes (range_nonempty ι) hcomp hconv x
  · intro x y
    rw [hP, hP]
    change dist (q x) (q y) ≤ dist x y
    simpa only [NNReal.coe_one, one_mul] using hq.dist_le_mul x y

end Nearest

section Fields
open MeasureTheory

/-- Positive mass of relatively open subsets of a closed box, including
neighbourhoods of boundary points. Take the product sup norm on ℝ × ℝ. -/
theorem closedBall_openPos {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsOpenPosMeasure]
    (c : F) {r : ℝ} (hr : 0 < r) :
    (μ.comap ((↑) : Metric.closedBall c r → F)).IsOpenPosMeasure where
  open_pos U hU hne := by
    rw [comap_subtypeVal_apply Metric.isClosed_closedBall.measurableSet]
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨x, hx⟩ := hne
    have hcl : (x : F) ∈ closure (Metric.ball c r) := by
      rw [closure_ball c hr.ne']
      exact x.property
    have hmeet := mem_closure_iff.mp hcl V hV hx
    apply ne_of_gt
    refine ((hV.inter Metric.isOpen_ball).measure_pos μ hmeet).trans_le (measure_mono ?_)
    intro y hy
    exact ⟨⟨y, Metric.ball_subset_closedBall hy.2⟩, hy.1, rfl⟩

/-- The `ou:map` specialization to actual L² projection. Here `X` is the
compact space of admissible fields with the smooth topology, and `ι` forgets
the derivatives. Injectivity into continuous functions, without any a.e.
identifications, suffices because every nonempty open set has positive mass. -/
theorem nearest_L2 {B F X : Type*} [TopologicalSpace B] [CompactSpace B]
    [SecondCountableTopology B]
    [MeasurableSpace B] [BorelSpace B] (μ : Measure B) [IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [UniformSpace X] [CompactSpace X] [Nonempty X]
    (ι : X → C(B, F)) (hc : Continuous ι) (hi : Function.Injective ι)
    (hconv : Convex ℝ (range ι)) :
    let J := ContinuousMap.toLp (E := F) 2 μ ℝ
    ∃ P : Lp F 2 μ → X, UniformContinuous P ∧ (∀ p, P (J (ι p)) = p) ∧
      (∀ x, ‖x - J (ι (P x))‖ = ⨅ w : range (J ∘ ι), ‖x - w‖) ∧
      (∀ x y, dist (J (ι (P x))) (J (ι (P y))) ≤ dist x y) := by
  let J := ContinuousMap.toLp (E := F) 2 μ ℝ
  have hj : Function.Injective J := ContinuousMap.toLp_injective (E := F) (p := 2) (𝕜 := ℝ) μ
  have hk : Convex ℝ (range (J ∘ ι)) := by
    rw [range_comp]
    exact hconv.linear_image J.toLinearMap
  exact nearest_lift (J ∘ ι) (J.continuous.comp hc) (hj.comp hi) hk

end Fields
end Gsqg.Projection

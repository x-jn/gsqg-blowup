module

public import Gsqg.StripData

@[expose] public section

/-!
# Passing the strip outputs to the outer self-map

The compactly supported output in (S3) lives on the plane. Here it is
periodized with explicit local charts, transferring every derivative
estimate across the boundary of the period cell. The first strip is already
periodic. Pointwise continuity suffices for the product map because it takes
values in the compact set of complete jets.
-/

noncomputable section
open Set Filter Real
open scoped Topology ContDiff

namespace Gsqg.StripMap

open StripSpace StripSpace.Parameters

section Periodize

def shift (x : Point) : Mode := (Plateau.reduce_to_cell x).choose

theorem shift_mem (x : Point) : x - lattice (shift x) ∈ cell :=
  (Plateau.reduce_to_cell x).choose_spec

/-- Use the central copy. On overlaps both local expressions vanish. -/
def periodize (f : Field) (x : Point) : ℝ := f (x - lattice (shift x))

private theorem cell_norm {x : Point} (hx : x ∈ cell) : ‖x‖ ≤ π := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (abs_le.mpr ⟨hx.1.1,hx.2.1⟩) (abs_le.mpr ⟨hx.1.2,hx.2.2⟩)

private theorem coordinate_gap {k m : ℤ} (h : k ≠ m) :
    2 * π ≤ |2 * π * k - 2 * π * m| := by
  have hg : (1 : ℤ) ≤ |k-m| := by
    have := abs_pos.mpr (sub_ne_zero.mpr h)
    omega
  have hg' : (1 : ℝ) ≤ |(k : ℝ) - m| := by exact_mod_cast hg
  rw [← mul_sub, abs_mul, abs_of_pos Real.two_pi_pos]
  exact le_mul_of_one_le_right Real.two_pi_pos.le hg'

theorem lattice_gap {k m : Mode} (h : k ≠ m) :
    2 * π ≤ ‖lattice k - lattice m‖ := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  by_cases h₁ : k.1 = m.1
  · exact le_max_of_le_right (coordinate_gap (show k.2 ≠ m.2 from fun h₂ => h (Prod.ext h₁ h₂)))
  · exact le_max_of_le_left (coordinate_gap h₁)

variable {r : ℝ} {f : Field} (hr : r < π) (hf : ∀ x, f x ≠ 0 → ‖x‖ ≤ r)

private theorem vanish_other {x : Point} {k m : Mode} (h : k ≠ m)
    (hx : ‖x - lattice k‖ < 2 * π - r) (hf' : ∀ x, f x ≠ 0 → ‖x‖ ≤ r) :
    f (x - lattice m) = 0 := by
  by_contra hn
  have hu : 2 * π ≤ ‖x - lattice m‖ + ‖x - lattice k‖ := by
    have hg := lattice_gap h
    rw [show lattice k - lattice m = (x - lattice m) - (x - lattice k) by abel] at hg
    exact hg.trans (norm_sub_le _ _)
  linarith [hf' _ hn]

include hr hf

theorem periodize_chart {x : Point} {k : Mode} (hx : ‖x - lattice k‖ < 2 * π - r) :
    periodize f x = f (x - lattice k) := by
  by_cases h : k = shift x
  · rw [h]
    rfl
  · have hy := (cell_norm (shift_mem x)).trans_lt (show π < 2 * π - r by linarith)
    rw [periodize, vanish_other h hx hf, vanish_other (Ne.symm h) hy hf]

theorem periodize_local {x : Point} {k : Mode} (hx : x - lattice k ∈ cell) :
    periodize f =ᶠ[𝓝 x] fun z => f (z - lattice k) := by
  have hc : Continuous (fun z => ‖z - lattice k‖) := (continuous_id.sub continuous_const).norm
  have ht := (cell_norm hx).trans_lt (show π < 2 * π - r by linarith)
  exact (hc.continuousAt.eventually (gt_mem_nhds ht)).mono fun _ hz =>
    periodize_chart hr hf hz

theorem periodize_cell {x : Point} (hx : x ∈ cell) : periodize f x = f x := by
  have he : x - lattice 0 = x := by simp [lattice]
  have h := (periodize_local hr hf (show x - lattice 0 ∈ cell by rw [he]; exact hx)).eq_of_nhds
  rwa [he] at h

theorem periodize_periodic : Periodic (periodize f) := by
  intro x k
  have he : x + lattice k - lattice (shift x + k) = x - lattice (shift x) := by
    ext <;> simp [lattice] <;> ring
  have hx : x + lattice k - lattice (shift x + k) ∈ cell := he.symm ▸ shift_mem x
  rw [(periodize_local hr hf hx).eq_of_nhds, he]
  rfl

theorem periodize_even (heven : ∀ x, f (-x) = f x) (x : Point) :
    periodize f (-x) = periodize f x := by
  have h : -x - lattice (-shift x) = -(x - lattice (shift x)) := by
    ext <;> simp [lattice] <;> ring
  have hx : ‖-x - lattice (-shift x)‖ < 2 * π - r := by
    rw [h, norm_neg]
    exact (cell_norm (shift_mem x)).trans_lt (by linarith)
  rw [periodize_chart hr hf hx, h, heven]
  rfl

theorem periodize_smooth (hs : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (periodize f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact (hs.comp (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq
    (periodize_local hr hf (shift_mem x))

theorem periodize_derivatives (k : ℕ) (x : Point) :
    iteratedFDeriv ℝ k (periodize f) x = iteratedFDeriv ℝ k f (x - lattice (shift x)) := by
  rw [((periodize_local hr hf (shift_mem x)).iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds,
    iteratedFDeriv_comp_sub]

end Periodize

section Topology

variable {a : Parameters}

/-- The first amplitude is constant, so only the later ones are needed. -/
def readout (x : a.space) : (ℕ → ℝ) × (ℕ → Field) :=
  (fun n => a.amplitude x (n+1), profile x)

theorem readout_injective : Function.Injective (readout (a := a)) := by
  intro x y he
  have hq : profile x = profile y := congrArg Prod.snd he
  have hcomp (j : ℕ) : component x j = component y j := by
    funext k
    apply ContinuousMap.ext
    intro z
    have h := congrArg (fun f => iteratedFDeriv ℝ k f z) (congrFun hq j)
    rw [a.component_derivatives, a.component_derivatives] at h
    exact h
  apply Subtype.ext
  refine Prod.ext (hcomp 0) ?_
  funext n
  exact Prod.ext (congrFun (congrArg Prod.fst he) n) (hcomp (n+1))

/-- On the compact class there is no loss in checking pointwise convergence,
including at points on the seams, before lifting to the full product of jets. -/
theorem readout_embedding : Topology.IsClosedEmbedding (readout (a := a)) := by
  let : CompactSpace a.space := isCompact_iff_compactSpace.mp a.compact_space
  apply Continuous.isClosedEmbedding _ readout_injective
  exact (continuous_pi fun n => a.continuous_amplitude (n+1)).prodMk
    (continuous_pi fun j => continuous_pi fun z =>
      (continuous_value z).comp (a.continuous_component j))

theorem selfmap_continuous {F : a.space → a.space}
    (ha : ∀ n, Continuous fun x => a.amplitude (F x) (n+1))
    (hq : ∀ n z, Continuous fun x => profile (F x) n z) :
    Continuous F :=
  readout_embedding.isEmbedding.continuous_iff.mpr
    ((continuous_pi ha).prodMk (continuous_pi fun n => continuous_pi (hq n)))

theorem fixed_iff (F : a.space → a.space) (x : a.space) :
    Function.IsFixedPt F x ↔
      (∀ n, a.amplitude x (n+1) = a.amplitude (F x) (n+1)) ∧
      (∀ n, profile x n = profile (F x) n) := by
  constructor
  · intro h
    rw [show F x = x from h]
    exact ⟨fun _ => rfl,fun _ => rfl⟩
  · rintro ⟨ha,hq⟩
    exact readout_injective (Prod.ext (funext ha) (funext hq)).symm

end Topology

section Outputs

/-- At time zero, (i) and (ii) of S₁ supply the shape of the first
profile and its bounds at all orders. No periodization is needed. -/
structure FirstResult (a : Parameters) (f : Field) : Prop where
  smooth : SmoothPeriodic f
  even : ∀ z, f (-z) = f z
  range : ∀ z, f z ∈ Icc (0 : ℝ) 1
  one : ∀ z : Point, |z.2| ≤ 3/4 * a.δ → f z = 1
  zero : ∀ z : Point, z ∈ cell → 5/4 * a.δ ≤ |z.2| → f z = 0
  bounds : ∀ k z, ‖iteratedFDeriv ℝ k f z‖ ≤ a.fixedBound 0 k

/-- The plane data from (S3), before periodization and before applying
the order cutoff. The comparison to W(0) is used separately in `ou:C3`. -/
structure PlaneResult (a : Parameters) (n : ℕ) (f : Field) : Prop where
  smooth : ContDiff ℝ ∞ f
  even : ∀ z, f (-z) = f z
  range : ∀ z, f z ∈ Icc (0 : ℝ) 1
  one : ∀ z : Point, |z.1| ≤ 1/2 * Plateau.horizontal a.α (a.L n) →
    |z.2| ≤ 3/4 * a.width n → f z = 1
  support : ∀ z, f z ≠ 0 → |z.1| ≤ Plateau.horizontal a.α (a.L n) ∧
    |z.2| ≤ 5/4 * a.width n
  fixed : ∀ k z, a.width n ^ k * ‖iteratedFDeriv ℝ k f z‖ ≤ a.fixedBound (n+1) k
  common : ∀ m, a.threshold m ≤ a.L (n+1) → ∀ k ≤ m, ∀ z,
    a.width n ^ k * ‖iteratedFDeriv ℝ k f z‖ ≤ a.commonBound k

def radius (a : Parameters) (n : ℕ) :=
  max (Plateau.horizontal a.α (a.L n)) (5/4 * a.width n)

variable {a : Parameters} {n : ℕ} {f : Field}

theorem FirstResult.mem (h : FirstResult a f) :
    ofSmooth f h.smooth.1 ∈ a.first :=
  ⟨ofSmooth_mem f h.smooth.1 _ h.bounds, h.smooth.2, h.even, h.range, h.one,
    fun z hz => h.zero z hz.1 hz.2⟩

theorem PlaneResult.norm (h : PlaneResult a n f) (z : Point) (hz : f z ≠ 0) :
    ‖z‖ ≤ radius a n := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le_max (h.support z hz).1 (h.support z hz).2

theorem PlaneResult.bound (h : PlaneResult a n f) (ht : a.threshold 0 ≤ a.L (n+1))
    (k : ℕ) (z : Point) : ‖iteratedFDeriv ℝ k f z‖ ≤ a.laterBound n k := by
  have hw : 0 < a.width n := exp_pos _
  rw [laterBound, le_div_iff₀ (pow_pos hw k), mul_comm]
  split
  · next hk =>
      have hcap : a.threshold (a.cap n) ≤ a.L (n+1) :=
        (FlatSum.orderCap_spec (n+2) ht).2
      exact le_min (h.fixed k z) (h.common _ hcap _ hk z)
  · exact h.fixed k z

theorem PlaneResult.mem (h : PlaneResult a n f) (ht : a.threshold 0 ≤ a.L (n+1))
    (hr : radius a n < π) :
    ofSmooth (periodize f) (periodize_smooth hr h.norm h.smooth) ∈ a.later n := by
  refine ⟨ofSmooth_mem _ _ _ ?_, periodize_periodic hr h.norm, periodize_even hr h.norm h.even,
    fun _ => h.range _, ?_, ?_⟩
  · intro k z
    rw [periodize_derivatives hr h.norm]
    exact h.bound ht _ _
  · intro z hz
    have hp := h.one z hz.1 hz.2
    have hnorm := (h.norm z (hp ▸ one_ne_zero)).trans hr.le
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hnorm
    have h₁ := abs_le.mp hnorm.1
    have h₂ := abs_le.mp hnorm.2
    have hcell : z ∈ cell := ⟨⟨h₁.1,h₂.1⟩,⟨h₁.2,h₂.2⟩⟩
    exact (periodize_cell hr h.norm hcell).trans hp
  · intro z hz
    change periodize f z = 0
    rw [periodize_cell hr h.norm hz.1]
    exact by_contra fun hne => hz.2 (h.support z hne)

end Outputs

section Assembly

/-- The formula for the next amplitude uses the terminal stretch of the
preceding frame. The first strip has no such update. -/
def imageAmplitude (a : Parameters) (n : ℕ) (R : ℝ) :=
  Scales.H (a.L 0) (n+1) * (a.width n / R) ^ a.α

structure Ready (a : Parameters) (c C : ℝ) : Prop where
  radius_lt : ∀ n, radius a n < π
  threshold : ∀ n, a.threshold 0 ≤ a.L (n+1)
  amplitude : ∀ n R, exp (c*a.L n) ≤ R → R ≤ exp (C*a.L n) →
    imageAmplitude a n R ∈ a.amps n

/-- All numerical restrictions needed for the map to land in the box hold
at one threshold, without making an assumption on the stretch beyond (M1). -/
theorem scales_ready {α c C : ℝ} (hα : 0 < α) (hα' : α < 1) (hc : 0 < c) (hC : 1 ≤ C) :
    ∀ᶠ b : ℝ in atTop, ∀ (lam : ℝ) (N : ℕ) (threshold : ℕ → ℝ), threshold 0 = 0 →
      ∀ R B, Ready (StripData.baseParameters α (α*c/2) (2*α*C) b lam N threshold R B) c C := by
  obtain ⟨l₀,h₀⟩ := eventually_atTop.mp (Widths.image_amplitude hα hc hC)
  obtain ⟨l₁,h₁⟩ := eventually_atTop.mp
    ((Plateau.horizontal_tendsto hα').eventually (gt_mem_nhds pi_pos))
  obtain ⟨l₂,h₂⟩ := eventually_atTop.mp
    (Plateau.vertical_tendsto.eventually (gt_mem_nhds pi_pos))
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop l₀,
    eventually_ge_atTop l₁, eventually_ge_atTop l₂] with b hb hb₀ hb₁ hb₂
  intro lam N threshold ht R B
  refine ⟨?_, ?_, ?_⟩
  · intro n
    have h := Scales.initial_le_L hb n
    exact max_lt (h₁ _ (hb₁.trans h)) (h₂ _ (hb₂.trans h))
  · intro n
    exact ht.trans_le (Scales.L_pos (zero_lt_one.trans_le hb) (n+1)).le
  · intro n r hr hr'
    exact h₀ _ (hb₀.trans (Scales.initial_le_L hb n)) _ _
      (Scales.one_le_H b (n+1)) (Scales.interface_bounds hb n).2.2.1 hr hr'

/-- Inputs from S₁(i,ii,iv), S(3,5) and the terminal stretch estimates
for the successive frames. These are the coordinates supplied by the
analytic construction in `ou:map`, before periodization and jet lifting. -/
structure Outputs (a : Parameters) (c C : ℝ) where
  first : a.enlarge.space → Field
  later : a.enlarge.space → ℕ → Field
  stretch : a.enlarge.space → ℕ → ℝ
  first_spec : ∀ x, FirstResult a (first x)
  later_spec : ∀ x n, PlaneResult a n (later x n)
  stretch_spec : ∀ x n, stretch x n ∈ Icc (exp (c*a.L n)) (exp (C*a.L n))
  first_cont : ∀ z, Continuous fun x => first x z
  later_cont : ∀ n z, Continuous fun x => later x n z
  stretch_cont : ∀ n, Continuous fun x => stretch x n

namespace Outputs

variable {a : Parameters} {c C : ℝ} (o : Outputs a c C) (h : Ready a c C)

/-- The same physical map as in §6. In particular the new amplitude uses
the computed stretch, while the unprojected fields use the old data. -/
def selfmap (x : a.enlarge.space) : a.enlarge.space :=
  ⟨(ofSmooth (o.first x) (o.first_spec x).smooth.1, fun n =>
    (imageAmplitude a n (o.stretch x n), ofSmooth (periodize (o.later x n))
      (periodize_smooth (h.radius_lt n) (o.later_spec x n).norm (o.later_spec x n).smooth))),
    a.space_subset ⟨(o.first_spec x).mem,fun n _ =>
      ⟨h.amplitude n _ (o.stretch_spec x n).1 (o.stretch_spec x n).2,
        (o.later_spec x n).mem (h.threshold n) (h.radius_lt n)⟩⟩⟩

theorem continuous : Continuous (o.selfmap h) := by
  apply selfmap_continuous
  · intro n
    have hpos (x) := (exp_pos _).trans_le (o.stretch_spec x n).1
    have hw : 0 < a.width n := exp_pos _
    have hd : Continuous (fun x => a.width n / o.stretch x n) :=
      continuous_const.div (o.stretch_cont n) fun x => (hpos x).ne'
    exact continuous_const.mul (hd.rpow_const fun x => Or.inl (div_pos hw (hpos x)).ne')
  · rintro (_|n) z
    · exact o.first_cont z
    · exact o.later_cont n (z - lattice (shift z))

/-- The physical equalities used in the outer induction. In the second
line the equality to the plane output is restricted to the central cell. -/
theorem fixed_data {x : a.enlarge.space} (hx : Function.IsFixedPt (o.selfmap h) x) :
    profile x 0 = o.first x ∧
    (∀ n z, z ∈ cell → profile x (n+1) z = o.later x n z) ∧
    (∀ n, a.amplitude x (n+1) = imageAmplitude a n (o.stretch x n)) := by
  obtain ⟨ha,hq⟩ := (fixed_iff _ _).mp hx
  refine ⟨hq 0, ?_, ha⟩
  intro n z hz
  exact (congrFun (hq (n+1)) z).trans (periodize_cell (h.radius_lt n) (o.later_spec x n).norm hz)

end Outputs

/-- Shared threshold for the analytic and topological data of `ou:map`.
It includes the specific choice of N₁ in §7, and is independent of the
choice of admissible first frequency and all strip outputs. -/
theorem scales_and_data {α c C l : ℝ} (hα : 0 < α) (hα' : α < 1)
    (hc : 0 < c) (hc' : c ≤ 1) (hC : 1 ≤ C) (hl : 0 < l) (u : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ lam, l ≤ lam → lam ≤ u → ∀ (threshold : ℕ → ℝ),
      threshold 0 = 0 → ∀ R B,
        let a := StripData.baseParameters α (α*c/2) (2*α*C) b lam
          (FirstScale.waveCount α b) threshold R B
        StripData.Conclusions a.enlarge ∧ Ready a c C := by
  have hca : 0 < α*c/2 := by positivity
  have hCa : α*c/2 ≤ 2*α*C := by
    nlinarith only [mul_le_mul_of_nonneg_left hc' hα.le,
      mul_le_mul_of_nonneg_left hC hα.le, hα]
  filter_upwards [StripData.chosen_count hα hα' hca hCa hl u,
    scales_ready hα hα' hc hC] with b hd hr
  intro lam hlam hlam' threshold ht R B
  exact ⟨hd lam hlam hlam' threshold R B,
    hr lam (FirstScale.waveCount α b) threshold ht R B⟩

end Assembly

end Gsqg.StripMap

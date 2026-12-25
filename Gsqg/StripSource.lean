module

public import Gsqg.FlowContinuity
public import Gsqg.FlowSmooth
public import Gsqg.OuterContradiction
public import Gsqg.StripData
public import Gsqg.Reflection
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

/-!
# Transported tails and the rough sources of the outer map

All strips use the same flow of the full solution. The fixed rectangular
truncation is carried out in the coordinates of the destination strip.
The first strip uses the central period cell with its restricted measure,
and the later strips use the plane.
-/

noncomputable section
open Set Filter Real MeasureTheory
open scoped Topology

namespace Gsqg.StripSource

open StripSpace StripSpace.Parameters

section Truncation

variable {X : Type*} [TopologicalSpace X] {K : Set Point} (hK : IsCompact K)
  {F : X → Field} (hF : Continuous (Function.uncurry F))
  (μ : Measure Point) [IsLocallyFiniteMeasure μ]

include hK hF

theorem truncated_integrable (x : X) : Integrable (K.indicator (F x)) μ := by
  rw [integrable_indicator_iff hK.measurableSet]
  exact (show Continuous (F x) from hF.comp (continuous_const.prodMk continuous_id)).continuousOn
    |>.integrableOn_compact hK

def truncated (x : X) : Point →₁[μ] ℝ :=
  (truncated_integrable hK hF μ x).toL1 _

theorem truncated_ae (x : X) : truncated hK hF μ x =ᵐ[μ] K.indicator (F x) :=
  (truncated_integrable hK hF μ x).coeFn_toL1

/-- The indicator is fixed in the strip variables. The distance of two
truncations in L¹ is an integral of a continuous integrand over the same
compact rectangle. No boundary continuity of the indicators is assumed. -/
theorem truncated_continuous [FirstCountableTopology X] [LocallyCompactSpace X] :
    Continuous (truncated hK hF μ) := by
  rw [continuous_iff_continuous_dist]
  let D : X × X → Field := fun p z => dist (F p.1 z) (F p.2 z)
  have hc : Continuous (Function.uncurry D) :=
    (hF.comp (continuous_fst.fst.prodMk continuous_snd)).dist
      (hF.comp (continuous_fst.snd.prodMk continuous_snd))
  apply (continuous_parametric_integral_of_continuous (μ := μ) hc hK).congr
  intro p
  rw [L1.dist_eq_integral_dist, ← integral_indicator hK.measurableSet]
  apply integral_congr_ae
  filter_upwards [truncated_ae hK hF μ p.1, truncated_ae hK hF μ p.2] with z h₁ h₂
  rw [h₁,h₂]
  by_cases hz : z ∈ K <;> simp [hz,D]

end Truncation

section Tail

variable {a : Parameters}

def shift (j : ℕ) : ℕ ≃ Ioi j where
  toFun n := ⟨j+1+n, by simp; omega⟩
  invFun n := n.val - (j+1)
  left_inv := fun n => by simp
  right_inv := fun n => Subtype.ext (Nat.add_sub_of_le (Nat.succ_le_of_lt n.property))

/-- The exact index convention of the outer series. -/
theorem tail_series (j : ℕ) (x : a.space) (z : Point) :
    a.series (Ioi j) x z = ∑' n, a.term x (j+1+n) z :=
  ((shift j).tsum_eq fun i => a.term x i z).symm

theorem term_bounds (h : StripData.Conclusions a) (x : a.space) (j : ℕ) (z : Point) :
    a.term x j z ∈ Icc (0 : ℝ) (a.amplitude x j) := by
  have hr := (a.stripBounds x.property).range j z
  exact ⟨mul_nonneg (h.amplitudes x j).le hr.1,
    mul_le_of_le_one_right (h.amplitudes x j).le hr.2⟩

theorem tail_bound (h : StripData.Conclusions a) (x : a.space) (j : ℕ) (z : Point) :
    a.series (Ioi j) x z ∈ Icc (0 : ℝ) (∑' n, a.amplitude x (j+1+n)) := by
  rw [tail_series]
  have hp (n : ℕ) := term_bounds h x (j+1+n) z
  have ha := (h.tails x j).1
  exact ⟨tsum_nonneg fun n => (hp n).1, Summable.tsum_le_tsum (fun n => (hp n).2)
    (ha.of_nonneg_of_le (fun n => (hp n).1) fun n => (hp n).2) ha⟩

theorem tail_continuous (h : StripData.Conclusions a) (j : ℕ) :
    Continuous (fun p : a.space × Point => a.series (Ioi j) p.1 p.2) := by
  have hc := ((continuous_apply 0).comp
    ((h.continuous_jets (Ioi j)).comp continuous_fst)).eval continuous_snd
  exact base.continuous.comp hc

end Tail

/-- Solutions under the contradiction hypothesis in `ou:abs`. Each velocity
is that of the entire datum, including every tail. -/
structure Family (a : Parameters) (T : ℝ) where
  θ : a.space → Path
  u : a.space → Velocity
  solves : ∀ x, Solves a.α (a.series univ x) T (θ x) (u x)

namespace Family

variable {a : Parameters} {T : ℝ} (v : Family a T)

theorem of_survival (hs : ∀ x : a.space, ExistsThrough a.α (a.series univ x) T) :
    Nonempty (Family a T) := by
  unfold ExistsThrough at hs
  choose θ u h using hs
  exact ⟨⟨θ,u,h⟩⟩

def back (p : a.space × Icc 0 T) (z : Point) : Point :=
  Transport.flow (v.solves p.1) p.2 ⟨0,left_mem_Icc.mpr (v.solves p.1).positive.le⟩ z

def strip (j : ℕ) (p : a.space × Icc 0 T) (z : Point) := profile p.1 j (v.back p z)

def tail (j : ℕ) (p : a.space × Icc 0 T) (z : Point) := a.series (Ioi j) p.1 (v.back p z)

def centeredSum (j : ℕ) (p : a.space × Icc 0 T) (z : Point) :=
  ∑ i ∈ Finset.range (j+1), a.amplitude p.1 i * (v.strip i p z - 1)

theorem back_odd (hα : a.α ≤ 1) (p : a.space × Icc 0 T) (z : Point) :
    v.back p (-z) = -v.back p z :=
  Reflection.flow_reflect hα (v.solves p.1) (a.even_series univ p.1) _ _ z

theorem tail_even (hα : a.α ≤ 1) (j : ℕ) (p : a.space × Icc 0 T) (z : Point) :
    v.tail j p (-z) = v.tail j p z := by
  rw [tail, v.back_odd hα, a.even_series]
  rfl

theorem strip_even (hα : a.α ≤ 1) (j : ℕ) (p : a.space × Icc 0 T) (z : Point) :
    v.strip j p (-z) = v.strip j p z := by
  rw [strip, v.back_odd hα, (a.stripBounds p.1.property).even]
  rfl

theorem tail_periodic (j : ℕ) (p : a.space × Icc 0 T) : Periodic (v.tail j p) := by
  intro z k
  unfold tail back
  rw [Transport.flow_lattice, a.periodic_series]

theorem tail_range (h : StripData.Conclusions a) (j : ℕ) (p : a.space × Icc 0 T)
    (z : Point) : v.tail j p z ∈ Icc (0 : ℝ) (2 * exp (-a.c * a.L j)) := by
  have hr := tail_bound h p.1 j (v.back p z)
  exact ⟨hr.1, hr.2.trans (h.tails p.1 j).2.1⟩

theorem tail_eq (j : ℕ) (p : a.space × Icc 0 T) (z : Point) :
    v.tail j p z = ∑' n, a.amplitude p.1 (j+1+n) * v.strip (j+1+n) p z :=
  tail_series j p.1 (v.back p z)

/-- Equality of the physical solution and the sum of the transported
strips. This is an infinite identity, with no fixed-point assumption. -/
theorem physical_series (p : a.space × Icc 0 T) (z : Point) :
    v.θ p.1 p.2 z = ∑' n, a.amplitude p.1 n * v.strip n p z := by
  let t₀ : Icc 0 T := ⟨0,left_mem_Icc.mpr (v.solves p.1).positive.le⟩
  have ht : v.θ p.1 0 (v.back p z) = v.θ p.1 p.2 z :=
    Transport.flow_transport (v.solves p.1) p.2 t₀ z
  rw [(v.solves p.1).initial, StripData.series_univ] at ht
  exact ht.symm

theorem split (h : StripData.Conclusions a) (j : ℕ) (p : a.space × Icc 0 T) (z : Point) :
    v.θ p.1 p.2 z =
      (∑ i ∈ Finset.range (j+1), a.amplitude p.1 i * v.strip i p z) + v.tail j p z := by
  have ha : Summable (a.amplitude p.1) := by
    rw [← summable_nat_add_iff 1]
    simpa only [Nat.zero_add, Nat.add_comm 1] using (h.tails p.1 0).1
  have hp (n : ℕ) := term_bounds h p.1 n (v.back p z)
  have hs : Summable (fun n => a.amplitude p.1 n * v.strip n p z) :=
    ha.of_nonneg_of_le (fun n => (hp n).1) fun n => (hp n).2
  rw [v.physical_series, ← hs.sum_add_tsum_nat_add (j+1), v.tail_eq]
  exact congrArg (_ + ·) (tsum_congr fun n => by rw [Nat.add_comm n])

theorem centered_split (h : StripData.Conclusions a) (j : ℕ) (p : a.space × Icc 0 T) (z : Point) :
    v.θ p.1 p.2 z = v.centeredSum j p z + v.tail j p z +
      ∑ i ∈ Finset.range (j+1), a.amplitude p.1 i := by
  simp only [v.split h j, centeredSum, mul_sub, mul_one, Finset.sum_sub_distrib]
  ring

theorem continuous_tail (h : StripData.Conclusions a)
    (hc : Continuous (Function.uncurry v.back)) (j : ℕ) :
    Continuous (Function.uncurry (v.tail j)) := by
  let P : (a.space × Icc 0 T) × Point → a.space × Point :=
    fun p => (p.1.1, Function.uncurry v.back p)
  have hp : Continuous P := continuous_fst.fst.prodMk hc
  change Continuous ((fun p : a.space × Point => a.series (Ioi j) p.1 p.2) ∘ P)
  exact (tail_continuous h j).comp hp

end Family

section Regions

def firstRegion (γ δ : ℝ) := cell ∩ {z : Point | |z.2| ≤ 2*γ*δ}

def region (γ R : ℝ) := {z : Point | |z.1| ≤ 2*R ∧ |z.2| ≤ 2*γ}

theorem first_compact (γ δ : ℝ) : IsCompact (firstRegion γ δ) :=
  (show IsCompact cell from isCompact_Icc).inter_right
    (isClosed_le continuous_snd.abs continuous_const)

theorem region_compact (γ R : ℝ) : IsCompact (region γ R) := by
  have he : region γ R = Icc (-(2*R),-(2*γ)) (2*R,2*γ) := by
    ext z
    simp [region, abs_le, Prod.le_def, and_assoc, and_left_comm, and_comm]
  rw [he]
  exact isCompact_Icc

theorem first_symm (γ δ : ℝ) (z : Point) : -z ∈ firstRegion γ δ ↔ z ∈ firstRegion γ δ := by
  have he : -z ∈ cell ↔ z ∈ cell :=
    show z ∈ Neg.neg ⁻¹' cell ↔ z ∈ cell by rw [Reflection.cell_reflected]
  simp [firstRegion, he]

theorem region_symm (γ R : ℝ) (z : Point) : -z ∈ region γ R ↔ z ∈ region γ R := by
  simp [region]

end Regions

/-- Pointwise conditions on the representative, and continuity of both
parameter and time in the actual L¹ space. -/
structure Admissible {a : Parameters} {T : ℝ} (μ : Measure Point) (K : Set Point)
    (b : ℝ) (F : a.space × Icc 0 T → Field) : Prop where
  continuous : ∃ q : C(a.space, C(Icc 0 T,Point →₁[μ] ℝ)),
    ∀ x t, q x t =ᵐ[μ] F (x,t)
  even : ∀ p z, F p (-z) = F p z
  outside : ∀ p z, z ∉ K → F p z = 0
  bound : ∀ p z, |F p z| ≤ b

theorem admissible_indicator {a : Parameters} {T b : ℝ} {K : Set Point}
    (μ : Measure Point) [IsLocallyFiniteMeasure μ]
    (hK : IsCompact K) (hK' : ∀ z, -z ∈ K ↔ z ∈ K)
    (F : a.space × Icc 0 T → Field) (hc : Continuous (Function.uncurry F))
    (he : ∀ p z, F p (-z) = F p z) (hb : 0 ≤ b) (hF : ∀ p z, |F p z| ≤ b) :
    Admissible μ K b (fun p => K.indicator (F p)) := by
  let : CompactSpace a.space := isCompact_iff_compactSpace.mp a.compact_space
  have : FirstCountableTopology a.space := by
    let : TopologicalSpace.MetrizableSpace a.space := a.metrizable
    infer_instance
  let q : C(a.space × Icc 0 T, Point →₁[μ] ℝ) := ⟨_,truncated_continuous hK hc μ⟩
  refine ⟨⟨q.curry,fun x t => truncated_ae hK hc μ (x,t)⟩,?_,
    fun _ _ hz => indicator_of_notMem hz _, ?_⟩
  · intro p z
    by_cases hz : z ∈ K <;> simp [hK',hz,he]
  · intro p z
    by_cases hz : z ∈ K
    · simpa [hz] using hF p z
    · simp [hz,hb]

/-- Two H4 amplitude tests, with c₁ = cₐ/2. -/
structure Small (a : Parameters) (C : ℝ) : Prop where
  first : 2 * exp (-a.c * a.L 0) ≤ exp (-(a.c/2) * a.L 0)
  later : ∀ n δ, exp (-2*C*a.L n) ≤ δ →
    δ ^ (-a.α) * (2 * exp (-a.c * a.L (n+1))) ≤ exp (-(a.c/2) * a.L (n+1))

theorem small_scales {α c : ℝ} (hα : 0 < α) (hc : 0 < c) (C : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ d lam N threshold R B,
      Small (StripData.baseParameters α c d b lam N threshold R B).enlarge C := by
  obtain ⟨l₀,h₀⟩ := eventually_atTop.mp (Widths.later_source hα hc C)
  filter_upwards [eventually_ge_atTop l₀, eventually_ge_atTop 1,
    eventually_ge_atTop (log 2 / (c/2))] with b hb₀ hb hb'
  intro d lam N threshold R B
  constructor
  · change 2 * exp (-c*b) ≤ exp (-(c/2)*b)
    have hb'' := (div_le_iff₀ (half_pos hc)).mp hb'
    rw [← Real.log_le_log_iff (by positivity) (exp_pos _), Real.log_mul (by norm_num) (exp_pos _).ne',
      Real.log_exp, Real.log_exp]
    linarith
  · intro n δ hδ
    exact h₀ _ (hb₀.trans (Scales.initial_le_L hb n)) δ _ hδ le_rfl

namespace Family

variable {a : Parameters} {T C : ℝ} (v : Family a T)

/-- First-band truncation on the central period cell, in physical units. -/
def firstSource (γ : ℝ) (p : a.space × Icc 0 T) : Field :=
  (firstRegion γ a.δ).indicator (v.tail 0 p)

theorem first_admissible (hα : a.α ≤ 1) (h : StripData.Conclusions a)
    (hc : Continuous (Function.uncurry v.back)) (hs : Small a C) (γ : ℝ) :
    Admissible (volume.restrict cell) (firstRegion γ a.δ)
      (exp (-(a.c/2) * a.L 0)) (v.firstSource γ) := by
  apply admissible_indicator _ (first_compact _ _) (first_symm _ _)
    (v.tail 0) (v.continuous_tail h hc _) (v.tail_even hα _) (exp_pos _).le
  intro p z
  have hb := v.tail_range h 0 p z
  rw [abs_of_nonneg hb.1]
  exact hb.2.trans hs.first

/-- Only continuity and linearity of O are needed for (H4). -/
structure Frame (a : Parameters) (T C : ℝ) (n : ℕ) where
  δ : a.space × Icc 0 T → ℝ
  O : a.space × Icc 0 T → Point →L[ℝ] Point
  lower : ∀ p, exp (-2*C*a.L n) ≤ δ p
  width_cont : Continuous δ
  matrix_cont : Continuous O

variable {n : ℕ} (m : Frame a T C n)

/-- From the two comparisons of (M1) and the exponential terminal bound,
the prescribed width has the lower bound required for the source. -/
def Frame.ofStretch (hC : 1 ≤ C) (hl : 4 ≤ a.L n)
    (g : a.space × Icc 0 T → ℝ) (O : a.space × Icc 0 T → Point →L[ℝ] Point)
    (R : a.space → ℝ) (hg : Continuous g) (hO : Continuous O)
    (hg₀ : ∀ p, 1/2 ≤ g p) (hgR : ∀ p, g p ≤ 2 * R p.1)
    (hR : ∀ x, R x ≤ exp (C*a.L n)) : Frame a T C n where
  δ p := a.width n / g p
  O := O
  lower p := (Widths.width_bounds hC hl (hg₀ p) (hgR p) (hR p.1)).1
  width_cont := continuous_const.div hg fun p =>
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (hg₀ p)).ne'
  matrix_cont := hO

theorem Frame.pos (p : a.space × Icc 0 T) : 0 < m.δ p :=
  (exp_pos _).trans_le (m.lower p)

def rescaled (p : a.space × Icc 0 T) (z : Point) :=
  m.δ p ^ (-a.α) * v.tail (n+1) p (m.δ p • m.O p z)

def source (γ : ℝ) (p : a.space × Icc 0 T) : Field :=
  (region γ (Widths.Rb a.α (a.L n))).indicator (v.rescaled m p)

theorem continuous_rescaled (h : StripData.Conclusions a)
    (hc : Continuous (Function.uncurry v.back)) :
    Continuous (Function.uncurry (v.rescaled m)) := by
  let P : (a.space × Icc 0 T) × Point → (a.space × Icc 0 T) × Point :=
    fun p => (p.1,m.δ p.1 • m.O p.1 p.2)
  have hp : Continuous P :=
    continuous_fst.prodMk ((m.width_cont.comp continuous_fst).smul
      ((m.matrix_cont.comp continuous_fst).clm_apply continuous_snd))
  have hd : Continuous fun p => m.δ p ^ (-a.α) :=
    m.width_cont.rpow_const fun p => Or.inl (m.pos p).ne'
  have ht := (v.continuous_tail h hc (n+1)).comp hp
  change Continuous (fun p => m.δ p.1 ^ (-a.α) * (Function.uncurry (v.tail (n+1)) ∘ P) p)
  exact (hd.comp continuous_fst).mul ht

theorem rescaled_even (hα : a.α ≤ 1) (p : a.space × Icc 0 T) (z : Point) :
    v.rescaled m p (-z) = v.rescaled m p z := by
  rw [rescaled, map_neg, smul_neg, v.tail_even hα]
  rfl

theorem rescaled_bound (h : StripData.Conclusions a) (hs : Small a C)
    (p : a.space × Icc 0 T) (z : Point) :
    |v.rescaled m p z| ≤ exp (-(a.c/2) * a.L (n+1)) := by
  have hb := v.tail_range h (n+1) p (m.δ p • m.O p z)
  have hδ := (Real.rpow_pos_of_pos (m.pos p) (-a.α)).le
  rw [rescaled, abs_of_nonneg (mul_nonneg hδ hb.1)]
  exact (mul_le_mul_of_nonneg_left hb.2 hδ).trans (hs.later n _ (m.lower p))

/-- The rough source satisfies all of (H4), including continuity into
C([0,T],L¹) as the datum varies. -/
theorem source_admissible (hα : a.α ≤ 1) (h : StripData.Conclusions a)
    (hc : Continuous (Function.uncurry v.back)) (hs : Small a C) (γ : ℝ) :
    Admissible volume (region γ (Widths.Rb a.α (a.L n)))
      (exp (-(a.c/2) * a.L (n+1))) (v.source m γ) :=
  admissible_indicator _ (region_compact _ _) (region_symm _ _)
    (v.rescaled m) (v.continuous_rescaled m h hc) (v.rescaled_even m hα)
    (exp_pos _).le (v.rescaled_bound m h hs)

end Family

namespace Family

variable {a : Parameters} {T C : ℝ} (v : Family a T)

theorem initial_continuous (h : StripData.Conclusions a) :
    Continuous (fun p : a.space × Point => a.series univ p.1 p.2) := by
  have hc := ((continuous_apply 0).comp
    ((h.continuous_jets univ).comp continuous_fst)).eval continuous_snd
  exact base.continuous.comp hc

theorem continuous_back (hα : 0 < a.α) (h1 : a.α < 1) (h : StripData.Conclusions a) :
    Continuous (Function.uncurry v.back) :=
  FlowContinuity.inverse_of_initial hα h1 v.solves (initial_continuous h)

theorem continuous_strip (hα : 0 < a.α) (h1 : a.α < 1) (h : StripData.Conclusions a) (j : ℕ) :
    Continuous (Function.uncurry (v.strip j)) := by
  have hc : Continuous (fun p : a.space × Point => profile p.1 j p.2) :=
    base.continuous.comp (((continuous_apply 0).comp
      ((a.continuous_component j).comp continuous_fst)).eval continuous_snd)
  exact FlowContinuity.passive_continuous hα h1 v.solves (initial_continuous h)
    (q := fun x => profile x j) hc

theorem continuous_centeredSum (hα : 0 < a.α) (h1 : a.α < 1)
    (h : StripData.Conclusions a) (j : ℕ) :
    Continuous (Function.uncurry (v.centeredSum j)) := by
  unfold centeredSum Function.uncurry
  refine continuous_finsetSum _ fun i _ => ?_
  exact ((a.continuous_amplitude i).comp continuous_fst.fst).mul
    ((v.continuous_strip hα h1 h i).sub continuous_const)

/-- The first source and every later source, with the actual flows. There is
no hypothesis on the parameter dependence of the chosen family of solutions. -/
theorem sources (hα : 0 < a.α) (h1 : a.α < 1) (h : StripData.Conclusions a)
    (hs : Small a C) (γ : ℝ) :
    Admissible (volume.restrict cell) (firstRegion γ a.δ)
      (exp (-(a.c/2) * a.L 0)) (v.firstSource γ) ∧
    ∀ n (m : Frame a T C n), Admissible volume (region γ (Widths.Rb a.α (a.L n)))
      (exp (-(a.c/2) * a.L (n+1))) (v.source m γ) :=
  ⟨v.first_admissible h1.le h (v.continuous_back hα h1 h) hs γ,
    fun _ m => v.source_admissible m h1.le h (v.continuous_back hα h1 h) hs γ⟩

/-- The classical passive solution agrees pointwise with the chosen
pullback for every time, including both endpoints. -/
theorem passive (x : a.space) {f : Field} (hf : SmoothPeriodic f) :
    ∃ q : Path, UniformDecay.Regular T q ∧ q 0 = f ∧
      (∀ r ∈ Icc 0 T, ∀ z, HasDerivWithinAt (fun t => q t z)
        (-(fderiv ℝ (q r) z (v.u x r z))) (Icc 0 T) r) ∧
      ∀ t : Icc 0 T, q t = f ∘ v.back (x,t) := by
  have hu := v.solves x
  have hfr : FrozenTransport.Frozen T (v.u x) :=
    ⟨hu.positive,hu.velocitySmooth,hu.velocityPeriodic⟩
  obtain ⟨q,hq,hq₀,hq'⟩ := FrozenTransport.passive hfr hf
    (FlowSmooth.smooth_backwards hu.positive)
  refine ⟨q,hq,hq₀,hq',?_⟩
  intro t
  have ht := Transport.passive_pullback hu ⟨0,left_mem_Icc.mpr hu.positive.le⟩ t hq.smooth hq'
  change q t = q 0 ∘ v.back (x,t) at ht
  rw [hq₀] at ht
  exact ht

/-- Apply the previous construction simultaneously to all actual strips.
The terminal quantity is exactly the centered sum used in the induction. -/
theorem passives (x : a.space) :
    ∃ q : ℕ → Path, Outer.Passives a x T (v.u x) q ∧
      (∀ j (t : Icc 0 T), q j t = v.strip j (x,t)) ∧
      ∀ n, Outer.terminal a x T q (Finset.range (n+1)) =
        v.centeredSum n (x,Outer.endpoint (v.solves x)) := by
  choose q hq hq₀ hq' he using fun j => v.passive x ((a.stripBounds x.property).regular j)
  refine ⟨q, ⟨hq₀,fun j => (hq j).smooth,fun j => (hq j).periodic,hq'⟩, he, ?_⟩
  intro n
  funext z
  apply Finset.sum_congr rfl
  intro j _
  have heq : q j T z = v.strip j (x,Outer.endpoint (v.solves x)) z :=
    congrFun (he j (Outer.endpoint (v.solves x))) z
  rw [heq]

/-- The infinite tail itself solves the same classical transport equation. -/
theorem tail_passive (h : StripData.Conclusions a) (x : a.space) (j : ℕ) :
    ∃ q : Path, UniformDecay.Regular T q ∧ q 0 = a.series (Ioi j) x ∧
      (∀ r ∈ Icc 0 T, ∀ z, HasDerivWithinAt (fun t => q t z)
        (-(fderiv ℝ (q r) z (v.u x r z))) (Icc 0 T) r) ∧
      ∀ t : Icc 0 T, q t = v.tail j (x,t) :=
  v.passive x (h.smooth (Ioi j) x)

end Family

end Gsqg.StripSource

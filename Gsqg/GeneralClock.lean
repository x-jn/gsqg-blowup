module

public import Gsqg.GeneralInputs
public import Gsqg.ComparisonGeneral
public import Gsqg.ClockCoefficients

@[expose] public section

/-!
# Physical clocks on the independent strip data space

Lemma 5.2 and Step 1 of the continuity argument in Proposition 5.1.
The physical joining time is selected by its unique crossing in (H2).
All extended inverse clocks use that same crossing. No compactness of
the set of data, nor an origin in the outer induction, is required.
-/

noncomputable section
open Set Real Filter
open scoped Topology NNReal

namespace Gsqg.GeneralClock

set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 550000

open MovingFrame (Mat Frame)
open TimeChange (freq speed transverse longitudinal clock physical span)
open StripTimes (nextScale q exponent)
open FrameExistence (Fundamental)
open ComparisonGeneral (Join peakConstant)
open ClockCoefficients (Input Converges physicalScale lateSpectrum both_intervals)

variable {α c C τ c₀ lo hi l f : ℝ}

section Physical

variable {T P : ℝ} {M : ℝ → Mat} {F : Frame T M} {b : ℝ → ℝ}

/-- Normalizing the first column of any fundamental solution gives
exactly the frame and the (H2) interval used by the input. In particular
the selection of extensions outside the time slab has no effect. -/
theorem normalize {Y : ℝ → Mat} (hT : 0 ≤ T) (hc : ContinuousOn M (Icc 0 T))
    (h : TimeChange.Data T P c C τ l (nextScale l) (q l) F b)
    (hY : Fundamental T M Y) :
    TimeChange.Data T P c C τ l (nextScale l) (q l) (hY.frame F.trace) b := by
  have hg (t) (ht : t ∈ Icc 0 T) : F.g t = (hY.frame F.trace).g t :=
    (FrameExistence.frame_eq hc hY F ht).1
  have he (t) (ht : t ∈ Icc (T-τ*l^40/P) T) : F.e t = (hY.frame F.trace).e t :=
    (FrameExistence.frame_eq hc hY F
      (Icc_subset_Icc (sub_nonneg.mpr h.window) le_rfl ht)).2
  refine ⟨h.scale,h.height,h.time,h.window,?_,?_,?_⟩
  · rw [← hg _ (right_mem_Icc.mpr hT)]
    exact h.size
  · intro u hu t ht
    rw [← hg _ hu,← hg _ ⟨hu.1.trans ht.1,ht.2⟩]
    exact h.growth _ hu _ ht
  · refine ⟨?_,?_,?_,h.h2.lip,h.h2.derivative⟩
    · intro t ht
      unfold longitudinal
      rw [← he _ ht]
      exact h.h2.strain _ ht
    · intro t ht
      unfold transverse
      rw [← he _ ht]
      exact h.h2.shear _ ht
    · intro t ht
      unfold transverse
      rw [← he _ ht]
      exact h.h2.error _ ht


/-- Lemma 5.2 for the normalized matrix and the original representation
of its first column. The two frames and their clock speeds agree pointwise. -/
def MatrixEstimates (α c C τ c₀ lo hi l f T P : ℝ) {M : ℝ → Mat}
    (F : Frame T M) (b : ℝ → ℝ) : Prop :=
  let S := FirstScale.duration c₀ f (nextScale l)
  TimeChange.Estimates T P α c C τ l (q l) S lo hi f F b ∧
  ∃ Y, ∃ hY : Fundamental T M Y,
    (∀ Z, Fundamental T M Z → EqOn Z Y (Icc 0 T)) ∧
    (∀ t ∈ Icc 0 T, (Y t).det = 1) ∧
    (∀ t ∈ Icc 0 T, F.g t = (hY.frame F.trace).g t ∧ F.e t = (hY.frame F.trace).e t) ∧
    EqOn (speed α (q l * P) T F.g) (speed α (q l * P) T (hY.frame F.trace).g) (Icc 0 T) ∧
    TimeChange.Estimates T P α c C τ l (q l) S lo hi f (hY.frame F.trace) b

theorem matrix (ha : 0 < α) (h1 : α < 1) (hc : 0 < c) (hC : 1 ≤ C)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hτ : 0 < τ) (hc₀ : 0 < c₀) :
    ∀ᶠ l : ℝ in atTop, ∀ f ∈ Icc lo hi, ∀ (T P : ℝ) {M : ℝ → Mat}
      (F : Frame T M) (b : ℝ → ℝ), 0 ≤ T → ContinuousOn M (Icc 0 T) →
      TimeChange.Data T P c C τ l (nextScale l) (q l) F b →
      MatrixEstimates α c C τ c₀ lo hi l f T P F b := by
  filter_upwards [TimeChange.st_t ha h1 hc hC hlo hlh hτ hc₀,
    TimeChange.st_t_matrix ha h1 hc hC hlo hlh hτ hc₀] with l h h'
  intro f hf T P M F b hT hM hD
  obtain ⟨Y,hY,hu,hd,he⟩ := h' f hf T P M hT hM F.trace
  have hF := fun t (ht : t ∈ Icc 0 T) => FrameExistence.frame_eq hM hY F ht
  refine ⟨h f hf T P F b hD,Y,hY,hu,hd,hF,?_,he b (normalize hT hM hD hY)⟩
  intro t ht
  unfold speed
  rw [(hF _ ht).1,(hF _ (right_mem_Icc.mpr hT)).1]
  rfl

end Physical


open GeneralInputs (Params Valid)
open ClockContinuity (vel lam oldTime pull ratio)

abbrev rate {s : Params} (x : GeneralInputs.Datum s) := speed s.α s.H s.T x.frame.g

structure Clock (s : Params) (lo hi f : ℝ) where
  valid : Valid s
  positive : 0 < lo
  frequency : f ∈ Icc lo hi
  joining : GeneralInputs.Datum s → ℝ
  normalized : ∀ x : GeneralInputs.Datum s, MatrixEstimates s.α s.c s.C s.τ s.c₀ lo hi s.l f s.T s.Hp
    x.frame x.b₀
  interval : ∀ x, joining x ∈ Ioo (s.T-s.τ*s.l^40/s.Hp) s.T
  unique : ∀ (x : GeneralInputs.Datum s) (u : ℝ), u ∈ Icc (s.T-s.τ*s.l^40/s.Hp) s.T →
    freq f s.T x.frame.g u = s.Q ^ exponent s.α → u = joining x
  join : ∀ x : GeneralInputs.Datum s, Join x.frame s.Hp s.α s.C s.l (FirstScale.duration s.c₀ f s.L)
    f (joining x) x.b₀ (peakConstant s.C lo hi)
  coefficients : ClockContinuity.Coefficients s.α s.H f s.Q
    (fun x : GeneralInputs.Datum s => x.frame) (fun x => x.b₀) joining
  lower : ∀ x : GeneralInputs.Datum s, ∀ r ∈ Icc 0 s.T,
    s.H * (1 / (s.l * exp (s.C*s.l))) ^ s.α ≤ speed s.α s.H s.T x.frame.g r

variable {s : Params}

namespace Clock

variable (b : Clock s lo hi f)
include b

theorem estimates (x : GeneralInputs.Datum s) :
    TimeChange.Estimates s.T s.Hp s.α s.c s.C s.τ s.l s.Q
      (FirstScale.duration s.c₀ f s.L) lo hi f x.frame x.b₀ :=
  (b.normalized x).1

theorem pos : 0 < f := b.positive.trans_le b.frequency.1

theorem continuous : Continuous b.joining := b.coefficients.change.start

theorem mem (x) : b.joining x ∈ Icc 0 s.T :=
  ⟨(b.join x).start.le,(b.join x).stop.le⟩

/-- The selection is independent of the interval used to bound f. -/
theorem eq_joining {lo' hi' : ℝ} (b' : Clock s lo' hi' f) : b.joining = b'.joining :=
  funext fun x => b'.unique x _ (Ioo_subset_Icc_self (b.interval x)) (b.join x).boundary

theorem estimatesAt (x : GeneralInputs.Datum s) :
    2 * (s.c*s.Hp/s.l^39) * (s.T-b.joining x) ≤ log (s.Q ^ exponent s.α / f) ∧
    s.T-b.joining x ≤ √s.Q/s.Hp ∧
    (∫ t in (0:ℝ)..b.joining x, rate x t) ≤ s.Q ^ (-1000:ℝ) := by
  obtain ⟨a,ha,he,_,hd,hw,hi',_⟩ := (b.estimates x).joining
  rw [← b.unique x a (Ioo_subset_Icc_self ha) he]
  exact ⟨hd,hw,hi'⟩

theorem restricted (x : GeneralInputs.Datum s) :
    TimeChange.H2 (b.joining x) s.T s.c s.C s.Hp s.l
      (longitudinal x.frame) x.b₀ (transverse x.frame) :=
  x.data.h2.restrict (b.interval x).1.le

theorem positive_rate (x : GeneralInputs.Datum s) (t : ℝ) (ht : t ∈ Icc 0 s.T) :
    0 < rate x t :=
  TimeChange.speed_pos s.α (mul_pos (StripTimes.q_pos _) (zero_lt_one.trans_le b.valid.scale))
    (x.frame.positive s.T (right_mem_Icc.mpr b.valid.time.le)) (x.frame.positive _ ht)

theorem physical_change (x : GeneralInputs.Datum s) : TimeChange.Change 0 s.T (rate x) :=
  TimeChange.change (left_mem_Icc.mpr b.valid.time.le)
    (ComparisonGeneral.speed_cont x.frame s.α s.H b.valid.time.le) (b.positive_rate x)

/-- Uniform convergence of the physical coefficients and of the two
inverse-time ratios, including the moving part of the constant extension. -/
theorem limits {ι : Type*} {p : Filter ι} {w : ι → GeneralInputs.Datum s} {x : GeneralInputs.Datum s}
    (hx : Tendsto w p (𝓝 x)) :
    ClockContinuity.Limits s.α s.H f s.Q (fun x : GeneralInputs.Datum s => x.frame)
      (fun x => x.b₀) b.joining w x p :=
  b.coefficients.limits b.pos b.mem hx

/-- Transfer to the two integrals of Step 1. The uniform norm over time
and the vertical variable is taken before integrating over frequency. -/
theorem spectra {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]
    {Ξ U V : ℝ} (D : Input (GeneralInputs.Datum s) s.I Y s.α Ξ U V)
    {ι : Type*} {p : Filter ι} [p.IsCountablyGenerated] {w : ι → GeneralInputs.Datum s}
    {x : GeneralInputs.Datum s} (hx : Tendsto w p (𝓝 x)) :
    Converges (D.spectrum (physicalScale b.coefficients.physical b.estimates)
      b.valid.alpha b.valid.upper) w p x ∧
    Converges (lateSpectrum D b.valid.alpha b.valid.upper b.coefficients b.pos
      (fun y => (b.join y).start.le) (fun y => (b.join y).boundary)
      (fun y => (b.join y).late)) w p x :=
  both_intervals D b.valid.alpha b.valid.upper b.coefficients b.pos
    (fun y => (b.join y).start.le) (fun y => (b.join y).boundary)
    (fun y => (b.join y).late) b.estimates hx

/-- Uniform convergence of normalized axes before the time change.
The choice of a representative outside the physical interval is immaterial. -/
theorem axes {ι : Type*} {p : Filter ι} {w : ι → GeneralInputs.Datum s} {x : GeneralInputs.Datum s}
    (hx : Tendsto w p (𝓝 x)) :
    TendstoUniformlyOn (fun i => (w i).frame.e) x.frame.e p s.I := by
  let e : C(GeneralInputs.Datum s × s.I, Point) := ⟨_,b.coefficients.physical.frame.e⟩
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  exact ContinuousMap.tendsto_iff_tendstoUniformly.mp ((e.curry.continuous.tendsto x).comp hx)

theorem range (x : GeneralInputs.Datum s) (u : ℝ) (hu : u ≤ 0) :
    let t := oldTime s.α s.H (fun y : GeneralInputs.Datum s => y.frame) b.joining x u
    freq f s.T x.frame.g t ∈ Icc f (s.Q ^ exponent s.α) ∧
      (rate x t)⁻¹ ∈ Icc 0 (s.Q ^ exponent s.α) :=
  ClockCoefficients.frequency_range (b.join x).late (b.join x).boundary hu

/-- No extension is used at an active physical time. -/
theorem inverse_eq (x : GeneralInputs.Datum s) (u : ℝ) (hu : u ∈ span (b.joining x) s.T (rate x)) :
    oldTime s.α s.H (fun y : GeneralInputs.Datum s => y.frame) b.joining x u =
      physical (b.joining x) s.T (rate x) u := by
  have h : ClockContinuity.first s.T (vel s.α s.H (fun y : GeneralInputs.Datum s => y.frame))
      b.joining x ≤ u := hu.1
  change physical (b.joining x) s.T (rate x)
    (max u (ClockContinuity.first s.T (vel s.α s.H (fun y : GeneralInputs.Datum s => y.frame))
      b.joining x)) = _
  rw [max_eq_left h]

theorem oldTime_mem (x : GeneralInputs.Datum s) (u : ℝ) (hu : u ≤ 0) :
    oldTime s.α s.H (fun y : GeneralInputs.Datum s => y.frame) b.joining x u ∈
      Icc (b.joining x) s.T :=
  b.coefficients.change.range x u hu

theorem matching (x : GeneralInputs.Datum s) (t : ℝ) (ht : t ∈ Icc (b.joining x) s.T) :
    oldTime s.α s.H (fun y : GeneralInputs.Datum s => y.frame) b.joining x (clock s.T (rate x) t) = t := by
  have h : TimeChange.Change (b.joining x) s.T (rate x) := (b.join x).late.rescale
  have hm : clock s.T (rate x) t ∈ span (b.joining x) s.T (rate x) := by
    rw [← h.onto]
    exact mem_image_of_mem _ ht
  rw [b.inverse_eq x _ hm]
  exact h.left ht

end Clock

/-- The same threshold works simultaneously for every valid duration,
parent height, frequency and all four input paths. -/
theorem uniform (ha : 0 < α) (h1 : α < 1) (hc : 0 < c) (hC : 1 ≤ C)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hτ : 0 < τ) (hc₀ : 0 < c₀) :
    ∀ᶠ l : ℝ in atTop, ∀ {s : Params}, Valid s → s.α = α → s.c = c →
      s.C = C → s.τ = τ → s.c₀ = c₀ → s.l = l →
      ∀ f ∈ Icc lo hi, Nonempty (Clock s lo hi f) := by
  filter_upwards [matrix ha h1 hc hC hlo hlh hτ hc₀,
    StripTimes.power_absorbed (4*C) 0 zero_lt_one] with l hm hq
  intro s hs ea ec eC et ec₀ el f hf
  subst α c C τ c₀ l
  have hQ : 4*s.C ≤ s.Q := by simpa using hq
  have he := fun x : GeneralInputs.Datum s => hm f hf s.T s.Hp x.frame x.b₀ hs.time.le x.continuous x.data
  obtain ⟨j,hj,hcoeff⟩ := ClockContinuity.of_estimates hs.start hs.time.le
    (GeneralInputs.continuous_M s) (GeneralInputs.continuous_b₀ s) (fun x => (he x).1)
  have hjoin (x : GeneralInputs.Datum s) : Join x.frame s.Hp s.α s.C s.l
      (FirstScale.duration s.c₀ f s.L) f (j x) x.b₀ (peakConstant s.C lo hi) := by
    obtain ⟨a,ha',h,_⟩ := ComparisonGeneral.join hs.alpha hQ x.continuous x.box x.data (he x).1
    rw [← (hj x).2.2.1 a (Ioo_subset_Icc_self ha') h.boundary]
    exact h
  exact ⟨⟨hs,hlo,hf,j,he,fun x => (hj x).1,fun x => (hj x).2.2.1,hjoin,hcoeff,
    ClockContinuity.common_lower hs.alpha hs.hl s.Q_pos (fun x : GeneralInputs.Datum s => x.data)⟩⟩

end Gsqg.GeneralClock

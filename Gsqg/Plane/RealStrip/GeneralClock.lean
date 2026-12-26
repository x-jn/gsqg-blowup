module

public import Gsqg.GeneralClock
public import Gsqg.Plane.RealStrip.Input

@[expose] public section

/-!
# A common clock for the real strip and its zero-exterior comparison

The old clock is evaluated after erasing the two exterior paths. The
erasure preserves the selected frame definitionally. Continuity of the
coefficients on the full real data space follows from the same unique
crossing, now using the continuous matrix and reference projections there.
-/

noncomputable section
open Set Real Filter
open scoped Topology NNReal

namespace Gsqg.Plane.RealStrip.GeneralClock

set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 550000

open TimeChange (freq speed transverse longitudinal clock physical span)
open StripTimes (exponent)
open ComparisonGeneral (Join peakConstant)
open ClockCoefficients (Input Converges physicalScale lateSpectrum both_intervals)
open GeneralInputs (Params Valid)
open ClockContinuity (vel oldTime)
open Gsqg.GeneralClock (MatrixEstimates)

variable {α c C τ c₀ lo hi l f : ℝ}

abbrev rate {s : Params} (x : Datum s) := speed s.α s.H s.T x.frame.g

structure Clock (s : Params) (lo hi f : ℝ) where
  original : Gsqg.GeneralClock.Clock s lo hi f

variable {s : Params}

namespace Clock

variable (b : Clock s lo hi f)
include b

theorem valid : Valid s := b.original.valid
theorem positive : 0 < lo := b.original.positive
theorem frequency : f ∈ Icc lo hi := b.original.frequency

def joining (x : Datum s) := b.original.joining (x.base b.valid)

theorem normalized (x : Datum s) :
    MatrixEstimates s.α s.c s.C s.τ s.c₀ lo hi s.l f s.T s.Hp x.frame x.b₀ :=
  b.original.normalized (x.base b.valid)

theorem interval (x : Datum s) : b.joining x ∈ Ioo (s.T-s.τ*s.l^40/s.Hp) s.T :=
  b.original.interval (x.base b.valid)

theorem unique (x : Datum s) (u : ℝ) : u ∈ Icc (s.T-s.τ*s.l^40/s.Hp) s.T →
    freq f s.T x.frame.g u = s.Q ^ exponent s.α → u = b.joining x :=
  b.original.unique (x.base b.valid) u

theorem join (x : Datum s) : Join x.frame s.Hp s.α s.C s.l (FirstScale.duration s.c₀ f s.L)
    f (b.joining x) x.b₀ (peakConstant s.C lo hi) :=
  b.original.join (x.base b.valid)

theorem coefficients : ClockContinuity.Coefficients s.α s.H f s.Q
    (fun x : Datum s => x.frame) (fun x => x.b₀) b.joining :=
  ClockContinuity.coefficients b.valid.start b.valid.time.le
    (continuous_M b.valid) (continuous_b₀ b.valid)
    (fun x => Ioo_subset_Icc_self (b.interval x)) (fun x => (b.join x).boundary)
    b.unique (fun x => (b.join x).late.rescale)

theorem lower (x : Datum s) : ∀ r ∈ Icc 0 s.T,
    s.H * (1 / (s.l * exp (s.C*s.l))) ^ s.α ≤ speed s.α s.H s.T x.frame.g r :=
  b.original.lower (x.base b.valid)

@[simp] theorem joining_base (x : Datum s) (hs : Valid s) :
    b.joining (ofSymmetric (x.base hs)) = b.joining x := rfl

theorem joining_congr {x y : Datum s} (hM : x.val.1 = y.val.1)
    (hb : x.val.2.1 = y.val.2.1) : b.joining x = b.joining y :=
  congrArg b.original.joining (x.base_congr b.valid hM hb)

theorem estimates (x : Datum s) :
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

theorem estimatesAt (x : Datum s) :
    2 * (s.c*s.Hp/s.l^39) * (s.T-b.joining x) ≤ log (s.Q ^ exponent s.α / f) ∧
    s.T-b.joining x ≤ √s.Q/s.Hp ∧
    (∫ t in (0:ℝ)..b.joining x, rate x t) ≤ s.Q ^ (-1000:ℝ) := by
  obtain ⟨a,ha,he,_,hd,hw,hi',_⟩ := (b.estimates x).joining
  rw [← b.unique x a (Ioo_subset_Icc_self ha) he]
  exact ⟨hd,hw,hi'⟩

theorem restricted (x : Datum s) :
    TimeChange.H2 (b.joining x) s.T s.c s.C s.Hp s.l
      (longitudinal x.frame) x.b₀ (transverse x.frame) :=
  x.data.h2.restrict (b.interval x).1.le

theorem positive_rate (x : Datum s) (t : ℝ) (ht : t ∈ Icc 0 s.T) :
    0 < rate x t :=
  TimeChange.speed_pos s.α (mul_pos (StripTimes.q_pos _) (zero_lt_one.trans_le b.valid.scale))
    (x.frame.positive s.T (right_mem_Icc.mpr b.valid.time.le)) (x.frame.positive _ ht)

theorem physical_change (x : Datum s) : TimeChange.Change 0 s.T (rate x) :=
  TimeChange.change (left_mem_Icc.mpr b.valid.time.le)
    (ComparisonGeneral.speed_cont x.frame s.α s.H b.valid.time.le) (b.positive_rate x)

/-- Uniform convergence of the physical coefficients and of the two
inverse-time ratios, including the moving part of the constant extension. -/
theorem limits {ι : Type*} {p : Filter ι} {w : ι → Datum s} {x : Datum s}
    (hx : Tendsto w p (𝓝 x)) :
    ClockContinuity.Limits s.α s.H f s.Q (fun x : Datum s => x.frame)
      (fun x => x.b₀) b.joining w x p :=
  b.coefficients.limits b.pos b.mem hx

/-- Transfer to the two integrals of Step 1. The uniform norm over time
and the vertical variable is taken before integrating over frequency. -/
theorem spectra {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]
    {Ξ U V : ℝ} (D : Input (Datum s) s.I Y s.α Ξ U V)
    {ι : Type*} {p : Filter ι} [p.IsCountablyGenerated] {w : ι → Datum s}
    {x : Datum s} (hx : Tendsto w p (𝓝 x)) :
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
theorem axes {ι : Type*} {p : Filter ι} {w : ι → Datum s} {x : Datum s}
    (hx : Tendsto w p (𝓝 x)) :
    TendstoUniformlyOn (fun i => (w i).frame.e) x.frame.e p s.I := by
  let e : C(Datum s × s.I, Point) := ⟨_,b.coefficients.physical.frame.e⟩
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  exact ContinuousMap.tendsto_iff_tendstoUniformly.mp ((e.curry.continuous.tendsto x).comp hx)

theorem range (x : Datum s) (u : ℝ) (hu : u ≤ 0) :
    let t := oldTime s.α s.H (fun y : Datum s => y.frame) b.joining x u
    freq f s.T x.frame.g t ∈ Icc f (s.Q ^ exponent s.α) ∧
      (rate x t)⁻¹ ∈ Icc 0 (s.Q ^ exponent s.α) :=
  ClockCoefficients.frequency_range (b.join x).late (b.join x).boundary hu

/-- No extension is used at an active physical time. -/
theorem inverse_eq (x : Datum s) (u : ℝ) (hu : u ∈ span (b.joining x) s.T (rate x)) :
    oldTime s.α s.H (fun y : Datum s => y.frame) b.joining x u =
      physical (b.joining x) s.T (rate x) u := by
  have h : ClockContinuity.first s.T (vel s.α s.H (fun y : Datum s => y.frame))
      b.joining x ≤ u := hu.1
  change physical (b.joining x) s.T (rate x)
    (max u (ClockContinuity.first s.T (vel s.α s.H (fun y : Datum s => y.frame))
      b.joining x)) = _
  rw [max_eq_left h]

theorem oldTime_mem (x : Datum s) (u : ℝ) (hu : u ≤ 0) :
    oldTime s.α s.H (fun y : Datum s => y.frame) b.joining x u ∈
      Icc (b.joining x) s.T :=
  b.coefficients.change.range x u hu

theorem matching (x : Datum s) (t : ℝ) (ht : t ∈ Icc (b.joining x) s.T) :
    oldTime s.α s.H (fun y : Datum s => y.frame) b.joining x (clock s.T (rate x) t) = t := by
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
  filter_upwards [Gsqg.GeneralClock.uniform ha h1 hc hC hlo hlh hτ hc₀] with l h
  intro s hs ea ec eC et ec₀ el f hf
  obtain ⟨b⟩ := h hs ea ec eC et ec₀ el f hf
  exact ⟨⟨b⟩⟩

end Gsqg.Plane.RealStrip.GeneralClock

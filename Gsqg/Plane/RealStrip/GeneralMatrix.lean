module

public import Gsqg.GeneralMatrix
public import Gsqg.Plane.RealStrip.StripMatrixLate
public import Gsqg.Plane.RealStrip.StripVelocityEarly

@[expose] public section

/-!
# Matrix bounds at the reference point for real data

The inverse clock is nonexpanding on the terminal window. We retain the
time derivative of the transported scalar with its horizontal weight for
sampling at a moving point.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.GeneralMatrix

open Set MeasureTheory Filter Real
open StripTimes TimeChange MovingFrame
open LevelVelocity (Kd slice)
open WaveResolvent (Space)
open Gsqg.ComparisonGeneral (scalar)
open Gsqg.ComparisonResidual (joined slab)
open Gsqg.Plane.RealStrip.ComparisonResidual (Profile)
open Gsqg.StripMatrixLate (path Right small_field Clock Small Control cost time joined_eq
  scalar_time coefficient minEntry maxEntry small_eventually duration_eventually shear_interval
  clock_bounds displacement)
open Gsqg.Plane.RealStrip.StripMatrixLate (scalar_flat time_estimate entriesOn)
open Gsqg.GeneralMatrix (rate Full Differentiates differentiates speedProfile shear_value)
open GevreyBump (ρ)
open scoped ContDiff NNReal Topology GraphFront

set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

variable {P : Weighted.Front} {v : Space P 0} {T : ℝ} {M : ℝ → Mat} {F : Frame T M}
  {a α d l f S lo hi Q β c K D : ℝ} {Z : LevelGraph.Point → ℝ} {ν : ℝ → ℝ}
  {V : Velocity} {B : ℝ≥0}

abbrev shear := Gsqg.GeneralMatrix.shear

/-- The scalar derivative on the inverse-clock window, including the endpoints. -/
structure Transport (T S : ℝ) (ν : ℝ → ℝ) (W U' : Path) (M : ℝ) : Prop where
  back : MapsTo (physical 0 T ν) (Icc (-S) 0) (Icc 0 T)
  inverse : ∀ s ∈ Icc (-S) 0, ∀ r ∈ Icc (-S) 0,
    |physical 0 T ν s - physical 0 T ν r| ≤ |s-r|
  derivative : ∀ s ∈ Icc (-S) 0, ∀ z,
    HasDerivWithinAt (fun r => W (physical 0 T ν r) z) (U' s z) (Icc (-S) 0) s
  bound : ∀ s ∈ Icc (-S) 0, ∀ z, |U' s z| ≤ M*(1+|z.1|)

theorem Transport.weaken {W U' : Path}
    (h : Transport T S ν W U' K) (he : K ≤ D) : Transport T S ν W U' D :=
  ⟨h.back,h.inverse,h.derivative,fun s hs z =>
    (h.bound s hs z).trans (mul_le_mul_of_nonneg_right he (by positivity))⟩

theorem full_interval {H : ℝ} (h : Differentiates α H) (hstart : 0 < a)
    (hn : ‖v‖ = 1)
    (hb : Right P v l f S a T ν (freq f T F.g) Z)
    (hZ : ContDiffOn ℝ 1 Z (LevelGraph.shape (Icc a T) (LevelGraph.bands P.ε)))
    (hw : ComparisonGeneral.Scalar P F a α d f Q ν Z V)
    (hV : small_field a T l V)
    (ha : a < T) (hd₀ : 0 < d)
    (hclock : Clock a T S lo hi ν (freq f T F.g) (longitudinal F) (transverse F))
    (hsmall : Small (nextScale l)⁻¹ (epsilon l) β c K hi) (hK : 0 ≤ K)
    (hB : ∀ y, ‖Weighted.p P y‖ ≤ B) (hD : 0 ≤ D) (hd : Control P α d D)
    (hlo : 0 < lo) (hf : f ∈ Icc lo hi)
    (hl : ContDiffOn ℝ 1 (freq f T F.g) (Icc a T)) (w : EarlyKernel.Domain a → ℝ) :
    Full
      (fun s ↦ path α d (joined w (scalar P F f Z)) (physical 0 T ν s))
      (rate α d (speedProfile a T (scalar P F f Z) ν)) (Icc (-S) 0)
      ((H*cost D B hi) * (nextScale l)⁻¹^78) ∧
    Transport T S ν (joined w (scalar P F f Z)) (speedProfile a T (scalar P F f Z) ν)
      (cost D B hi * (nextScale l)⁻¹^78) := by
  let p := scalar P F f Z
  let t := physical 0 T ν
  let U := fun s ↦ joined w p (t s)
  let U' := fun s z ↦ time a p (t s) z T * (ν (t s))⁻¹
  have hs (s : ℝ) (hv : s ∈ Icc (-S) 0) : clock T ν (t s) ∈ Icc (-S) 0 := by
    rwa [show clock T ν (t s) = s from hclock.identity s hv]
  have he (s : ℝ) (hv : s ∈ Icc (-S) 0) : U s = slice p (t s) :=
    joined_eq w p (hclock.window _ ⟨hstart.le.trans (hclock.back hv).1,(hclock.back hv).2⟩ (hs s hv))
  have hhi := (hlo.trans_le hf.1).trans_le hf.2
  have hder (s : ℝ) (hv : s ∈ Icc (-S) 0) (z : Point) :
      HasDerivWithinAt (fun r => U r z) (U' s z) (Icc (-S) 0) s := by
    have h' := (scalar_time hw.smooth (hclock.back hv) z).comp s
      (hclock.derivative s hv) hclock.back
    exact h'.congr (fun u hu ↦ congrFun (he u hu) z) (congrFun (he s hv) z)
  have hbound (s : ℝ) (hv : s ∈ Icc (-S) 0) (z : Point) :
      |U' s z| ≤ cost D B hi * (nextScale l)⁻¹^78 * (1+|z.1|) :=
    time_estimate hn hb hZ hw hV ha (hclock.back hv) (hs s hv)
      hclock hsmall hK hB hD hd hlo hf hl z
  refine ⟨?_,fun _ hv => ⟨hstart.le.trans (hclock.back hv).1,(hclock.back hv).2⟩,
    ?_,hder,hbound⟩
  · rw [mul_assoc H]
    refine h (U := U) (U' := U') hd₀ (by unfold cost; positivity) ?_ ?_ ?_ hder ?_ hbound
    · intro s hv
      rw [he s hv]
      exact (LevelVelocity.slice_smooth hw.smooth (hclock.back hv)).continuous
    · intro s hv
      rw [he s hv]
      exact hw.profile.range _ (hclock.back hv)
    · intro s hv z hz
      rw [he s hv]
      exact hw.profile.plateau _ (hclock.back hv) z (by linarith)
    · intro s hv z hz
      unfold U'
      rw [scalar_flat hw ha (hclock.back hv) z (.inr hz.le),zero_mul]
  · intro s h₁ r h₂
    have hnorm (v : ℝ) (hv : v ∈ Icc (-S) 0) : ‖(ν (t v))⁻¹‖ ≤ 1 := by
      have hν := (hclock.range _ (hclock.back hv) (hs v hv)).2.1
      rw [norm_inv,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans_le hν)]
      exact inv_le_one_of_one_le₀ hν
    simpa only [Real.norm_eq_abs,one_mul] using
      (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hclock.derivative hnorm h₂ h₁

/-- The matrix at zero and the scalar estimates needed for a change of sample. -/
structure Result (P : Weighted.Front) (α d l T S f cA CA : ℝ) (C : ℕ → ℝ)
    (ν : ℝ → ℝ) (W : Path) : Prop where
  continuous : ContinuousOn (path α d W) (Icc 0 T)
  trace : ∀ t ∈ Icc 0 T, traceless (path α d W t)
  early : ∀ t ∈ Icc 0 T, clock T ν t ≤ -S → ∀ n : ℕ,
    ‖path α d W t - EarlyStretch.base (shear P α)‖ ≤ C n * (q l)⁻¹ ^ n
  late : entriesOn cA CA T S (nextScale l) f ν (path α d W)
  positive : 0 < S
  smooth : ∃ J, Full (fun s => path α d W (physical 0 T ν s))
    J (Icc (-S) 0) (CA * (nextScale l)⁻¹^78)
  transport : ∃ U', Transport T S ν W U' (CA * (nextScale l)⁻¹^78)
  slices : ∀ t ∈ Icc 0 T, Continuous (W t)
  profile : Profile (Icc 0 T) (q l) W

theorem Result.pointwise {cA CA : ℝ} {C : ℕ → ℝ} {W : Path}
    (h : Result P α d l T S f cA CA C ν W) {s : ℝ} (hs : s ∈ Icc (-S) 0) :
    let A := fun t => fderiv ℝ (Kd ρ α d (W (physical 0 T ν t))) 0
    HasDerivWithinAt A (derivWithin A (Icc (-S) 0) s) (Icc (-S) 0) s ∧
      ‖derivWithin A (Icc (-S) 0) s‖ ≤ CA * (nextScale l)⁻¹^78 := by
  obtain ⟨J,hJ⟩ := h.smooth
  intro A
  have he : derivWithin A (Icc (-S) 0) s = J s := (hJ.deriv (neg_lt_zero.mpr h.positive) hs).1
  rw [he]
  exact hJ.derivative s hs


/-- One threshold covers arbitrary scale data, every joining graph
and any early solution with the comparison estimate. No hypothesis is
imposed on the value or derivative of the output matrix. -/
def Ready (P : Weighted.Front) {α : ℝ} (hα : 0 < α) (h1 : α < 1) (lo hi cA CA c C c₀ cE CM l : ℝ) (Cn : ℕ → ℝ) : Prop :=
  ∀ {H T : ℝ} {M : ℝ → Mat} {F : Frame T M} {f a K : ℝ}
    {b : ℝ → ℝ} {Z : LevelGraph.Point → ℝ} {V : Velocity},
    1 ≤ H → ContinuousOn M (Icc 0 T) → f ∈ Icc lo hi →
    let S := FirstScale.duration c₀ f (nextScale l)
    let ν := speed α (q l * H) T F.g
    let d := Gsqg.StripMatrixLate.length α CM l
    Gsqg.ComparisonGeneral.Join F H α C l S f a b K →
    H2 a T c C H l (longitudinal F) b (transverse F) →
    ComparisonGeneral.Graph P F a α d f ν Z V →
    small_field a T l V →
    ∀ {u R₀ G' y} (g : WaveCone.Frozen P hα h1
      f u R₀ G' y),
    Right P (WaveAssembly.seed g 0) l f S a T ν (freq f T F.g) Z →
    (∀ t ∈ Icc a T, clock T ν t ∈ Icc (clock T ν a) (-S) →
      ∀ x, ∀ y ∈ LevelGraph.bands P.ε, |Z ((t,x),y)| ≤ epsilon l ^ 2) →
    ∀ w : EarlyKernel.Domain a → ℝ,
    (∀ (t : Icc 0 a) x, |w (t,x) - LevelComparison.scalar (Weighted.p P) 0 x| ≤
        EarlyNumerics.target l cE + epsilon l ^ 2) →
    let U := joined w (scalar P F f Z)
    ContinuousOn U.uncurry (slab (Icc 0 T)) → Profile (Icc 0 T) (q l) U →
    Result P α d l T S f cA CA Cn ν U


/-- Uniform S4 constants, chosen before the scale and all four input
functions. The order threshold is independent of the inverse power n. -/
theorem uniform (hα : 0 < α) (h1 : α < 1) :
    ∃ εmax : ℝ, 0 < εmax ∧ ∀ P : Weighted.Front, P.ε ≤ 1/10 → P.ε ≤ εmax →
    ∀ lo hi : ℝ, 0 < lo → lo ≤ hi →
    0 < shear P α ∧ deriv (TruncatedDrift.U α P.ε (Weighted.p P)) 0 = shear P α ∧
    ∃ cA CA : ℝ, 0 < cA ∧ cA ≤ CA ∧
    ∀ c C c₀ cE CM : ℝ, 0 < c → 1 ≤ C → 0 < c₀ → 0 < cE →
    ∃ Cn : ℕ → ℝ, (∀ n, 0 < Cn n) ∧
      ∀ᶠ l in atTop, Ready P hα h1 lo hi cA CA c C c₀ cE CM l Cn := by
  obtain ⟨εmax,hεmax,hphys⟩ := Gsqg.StripVelocityMatrix.beta_physical
    GevreyBump.cutoff TruncatedDrift.gevrey_window GevreyBump.even hα h1
  refine ⟨εmax,hεmax,?_⟩
  intro P he hε lo hi hlo hhi
  obtain ⟨d₀,c₁,A,hd₀,hc₁,hA,hbeta⟩ := hphys P hε lo (2*hi) hlo (by linarith)
  obtain ⟨B,hB⟩ := Gsqg.StripVelocityMatrix.uniform_kernel GevreyBump.cutoff hα
  obtain ⟨D,hD,hvel⟩ := StripVelocityCore.measurable_velocity GevreyBump.cutoff hα h1
  obtain ⟨P₀,hP₀⟩ := LevelVelocity.front_bound P
  obtain ⟨J,hJ,hder⟩ := differentiates hα h1
  let K := coefficient P B
  let β := shear P α
  have hp := KernelProfile.Signed.front P he
  obtain ⟨hβ,hval⟩ := shear_value hα h1 he
  have hk : 0 ≤ K := mul_nonneg (integral_nonneg (hB 1 zero_lt_one).nonneg)
    (integral_nonneg (fun _ ↦ norm_nonneg _))
  let cA := minEntry β c₁
  let CA := max (maxEntry β c₁ A K) (max (J*cost D P₀ hi) (cost D P₀ hi))
  have hcA : 0 < cA := by unfold cA minEntry β; positivity
  have hCA : cA ≤ CA := le_trans (min_le_left _ _)
    (le_trans (show β/4 ≤ 4*β by unfold β; linarith) ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨hβ,hval,cA,CA,hcA,hCA,?_⟩
  intro c C c₀ cE CM hc hC hc₀ hcE
  obtain ⟨_,Cn,hCn,hbound⟩ := StripVelocityEarly.st_S4_early P he GevreyBump.cutoff
    TruncatedDrift.gevrey_window hα h1 hcE CM
  refine ⟨Cn,hCn,?_⟩
  have hqlo : ∀ᶠ l in atTop, q l ^ (-(1/2):ℝ) ≤ lo :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).comp tendsto_q).eventually
      (ge_mem_nhds hlo)
  filter_upwards [ComparisonGeneral.graph P he,small_eventually (mul_pos (by norm_num : (0:ℝ) < 2) hβ)
    (mul_pos (by norm_num : (0:ℝ) < 2) hc₁) (2*K) hi,
    eventually_ge_atTop 1,tendsto_q.eventually_ge_atTop (2*C),hqlo,
    (Gsqg.StripMatrixLate.length_top hα CM).eventually_ge_atTop d₀,
    duration_eventually hc₀ zero_lt_one hi,shear_interval hα h1 he CM,hbound]
    with l hgraph hsmall hl hq hq' hd htime hbase hearly

  intro H T M F f a K₀ b Z V hH hM hfreq S ν d hj hh₂ hZ hfield
    u R₀ G' y g hb hleft w hbefore U hcont hprof
  have hf₀ := hlo.trans_le hfreq.1
  have hS := (htime f hf₀ hfreq.2).1
  have hclock := clock_bounds h1 hl hH hc hC hS hlo hfreq hq hq' hj hh₂
  have hnorm := Gsqg.StripVelocityMatrix.normalized_seed g
  have hd' : 8 ≤ d := hd₀.trans hd
  have hdpos : 0 < d := lt_of_lt_of_le (by norm_num) hd'
  have hw := hgraph hα h1 hdpos hf₀ hj.start hj.stop hM hZ
  have hlam := (LevelVelocity.frequency F hM (hj.start.trans hj.stop) hf₀
    (Icc_subset_Icc hj.start.le (le_refl T))).1
  have hctrl : Control P α d D := fun hw hr hs hh ↦
    hvel hdpos hp hw.aestronglyMeasurable hr hs hh
  have hentry := StripMatrixLate.entries hα h1 he hnorm.1 hnorm.symm hb hw hj.stop hd'
    hclock hsmall (hB d hdpos) hbase
    (fun z hz ↦ hbeta f u R₀ G' y g hfreq.1 (StripMatrixAssigned.negative g) d z hd hz) hlo hfreq hlam w
  obtain ⟨hderiv,htrans⟩ := full_interval hder hj.start hnorm.1 hb hZ.smooth hw hfield hj.stop hdpos
    hclock hsmall (by positivity) hP₀ hD.le hctrl hlo hfreq hlam w
  have hwin : ComparisonLate.Windows l f S a T 2 P.ε ν Z
      (WavePhase.first P (WaveAssembly.seed g 0)) :=
    ⟨StripVelocityCore.first_size hnorm.1,hleft,
      fun t ht hs x y hy => (displacement hnorm.1 hb ht hs rfl x y hy).2⟩
  obtain ⟨hct,htr⟩ := StripVelocityEarly.continuous_trace h1 hdpos hcont hprof
  have hm (t : ℝ) (ht : t ∈ Icc 0 T) : Continuous (U t) :=
    hcont.comp_continuous (continuous_const.prodMk continuous_id) (fun z => ⟨ht,trivial⟩)
  refine ⟨hct,htr,?_,?_,hS,⟨_,hderiv.weaken
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))⟩,
    ⟨_,htrans.weaken (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (by positivity))⟩,hm,hprof⟩
  · exact hearly (lam := freq f T F.g) hbefore hj.late.rescale hw.admissible hwin hcont hprof
  · intro t ht hs
    exact (hentry t ht hs).weaken (by unfold Stretch.wave; positivity)
      le_rfl (le_max_left _ _) le_rfl

end Gsqg.Plane.RealStrip.GeneralMatrix

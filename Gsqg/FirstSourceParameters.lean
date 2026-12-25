module

public import Gsqg.FirstSourceProjection
public import Gsqg.FirstGraphSpace
public import Gsqg.FirstKernelTrace

@[expose] public section

/-! # Uniform first-strip parameters for the actual kernel and wave
The terminal period, the first wave and all non-exterior terms are
chosen before the exterior source. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Gsqg.GraphFront
namespace Gsqg.FirstNonlinear
open GraphLinear (Data)
open Weighted (Front both)
open FirstSourceControl (Times R)
open FirstNonlinearCut (IntegerModes)
open GevreyBump (ρ)
open FirstScale (waveCount)
open FirstNonlinearImage (weights)
open ExteriorRescaling (CellSource)
open FirstNonlinear.System (Internal Compatible FieldData Prices ImageData)
open WaveResolvent (Bounds Space)
open WaveBootstrap (shift)
open StripWave (mu terminal)
open FirstWaveFamily (cap)
set_option maxRecDepth 5000
set_option maxHeartbeats 1100000

namespace Parameters

variable {N : ℕ} {F : Front} {L l B D p C Z M lo hi c c₁ γ α : ℝ}
    {P : Data (both F)} {hN : 0 < N} {m : ℝ≥0∞}

def prototype (F : Front) (he : F.ε ≤ 1/10) (ha : 0 < α) (h₁ : α < 1) :
    Data (both F) where
  α := α
  c := HeatKernel.coefficient α
  ε := F.ε
  L := 1
  χ := fun _ => 1
  p := Weighted.p F
  small := ha
  upper := h₁
  positive := (HeatKernel.coefficient_pos ha h₁).le
  scale := zero_le_one
  cutoff := measurable_const
  bounded := by simp
  signed := KernelProfile.Signed.front F he
  shape := KernelProfile.both_eq F

def period (l : ℝ) (N : ℕ) := 2 * Real.pi / (l/(N:ℝ))

def ratio (lo hi : ℝ) := max 1 (max hi lo⁻¹)

theorem frequency (hlo : 0 < lo) (hl : l ∈ Icc lo hi) :
    l ≤ ratio lo hi ∧ 1 ≤ ratio lo hi*l ∧ 1 ≤ ratio lo hi := by
  have hv : lo⁻¹ ≤ ratio lo hi := le_trans (le_max_right _ _) (le_max_right _ _)
  exact ⟨hl.2.trans ((le_max_left _ _).trans (le_max_right _ _)),
    (inv_mul_cancel₀ hlo.ne').ge.trans
      (mul_le_mul hv hl.1 hlo.le ((inv_nonneg.mpr hlo.le).trans hv)),le_max_left _ _⟩

structure Allowed (L l γ c₁ : ℝ) (N : ℕ) (q : Times L → CellSource) : Prop where
  continuous : Continuous q
  symmetric : ∀ t, FirstExteriorParity.symmetric (q t)
  control : ∀ t, ∀ᵐ z ∂volume.restrict cell,
    |q t z| ≤ Real.exp (-(c₁*L)) ∧ (q t z ≠ 0 → |z.2| ≤ 2*γ*(l/N))

def tiny (L c₁ : ℝ) := ENNReal.ofReal (Real.exp (-(c₁*L)/2))

structure Fields (F : Front) (α L l γ c₁ : ℝ) (N : ℕ) where
  scale : ExteriorComposition.Scale α l N
  apply : ∀ q : Times L → CellSource, Allowed L l γ c₁ N q →
    ∃ G H : System.Field F scale.count L l, FieldData scale q (tiny L c₁) G H

theorem fields (ha : 0 < α) (h₁ : α < 1) (he : F.ε ≤ 1/10)
    (hlo : 0 < lo) (hc₁ : 0 < c₁) (hi : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ l ∈ Icc lo hi, ∀ γ ≤ (1:ℝ)/16,
      Nonempty (Fields F α L l γ c₁ (waveCount α L)) := by
  have h := FirstNonlinearExterior.operator_eventual (C := hi) ha h₁
    (lt_min hlo zero_lt_one) (min_le_right _ _) hc₁
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with L hL hlarge
  intro l hl γ hγ
  have : Nonempty (Times L) := ⟨⟨0,neg_nonpos.mpr (by positivity),le_rfl⟩⟩
  obtain ⟨τ,hτ⟩ := hL (f := l) ⟨(min_le_left _ _).trans hl.1,hl.2⟩ hγ
  refine ⟨τ,fun q hq => ?_⟩
  obtain ⟨G,H,ho,hs⟩ := hτ q hq.control F he (R L l)
    (FirstGraphSpace.radius hlarge (hlo.trans_le hl.1))
  exact ⟨G,H,hq.continuous,hq.symmetric,ho,hs⟩

theorem prices_large {c : ℝ} (P : Data (both F)) (hc : 0 < c) (A : ℝ)
    (hB : 0 ≤ B) (D C Z M : ℝ) (hm : m < ⊤) :
    ∀ᶠ L : ℝ in atTop, 2 ≤ L ∧ 32*D*(B+2) ≤ L ∧
      ∀ l ∈ Icc c A, ∀ hl : 0 ≤ l,
        let N := waveCount P.α L
        let p := 2*Real.pi/(l/(N:ℝ))
        let Q := atPeriod P l hl p
        ∃ hp : 64 ≤ p, ∀ {hN : 0 < N} (s : System hN Q L l D B),
          IntegerModes (values s.w) →
          FirstWaveFamily.Control hN (SourceCoupling.atScale P l hl) L s.w m →
          Prices s hp (FirstKernelTrace.slice P.α p) m C Z M := by
  filter_upwards [FirstKernelTrace.actual P.small P.upper F hc A hB,
    uniform_rates P B D A C Z M (FirstShiftLoss.constant_finite P hm),
    FirstShiftLoss.large P hm] with L hv h hshift
  refine ⟨hshift.1,h.2.1,?_⟩
  intro l hl hl' N p Q
  obtain ⟨hp,ht⟩ := hv l hl
  exact ⟨hp,fun {hN} s hi hw =>
    ⟨⟨ρ,GevreyBump.measurable,GevreyBump.range,GevreyBump.cutoff.plateau,rfl⟩,
     h.2.2.2.2 l ⟨hc.trans_le hl.1,hl.2⟩,fun u => ht (R L l) u,
     hi,System.localize_control P hl' p hw,hshift.2.2,h.2.2.1,h.2.2.2.1⟩⟩

/-- Uniform trace and radius requirements for the graph image term. -/
structure Image (α L p B : ℝ) where
  A : ℝ
  C : ℝ
  regime : FirstPrimitive.Regime p A C
  kernel : FirstPrimitive.Data p α A C (FirstKernel.E ρ α p)
  data : ImageData p α ((1+A)*C) B L (weights kernel.trace)

theorem images (ha : 0 < α) (h₁ : α < 1) (B hi : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ l ∈ Ioc 0 hi,
      Nonempty (Image α L (period l (waveCount α L)) B) := by
  obtain ⟨A,C,hA,hC,h⟩ := FirstKernel.data ha h₁ GevreyBump.cutoff
  filter_upwards [ImageData.large ha h₁ (show 0 ≤ (1+A)*C by positivity) B hi,
    FirstMultiplier.period_large ha h₁ 1 hi, eventually_ge_atTop (2:ℝ),
    eventually_ge_atTop (6*C*hi)] with L hI hP hL hhi
  intro l hl
  let N := waveCount α L
  let p := period l N
  have hp : 64 ≤ p := (hP l hl).1
  have hN : L ≤ (N:ℝ) := (FirstScale.waveCount_bounds ha h₁ hL).2.1
  have hr : 6*C ≤ p := by
    unfold p period
    rw [div_div_eq_mul_div,le_div_iff₀ hl.1]
    exact (mul_le_mul_of_nonneg_left hl.2 (by positivity)).trans
      (hhi.trans (hN.trans (le_mul_of_one_le_left (by positivity) (by linarith [Real.pi_gt_three]))))
  have hb : FirstPrimitive.Regime p A C := ⟨hr,by linarith,hA.le,hC.le⟩
  exact ⟨A,C,hb,h p hp,hI l hl _ ((h p hp).bounds hb)⟩

structure Prepared (hN : 0 < N) (P : Data (both F)) (L l p γ c₁ C Z M : ℝ)
    (X : Vector L F) where
  hp : 64 ≤ p
  D : ℝ
  B : ℝ
  m : ℝ≥0∞
  system : System hN P L l D B
  wave : values system.w = X
  prices : Prices system hp (FirstKernelTrace.slice P.α p) m C Z M
  image : Image P.α L p B
  compatible : Compatible system (weights image.kernel.trace) ((1+image.A)*image.C)
  internal : Internal system (weights image.kernel.trace)
  external : Fields F P.α L l γ c₁ N

/-- The scale threshold precedes the terminal frequency, wave,
intermediate graph, exterior field, and data in the contraction ball. -/
theorem prepare (he : F.ε ≤ 1/10) (ha : 0 < α) (h₁ : α < 1)
    (hlo : 0 < lo) (hhi : 0 ≤ hi) (hc : 0 < c) (hc₁ : 0 < c₁)
    (hD : 0 ≤ D) (C Z M : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ l ∈ Icc lo hi, ∀ hl : 0 ≤ l,
      ∀ hN : 0 < waveCount α L, ∀ γ ≤ (1:ℝ)/16,
      ∀ {e : Space F 0} (V : WaveHigh.Series F he ha h₁ l (mu L) hl e)
        {K : ℝ} {b : ℕ → ℝ},
      WavePhase.Symmetric F e → Bounds F ha h₁ l (mu L) K b →
      (∀ r ∈ Icc 0 (c * mu L),
        WaveRadius.Bound (shift (V.A 1)) (shift (V.B 1)) (mu L) r D) →
      let p := period l (waveCount α L)
      let P := atPeriod (prototype F he ha h₁) l hl p
      Nonempty (Prepared hN P L l p γ c₁ C Z M (FirstGraphSpace.full V)) := by
  let P₀ := prototype F he ha h₁
  let B := FirstGraphSpace.budget F ha h₁ hi D
  have hB : 0 ≤ B := FirstGraphSpace.budget_nonneg F ha h₁ hhi hD
  obtain ⟨U,hU⟩ := StripWave.analytic_factor hhi (show (0:ℝ) ≤ 2 by norm_num)
  let m := cap F ha h₁ lo hi D U
  have hm : m < ⊤ := FirstWaveFamily.cap_lt
  filter_upwards [prices_large P₀ hlo hi hB (ratio lo hi) C Z M hm,
    fields ha h₁ he hlo hc₁ hi,images ha h₁ B hi,StripWave.wave_radius hc hi,
    FirstWaveFamily.eventual (he := he) (ha := ha) (h1 := h₁) P₀ hc hlo hD hU]
    with L hp hf hi' hr hw
  intro l hl hl' hN γ hγ e V K b hs hb bound p P
  have hl₀ := hlo.trans_le hl.1
  have hL : 1 ≤ L := by linarith [hp.1]
  have hterminal := bound _ ⟨by unfold terminal; positivity,(hr l hl₀ hl.2).1⟩
  obtain ⟨hu,hd,hD'⟩ := frequency hlo hl
  let s : System hN P L l (ratio lo hi) B :=
    FirstGraphSpace.system P hN hL hl₀ hl.2 hD V hb hterminal rfl hp.2.1 hp.1 hu hd hD'
  obtain ⟨hper,hprice⟩ := hp.2.2 l hl hl'
  have hiw : IntegerModes (values s.w) :=
    FirstNonlinearCut.IntegerModes.assemble
      (fun t : Times L => WaveSummation.series (V.Z 0) (StripWave.amplitude L l t))
  have price : Prices s hper (FirstKernelTrace.slice P.α p) m C Z M :=
    hprice s hiw (hw V (w := s.w) hb hl bound (fun _ => rfl))
  obtain ⟨image⟩ := hi' l ⟨hl₀,hl.2⟩
  obtain ⟨field⟩ := hf l hl γ hγ
  obtain ⟨a⟩ := Internal.nonempty s image.data
  refine ⟨hper,ratio lo hi,B,m,s,rfl,price,image,?_,a,field⟩
  exact ⟨atPeriod_even P₀ hl' p,he,
    FirstGraphSpace.w_input P hN hL hl₀ hl.2 hD V hb hterminal hs,
    FirstGraphSpace.w_continuous P hN hL hl₀ hl.2 hD V hb hterminal,
    image.data,FirstImageParity.kernel image.kernel ha h₁ GevreyBump.even hper⟩

/-- The map b ↦ (L,l,N) is the actual scale used in the first-strip
linear selection. The theorem allows a freely chosen grid object with
the prescribed rounded count. -/
theorem prepare_scale (he : F.ε ≤ 1/10) (ha : 0 < α) (h₁ : α < 1)
    (hlo : 0 < lo) (hhi : 0 ≤ hi) (hc : 0 < c) (hc₁ : 0 < c₁)
    (hD : 0 ≤ D) (C Z M : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ b : FirstRemainder.Scale,
      b.L = L → b.m = waveCount α L → b.l ∈ Icc lo hi →
      ∀ γ ≤ (1:ℝ)/16, ∀ {e : Space F 0}
      (V : WaveHigh.Series F he ha h₁ b.l b.μ b.weight.le e)
      {K : ℝ} {J : ℕ → ℝ},
      WavePhase.Symmetric F e → Bounds F ha h₁ b.l b.μ K J →
      (∀ r ∈ Icc 0 (c * b.μ),
        WaveRadius.Bound (shift (V.A 1)) (shift (V.B 1)) b.μ r D) →
      let p := period b.l b.m
      let P := atPeriod (prototype F he ha h₁) b.l b.weight.le p
      Nonempty (Prepared b.grid P b.L b.l p γ c₁ C Z M (FirstGraphSpace.full V)) := by
  filter_upwards [prepare he ha h₁ hlo hhi hc hc₁ hD C Z M] with L h
  rintro ⟨L',l,N,hL,hl,hN⟩ (eL : L' = L) (eN : N = _) hfreq
  subst L' N
  exact h l hfreq hl.le hN

open FirstMass (Admissible Family Source)
open FirstGraphSolve (CSource)

theorem Prepared.realize {b : FirstRemainder.Scale} {X : Vector b.L F}
    (r : Prepared b.grid P b.L b.l p γ c₁ C Z M X)
    {V : Family F} (hV : ∀ j t, X t (FirstLinear.freq b.m j) = V j t)
    (q : C(b.I,CellSource)) (hq : Allowed b.L b.l γ c₁ b.m q) :
    let e := FirstKernelTrace.slice P.α p
    let g := r.system.scalarPart p e
    ∃ G H : System.Field F b.grid b.L b.l,
      FieldData r.external.scale q (tiny b.L c₁) G H ∧
      Source b.L b.l b.m C Z M (r.internal.vector r.hp G) g ∧
      (∀ x, Admissible b.L b.l b.m x →
        CSource b (r.internal.vector r.hp G x) (g x)) ∧
      FirstGraphTime.Exterior b r.external.scale q V (r.internal.common r.hp)
        (r.internal.vector r.hp G) := by
  obtain ⟨G,H,h⟩ := r.external.apply q hq
  have hv : ∀ j t, values r.system.w t (FirstLinear.freq b.m j) = V j t := by
    rw [r.wave]
    exact hV
  exact ⟨G,H,h,r.internal.realize r.prices r.compatible h hv⟩

end Parameters
end Gsqg.FirstNonlinear

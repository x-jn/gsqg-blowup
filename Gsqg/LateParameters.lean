module

public import Gsqg.LateTime
public import Gsqg.LateSelection

@[expose] public section

/-! # Physical parameters for the fixed point in Proposition 5.9

The front and the terminal control are chosen before the two vertical
prices. One threshold in the previous scale then works for all strips
and signed frequencies. The same prices and paths are retained in the
coefficient equation for the fixed point.
-/
noncomputable section
open Filter Set MeasureTheory
open scoped Gsqg.GraphFront

namespace Gsqg.LateParameters

open Weighted (Front)
open CriticalBand (Thin)
open CriticalWindow (critical)
open StripTimes (nextScale q)
open StripLinearLow (Ready tiny)
open StripLinearSplit (Large)
open StripWave (mu)
open WaveTrace (Strip)
open GraphEndpoint (Control)
open EvolutionFrozen (radius)
open LateSpace (Params Space raw rep)
open LateSelection (Problem Scale Source Input)
open LateSourceAggregate (Estimates)
open LateContraction (Small ball Resolves)
open Mixed (mixed)

set_option maxRecDepth 4800
set_option maxHeartbeats 1300000

variable {F : Front} {α R x l Z C A b c₀ Λ B : ℝ}
    {ha : 0 < α} {h1 : α < 1} {hf : Thin α F} {n₆ n₇ : ℕ}

def h (x l : ℝ) := l * mu (nextScale x)
def T (x l c₀ : ℝ) := c₀ * nextScale x / h x l
def amp (x : ℝ) := (nextScale x ^ 78)⁻¹
def omega (x l c₀ : ℝ) (n₆ : ℕ) := q x ^ n₆ * radius (h x l) (amp x) (-(T x l c₀))

def fee (F : Front) (ha : 0 < α) (h1 : α < 1) (A Z C b : ℝ) :=
  LateContraction.cost (StripLinearHigh.coeff A C) Z
    (StripLinearSplit.price (StripLinearSplit.base F ha h1 A) b) b

structure Prepared (ha : 0 < α) (h1 : α < 1) (hf : Thin α F)
    (R x l Z C A b c₀ Λ B : ℝ) (n₆ n₇ : ℕ) : Prop where
  control : Control ha h1 F (1+1) R
  aux : 0 < R
  previous : 1 ≤ x
  low : 0 < b
  frequency : b ≤ l
  rate : 0 < Z
  constant : 1 ≤ C
  time : c₀ ∈ Ioc (0:ℝ) 1
  energy : EvolutionEstimates.cost (EvolutionSelected.degree α Λ) 1 ≤ n₆
  jet : StripLinearSplit.required α Λ n₆ ≤ n₇
  budget : 0 ≤ B
  ready : Ready ha h1 hf Z C A c₀ (nextScale x) l n₆
  large : Large F ha h1 A b (nextScale x)
  spectral : ∀ w : Strip (T x l c₀) (q x) Λ l,
    WaveTrace.Spectral control (WaveTrace.cutoff α (q x) Λ) (mu (nextScale x)) w
  small : Small (nextScale x) (q x) B (fee F ha h1 A Z C b)
    (StripLinearHigh.exponent α Λ n₆)

namespace Prepared
variable (P : Prepared ha h1 hf R x l Z C A b c₀ Λ B n₆ n₇)
  (w : Strip (T x l c₀) (q x) Λ l)

include P in
theorem pos : 0 < T x l c₀ := by
  have hm : 0 < mu (nextScale x) := inv_pos.mpr (pow_pos P.ready.scale 40)
  exact div_pos (mul_pos P.time.1 P.ready.scale) (mul_pos (P.low.trans_le P.frequency) hm)

include P in
theorem prices : SourceCutoff.Prices x (mu (nextScale x)) (T x l c₀)
    (h x l) (amp x) (omega x l c₀ n₆) n₆ n₇ :=
  SourceCutoff.actual_prices P.ready P.large (zero_le_one.trans P.previous)
    (P.low.trans_le P.frequency) P.time.1 P.jet

def params : Params :=
  LateSpace.Params.physical w.data P.prices.weights P.large.one P.pos

def problem : Problem F (P.params w) where
  α := α
  ha := ha
  h1 := h1
  l := l
  Λ := Λ
  lam := w.κ
  B := w.B
  sl := w.data
  last := w.positive
  R := R
  hR := P.aux.le
  hc := P.control
  growth := P.ready.growth
  inverse := P.ready.inverse
  spectral := P.spectral w

theorem scale : Scale (P.problem w) Z C A b c₀ :=
  ⟨P.ready,P.large,StripLinearHigh.analytic_strip w.data (StripTimes.q_pos x) P.pos
    P.ready.upper,P.energy,P.jet,P.constant,P.rate.le,P.time,P.low,P.frequency,rfl,rfl,rfl,rfl,rfl,rfl⟩

variable {f : Space F (P.params w) → Source F}

/-- This is the actual signed kernel selector, including the two
endpoint branches. All source terms have already been combined when
testing the source reflection law. -/
theorem fixed (e : Estimates (P.params w) w.κ B f)
    (hi : ∀ u, ‖u‖ ≤ ball (q x) → Input (P.params w) (f u)) :
    ∃! z, ‖z‖ ≤ ball (q x) ∧ rep z =ᵐ[mixed] (P.problem w).result (f z) :=
  (P.scale w).fixed e P.budget hi P.small

/-- The same fixed point solves the frequency equations, including
at the exceptional frequencies carrying atoms. -/
theorem equation (e : Estimates (P.params w) w.κ B f)
    (hi : ∀ u, ‖u‖ ≤ ball (q x) → Input (P.params w) (f u)) :
    ∃ z, ‖z‖ ≤ ball (q x) ∧ rep z =ᵐ[mixed] (P.problem w).result (f z) ∧
      ∀ᵐ k ∂mixed, ∀ hk : k ≠ 0,
        Resolves ha h1 hf w.data hk (mu (nextScale x)) (f z k) 0 (raw z k) := by
  obtain ⟨z,⟨hz,he⟩,_⟩ := P.fixed w e hi
  exact ⟨z,hz,he,(P.problem w).resolves_rep
    (LateSelection.regular (P.problem w) e z hz (hi z hz)) he⟩

end Prepared

section Threshold
variable {k r u c D ε t U : ℝ}

/-- The smallness bound is uniform over all physical strips. The
constant B is the source coupling budget, independent of x, the
frequency and the strip. -/
theorem prepare (S : UniformSelection.Selection ha h1 k r u c D ε t U) :
    ∃ η > 0, ∃ hη : η ≤ ε, ∃ Z > 0, ∀ F : Front, ∀ hF : F.ε ≤ η, ∀ hf : Thin α F,
      ∃ C ≥ 1, ∃ R > 0, ∀ c₀ ∈ Ioc (0:ℝ) 1, ∀ Λ : ℝ,
      ∀ n₆ ≥ EvolutionEstimates.cost (EvolutionSelected.degree α Λ) 1,
      ∀ n₇ ≥ StripLinearSplit.required α Λ n₆,
      ∀ B ≥ (0:ℝ), ∀ᶠ x : ℝ in atTop,
        let L := nextScale x
        let l := (S.data F (hF.trans hη) hf).frequency (mu L)
        Prepared ha h1 hf R x l Z C (critical ha h1 hf 0) (3/4*t) c₀ Λ B n₆ n₇ := by
  obtain ⟨e,he,Z,hZ,hready⟩ := StripLinearLow.ready ha h1
  obtain ⟨e',he',hctrl⟩ := GraphRegular.uniform_controls ha h1
  refine ⟨min ε (min e e'), lt_min S.slopes.thickness.1 (lt_min he he'),
    min_le_left _ _,Z,hZ,?_⟩
  intro F hF hf
  obtain ⟨hε,hF'⟩ := le_min_iff.mp hF
  obtain ⟨C,hC,hc⟩ := hready F hf (le_min_iff.mp hF').1
  obtain ⟨R,hR,hR'⟩ := hctrl F (le_min_iff.mp hF').2 1
  refine ⟨C,hC,R,hR,?_⟩
  intro c₀ hc₀ Λ n₆ hn n₇ hn' B hB
  let A := critical ha h1 hf 0
  let H := S.data F hε hf
  have hb : 0 < 3/4*t := mul_pos (by norm_num) S.lower
  have hp : 0 ≤ fee F ha h1 A Z C (3/4*t) := (LateContraction.cost_pos _ _ _ hb).le
  have ht : Tendsto nextScale atTop atTop :=
    tendsto_rpow_atTop (by norm_num : (0:ℝ)<5/4)
  filter_upwards [eventually_ge_atTop (1:ℝ),
    ht.eventually (hc _ _ _ H c₀ hc₀.1 n₆),
    ht.eventually (StripLinearSplit.large F ha h1 A hb),
    ht.eventually H.scaled_frequency,
    ht.eventually (WaveTrace.spectral_eventually S),
    ht.eventually (LateContraction.eventually_small hp hB
      (StripLinearHigh.exponent α Λ n₆))] with x hx hr hL hl hs hm
  intro L l
  have hf' : 3/4*t ≤ l := (mul_le_mul_of_nonneg_left (S.span F hf).1
    (by norm_num : (0:ℝ) ≤ 3/4)).trans hl.2.2.1
  exact ⟨hR',hR,hx,hb,hf',hZ,hC,hc₀,hn,hn',hB,hr,hL,
    fun w => hs F hε 1 R hR' _ Λ w,hm⟩

end Threshold

section TimeBounds
open LateContraction (Cap)
open StripLinearLow (second slot)
open StripLinearSplit (SourceJets)
open SourceCutoff (massCost)
open LateSpace (J)
open LateSourceAggregate (Split)

variable {p : Params} {lam : ℝ → ℝ}
    {v v₀ v₁ w g : ℝ → ℝ} {r : ℝ}

theorem integrable_price (h : Cap g r) (hg : ∀ᵐ k ∂mixed, 0 ≤ g k) :
    Integrable (massCost g) mixed := by
  have hm : Measurable (fun k : ℝ => 1+|k|) := by fun_prop
  have hp : ∀ᵐ k ∂mixed, 0 ≤ massCost g k := hg.mono fun k hk =>
    mul_nonneg (by positivity) hk
  exact ⟨(hm.aemeasurable.fun_mul h.meas).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hp).mpr
      (lt_of_le_of_lt h.bound ENNReal.ofReal_lt_top)⟩

theorem price_nonneg {f N : Source F} {z : ℝ → ℝ → ℂ}
    (hs : Split p lam f N z v v₀ v₁ w) :
    ∀ᵐ k ∂mixed, 0 ≤ v k ∧ 0 ≤ v₀ k ∧ 0 ≤ v₁ k ∧ 0 ≤ w k := by
  filter_upwards [hs.bounds] with k hk
  by_cases h : k = 0
  · simp [h,hs.zero.1,hs.zero.2.1,hs.zero.2.2.1,hs.zero.2.2.2]
  exact ⟨(hk h).1.late,(hk h).2.zero,(hk h).2.first,(hk h).1.early⟩

theorem price_raise {j u d k : ℝ} {N : ℝ → J F} {z : ℝ → ℂ}
    (hs : SourceJets p.Q p.μ p.T p.h p.r₀ p.ω (tiny p.L) k j u p.n₇ p.ρ N z)
    (hj : j ≤ d) (hu : u ≤ d) :
    SourceJets p.Q p.μ p.T p.h p.r₀ p.ω (tiny p.L) k d d p.n₇ p.ρ N z := by
  have hq := zero_lt_one.trans_le p.w.large
  have hm := p.w.pos
  have hp (i : ℕ) (t : ℝ) :
      0 ≤ second p.T p.h p.r₀ p.ω (tiny p.L) t * slot p.Q p.μ p.T p.h p.r₀ p.n₇ i t := by
    have ht := StripLinearLow.weight_pos p.w.amp p.w.omega p.T p.h t
    have hr := EvolutionFrozen.radius_pos p.w.amp p.h (-p.T)
    have hr' := EvolutionFrozen.radius_pos p.w.amp p.h t
    unfold second slot tiny
    positivity
  exact ⟨hs.zero.trans hj,hs.first.trans hu,fun t h =>
    (hs.bound₀ t h).trans (mul_le_mul_of_nonneg_left hj (hp 0 t)),fun t h =>
    (hs.bound₁ t h).trans (mul_le_mul_of_nonneg_left hu (hp 1 t))⟩

/-- The base estimate only controls the sum of the three late
coordinates. Use that sum to control each jet coordinate, so no
separate measurability of the individual price functions is needed. -/
theorem integrated {f : Space F p → Source F}
    (hl : ∀ t ∈ Icc p.a (-p.T), 0 ≤ lam t) (e : Estimates p lam B f)
    {u : Space F p} (hu : ‖u‖ ≤ ball p.Q) :
    ∃ v₀ v₁ w : ℝ → ℝ, Integrable (massCost (fun k => v₀ k + v₁ k + w k)) mixed ∧
    ∀ᵐ k ∂mixed, k ≠ 0 → ∃ (v : ℝ) (V : ℝ → J F) (c : ℝ → ℂ),
      StripLinearLow.Raw p.Q p.μ p.a p.T p.h p.r₀ p.ω (tiny p.L) |k| v (w k) lam p.ρ V c ∧
      SourceJets p.Q p.μ p.T p.h p.r₀ p.ω (tiny p.L) |k| (v₀ k) (v₁ k) p.n₇ p.ρ V c ∧
      (f u k =ᵐ[volume.restrict (Icc p.a 0)] fun t => V t + GraphDuhamel.constant F (c t)) := by
  obtain ⟨N,z,v,a,b,w,hn,hb⟩ := e.zero
  obtain ⟨M,y,m,g,d,i,hm,hd⟩ := e.sub u 0 hu (LateSelection.zero_in_ball F p)
  have hs := hm.add hn hl
  rw [sub_add_cancel] at hs
  let j (k : ℝ) := g k + d k + (v k + a k + b k)
  refine ⟨j,j,i+w,?_,?_⟩
  · have hcap := hd.jets.add hb.late
    refine integrable_price ((hcap.add hcap).add (hd.early.add hb.early)) ?_
    filter_upwards [price_nonneg hm,price_nonneg hn] with k hk hk'
    rcases hk with ⟨_,hg,hd',hi⟩
    rcases hk' with ⟨hv,ha',hb',hw⟩
    simp only [j,Pi.add_apply]
    positivity
  filter_upwards [hs.bounds,hs.eq,price_nonneg hm,price_nonneg hn] with k hk he hp hp'
  intro hne
  obtain ⟨r,s⟩ := hk hne
  refine ⟨_,_,_,r,price_raise (p := p) s ?_ ?_,he hne⟩
  all_goals
    simp only [j,Pi.add_apply]
    linarith only [hp.2.1,hp.2.2.1,hp'.1,hp'.2.1,hp'.2.2.1]

end TimeBounds

/-- One arbitrarily thin front suffices. The slab family at the
selected terminal frequency is nonempty for every sufficiently large
previous scale, including after choosing the source budget. -/
theorem realized (ha : 0 < α) (h1 : α < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k r u c D ε t U, ∃ S : UniformSelection.Selection ha h1 k r u c D ε t U,
      ∃ F : Front, F.ε ≤ δ ∧ ∃ hf : Thin α F, ∃ hF : F.ε ≤ ε,
      ∃ Z > 0, ∃ C ≥ 1, ∃ R > 0, ∀ c₀ ∈ Ioc (0:ℝ) 1, ∀ Λ ≥ (3:ℝ),
      ∀ n₆ ≥ EvolutionEstimates.cost (EvolutionSelected.degree α Λ) 1,
      ∀ n₇ ≥ StripLinearSplit.required α Λ n₆,
      ∀ B ≥ (0:ℝ), ∀ᶠ x : ℝ in atTop,
        let l := (S.data F hF hf).frequency (mu (nextScale x))
        Nonempty (Strip (T x l c₀) (q x) Λ l) ∧
          Prepared ha h1 hf R x l Z C (critical ha h1 hf 0) (3/4*t) c₀ Λ B n₆ n₇ := by
  obtain ⟨k,r,u,c,D,ε,t,U,S⟩ := UniformSelection.selection ha h1
  obtain ⟨η,hη,_,Z,hZ,h⟩ := prepare S
  obtain ⟨F,hF,hε,hf⟩ := S.compatible_front (lt_min hδ hη)
  obtain ⟨C,hC,R,hR,hp⟩ := h F (hF.trans (min_le_right _ _)) hf
  refine ⟨k,r,u,c,D,ε,t,U,S,F,hF.trans (min_le_left _ _),hf,hε,Z,hZ,C,hC,R,hR,?_⟩
  intro c₀ hc Λ hΛ n₆ hn n₇ hn' B hB
  have ht : Tendsto nextScale atTop atTop :=
    tendsto_rpow_atTop (by norm_num : (0:ℝ)<5/4)
  have hv := EvolutionPhysical.eventually_slabs (ha := ha) (h1 := h1) (hf := hf)
    (S.data F hε hf)
  filter_upwards [hp c₀ hc Λ n₆ hn n₇ hn' B hB,ht.eventually hv] with x prep hs
  obtain ⟨sl,hpos⟩ := hs c₀ hc Λ hΛ
  exact ⟨⟨⟨_,_,_,sl,hpos _ (right_mem_Icc.mpr sl.start_neg.le)⟩⟩,prep⟩

namespace Prepared
variable (P : Prepared ha h1 hf R x l Z C A b c₀ Λ B n₆ n₇)
  (w : Strip (T x l c₀) (q x) Λ l)
variable {f : Space F (P.params w) → Source F}

theorem radius_lower : LateSynthesis.radiusOK (P.params w) (l/16/2) := by
  have hl := w.data.frequency
  have hT : T x l c₀ ≤ (q x)^2 := by linarith only [w.start_bound,w.data.join.1]
  exact ⟨by positivity,fun s =>
    (StripLinearHigh.analytic_bounds (StripTimes.q_pos x) P.pos hT hl s.2).1⟩

theorem nonneg : ∀ t ∈ Icc w.start (-(T x l c₀)), 0 ≤ w.κ t := by
  intro t ht
  have ht' : t ∈ Icc w.start 0 := ⟨ht.1,ht.2.trans w.data.join.2⟩
  exact w.data.final_pos.le.trans
    (w.data.anti ht' (right_mem_Icc.mpr w.data.start_neg.le) ht'.2)

/-- The same source bounds give a mixed-integrable majorant for
time differentiation. Continuity is tested only on the combined
source, where changes of representation at the join cancel. -/
theorem data (e : Estimates (P.params w) w.κ B f)
    (hi : ∀ u, ‖u‖ ≤ ball (q x) → Input (P.params w) (f u))
    (hc : ∀ u, ‖u‖ ≤ ball (q x) → ∀ᵐ k ∂mixed, k ≠ 0 → ContinuousOn (f u k) (Icc w.start 0)) :
    ∃ z, ‖z‖ ≤ ball (q x) ∧ rep z =ᵐ[mixed] (P.problem w).result (f z) ∧
      LateTime.Data ha h1 hf w.data (tiny (nextScale x)) z (f z) := by
  obtain ⟨z,hz,he,hs⟩ := P.equation w e hi
  exact ⟨z,hz,he,hc z hz,hs,integrated (nonneg w) e hz⟩

open LateSourceAggregate (Agrees Residual Leading Remainder)

/-- Proposition 5.9 at the level of the individual source estimates.
The same coefficient path is selected, unique in the ball and gives
a classically differentiable physical correction on the closed slab.
The input identities are needed off the output zero atom only. -/
theorem st_z {K : ℝ} (hK : 0 ≤ K) (hB : B = K+2)
    (h₀ : ∃ r : Fin 7 → Source F,
      Agrees (P.params w) (f 0) (∑ i, r i) ∧ ∀ i, Residual (P.params w) w.κ (r i))
    (hD : ∀ u y, ‖u‖ ≤ ball (q x) → ‖y‖ ≤ ball (q x) →
      ∃ (g : Source F) (m : ℕ) (t : Fin m → Source F), m ≤ 5 ∧
      Agrees (P.params w) (f u-f y) (g + ∑ i, t i) ∧
      Leading (P.params w) w.κ g K ‖u-y‖
        (LateContraction.energy (q x) w.start (T x l c₀) (h x l) (amp x) (omega x l c₀ n₆)
          (P.params w).ρ (raw (u-y))) ∧
      ∀ i, Remainder (P.params w) w.κ (t i) ‖u-y‖)
    (hi : ∀ u, ‖u‖ ≤ ball (q x) → Input (P.params w) (f u))
    (hc : ∀ u, ‖u‖ ≤ ball (q x) → ∀ᵐ k ∂mixed, k ≠ 0 → ContinuousOn (f u k) (Icc w.start 0)) :
    ∃ z, ‖z‖ ≤ ball (q x) ∧ rep z =ᵐ[mixed] (P.problem w).result (f z) ∧
      (∀ y, ‖y‖ ≤ ball (q x) → rep y =ᵐ[mixed] (P.problem w).result (f y) → y = z) ∧
      LateTime.Data ha h1 hf w.data (tiny (nextScale x)) z (f z) ∧
      ContDiffOn ℝ 1 (fun v : LevelGraph.Point => LateTime.ordinate z v.1.1 v.1.2 v.2)
        (LevelGraph.shape (Icc w.start 0) (LevelGraph.bands F.ε)) := by
  subst B
  have e : Estimates (P.params w) w.κ (K+2) f :=
    LateSourceAggregate.aggregate hK (nonneg w) h₀ hD
  obtain ⟨z,hz,he,d⟩ := P.data w e hi hc
  exact ⟨z,hz,he,fun y hy hy' =>
    (P.fixed w e hi).unique ⟨hy,hy'⟩ ⟨hz,he⟩,d,d.smooth (P.radius_lower w)⟩

end Prepared

end Gsqg.LateParameters

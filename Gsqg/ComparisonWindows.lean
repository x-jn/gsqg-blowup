module

public import Gsqg.LateTime
public import Gsqg.ComparisonLeading
public import Gsqg.ComparisonSlow
public import Gsqg.StripMatrixAssigned

@[expose] public section

/-!
# The two pointwise windows of the late graph (st:Zbd)

The leading wave and its sign use the common frozen seed. The derivative
on the right is measured in physical horizontal units. Both estimates
include the joining instant, where the late denominator is used.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Gsqg.GraphFront
namespace Gsqg.ComparisonWindows

open Weighted (Front both)
open SlowProfile (get get_bound)
open VerticalJet (domain)
open LevelGraph (bands)
open StripTimes (q q_pos nextScale epsilon)
open StripWave (terminal mu amplitude amplitude_pos amplitude_le amplitude_mono)
open StripWaveTail (zeta)
open FirstScale (duration growth)
open EarlySpectral (Scale ordinate)
open Mixed (mixed)
open WaveVarying (ell error)
open WaveAssembly (seed)
open GraphContinuity (Space)
open ComparisonWaves (Waves)
open ComparisonLeading (path chain representation bound)
open ComparisonTerminal (jets wave wave_norm)
open SlowSynthesis (factor factor_deriv)
open Real (exp)

set_option maxRecDepth 16000

variable {x y s l f L lam A B C K N : ℝ} {F : Front}

/-- Both parts of the local bound are evaluated at the same point. -/
structure Cost (lam A : ℝ) (u : ℝ → ℝ) (x : ℝ) : Prop where
  diff : DifferentiableAt ℝ u x
  pay : |u x| + |lam * deriv u x| ≤ A

namespace Cost

variable {u v : ℝ → ℝ}

theorem value (h : Cost lam A u x) : |u x| ≤ A :=
  (le_add_of_nonneg_right (abs_nonneg _)).trans h.pay

theorem mono (h : Cost lam A u x) (hab : A ≤ B) : Cost lam B u x :=
  ⟨h.diff,h.pay.trans hab⟩

theorem add (h : Cost lam A u x) (g : Cost lam B v x) :
    Cost lam (A+B) (fun t => u t + v t) x := by
  refine ⟨h.diff.add g.diff,?_⟩
  rw [deriv_fun_add h.diff g.diff,mul_add]
  linarith only [h.pay,g.pay,abs_add_le (u x) (v x),
    abs_add_le (lam*deriv u x) (lam*deriv v x)]

theorem unscaled (hd : DifferentiableAt ℝ u x)
    (hv : |u x| ≤ A) (hh : |deriv u x| ≤ A)
    (hl : |lam| ≤ K) : Cost lam ((1+K)*A) u x := by
  refine ⟨hd,?_⟩
  rw [abs_mul,add_mul,one_mul]
  exact add_le_add hv (mul_le_mul hl hh (abs_nonneg _) ((abs_nonneg _).trans hl))

end Cost

theorem two_mode (z : ℝ → Space F 1) (t x : ℝ) (hy : y ∈ bands F.ε) (hl : |lam| ≤ K) :
    Cost lam ((1+K) * (2*‖z t‖)) (fun u => (ell z t u y).re) x := by
  rw [← LevelVelocity.domain_eq] at hy
  have he : (fun u => (ell z t u y).re) = fun u =>
      get (domain F.ε) 1 0 y (path (z t) 0 u) :=
    funext fun u => (representation (z t) u y hy).symm
  rw [he]
  have hd := (get (domain F.ε) 1 0 y).hasFDerivAt.comp_hasDerivAt x (chain (z t) 0 x)
  refine Cost.unscaled hd.differentiableAt ((get_bound _ _ hy).trans (bound ..)) ?_ hl
  erw [hd.deriv]
  exact (get_bound _ _ hy).trans (bound ..)

section Tail
variable {Q : ℝ}

/-- One horizontal derivative is paid before integration. -/
theorem density {U : EarlySpectral.Fourier Q F.ε} (hi : Integrable U mixed)
    (t : Scale Q) (x : ℝ) (hy : y ∈ bands F.ε) (hl : |lam| ≤ K)
    {b : ℝ → ℝ} (hb : Integrable b mixed) (hp : (∫ k, b k ∂mixed) ≤ A)
    (hh : ∀ k, (1+|k|) * ‖U k t‖ ≤ b k) :
    Cost lam ((1+K)*A) (fun u => ordinate U t u y) x := by
  rw [← LevelVelocity.domain_eq] at hy
  let v := fun k => U k t
  have hv : Integrable v mixed := EarlySpectral.evaluated hi t
  have hm (j : ℕ) (u : ℝ) : AEStronglyMeasurable (wave v j u) mixed := by
    have hc : Continuous (factor j u) := by unfold factor; fun_prop
    exact hc.aestronglyMeasurable.smul hv.1
  have hw (j : ℕ) (hj : j ≤ 1) (u k : ℝ) : ‖wave v j u k‖ ≤ b k := by
    rw [wave_norm,ComparisonTerminal.mass]
    apply le_trans _ (hh k)
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with h|h
    · rw [h,pow_zero]; exact le_add_of_nonneg_right (abs_nonneg _)
    rw [h,pow_one]; exact le_add_of_nonneg_left zero_le_one
  have hd : HasDerivAt (jets mixed v 0) (jets mixed v 1 x) x := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := wave v 0)
      (F' := wave v 1) (s := univ) (x₀ := x) univ_mem
      (Eventually.of_forall (hm 0))
      (hb.mono' (hm 0 x) (Eventually.of_forall (hw 0 zero_le_one x)))
      (hm 1 x) ?_ hb ?_).2
    · exact Eventually.of_forall fun k u _ => hw 1 le_rfl u k
    exact Eventually.of_forall fun k u _ => (factor_deriv 0 u k).smul_const (v k)
  have hj (j : ℕ) (hj : j ≤ 1) : ‖jets mixed v j x‖ ≤ A :=
    (norm_integral_le_of_norm_le hb (Eventually.of_forall (hw j hj x))).trans hp
  have he : (fun u => ordinate U t u y) = fun u =>
      get (domain F.ε) 1 0 y (jets mixed v 0 u) := by
    funext u
    rw [SlowProfile.get_eq,ComparisonTerminal.jets_zero,
      VerticalJet.component_eq _ _ (Nat.zero_le 1)]
    rfl
  rw [he]
  have hd' := (get (domain F.ε) 1 0 y).hasFDerivAt.comp_hasDerivAt x hd
  refine Cost.unscaled hd'.differentiableAt ((get_bound _ _ hy).trans
    (hj 0 zero_le_one)) ?_ hl
  erw [hd'.deriv]
  exact (get_bound _ _ hy).trans (hj 1 le_rfl)

variable {α : ℝ} {ha : 0 < α} {h1 : α < 1} {hε : F.ε ≤ 1/10}
  {hp : 0 ≤ f} {v : Space F 0} {W : WaveHigh.Series F hε ha h1 f (mu L) hp v}

theorem tail (h : StripWaveTail.Result L f N W) (hL : 0 < L) (hf : 0 < f)
    (t : Scale Q) (x : ℝ) (hy : y ∈ bands F.ε) (hl : |lam| ≤ K) :
    Cost lam ((1+K)*(amplitude L f t ^ 2 * (N*L^2))) (fun u => (zeta W L t u y).re) x := by
  let a := fun _ : Unit => t.val
  have ha : ∀ i, a i ≤ 0 := fun _ => t.property.2
  have he : (fun u => (zeta W L t u y).re) =
      fun u => ordinate (EarlyWave.wave Q h.major ha ()) t u y := by
    funext u
    rw [EarlyWave.synthesis _ _ hL hf _ _ _ _ _ hy]
    simp only [a,max_self]
    rfl
  rw [he]
  have hw := h.major
  have hr := amplitude_pos hL f t
  apply density (EarlyWave.integrable Q hw hL hf ha ()) t x hy hl
    (hw.major_integrable.const_mul (amplitude L f t ^ 2))
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hw.major_cost (sq_nonneg _)
  intro k
  change (1+|k|)*‖EarlyWave.entry L f (StripWaveTail.coeff W) (max t.val t.val) k‖ ≤ _
  rw [max_self,EarlyWave.entry,LinearIsometryEquiv.norm_map]
  have hk : 1+|k| ≤ (1+|k|)^2 * exp (f/16*|k|) :=
    (le_self_pow₀ (le_add_of_nonneg_right (abs_nonneg _)) (by norm_num : 2 ≠ 0)).trans
      (le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp (by positivity)))
  refine (mul_le_mul_of_nonneg_left (StripWaveAssembly.mode_norm _ _ _ _ _)
    (by positivity : 0 ≤ 1+|k|)).trans ?_
  rw [← inv_mul_le_iff₀ (pow_pos hr 2),mul_left_comm]
  exact (mul_le_mul_of_nonneg_right hk (by positivity)).trans (hw.dominates _ t.property.2 k)

end Tail

section Slow

variable {α T M R CV D Cw K₀ : ℝ} {m : ℕ}
    {ν β χ ψ : ℝ → ℝ}
    {V : Icc 0 T → StripProjection.Class α D CV (D/(100*M)) R}
    {Y : LevelGraph.Point → ℝ}

theorem slow (h : ComparisonSlow.Spectral F m l Cw K₀ ψ ν χ β V Y)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) (hy : y ∈ bands F.ε) :
    Cost (ψ t) (2 * epsilon l ^ 3) (fun u => Y ((t,u),y)) x := by
  obtain ⟨p,rfl,u,_,_,hs,hf,rfl⟩ := h
  have hpc : p.L ≤ p.c := by linarith [hf.gap,p.L_pos]
  have hd := SlowProfile.horizontal_output (f := u) hpc ⟨t,ht⟩ x y
  rw [← LevelVelocity.domain_eq] at hy
  have hb := hf.solution.2.1
  refine ⟨hd.differentiableAt,?_⟩
  rw [hd.deriv,← (hs t ht).1,two_mul]
  refine add_le_add ((get_bound _ _ hy).trans
    ((SlowProfile.point_bound (f := u) hpc ⟨t,ht⟩ x).trans hb)) ?_
  have h₀ : 0 < p.scale t := (p.bar_pos _).trans_le (p.lower _ ht)
  have hn := SlowProfile.horizontal_norm (f := u) hpc ⟨t,ht⟩ 1 (x / p.scale t)
  simp only [SlowProfile.horizontal,pow_one,mul_div_cancel₀ x h₀.ne',Nat.factorial_one,
    Nat.cast_one,one_mul] at hn
  rw [← smul_eq_mul,← map_smul]
  exact (get_bound _ _ hy).trans (hn.trans hb)

end Slow

section Numbers

open LateContraction (ball)
variable {c₀ D : ℝ} {n₆ n₇ : ℕ}

def join (l c₀ f : ℝ) :=
  amplitude (nextScale l) f (-duration c₀ f (nextScale l))

def small (l : ℝ) := (nextScale l ^ 75)⁻¹

structure Budget (l c₀ K D N : ℝ) (n₆ n₇ : ℕ) : Prop where
  large : 1 ≤ nextScale l
  cost : 0 ≤ K
  tail_pos : 0 ≤ N
  slow : 16 * epsilon l ^ 3 ≤ epsilon l ^ 2
  lead : 8 * (1+K) * q l ^ (-(1/5):ℝ) ≤ small l
  tail : 4 * (1+K) * N * nextScale l ^ 2 * terminal (nextScale l) ≤ small l
  correction : 4 * (1+K) * nextScale l ^ 120 * ball (q l) ≤ small l
  mode_base : ∀ f > (0:ℝ), 16 * (1+K) * q l ^ D * join l c₀ f ≤ epsilon l ^ 2
  corr_base : ∀ f > (0:ℝ), 24 * (1+K) * q l ^ (n₇+n₆) * join l c₀ f ≤ epsilon l ^ 2
  left : ∀ f > (0:ℝ), 2 * join l c₀ f ≤ epsilon l ^ 2

theorem small_join (hc : 0 < c₀) (hC : 0 < C) (D : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ f > (0:ℝ), C * q l ^ D * join l c₀ f ≤ epsilon l ^ 2 := by
  have ht : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num)
  filter_upwards [ht.eventually_ge_atTop 1, eventually_gt_atTop 0,
    StripTimes.log_losses (Real.log C) D 2 (by norm_num : (0:ℝ)<5/4)
      (by norm_num : (1:ℝ)/12 < 5/4) hc] with l hL hl h
  intro f hf
  have hq := q_pos l
  have h₀ := zero_lt_one.trans_le hL
  have hu : terminal (nextScale l) ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL)
  rw [join,StripWave.amplitude_at_join h₀ hf]
  apply (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (Real.exp_pos _).le hu)
    (by positivity : 0 ≤ C * q l ^ D)).trans
  rw [StripTimes.epsilon_eq hl,← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul hC.ne' (by positivity),
    Real.log_rpow hq,Real.log_pow,Real.log_exp,Real.log_exp]
  unfold nextScale
  norm_num
  linarith

theorem absorption (C : ℝ) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ l : ℝ in atTop, C * nextScale l ^ n * q l ^ (-r) ≤ small l := by
  filter_upwards [eventually_gt_atTop 0,
    StripTimes.power_absorbed C (5/4*(n+75:ℕ)) hr] with l hl h
  have hL : 0 < nextScale l := Real.rpow_pos_of_pos hl _
  have hq := q_pos l
  rw [small,Real.rpow_neg hq.le,← div_eq_mul_inv,div_le_iff₀
    (Real.rpow_pos_of_pos hq _),le_inv_mul_iff₀ (by positivity)]
  rw [mul_comm (nextScale l ^ 75),mul_assoc,← pow_add]
  rw [Real.rpow_mul hl.le,Real.rpow_natCast] at h
  exact h

theorem budgets (hc : 0 < c₀) (hK : 0 ≤ K) (hN : 0 ≤ N) (D : ℝ) (n₆ n₇ : ℕ) :
    ∀ᶠ l : ℝ in atTop, Budget l c₀ K D N n₆ n₇ := by
  have ht : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num)
  have he : Tendsto epsilon atTop (𝓝 0) := by
    unfold epsilon
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/15)).comp ht)
  filter_upwards [ht.eventually_ge_atTop 1,ht.eventually_ge_atTop (4*(1+K)*N),
    he.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/16)),
    absorption (8*(1+K)) 0 (by norm_num : (0:ℝ)<1/5),
    absorption (4*(1+K)) 120 (by norm_num : (0:ℝ)<1/7),
    small_join hc (show 0 < 16*(1+K) by positivity) D,
    small_join hc (show 0 < 24*(1+K) by positivity) ((n₇+n₆:ℕ):ℝ),
    small_join hc (show 0 < 2 by norm_num) 0] with l hL hN' he hl hz hm hr hs
  refine ⟨hL,hK,hN,?_,?_,?_,hz,hm,?_,?_⟩
  · rw [pow_succ (epsilon l) 2,mul_left_comm]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (show 16*epsilon l ≤ 1 by linarith) (sq_nonneg (epsilon l))
  · simpa only [pow_zero,mul_one] using hl
  · have hp := zero_lt_one.trans_le hL
    rw [small,terminal,← div_eq_mul_inv,div_le_iff₀ (by positivity),
      le_inv_mul_iff₀ (by positivity)]
    calc
      _ ≤ nextScale l ^ 75 * (nextScale l * nextScale l ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hN' (sq_nonneg _)) (by positivity)
      _ = _ := by ring
  · simpa only [Real.rpow_natCast] using hr
  · simpa only [Real.rpow_zero,mul_one] using hs

def cap (l c₀ f : ℝ) (n₆ n₇ : ℕ) (r : ℝ) :=
  nextScale l ^ 120 * ball (q l) * r + 3 * q l ^ (n₇+n₆) * join l c₀ f

def sumCost (l c₀ f K D N : ℝ) (n₆ n₇ : ℕ) (r : ℝ) :=
  2 * epsilon l ^ 3 +
    (1+K) * (2 * (q l ^ (-(1/5):ℝ) * r + q l ^ D * join l c₀ f)) +
    (1+K) * (r ^ 2 * (N * nextScale l ^ 2)) +
    (1+K) * cap l c₀ f n₆ n₇ r

theorem Budget.total (h : Budget l c₀ K D N n₆ n₇) (hf : 0 < f)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ terminal (nextScale l)) :
    sumCost l c₀ f K D N n₆ n₇ r ≤ small l * r + epsilon l ^ 2 / 2 := by
  have hK := h.cost
  have hN := h.tail_pos
  have hs := mul_le_mul_of_nonneg_right h.lead hr
  have ht := mul_le_mul_of_nonneg_right h.correction hr
  have hu := mul_le_mul_of_nonneg_right h.tail hr
  have hv := mul_le_mul_of_nonneg_left hr'
    (show 0 ≤ 4 * (1+K) * N * nextScale l ^ 2 * r by positivity)
  have hL := zero_lt_one.trans_le h.large
  have hz := mul_nonneg (show 0 ≤ small l by unfold small; positivity) hr
  unfold sumCost cap
  linarith only [hs,ht,hu,hv,hz,h.slow,h.mode_base f hf,h.corr_base f hf,sq_nonneg (epsilon l)]

theorem Budget.initial (h : Budget l c₀ K D N n₆ n₇) (hf : 0 < f)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ terminal (nextScale l)) (hr₀ : r ≤ join l c₀ f) :
    sumCost l c₀ f K D N n₆ n₇ r ≤ epsilon l ^ 2 := by
  have hs : small l ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h.large)
  have ht := (mul_le_of_le_one_left hr hs).trans hr₀
  linarith only [h.total hf hr hr',ht,h.left f hf]

end Numbers

section Correction

open LateContraction (ball)
open StripLinearLow (slot weight)
open StripLinearSplit (denom)
open LateSpace (Params)
open LateSynthesis (radiusOK synthesis)
variable {c₀ D : ℝ} {n₆ n₇ : ℕ} {p : Params}

/-- The physical parameters of the late correction. The bound works on
the entire span of the inverse clock. -/
structure Data (l c₀ f : ℝ) (n₆ n₇ : ℕ) (p : Params) : Prop where
  scale : p.Q = q l
  mu : p.μ = StripWave.mu (nextScale l)
  duration : p.T = FirstScale.duration c₀ f (nextScale l)
  rate : p.h = growth f (nextScale l)
  start : p.r₀ = terminal (nextScale l)
  base : p.n₆ = n₆
  exponent : p.n₇ = n₇

theorem product {r e a b q c : ℝ} (hr : 0 < r) (he : 0 ≤ e)
    (her : e ≤ r) (hea : e ≤ a) (hq : 1 ≤ q) (_hb : 0 ≤ b) (hb' : b ≤ 1)
    (hc : c*b ≤ 1) :
    (r+a)*(c+q*e/r)*b ≤ c*b*r + 3*q*a := by
  have ha := he.trans hea
  have hq' := zero_le_one.trans hq
  have h₁ := mul_le_of_le_one_left ha hc
  have h₂ : r*(q*e/r)*b ≤ q*a := by
    rw [mul_div_cancel₀ _ hr.ne']
    exact (mul_le_of_le_one_right (mul_nonneg hq' he) hb').trans
      (mul_le_mul_of_nonneg_left hea hq')
  have h₃ : a*(q*e/r)*b ≤ q*a := by
    have hj : q*e/r ≤ q := (div_le_iff₀ hr).mpr (mul_le_mul_of_nonneg_left her hq')
    apply (mul_le_of_le_one_right (by positivity : 0 ≤ a*(q*e/r)) hb').trans
    rw [mul_comm q a]
    exact mul_le_mul_of_nonneg_left hj ha
  linarith only [h₁,h₂,h₃,le_mul_of_one_le_left ha hq]

theorem Data.denom_bound (hd : Data l c₀ f n₆ n₇ p)
    (h : Budget l c₀ K D N n₆ n₇) (hf : 0 < f) (s : ℝ) :
    (p.deriv 0).d s * ball (q l) ≤ cap l c₀ f n₆ n₇ (amplitude (nextScale l) f s) := by
  have hq := StripTimes.q_ge_one l
  have hl := zero_lt_one.trans_le h.large
  have hb : 0 ≤ ball (q l) := (Real.rpow_pos_of_pos (q_pos l) _).le
  have hb' : ball (q l) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hq (by norm_num)
  have hw : p.ω = q l ^ n₆ * join l c₀ f := by
    rw [p.w.endpoint,hd.scale,hd.rate,hd.start,hd.duration,hd.base]; rfl
  have he : 0 ≤ join l c₀ f := (amplitude_pos hl _ _).le
  have he' : join l c₀ f ≤ p.ω := by
    rw [hw]
    exact le_mul_of_one_le_left he (one_le_pow₀ hq)
  have hs : 0 < amplitude (nextScale l) f s := amplitude_pos hl _ _
  have hq' : 1 ≤ q l ^ n₇ := one_le_pow₀ hq
  have heq : 3 * q l ^ (n₇+n₆) * join l c₀ f = 3 * q l ^ n₇ * p.ω := by
    rw [hw,pow_add]; ring
  change denom _ _ _ _ _ _ _ 0 s * ball (q l) ≤ _
  rw [cap,heq,denom,weight,hd.scale,hd.rate,hd.start,hd.duration,hd.exponent]
  split
  · simp only [add_zero,one_mul]
    have ha := he.trans he'
    have hq₀ := zero_le_one.trans hq'
    have hu := mul_le_of_le_one_right (mul_nonneg ha hq₀) hb'
    have hv : 0 ≤ nextScale l ^ 120 * ball (q l) * amplitude (nextScale l) f s := by positivity
    linarith only [hv,hu,mul_nonneg ha hq₀]
  next hj =>
    have hk := h.cost
    have hc : nextScale l ^ 120 * ball (q l) ≤ 1 := by
      have hu : small l ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h.large)
      apply le_trans _ (h.correction.trans hu)
      rw [mul_assoc (4*(1+K))]
      exact le_mul_of_one_le_left (by positivity) (by linarith)
    have hμ : (p.μ ^ 3)⁻¹ = nextScale l ^ 120 := by
      rw [hd.mu,StripWave.mu,inv_pow,inv_inv,← pow_mul]
    rw [slot]
    simp only [mul_zero,add_zero,one_mul,hμ]
    exact product hs he (amplitude_mono hl hf (not_lt.mp hj)) he' hq' hb hb' hc

theorem correction (hd : Data l c₀ f n₆ n₇ p)
    (h : Budget l c₀ K D N n₆ n₇) (hf : 0 < f)
    {w : LateSpace.Space F p} (hw : ‖w‖ ≤ ball (q l)) {r : ℝ}
    (hr : radiusOK p r) (hs : s ∈ Icc p.a 0) (x : ℝ)
    (hy : y ∈ bands F.ε) (hl : |lam| ≤ K) :
    Cost lam ((1+K)*cap l c₀ f n₆ n₇ (amplitude (nextScale l) f s))
      (fun u => LateTime.ordinate w s u y) x := by
  have he : (p.deriv 0).d s * ‖w‖ ≤ cap l c₀ f n₆ n₇ (amplitude (nextScale l) f s) :=
    (mul_le_mul_of_nonneg_left hw (p.w.denom_pos _ _).le).trans (hd.denom_bound h hf s)
  have hd' : DifferentiableAt ℝ (fun u => LateTime.ordinate w s u y) x := by
    simp_rw [LateTime.ordinate_eq]
    exact ((get (domain F.ε) 1 0 y).hasFDerivAt.comp_hasDerivAt x
      (LateSynthesis.horizontal_deriv w hr 0 s x)).differentiableAt
  exact Cost.unscaled hd' ((LateTime.ordinate_bound w hs x hy).trans he)
    ((LateTime.horizontal w hs x hr hy).trans he) hl

end Correction


section Assembly
variable {c₀ D α U V G : ℝ} {n₆ n₇ : ℕ}
  {ha : 0 < α} {h1 : α < 1}
  {g : WaveCone.Frozen F ha h1 f (mu (nextScale l)) K G (WaveAssembly.pair F ha h1 f)}
  {a : WaveTrace.Strip (duration c₀ f (nextScale l)) (q l) (2 * StripTimes.exponent α + 3) f}
  {z : ℝ → Space F 1}

/-- Treat the varying mode itself on the left and its deviation from the
normalized leading wave on the right by one estimate. -/
def selected (l f : ℝ) (z : ℝ → Space F 1) (v : Space F 1) (late : Bool) :=
  if late then error z (nextScale l) f v else z

theorem mode_bound (h : EarlyModes.Positive g D a z)
    {s : ℝ} (hs : s ∈ Icc a.start 0) (late : Bool)
    (hI : late = false → s ≤ -duration c₀ f (nextScale l))
    (hJ : late = true → -duration c₀ f (nextScale l) ≤ s) (hl : 0 < nextScale l) :
    ‖selected l f z (seed g 1) late s‖ ≤
      q l ^ (-(1/5):ℝ) * amplitude (nextScale l) f s + q l ^ D * join l c₀ f := by
  obtain ⟨_,_,_,_,_,hz⟩ := h
  cases late
  · exact (hz.early s ⟨hs.1,hI rfl⟩).trans
      (le_add_of_nonneg_left (mul_nonneg (Real.rpow_pos_of_pos (q_pos _) _).le
        (amplitude_pos hl _ _).le))
  exact hz.late s ⟨hJ rfl,hs.2⟩

theorem mode_identity (g : WaveCone.Frozen F ha h1 f (mu (nextScale l)) K G
      (WaveAssembly.pair F ha h1 f)) (z : ℝ → Space F 1) (s x y : ℝ) :
    (ell (selected l f z (seed g 1) true) s x y).re =
      (ell z s x y).re - amplitude (nextScale l) f s * WavePhase.first F (seed g 0) x y := by
  have he : WavePhase.first F (seed g 1) x y = WavePhase.first F (seed g 0) x y := by
    rw [← WaveAssembly.seed_lower g 1]; rfl
  simp only [selected,ite_eq_left,WaveVarying.error_eq,Complex.sub_re,
    ← Complex.ofReal_mul,Complex.ofReal_re,he]

variable {hp : 0 ≤ f} {he : F.ε ≤ 1/10}
    {W : WaveHigh.Series F he ha h1 f (mu (nextScale l)) hp (seed g 0)}
    {p : LateSpace.Params} {w : LateSpace.Space F p} {Y : ℝ → ℝ}

set_option maxHeartbeats 650000 in
theorem assembled (h : Budget l c₀ U D N n₆ n₇) (hd : Data l c₀ f n₆ n₇ p)
    (ha' : p.a = a.start) (hr : LateSynthesis.radiusOK p (f/16/2))
    (hw : ‖w‖ ≤ LateContraction.ball (q l))
    (hfrozen : StripWaveTail.Result (nextScale l) f N W)
    (hz : EarlyModes.Positive g D a z) (hs : s ∈ Icc a.start 0)
    (hY : Cost lam (2*epsilon l ^ 3) Y x) (hy : y ∈ bands F.ε) (hl : |lam| ≤ U)
    (late : Bool)
    (hI : late = false → s ≤ -duration c₀ f (nextScale l))
    (hJ : late = true → -duration c₀ f (nextScale l) ≤ s) :
    Cost lam (sumCost l c₀ f U D N n₆ n₇ (amplitude (nextScale l) f s))
      (fun u => Y u + (ell (selected l f z (seed g 1) late) s u y).re +
        (zeta W (nextScale l) s u y).re + LateTime.ordinate w s u y) x := by
  have hL := zero_lt_one.trans_le h.large
  have hf := a.data.frequency
  have hU := h.cost
  have hm := (two_mode (selected l f z (seed g 1) late) s x hy hl).mono
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mode_bound hz hs late hI hJ hL) zero_le_two) (by positivity))
  let t : Scale (q l) := ⟨s,(abs_le.mp a.data.duration).1.trans hs.1,hs.2⟩
  have ht := tail hfrozen hL hf t x hy hl
  have hs' : s ∈ Icc p.a 0 := ha'.symm ▸ hs
  exact ((hY.add hm).add ht).add (correction hd h hf hw hr hs' x hy hl)

end Assembly

section Assigned

open StripSpace StripSource StripMap FirstStretch Outer Scales
open ComparisonClock (Clock)
open TimeChange (freq clock)
open EarlyUniform (rate)
open LateContraction (ball)
open EarlyModes (strip)
open ComparisonProfiles (Windows)

variable {d : Parameters} {γ CV Cw c τ c₀ lo hi D U V : ℝ}
  {v : Family d.enlarge (time (d.L 0))}
  {hα : 0 < d.α} {h₁ : d.α < 1} {hd : StripData.Conclusions d.enlarge}
  {n m n₆ n₇ : ℕ} {st : Stage (a := d) v hα h₁ hd c C τ n}
  {I : Inputs st γ GevreyBump.ρ CV Cw}
  {b : Clock st c₀ lo hi f} {he : F.ε ≤ 1/10}
  (w : Waves F he b U D V N)

variable {i : d.enlarge.space} {p : LateSpace.Params}
  {Y Z : LevelGraph.Point → ℝ}

def Sum (i : d.enlarge.space) (z : LateSpace.Space F p) (Y Z : LevelGraph.Point → ℝ) :=
  ∀ t ∈ Icc (b.joining i) (time (d.L 0)), ∀ x, ∀ y ∈ bands F.ε,
    let r := clock (time (d.L 0)) (rate st i) t
    Z ((t,x),y) = Y ((t,x),y) + (ell (w.z i) r x y).re +
      (zeta w.tower (Scales.L (d.L 0) (n+1)) r x y).re + LateTime.ordinate z r x y

variable {z : LateSpace.Space F p}

include w in
theorem frequency {t : ℝ} (ht : t ∈ Icc (b.joining i) (time (d.L 0)))
    (hs : clock (time (d.L 0)) (rate st i) t ∈ Icc (-(duration c₀ f (Scales.L (d.L 0) (n+1)))) 0) :
    |freq f (time (d.L 0)) (st.frame i).g t| ≤ 1 + hi := by
  let a := strip b w.large w.coeff_pos w.lower i
  let r := clock (time (d.L 0)) (rate st i) t
  have hm : r ∈ Icc a.start 0 := ⟨a.data.join.1.trans hs.1,hs.2⟩
  have h := a.data.late r (a.data.join_late hs)
  have hr : |a.κ r - f| ≤ 1 :=
    ((le_add_of_nonneg_right (a.data.nonnegative _ hm)).trans h).trans
      (Real.rpow_le_one_of_one_le_of_nonpos (StripTimes.q_ge_one _) (by norm_num))
  have he : a.κ r = freq f (time (d.L 0)) (st.frame i).g t :=
    congrArg (freq f (time (d.L 0)) (st.frame i).g) ((b.join i).late.rescale.left ht)
  rw [← he,← sub_add_cancel (a.κ r) f]
  exact (abs_add_le _ _).trans (add_le_add hr ((abs_of_pos w.positive).trans_le b.frequency.2))

set_option maxHeartbeats 850000 in
theorem right (h : Budget (Scales.L (d.L 0) n) c₀ (1+hi) D N n₆ n₇)
    (hY : ComparisonSlow.Selection F m K I b i Y)
    (hh : Data (Scales.L (d.L 0) n) c₀ f n₆ n₇ p)
    (heq : p.a = (strip b w.large w.coeff_pos w.lower i).start)
    (hrad : LateSynthesis.radiusOK p (f/16/2))
    (hz : ‖z‖ ≤ ball (Q (d.L 0) (n+1))) (hZ : Sum w i z Y Z) :
    StripMatrixLate.Right F (seed w.g 0) (Scales.L (d.L 0) n) f (duration c₀ f (Scales.L (d.L 0) (n+1))) (b.joining i) (time (d.L 0)) (rate st i)
      (freq f (time (d.L 0)) (st.frame i).g) Z := by
  intro t ht hs x y hy r E
  let a := strip b w.large w.coeff_pos w.lower i
  let u := clock (time (d.L 0)) (rate st i) t
  have hu : u ∈ Icc a.start 0 := ⟨a.data.join.1.trans hs.1,hs.2⟩
  have hs' := slow hY (Icc_subset_Icc (b.join i).start.le le_rfl ht) x hy
  have hx := assembled h hh heq hrad hz
    w.frozen.tail (w.mode i) hu hs' hy (frequency w ht hs) true (by simp) (fun _ => hs.1)
  have he : E = (fun v => Y ((t,v),y) +
      (ell (selected (Scales.L (d.L 0) n) f (w.z i) (seed w.g 1) true) u v y).re +
      (zeta w.tower (Scales.L (d.L 0) (n+1)) u v y).re + LateTime.ordinate z u v y) := by
    funext v
    have hr : r = amplitude (nextScale (Scales.L (d.L 0) n)) f u := by rw [StripWave.amplitude_eq]
    dsimp only [E]
    erw [hZ t ht v y hy,mode_identity (l := Scales.L (d.L 0) n) w.g (w.z i) u v y,hr]
    exact (show ∀ a b c d r : ℝ, a+b+c+d-r = a+(b-r)+c+d by intros; ring)
      _ _ _ _ _
  rw [he]
  refine hx.pay.trans ((h.total w.positive (amplitude_pos w.large _ _).le
    (amplitude_le w.large w.positive hs.2)).trans ?_)
  rw [small,StripWave.amplitude_eq,← inv_pow]
  exact add_le_add le_rfl (half_le_self (sq_nonneg _))

set_option maxHeartbeats 850000 in
theorem windows (h : Budget (Scales.L (d.L 0) n) c₀ (1+hi) D N n₆ n₇)
    (hY : ComparisonSlow.Selection F m K I b i Y)
    (hh : Data (Scales.L (d.L 0) n) c₀ f n₆ n₇ p)
    (heq : p.a = (strip b w.large w.coeff_pos w.lower i).start)
    (hrad : LateSynthesis.radiusOK p (f/16/2))
    (hz : ‖z‖ ≤ ball (Q (d.L 0) (n+1))) (hZ : Sum w i z Y Z) :
    Windows F (Scales.L (d.L 0) n) f (duration c₀ f (Scales.L (d.L 0) (n+1))) (b.joining i) (time (d.L 0)) (rate st i) Z := by
  refine ⟨?_,seed w.g 0,w.frozen.normalized,?_⟩
  · intro t ht hs x y hy
    let a := strip b w.large w.coeff_pos w.lower i
    let u := clock (time (d.L 0)) (rate st i) t
    have hu : u ∈ Icc a.start 0 := ⟨hs.1,hs.2.trans a.data.join.2⟩
    have hs' := slow hY (Icc_subset_Icc (b.join i).start.le le_rfl ht) x hy
    have hs'' : Cost 0 (2 * epsilon (Scales.L (d.L 0) n) ^ 3) (fun v => Y ((t,v),y)) x :=
      ⟨hs'.diff,by simpa only [zero_mul,abs_zero,add_zero] using hs'.value⟩
    have hx := assembled h hh heq hrad hz
      w.frozen.tail (w.mode i) hu hs'' hy
      (by rw [abs_zero]; exact h.cost) false (fun _ => hs.2) (by simp)
    rw [hZ t ht x y hy]
    exact hx.value.trans (h.initial w.positive (amplitude_pos w.large _ _).le
      (amplitude_le w.large w.positive hu.2) (amplitude_mono w.large w.positive hs.2))
  · intro t ht hs x y hy
    have hx := right w h hY hh heq hrad hz hZ t ht hs x y hy
    simp only [StripWave.amplitude_eq,← inv_pow]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans hx

end Assigned


end Gsqg.ComparisonWindows

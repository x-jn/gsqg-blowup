module

public import Gsqg.SourceCouplingWindows
public import Gsqg.SourceQuadraticWindows
public import Gsqg.SourceCutoffPrice

@[expose] public section

/-!
# Charging T₁ and r₄ in the actual strip parameters

Only the normalized background moments enter the common constant.
The two time windows share one physical clock and one analytic
coefficient path. The cost of the direction in the background is
bounded using both directions in the contraction ball.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Gsqg.GraphFront
namespace Gsqg.SourceCouplingPrice

open SourceCouplingWindows
open SourceCouplingWindows.Background (Layer Both)
open SourceCouplingWindows.Background.Both
open SourceCoupling
open SourceMajorant
open Mixed (mixed)
open GraphLinear (Data)
open Weighted (Front both)
open LateSpace (Params Space)
open StripLinearLow (tiny)
open SourceQuadraticWindows (Physical Valid Interval cap expn)
open LateContraction (ball)
open LateSourceAggregate (Leading Residual baseI baseJ)
open StripTimes (nextScale q epsilon)
open EvolutionFrozen (scaleQ radius)

set_option maxHeartbeats 550000
set_option maxRecDepth 5000

variable {p : Params} {F : Front} {P P₀ : Data (both F)}
    {m K l c₀ f Λ B₀ : ℝ} {n₆ n₇ : ℕ} {lam shear : ℝ → ℝ}
    {d : Background p P}

def graphFactor (P : Data (both F)) (v : ℝ≥0∞) := (K₀ P + K₁ P) * (v*2)

def mixedFactor (P : Data (both F)) (v : ℝ≥0∞) :=
  mixedCost P * (v * 2 * v) + residualCost P * (v * v * v * 2)

def constant (P : Data (both F)) (m : ℝ) :=
  let v := ENNReal.ofReal m
  H P * v + energyCost P v + 2*graphFactor P v + mixedFactor P v

theorem finite (P : Data (both F)) (m : ℝ) : constant P m < ⊤ := by
  have hp := finite_constants P
  have hh := mixedCost_finite P
  have he := energyCost_lt (m := ENNReal.ofReal m) P ENNReal.ofReal_lt_top
  unfold constant graphFactor mixedFactor
  obtain ⟨h₀,h₁,h₂,_⟩ := hp
  obtain ⟨h₃,h₄⟩ := hh
  finiteness

theorem same (hα : P.α = P₀.α) (hc : P.c = P₀.c) (hε : P.ε = P₀.ε) (hp : P.p = P₀.p) :
    constant P m = constant P₀ m := by
  cases P
  cases P₀
  simp only at hα hc hε hp
  subst_vars
  rfl

def bound (P : Data (both F)) (m : ℝ) := (constant P m).toReal

theorem bound_eq (P : Data (both F)) (m : ℝ) :
    ENNReal.ofReal (bound P m) = constant P m := ENNReal.ofReal_toReal (finite P m).ne

theorem costs {v : ℝ≥0∞} (hv : v ≤ ENNReal.ofReal m) (hc : constant P m ≤ ENNReal.ofReal K) :
    H P * v ≤ ENNReal.ofReal K ∧ energyCost P v ≤ ENNReal.ofReal K ∧
    2*graphFactor P v ≤ ENNReal.ofReal K ∧ mixedFactor P v ≤ ENNReal.ofReal K := by
  have h : H P * v + energyCost P v + 2*graphFactor P v + mixedFactor P v ≤ ENNReal.ofReal K := by
    apply le_trans _ hc
    unfold constant energyCost graphFactor mixedFactor
    dsimp only
    gcongr
  exact ⟨le_self_add.trans (le_self_add.trans (le_self_add.trans h)),
    le_add_self.trans (le_self_add.trans (le_self_add.trans h)),
    le_add_self.trans (le_self_add.trans h),le_add_self.trans h⟩

def n (p : Params) := 200+2*p.n₇

def price (p : Params) := 4*p.Q^n p

def radiusBound (p : Params) := (p.L^78)⁻¹

theorem radius_pos (p : Params) : 0 < radiusBound p := by
  have := zero_lt_one.trans_le p.hL
  unfold radiusBound
  positivity

/-- These inequalities are uniform in the time-dependent graph data. -/
structure Rates (p : Params) (Λ m K : ℝ) : Prop where
  good : Valid p Λ
  large : 2 ≤ p.L
  charge : 8*K ≤ p.L
  density : 640*m ≤ p.L
  const : 64*K ≤ p.Q
  absorb : p.Q^(n p + 1) * tiny p.L ≤ 1

theorem rates (hc : 0 < c₀) (n₆ n₇ : ℕ) (Λ m K : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ {p : Params}, p.L = L →
      ∀ {f lam shear}, Physical p c₀ f Λ n₆ n₇ lam shear → Rates p Λ m K := by
  filter_upwards [SourceQuadraticWindows.valid hc n₆ n₇ Λ,
    eventually_ge_atTop (2:ℝ),eventually_ge_atTop (8*K),eventually_ge_atTop (640*m),
    EvolutionPhysical.tendsto_scale.eventually_ge_atTop (64*K),
    StripLinearLow.subpower (200+2*n₇+1) (by norm_num : (0:ℝ)<1/2)
      (by norm_num : (0:ℝ)<1/15)] with L h hL ha hb hc' hq
  intro p he f lam shear y
  refine ⟨h he y,he.symm ▸ hL,he.symm ▸ ha,he.symm ▸ hb,?_,?_⟩
  · rwa [y.scale,he]
  rw [n,y.seven,y.scale,he,tiny]
  refine (mul_le_mul_of_nonneg_right hq (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_one_iff]
  linarith

namespace Rates
variable (r : Rates p Λ m K)
include r

theorem width {s : ℝ} (hs : s ≤ -p.T) : D p 1 s ≤ p.ω*price p :=
  (show D p 1 s ≤ SourceQuadraticWindows.width p s from le_max_right _ _).trans
    ((r.good.early_width hs).trans_eq (mul_comm ..))

theorem tiny_scale : tiny p.L ≤ radiusBound p := by
  have hL := zero_lt_one.trans_le p.hL
  have ht : 0 < tiny p.L := Real.exp_pos _
  rw [radiusBound,← one_div,le_div_iff₀ (by positivity),mul_comm]
  refine (mul_le_mul_of_nonneg_right ?_ ht.le).trans r.absorb
  exact (pow_le_pow_left₀ hL.le r.good.base 78).trans
    (pow_le_pow_right₀ p.w.large (by unfold n; omega))

theorem tiny_76 : tiny p.L ≤ (p.L⁻¹)^76 := by
  rw [inv_pow]
  have hL := zero_lt_one.trans_le p.hL
  exact r.tiny_scale.trans ((inv_le_inv₀ (pow_pos hL _) (pow_pos hL _)).mpr
    (pow_le_pow_right₀ p.hL (by norm_num)))

theorem omega : p.ω ≤ tiny p.L := by
  have hh : 1 ≤ 64*p.Q^(2*expn p.n₇ Λ) :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ p.w.large)
  exact (le_mul_of_one_le_left p.w.omega.le hh).trans r.good.gap

theorem upper (s : ℝ) (hs : s ∈ Icc (-p.T) 0) :
    W p s ≤ 2*(p.L⁻¹)^78 := by
  rw [inv_pow,two_mul]
  have hr := p.w.rad hs.2
  have he : radius p.h p.r₀ 0 = radiusBound p := by simp [radius,r.good.amp,radiusBound]
  rw [he] at hr
  rw [W,StripLinearLow.weight,ite_eq_right (not_lt.mpr hs.1)]
  exact add_le_add hr (r.omega.trans r.tiny_scale)

theorem tail (s : ℝ) (hs : s ∈ Icc (-p.T) 0) : lateTail p s ≤ W p s := by
  have hL := zero_lt_one.trans_le p.hL
  have hp := inv_le_one_of_one_le₀ p.hL
  have he := (inv_le_inv₀ hL (by norm_num : (0:ℝ)<2)).mpr r.large
  have h₁ : p.L^2 * W p s ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (r.upper s hs) (sq_nonneg p.L)).trans ?_
    rw [show p.L^2 * (2*(p.L⁻¹)^78) = 2*(p.L⁻¹)^76 by field_simp]
    have hj := (pow_le_of_le_one (by positivity) hp (by norm_num : 76 ≠ 0)).trans he
    linarith
  rw [lateTail,sq (W p s),← mul_assoc]
  exact mul_le_of_le_one_left (weight_pos p s).le h₁

theorem size : 5*radiusBound p*m ≤ 1/128 := by
  have hp := zero_lt_one.trans_le p.hL
  have hh : 640*m ≤ p.L^78 := r.density.trans (le_self_pow₀ p.hL (by norm_num))
  have ht := pow_pos hp 78
  rw [radiusBound,mul_right_comm,← div_eq_mul_inv,div_le_div_iff₀ ht (by norm_num)]
  linarith

theorem initial : (eps p)^3 ≤ radiusBound p := by
  have ht : 0 < tiny p.L := Real.exp_pos _
  have h₁ := SourceQuadraticWindows.Valid.tiny_one p
  unfold eps
  rw [← pow_mul]
  exact (pow_le_of_le_one ht.le h₁ (by norm_num)).trans r.tiny_scale

theorem small_charge :
    64*K*p.Q^n p * tiny p.L ≤ 1 := by
  have hq := zero_lt_one.trans_le p.w.large
  have ht : 0 < tiny p.L := Real.exp_pos _
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right r.const
    (pow_nonneg hq.le _)) ht.le).trans ?_
  rw [← pow_succ']
  exact r.absorb

theorem constant_small (hK : 0 ≤ K) : 64*K*tiny p.L ≤ 1 := by
  have ht : 0 < tiny p.L := Real.exp_pos _
  exact (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ p.w.large)) ht.le).trans
      (r.small_charge)

theorem charge_join :
    128*K*p.Q^n p * p.ω ≤ tiny p.L := by
  have hq := zero_lt_one.trans_le p.w.large
  have he : 128*K*p.Q^n p ≤ 64*p.Q^(2*expn p.n₇ Λ) := by
    rw [show 128*K*p.Q^n p = 2*(64*K*p.Q^n p) by ring]
    refine (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 2)).trans
      (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 64) (pow_nonneg hq.le (2*expn p.n₇ Λ)))
    refine (mul_le_mul_of_nonneg_right r.const (pow_nonneg hq.le _)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ p.w.large (by unfold n expn; omega)
  exact (mul_le_mul_of_nonneg_right he p.w.omega.le).trans r.good.gap

theorem early (hK : 0 ≤ K) :
    ENNReal.ofReal K * earlyCost p (price p) ≤ ENNReal.ofReal (tiny p.L/8) := by
  have hq := zero_lt_one.trans_le p.w.large
  have ht : 0 < tiny p.L := Real.exp_pos _
  have he := eps_pos p
  have hw := p.w.omega
  have h₁ : eps p ≤ 1 :=
    pow_le_one₀ ht.le (SourceQuadraticWindows.Valid.tiny_one p)
  have h₂ : (eps p)^3 + p.ω + eps p*p.ω ≤ (tiny p.L)^2 + 2*p.ω := by
    have hg : (eps p)^3 ≤ eps p := pow_le_of_le_one he.le h₁ (by norm_num)
    have hh := mul_le_of_le_one_left hw.le h₁
    unfold eps at *
    linarith
  rw [earlyCost,earlySize,← ENNReal.ofReal_add (by positivity) hw.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul hK]
  apply ENNReal.ofReal_le_ofReal
  unfold price
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₂
    (by positivity : 0 ≤ 4*p.Q^n p)) hK).trans ?_
  have h₃ := mul_le_mul_of_nonneg_right (r.small_charge) ht.le
  linarith only [h₃,r.charge_join]

theorem mixed (hK : 0 ≤ K) (hl : p.L = nextScale l)
    (reserve : SourceCutoffPrice.Reserve p l) :
    scaleI p * ENNReal.ofReal K ≤ ENNReal.ofReal (baseI p) ∧
    scaleJ p * ENNReal.ofReal K ≤ ENNReal.ofReal (baseJ p / 2) := by
  have ht : 0 < tiny p.L := Real.exp_pos _
  have h₁ := SourceQuadraticWindows.Valid.tiny_one p
  have h₂ : 2*K*tiny p.L ≤ 1/2 := by
    linarith only [r.constant_small hK,mul_nonneg hK ht.le]
  have he : eps p = epsilon l := by rw [eps,hl,SourceCutoff.tiny_sq]
  have h₃ : tiny p.L ^ 5 ≤ tiny p.L * (tiny p.L)^2 := by
    rw [← pow_succ']
    exact pow_le_pow_of_le_one ht.le h₁ (by norm_num)
  have h₄ : (tiny p.L)⁻¹ * (2*(eps p)^3) * K ≤ epsilon l/2 := by
    rw [← he,eps,show (tiny p.L)⁻¹ * (2*((tiny p.L)^2)^3) * K = 2*K*(tiny p.L)^5
        by field_simp]
    refine (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 2*K)).trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)).trans_eq (by ring)
  have h₅ : 2*(eps p)^3*K ≤ epsilon l := by
    refine le_trans ?_ (h₄.trans (half_le_self (by rw [← he]; exact (eps_pos p).le)))
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left
      (by have := eps_pos p; positivity) ((one_le_inv₀ ht).mpr h₁)) hK
  have hi : epsilon l ≤ baseI p := by
    rw [baseI,LateSourceAggregate.early,hl]
    refine reserve.initial.trans ?_
    unfold epsilon
    gcongr
    norm_num
  have hj : epsilon l / 2 ≤ baseJ p / 2 := div_le_div_of_nonneg_right reserve.late (by norm_num)
  have h₆ : scaleI p = ENNReal.ofReal (2*(eps p)^3) := by
    rw [scaleI,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]
  have he' := eps_pos p
  constructor
  · rw [h₆,← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (h₅.trans hi)
  · rw [scaleJ,h₆,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (h₄.trans hj)

end Rates

/-- The estimates (st:masses), separating the two atoms and the tail.
There is no smallness premise on the joint majorant here. -/
structure Profiles (d : Background p P) (m : ℝ) (I : Set ℝ) (w t : ℝ → ℝ) where
  slow : Profile
  main : Profile
  tail : Profile
  inputs : ∀ s : Interval p, (s:ℝ) ∈ I → Inputs mixed (d.K s) (p.ρ s)
    (d.pair.x s).val (d.main s) (d.tail s) (ENNReal.ofReal ((eps p)^3))
      (ENNReal.ofReal (w s)) (ENNReal.ofReal (t s)) slow main tail
  mass : moment mixed (slow + main + tail) ≤ ENNReal.ofReal m

structure Masses (d : Background p P) (m : ℝ) where
  early : Profiles d m (Icc p.a (-p.T)) (fun _ => p.ω) (fun _ => eps p * p.ω)
  late : Profiles d m (Icc (-p.T) 0) (W p) (lateTail p)

namespace Profiles
variable {I : Set ℝ} {w t : ℝ → ℝ} (b : Profiles d m I w t)

theorem small (r : Rates p Λ m K) :
    ENNReal.ofReal (5*radiusBound p) * moment mixed (b.slow + b.main + b.tail) ≤ 1/128 := by
  have hr := radius_pos p
  refine (mul_le_mul_right b.mass _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact (ENNReal.ofReal_le_ofReal r.size).trans_eq (by rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat])

def layer (r : Rates p Λ m K)
    (hw : ∀ s ∈ I, 0 ≤ w s ∧ w s ≤ 2*radiusBound p)
    (ht : ∀ s ∈ I, t s ≤ w s) : d.Layer I w t where
  slow := b.slow
  main := b.main
  tail := b.tail
  inputs := b.inputs
  r := ENNReal.ofReal (5*radiusBound p)
  small := (b.small r).trans (by norm_num)
  amplitude s hs := by
    obtain ⟨hw₀,hw₁⟩ := hw s hs
    have he := eps_pos p
    refine (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (ht s hs))).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) hw₀,
      ← ENNReal.ofReal_add (by positivity) hw₀]
    exact ENNReal.ofReal_le_ofReal (by linarith [r.initial])

end Profiles

namespace Masses
variable (x : Masses d m) (r : Rates p Λ m K) (j : -p.T ∈ Icc p.a 0)

def windows (r : Rates p Λ m K) (j : -p.T ∈ Icc p.a 0) : d.Both where
  early := x.early.layer r
    (fun _ _ => ⟨p.w.omega.le,(r.omega.trans r.tiny_scale).trans
      (le_mul_of_one_le_left (radius_pos p).le (by norm_num))⟩)
    (fun _ _ => mul_le_of_le_one_left p.w.omega.le
      (pow_le_one₀ (Real.exp_pos _).le (SourceQuadraticWindows.Valid.tiny_one p)))
  late := x.late.layer r (fun s hs => ⟨(weight_pos p s).le,by
    have hu := r.upper s hs
    rwa [inv_pow] at hu⟩) r.tail
  join := j
  rate := by rw [r.good.rate]; exact inv_le_one_of_one_le₀ (one_le_pow₀ p.hL)
  two := r.large
  small := r.tiny_76
  upper := r.upper

theorem small : (x.windows r j).size ≤ 1/64 := by
  exact (add_le_add (x.early.small r) (x.late.small r)).trans (by
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_div])

theorem prices (hK : 0 ≤ K) (hc : constant P m ≤ ENNReal.ofReal K) :
    (x.windows r j).Prices (2*K) (price p) := by
  let c := x.windows r j
  have hm : moment mixed c.late.main ≤ ENNReal.ofReal m := by
    refine (moment_mono (f := x.late.main) ?_).trans x.late.mass
    refine Eventually.of_forall fun k => ?_
    simp only [Pi.add_apply]
    exact le_add_self.trans le_self_add
  have hm' : moment mixed c.late.profile ≤ ENNReal.ofReal m := x.late.mass
  have hm'' : moment mixed c.early.profile ≤ ENNReal.ofReal m := x.early.mass
  have he := costs hm' hc
  have hi := costs hm'' hc
  refine ⟨by positivity,?_,?_,?_,?_,fun _ hs => r.width hs.2⟩
  · exact (costs hm hc).1.trans (ENNReal.ofReal_le_ofReal (by linarith))
  · exact he.2.1.trans (ENNReal.ofReal_le_ofReal (by linarith [r.charge]))
  · have ho : graphCost c.late 2 = 2*graphFactor P (moment mixed c.late.profile) := by
      unfold graphCost graphFactor
      ac_rfl
    rw [show 2*K/2 = K by ring]
    exact ho.le.trans he.2.2.1
  · have ho : graphCost c.early (earlyCost p (price p)) =
        graphFactor P (moment mixed c.early.profile) * earlyCost p (price p) := by
      unfold graphCost graphFactor
      ac_rfl
    exact ho.le.trans ((mul_le_mul_left
      ((le_mul_of_one_le_left' (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans hi.2.2.1)
        _).trans (r.early hK))

theorem mixed_bounds (hK : 0 ≤ K) (hc : constant P m ≤ ENNReal.ofReal K)
    (hl : p.L = nextScale l) (reserve : SourceCutoffPrice.Reserve p l) :
    scaleI p * mixedPrice (x.windows r j).early ≤ ENNReal.ofReal (baseI p) ∧
    scaleJ p * mixedPrice (x.windows r j).late ≤ ENNReal.ofReal (baseJ p / 2) := by
  have hi := (costs x.early.mass hc).2.2.2
  have he := (costs x.late.mass hc).2.2.2
  exact ⟨(mul_le_mul_right hi _).trans (r.mixed hK hl reserve).1,
    (mul_le_mul_right he _).trans (r.mixed hK hl reserve).2⟩

end Masses

theorem weight_bound (h : Valid p Λ) (w : Physical p c₀ f Λ n₆ n₇ lam shear)
    (hf : f ≤ B₀) (hd : ∀ s : Interval p, d.l s = lam s) (s : Interval p) :
    d.weightCost s ≤ ENNReal.ofReal (cap B₀ p.L) := by
  rw [Background.weightCost,hd,← ENNReal.ofReal_mul (amp_pos (p := p))]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (h.bounded w.slab hf s))
  have hpos := SourceQuadraticWindows.positive w.slab s
  exact mul_le_mul (le_max_right _ _) (max_le (le_add_of_nonneg_right hpos.le)
    (le_add_of_nonneg_left zero_le_one)) (le_max_of_le_left zero_le_one)
    (SourceQuadraticWindows.width_pos p s).le

/-- Both terms with the actual graph inputs and clock. All smallness
thresholds are chosen before the slab, the varying cutoff, the
background functions and the direction in the closed ball. -/
theorem actual (hc : 0 < c₀) (n₆ n₇ : ℕ) (Λ B₀ : ℝ)
    (P₀ : Data (both F)) (hp : P₀.p = Weighted.p F) (m : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ {p : Params}, p.L = nextScale l →
      ∀ {f : ℝ}, f ≤ B₀ → ∀ {lam shear : ℝ → ℝ},
      Physical p c₀ f Λ n₆ n₇ lam shear →
      ∀ (P : Data (both F)), P.α = P₀.α → P.c = P₀.c → P.ε = P₀.ε → P.p = P₀.p →
      ∀ (d : Background p P), (∀ s : Interval p, d.l s = lam s) →
        Masses d m →
        (∃ N, MixedPath d N ∧ Residual p lam (rhs N)) ∧
        (∀ u v : Space F p, ‖u‖ ≤ ball p.Q → ‖v‖ ≤ ball p.Q →
          ∃ N, Represents mixed (d.tangent (u-v)).diff N ∧
            Leading p lam (rhs N) (2*bound P₀ m) ‖u-v‖ (direction (u-v))) := by
  let K := bound P₀ m
  have hK : 0 ≤ K := ENNReal.toReal_nonneg
  have hl : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num)
  filter_upwards [hl.eventually (rates hc n₆ n₇ Λ m K),SourceCutoffPrice.reserve,
    SourceQuadraticWindows.budget B₀ (K := 0) le_rfl] with l hr hres hb
  intro p hL f hf lam shear hw P hα hc' hε hP d he x
  have hQ : p.Q = q l := by rw [hw.scale,hL]; rfl
  have hC : constant P m ≤ ENNReal.ofReal K := by
    unfold K
    rw [same hα hc' hε hP,bound_eq]
  have r := hr hL hw
  have j := hw.slab.join
  let c := x.windows r j
  have hs : c.size ≤ 1/64 := x.small r j
  obtain ⟨hi,hj⟩ := x.mixed_bounds r j hK hC hL (hres p hQ hL)
  refine ⟨c.r₄ (hs.trans (by norm_num)) hi hj lam,?_⟩
  intro u v hu hv
  have hnorm : ‖u-v‖ ≤ 2 * ball (q l) := by
    rw [← hQ,two_mul]
    exact (norm_sub_le u v).trans (add_le_add hu hv)
  have hsmall : cap B₀ p.L * ‖u-v‖ ≤ 1/64 := by
    rw [hL]
    exact (hb (norm_nonneg _) hnorm).small
  have hcost : ENNReal.ofReal (cap B₀ p.L) * ENNReal.ofReal ‖u-v‖ ≤ 1/64 := by
    rw [← ENNReal.ofReal_mul (by unfold cap; positivity)]
    refine (ENNReal.ofReal_le_ofReal hsmall).trans_eq ?_
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  exact c.T₁ (u-v) (hP.trans hp) (x.prices r j hK hC)
    (weight_bound r.good hw hf he) ((add_le_add hs hcost).trans (by
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_div])) lam

end Gsqg.SourceCouplingPrice

module

public import Gsqg.SourceQuadraticLift
public import Gsqg.LateOfRaw
public import Gsqg.SourceCouplingPath
public import Gsqg.StripWaveAssembly

@[expose] public section

/-!
# The two time windows for the quadratic source

Lemma 5.8, term T₃. The difference gains a factor equal to the sum of
the radii of the two perturbations. This permits charging the full C¹
norm even in the energy estimate. First form the residual on the whole
closed interval. Then remove the zero output and reuse one frequency
majorant on both sides of the joining time.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Gsqg.GraphFront Topology
namespace Gsqg.SourceQuadraticWindows
open Weighted (Front both)
open Mixed (mixed)
open VerticalJet (Jet)
open GraphLinear (Data)
open GraphLinearJet (space)
open GraphRemainder (kernelCost polynomial changes envelopeInput)
open SourceMajorant (Profile Scaled moment)
open SourceQuadratic (Inputs charge weightedSup)
open SourceCutoff (Mass massCost Prices)
open Wiener (analytic bracket)
open LateSpace (Params Space raw)
open StripLinearLow (weight second slot tiny)
open StripLinearSplit (denom val)
open StripTimes (nextScale q)
open EvolutionPhysical (Slab)

set_option maxRecDepth 5000
set_option maxHeartbeats 600000

variable {F : Front} {p : Params} {a b c D : ℝ} {U V M : Profile}

section Path
variable {T : Type*} [TopologicalSpace T] [SecondCountableTopology T] [Nonempty T]
    {R Y : T → ℝ} {E : Set ℝ} [CompactSpace E] {P : T → Data E}

theorem path_meas (z : SourceQuadratic.Path mixed P) (Y R : T → ℝ) :
    AEMeasurable (weightedSup Y R z.jetPath) mixed := by
  obtain ⟨d,hd⟩ := Push.countable_weights (fun t => (Y t)⁻¹) R
  unfold weightedSup
  simp_rw [hd]
  refine AEMeasurable.iSup fun i => ?_
  exact (z.integrable (d i)).norm.aemeasurable.ennreal_ofReal.fun_mul
    (show Continuous (Push.radiusWeight ((Y (d i))⁻¹) (R (d i))) by
      unfold Push.radiusWeight; exact ENNReal.continuous_ofReal.comp (by fun_prop)).aemeasurable

omit [SecondCountableTopology T] [Nonempty T] in
theorem point {k : ℝ} (z : SourceQuadratic.Path mixed P) (t : T)
    (hy : 0 < Y t) (hb : 0 ≤ b)
    (h : weightedSup Y R z.jetPath k = ENNReal.ofReal b) :
    Real.exp (R t * |k|) * ‖z.coeff k t‖ ≤ Y t * b := by
  have hh := le_iSup (fun s => ENNReal.ofReal (z.jetPath k s) *
    Push.radiusWeight (Y s)⁻¹ (R s) k) t
  change _ ≤ weightedSup Y R z.jetPath k at hh
  rw [h,Push.radiusWeight,← ENNReal.ofReal_mul (show 0 ≤ z.jetPath k t from norm_nonneg (z.coeff k t))] at hh
  have he : ‖z.coeff k t‖ * ((Y t)⁻¹ * Real.exp (R t * |k|)) ≤ b :=
    (ENNReal.ofReal_le_ofReal_iff hb).mp hh
  rw [show ‖z.coeff k t‖ * ((Y t)⁻¹ * Real.exp (R t * |k|)) =
      (Real.exp (R t * |k|) * ‖z.coeff k t‖) / Y t by rw [div_eq_mul_inv]; ring,
    div_le_iff₀ hy] at he
  exact he.trans_eq (mul_comm ..)

def price (B : Data E) (D : ℝ) :=
  (ENNReal.ofReal D * (kernelCost B * polynomial 4) * 2).toReal

omit [CompactSpace E] in
theorem price_eq (B : Data E) (D : ℝ) :
    ENNReal.ofReal (price B D) = ENNReal.ofReal D * (kernelCost B * polynomial 4) * 2 := by
  have h := KernelSeries.factor_finite B.α B.c (GraphRemainder.profile B)
  have hp := GraphRemainder.polynomial_lt 4
  unfold price
  rw [ENNReal.ofReal_toReal]
  unfold kernelCost
  finiteness

variable [CompactSpace T] [T2Space T]

theorem path (d : Inputs mixed P) (hε : ∀ t, (P t).ε = d.base.ε)
    (hD : 1 ≤ D) (hl : ∀ t, 1 ≤ D*(P t).L)
    (hr : ∀ t, 0 ≤ R t) (hy : ∀ t, 0 < Y t)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : bracket mixed 0 U ≤ 1/32)
    (hU : ∀ t, Scaled mixed (R t) (envelopeInput (P t) (d.x t) (d.u t) (d.v t)) 1 U)
    (hV : ∀ t, Scaled mixed (R t) (changes (P t) (d.u t) (d.v t))
      (ENNReal.ofReal (Y t)) (charge V))
    (hM : ∀ t, Scaled mixed (R t) (KernelSeries.density (P t).L (d.u t-d.v t).val)
      (ENNReal.ofReal (Y t)) (charge M))
    (hv : Measurable V) (hm : Measurable M)
    (hva : moment mixed V ≤ ENNReal.ofReal a) (hmb : moment mixed M ≤ ENNReal.ofReal b) :
    ∃ z : SourceQuadratic.Path mixed P, z.x = d.x ∧ z.u = d.u ∧ z.v = d.v ∧
      Integrable z.coeff mixed ∧ ∃ g : ℝ → ℝ, Mass g (price d.base D * a * b) ∧
        ∀ᵐ k ∂mixed, k ≠ 0 → ∀ t, Real.exp (R t * |k|) * ‖z.coeff k t‖ ≤ (Y t)^2 * g k := by
  have hμ : GraphFrequency.StripMeasure mixed := Or.inl rfl
  obtain ⟨z,hx,hu,hv',_,hi⟩ := d.exists_path hμ hr hs hU
  have hcost (t) : kernelCost (P t) * polynomial 4 * ENNReal.ofReal (Y t) *
      ENNReal.ofReal (Y t) ≤ ENNReal.ofReal (Y t ^ 2) * (kernelCost d.base * polynomial 4) := by
    rw [(SourceQuadratic.fixed_cost (d.hα t) (d.hc t) (d.hp t) (hε t)).2,
      ENNReal.ofReal_pow (hy t).le,pow_two]
    exact le_of_eq (by ac_rfl)
  have he (t) := (SourceQuadratic.identify (P t) (z.x t) (z.u t) (z.v t) hμ (hr t)
    (by rw [hx,hu,hv']; exact (SourceQuadratic.same_time (hU t)).trans hs)
    (z.integrable t) (z.identity t)).2
  simp only [hx,hu,hv'] at he
  have hh := SourceQuadratic.convolution_estimate (F := z.jetPath) hμ hD
    (fun t => (P t).scale) hl hr (fun t => pow_pos (hy t) 2) hcost hs hV hU hM
    (fun t => by
      filter_upwards [he t] with k hk
      change ENNReal.ofReal ‖z.coeff k t‖ * _ ≤ _
      rw [ofReal_norm]
      exact hk)
  rw [SourceQuadratic.bracket_charge hv,SourceQuadratic.bracket_charge hm] at hh
  have hp : 0 ≤ price d.base D := ENNReal.toReal_nonneg
  have hbound := hh.trans (mul_le_mul_right
    (mul_le_mul' (mul_le_mul_right hva 2) hmb) _)
  have hbound' : moment mixed (weightedSup (fun t => Y t ^ 2) R z.jetPath) ≤
      ENNReal.ofReal (price d.base D * a * b) := by
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul hp,price_eq]
    exact hbound.trans_eq (by ac_rfl)
  obtain ⟨g,hg,hg'⟩ := real_control (by positivity) (path_meas ..) hbound'
  refine ⟨z,hx,hu,hv',hi,g,hg,?_⟩
  filter_upwards [hg'] with k hk
  exact fun hne t => point z t (pow_pos (hy t) 2) (hg.pos k) (hk hne)

end Path



section Inputs
open LateContraction (jet jet_point jet_nonneg jet_mass)

def width (p : Params) (s : ℝ) :=
  max (denom p.Q p.μ p.T p.h p.r₀ p.ω p.n₇ 0 s) (denom p.Q p.μ p.T p.h p.r₀ p.ω p.n₇ 1 s)

theorem width_pos (p : Params) (s : ℝ) : 0 < width p s :=
  (p.w.denom_pos _ _).trans_le (le_max_left _ _)

def input (z : Space F p) (k : ℝ) := jet z 0 k + jet z 1 k

theorem input_nonneg (z : Space F p) (k : ℝ) : 0 ≤ input z k :=
  (jet_mass z).pos k

theorem input_meas (z : Space F p) : AEMeasurable (input z) mixed :=
  (LateSpace.fi_meas z 0).fun_add (LateSpace.fi_meas z 1)

theorem input_bound (z : Space F p) (k : ℝ) (s : Interval p) :
    Real.exp (p.ρ s * |k|) * ‖raw z k s‖ ≤ width p s * input z k := by
  rw [VerticalJet.norm_eq_sum,Fin.sum_univ_two,input,mul_add,mul_add]
  exact add_le_add ((jet_point z 0 k s.property).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (jet_nonneg z 0 k)))
    ((jet_point z 1 k s.property).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (jet_nonneg z 1 k)))

def majorant (z : Space F p) : Profile :=
  (input_meas z).ennreal_ofReal.mk (fun k => ENNReal.ofReal (input z k))

theorem majorant_eq (z : Space F p) :
    majorant z =ᵐ[mixed] fun k => ENNReal.ofReal (input z k) :=
  (input_meas z).ennreal_ofReal.ae_eq_mk.symm

theorem majorant_mass (z : Space F p) :
    moment mixed (majorant z) ≤ ENNReal.ofReal ‖z‖ :=
  bound_moment (jet_mass z) (majorant_eq z)

theorem majorant_meas (z : Space F p) : Measurable (majorant z) :=
  (input_meas z).ennreal_ofReal.measurable_mk

theorem majorant_pair (u v : Space F p) :
    moment mixed (majorant u + majorant v) ≤ ENNReal.ofReal (‖u‖+‖v‖) := by
  rw [SourceMajorant.moment_add (majorant_meas u),
    ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact add_le_add (majorant_mass u) (majorant_mass v)


def scale (p : Params) (l s : ℝ) := width p s * (1+l)

theorem scale_pos (s : ℝ) (hl : 0 ≤ a) : 0 < scale p a s :=
  mul_pos (width_pos p s) (by positivity)

theorem changes_scale (u v : Space F p) {P : Data (both F)} (s : Interval p) :
    Scaled mixed (p.ρ s)
      (changes P (toSpace u P.L P.scale s) (toSpace v P.L P.scale s))
      (ENNReal.ofReal (scale p P.L s)) (charge (majorant u+majorant v)) := by
  let f := fun k => ‖(toSpace u P.L P.scale s).val k‖ₑ +
    ‖(toSpace v P.L P.scale s).val k‖ₑ
  have hf : Measurable f :=
    (toSpace u P.L P.scale s).property.1.measurable.eNorm.add
      (toSpace v P.L P.scale s).property.1.measurable.eNorm
  have hp := P.scale
  rw [scale,ENNReal.ofReal_mul (width_pos p s).le]
  have he : changes P (toSpace u P.L P.scale s) (toSpace v P.L P.scale s) =
      fun k => f k * (1+Wiener.horizontal P.L k) := by
    funext k
    simp only [changes,Pi.add_apply,KernelSeries.density,f,add_mul]
  rw [he]
  refine SourceQuadratic.with_horizontal f (le_add_of_nonneg_right hp) hp
    (le_add_of_nonneg_left zero_le_one) hf ((majorant_meas u).add (majorant_meas v)) ?_
  filter_upwards [majorant_eq u,majorant_eq v,toSpace_ae u,toSpace_ae v] with k hu hv hx hy
  simp only [f,hx,hy,Pi.add_apply,hu,hv,analytic,mul_add,← ofReal_norm]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,← ENNReal.ofReal_mul (width_pos p s).le,
    ← ENNReal.ofReal_mul (width_pos p s).le]
  exact add_le_add (ENNReal.ofReal_le_ofReal (input_bound u k s))
    (ENNReal.ofReal_le_ofReal (input_bound v k s))

theorem difference_scale (u v : Space F p) (L : ℝ) (hL : 0 ≤ L) (s : Interval p) :
    Scaled mixed (p.ρ s)
      (KernelSeries.density L (toSpace u L hL s - toSpace v L hL s).val)
      (ENNReal.ofReal (scale p L s)) (charge (majorant (u-v))) := by
  rw [scale,ENNReal.ofReal_mul (width_pos p s).le]
  refine SourceQuadratic.with_horizontal
    (fun k => ‖(toSpace u L hL s - toSpace v L hL s).val k‖ₑ)
    (le_add_of_nonneg_right hL) hL (le_add_of_nonneg_left zero_le_one)
    (toSpace u L hL s - toSpace v L hL s).property.1.measurable.eNorm (majorant_meas _) ?_
  filter_upwards [majorant_eq (u-v),LateSpace.raw_sub u v,toSpace_ae u,toSpace_ae v]
    with k hm hh hx hy
  rw [Submodule.coe_sub,Pi.sub_apply,hx,hy,← hh,hm,analytic,← ofReal_norm,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,← ENNReal.ofReal_mul (width_pos p s).le]
  exact ENNReal.ofReal_le_ofReal (input_bound (u-v) k s)

end Inputs


section Rates
open LateContraction (ball)
open EvolutionFrozen (radius radius_pos scaleQ)
variable {f Λ B L Q ω U₀ s t r e h c₀ l : ℝ} {n₆ n₇ : ℕ}
  {lam shear : ℝ → ℝ}

def cap (B L : ℝ) := 16 * (2+|B|)^2 * L^400

theorem cap_large (B : ℝ) (hl : 1 ≤ L) : 4 ≤ cap B L := by
  have h : 1 ≤ 2 + |B| := by linarith [abs_nonneg B]
  have e : 4 ≤ 16 * (2+|B|)^2 := by linarith [one_le_pow₀ (n := 2) h]
  exact e.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl))

def expn (n₇ : ℕ) (Λ : ℝ) := 200+2*n₇+⌈Λ⌉₊

/-- The joining radius is exponentially smaller than all the powers
needed by either slot, including the cost of the large early scale. -/
theorem joint_small (hc : 0 < c₀) (n : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ h > 0,
      64 * scaleQ L ^ n * radius h (L^78)⁻¹ (-(c₀*L/h)) ≤ tiny L := by
  have hpow : Tendsto (fun L : ℝ => L^(1/15:ℝ) / L) atTop (nhds 0) := by
    refine (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<14/15)).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    rw [show (-(14/15) : ℝ) = 1/15-1 by norm_num,Real.rpow_sub hL,Real.rpow_one]
  filter_upwards [eventually_ge_atTop (1:ℝ),EvolutionPhysical.tendsto_scale.eventually_ge_atTop 64,
    StripLinearLow.subpower (n+1) (by positivity : 0 < c₀/2) (by norm_num : (0:ℝ)<1),
    hpow.eventually (gt_mem_nhds hc)] with L hl hq hsub hr
  intro h hh
  have hL := zero_lt_one.trans_le hl
  have hq' : 0 < scaleQ L := Real.exp_pos _
  have he : h * -(c₀*L/h) = -(c₀*L) := by field_simp
  rw [Real.rpow_one] at hsub
  have ham : 64 * scaleQ L^n ≤ Real.exp (c₀/2*L) :=
    (mul_le_mul_of_nonneg_right hq (pow_nonneg hq'.le n)).trans
      (by rw [mul_comm,← pow_succ]; exact hsub)
  have hr' := (div_lt_iff₀ hL).mp hr
  rw [radius,he,tiny,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right (by positivity)
      (inv_le_one_of_one_le₀ (one_le_pow₀ hl))).trans ham) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith

/-- Conditions involving the fixed powers of Q and the physical clocks. -/
structure Physical (p : Params) (c₀ f Λ : ℝ) (n₆ n₇ : ℕ) (lam shear : ℝ → ℝ) : Prop where
  slab : Slab p.a p.T p.Q Λ f lam shear
  scale : p.Q = scaleQ p.L
  rate : p.μ = (p.L^40)⁻¹
  amplitude : p.r₀ = (p.L^78)⁻¹
  root : p.δ = tiny p.L
  start : p.T = c₀*p.L/p.h
  positive : 0 < p.h
  six : p.n₆ = n₆
  seven : p.n₇ = n₇

/-- Concretely, the parameters used by the late Banach space satisfy
the clock identities with no additional scale assumptions. -/
theorem physical_params {a T h : ℝ} (s : Slab a T (q l) Λ f lam shear)
    (hh : 0 < h) (hT : 0 < T) (he : T = c₀*nextScale l/h) (hl : 1 ≤ nextScale l)
    {ω : ℝ} (w : StripLinearSplit.Weights (q l) ((nextScale l)^40)⁻¹ T h
      ((nextScale l)^78)⁻¹ ω (tiny (nextScale l)) n₆ n₇) :
    Physical (Params.physical s w hl hT) c₀ f Λ n₆ n₇ lam shear :=
  ⟨s,rfl,rfl,rfl,rfl,he,hh,rfl,rfl⟩

structure Valid (p : Params) (Λ : ℝ) : Prop where
  base : p.L ≤ p.Q
  rate : p.μ = (p.L^40)⁻¹
  amp : p.r₀ = (p.L^78)⁻¹
  root : p.δ = tiny p.L
  gap : 64 * p.Q^(2 * expn p.n₇ Λ) * p.ω ≤ tiny p.L

theorem valid (hc : 0 < c₀) (n₆ n₇ : ℕ) (Λ : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ {p : Params}, p.L = L →
      ∀ {f lam shear}, Physical p c₀ f Λ n₆ n₇ lam shear → Valid p Λ := by
  filter_upwards [joint_small hc (2 * expn n₇ Λ + n₆),eventually_gt_atTop (0:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with L hgap hL hlog
  intro p h f lam shear y
  refine ⟨?_,y.rate,y.amplitude,y.root,?_⟩
  · rw [y.scale,h,show scaleQ L = Real.exp (Real.log L ^ 2) from rfl,
      ← Real.log_le_log_iff hL (Real.exp_pos _),Real.log_exp]
    nlinarith
  rw [p.w.endpoint,y.six,y.seven,y.start,y.amplitude,y.scale,h,
    ← mul_assoc,mul_assoc (64:ℝ),← pow_add]
  exact hgap p.h y.positive

namespace Valid
variable (y : Valid p Λ)

theorem tiny_one (p : Params) : tiny p.L ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (Real.rpow_nonneg (zero_le_one.trans p.hL) _)) (by norm_num))

include y

theorem omega : p.ω ≤ 1 := by
  have hh : 1 ≤ 64 * p.Q^(2*expn p.n₇ Λ) :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ p.w.large)
  exact (le_mul_of_one_le_left p.w.omega.le hh).trans (y.gap.trans (tiny_one p))

theorem join : 8 * p.Q^(4*p.n₇) * p.ω ≤ tiny p.L := by
  have hq := zero_lt_one.trans_le p.w.large
  refine le_trans (mul_le_mul_of_nonneg_right ?_ p.w.omega.le) y.gap
  exact mul_le_mul (by norm_num) (pow_le_pow_right₀ p.w.large (by unfold expn; omega))
    (by positivity) (by norm_num)

theorem μ_bound {i : ℕ} (hi : i ≤ 1) : (p.μ^(3+2*i))⁻¹ ≤ p.L^200 := by
  rw [y.rate,inv_pow,inv_inv,← pow_mul]
  exact pow_le_pow_right₀ p.hL (by omega)

theorem late_width {s : ℝ} (hs : -p.T ≤ s) :
    width p s ≤ weight p.T p.h p.r₀ p.ω s * p.L^200 + 2 * p.Q^(2*p.n₇) * p.ω := by
  let w := weight p.T p.h p.r₀ p.ω s
  let r := radius p.h p.r₀ s
  let e := radius p.h p.r₀ (-p.T)
  have hw : 0 < w := p.w.omega.trans_le (p.w.low s)
  have hr : 0 < r := radius_pos p.w.amp _ _
  have he : 0 < e := radius_pos p.w.amp _ _
  have hq := zero_lt_one.trans_le p.w.large
  have h₀ : e ≤ p.ω := by
    rw [p.w.endpoint]
    exact le_mul_of_one_le_left he.le (one_le_pow₀ p.w.large)
  have hr' : e ≤ r := p.w.rad hs
  have hrw : w * e ≤ 2 * p.ω * r := by
    have he' : w = r + p.ω := ite_eq_right (not_lt.mpr hs)
    rw [he',add_mul]
    nlinarith only [mul_le_mul_of_nonneg_left h₀ hr.le,
      mul_le_mul_of_nonneg_left hr' p.w.omega.le]
  have hb (i : ℕ) (hi : i ≤ 1) :
      denom p.Q p.μ p.T p.h p.r₀ p.ω p.n₇ i s ≤
      w * p.L^200 + 2 * p.Q^(2*p.n₇) * p.ω := by
    rw [denom,ite_eq_right (not_lt.mpr hs),slot,mul_add]
    refine add_le_add (mul_le_mul_of_nonneg_left (y.μ_bound hi) hw.le) ?_
    change w * (p.Q^((1+i)*p.n₇) * e / r) ≤ _
    rw [← mul_div_assoc,div_le_iff₀ hr,mul_left_comm w]
    refine (mul_le_mul (pow_le_pow_right₀ p.w.large
      (Nat.mul_le_mul_right p.n₇ (show 1+i ≤ 2 by omega))) hrw (by positivity)
      (by positivity)).trans_eq ?_
    ring
  exact max_le (hb 0 zero_le_one) (hb 1 le_rfl)


theorem late_square {s : ℝ} (hs : -p.T ≤ s) :
    width p s ^ 2 ≤ 2 * p.L^400 * second p.T p.h p.r₀ p.ω p.δ s := by
  let w := weight p.T p.h p.r₀ p.ω s
  have hw : p.ω ≤ w := p.w.low s
  have hp := p.w.omega
  have hL := p.hL
  have hW : 0 < w := hp.trans_le hw
  have hT : 0 < tiny p.L := Real.exp_pos _
  have h : 2 * (2 * p.Q^(2*p.n₇) * p.ω)^2 ≤ tiny p.L * w := by
    refine le_trans ?_ (mul_le_mul y.join hw hp.le hT.le)
    rw [mul_pow,mul_pow,← pow_mul,show 2*p.n₇*2 = 4*p.n₇ by omega]
    exact le_of_eq (by ring)
  have h₁ : 2 * (w*p.L^200)^2 = 2 * p.L^400 * w^2 := by
    rw [mul_pow,← pow_mul]
    norm_num
    ring
  have h₂ : 1 ≤ 2*p.L^400 :=
    one_le_mul_of_one_le_of_one_le one_le_two (one_le_pow₀ hL)
  rw [second,y.root,mul_add (2*p.L^400),← h₁]
  refine (pow_le_pow_left₀ (width_pos p s).le (y.late_width hs) 2).trans ?_
  refine le_trans ?_ (add_le_add le_rfl
    (h.trans (le_mul_of_one_le_left (mul_nonneg hT.le hW.le) h₂)))
  change (w*p.L^200 + 2*p.Q^(2*p.n₇)*p.ω)^2 ≤ _
  rw [← mul_add]
  exact add_sq_le

theorem slot_floor {i : ℕ} {s : ℝ} :
    1 ≤ slot p.Q p.μ p.T p.h p.r₀ p.n₇ i s := by
  have hq := zero_lt_one.trans_le p.w.large
  have hr := radius_pos p.w.amp p.h s
  have he := radius_pos p.w.amp p.h (-p.T)
  rw [slot,y.rate,inv_pow,inv_inv]
  exact (one_le_pow₀ (one_le_pow₀ p.hL)).trans (le_add_of_nonneg_right (by positivity))

theorem upper_second {s : ℝ} (hs : s ∈ Icc (-p.T) 0) :
    second p.T p.h p.r₀ p.ω p.δ s ≤ 4 := by
  have h : p.r₀ ≤ 1 := y.amp.trans_le (inv_le_one_of_one_le₀ (one_le_pow₀ p.hL))
  have hr : radius p.h p.r₀ s ≤ 1 := (p.w.rad hs.2).trans (by simpa [radius] using h)
  refine (p.w.square s hs).trans ?_
  have hp := p.w.amp
  exact (mul_le_of_le_one_right (by positivity) hr).trans
    (mul_le_of_le_one_right (by norm_num) h)

theorem early_width {s : ℝ} (hs : s ≤ -p.T) :
    width p s ≤ 4 * p.Q^(200+2*p.n₇) * p.ω := by
  have hp := p.w.omega
  have hq := zero_lt_one.trans_le p.w.large
  have hL := zero_lt_one.trans_le p.hL
  have hx : p.Q^(2*p.n₇) ≤ p.Q^(200+2*p.n₇) :=
    pow_le_pow_right₀ p.w.large (by omega)
  rcases hs.eq_or_lt with he|he
  · have hl : p.L^200 ≤ p.Q^(200+2*p.n₇) :=
      (pow_le_pow_left₀ hL.le y.base 200).trans (pow_le_pow_right₀ p.w.large (by omega))
    refine (y.late_width he.ge).trans ?_
    refine (add_le_add (mul_le_mul (p.w.high hs) hl (by positivity) (by positivity))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ)≤2))
        hp.le)).trans_eq ?_
    ring
  have hb (i : ℕ) (hi : i ≤ 1) :
      denom p.Q p.μ p.T p.h p.r₀ p.ω p.n₇ i s ≤ 4*p.Q^(200+2*p.n₇)*p.ω := by
    rw [denom,weight,ite_eq_left he,ite_eq_left he,mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hp.le
    exact (pow_le_pow_right₀ p.w.large (Nat.mul_le_mul_right p.n₇
      (show 1+i ≤ 2 by omega))).trans (hx.trans
      (le_mul_of_one_le_left (by positivity) (by norm_num)))
  exact max_le (hb 0 zero_le_one) (hb 1 le_rfl)

variable (w : Slab p.a p.T p.Q Λ f lam shear)
include w

theorem early {s : ℝ} (hs : s ∈ Icc p.a (-p.T)) :
    scale p (lam s) s ^ 2 ≤ tiny p.L * p.ω := by
  have hp := p.w.omega
  have hq := zero_lt_one.trans_le p.w.large
  have ht : s ∈ Icc p.a 0 := ⟨hs.1,hs.2.trans w.join.2⟩
  have hl : 0 < lam s := w.final_pos.trans_le (w.anti ht
    (right_mem_Icc.mpr w.start_neg.le) ht.2)
  have hl' : lam s ≤ p.Q ^ Λ := (le_add_of_nonneg_right (w.nonnegative s ht)).trans
    (EvolutionSelected.upper w.start_neg w.lip.choose_spec.continuousOn
      w.lipB.choose_spec.continuousOn w.derivative s ht)
  have h : 1+lam s ≤ 2 * p.Q^⌈Λ⌉₊ := by
    rw [two_mul]
    refine add_le_add (one_le_pow₀ p.w.large) (hl'.trans ?_)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le p.w.large (Nat.le_ceil Λ)
  have he : scale p (lam s) s ≤ 8 * p.Q^expn p.n₇ Λ * p.ω := by
    refine (mul_le_mul (y.early_width hs.2) h (by positivity) (by positivity)).trans_eq ?_
    rw [expn,pow_add]
    ring
  refine (pow_le_pow_left₀ (scale_pos (p := p) s hl.le).le he 2).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right y.gap hp.le)
  rw [mul_pow,mul_pow,← pow_mul,mul_comm 2 (expn _ _)]
  exact le_of_eq (by ring)

theorem late {s : ℝ} (hf : f ≤ B) (hs : s ∈ Icc (-p.T) 0) :
    scale p (lam s) s ^ 2 ≤ cap B p.L * second p.T p.h p.r₀ p.ω p.δ s := by
  have ht : s ∈ Icc p.a 0 := ⟨w.join.1.trans hs.1,hs.2⟩
  have hl : 0 < lam s := w.final_pos.trans_le (w.anti ht
    (right_mem_Icc.mpr w.start_neg.le) ht.2)
  have hl' : 1+lam s ≤ 2+|B| := by
    have h : p.Q ^ (-(1/2):ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
      p.w.large (by norm_num)
    linarith only [w.late s (w.join_late hs), w.nonnegative s ht,h,
      le_abs_self (lam s-f),hf,le_abs_self B]
  have hsec := (sq_nonneg _).trans (y.late_square hs.1)
  rw [scale,mul_pow]
  refine (mul_le_mul (y.late_square hs.1) (pow_le_pow_left₀ (by positivity) hl' 2)
    (sq_nonneg _) hsec).trans ?_
  rw [cap,show 16 * (2+|B|)^2 * p.L^400 * second p.T p.h p.r₀ p.ω p.δ s =
      8 * (2 * p.L^400 * second p.T p.h p.r₀ p.ω p.δ s * (2+|B|)^2) by ring]
  exact le_mul_of_one_le_left (mul_nonneg hsec (by positivity)) (by norm_num)

theorem bounded (hf : f ≤ B) (s : Interval p) : scale p (lam s) s ≤ cap B p.L := by
  have hb := cap_large B p.hL
  have hp : 0 ≤ cap B p.L := by linarith
  refine le_of_sq_le_sq ?_ hp
  rcases le_total (s:ℝ) (-p.T) with hs|hs
  · exact (y.early w ⟨s.property.1,hs⟩).trans
      (((mul_le_of_le_one_left p.w.omega.le (tiny_one p)).trans y.omega).trans
        (one_le_pow₀ (by linarith)))
  exact (y.late w hf ⟨hs,s.property.2⟩).trans
    ((mul_le_mul_of_nonneg_left ((y.upper_second ⟨hs,s.property.2⟩).trans hb)
      hp).trans_eq (sq _).symm)

end Valid


structure Budget (B L K a : ℝ) : Prop where
  small : cap B L * a ≤ 1/64
  jets : 2*cap B L*K*a ≤ (L^70)⁻¹/16
  early : K*a ≤ 1/16

theorem budget (B : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    ∀ᶠ l : ℝ in atTop, ∀ {a : ℝ}, 0 ≤ a → a ≤ 2*ball (q l) →
      Budget B (nextScale l) K a := by
  let C := 128 * 16 * (2+|B|)^2 * (1+K)
  have ht : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num)
  filter_upwards [ht.eventually_ge_atTop 1,eventually_gt_atTop (0:ℝ),
    StripTimes.power_absorbed C ((5/4:ℝ)*470) (by norm_num : (0:ℝ) < 1/7)]
    with l hl hp h
  intro a ha hle
  let L := nextScale l
  have hL : 1 ≤ L := hl
  have hL' := zero_lt_one.trans_le hL
  have hq := StripTimes.q_pos l
  have hcap : 1 ≤ cap B L := by linarith [cap_large B hL]
  have hcap' : 0 < cap B L := zero_lt_one.trans_le hcap
  have h₀ : C * L^470 ≤ q l ^ (1/7:ℝ) := by
    rw [Real.rpow_mul hp.le,show (470:ℝ) = ↑(470:ℕ) by norm_num,Real.rpow_natCast] at h
    exact h
  have h₁ : 64*cap B L*(1+K)*a*L^70 ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity))
      (by positivity)).trans ?_
    have hg := mul_le_mul_of_nonneg_right h₀
      (show 0 ≤ ball (q l) from (Real.rpow_pos_of_pos hq _).le)
    have he : q l ^ (1/7:ℝ) * ball (q l) = 1 := by
      rw [ball,Real.rpow_neg hq.le,mul_inv_cancel₀ (Real.rpow_pos_of_pos hq _).ne']
    rw [he] at hg
    refine le_trans (le_of_eq ?_) hg
    unfold C cap
    ring
  have h₂ : 64*cap B L*(1+K)*a ≤ 1 :=
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL)).trans h₁
  have h₃ : 64*cap B L*a ≤ 1 :=
    (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hK)) ha).trans h₂
  have h₄ : 64*cap B L*K*a*L^70 ≤ 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)) ha)
      (by positivity)).trans h₁
  constructor
  · change cap B L*a ≤ _
    linarith only [h₃]
  · change 2*cap B L*K*a ≤ (L^70)⁻¹/16
    rw [le_div_iff₀ (by norm_num),← one_div,le_div_iff₀ (by positivity)]
    linarith only [h₄]
  · have hh : 64*K*a ≤ 1 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul (le_mul_of_one_le_right (by norm_num) hcap)
        (le_add_of_nonneg_left zero_le_one) hK (by positivity)) ha).trans h₂
    linarith only [hh]

end Rates


section Residual
open SourceCoupling (atScale Family Represents)
open LateContraction (ball)
variable {f Λ B c₀ : ℝ} {lam shear : ℝ → ℝ} {n₆ n₇ : ℕ}

def freqs (p : Params) (lam : ℝ → ℝ) (s : Interval p) := lam s

structure Background (F : Front) (p : Params) (lam : ℝ → ℝ) where
  x : Family mixed (both F) (freqs p lam)
  cont : ∀ k, Continuous fun s => (x s).val k
  small : ∃ A : Profile, bracket mixed 0 A ≤ 1/64 ∧
    ∀ s : Interval p, Scaled mixed (p.ρ s) (KernelSeries.density (lam s) (x s).val) 1 A

variable (w : Slab p.a p.T p.Q Λ f lam shear)

theorem lower (w : Slab p.a p.T p.Q Λ f lam shear) (s : Interval p) :
    f ≤ lam s :=
  w.final ▸ w.anti s.property (right_mem_Icc.mpr w.start_neg.le) s.property.2

theorem positive (w : Slab p.a p.T p.Q Λ f lam shear) (s : Interval p) :
    0 < lam s :=
  w.frequency.trans_le (lower w s)

def profile (w : Slab p.a p.T p.Q Λ f lam shear) (P : Data (both F))
    (s : Interval p) := atScale P (lam s) (positive w s).le


/-- Use exactly the three inputs of the T₁ estimate. The time-dependent
weights may use different formulas on the two closed windows. -/
def Background.of_terms (w : Slab p.a p.T p.Q Λ f lam shear) (P : Data (both F))
    (x : Family mixed (both F) (freqs p lam))
    (hc : ∀ k, Continuous fun s => (x s).val k)
    {b l y : Interval p → ℝ → Jet (both F) 1}
    {e u t : Interval p → ℝ≥0∞} {r : ℝ≥0∞}
    (hx : ∀ s, (x s).val = b s + l s + y s)
    (hi : ∀ s : Interval p, SourceCoupling.Inputs mixed (profile w P s)
      (p.ρ s) (b s) (l s) (y s) (e s) (u s) (t s) U V M)
    (hr : ∀ s, e s + u s + t s ≤ r)
    (hs : r * moment mixed (U+V+M) ≤ 1/64) : Background F p lam where
  x := x
  cont := hc
  small := by
    have hm := (hi (Classical.arbitrary _)).joint.right
    refine ⟨r • (U+V+M),?_,?_⟩
    · have hm' : Measurable (r • (U+V+M)) := measurable_const.fun_mul hm
      refine (SourceMajorant.moment_zero_bound hm').trans ?_
      rw [SourceMajorant.moment_scale r hm]
      exact hs
    intro s
    rw [hx]
    exact ((hi s).joint.relax (hr s) hm (ae_of_all _ fun _ => le_rfl)).unit

def prepare (w : Slab p.a p.T p.Q Λ f lam shear) (P : Data (both F))
    (x : Background F p lam) (u v : Space F p) : Inputs mixed (profile w P) where
  base := P
  hp _ := rfl
  hα _ := rfl
  hc _ := rfl
  hχ _ := rfl
  hL := continuousOn_iff_continuous_domRestrict.mp w.lip.choose_spec.continuousOn
  x := x.x
  u s := toSpace u (lam s) (positive w s).le s
  v s := toSpace v (lam s) (positive w s).le s
  hx := x.cont
  hu := toSpace_cont u (freqs p lam) (fun s => (positive w s).le)
  hv := toSpace_cont v (freqs p lam) (fun s => (positive w s).le)

def residual (w : Slab p.a p.T p.Q Λ f lam shear) (P : Data (both F))
    (x : Background F p lam) (u v : Space F p) (s : Interval p) (r : ℝ) (y : both F) (j : ℕ) :=
  GraphRemainder.residualTerm (profile w P s) (x.x s)
    (toSpace u (lam s) (positive w s).le s) (toSpace v (lam s) (positive w s).le s) j r y

theorem envelope_eq (P : Data (both F)) (x u v : space mixed P.L (both F)) :
    envelopeInput P x u v = KernelSeries.density P.L x.val + changes P u v :=
  add_assoc _ _ _

/-- The frequency envelope is assembled before the power series,
using just the norm of the input ball for its perturbation part. -/
theorem full_envelope (w : Slab p.a p.T p.Q Λ f lam shear)
    (h : Valid p Λ) (hf : f ≤ B) (P : Data (both F))
    (x : Background F p lam) (u v : Space F p)
    (ha : cap B p.L * (‖u‖+‖v‖) ≤ 1/64) :
    ∃ U : Profile, bracket mixed 0 U ≤ 1/32 ∧
      ∀ s : Interval p, Scaled mixed (p.ρ s)
        (envelopeInput (profile w P s) (x.x s)
          (toSpace u (lam s) (positive w s).le s)
          (toSpace v (lam s) (positive w s).le s)) 1 U := by
  obtain ⟨A,hA,hx⟩ := x.small
  have hC : 0 ≤ cap B p.L := by linarith [cap_large B p.hL]
  have hg (s : Interval p) := changes_scale u v (P := profile w P s) s
  have hb : bracket mixed 0 A + ENNReal.ofReal (cap B p.L) *
      moment mixed (majorant u + majorant v) ≤ 1/32 := by
    refine (add_le_add hA (mul_le_mul_right (majorant_pair u v) _)).trans ?_
    rw [← ENNReal.ofReal_mul hC]
    refine (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ha)).trans ?_
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_div]
  obtain ⟨U,hU,hs⟩ := SourceQuadratic.common_envelope (T := Interval p)
    (R := fun s : Interval p => p.ρ s) (W := fun s : Interval p => scale p (lam s) s)
    _ _ hx hg (fun s => ENNReal.ofReal_le_ofReal (h.bounded w hf s))
    (hx (Classical.arbitrary _)).right ((majorant_meas u).add (majorant_meas v)) hb
  refine ⟨U,hU,fun s => ?_⟩
  exact (congrArg (fun F => Scaled mixed (p.ρ s) F 1 U)
    (envelope_eq (profile w P s) (x.x s) (toSpace u (lam s) (positive w s).le s)
      (toSpace v (lam s) (positive w s).le s))).mpr (hs s)

abbrev Coeff (F : Front) (p : Params) := ℝ → C(Interval p,Jet (both F) 1)

theorem whole_path (w : Slab p.a p.T p.Q Λ f lam shear)
    (h : Valid p Λ) (hf : f ≤ B) (P : Data (both F))
    (x : Background F p lam) (u v : Space F p)
    (hD : 1 ≤ D) (hlo : 1 ≤ D*f)
    (pay : Budget B p.L (price P D) (‖u‖+‖v‖)) :
    ∃ z : Coeff F p, Represents mixed (residual w P x u v) z ∧
      ∃ g : ℝ → ℝ, Mass g (price P D * (‖u‖+‖v‖) * ‖u-v‖) ∧
      ∀ᵐ k ∂mixed, k ≠ 0 → ∀ s : Interval p, Real.exp (p.ρ s * |k|) * ‖z k s‖ ≤
        scale p (lam s) s ^ 2 * g k := by
  obtain ⟨U,hs,hU⟩ := full_envelope w h hf P x u v pay.small
  have hl (s : Interval p) : 1 ≤ D * lam s :=
    hlo.trans (mul_le_mul_of_nonneg_left (lower w s) (zero_le_one.trans hD))
  have hr (s : Interval p) : 0 ≤ p.ρ s :=
    (p.radius _ ⟨p.ha.1.trans s.property.1,s.property.2⟩).1
  let d := prepare w P x u v
  obtain ⟨z,hx,hu,hv,hi,hg⟩ := path (T := Interval p) (Y := fun s : Interval p => scale p (lam s) s)
    (R := fun s : Interval p => p.ρ s) d (fun _ => rfl) hD hl hr
    (fun s => scale_pos s (positive w s).le)
    (add_nonneg (norm_nonneg u) (norm_nonneg v)) (norm_nonneg (u-v)) hs hU
    (fun s => changes_scale u v (P := profile w P s) s)
    (fun s => difference_scale u v (lam s) (positive w s).le s)
    ((majorant_meas u).add (majorant_meas v)) (majorant_meas _)
    (majorant_pair u v) (majorant_mass _)
  refine ⟨z.coeff,⟨hi,z.integrable,?_⟩,hg⟩
  intro s r y
  have e := z.identity s r y
  rw [hx,hu,hv] at e
  exact e


def restrictTime (p : Params) (t : ℝ) : Interval p :=
  ⟨max p.a (min t 0),le_max_left _ _,max_le p.ha.2 (min_le_right _ _)⟩

theorem restrictTime_eq {t : ℝ} (ht : t ∈ Icc p.a 0) : restrictTime p t = ⟨t,ht⟩ :=
  Subtype.ext (by simp [restrictTime,min_eq_left ht.2,max_eq_right ht.1])

/-- The zero output is suppressed only after forming the full product.
The extension merely supplies values outside the actual time domain. -/
def source (z : Coeff F p) (k t : ℝ) : LateSpace.J F :=
  if k = 0 then 0 else z k (restrictTime p t)

theorem zero_source (z : Coeff F p) (t : ℝ) : source z 0 t = 0 := by simp [source]

theorem continuous_source (z : Coeff F p) (k : ℝ) : Continuous (source z k) := by
  unfold source
  by_cases hk : k = 0
  · simp [hk]
    exact continuous_const
  have ht : Continuous (restrictTime p) :=
    (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _
  simpa only [hk,↓reduceIte] using! (z k).continuous.comp ht

structure Output (p : Params) (lam : ℝ → ℝ) (z : Coeff F p) (d : ℝ) (v j e : ℝ → ℝ) : Prop where
  energy : Mass v ((p.L^70)⁻¹*d/16)
  jets : Mass (fun k => j k + j k) (d/16)
  early : Mass e (tiny p.L*d/16)
  raw : ∀ᵐ k ∂mixed, k ≠ 0 →
    StripLinearLow.Raw p.Q p.μ p.a p.T p.h p.r₀ p.ω p.δ |k|
      (v k) (e k) lam p.ρ (source z k) 0 ∧
    StripLinearSplit.SourceJets p.Q p.μ p.T p.h p.r₀ p.ω p.δ |k|
      (j k) (j k) p.n₇ p.ρ (source z k) 0

variable {z : Coeff F p} {v j e x₀ : ℝ → ℝ} {d : ℝ}

theorem Output.difference (H : Output p lam z d v j e)
    (hd : 0 ≤ d) (hx : ∀ k, 0 ≤ x₀ k) :
    LateContraction.Difference p.L 1 d x₀ v j j e := by
  refine LateContraction.Difference.of_mass
    (g := v) (increase H.energy (by
      exact div_le_self (by positivity) (by norm_num))) ?_
    (increase H.jets (by linarith)) (increase H.early
      (div_le_self (mul_nonneg (Real.exp_pos _).le hd) (by norm_num)))
  exact ae_of_all _ (fun k => le_add_of_nonneg_left
    (mul_nonneg zero_le_one (add_nonneg (hx _) (hx _))))

theorem output (w : Slab p.a p.T p.Q Λ f lam shear)
    (h : Valid p Λ) (hf : f ≤ B)
    {K a : ℝ} (pay : Budget B p.L K a) (hd : 0 ≤ d)
    (g : ℝ → ℝ) (hg : Mass g (K*a*d))
    (hb : ∀ᵐ k ∂mixed, k ≠ 0 → ∀ s : Interval p, Real.exp (p.ρ s * |k|) * ‖z k s‖ ≤
        scale p (lam s) s ^ 2 * g k) :
    Output p lam z d (fun k => (2*cap B p.L)*g k) (fun k => cap B p.L * g k)
      (fun k => tiny p.L*g k) := by
  have hc : 0 ≤ cap B p.L := by linarith [cap_large B p.hL]
  have ht : 0 < tiny p.L := Real.exp_pos _
  have h₀ := hg.scale (show 0 ≤ 2*cap B p.L by positivity)
  have he : 2*cap B p.L * (K*a*d) ≤ (p.L^70)⁻¹*d/16 := by
    linarith only [mul_le_mul_of_nonneg_right pay.jets hd]
  refine ⟨increase h₀ he,?_,?_,?_⟩
  · simp_rw [← two_mul,← mul_assoc]
    exact increase h₀ (he.trans (div_le_div_of_nonneg_right
      (mul_le_of_le_one_left hd (inv_le_one_of_one_le₀ (one_le_pow₀ p.hL))) (by norm_num)))
  · refine increase (hg.scale ht.le) ?_
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right pay.early hd) ht.le]
  filter_upwards [hb] with k hk
  intro hne
  have hp := hg.pos k
  have hearly (s : ℝ) (hs : s ∈ Icc p.a (-p.T)) :
      Real.exp (p.ρ s*|k|) * ‖source z k s‖ ≤ p.ω * (tiny p.L * g k) := by
    have hs' : s ∈ Icc p.a 0 := ⟨hs.1,hs.2.trans w.join.2⟩
    rw [source,ite_eq_right hne,restrictTime_eq hs']
    refine (hk hne ⟨s,hs'⟩).trans ?_
    exact (mul_le_mul_of_nonneg_right (h.early w hs) hp).trans_eq (by ring)
  have hlate (s : ℝ) (hs : s ∈ Icc (-p.T) 0) :
      Real.exp (p.ρ s * |k|) * ‖source z k s‖ ≤
      second p.T p.h p.r₀ p.ω p.δ s * (cap B p.L * g k) := by
    have hs' : s ∈ Icc p.a 0 := ⟨w.join.1.trans hs.1,hs.2⟩
    rw [source,ite_eq_right hne,restrictTime_eq hs']
    refine (hk hne ⟨s,hs'⟩).trans ?_
    exact (mul_le_mul_of_nonneg_right (h.late w hf hs) hp).trans_eq (by ring)
  have hj (s : ℝ) (hs : s ∈ Icc (-p.T) 0) (i : Fin 2) :
      Real.exp (p.ρ s * |k|) * val i (source z k s) ≤
      second p.T p.h p.r₀ p.ω p.δ s * slot p.Q p.μ p.T p.h p.r₀ p.n₇ i.val s *
        (cap B p.L * g k) := by
    have hn := (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)).trans (hlate s hs)
    refine (mul_le_mul_of_nonneg_left (VerticalJet.norm_coord_le _ _ i _) (Real.exp_pos _).le).trans
      ((hlate s hs).trans ?_)
    rw [mul_right_comm]
    exact le_mul_of_one_le_right hn h.slot_floor
  have H : StripLinearSplit.SourceJets p.Q p.μ p.T p.h p.r₀ p.ω p.δ |k|
      (cap B p.L * g k) (cap B p.L * g k) p.n₇ p.ρ (source z k) 0 := by
    refine ⟨by positivity,by positivity,?_,?_⟩
    · intro s hs
      simp only [Pi.zero_apply,norm_zero,mul_zero,add_zero]
      exact hj s hs 0
    · exact fun s hs => hj s hs 1
  refine ⟨⟨by positivity,by positivity,(continuous_source z k).aestronglyMeasurable,
    aestronglyMeasurable_zero,?_,?_,p.n₇,cap B p.L*g k,cap B p.L*g k,fun s hs =>
      ⟨H.bound₀ s hs,H.bound₁ s hs⟩⟩,H⟩
  · intro s hs
    simp only [Pi.zero_apply,norm_zero,mul_zero,add_zero]
    exact hearly s hs
  intro s hs
  simp only [Pi.zero_apply,norm_zero,mul_zero,add_zero]
  refine (mul_le_mul_of_nonneg_left (SourceCutoff.weighted_le (source z k s))
    (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (hlate s hs) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)


def energy (z : Space F p) :=
  LateContraction.energy p.Q p.a p.T p.h p.r₀ p.ω p.ρ (raw z)

/-- The constants can be selected before the truncation radius or
the time-dependent scale. The prices depend on α, c and the front. -/
theorem same_price (P P₀ : Data (both F)) (hα : P.α = P₀.α) (hc : P.c = P₀.c)
    (hp : P.p = P₀.p) (D : ℝ) : price P D = price P₀ D := by
  have he : GraphRemainder.profile P = GraphRemainder.profile P₀ := by
    funext t
    rw [GraphRemainder.profile,GraphRemainder.profile,hp]
  rw [price,price,kernelCost,kernelCost,hα,hc,he]

/-- T₃ in Lemma 5.8 and the corresponding input to Proposition 5.9.
The two bounds of the raw linear solver use the same coefficient path.
The factor 1/16 in each component leaves room to sum the other sources. -/
theorem actual (hc : 0 < c₀) (n₆ n₇ : ℕ) (Λ : ℝ) (P₀ : Data (both F))
    {lo : ℝ} (hlo : 0 < lo) (B : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ {p : Params}, p.L = nextScale l →
      ∀ {f : ℝ}, f ∈ Icc lo B → ∀ {lam shear : ℝ → ℝ},
      ∀ (y : Physical p c₀ f Λ n₆ n₇ lam shear),
      ∀ (P : Data (both F)), P.α = P₀.α → P.c = P₀.c → P.p = P₀.p →
      ∀ (x : Background F p lam) (u v : Space F p),
      ‖u‖ ≤ ball p.Q → ‖v‖ ≤ ball p.Q →
      ∃ z : Coeff F p, Represents mixed (residual y.slab P x u v) z ∧
        ∃ v' j e : ℝ → ℝ, Output p lam z ‖u-v‖ v' j e ∧
          LateContraction.Difference p.L 1 ‖u-v‖ (energy (u-v)) v' j j e := by
  let D := 1+lo⁻¹
  have hD : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  have hl : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num)
  filter_upwards [hl.eventually (valid hc n₆ n₇ Λ),
    budget B (K := price P₀ D) ENNReal.toReal_nonneg] with l hg hbudget
  intro p hp f hf lam shear y P hα hc' hP x u v hu hv
  have hy := hg hp y
  have h₁ : 1 ≤ D * f :=
    (inv_mul_cancel₀ hlo.ne').symm.trans_le
      (mul_le_mul (le_add_of_nonneg_left zero_le_one) hf.1 hlo.le (zero_le_one.trans hD))
  have pay : Budget B p.L (price P D) (‖u‖+‖v‖) := by
    rw [same_price P P₀ hα hc' hP,hp]
    apply hbudget (by positivity)
    rw [two_mul,show q l = p.Q by rw [y.scale,hp]; rfl]
    exact add_le_add hu hv
  obtain ⟨z,hz,g,hg',hb⟩ := whole_path y.slab hy hf.2 P x u v hD h₁ pay
  have h := output y.slab hy hf.2 pay (norm_nonneg (u-v)) g hg' hb
  exact ⟨z,hz,_,_,_,h,h.difference (norm_nonneg _) (LateContraction.energy_nonneg (u-v))⟩

end Residual
end Gsqg.SourceQuadraticWindows

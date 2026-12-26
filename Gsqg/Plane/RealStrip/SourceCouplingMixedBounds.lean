module

public import Gsqg.SourceCouplingInputs
public import Gsqg.Plane.RealStrip.SourceCouplingWindows

@[expose] public section

/-!
# Separate bounds on the inputs of the mixed source

In the comparison with zero exterior fields, put the same correction
in the wave on both sides. The small joint envelope pays for the series.
The two distinguished factors have separate envelopes, so that the
factor ε³ from the slow graph survives in the final bound.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Gsqg.GraphFront
namespace Gsqg.Plane.RealStrip.SourceCouplingMixed

open Weighted (Front both)
open GraphLinear (Data)
open Mixed (mixed)
open LateSpace (Params)
open Correction (Space)
open LateContraction (ball)
open SourceCoupling (TimeData two_inputs envelope_size scaled_add)
open SourceMajorant (Scaled Profile moment moment_add moment_scale moment_zero_bound)
open KernelSeries (density measurable_density)
open Wiener (bracket)
open Gsqg.SourceCouplingWindows (Background eps eps_pos W weight_pos)
open Gsqg.Plane.RealStrip.SourceCouplingWindows (charge_size)
open Gsqg.Plane.RealStrip.SourceCouplingWindows.Background (tangent tangent_charge)
open Gsqg.SourceCouplingPrice (Rates Masses)
open Gsqg.SourceQuadraticWindows (Interval Physical Valid expn width width_pos)

set_option maxHeartbeats 700000
set_option maxRecDepth 5500

variable {F : Front} {p : Params} {P : Data (both F)} {d : Background p P}
    {m Λ f c₀ B : ℝ} {n₆ n₇ : ℕ} {lam shear : ℝ → ℝ}

/-- The common correction is included in the second distinguished input. -/
def inputs (d : Background p P) (g : Space F p) : TimeData mixed P d.l where
  nonneg := d.pair.nonneg
  scale := d.pair.scale
  x := d.pair.x
  z s := d.pair.z s + (tangent d g).z s
  hx := d.pair.hx
  hz k := (d.pair.hz k).add ((tangent d g).hz k)

private theorem width_bound (h : Valid p Λ) (s : ℝ) :
    width p s ≤ W p s * (4 * p.Q^(200+2*p.n₇)) := by
  have hw := weight_pos p s
  have hq := zero_lt_one.trans_le p.w.large
  rcases le_total s (-p.T) with hs | hs
  · rw [mul_comm (W p s)]
    exact (h.early_width hs).trans (mul_le_mul_of_nonneg_left (p.w.low s) (by positivity))
  have hL : p.L^200 ≤ p.Q^(200+2*p.n₇) :=
    (pow_le_pow_left₀ (zero_le_one.trans p.hL) h.base 200).trans
      (pow_le_pow_right₀ p.w.large (by omega))
  have hn : p.Q^(2*p.n₇) ≤ p.Q^(200+2*p.n₇) :=
    pow_le_pow_right₀ p.w.large (by omega)
  refine (h.late_width hs).trans ((add_le_add
    (mul_le_mul_of_nonneg_left hL hw.le)
    (mul_le_mul (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 2))
      (show p.ω ≤ W p s from p.w.low s) p.w.omega.le (by positivity))).trans ?_)
  linarith only [mul_nonneg hw.le (pow_nonneg hq.le (200+2*p.n₇))]

/-- Divide by the linear weight before taking a time supremum, including
at the common endpoint. The remaining factor is polynomial in Q. -/
theorem weighted_cost (h : Valid p Λ) (w : Physical p c₀ f Λ n₆ n₇ lam shear)
    (hd : ∀ s : Interval p, d.l s = lam s) (s : Interval p) :
    d.weightCost s ≤ ENNReal.ofReal (W p s) * ENNReal.ofReal (4 * p.Q^expn p.n₇ Λ) := by
  have hl : lam s ≤ p.Q ^ Λ :=
    (le_add_of_nonneg_right (w.slab.nonnegative s s.property)).trans
      (EvolutionSelected.upper w.slab.start_neg w.slab.lip.choose_spec.continuousOn
        w.slab.lipB.choose_spec.continuousOn w.slab.derivative s s.property)
  have hmax : max 1 (lam s) ≤ p.Q^⌈Λ⌉₊ := by
    refine max_le (one_le_pow₀ p.w.large) (hl.trans ?_)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le p.w.large (Nat.le_ceil Λ)
  rw [Gsqg.SourceCouplingWindows.Background.weightCost,hd,
    ← ENNReal.ofReal_mul (Gsqg.SourceCouplingWindows.amp_pos (p := p)),
    ← ENNReal.ofReal_mul (weight_pos p s).le]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul
    ((le_max_right _ _).trans (width_bound h s)) hmax
    (le_max_of_le_left zero_le_one)
    ((width_pos p s).le.trans (width_bound h s))).trans_eq ?_)
  rw [expn,pow_add p.Q (200+2*p.n₇) ⌈Λ⌉₊]
  ring

section Profiles

variable (c : d.Both)

def profile : Profile := c.early.profile + c.late.profile

theorem profile_meas : Measurable (profile c) := c.early_meas.add c.late_meas

private theorem separate (s : Interval p) :
    Scaled mixed (p.ρ s) (density (d.l s) (d.pair.x s).val)
        (ENNReal.ofReal ((eps p)^3)) (profile c) ∧
    Scaled mixed (p.ρ s) (density (d.l s) (d.pair.z s).val)
        (ENNReal.ofReal (W p s) * 2) (profile c) := by
  rw [d.wave s]
  rcases le_total (s:ℝ) (-p.T) with hs | hs
  · obtain ⟨hx,hz⟩ := two_inputs (c.early.inputs s ⟨s.property.1,hs⟩)
    have he : eps p ≤ 1 :=
      pow_le_one₀ (Real.exp_pos _).le (Gsqg.SourceQuadraticWindows.Valid.tiny_one p)
    have hw : eps p * p.ω ≤ W p s :=
      (mul_le_of_le_one_left p.w.omega.le he).trans (p.w.low s)
    refine ⟨hx.relax le_rfl (profile_meas c) (Eventually.of_forall fun _ => le_self_add),
      hz.relax ?_ (profile_meas c) (Eventually.of_forall fun _ => le_self_add)⟩
    rw [mul_two]
    exact add_le_add (ENNReal.ofReal_le_ofReal (p.w.low s)) (ENNReal.ofReal_le_ofReal hw)
  · have ht : (s:ℝ) ∈ Icc (-p.T) 0 := ⟨hs,s.property.2⟩
    obtain ⟨hx,hz⟩ := two_inputs (c.late.inputs s ht)
    refine ⟨hx.relax le_rfl (profile_meas c) (Eventually.of_forall fun _ => le_add_self),
      hz.relax ?_ (profile_meas c) (Eventually.of_forall fun _ => le_add_self)⟩
    rw [mul_two]
    exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal (c.tail_le s ht))

theorem profile_bound (x : Masses d m) (r : Rates p Λ m 0)
    (hj : -p.T ∈ Icc p.a 0) (hm : 0 ≤ m) :
    moment mixed (profile (x.windows r hj)) ≤ ENNReal.ofReal (2*m) := by
  rw [profile,moment_add (x.windows r hj).early_meas,two_mul,ENNReal.ofReal_add hm hm]
  exact add_le_add x.early.mass x.late.mass

theorem slow (hm : moment mixed (profile c) ≤ ENNReal.ofReal (2*m)) :
    ∃ X, bracket mixed 0 X ≤ ENNReal.ofReal ((eps p)^3 * (2*m)) ∧
      ∀ s : Interval p, Scaled mixed (p.ρ s) (density (d.l s) (d.pair.x s).val) 1 X := by
  refine ⟨ENNReal.ofReal ((eps p)^3) • profile c, ?_, fun s => (separate c s).1.unit⟩
  have hX : Measurable (ENNReal.ofReal ((eps p)^3) • profile c) :=
    measurable_const.fun_mul (profile_meas c)
  refine (moment_zero_bound hX).trans ?_
  rw [moment_scale _ (profile_meas c), ENNReal.ofReal_mul (pow_nonneg (eps_pos p).le _)]
  exact mul_le_mul_right hm _

variable (g : Space F p)

/-- The small unweighted bound uses the uniform cap on the whole slab.
This bound does not divide by the exponentially small joining weight. -/
theorem small (a : ℝ≥0∞) (hc : ∀ s, d.weightCost s ≤ a)
    (hs : c.size + a * ENNReal.ofReal ‖g‖ ≤ 1/32) :
    ∃ U, bracket mixed 0 U ≤ 1/32 ∧
      ∀ s : Interval p, Scaled mixed (p.ρ s) ((inputs d g).envelope s) 1 U := by
  have hv := (tangent_charge g d c.rate c.left).right
  have h := envelope_size (r := 1) (a := a) (μ := mixed) c.measurable hv
  rw [one_mul,c.moment_eq] at h
  refine ⟨_,h.trans ((add_le_add le_rfl (mul_le_mul_right (charge_size g) _)).trans hs),?_⟩
  intro s
  have hy := (c.joint s).add ((tangent_charge g d c.rate s).relax
    (hc s) hv (Eventually.of_forall fun _ => le_rfl))
  refine hy.mono ((measurable_density ((inputs d g).x s).property.1 _).add
    (measurable_density ((inputs d g).z s).property.1 _)) hy.right
    (Eventually.of_forall fun k => ?_) (Eventually.of_forall fun _ => le_rfl)
  simp only [TimeData.envelope,inputs,Submodule.coe_add,Pi.add_apply,add_assoc]
  exact add_le_add le_rfl
    (GraphRemainder.density_add (d.l s) (d.pair.z s).val ((tangent d g).z s).val k)

theorem wave (hm : 0 ≤ m) (hq : moment mixed (profile c) ≤ ENNReal.ofReal (2*m))
    (n : ℕ) (hc : ∀ s, d.weightCost s ≤
      ENNReal.ofReal (W p s) * ENNReal.ofReal (4*p.Q^n)) (hg : ‖g‖ ≤ ball p.Q) :
    ∃ Z, bracket mixed 0 Z ≤ ENNReal.ofReal ((4*m+4)*p.Q^n) ∧
      ∀ s : Interval p, Scaled mixed (p.ρ s) (density (d.l s) ((inputs d g).z s).val)
        (ENNReal.ofReal (W p s)) Z := by
  have hv := (tangent_charge g d c.rate c.left).right
  have hx := envelope_size (r := 2) (a := ENNReal.ofReal (4*p.Q^n)) (μ := mixed)
    (profile_meas c) hv
  refine ⟨_,hx.trans ?_,fun s => ?_⟩
  · have hQ := zero_lt_one.trans_le p.w.large
    have hone : ‖g‖ ≤ 1 :=
      hg.trans (Real.rpow_le_one_of_one_le_of_nonpos p.w.large (by norm_num))
    refine (add_le_add (mul_le_mul_right hq 2)
      (mul_le_mul_right ((charge_size g).trans (ENNReal.ofReal_le_ofReal hone)) _)).trans ?_
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num,← ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_one,mul_one,← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [add_mul, show 2 * (2*m) = 4*m by ring]
    exact add_le_add (le_mul_of_one_le_right (by positivity) (one_le_pow₀ p.w.large)) le_rfl
  · have hz := scaled_add (d.pair.z s).property.1 ((tangent d g).z s).property.1
      (separate c s).2 ((tangent_charge g d c.rate s).relax (hc s) hv
        (Eventually.of_forall fun _ => le_rfl))
    refine hz.mono hz.left ((show Measurable ((2 : ℝ≥0∞) • profile c) from
      measurable_const.fun_mul (profile_meas c)).add (measurable_const.fun_mul hv))
      (Eventually.of_forall fun _ => le_rfl) (Eventually.of_forall fun k => ?_)
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,one_mul,mul_assoc,mul_add]
    exact le_rfl

end Profiles

end Gsqg.Plane.RealStrip.SourceCouplingMixed

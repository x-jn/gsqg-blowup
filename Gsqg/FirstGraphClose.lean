module

public import Gsqg.FirstMatrix
public import Gsqg.FirstWaveFamily
public import Gsqg.FirstGraphPhysical

@[expose] public section

/-!
# First-strip graph and the accuracy required for the matrix estimates

The formal row of degree one fixes both the orientation and the normalization.
A single absolutely summable majorant for the remaining rows controls the
physical graph and its horizontal derivative on the entire first strip.
-/

noncomputable section
open Set Real Filter
open scoped Topology Gsqg.GraphFront ComplexConjugate

namespace Gsqg.FirstGraphClose

set_option maxRecDepth 8192
set_option maxHeartbeats 650000

open Weighted (Front both)
open WaveResolvent (Space Bounds)
open WavePhysical (synth dx)
open WaveBootstrap (weight)
open FirstRemainder (Scale)
open FirstMatrix (noise Graph)
open FirstStretch (full waveAt)
open FirstAdmissible (actual)
open FirstWaveFamily (remainder)
open StripWave (mu terminal amplitude Frozen frozenBound tailConstant tail major)
open Multilinear (phase)

variable {F : Front} {B C r α lo hi R : ℝ} {s : Scale}

section Estimates

variable {U : ℤ → Space F 1}

/-- Taking the real part after summing does not change the majorant.
The horizontal differentiation is first in the angular variable. -/
theorem horizontal (hu : Summable fun k => weight 1 k * ‖U k‖)
    (hb : (∑' k, weight 1 k * ‖U k‖) ≤ B) (x : ℝ) (y : VerticalJet.domain F.ε) :
    let e := fun a => (synth U a y).re
    DifferentiableAt ℝ e x ∧ |e x| ≤ B ∧ |deriv e x| ≤ B := by
  intro e
  have hd := WavePhysical.synth_dx hu zero_le_one x y
  have ha : HasDerivAt (fun a => synth U a y) (synth (dx 1 U) x y) x := by
    have ha' := hd.scomp_of_eq x ((hasDerivAt_id' x).sub_const x) (sub_self x).symm
    simpa only [Function.comp_def,one_mul,show ∀ w : ℝ, x+(w-x) = w by intro w; ring,
      one_smul] using ha'
  have hr : HasDerivAt e (synth (dx 1 U) x y).re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x ha
  refine ⟨hr.differentiableAt,?_,?_⟩
  · have h := fun k => WavePhysical.term_le U zero_le_one k x y
    have hm := Summable.of_nonneg_of_le (fun k => norm_nonneg _) h hu
    exact (Complex.abs_re_le_norm _).trans ((norm_tsum_le_tsum_norm hm).trans
      ((hm.tsum_le_tsum h hu).trans hb))
  · rw [hr.deriv]
    have h := fun k => WavePhysical.dx_le U zero_le_one k x y
    have hm := Summable.of_nonneg_of_le (fun k => norm_nonneg _) h hu
    exact (Complex.abs_re_le_norm _).trans ((norm_tsum_le_tsum_norm hm).trans
      ((hm.tsum_le_tsum h hu).trans hb))


variable {Z : ℕ → ℤ → Space F 1}

/-- Use the bound at the terminal radius once, before taking any time
supremum. The single angular derivative is paid by the frozen weight. -/
theorem mass (h : Frozen s.l (s.l/16) s.r (frozenBound C s.L s.l) Z)
    (hC : 0 ≤ C) (hlo : 0 < lo) (hf : s.l ∈ Icc lo hi)
    (hr : 0 < r) (hr' : r ≤ s.r) :
    Summable (fun k => weight 1 k * ‖tail r Z k‖) ∧
    (∑' k, weight 1 k * ‖tail r Z k‖) ≤ s.r^2 * (tailConstant lo hi C * s.L^2) := by
  obtain ⟨hs,hb⟩ := h.majorant s.radius hlo hf.1
  have he := hb.trans (StripWave.scale_cost hC s.level hf.2)
  have hρ : 0 ≤ s.l/16 := div_nonneg s.weight.le (by norm_num)
  have hk (k : ℤ) : weight 1 k * ‖tail r Z k‖ ≤
      r^2 * ∑' n, major (s.l/16) s.r Z (k,n) := by
    have hw : weight 1 k ≤ StripWave.weight 1 (s.l/16) k := by
      have ha : 1 ≤ weight 1 k := WaveSummation.weight_one zero_le_one _
      exact (le_self_pow₀ ha (by norm_num : (2:ℕ) ≠ 0)).trans
        (le_mul_of_one_le_right (sq_nonneg _) (one_le_exp (by positivity)))
    apply le_trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _))
    rw [← inv_mul_le_iff₀ (by positivity),mul_left_comm]
    exact (StripWave.single_mode s.radius hρ hr hr' hs k).2
  have hj := hs.prod.mul_left (r^2)
  have hm := Summable.of_nonneg_of_le
    (fun k => mul_nonneg (WaveBootstrap.weight_nonneg zero_le_one k) (norm_nonneg _)) hk hj
  refine ⟨hm,(hm.tsum_le_tsum hk hj).trans ?_⟩
  rw [tsum_mul_left]
  apply mul_le_mul (pow_le_pow_left₀ hr.le hr' _) he _ (sq_nonneg _)
  exact tsum_nonneg fun k => tsum_nonneg fun n => by
    have := s.radius
    unfold major StripWave.weight
    positivity

theorem budget (h : 2 * (1 + hi) * B ≤ s.L) :
    (1+hi) * (s.r^2 * (B * s.L^2)) ≤ noise s.L / 2 := by
  have := s.pos
  rw [noise,FirstStretch.freq,Scale.r,inv_pow,inv_pow]
  field_simp
  linarith

end Estimates

variable {he : F.ε ≤ 1/10} {ha : 0 < α} {h1 : α < 1}
    {E : Space F 0} {M : ℕ → ℝ}
    (V : WaveHigh.Series F he ha h1 s.l s.μ s.weight.le E)
    (hb : Bounds F ha h1 s.l s.μ C M)
    (hv : WavePhysical.Solves F he ha h1 s.l s.μ s.weight.le R (V.Z 0))
    (hR : 2*s.r ≤ R)

open StripWave (synthesize evalJet evalJet_apply pair)

/-- Equality for the same physical series as in the evolution. In particular
the two opposite modes combine with the prescribed negative sign. -/
theorem identity (h : Frozen s.l (s.l/16) s.r B (remainder V))
    (hr : 0 < r) (hr' : r ≤ s.r)
    (x : ℝ) (y : VerticalJet.domain F.ε) :
    (∑' n : ℕ, r^n • WaveSymmetry.row F 1 (V.Z 0) n x y) =
      synth (tail r (remainder V)) x y + ↑(r * WavePhase.first F E x y) := by
  have hc : evalJet F 1 y (GraphNegative.jet (both F) 1 (V.u 0)) =
      conj (evalJet F 1 y (V.u 0)) := by
    rw [evalJet_apply,evalJet_apply,GraphNegative.toFun_jet]
  have heq := (StripWave.physical_series (V.formal 0) h s.weight.le
    (div_nonneg s.weight.le (by norm_num)) hr.le hr' (evalJet F 1) x y hc).2
  have hsum : synthesize (evalJet F 1) (tail r (remainder V)) x y =
      synth (tail r (remainder V)) x y := by
    apply tsum_congr
    intro k
    rw [evalJet_apply,WavePhysical.eval_eq,mul_comm _ Complex.I]
    rfl
  have hp : pair (fun w => evalJet F 1 w (V.u 0)) x y =
      -(WavePhase.first F E x y : ℂ) := by
    rw [pair,evalJet_apply,WavePhase.expansion,neg_neg]
    unfold GraphEnergy.toFun
    rw [V.lift 0]
  refine Eq.trans ?_ (heq.trans ?_)
  · apply tsum_congr
    intro n
    rw [Complex.real_smul,StripWaveTail.synth_row]
  · rw [StripWave.pair_smul,hp,mul_neg,sub_neg_eq_add,Complex.ofReal_mul]
    exact congrArg (· + _) hsum

variable {u : FirstMass.Family F}

def waveCost (s : Scale) (lo hi B : ℝ) :=
  s.r^2 * (tailConstant lo hi B * s.L^2)

def noiseCost (s : Scale) :=
  32 * FirstRemainder.d s 0 * (s.L^250)⁻¹

/-- The sum of the two bounds is the error in (st:Zbd1).
The maxima of the two quantities can occur at unrelated points. -/
def Combined (a b : ℝ) (s : Scale) (F : Front) (E : Space F 0)
    (Z : LevelGraph.Point → ℝ) : Prop :=
  ∀ t ∈ full s.L, ∀ x, ∀ y ∈ LevelGraph.bands F.ε,
    let e := fun u => Z ((t,u),y) - waveAt s.L s.l t * WavePhase.first F E u y
    DifferentiableAt ℝ e x ∧ |e x| ≤ a ∧ |s.l * deriv e x| ≤ b

theorem remainder_error (hu : FirstMass.Admissible s.L s.l s.m u)
    {t : ℝ} (ht : t ∈ full s.L) (x : ℝ) {y : ℝ} (hy : y ∈ LevelGraph.bands F.ε) :
    let e := fun a => actual s u ((t,a),y)
    DifferentiableAt ℝ e x ∧ |e x| ≤ noiseCost s ∧ |s.l * deriv e x| ≤ noiseCost s := by
  intro e
  have ht' := FirstAdmissible.shift ht
  have hd : HasDerivAt e
      (GraphEnergy.toFun F 1 (FirstGraphEquation.graph s 1 u (t-s.T) x) y).re x := by
    unfold e actual
    rw [FirstAdmissible.as_sheet,← FirstAdmissible.get_zero]
    exact (SlowProfile.get (both F) 1 0 y).hasFDerivAt.comp_hasDerivAt x
      (FirstGraphSolve.horizontal (FirstGraphSolve.analytic (s := s) hu) 0 ht' x)
  have hy' : y ∈ both F := (LevelVelocity.both_eq F).ge hy
  have h₀ := FirstGraphSolve.graph_term (s := s) hu ht' x ⟨_,hy'⟩ 0 (by norm_num)
  have h₁ := FirstGraphSolve.graph_term (s := s) hu ht' x ⟨_,hy'⟩ 1 le_rfl
  rw [pow_zero,one_mul] at h₀
  rw [pow_one] at h₁
  rw [hd.deriv,abs_mul,abs_of_pos s.weight]
  exact ⟨hd.differentiableAt,h₀,h₁⟩

include hb hv hR in
theorem wave_error (h : Frozen s.l (s.l/16) s.r (frozenBound B s.L s.l) (remainder V))
    (hB : 0 ≤ B) (hlo : 0 < lo) (hf : s.l ∈ Icc lo hi)
    {t : ℝ} (ht : t ∈ full s.L) (x : ℝ) {y : ℝ} (hy : y ∈ LevelGraph.bands F.ε) :
    let e := fun a => actual s (FirstGraphSolve.wave s (V.Z 0)) ((t,a),y) -
      waveAt s.L s.l t * WavePhase.first F E a y
    DifferentiableAt ℝ e x ∧ |e x| ≤ waveCost s lo hi B ∧
      |s.l * deriv e x| ≤ hi * waveCost s lo hi B := by
  intro e
  let q := amplitude s.L s.l (t-s.T)
  have hq : 0 < q := StripWave.amplitude_pos s.pos _ _
  have hu : q ≤ s.r := StripWave.amplitude_le s.pos s.weight (FirstAdmissible.shift ht).2
  have hy' : y ∈ VerticalJet.domain F.ε := (LevelVelocity.domain_eq _).ge hy
  let Y : VerticalJet.domain F.ε := ⟨y,hy'⟩
  let U := tail q (remainder V)
  have heq : e = fun a => (synth U a Y).re := by
    funext a
    have hs := (hv.graph q (FirstAdmissible.radius hR (FirstAdmissible.shift ht)) a Y).1
    have he' : waveAt s.L s.l t = q := by
      unfold q
      rw [StripWave.amplitude_eq]
      rfl
    change actual s (FirstAdmissible.wave s (V.Z 0)) ((t,a),y) - _ = _
    rw [FirstAdmissible.wave_eq V hb hv hR ht a hy',he']
    change (WavePhysical.wave (V.Z 0) q a Y).re - q * WavePhase.first F E a Y = _
    rw [← hs.tsum_eq,identity V h hq hu a Y,Complex.add_re,Complex.ofReal_re,add_sub_cancel_right]
  rw [heq]
  obtain ⟨hs,hb'⟩ := mass h hB hlo hf hq hu
  obtain ⟨hd,h₀,h₁⟩ := horizontal hs hb' x Y
  rw [abs_mul,abs_of_pos s.weight]
  exact ⟨hd,h₀,mul_le_mul hf.2 h₁ (abs_nonneg _) (s.weight.le.trans hf.2)⟩

include hb hv hR in
theorem st_Zbd1 (h : Frozen s.l (s.l/16) s.r (frozenBound B s.L s.l) (remainder V))
    (hB : 0 ≤ B) (hlo : 0 < lo) (hf : s.l ∈ Icc lo hi)
    (hL : 2 * (1+hi) * tailConstant lo hi B ≤ s.L) (h₂ : 2 ≤ s.L)
    (hu : FirstMass.Admissible s.L s.l s.m u) :
    Combined (waveCost s lo hi B + noiseCost s)
      (hi * waveCost s lo hi B + noiseCost s) s F E
      (actual s (FirstGraphSolve.wave s (V.Z 0) + u)) ∧
    (waveCost s lo hi B + noiseCost s) +
      (hi * waveCost s lo hi B + noiseCost s) ≤ noise s.L := by
  refine ⟨?_,?_⟩
  swap
  · have hw : (1+hi) * waveCost s lo hi B ≤ noise s.L / 2 := budget hL
    have hz : noiseCost s + noiseCost s ≤ noise s.L / 2 := FirstGraphSolve.noise_num h₂
    linarith only [hw,hz]
  intro t ht x y hy e
  let w := fun a => actual s (FirstGraphSolve.wave s (V.Z 0)) ((t,a),y) -
    waveAt s.L s.l t * WavePhase.first F E a y
  let z := fun a => actual s u ((t,a),y)
  have heq : e = w + z := by
    funext a
    have hw := FirstAdmissible.wave_sum V hb hv hR (FirstAdmissible.shift ht)
    have hm := FirstGraphTime.coefficients hu ⟨_,FirstAdmissible.shift ht⟩
    change actual s (FirstAdmissible.wave s (V.Z 0) + u) ((t,a),y) - _ = w a + z a
    rw [FirstAdmissible.split hw hm]
    change actual s (FirstGraphSolve.wave s (V.Z 0)) ((t,a),y) + z a - _ = w a + z a
    unfold w
    ring
  obtain ⟨hw,hw₀,hw₁⟩ := wave_error V hb hv hR h hB hlo hf ht x hy
  obtain ⟨hz,hz₀,hz₁⟩ := remainder_error hu ht x hy
  rw [heq,Pi.add_apply,deriv_add hw hz,mul_add]
  exact ⟨hw.add hz,(abs_add_le ..).trans (add_le_add hw₀ hz₀),
    (abs_add_le ..).trans (add_le_add hw₁ hz₁)⟩

include hb hv hR in
theorem close (h : Frozen s.l (s.l/16) s.r (frozenBound B s.L s.l) (remainder V))
    (hB : 0 ≤ B) (hlo : 0 < lo) (hf : s.l ∈ Icc lo hi)
    (hL : 2 * (1+hi) * tailConstant lo hi B ≤ s.L) (h₂ : 2 ≤ s.L)
    (hu : FirstMass.Admissible s.L s.l s.m u)
    (t : ℝ) (ht : t ∈ full s.L) (x : ℝ) (y : ℝ) (hy : y ∈ LevelGraph.bands F.ε) :
    let e := fun a => actual s (FirstGraphSolve.wave s (V.Z 0) + u) ((t,a),y) -
      waveAt s.L s.l t * WavePhase.first F E a y
    |e x| + |s.l * deriv e x| ≤ noise s.L := by
  obtain ⟨h,hbound⟩ := st_Zbd1 V hb hv hR h hB hlo hf hL h₂ hu
  obtain ⟨_,ha,hb'⟩ := h t ht x y hy
  exact (add_le_add ha hb').trans hbound

/-- The threshold is independent of the lattice, prescribed tower, source
and chosen solution. Only the fixed frequency band and the common
resolvent bounds enter it. -/
theorem uniform (ha : 0 < α) (h1 : α < 1) (hlo : 0 < lo) (hhi : 0 ≤ hi)
    (hC : 0 ≤ C) (hM : ∀ m, 0 ≤ M m) :
    ∀ᶠ L : ℝ in atTop, ∀ {s : Scale} {he : F.ε ≤ 1/10} {E : Space F 0} {R : ℝ}
      {u : FirstMass.Family F} {H : FirstMass.Family F → FirstMass.Family F}
      {B : FirstMass.Family F → FirstMass.Scalar} {hf : CriticalBand.Thin α F}
      (V : WaveHigh.Series F he ha h1 s.l s.μ s.weight.le E),
      s.L = L → s.l ∈ Icc lo hi → WavePhase.Symmetric F E →
      Bounds F ha h1 s.l s.μ C M →
      WavePhysical.Solves F he ha h1 s.l s.μ s.weight.le R (V.Z 0) →
      2*s.r ≤ R → FirstGraphSolve.Solution s he ha h1 hf (V.Z 0) H B u →
      Graph F E L s.l (actual s (FirstGraphSolve.wave s (V.Z 0) + u)) := by
  obtain ⟨hr,hu⟩ := WaveHigh.common F ha h1 hhi hC hM
  obtain ⟨D,hD,hd⟩ := hu 1
  obtain ⟨K,hK⟩ := StripWave.analytic_factor hhi (by norm_num : (0:ℝ) ≤ 2)
  filter_upwards [eventually_ge_atTop (2:ℝ),StripWave.wave_radius hr.1 hi,
    eventually_ge_atTop (2 * (1+hi) * tailConstant lo hi (8*K*D))] with L h₂ hrad hL
  intro s he E R u H B hf V hls hl hs hb hv hR hx
  subst L
  have hμ : s.μ ∈ Ioc (0:ℝ) 1 :=
    ⟨s.small,inv_le_one_of_one_le₀ (one_le_pow₀ s.level)⟩
  have hb' := hd (he := he) (hl := s.weight.le) hb s.weight hl.2 V.leading hs
    (V.lift 1) (V.formal 1) hμ ⟨by have := s.pos; unfold terminal; positivity,
      (hrad s.l s.weight hl.2).1⟩
  have h := FirstWaveFamily.frozen V hb hl.2 s.pos hD hK hb'
  exact ⟨hx.levels,hx.odd,close V hb hv hR h (by have := hK.1; positivity)
    hlo hl hL h₂ hx.adm⟩

end Gsqg.FirstGraphClose

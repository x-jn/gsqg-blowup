module

public import Gsqg.ComparisonLift
public import Gsqg.ComparisonLeading
public import Gsqg.ComparisonTail

@[expose] public section

/-!
# Estimate (st:Zs0) for the assigned graph

Keep the rates used for early transport fixed, independently of the
differentiation order. For each order the polynomial costs of lifting
the three terminal profiles are absorbed by half of the decay exponent.
The selector retains its original weight with exponent n₆ throughout.
-/

noncomputable section
namespace Gsqg.ComparisonTerminalAssembly

open Set Filter Real
open Weighted (Front)
open StripSpace StripSource Outer FirstStretch Scales
open StripTimes (q nextScale)
open StripWave (mu)
open LevelComparison (errorWeight)
open ComparisonTerminal (Trace)
open ComparisonProfiles (Rates Terminal)
open ComparisonWaves (Waves)
open TimeChange (clock)

set_option maxRecDepth 16000

variable {α c₁ c₀ C lo hi Λ l f U D V N : ℝ} {m n₆ : ℕ} {F : Front}
  {ha : 0 < α} {hu : α < 1}

/-- The exponent C₆ below is the residual exponent in the terminal
bound, after absorption. The exponent in the weighted frequency norm
has already been paid for by the correction estimate. -/
def rates (hc₁ : 0 < c₁) (hc₀ : 0 < c₀) (hC : 1 ≤ C)
    (hlo : 0 < lo) (hlh : lo ≤ hi) : Rates c₁ C lo hi where
  perturbation := min (c₀/2) (c₁/16)
  C₆ := 0
  Dg := 1
  constant := hC
  positive := hlo
  range := hlh
  decay := lt_min (by positivity) (by positivity)
  small := min_le_right _ _

theorem absorb (hc₀ : 0 < c₀) (K : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ c' ≤ c₀/2,
      q l ^ K * errorWeight c₀ 0 l ≤ errorWeight c' 0 l := by
  have hL : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num)
  filter_upwards [hL.eventually_gt_atTop 0,Scales.Q_subpower (N := K)
    (by positivity : 0 < c₀/2) (by norm_num : (0:ℝ) < 5/4)] with l hl hk
  intro c' hc'
  change q l ^ K ≤ exp (c₀/2 * nextScale l) at hk
  simp only [errorWeight,rpow_zero,one_mul]
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (mul_le_mul_of_nonneg_right hk (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  nlinarith only [mul_le_mul_of_nonneg_right hc' hl.le]

structure Local (ha : 0 < α) (hu : α < 1) (F : Front) (m n₆ : ℕ) (c₀ Λ l f : ℝ) : Prop where
  order : 1 ≤ m
  large : 4 ≤ q l
  next : nextScale l ≤ q l
  control : GraphEndpoint.Control ha hu F m (q l)
  tail : ComparisonTail.Ready ha hu F m l f
  leading : ∀ c' ≤ c₀/2, q l ^ ComparisonLeading.exponent α 0 m *
    errorWeight c₀ 0 l ≤ errorWeight c' 0 l
  nonlinear : ∀ c' ≤ c₀/2, errorWeight c₀ 0 l ≤ errorWeight c' 0 l
  correction : ∀ c' ≤ c₀/2, q l ^ ComparisonLift.exponent α Λ 0 m n₆ *
    errorWeight c₀ 0 l ≤ errorWeight c' 0 l

theorem uniform {k r b a A ψ t : ℝ}
    (S : UniformSelection.Selection ha hu k r b a A ψ t U) :
    ∃ η > 0, ∃ hη : η ≤ ψ,
      ∀ F : Front, ∀ hF : F.ε ≤ η, ∀ hf : CriticalBand.Thin α F,
      ∀ m : ℕ, 1 ≤ m → ∀ n₆ : ℕ, ∀ c₀ > (0:ℝ), ∀ Λ : ℝ,
      ∀ᶠ l : ℝ in atTop,
        let f := (S.data F (hF.trans hη) hf).frequency (mu (nextScale l))
        Local ha hu F m n₆ c₀ Λ l f := by
  obtain ⟨δ,hδ,hc⟩ := ComparisonLeading.uniform ha hu
  obtain ⟨η,hη,hη',hw⟩ := ComparisonTail.uniform S
  refine ⟨min δ η,lt_min hδ hη,(min_le_right _ _).trans hη',?_⟩
  intro F hF hf m hm n₆ c₀ hc₀ Λ
  obtain ⟨hF₁,hF₂⟩ := le_min_iff.mp hF
  have hL : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num)
  filter_upwards [hc F hF₁ m,hw F hF₂ hf m hm,StripTimes.tendsto_q.eventually_ge_atTop 4,
    hL.eventually_gt_atTop 0,(tendsto_log_atTop.comp hL).eventually_ge_atTop 1,
    absorb hc₀ (ComparisonLeading.exponent α 0 m),absorb hc₀ 0,
    absorb hc₀ (ComparisonLift.exponent α Λ 0 m n₆)] with l he ht hq hL' hl hl' hn hb
  refine ⟨hm,hq,?_,he,ht,hl',?_,hb⟩
  · change 1 ≤ log (nextScale l) at hl
    rw [q,← Real.log_le_log_iff hL' (exp_pos _),log_exp]
    nlinarith
  simpa only [rpow_zero,one_mul] using hn

section Assignment

variable {a : Parameters} {c τ : ℝ} {n : ℕ}
  {v : Family a.enlarge (time (a.L 0))}
  {hα : 0 < a.α} {h₁ : a.α < 1} {hd : StripData.Conclusions a.enlarge}
  {s : Stage (a := a) v hα h₁ hd c C τ n}
  {he : F.ε ≤ 1/10} {b : ComparisonClock.Clock s c₀ lo hi f}
  {p : LateSpace.Params} {S : LateSelection.Problem F p} {B Z₀ A C' : ℝ}
  {z : LateSpace.Space F p}

def start (b : ComparisonClock.Clock s c₀ lo hi f) (x : a.enlarge.space) :=
  clock (time (a.L 0)) (EarlyUniform.rate s x) (b.joining x)

def decomposition (w : Waves F he b U D V N) (x : a.enlarge.space)
    (Y : LevelGraph.Point → ℝ) (z : LateSpace.Space F p) (t : ℝ) (u y : ℝ) :=
  Y ((t,u),y) +
    (WaveVarying.ell (w.z x) (clock (time (a.L 0)) (EarlyUniform.rate s x) t) u y).re +
    (StripWaveTail.zeta w.tower (L (a.L 0) (n+1))
      (clock (time (a.L 0)) (EarlyUniform.rate s x) t) u y).re +
    (GraphIncrement.profile (StarProduct.synth Mixed.mixed
      (LateSynthesis.row z (clock (time (a.L 0)) (EarlyUniform.rate s x) t)) u) y).re

set_option maxHeartbeats 900000 in
/-- The two discrete waves and the continuous plus atomic correction
are evaluated at the same joining time as the early terminal datum. -/
theorem terminal (w : Waves F he b U D V N) (x : a.enlarge.space)
    (d : LateSelection.Scale S Z₀ C' A B c₀)
    (hL : p.L = L (a.L 0) (n+1)) (ht : p.a = start b x) (hα' : S.α = a.α)
    (hl : Local hα h₁ F m p.n₆ c₀ S.Λ (L (a.L 0) n) f)
    {source : LateSelection.Source F}
    (hr : LateSelection.Regular p source) (hz : ‖z‖ ≤ LateContraction.ball p.Q)
    (hu : LateSpace.rep z =ᵐ[Mixed.mixed] S.result source)
    {Z Y : LevelGraph.Point → ℝ}
    (hZ : ∀ u y, y ∈ LevelGraph.bands F.ε →
      Z ((b.joining x,u),y) = decomposition w x Y z (b.joining x) u y)
    (hc₁ : 0 < c₁) (hC : 1 ≤ C) (hlh : lo ≤ hi) :
    Terminal F (rates hc₁ w.coeff_pos hC w.lower hlh) m
      (L (a.L 0) n) (b.joining x) Z Y := by
  let r := rates hc₁ w.coeff_pos hC w.lower hlh
  have hs : r.perturbation ≤ c₀/2 := min_le_left _ _
  have hq : p.Q = q (L (a.L 0) n) := by rw [d.q,hL]; rfl
  have hc : GraphEndpoint.Control S.ha S.h1 F m p.Q := by
    have aux : ∀ α : ℝ, α = a.α → ∀ ha' : 0 < α, ∀ h1' : α < 1,
        GraphEndpoint.Control ha' h1' F m p.Q := by
      rintro _ rfl _ _
      rw [hq]
      exact hl.control
    exact aux _ hα' S.ha S.h1
  have h₁' := ComparisonLeading.assigned w x hl.order hl.control 0
  have h₂ := hl.tail w.tower w.frozen.symmetry w.frozen.tail.major w.coeff_pos.le
    (le_refl 0) (EarlyModes.strip b w.large w.coeff_pos w.lower x).data.join.1
  have h₃ := ComparisonLift.correction d (l := L (a.L 0) n) hL
    (by rw [hq]; exact hl.large) (by rw [hq,hL]; exact hl.next) he hl.order hc hr hz hu 0
  rw [hα'] at h₃
  have h₁'' := h₁'.transfer (fun _ _ => rfl) (hl.leading _ hs)
  have h₂' := h₂.transfer (fun _ _ => rfl) (hl.nonlinear _ hs)
  have h₃' := h₃.transfer (fun _ _ => rfl) (hl.correction _ hs)
  have hse : errorWeight r.perturbation 0 (L (a.L 0) n) =
      q (L (a.L 0) n) ^ (0:ℝ) * errorWeight r.perturbation 0 (L (a.L 0) n) := by
    rw [rpow_zero,one_mul]
  rw [hse] at h₁'' h₂' h₃'
  refine ComparisonTerminal.combine (D₁ := 0) (D₂ := 0) (D₃ := 0) he
    (by linarith [hl.large]) (by norm_num [rates]) h₁'' h₂' h₃' ?_
  intro u y hy
  rw [ComparisonLift.graph,ComparisonTerminal.field,ht]
  exact hZ u y hy

end Assignment

end Gsqg.ComparisonTerminalAssembly

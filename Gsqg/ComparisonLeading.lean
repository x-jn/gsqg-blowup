module

public import Gsqg.ComparisonWaves
public import Gsqg.ComparisonTerminal

@[expose] public section

/-!
# The leading wave at the physical joining time (st:Zs0)

The wave trace lifts the two atoms to any fixed vertical order at the
initial instant. Horizontal derivatives cost exactly one per atom.
The threshold depends on the requested differentiability order, whereas
the admissible thickness is chosen before this order.
-/

noncomputable section
open Set Filter
open scoped Topology Gsqg.GraphFront
namespace Gsqg.ComparisonLeading

open Weighted (Front both)
open GraphContinuity (Space)
open VerticalJet (domain coordCLM)
open SlowProjection (front)
open SlowProfile (sheet Chain)
open SlowSynthesis (factor factor_norm factor_deriv)
open ComparisonTerminal (Trace)
open GraphEnergy (toFun iota)
open GraphEndpoint (Control)
open StripTimes (nextScale q)
open StripWave (mu terminal amplitude)
open WaveAssembly (earlyCost seed)
open WaveVarying (ell)
open FirstScale (duration)
open WaveTrace (Strip)
open LevelComparison (errorWeight)

set_option maxRecDepth 16000
variable {F : Front} {m : ℕ}

def path (v : Space F m) (i : ℕ) (x : ℝ) :=
  factor i x 1 • front F m v +
    factor i x (-1) • front F m (GraphNegative.jet (both F) m v)

theorem chain (v : Space F m) : Chain (path v) :=
  fun i x => ((factor_deriv i x 1).smul_const _).add ((factor_deriv i x (-1)).smul_const _)

theorem bound (v : Space F m) (i : ℕ) (x : ℝ) : ‖path v i x‖ ≤ 2 * ‖v‖ := by
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul,factor_norm,abs_neg,abs_one,one_pow,one_mul,
    LinearIsometryEquiv.norm_map,GraphNegative.jet_norm,two_mul,le_refl]

theorem representation (v : Space F m) (x y : ℝ) (hy : y ∈ domain F.ε) :
    sheet 0 (path v 0) (x,y) = (StripWave.pair (toFun F m v) x y).re := by
  have hy' : y ∈ both F := (SlowProjection.both_eq F).ge hy
  have h (w : Space F m) :
      coordCLM (domain F.ε) m 0 ⟨y,hy⟩ (front F m w) = toFun F m w y := by
    rw [VerticalJet.coordCLM_apply,SlowProjection.front_eq F _ _ hy',
      toFun,Compactness.rep_of_mem _ hy']
  rw [sheet,SlowProfile.get_mem hy,VerticalJet.component_eq _ _ (Nat.zero_le m)]
  change (coordCLM (domain F.ε) m 0 ⟨y,hy⟩ (path v 0 x)).re = _
  rw [path,map_add,map_smul,map_smul,h,h,GraphNegative.toFun_jet]
  apply congrArg Complex.re
  simp only [factor,pow_zero,mul_one,one_mul,neg_mul,Complex.ofReal_neg,
    smul_eq_mul,StripWave.pair]
  rw [mul_comm (x : ℂ) Complex.I,mul_comm (Complex.exp _),mul_comm (Complex.exp _)]

theorem of_lift (z : ℝ → Space F 1) (s : ℝ) (hm : 1 ≤ m) {v : Space F m}
    (hv : iota F m v = iota F 1 (z s)) :
    Trace F m (2 * ‖v‖) (fun y => (ell z s y.1 y.2).re) := by
  have hh : GraphFront.lower F hm v = z s :=
    GraphEnergy.iota_injective F 1 ((JetCompact.iota_lower F 1 hm v).trans hv)
  refine ⟨path v,chain v,?_,fun i _ x => bound v i x⟩
  rintro ⟨x,y⟩ hy
  have h : y ∈ domain F.ε := (LevelVelocity.domain_eq F.ε).ge hy.2
  change (StripWave.pair (toFun F 1 (z s)) x y).re = sheet 0 (path v 0) (x,y)
  rw [representation v x y h,← hh]
  rfl


open EvolutionSelected (degree)

def growth (α Λ : ℝ) (m : ℕ) :=
  ((EvolutionGrowth.exponent (degree α Λ) + 3) * (12*(m+1)) : ℕ)

def exponent (α C₆ : ℝ) (m : ℕ) : ℝ :=
  let Λ := 2 * StripTimes.exponent α + 3
  1 + growth α Λ m + earlyCost α Λ - C₆

variable {α c₀ C₆ l f D K G : ℝ} {ha : 0 < α} {h1 : α < 1}

theorem budget (hq : 2 ≤ q l) (hl : 0 < nextScale l) (hf : 0 < f)
    (α c₀ C₆ : ℝ) (m : ℕ) :
    let L := nextScale l
    let Λ := 2 * StripTimes.exponent α + 3
    let T := duration c₀ f L
    2 * (GraphEndpoint.factor (q l) (degree α Λ) m *
      (q l ^ earlyCost α Λ * (terminal L * Real.exp (f * mu L * -T)))) ≤
      q l ^ exponent α C₆ m * errorWeight c₀ C₆ l := by
  intro L Λ T
  have hq' := zero_lt_two.trans_le hq
  have hn : 0 ≤ GraphEndpoint.factor (q l) (degree α Λ) m *
      (q l ^ earlyCost α Λ * (terminal L * Real.exp (f * mu L * -T))) := by
    unfold GraphEndpoint.factor terminal
    positivity
  apply (mul_le_mul_of_nonneg_right hq hn).trans_eq
  have he : terminal L * Real.exp (f*mu L * -T) = terminal L * Real.exp (-(c₀*L)) := by
    rw [mu,← div_eq_mul_inv]
    exact StripWave.amplitude_at_join hl hf c₀
  rw [he,errorWeight,← mul_assoc (q l ^ exponent α C₆ m),← Real.rpow_add hq']
  change q l * (q l ^ growth α Λ m * (_ * _)) =
    q l ^ (1 + (growth α Λ m : ℝ) + earlyCost α Λ - C₆ + C₆) * _
  rw [sub_add_cancel,Real.rpow_add hq',Real.rpow_add hq',Real.rpow_one,Real.rpow_natCast,neg_mul]
  simp only [L,terminal,mul_assoc]


/-- The terminal order may be selected after the thickness has been fixed. -/
theorem uniform (ha : 0 < α) (h1 : α < 1) :
    ∃ η > 0, ∀ F : Front, F.ε ≤ η → ∀ m : ℕ, ∀ᶠ l : ℝ in atTop,
      Control ha h1 F m (q l) := by
  obtain ⟨η,hη,h⟩ := GraphEndpoint.uniform ha h1
  refine ⟨η,hη,?_⟩
  intro F hF m
  obtain ⟨R,_,hc⟩ := h F hF m
  exact (StripTimes.tendsto_q.eventually_ge_atTop R).mono (fun _ hq => hc _ hq)

variable {g : WaveCone.Frozen F ha h1 f (mu (nextScale l)) K G (WaveAssembly.pair F ha h1 f)}
  {w : Strip (duration c₀ f (nextScale l)) (q l) (2 * StripTimes.exponent α + 3) f}
  {z : ℝ → Space F 1}

/-- No propagation of higher derivatives of the constructed late solution
is used. Only the trace of its positive homogeneous wave is lifted. -/
theorem leading (h : EarlyModes.Positive g D w z) (hm : 1 ≤ m)
    (hc : Control ha h1 F m (q l)) (hl : 0 < nextScale l) (C₆ : ℝ) :
    Trace F m (q l ^ exponent α C₆ m * errorWeight c₀ C₆ l)
      (fun y => (ell z w.start y.1 y.2).re) := by
  obtain ⟨Hq,Y,X,hw,_,hz⟩ := h
  obtain ⟨v,hv,hb⟩ := hw.trace Hq hc
  have he := hz.energy w.start (left_mem_Icc.mpr w.data.start_neg.le)
  apply (of_lift z w.start hm (hv.trans he.symm)).transfer (fun _ _ => rfl)
  have hn : 0 ≤ GraphEndpoint.factor (q l)
      (degree α (2 * StripTimes.exponent α + 3)) m :=
    pow_nonneg (StripTimes.q_pos l).le _
  have hs := hw.early _ (left_mem_Icc.mpr hw.join.1)
  exact (mul_le_mul_of_nonneg_left
    (hb.trans (mul_le_mul_of_nonneg_left hs hn)) zero_le_two).trans
      (budget Hq.q hl w.data.frequency α c₀ C₆ m)



section Assigned
open StripSpace StripSource FirstStretch Scales Outer
open ComparisonWaves (Waves)
open ComparisonClock (Clock)

variable {a : Parameters} {c C τ lo hi U V N : ℝ}
  {v : Family a.enlarge (time (a.L 0))}
  {hα : 0 < a.α} {h₁ : a.α < 1} {hd : StripData.Conclusions a.enlarge}
  {n : ℕ} {s : Stage (a := a) v hα h₁ hd c C τ n}
  {he : F.ε ≤ 1/10} {b : Clock s c₀ lo hi f}

theorem assigned (w : Waves F he b U D V N) (x : a.enlarge.space)
    (hm : 1 ≤ m) (hc : Control hα h₁ F m (Q (a.L 0) (n+1))) (C₆ : ℝ) :
    Trace F m (Q (a.L 0) (n+1) ^ exponent a.α C₆ m * errorWeight c₀ C₆ (L (a.L 0) n))
      (fun y => (ell (w.z x)
        (TimeChange.clock (time (a.L 0)) (EarlyUniform.rate s x) (b.joining x)) y.1 y.2).re) :=
  leading (l := L (a.L 0) n) (c₀ := c₀) (f := f) (w.mode x) hm hc w.large C₆

end Assigned

end Gsqg.ComparisonLeading

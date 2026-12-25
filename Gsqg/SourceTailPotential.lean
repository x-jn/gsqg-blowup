module

public import Gsqg.SourceTailSynthesis

@[expose] public section

/-!
# The frozen potential in the physical late source

The signed tail has no zero mode. Its full linear multiplier and the
nonlinear contribution of the entire frozen graph form one real,
centrally even potential, with the nonlinear mean still present.
-/
noncomputable section
namespace Gsqg.SourceTailPotential
open Filter Set MeasureTheory
open scoped Gsqg.GraphFront ComplexConjugate
open Weighted (Front both)
open VerticalJet (coord coordCLM)
open Mixed (assemble mixed)
open SourceTail (J)
open SourceCutoff (full)
open SourceLinearReflection (drift_value uncut_value)
open WaveAssembly (seed)
open StripWaveTail (coeff)
open StripWave (mu evalJet linearSymbol)
open StripWaveEquation (potential exponential)
open GraphExistence (Window)
open WaveKernel (value)

set_option maxHeartbeats 800000
set_option maxRecDepth 8000

variable {α L f s N C K G : ℝ} {F : Front} {ha : 0 < α} {h1 : α < 1} {he : F.ε ≤ 1/10}
  {hl : 0 ≤ f} {M : ℕ → ℝ}
  {g : WaveCone.Frozen F ha h1 f (mu L) K G (WaveAssembly.pair F ha h1 f)}
  {p : WaveHigh.Series F he ha h1 f (mu L) hl (seed g 0)}

/-- Identify the complete multiplier, including frequency zero,
without division by the horizontal derivative. -/
theorem full_eval (ha : 0 < α) (h1 : α < 1) (κ : ℝ) (u : J F 1) {y : ℝ} (hy : y ∈ both F) :
    value F 1 (full ha h1 F κ u) y = linearSymbol F α |κ| 0 u y := by
  have hb := drift_value F (GraphFront.base F 1 ha h1)
    ((GraphFront.kernel ha h1 0).restrict Window) _ (fun _ => rfl)
    (uncut_value ha h1 le_rfl)
  have hx := SourceLinearReflection.formula F (GraphFront.base F 1 ha h1)
    ((GraphFront.kernel ha h1 |κ|).restrict Window) _ _ hb
    (uncut_value ha h1 (abs_nonneg κ)) u y hy
  have hy' := hb ⟨y,hy⟩
  rw [GraphFront.base_eq] at hy'
  dsimp only at hy'
  rw [full,hx,SourceLinearReflection.action,← hy',linearSymbol,zero_mul,add_zero]
  rfl

def linear (ha : 0 < α) (h1 : α < 1) (F : Front) (f : ℝ) (v : ℤ → J F 1) (k : ℤ) :=
  full ha h1 F (f*k) (v k)

def symbol (p : WaveHigh.Series F he ha h1 f (mu L) hl (seed g 0)) (s : ℝ) :=
  linear ha h1 F f (StripWaveEquation.trace p s) + StripWaveEquation.nonlinear p s

def Absolute (p : WaveHigh.Series F he ha h1 f (mu L) hl (seed g 0)) (s : ℝ) :=
  Summable (fun i => ‖SourceTail.symbol (SourceTail.uncut ha h1 F he f)
    (SourceTailWindows.unscaled F (seed g 2) L f (coeff p) s) i‖)

theorem symbol_value (p : WaveHigh.Series F he ha h1 f (mu L) hl (seed g 0)) (s : ℝ)
    {y : ℝ} (hy : y ∈ both F) (k : ℤ) :
    value F 1 (symbol p s k) y = potential p s y k := by
  have hv (u v : J F 1) : value F 1 (u+v) y = value F 1 u y + value F 1 v y := by
    simp only [value,Compactness.rep_of_mem _ hy,map_add,add_apply]
  rw [symbol,Pi.add_apply,hv,linear,full_eval ha h1 _ _ hy,
    potential,StripWave.evalJet_apply]
  rfl

theorem even (h : StripWaveAssembly.Frozen p N)
    (b : WaveResolvent.Bounds F ha h1 f (mu L) C M) (hf : 0 < f)
    (hs : s ≤ 0) (habs : Absolute p s) : SourceTailRegular.Even (symbol p s) := by
  have hlin : SourceTailRegular.Even (linear ha h1 F f (StripWaveEquation.trace p s)) :=
    (SourceTailRegular.odd_rest h b hf hs).linear (A := full ha h1 F)
      (SourceLinearReflection.full ha h1 F) f
  have hn := (SourceTailRegular.uncut_law ha h1 F he f hf.le).sum
    (SourceTailRegular.odd_unscaled h b hf hs) habs
  have heq : SourceTail.nonlinear (SourceTail.uncut ha h1 F he f)
      (SourceTailWindows.unscaled F (seed g 2) L f (coeff p) s) =
        StripWaveEquation.nonlinear p s :=
    funext fun k => SourceTailWindows.frozen_nonlinear h s k habs
  rw [heq] at hn
  constructor
  · intro k
    simp only [symbol,Pi.add_apply,map_add,hlin.real,hn.real]
  intro k
  simp only [symbol,Pi.add_apply,map_add,hlin.central,hn.central,neg_add]

def field (p : WaveHigh.Series F he ha h1 f (mu L) hl (seed g 0)) (s x y : ℝ) :=
  StripWaveEquation.synth (potential p s y) x

theorem real_even (h : StripWaveAssembly.Frozen p N)
    (b : WaveResolvent.Bounds F ha h1 f (mu L) C M) (hf : 0 < f)
    (hs : s ≤ 0) (habs : Absolute p s) (x : ℝ) {y : ℝ} (hy : y ∈ both F) :
    ((field p s x y).re : ℂ) = field p s x y ∧ field p s (-x) (-y) = field p s x y := by
  have hs' := even h b hf hs habs
  have hy' := (WaveSymmetry.face F).mpr hy
  unfold field StripWaveEquation.synth
  constructor
  · apply Complex.conj_eq_iff_re.mp
    rw [Complex.conj_tsum]
    refine Eq.trans ?_ ((Equiv.neg ℤ).tsum_eq (fun k => exponential k x * potential p s y k))
    refine tsum_congr fun k => ?_
    have hv := hs'.real (-k)
    rw [neg_neg] at hv
    simp [← symbol_value _ _ hy,← WaveSymmetry.jet_apply,hv,exponential,← Complex.exp_conj]
  rw [← (Equiv.neg ℤ).tsum_eq (fun k => exponential k (-x) * potential p s (-y) k)]
  refine tsum_congr fun k => ?_
  have hc := congrArg (fun a => value F 1 a y) (hs'.central k)
  dsimp only [SourceTailRegular.mirror_apply] at hc
  rw [WaveSymmetry.sigma_apply,WaveSymmetry.value_neg,neg_inj] at hc
  simp only [Equiv.neg_apply,← symbol_value _ _ hy',← symbol_value _ _ hy,
    hc,exponential,Int.cast_neg,neg_mul,mul_neg,neg_neg]

theorem trace_summable (h : StripWaveAssembly.Frozen p N) (hL : 1 ≤ L)
    (hs : s ≤ 0) : Summable fun k => ‖StripWaveEquation.trace p s k‖ := by
  have h₀ : (0:ℝ) ≤ f/16 := by positivity
  have hb := SourceTail.tail_bound h.tail.major (I := Iic 0) (ρ := fun _ => 0)
    (fun _ ht => ht) (fun _ _ => h₀) (zero_lt_one.trans_le hL)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    (hb.sum.mul_left (StripWave.amplitude L f s ^ 2))
  intro k
  have ht := hb.le s hs k
  have hw : 1 ≤ SourceTail.W 2 0 k := by
    simp only [SourceTail.W,zero_mul,Real.exp_zero,mul_one]
    exact one_le_pow₀ (by simp)
  exact (SourceTail.low_le (SourceTail.residual L f (coeff p) s k)).trans
    ((le_mul_of_one_le_left (norm_nonneg _) hw).trans ht)

theorem linear_summable (h : StripWaveAssembly.Frozen p N)
    (hL : 1 ≤ L) (hf : 0 < f) (hs : s ≤ 0) :
    Summable fun k => ‖linear ha h1 F f (StripWaveEquation.trace p s) k‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    ((trace_summable h hL hs).mul_left (SourceTail.uniform ha h1 F f))
  intro k
  by_cases hk : k = 0
  · have h₀ : StripWaveEquation.trace p s 0 = 0 := by
      have hz := h.tail.major.zero s
      unfold StripWave.waveMode at hz
      rw [← Int.cast_zero,Mixed.assemble_int] at hz
      rw [StripWaveEquation.trace,hz,map_zero]
    rw [hk,linear,h₀,map_zero,norm_zero,mul_zero]
  have hlo : f ≤ |f*(k:ℝ)| := by
    rw [abs_mul,abs_of_pos hf]
    exact le_mul_of_one_le_right hf.le (SourceTail.nonzero_mode hk)
  exact SourceTail.full_bound ha h1 F hf hlo _

theorem nonlinear_summable (h : StripWaveAssembly.Frozen p N)
    (habs : Absolute p s) : Summable fun k => ‖StripWaveEquation.nonlinear p s k‖ := by
  simp_rw [← SourceTailWindows.frozen_nonlinear h s _ habs]
  exact SourceTailSynthesis.push_summable habs

theorem symbol_summable (h : StripWaveAssembly.Frozen p N)
    (hL : 1 ≤ L) (hf : 0 < f) (hs : s ≤ 0) (habs : Absolute p s) :
    Summable fun k => ‖symbol p s k‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    ((linear_summable h hL hf hs).add (nonlinear_summable h habs))
  exact fun _ => norm_add_le _ _

/-- Combine the two unprojected parts using the same sign of the
phase as in the physical tail equation. -/
theorem synth_symbol (h : StripWaveAssembly.Frozen p N)
    (hL : 1 ≤ L) (hf : 0 < f) (hs : s ≤ 0) (habs : Absolute p s)
    (x : ℝ) (y : both F) :
    coordCLM (both F) 1 0 y (StarProduct.synth mixed (assemble 0 (symbol p s)) x) =
      field p s x y := by
  rw [SourceTailSynthesis.synth_atoms (symbol_summable h hL hf hs habs)]
  unfold field StripWaveEquation.synth
  refine tsum_congr fun k => ?_
  rw [← symbol_value _ _ y.property,value,Compactness.rep_of_mem _ y.property,
    VerticalJet.coordCLM_apply,Multilinear.phase,exponential,mul_comm Complex.I]

end Gsqg.SourceTailPotential

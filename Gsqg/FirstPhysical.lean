module

public import Gsqg.FirstPrimitive
public import Gsqg.FirstNonlinearCut
public import Gsqg.ModeGamma
public import Gsqg.Spec

@[expose] public section

/-!
# Physical correction potential in the first strip

The signed linear term is a constant vertical jet. We identify its inverse
Fourier transform, add the primitive residual, and retain the same
subtracted graph at every frequency. The offset thus depends only on the
vertical label, as required when differentiating the level equation in x.
-/

noncomputable section
namespace Gsqg.FirstPhysical
open Set Filter MeasureTheory
open scoped Gsqg.GraphFront
open Weighted (Front both p)
open VerticalJet (coord coordCLM)
open FirstIntegral (R J)
open FirstPolynomial (height Y)
open FirstMultiplier (coeff phase)
open FirstNonlinearImage (weights Image)
open FirstNonlinearCut (pairing)
open FirstPrimitive (Data Regime Admissible sep level residual nonlinear)
open GraphDuhamel (constant)
open GraphFront (signed)
open StarProduct (synth synth_map)
open Mixed (first)

set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 70000

attribute [local instance] Measure.Subtype.measureSpace
attribute [local instance] FirstIntegral.finiteFaces FirstIntegral.finitePeriod

variable {F : Front} {P α A C l : ℝ} {E : ℝ → ℝ → ℝ}
    {N : ℕ} {hN : 0 < N} {U V G : ℝ → J F}

def potential (F : Front) (P l : ℝ) (E : ℝ → ℝ → ℝ) (Z : ℝ → ℝ → ℝ) (u : Point) : ℝ :=
  -(∫ z : Y F P, p F z.2 * ∫ v in 0..(u.2 - z.2 - Z (l*(u.1-z.1)) z.2), E z.1 v)

def linear (P l : ℝ) (E : ℝ → ℝ → ℝ) (U : ℝ → J F) (k : ℝ) : J F :=
  constant F (coeff P (l*k) (fun r => E r 0) * SourceCutoff.mean F (U k))

private theorem trace (h : Data P α A C E) :
    ContinuousOn (fun r => E r 0) (R P) := by
  simpa only [iteratedDeriv_zero] using h.traces 0

private theorem trace_int (h : Data P α A C E) :
    Integrable ((R P).indicator fun r => E r 0) :=
  ((trace h).integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc

private theorem phase_trace (k : ℝ) :
    (∫ r, Multilinear.phase (-(l*k*r)) * ↑((R P).indicator (fun r => E r 0) r)) =
    coeff P (l*k) (fun r => E r 0) := by
  rw [coeff, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  dsimp only
  by_cases hr : r ∈ R P
  · rw [indicator_of_mem hr, indicator_of_mem hr, mul_comm]
    unfold Multilinear.phase phase
    push_cast
    congr 2
    ring
  · simp only [indicator_of_notMem hr,Complex.ofReal_zero,mul_zero]

private theorem coeff_int (h : Data P α A C E) (hu : Admissible hN U) (l : ℝ) :
    Integrable (fun k => coeff P (l*k) (fun r => E r 0) * SourceCutoff.mean F (U k)) (first N hN) := by
  have hm : Integrable (fun k => SourceCutoff.mean F (U k)) (first N hN) :=
    (pairing F).integrable_comp hu.integrable
  have hi := (KernelDomain.scalar_inversion (trace_int h) hm l 0).2.1
  simp_rw [phase_trace] at hi
  simpa only [mul_zero, Multilinear.phase, Complex.ofReal_zero,
    Complex.exp_zero,one_mul] using hi

theorem linear_integrable (h : Data P α A C E) (hu : Admissible hN U) (l : ℝ) :
    Integrable (linear P l E U) (first N hN) :=
  (constant F).integrable_comp (coeff_int h hu l)

private theorem synth_phase (f : ℝ → ℂ) (hN : 0 < N) (x : ℝ) :
    (∫ k, Multilinear.phase (k*x) * f k ∂first N hN) = synth (first N hN) f x := by
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  simp [Multilinear.phase, mul_comm Complex.I]

theorem linear_output (h : Data P α A C E) (hu : Admissible hN U)
    (l x : ℝ) (y : both F) :
    level hN (linear P l E U) x y =
      ∫ r : R P, ↑(E r 0) * SourceCutoff.mean F (synth (first N hN) U (x-l*r)) := by
  have hm : Integrable (fun k => SourceCutoff.mean F (U k)) (first N hN) :=
    (pairing F).integrable_comp hu.integrable
  have hm' (x : ℝ) : synth (first N hN) (fun k => SourceCutoff.mean F (U k)) x =
      SourceCutoff.mean F (synth (first N hN) U x) :=
    synth_map (pairing F) hu.integrable x
  have hi := (KernelDomain.scalar_inversion (trace_int h) hm l x).2.2
  simp_rw [phase_trace,synth_phase _ hN,hm',mul_assoc] at hi
  unfold level linear
  rw [synth_map _ (coeff_int h hu l), VerticalJet.coordCLM_apply,
    GraphDuhamel.constant_value, ← synth_phase, ← hi]
  rw [integral_subtype measurableSet_Icc
      (fun r => ↑(E r 0) * SourceCutoff.mean F (synth (first N hN) U (x-l*r))),
    ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  by_cases hr : r ∈ R P <;> simp [hr]

theorem signed_zero (F : Front) : (∫ t : both F, signed F t) = 0 := by
  rw [integral_subtype (GraphFront.both_compact F).measurableSet (signed F),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by
      by_contra hn
      exact ht (GraphFront.support_signed F (subset_tsupport _ hn)))]
  simp [signed,integral_complex_ofReal,ModeGamma.p_integral]

theorem mean_eq (u : J F) :
    SourceCutoff.mean F u = ∫ t : both F, signed F t * coordCLM (both F) 1 0 t u := by
  rw [SourceCutoff.mean,← integral_subtype (GraphFront.both_compact F).measurableSet]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [Compactness.rep_of_mem _ t.prop, VerticalJet.coordCLM_apply]

private def lin (P l : ℝ) (E : ℝ → ℝ → ℝ) (hN : 0 < N) (U : ℝ → J F)
    (x : ℝ) (y : both F) (z : Y F P) : ℂ :=
  signed F z.2 * (↑(E z.1 0) * (height (first N hN) 0 l x z y -
    height (first N hN) U l x z y))

private theorem continuous_signed (F : Front) :
    Continuous (fun t : both F => signed F t) :=
  (GraphFront.smooth_signed F).continuous.comp continuous_subtypeVal

private theorem lin_integrable (h : Data P α A C E) (hu : Admissible hN U)
    (l x : ℝ) (y : both F) : Integrable (lin P l E hN U x y) := by
  have hc : Continuous (fun r : R P => (E r 0 : ℂ)) :=
    Complex.continuous_ofReal.comp (continuousOn_iff_continuous_domRestrict.mp (trace h))
  have he : Continuous (lin P l E hN U x y) :=
    ((continuous_signed F).comp continuous_snd).mul ((hc.comp continuous_fst).mul
      (((Admissible.zero hN F).continuous_height P l x y).sub
        (hu.continuous_height P l x y)))
  exact he.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem level_zero (hN : 0 < N) (x : ℝ) (y : both F) :
    level hN 0 x y = 0 := by simp [level,synth]

private theorem lin_mean (hN : 0 < N) (U : ℝ → J F) (l x : ℝ) (y : both F) (r : R P) :
    (∫ t : both F, lin P l E hN U x y (r,t)) =
      ↑(E r 0) * SourceCutoff.mean F (synth (first N hN) U (x-l*r)) := by
  have hi : Integrable (fun t : both F => signed F t * level hN U (x-l*r) t) :=
    ((continuous_signed F).mul (coord (both F) 1 0
      (synth (first N hN) U (x-l*r))).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hj := ((continuous_signed F).integrable_of_hasCompactSupport (μ := volume)
    (HasCompactSupport.of_compactSpace _)).mul_const (level hN U x y)
  have he (t : both F) : lin P l E hN U x y (r,t) =
      ↑(E r 0) * (signed F t * level hN U (x-l*r) t - signed F t * level hN U x y) := by
    have hz := level_zero (F := F) hN
    unfold level at hz
    unfold lin height level
    dsimp only
    rw [hz,hz]
    ring
  simp_rw [he,integral_const_mul,integral_sub hi hj,integral_mul_const,signed_zero,
    zero_mul,sub_zero,mean_eq]
  rfl

private theorem lin_formula (h : Data P α A C E) (hu : Admissible hN U)
    (l x : ℝ) (y : both F) : level hN (linear P l E U) x y =
      ∫ z, lin P l E hN U x y z := by
  have hi := lin_integrable h hu l x y
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod _ hi, linear_output h hu]
  exact integral_congr_ae (ae_of_all _ fun r => (lin_mean hN U l x y r).symm)

/-- The profile is evaluated at height y+Z(x,y), before the subtraction
of the corresponding potential of the flat profile. -/
def corr (hN : 0 < N) (P l : ℝ) (E : ℝ → ℝ → ℝ) (U : ℝ → J F)
    (x : ℝ) (y : both F) : ℝ :=
  -(∫ z : Y F P, p F z.2 * ∫ v in 0..sep hN U l x z y, E z.1 v)

private theorem vert_int (h : Data P α A C E) (b : Regime P A C)
    (hu : Admissible hN U) (l x : ℝ) (y : both F) :
    Integrable (fun z : Y F P => p F z.2 * ∫ v in 0..sep hN U l x z y, E z.1 v) :=
  ((((ModeGamma.p_smooth F).continuous.comp continuous_subtypeVal).comp continuous_snd).mul
    (h.primitive_continuous b hu l x y)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

private theorem rem_int (h : Data P α A C E) (b : Regime P A C)
    (hu : Admissible hN U) (l x : ℝ) (y : both F) :
    Integrable (fun z : Y F P => signed F z.2 *
      ((residual (E z.1) (sep hN U l x z y) : ℂ) -
       (residual (E z.1) (sep hN 0 l x z y) : ℂ))) :=
  (((continuous_signed F).comp continuous_snd).mul
    ((h.residual_continuous b hu l x y).sub
      (h.residual_continuous b (Admissible.zero hN F) l x y))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)

theorem combined (h : Data P α A C E) (b : Regime P A C)
    (hu : Admissible hN U) (hg : Image hN l U 0 (weights h.trace) G)
    (x : ℝ) (y : both F) :
    level hN (linear P l E U + G) x y = ↑(corr hN P l E U x y - corr hN P l E 0 x y) := by
  have hz := Admissible.zero hN F
  have hs : level hN (linear P l E U + G) x y =
      level hN (linear P l E U) x y + level hN G x y := by
    exact congrArg (coordCLM (both F) 1 0 y)
      (FirstPolynomial.synth_add (linear_integrable h hu l) hg.integrable x) |>.trans
        (map_add _ _ _)
  rw [hs,lin_formula h hu,h.physical b hu hz hg,nonlinear,
    ← integral_add (lin_integrable h hu l x y) (rem_int h b hu l x y),
    corr,corr,neg_sub_neg,← integral_sub (vert_int h b hz l x y) (vert_int h b hu l x y),
    ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only [lin,signed,FirstPrimitive.residual]
  push_cast
  rw [hu.height_real,hz.height_real]
  ring

theorem evaluate {Z : ℝ → ℝ → ℝ} (hl : l ≠ 0)
    (hZ : ∀ x (y : both F), Z x y = (level hN U x y).re)
    (P : ℝ) (E : ℝ → ℝ → ℝ) (x : ℝ) (y : both F) :
    potential F P l E Z (x/l, y + Z x y) = corr hN P l E U x y := by
  apply congrArg Neg.neg
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [mul_sub, mul_div_cancel₀ _ hl, hZ, hZ]
  have he : (y:ℝ) + (level hN U x y).re - z.2 - (level hN U (x-l*z.1) z.2).re =
      sep hN U l x z y := by
    simp only [sep,height,level,Complex.add_re,Complex.sub_re,Complex.ofReal_re]
    ring
  rw [he]

theorem flat (hN : 0 < N) (P l : ℝ) (E : ℝ → ℝ → ℝ) (x : ℝ) (y : both F) :
    corr hN P l E 0 x y = corr hN P l E 0 0 y := by
  simp [corr,sep,height,synth]

/-- The missing zero-order terms are independent of x. -/
theorem physical (h : Data P α A C E) (b : Regime P A C)
    (hu : Admissible hN U) (hg : Image hN l U 0 (weights h.trace) G)
    {Z : ℝ → ℝ → ℝ} (hl : l ≠ 0)
    (hZ : ∀ x (y : both F), Z x y = (level hN U x y).re)
    (y : both F) (x : ℝ) :
    potential F P l E Z (x/l, y + Z x y) =
      (level hN (linear P l E U + G) x y).re + corr hN P l E 0 0 y := by
  rw [evaluate hl hZ,combined h b hu hg,Complex.ofReal_re,flat hN P l E x]
  ring

/-- Add the composed exterior potential *before* taking nonzero output
frequencies. Neither inverse Fourier transform below deletes its zero input. -/
theorem with_exterior (h : Data P α A C E) (b : Regime P A C)
    (hu : Admissible hN U) (hg : Image hN l U 0 (weights h.trace) G)
    {Z : ℝ → ℝ → ℝ} (hl : l ≠ 0)
    (hZ : ∀ x (y : both F), Z x y = (level hN U x y).re)
    {Ψ : Point → ℝ} (hv : Integrable V (first N hN))
    (hΨ : ∀ y : both F, ∃ c : ℝ, ∀ x : ℝ,
      Ψ (x/l, y + Z x y) = (level hN V x y).re + c) :
    Integrable (linear P l E U + G + V) (first N hN) ∧
    ∀ y : both F, ∃ c : ℝ, ∀ x : ℝ,
      (potential F P l E Z + Ψ) (x/l, y + Z x y) =
        (level hN (linear P l E U + G + V) x y).re + c := by
  have hi := (linear_integrable h hu l).add hg.integrable
  refine ⟨hi.add hv,fun y => ?_⟩
  obtain ⟨c,hc⟩ := hΨ y
  refine ⟨corr hN P l E 0 0 y + c,fun x => ?_⟩
  rw [Pi.add_apply,physical h b hu hg hl hZ,hc]
  unfold level
  rw [FirstPolynomial.synth_add hi hv,map_add,Complex.add_re]
  ring

end Gsqg.FirstPhysical

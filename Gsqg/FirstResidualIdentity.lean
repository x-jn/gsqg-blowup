module

public import Gsqg.GraphDirectional
public import Gsqg.KernelCutoff
public import Gsqg.BackgroundRemainder

@[expose] public section

/-!
# The first-strip residual and its linearization

The coefficient identities precede summation. The cutoff comparison
keeps the full-kernel wave and the finite-kernel wave separate.
-/

noncomputable section
open MeasureTheory
namespace Gsqg.FirstResidualIdentity
open GraphLinear (Data)
open GraphLinearJet (space)
open GraphDirectional (diagonal first)
open GraphRemainder (residualTerm)
open VerticalJet (Jet component)
open StarProduct (synth)
open BackgroundRemainder (synth_sub)
open KernelCutoff (fullData)

variable {μ : Measure ℝ} [SigmaFinite μ] {E : Set ℝ} [CompactSpace E]
    (P : Data E) (w u v : space μ P.L E)
    {G H T : ℝ → Jet E 1} {a b c : ℂ} {t : ℝ} {y : E}

theorem origin (t : ℝ) (y : E) (q : ℕ) :
    residualTerm P 0 w 0 q t y = diagonal P w t y q := by
  have h : diagonal P (0 : space μ P.L E) t y q = 0 :=
    (GraphLinearJet.form P μ q t y).map_coord_zero 0 rfl
  simpa only [one_smul, zero_add, h, GraphDirectional.first_zero, sub_zero]
    using GraphDirectional.residual_eq P 0 w 1 t y q

theorem linear_term (t : ℝ) (y : E) (q : ℕ) :
    first P w u t y q =
      (q+2) • GraphLinearJet.form P μ q t y (TameNorm.initial w u) := by
  have h : TameNorm.initial w u = GraphCouplingNorm.input P w u q := by
    funext i
    by_cases hi : i = 0 <;> simp [TameNorm.initial, GraphCouplingNorm.input, hi]
  rw [h, GraphCouplingNorm.input_form, first, ← Nat.cast_smul_eq_nsmul ℝ]
  norm_cast

theorem coupling_term (t : ℝ) (y : E) (q : ℕ) :
    first P w (u-v) t y q = first P w u t y q - first P w v t y q := by
  simp only [linear_term, TameNorm.initial, MultilinearMap.map_update_sub, smul_sub]

theorem residual_term (t : ℝ) (y : E) (q : ℕ) :
    residualTerm P w u v q t y =
      residualTerm P 0 (w+u) 0 q t y - residualTerm P 0 (w+v) 0 q t y -
        first P w (u-v) t y q := by
  rw [origin, origin, linear_term]
  rfl

theorem coupling_sum (hu : HasSum (first P w u t y) a)
    (hv : HasSum (first P w v t y) b) :
    HasSum (first P w (u-v) t y) (a-b) := by
  have h : first P w (u-v) t y = fun q => first P w u t y q - first P w v t y q :=
    funext (coupling_term P w u v t y)
  rw [h]
  exact hu.sub hv

theorem residual_sum (hu : HasSum (fun q => residualTerm P 0 (w+u) 0 q t y) a)
    (hv : HasSum (fun q => residualTerm P 0 (w+v) 0 q t y) b)
    (hd : HasSum (first P w (u-v) t y) c) :
    HasSum (fun q => residualTerm P w u v q t y) (a-b-c) := by
  simp_rw [residual_term P w u v]
  exact (hu.sub hv).sub hd

theorem coupling (hG : Integrable G μ) (hH : Integrable H μ)
    (hu : HasSum (first P w u t y) (component E 1 0 (synth μ G t) y))
    (hv : HasSum (first P w v t y) (component E 1 0 (synth μ H t) y)) :
    HasSum (first P w (u-v) t y) (component E 1 0 (synth μ (G-H) t) y) := by
  rw [synth_sub hG hH, map_sub]
  exact coupling_sum P w u v hu hv

theorem residual (hG : Integrable G μ) (hH : Integrable H μ) (hT : Integrable T μ)
    (hu : HasSum (fun q => residualTerm P 0 (w+u) 0 q t y)
      (component E 1 0 (synth μ G t) y))
    (hv : HasSum (fun q => residualTerm P 0 (w+v) 0 q t y)
      (component E 1 0 (synth μ H t) y))
    (hd : HasSum (first P w (u-v) t y) (component E 1 0 (synth μ T t) y)) :
    HasSum (fun q => residualTerm P w u v q t y)
      (component E 1 0 (synth μ (G-H-T) t) y) := by
  rw [synth_sub (hG.sub hH) hT, synth_sub hG hH, map_sub, map_sub]
  exact residual_sum P w u v hu hv hd

theorem cutoff (hG : Integrable G μ) (hH : Integrable H μ)
    (hu : HasSum (fun q => residualTerm P 0 (w+0) 0 q t y)
      (component E 1 0 (synth μ G t) y))
    (hv : HasSum (fun q => residualTerm (fullData P) 0 w 0 q t y)
      (component E 1 0 (synth μ H t) y)) :
    HasSum (fun q => residualTerm P 0 w 0 q t y - residualTerm (fullData P) 0 w 0 q t y)
      (component E 1 0 (synth μ (G-H) t) y) := by
  rw [synth_sub hG hH, map_sub]
  rw [add_zero] at hu
  exact hu.sub hv

include P in
omit [SigmaFinite μ] in
/-- Synthesis of the zeroth jet coordinate suffices for identifying all
jet coordinates of the coefficients, including at the atomic frequencies. -/
theorem identify (hm : GraphFrequency.StripMeasure μ)
    (hG : Integrable G μ) (hH : Integrable H μ)
    {f : ℝ → E → ℕ → ℂ}
    (hg : ∀ t (y : E), HasSum (f t y) (component E 1 0 (synth μ G t) y))
    (hh : ∀ t (y : E), HasSum (f t y) (component E 1 0 (synth μ H t) y)) :
    G =ᵐ[μ] H := by
  let Q := GraphLinearJet.family P (fun _ : Fin (0+2) => (0 : space μ P.L E))
  exact BackgroundRemainder.jet_unique hm Q.pieces Q.unique hG hH
    (fun t y => (hg t y).unique (hh t y))

/-- The zero-correction source is the same coefficient difference as
that produced by the cutoff estimate, for arbitrary representatives. -/
theorem cutoff_identify (hm : GraphFrequency.StripMeasure μ)
    {U V : ℝ → Jet E 1} (hG : Integrable G μ) (hH : Integrable H μ)
    (hU : Integrable U μ) (hV : Integrable V μ)
    (hg : ∀ t (y : E), HasSum (fun q => residualTerm P 0 (w+0) 0 q t y)
      (component E 1 0 (synth μ G t) y))
    (hh : ∀ t (y : E), HasSum (fun q => residualTerm (fullData P) 0 w 0 q t y)
      (component E 1 0 (synth μ H t) y))
    (hu : ∀ t (y : E), HasSum (fun q => residualTerm P 0 w 0 q t y)
      (component E 1 0 (synth μ U t) y))
    (hv : ∀ t (y : E), HasSum (fun q => residualTerm (fullData P) 0 w 0 q t y)
      (component E 1 0 (synth μ V t) y)) :
    G-H =ᵐ[μ] U-V := by
  refine identify P hm (hG.sub hH) (hU.sub hV)
    (f := fun t y q => residualTerm P 0 w 0 q t y - residualTerm (fullData P) 0 w 0 q t y)
    (fun t y => cutoff P w hG hH (hg t y) (hh t y)) (fun t y => ?_)
  rw [synth_sub hU hV, map_sub]
  exact (hu t y).sub (hv t y)

end Gsqg.FirstResidualIdentity

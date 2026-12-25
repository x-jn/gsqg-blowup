module

public import Gsqg.FirstNonlinearImage
public import Gsqg.FirstNonlinear
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

@[expose] public section

/-!
# Time continuity of the first-strip image coefficients

For (st:E1) freeze two times, apply the actual nonlinear difference
estimate on a singleton parameter set and then use dominated convergence
on the first lattice. This yields continuity of the full vertical jet,
including at the constant output mode.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology Gsqg.GraphFront

namespace Gsqg.FirstImageContinuous

open Weighted (Front both)
open FirstIntegral (R J p₁)
open FirstNonlinearImage (Image Bounds radius jointInput st_E1 mass mag multiple)
open FirstAnalyticMajorant (size peak)
open FirstNonlinear (jets)
open Wiener (joint)
open Mixed (first)

variable {I : Type*} {P l C α : ℝ} {N : ℕ} {hN : 0 < N}
    {F : Front} {U G : I → ℝ → J F} {w : ℕ → C(R P,ℂ)}

def distance (N : ℕ) (u v : ℝ → J F) :=
  ∑' j : ℤ, joint 1 0 1 ((j:ℝ)/N) * ‖u ((j:ℝ)/N) - v ((j:ℝ)/N)‖ₑ

private theorem unit_mass (N : ℕ) (u v : ℝ → J F) :
    mass N (fun _ : Unit => 0) (p₁ F) (fun _ => u-v) = distance N u v := by
  simp only [mass,size,peak,mag,FirstIntegral.p₁_eq,Pi.sub_apply,ofReal_norm,
    iSup_const,distance]

private theorem eval_le (N : ℕ) (u v : ℝ → J F) (j : ℤ) :
    ‖u ((j:ℝ)/N) - v ((j:ℝ)/N)‖ₑ ≤ distance N u v := by
  refine le_trans ?_ (le_tsum ( fun i : ℤ =>
    joint 1 0 1 ((i:ℝ)/N) * ‖u ((i:ℝ)/N) - v ((i:ℝ)/N)‖ₑ) j)
  exact le_mul_of_one_le_left (by positivity) (by
    simp [joint,Wiener.horizontal,Wiener.analytic])

private theorem major (hz : jets N (fun _ => 0) U ≤ 1/2) (s t : I) :
    size N (fun _ : Unit => 0) (jointInput (fun _ => U s) (fun _ => U t)) ≤ 1 := by
  unfold size
  have hm (q : I) (x : ℝ) :
      joint 1 0 1 x * ‖U q x‖ₑ ≤ peak (fun _ => 0) (fun r x => ‖U r x‖ₑ) x :=
    le_iSup (fun r => joint 1 0 1 x * ‖U r x‖ₑ) q
  calc
    _ ≤ jets N (fun _ => 0) U + jets N (fun _ => 0) U := by
      unfold jets size
      rw [← tsum_add]
      apply tsum_le_tsum
      intro j
      simp only [peak, jointInput, iSup_const, mul_add]
      exact add_le_add (hm s _) (hm t _)
    _ ≤ 1 := (add_le_add hz hz).trans (le_of_eq (ENNReal.add_halves _))

theorem estimate (hN : 0 < N) (hP : 0 < P) (hC : 0 ≤ C)
    (hw : Bounds P α C w) (hc : radius C P ≤ 1/10)
    (hz : jets N (fun _ => 0) U ≤ 1/2)
    (ha : ∀ t, Integrable (U t) (first N hN))
    (hi : ∀ t, Image hN l (U t) 0 w (G t)) (s t : I) :
    distance N (G s) (G t) ≤ multiple C P α * distance N (U s) (U t) := by
  have h := st_E1 (r := fun _ : Unit => 0) hN hP hC
    (fun _ => ha s) (fun _ => ha t) hw hc (fun _ => le_rfl)
    (major hz s t) (fun _ => (hi s).sub (hi t) (ha s) (ha t) (integrable_zero _ _ _))
    (p := p₁ F) (Or.inr (Or.inr rfl))
  rw [← unit_mass,← unit_mass N (U s)]
  exact h

/-- The moving radius in (st:Zbd1) is used only to dominate the fixed
zero-radius summands. Taking a time supremum does not require a modulus
of continuity of this radius. -/
theorem jets_zero {r : I → ℝ} (hr : ∀ t, 0 ≤ r t) (U : I → ℝ → J F) :
    jets N (fun _ => 0) U ≤ jets N r U := by
  unfold jets size
  apply tsum_le_tsum
  intro j
  apply iSup_mono
  intro t
  apply mul_le_mul_left
  unfold joint
  apply mul_le_mul_left
  rw [Wiener.analytic,zero_mul,Real.exp_zero,ENNReal.ofReal_one]
  exact Wiener.analytic_ge_one (hr t) _

variable [TopologicalSpace I] [FirstCountableTopology I]

theorem continuous_distance (hz : jets N (fun _ => 0) U < ∞)
    (hu : ∀ j : ℤ, Continuous (fun t => U t ((j:ℝ)/N))) (s : I) :
    Tendsto (fun t => distance N (U t) (U s)) (𝓝 s) (𝓝 0) := by
  let b := fun j : ℤ =>
    peak (fun _ => 0) (fun t k => ‖U t k‖ₑ) ((j:ℝ)/N)
  let d := fun t (j : ℤ) =>
    joint 1 0 1 ((j:ℝ)/N) * ‖U t ((j:ℝ)/N) - U s ((j:ℝ)/N)‖ₑ
  have hfin : (∫⁻ j, b j + b j ∂Measure.count) ≠ ∞ := by
    rw [lintegral_count, tsum_add]
    exact ENNReal.add_ne_top.mpr ⟨hz.ne,hz.ne⟩
  have hb (t : I) (j : ℤ) : d t j ≤ b j + b j := by
    refine le_trans (mul_le_mul_right eNorm_sub_le (joint 1 0 1 ((j:ℝ)/N))) ?_
    rw [mul_add]
    exact add_le_add (le_iSup (fun t => joint 1 0 1 ((j:ℝ)/N) * ‖U t ((j:ℝ)/N)‖ₑ) t)
      (le_iSup (fun t => joint 1 0 1 ((j:ℝ)/N) * ‖U t ((j:ℝ)/N)‖ₑ) s)
  have hl (j : ℤ) : Tendsto (fun t => d t j) (𝓝 s) (𝓝 0) := by
    have h := tendsto_iff_eNorm_sub_tendsto_zero.mp ((hu j).tendsto s)
    simpa only [d,mul_zero] using ENNReal.Tendsto.const_mul (a:=joint 1 0 1 ((j:ℝ)/N))
      h (Or.inr (by unfold joint Wiener.analytic Wiener.horizontal; finiteness))
  have h := tendsto_lintegral_filter_of_dominated_convergence
    (l:=𝓝 s) (μ:=Measure.count) (F:=d) (f:=fun _ => 0) (fun j => b j + b j)
    (Eventually.of_forall fun _ => measurable_of_countable _)
    (Eventually.of_forall fun t => ae_of_all _ (hb t))
    hfin (ae_of_all _ hl)
  simpa only [distance,d,lintegral_zero,lintegral_count] using h

theorem continuous (hN : 0 < N) (hP : 0 < P) (hC : 0 ≤ C)
    (hw : Bounds P α C w) (hc : radius C P ≤ 1/10)
    (hz : jets N (fun _ => 0) U ≤ 1/2)
    (ha : ∀ t, Integrable (U t) (first N hN))
    (hu : ∀ j : ℤ, Continuous (fun t => U t ((j:ℝ)/N)))
    (hi : ∀ t, Image hN l (U t) 0 w (G t)) (j : ℤ) :
    Continuous (fun t => G t ((j:ℝ)/N)) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  apply tendsto_iff_eNorm_sub_tendsto_zero.mpr
  have hd := continuous_distance (hz.trans_lt (by finiteness)) hu s
  have hc' := ENNReal.Tendsto.const_mul (a := multiple C P α) hd
    (Or.inr (by unfold multiple; finiteness))
  rw [mul_zero] at hc'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc'
    (fun _ => zero_le) (fun t => (eval_le N _ _ j).trans (estimate hN hP hC hw hc hz ha hi t s))


end Gsqg.FirstImageContinuous

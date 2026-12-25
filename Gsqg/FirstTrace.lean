module

public import Gsqg.EvolutionComparison
public import Gsqg.GraphEndpoint
public import Gsqg.GraphNegative
public import Gsqg.JetCompact

@[expose] public section

/-!
# Initial trace for the first strip (st:S1, Step 4)

At s = -T the forward integral vanishes. The remaining backward
integral is on a single fixed growing line. The graph estimate is
homogeneous in its scalar coefficient, and therefore uniform even when
the projection coefficient becomes large near the threshold. Equality
of growth rates gives a zero trace.
-/

noncomputable section
open Set MeasureTheory
open scoped Gsqg.GraphFront

namespace Gsqg.FirstTrace
open Weighted (Front Pair H)
open WeightedBlock (Data RealPair)
open WeightedProjection (proj coeff proj_apply)
open WeightedGroup (S proj_evolve coeff_mode)
open EvolutionFrozen (Source forward backward splitSolution solution branchRate)
open ModeScale (eigenmode)
open Dispersion (input regime modes)
open CriticalBand (Thin)
open CriticalWindow (critical critical_spec)
open GraphEndpoint (Control)
open GraphEnergy (iota iota_injective)
open GraphContinuity (Space)

variable {F : Front} {P : Data} {p : H F × H F}
    {τ h T r₀ N : ℝ} {G : ℝ → Pair F}

/-- This scalar is the integrand for the coefficient of n₊. -/
def scalar (F : Front) (P : Data) (p : H F × H F) (τ T : ℝ)
    (G : ℝ → Pair F) (u : ℝ) : ℂ :=
  (Real.exp (P.κ*τ*(-T-u)) : ℂ) * coeff F p τ (G u)

theorem growing_integrand (hp : RealPair F P τ p) (T : ℝ) (G : ℝ → Pair F) (u : ℝ) :
    S F P (-T-u) (proj F p τ (G u)) =
      scalar F P p τ T G u • eigenmode F p τ Complex.I := by
  rw [proj_evolve F P hp,proj_apply,smul_smul,scalar]

/-- Integrability of the projected scalar follows from the Bochner
integrability provided by the source bound. -/
theorem scalar_integrable (hp : RealPair F P τ p) (ht : 0 < τ)
    (hT : 0 ≤ T) (hG : Source P.κ h r₀ T N G) :
    IntervalIntegrable (scalar F P p τ T G) volume (-T) 0 := by
  have hj := hG.integrable (-T) (proj F p τ)
  have hc := (coeff F p τ).integrable_comp hj
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le (neg_nonpos.mpr hT)).mpr
  apply hc.congr
  exact Filter.Eventually.of_forall fun u => by
    simp only [growing_integrand hp,map_smul,
      (coeff_mode F P hp ht.ne').1,smul_eq_mul,mul_one]

/-- Exact sign, scalar and integration endpoints in the split formula. -/
theorem split_initial (hp : RealPair F P τ p) (T : ℝ) (G : ℝ → Pair F) :
    splitSolution F P p τ T G (-T) =
      (-(∫ u in -T..0, scalar F P p τ T G u)) • eigenmode F p τ Complex.I := by
  rw [splitSolution,forward,intervalIntegral.integral_same,zero_sub,backward,neg_smul]
  simp only [growing_integrand hp,intervalIntegral.integral_smul_const]

theorem initial_zero (hh : P.κ*τ ≤ h) (p : H F × H F) (T : ℝ) (G : ℝ → Pair F) :
    solution F P p τ h T G (-T) = 0 := by
  rw [solution,ite_eq_right hh.not_gt,forward,intervalIntegral.integral_same]

theorem initial_split (hp : RealPair F P τ p) (hh : h < P.κ*τ) (T : ℝ) (G : ℝ → Pair F) :
    ∃ c : ℂ, solution F P p τ h T G (-T) = c • eigenmode F p τ Complex.I := by
  rw [solution,ite_eq_left hh]
  exact ⟨_,split_initial hp T G⟩

section Graph
variable {α : ℝ} (ha : 0 < α) (h1 : α < 1) (hf : Thin α F)
  {m : ℕ} {U l k μ : ℝ}

/-- A strictly growing physical branch supplies both the energy
eigenvector and a graph of arbitrary finite order. -/
theorem growing_graph (hc : Control ha h1 F m U) (hb : 0 ≤ h) (w : ℝ) :
    let P := input ha h1 (le_refl 0) w
    let τ := branchRate ha h1 hf (le_refl 0) w
    h < P.κ*τ →
      RealPair F P τ (modes F P) ∧
      ∃ x : Space F m, iota F m x = eigenmode F (modes F P) τ Complex.I ∧
        ‖x‖ ≤ U * ‖eigenmode F (modes F P) τ Complex.I‖ := by
  intro P τ hs
  have hp := EvolutionComparison.strict_mode ha h1 hf (x := w) (le_refl 0) hb hs
  have ht : 0 < τ := pos_of_mul_pos_right (hb.trans_lt hs) P.hk.le
  have hw : w ∈ Ioo 0 (critical ha h1 hf 0) := by
    by_contra hw
    have hz : τ = 0 := ite_eq_right hw
    exact ht.ne' hz
  have hm := (critical_spec ha h1 hf (le_refl 0)).left w hw
  exact ⟨hp,hc.mode (regime ha h1 (le_refl 0) w) rfl hm _ ht _ hp τ⟩

/-- Homogeneity preserves the trace constant, with no denominator
depending on the size of the projection or on the spectral gap. -/
theorem scale_graph {v : Pair F} {x : Space F m} (hv : iota F m x = v)
    (hx : ‖x‖ ≤ U * ‖v‖) (z : ℂ) :
    iota F m (z • x) = z • v ∧ ‖z • x‖ ≤ U * ‖z • v‖ := by
  rw [map_smul,hv,norm_smul,norm_smul,mul_left_comm U]
  exact ⟨rfl,mul_le_mul_of_nonneg_left hx (norm_nonneg _)⟩

/-- The initial graph of the actual selector at every positive
frequency. The algebraic trace identity holds for arbitrary G. Under
the source hypotheses the scalar integral is convergent by
`scalar_integrable`. -/
theorem initial (hc : Control ha h1 F m U) (hl : 0 < l) (hk : 0 < k)
    (hμ : 0 ≤ μ) (G : ℝ → Pair F) :
    let P := input ha h1 (le_refl 0) (l*k)
    let τ := branchRate ha h1 hf (le_refl 0) (l*k)
    let X := solution F P (modes F P) τ (l*μ) T G
    ∃ x : Space F m, iota F m x = X (-T) ∧ ‖x‖ ≤ U * ‖X (-T)‖ := by
  intro P τ X
  have hκ : P.κ = l*k := ite_eq_left (mul_pos hl hk)
  by_cases hs' : l*μ < l*k*τ
  · have hs : l*μ < P.κ*τ := by rwa [hκ]
    obtain ⟨hp,x,hx,hb⟩ := growing_graph ha h1 hf hc (mul_nonneg hl.le hμ) (l*k) hs
    obtain ⟨z,hz⟩ := initial_split hp hs T G
    change X (-T) = _ at hz
    rw [hz]
    exact ⟨z • x,scale_graph hx hb z⟩
  · have hs : P.κ*τ ≤ l*μ := by rw [hκ]; exact not_lt.mp hs'
    have hz : X (-T) = 0 := initial_zero hs _ _ _
    rw [hz]
    exact ⟨0,by simp⟩

theorem high_zero (hl : 0 < l) (hl' : 3/4 * critical ha h1 hf 0 ≤ l)
    (hk : 7/2 ≤ k) (hμ : 0 ≤ μ) (G : ℝ → Pair F) :
    let P := input ha h1 (le_refl 0) (l*k)
    let τ := branchRate ha h1 hf (le_refl 0) (l*k)
    solution F P (modes F P) τ (l*μ) T G (-T) = 0 := by
  intro P τ
  have hb : critical ha h1 hf 0 ≤ l*k := by
    linarith [mul_le_mul_of_nonneg_left hk hl.le]
  have hτ : τ = 0 := ite_eq_right (fun h => hb.not_gt h.2)
  apply initial_zero
  rw [hτ,mul_zero]
  exact mul_nonneg hl.le hμ


/-- The unsplit estimate at k ≥ 7/2 also fixes the actual graph, not
only its energy class. -/
theorem high_graph_zero (hl : 0 < l) (hl' : 3/4 * critical ha h1 hf 0 ≤ l)
    (hk : 7/2 ≤ k) (hμ : 0 ≤ μ) (G : ℝ → Pair F) :
    let P := input ha h1 (le_refl 0) (l*k)
    let τ := branchRate ha h1 hf (le_refl 0) (l*k)
    let X := solution F P (modes F P) τ (l*μ) T G
    ∀ x : Space F m, iota F m x = X (-T) → x = 0 := by
  intro P τ X x hx
  apply iota_injective F m
  rw [hx,map_zero]
  exact high_zero ha h1 hf hl hl' hk hμ G

/-- Negative frequencies use the conjugate of both energy coordinates.
This is distinct from the real-structure involution of the wave. -/
theorem negative (hc : Control ha h1 F m U) (hl : 0 < l) (hk : 0 < k)
    (hμ : 0 ≤ μ) (G : ℝ → Pair F) :
    let P := input ha h1 (le_refl 0) (l*k)
    let τ := branchRate ha h1 hf (le_refl 0) (l*k)
    let X := solution F P (modes F P) τ (l*μ) T G
    ∃ x : Space F m, iota F m x = GraphNegative.pair F (X (-T)) ∧
      ‖x‖ ≤ U * ‖GraphNegative.pair F (X (-T))‖ := by
  intro P τ X
  obtain ⟨x,hx,hb⟩ := initial ha h1 hf (T := T) hc hl hk hμ G
  refine ⟨GraphNegative.jet (Weighted.both F) m x,?_,?_⟩
  · rw [GraphNegative.iota_jet,hx]
  · rw [GraphNegative.pair_norm,GraphNegative.jet_norm]
    exact hb

/-- All finite-order representatives of one energy vector are
compatible under restriction of the derivative array. -/
theorem compatible {n : ℕ} (hm : m ≤ n) {x : Space F m} {y : Space F n}
    (h : iota F m x = iota F n y) : GraphFront.lower F hm y = x :=
  iota_injective F m ((JetCompact.iota_lower F m hm y).trans h.symm)

open scoped ContDiff

/-- A single graph function represents the initial trace at every
order, including the one-sided derivatives at the endpoints of E. -/
theorem smooth {W : Pair F} {C : ℕ → ℝ}
    (H : ∀ n, ∃ x : Space F n, iota F n x = W ∧ ‖x‖ ≤ C n * ‖W‖) :
    ∃ g : ℝ → ℂ, ContDiffOn ℝ ∞ g (Weighted.both F) ∧
      ∀ n, ∃ x : Space F n, iota F n x = W ∧ GraphEnergy.toFun F n x = g ∧
        ‖x‖ ≤ C n * ‖W‖ := by
  choose x hx hb using H
  let g := GraphEnergy.toFun F 0 (x 0)
  have he (n : ℕ) : GraphEnergy.toFun F n (x n) = g := by
    have h := compatible (Nat.zero_le n) ((hx 0).trans (hx n).symm)
    unfold g GraphEnergy.toFun
    rw [← GraphFront.lower_zero F (Nat.zero_le n),h]
  refine ⟨g,?_,fun n => ⟨x n,hx n,he n,hb n⟩⟩
  rw [contDiffOn_infty]
  intro n
  rw [← he n]
  exact VerticalJet.contDiffOn_rep _ _ (GraphFront.both_local F) (GraphFront.unique_diff F) _

/-- A single thickness works for all frequencies and all derivative
orders. The constants may depend on the front, α and the order, and are
chosen before the duration, frequency, growth threshold and forcing. -/
theorem uniform (ha : 0 < α) (h1 : α < 1) :
    ∃ ε > 0, ∀ F : Front, F.ε ≤ ε → ∀ hf : Thin α F,
      ∃ C : ℕ → ℝ, (∀ n, 0 < C n) ∧
      ∀ l k μ T : ℝ, 0 < l → 0 < k → 0 ≤ μ → ∀ G : ℝ → Pair F,
      let P := input ha h1 (le_refl 0) (l*k)
      let τ := branchRate ha h1 hf (le_refl 0) (l*k)
      let X := solution F P (modes F P) τ (l*μ) T G
      ∃ g : ℝ → ℂ, ContDiffOn ℝ ∞ g (Weighted.both F) ∧
        ∀ n, ∃ x : Space F n, iota F n x = X (-T) ∧ GraphEnergy.toFun F n x = g ∧
          ‖x‖ ≤ C n * ‖X (-T)‖ := by
  obtain ⟨ε,hε,h⟩ := GraphEndpoint.uniform ha h1
  refine ⟨ε,hε,?_⟩
  intro F hF hf
  choose C hC hc using h F hF
  refine ⟨C,hC,?_⟩
  intro l k μ T hl hk hμ G P τ X
  exact smooth (C := C) (W := X (-T))
    (fun n => initial ha h1 hf (T := T) (hc n _ le_rfl) hl hk hμ G)

end Graph

end Gsqg.FirstTrace

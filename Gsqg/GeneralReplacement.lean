module

public import Gsqg.ComparisonForcingMass

@[expose] public section

/-!
# Changing the clock after replacing the graph in §5.11 Step 3(b)

The common dominating function is needed only for the limiting graph.
The varying input retains its own time-dependent weight. Their combined
mass at the new scale stays strictly inside the radius in Proposition 3.11.
-/

noncomputable section
namespace Gsqg.GeneralReplacement
open Set Filter MeasureTheory
open scoped Topology
open Mixed (mixed)
open LateRadiusLimit (raw raw_bound Analytic)
open ComparisonForcingMass.Calculation (Tight)
open LateQuadraticMass (size size_ae size_eq)
open LateQuadraticLimit (Input)
open LateSymbolLimit (clock clocks)
open WaveTrace (Strip Converges)
open EarlySpectral (Scale)

set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 10000

variable {e T Q f Λ ρ C : ℝ} {w : Strip T Q Λ f} {v : ℕ → Strip T Q Λ f}
  {u : Input (Scale Q) e} {z : ℕ → Input (Scale Q) e}

theorem comparison (h : Converges v w) :
    ∀ᶠ n in atTop, ∀ t, (clock (v n)).val t ≤ 2 * (clock w).val t := by
  have ht := (tendsto_subtype_rng.mp (clocks h).1)
  have hm := (Metric.tendsto_nhds.mp ht) f w.data.frequency
  filter_upwards [hm] with n hn
  intro t
  have hle : dist ((clock (v n)).val t) ((clock w).val t) ≤
      dist (clock (v n)).val (clock w).val := ContinuousMap.dist_apply_le_dist _
  rw [Real.dist_eq] at hle
  linarith only [(clock w).property t,(abs_lt.mp (hle.trans_lt hn)).2]

def major (w : Strip T Q Λ f) (u : Input (Scale Q) e) (k : ℝ) :=
  2 * size (clock w).val u k

theorem integrable (hρ : 0 < ρ) (ha : Analytic ρ C u) (w : Strip T Q Λ f) :
    Integrable (major w u) mixed := by
  have hm := ha.integrable hρ (norm_nonneg (clock w).val)
  have hi : Integrable (size (clock w).val u) mixed := by
    apply hm.mono' (size_ae _ (L1.integrable_coeFn u))
    refine ae_of_all _ fun k => ?_
    rw [Real.norm_of_nonneg (show 0 ≤ size (clock w).val u k from norm_nonneg _)]
    exact raw_bound _ _ _
  exact hi.const_mul 2

theorem mass (h : Tight (clock w).val u) :
    (∫ k, major w u k ∂mixed) ≤ 1/64 := by
  have hn : ∀ t, 0 ≤ (clock w).val t := fun t => w.data.frequency.le.trans ((clock w).property t)
  unfold major
  simp_rw [integral_const_mul,size_eq hn]
  unfold Tight at h
  linarith only [h]

theorem majorizes (h : Converges v w) (u : Input (Scale Q) e) :
    ∀ᶠ n in atTop, ∀ k t, (1 + (clock (v n)).val t * |k|) * ‖u k t‖ ≤ major w u k := by
  filter_upwards [comparison h] with n hn
  intro k t
  have hp := w.data.frequency.le.trans ((clock w).property t)
  have hb := (raw (clock w).val k (u k)).norm_coe_le_norm t
  change ‖(1 + (clock w).val t * |k|) • u k t‖ ≤ size (clock w).val u k at hb
  rw [norm_smul,Real.norm_of_nonneg (by positivity)] at hb
  have hl : 1 + (clock (v n)).val t * |k| ≤ 2 * (1 + (clock w).val t * |k|) := by
    linarith only [mul_le_mul_of_nonneg_right (hn t) (abs_nonneg k)]
  refine (mul_le_mul_of_nonneg_right hl (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hb zero_le_two

theorem replacement (hw : Converges v w) (hρ : 0 < ρ) (ha : Analytic ρ C u)
    (hu : Tight (clock w).val u) (hz : ∀ n, Tight (clock (v n)).val (z n)) :
    Integrable (major w u) mixed ∧ (∫ k, major w u k ∂mixed) ≤ 1/64 ∧
      ∀ᶠ n in atTop,
        (∀ k t, (1 + (clock (v n)).val t * |k|) * ‖u k t‖ ≤ major w u k) ∧
        (∫ k, major w u k ∂mixed) +
          (∫ k, ⨆ t : Scale Q, (1 + (clock (v n)).val t * |k|) * ‖z n k t‖ ∂mixed) ≤
          3/128 ∧ (3:ℝ)/128 < 1/32 := by
  refine ⟨integrable hρ ha w,mass hu,?_⟩
  filter_upwards [majorizes hw u] with n hn
  exact ⟨hn,(add_le_add (mass hu) (hz n)).trans (by norm_num),by norm_num⟩
end Gsqg.GeneralReplacement

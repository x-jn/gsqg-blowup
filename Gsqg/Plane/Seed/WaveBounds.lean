module

public import Gsqg.Plane.Seed.MotionDefs
public import Gsqg.Plane.Seed.WaveTransport

/-!
# Vertical displacement and material derivative of the reference wave

The finite-cutoff vertical bound has a constant independent of the
cutoff scale. Its limit therefore controls the vertical coordinate on
the full time interval.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Gsqg.Plane.Seed.WaveFlow

open FirstStretch (full time freq)
open LevelVelocity (Kd slice)
open GevreyBump (ρ)

variable {α C A B D L t : ℝ}

/-- The time interval grows like the fortieth power while the amplitude
is the inverse seventy-eighth power. -/
theorem vertical_eventually (D B : ℝ) :
    ∀ᶠ L : ℝ in atTop, D * (2*B * (4*freq L)) ≤ (128 * time L)⁻¹ := by
  have hs : Tendsto (fun L : ℝ => L⁻¹^38) atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : (38:ℕ) ≠ 0)]
      using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 38
  let k := 128*D*(2*B)*4
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (hs.const_mul k).eventually (ge_mem_nhds (show k*0 < 1 by simp))] with L hL hs'
  rw [← one_div,le_div_iff₀ (by unfold time; positivity)]
  refine le_trans (le_of_eq ?_) hs'
  unfold time freq k
  field_simp

theorem velocity_limit {q : Field} (hker : KernelControl α C)
    (h : Layer 2 q) (z : Point) :
    Tendsto (fun d => Kd ρ α d q z) atTop (𝓝 (Local.K α q z)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hker.truncate (ε/2) (half_pos hε)] with d hd
  rw [dist_eq_norm]
  exact (hd h z).trans_lt (half_lt_self hε)

theorem vertical_limit {q : Field} (hker : KernelControl α C)
    (h : Layer 2 q) (z : Point)
    (hb : ∀ d : ℝ, 0 < d → |(Kd ρ α d q z).2| ≤ B) :
    |(Local.K α q z).2| ≤ B := by
  apply le_of_tendsto (velocity_limit hker h z).snd_nhds.abs
  filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd
  exact hb d hd

/-- The exact equation is applied to perturbed trajectories without
requiring any derivative of the perturbation. -/
theorem motion {w : LevelGraph.Point → ℝ} (hi : UniqueDiffOn ℝ (full L))
    (hw : ContDiffOn ℝ 1 w (LevelGraph.cylinder (full L)))
    (hzero : ContDiff ℝ ∞ (slice w 0))
    (hker : KernelControl α C)
    (hl : ∀ t ∈ full L, Layer 2 (slice w t))
    (hp : ∀ t ∈ full L, ∀ z : Point, |z.2| ≤ 17/20 → slice w t z = 1)
    (heq : ∀ t ∈ full L, ∀ z : Point, LevelVelocity.transport (full L)
      w 0 0 (Local.K α (slice w t) z) t z.1 z.2 = 0)
    (hv : ∀ t ∈ full L, ∀ z : Point, ∀ d : ℝ, 0 < d →
      |(Kd ρ α d (slice w t) z).2| ≤ (128 * time L)⁻¹)
    (hb : ∀ t ∈ full L, ∀ z : Point,
      |deriv (fun x => slice w t (x,z.2)) z.1| ≤ B ∧
      |deriv (fun y => slice w t (z.1,y)) z.2| ≤ B)
    (hB : 2*B ≤ A) : Motion α A L (slice w) := by
  refine ⟨hzero,hl,hp,?_,?_⟩
  · exact fun t ht z => vertical_limit hker (hl t ht) z (hv t ht z)
  · intro t ht h u hh
    exact along hw hi ht hh (heq t ht _) (hb t ht _).1 (hb t ht _).2 hB

end Gsqg.Plane.Seed.WaveFlow

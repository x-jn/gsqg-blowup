module

public import Gsqg.Plane.Seed.Prepare
public import Gsqg.Plane.Seed.WaveExact

/-!
# Common constants for the first strip

The reference Jacobian is the derivative of the full planar convolution.
The cutoff in the velocity estimates serves only to identify that Jacobian
and its bounds.
-/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology

namespace Gsqg.Plane.Seed
open FirstStretch (full time)
open MovingFrame (Mat)

variable {α C : ℝ}

def matrix (α : ℝ) (W : Path) (t : ℝ) : Mat :=
  fderiv ℝ (Local.K α (W t)) 0

theorem Motion.matrix_limit {A L : ℝ} {W : Path} (m : Motion α A L W)
    (ha : 0 < α) (hu : α < 1) (t : ℝ) (ht : t ∈ full L) :
    Tendsto (fun d => reference α d W t) atTop (𝓝 (matrix α W t)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [m.uniform_matrix ha hu (ε/2) (half_pos he)] with d hd
  rw [dist_eq_norm,norm_sub_rev]
  exact (hd t ht).trans_lt (half_lt_self he)

/-- The same uncut wave gives the frequency, the reference matrix, and
the initial scalar used in all the perturbed evolutions. -/
theorem wave_ready (ha : 0 < α) (hu : α < 1) (k : KernelControl α C) :
    ∃ N : ℝ, 0 < N ∧
      ∀ {c A L f τ lo hi : ℝ} {W : Path},
      0 < A → 1 ≤ L → N+1+A ≤ L → τ ≤ 1/2 → f ∈ Icc lo hi →
      WaveControl α c A L f W →
      ∀ D : ℝ, ∀ᶠ δ : ℝ in 𝓝[>] 0,
        0 < δ ∧ δ ≤ 1 ∧ ∃ p : Core.PreparedSeed α D δ τ (1/16) c A lo hi L δ,
          p.A = matrix α W ∧ p.f = f ∧ Launch δ p.q (W 0) := by
  obtain ⟨N,hN,hs⟩ := prepare ha hu k
  refine ⟨N,hN,?_⟩
  intro c A L f τ lo hi W hA hL hn hτ hf m
  exact hs hA hL hn hτ hf m.toMotion
    (m.result ha hu k hA.le (zero_lt_one.trans_le hL)) (m.matrix_limit ha hu)

/-- Passing from the single isolated wave to the first-stage interface
used in the compactness and stretching argument. -/
theorem of_wave (ha : 0 < α) (hu : α < 1) (k : KernelControl α C) (hw : HasWave α) :
    Core.SeedStatement α := by
  obtain ⟨c,A,lo,hi,hc,hA,hlo,hhi,h⟩ := hw
  obtain ⟨N,_,hp⟩ := wave_ready ha hu k
  refine ⟨c,A,lo,hi,1/2,1/16,hc,hA,hlo,hhi,by norm_num,by norm_num,le_rfl,?_⟩
  intro τ hτ D _
  filter_upwards [h,eventually_ge_atTop 1,eventually_ge_atTop (N+1+A)] with L hW hL hn
  obtain ⟨f,hf,W,m⟩ := hW
  obtain ⟨δ,hδ,hδ',p,_⟩ := (hp (hc.trans_le hA) hL hn hτ.2 hf m D).exists
  exact ⟨δ,δ,hδ,hδ',hδ,⟨p⟩⟩

end Gsqg.Plane.Seed

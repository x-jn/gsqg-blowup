module

public import Gsqg.Plane.Recovery.Old
public import Gsqg.Plane.Recovery.Field

/-!
# Uniform control of the older field at each recovered stage

The geometric history in a stage fixes the actual plateaux and moving
frame. No choice of scale depends on a particular member of the stage.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology
namespace Gsqg.Plane.Recovery

def OldControl (α K γ CV b : ℝ) : Prop :=
  ∀ {p : Core.Plan} {a : StripSpace.Parameters} {d : Core.Scene p a}
    {A : Set a.enlarge.space} {n : ℕ},
    a.α = α → d.K = K → p.γ = γ → p.CV = CV → p.b = b → p.Ready a →
    ∀ (s : d.Stage n A) (x : A) (t : p.I),
      ContDiff ℝ ∞ (old d x.val (s.frame x) t) ∧
      (∀ z, ‖z‖ ≤ Scales.Q p.b (n+1)^5 * TrajectoryBox.outerRadius p.b n →
        ‖old d x.val (s.frame x) t z‖ ≤ Real.exp (-Real.sqrt (Scales.L p.b n)/2)) ∧
      StripGevrey.Third a.α (p.params a n).D p.CV (p.params a n).d (p.params a n).R
        (old d x.val (s.frame x) t)

private theorem cutoff_le {s : GeneralInputs.Params} (h : GeneralInputs.Valid s) :
    s.d ≤ s.D := by
  have hq : 1 ≤ s.Q := Real.one_le_exp (sq_nonneg _)
  have hm : 1 ≤ s.M := Real.one_le_rpow hq (zero_le_one.trans h.hM)
  exact div_le_self s.D_pos.le (one_le_mul_of_one_le_of_one_le (by norm_num) hm)

private theorem outer_eq (b : ℝ) (n : ℕ) :
    TrajectoryBox.outerRadius b n = OldStrips.outer (Scales.L b n) := by
  rw [TrajectoryBox.outerRadius_eq, OldStrips.outer]
  congr 1
  ring

theorem eventually_old_control {α K γ : ℝ} (ha : 0 < α) (hu : α < 1)
    (hK : 1 ≤ K) (hγ : 0 < γ) :
    ∃ CV₀ : ℝ, 1 ≤ CV₀ ∧ ∀ {CV}, CV₀ ≤ CV → ∀ᶠ b in atTop, OldControl α K γ CV b := by
  obtain ⟨B,hB,ho⟩ := Old.results ha hu hγ (zero_lt_one.trans_le hK)
  refine ⟨B,hB,?_⟩
  intro CV hcv
  filter_upwards [ho] with b hb
  intro p a d A n he hk hg hv hbase h s x t
  subst α K γ b
  obtain ⟨r,hsep⟩ := s.recovered x
  have hh := hb rfl h.box d.seed d.scale (d.family.flow x.val)
    (d.family.background x.val) d.small.2 hsep t.property rfl
  refine ⟨hh.2.1,?_,?_⟩
  · intro z hz
    rw [outer_eq] at hz
    exact hh.2.2.1 z hz
  · have ht := hh.2.2.2 (p.params a n).d (p.params a n).d_pos (cutoff_le (h.valid n))
    exact StripGevrey.Third.mono (p.params a n).D_pos (p.params a n).d_pos
      (zero_le_one.trans hB) (hcv.trans_eq hv.symm) ht

end Gsqg.Plane.Recovery

module

public import Gsqg.Plane.Recovery.OffsetField
public import Gsqg.StripGevrey
public import Gsqg.StripTrace
public import Gsqg.TrajectoryBox

/-!
# Older-field requirements in true and reference coordinates

The small velocity bound and the zero value concern the material
coordinates. The Gevrey estimate used by the strip solver concerns
the translated reference coordinates.
-/

@[expose] public section
noncomputable section
open Set Real
open scoped ContDiff

namespace Gsqg.Plane.Recovery.Offset
open Core.General (Scene Space)
open StripTrace (Free)

def OldControl (α K γ CV b : ℝ) : Prop :=
  ∀ {p : Core.Plan} {a : StripSpace.Parameters} {d : Scene p a}
    {A : Set (Space p a)} {n : ℕ},
    a.α = α → d.K = K → p.γ = γ → p.CV = CV → p.b = b → p.Ready a →
    ∀ (s : d.Stage n A) (x : A) (t : p.I),
      let G := old d x.val (s.frame x) t
      let S := fun z => G (z - Core.General.shift x.val n t)
      ContDiff ℝ ∞ G ∧ G 0 = 0 ∧ (∀ z, Free G z) ∧
      (∀ z, ‖z‖ ≤ Scales.Q p.b (n+1)^5 * TrajectoryBox.outerRadius p.b n →
        ‖G z‖ ≤ exp (-√(Scales.L p.b n)/2)) ∧
      (∀ z, Free S z) ∧
      StripGevrey.Third a.α (p.params a n).D p.CV (p.params a n).d (p.params a n).R S

variable {p : Core.Plan} {a : StripSpace.Parameters}

theorem old_cutoff_le (h : p.Ready a) (n : ℕ) :
    (p.params a n).d ≤ (p.params a n).D := by
  let s := p.params a n
  have hq : 1 ≤ s.Q := Real.one_le_exp (sq_nonneg _)
  have hm : 1 ≤ s.M := Real.one_le_rpow hq (zero_le_one.trans (h.valid n).hM)
  exact div_le_self s.D_pos.le (one_le_mul_of_one_le_of_one_le (by norm_num) hm)

/-- The offset is within the enlargement already paid for by the
spatial Gevrey estimate, even at the endpoints of the time interval. -/
theorem old_shift_fits (h : p.Ready a) (x : Space p a) (n : ℕ) (t : p.I) :
    ‖Core.General.shift x n t‖ ≤ Widths.Rb a.α (Scales.L p.b n) := by
  have hl := Scales.L_pos h.widths.base n
  have hu : StripTimes.epsilon (Scales.L p.b n) ≤ 1 := by
    unfold StripTimes.epsilon StripTimes.nextScale
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have ha := h.box.αpos
  have hD : 1 ≤ Scales.D a.α p.b n := Real.one_le_exp (by positivity)
  rw [Core.General.shift,Compactness.rep_of_mem _ t.property]
  change ‖(Core.General.offset x n).val t‖ ≤ Scales.D a.α p.b n * Scales.Q p.b (n+1)^1000
  exact ((Core.General.offset x n).property.1 t).trans
    (hu.trans (one_le_mul_of_one_le_of_one_le hD
      (one_le_pow₀ (Scales.one_le_Q p.b (n+1)))))

end Gsqg.Plane.Recovery.Offset

module

public import Gsqg.Plane.Recovery.Spread
public import Gsqg.Plane.Recovery.SpreadTail
public import Gsqg.Plane.Recovery.Far
public import Gsqg.Plane.Recovery.Split
public import Gsqg.Plane.Core.Stage

@[expose] public section

/-!
# The two far fields of the matched physical strips

The current packet is estimated on the union of all its moving supports.
The younger packet is cut off outside the actual exclusion rectangle.
Both estimates use a common Gevrey base fixed before the scale parameters.
-/

noncomputable section
open Set Filter
open scoped Real ContDiff
namespace Gsqg.Plane.Recovery
open MovingFrame StripGevrey

set_option maxRecDepth 8000
set_option maxHeartbeats 650000

/-- Smoothness and the two one-third estimates on the physical trial. -/
def FarControl (α CV Cw c b : ℝ) : Prop :=
  ∀ {p : Core.Plan} {a : StripSpace.Parameters} {d : Core.Scene p a}
    {n : ℕ} {A : Set a.enlarge.space},
    a.α = α → p.CV = CV → p.Cw = Cw → p.c = c → p.b = b →
    p.Ready a → ∀ (s : d.Stage n A), s.Matched → ∀ (x : A) {B : ℝ},
    TrajectoryBox.Control (s.frame x) (d.family.v x.val) (a.width n)
      (Scales.Q p.b (n+1)) (Scales.H p.b (n+1)) B (TrajectoryBox.outerRadius p.b n) a.α →
    (∀ t : p.I, ∀ z : Point, ‖z‖ ≤ Scales.Q p.b (n+1)^5 * TrajectoryBox.outerRadius p.b n →
      |((s.frame x).residual (a.width n) (d.family.v x.val) t z).2| ≤
        1 + 2*Scales.H p.b (n+1) *
          ‖Local.K a.α (fhat d x.val (s.frame x) t) z -
            Local.K a.α (fhat d x.val (s.frame x) t) 0‖) →
    ∀ t : p.I,
      Third a.α (p.params a n).D p.CV (p.params a n).d (p.params a n).R
        (selfField d x.val (s.frame x) t) ∧
      Third a.α (p.params a n).D p.CV (p.params a n).d (p.params a n).R
        (outerField d x.val (s.frame x) t) ∧
      ContDiff ℝ ∞ (selfField d x.val (s.frame x) t) ∧
      ContDiff ℝ ∞ (outerField d x.val (s.frame x) t)

theorem eventually_far_control {α : ℝ} (ha : 0 < α) (hu : α < 1) :
    ∃ CV₀ : ℝ, 1 ≤ CV₀ ∧ ∀ {CV Cw c : ℝ}, CV₀ ≤ CV → 2 ≤ Cw → 0 < c →
      ∀ᶠ b : ℝ in atTop, FarControl α CV Cw c b := by
  obtain ⟨CV₀,hCV₀,hfar⟩ := Far.thirds ha hu GevreyBump.cutoff GevreyBump.even
  refine ⟨CV₀,hCV₀,?_⟩
  intro CV Cw c hCV hCw hc
  filter_upwards [hfar (CM := Cw+6) (c := α*c/8) (by linarith) (by positivity),
    spread_at_scales ha hu, eventually_late ha hc] with b hthird hspread hlate
  intro p a d n A hα hcv hcw hpc hb hr s ham x B G hv t
  subst α CV Cw c b
  have hunit (y : Point) : |Core.packet a x.val n y| ≤ 1 := by
    have hy := hr.box.packet_range x.val n y
    rw [abs_of_nonneg hy.1]
    exact hy.2
  obtain ⟨U,hU,hs,hY⟩ := hspread n (motion d x.val) (s.frame x) (Core.packet a x.val n)
    G (hr.box.packet_smooth x.val n).continuous (hr.box.packet_compact x.val n) hunit
    (fun y hy => (hr.box.packet_support x.val n y hy).2) hv
  obtain ⟨hf,hfc,hfu,hfe⟩ := fhat_regular hr.box d x.val (s.frame x) t
  obtain ⟨hp,hpc,hpu,hpe⟩ := phat_regular hr.box d x.val (s.frame x) t
  obtain ⟨hm,hmc,hmu,hme⟩ := masked_regular p.γ (p.params a n).R hp hpc hpu hpe
  have hν := speed_le hr s ham x t
  have hl := hlate rfl rfl rfl hr t hν
  obtain ⟨hself,houter⟩ := hthird n
  have hs' := hself hf hfc hfu hfe hν hU (hs t) hY
  have ho' := houter hm hmc hmu hme hl
  have hd := (p.params a n).d_pos
  have hD := (p.params a n).D_pos
  exact ⟨Third.mono hD hd (zero_le_one.trans hCV₀) hCV hs',
    Third.mono hD hd (zero_le_one.trans hCV₀) hCV ho',
    Far.smooth GevreyBump.cutoff hd _ _ hf.measurable hfc hfu,
    Far.smooth GevreyBump.cutoff hd _ _ hm hmc hmu⟩

end Gsqg.Plane.Recovery

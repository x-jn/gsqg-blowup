module

public import Gsqg.Plane.Recovery.Spread
public import Gsqg.Plane.Recovery.SpreadGeneralScale
public import Gsqg.Plane.Recovery.FarOffset

@[expose] public section

/-!
# The displaced far fields of the matched physical strips

The support bound for the current packet is taken in the true frame.
The younger scalar is masked there by the complement of a translated
rectangle. Each far velocity is centered at the true origin and then
evaluated in the reference coordinates. These operations preserve the
trace condition and need no symmetry.
-/

noncomputable section
open Set Filter
open scoped Real ContDiff
namespace Gsqg.Plane.Recovery.Offset
open MovingFrame StripGevrey
open StripTrace (Free)
open Core.General (packet shift Space Scene)

set_option maxRecDepth 12000
set_option maxHeartbeats 650000

/-- Every admissible shift fits into one cutoff length. -/
theorem shift_le_cutoff {p : Core.Plan} {a : StripSpace.Parameters}
    (hr : p.Ready a) (x : Space p a) (n : ℕ) (t : p.I)
    (hd : 1 ≤ (p.params a n).d) : ‖shift x n t‖ ≤ (p.params a n).d := by
  have hl := Scales.L_pos hr.widths.base n
  have hu : StripTimes.epsilon (Scales.L p.b n) ≤ 1 := by
    unfold StripTimes.epsilon StripTimes.nextScale
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  rw [Core.General.shift,Compactness.rep_of_mem _ t.property]
  exact ((Core.General.offset x n).property.1 t).trans (hu.trans hd)

/-- Smoothness, trace zero and both one-third estimates in reference coordinates. -/
def FarControl (α CV Cw c b : ℝ) : Prop :=
  ∀ {p : Core.Plan} {a : StripSpace.Parameters} {d : Scene p a}
    {n : ℕ} {A : Set (Space p a)},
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
      ContDiff ℝ ∞ (outerField d x.val (s.frame x) t) ∧
      (∀ z, Free (selfField d x.val (s.frame x) t) z) ∧
      (∀ z, Free (outerField d x.val (s.frame x) t) z)

theorem eventually_far_control {α : ℝ} (ha : 0 < α) (hu : α < 1) :
    ∃ CV₀ : ℝ, 1 ≤ CV₀ ∧ ∀ {CV Cw c : ℝ}, CV₀ ≤ CV → 2 ≤ Cw → 0 < c →
      ∀ᶠ b : ℝ in atTop, FarControl α CV Cw c b := by
  obtain ⟨CV₀,hCV₀,hfar⟩ := Far.centered_thirds ha hu GevreyBump.cutoff
  refine ⟨CV₀,hCV₀,?_⟩
  intro CV Cw c hCV hCw hc
  filter_upwards [hfar (CM := Cw+6) (c := α*c/8) (by linarith) (by positivity),
    spread_at_scales ha hu, eventually_late_gain ha hc, eventually_unit_cutoff ha (Cw+6)]
      with b hthird hspread hlate hcut
  intro p a d n A hα hcv hcw hpc hb hr s ham x B G hv t
  subst α CV Cw c b
  have hunit (y : Point) : |packet x.val n y| ≤ 1 := by
    have hy := hr.packet_range x.val n y
    rw [abs_of_nonneg hy.1]
    exact hy.2
  obtain ⟨U,hU,hs,hY⟩ := hspread n (motion d x.val) (s.frame x) (packet x.val n)
    G (hr.packet_smooth x.val n).continuous (hr.packet_compact x.val n) hunit
    (fun y hy => (hr.packet_support x.val n y hy).2) hv
  obtain ⟨hf,hfc,hfu⟩ := fhat_regular hr d x.val (s.frame x) t
  obtain ⟨hp,hpc,hpu⟩ := phat_regular hr d x.val (s.frame x) t
  let r := shift x.val n t
  have hr' : ‖r‖ ≤ (p.params a n).d := shift_le_cutoff hr x.val n t (hcut n)
  let m := Far.Displaced.outside (StripSource.region p.γ (p.params a n).R) r
    (phat d x.val (s.frame x) t)
  have hm : Measurable m := hp.measurable.indicator
    (Far.shiftedMask_measurable
      (StripSource.region_compact p.γ (p.params a n).R).measurableSet r).compl
  have hmc : HasCompactSupport m := Far.indicator_compact hpc _
  have hmu : ∀ y, m y ∈ Icc (0:ℝ) 1 := Far.indicator_unit hpu _
  have hν := speed_le hr s ham x t
  have hl := late_le hr s ham x t
  rw [hr.lower] at hl
  obtain ⟨hself,houter⟩ := hthird n
  have hs' := hself hf hfc hfu hν hU (hs t) hY r hr'
  have ho' := houter hm hmc hmu (hl.trans (hlate n)) r hr'
  have hd := (p.params a n).d_pos
  have hD := (p.params a n).D_pos
  exact ⟨Third.mono hD hd (zero_le_one.trans hCV₀) hCV hs',
    Third.mono hD hd (zero_le_one.trans hCV₀) hCV ho',
    Far.shifted_smooth (Far.smooth GevreyBump.cutoff hd a.α (speed d x.val (s.frame x) t)
      hf.measurable hfc hfu) r,
    Far.shifted_smooth (Far.smooth GevreyBump.cutoff hd a.α (late d x.val (s.frame x) t)
      hm hmc hmu) r,
    Far.shifted_free (Far.free GevreyBump.cutoff hd a.α (speed d x.val (s.frame x) t)
      hf.measurable hfc hfu) r,
    Far.shifted_free (Far.free GevreyBump.cutoff hd a.α (late d x.val (s.frame x) t)
      hm hmc hmu) r⟩

end Gsqg.Plane.Recovery.Offset

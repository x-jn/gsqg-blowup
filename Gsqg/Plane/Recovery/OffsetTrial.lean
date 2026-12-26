module

public import Gsqg.Plane.Recovery.OffsetConstants
public import Gsqg.Plane.Recovery.OffsetEstimate
public import Gsqg.Plane.Recovery.FarAssigned

/-!
# Instantiation on the matched strip

The reference velocity is evaluated at the displaced point in its
fixed chart. The other profiles keep their true material labels.
-/

@[expose] public section
noncomputable section

open Set Real
namespace Gsqg.Plane.Recovery.Offset

open Core.General (Space Scene packet normalized amplitude mass shift offset stripVelocity InputReads)
open Scales ComparisonScales

set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

variable {p : Core.Plan} {a : StripSpace.Parameters} {d : Scene p a}
  {n : ℕ} {A : Set (Space p a)} {Z K C J : ℝ}

theorem shift_small (x : Space p a) (hm : Margins a.α p.γ a.c p.Cw C p.b n) (t : p.I) :
    ‖shift x n t‖ ≤ p.γ/16 := by
  rw [shift,Compactness.rep_of_mem _ t.property]
  exact ((offset x n).property.1 t).trans hm.2.2.1

def trial (hr : p.Ready a) (s : d.Stage n A) (ham : s.Matched) (x : A)
    {u : RealStrip.Datum (p.params a n)}
    (reads : InputReads u (d.M n x.val) (s.reference x) (s.frame x)
      (fun t => V₀ d x.val (s.frame x) t) (fun t => source d x.val (s.frame x) t))
    {W : Path}
    (o : Output (s.frame x) (p.params a n).R (a.width n) (p.params a n).M
      (Q p.b (n+1)) p.Cw p.γ (s.shift x) (packet x.val n) W (stripVelocity u W))
    {m : ℕ} {B : ℕ → ℝ}
    (hs3 : RealStrip.StripMollify.S3 (p.params a n).R (a.width n) (p.params a n).M m B
      (fun z => W 0 (z + shift x.val n 0)) (packet x.val n))
    (hode : ∀ t ∈ p.I, HasDerivWithinAt (shift x.val n) ((s.frame x).drift t (shift x.val n t) +
      stripVelocity u W t (shift x.val n t)) p.I t)
    (hG : TrajectoryBox.Control (s.frame x) (d.family.v x.val) (a.width n)
      (Q p.b (n+1)) (H p.b (n+1)) Z (TrajectoryBox.outerRadius p.b n) a.α)
    (hk : Cutoff a.α K C) (hj : ComparisonField.PlaneBound a.α J)
    (he : p.T * ComparisonField.allowance a.α a.c p.CV J p.b n ≤ p.γ/8)
    (hb : Bounds a.α a.c p.γ K p.Cw p.C (p.CV^2/3) p.b n)
    (hm : Margins a.α p.γ a.c p.Cw C p.b n) :
    Data (motion d x.val) (s.frame x) := by
  have hn (t : p.I) : speed d x.val (s.frame x) t ∈ Icc 0 (2 * H p.b (n+1)) :=
    Ioc_subset_Icc_self (speed_bound hr s ham x t)
  have hh := hr.relative_mass x.val n
  rw [hr.scale] at hh
  have hT := hm.1
  have hH := hm.2.1
  have hscale := hm.2.2.2
  have hs := (hk.control (p.params a n).d_pos).1
  have hw := (hk.control (p.params a n).d_pos).2.2

  exact {
    w := a.width n
    D := D a.α p.b n
    E := depth p.b p.Cw n
    Q := Q p.b (n+1)
    Cw := p.Cw
    γ := p.γ
    ε := mass x.val (n+1) / amplitude x.val n
    c := 16*C*H p.b (n+1)
    q := packet x.val n
    p := normalized x.val n
    a := shift x.val n
    W := W
    U := stripVelocity u W
    G := fun r => correction d x.val (s.frame x) r (W r)
    geometry := hG.geometry hb.gap hb.upper hb.deep hb.spacing
    time := hb.time
    large := hb.large
    extent := hb.gap
    Cw_nonneg := by linarith only [hr.cw]
    depth := rfl
    gap := hr.widths.positive
    gap_small := hr.γle
    eps := hh.1
    eps_small := (mul_le_mul_of_nonneg_left hh.2
      (by linarith only [hb.gap] : 0 ≤ 1 + 2*D a.α p.b n)).trans hscale.1
    cost := mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hk.constant)) (H_pos _ _).le
    gain := hscale.2.2.1
    escape := hscale.2.2.2
    prefactor := hscale.2.1
    M_cont := hG.matrix
    q_unit := hs3.range
    p_unit := hr.normalized_unit x.val n
    plateau := by
      intro y hy
      refine hs3.plateau y ?_
      rw [one_div,inv_mul_eq_div]
      exact hy
    tail := hr.normalized_tail x.val n hb hr.scale
    strip := o
    offset := fun r hr' => shift_small x.val hm ⟨r,hr'⟩
    ode := hode
    reference := by
      intro r hr' y hy
      let t : p.I := ⟨r,hr'⟩
      exact reference_estimate hw hk.constant hH (hn t) (o.range _ hr') (o.support _ hr')
        (reads.plan_external hr (s.member x) (ham x) hj he hT W t y hy)
    split := formula_inner hr s ham x reads o
    localEstimate := by
      intro r hr' z V hV hy
      let t : p.I := ⟨r,hr'⟩
      exact correction_estimate (q := fhat d x.val (s.frame x) t)
        (p := phat d x.val (s.frame x) t) (W := W t) (z := z)
        hw hk.constant hH (hn t) hr.widths.positive (p.params a n).R_pos hh.1
        (shift_small x.val hm t) (phat_regular hr d x.val (s.frame x) t).2.2 hs hV hy
  }

end Gsqg.Plane.Recovery.Offset

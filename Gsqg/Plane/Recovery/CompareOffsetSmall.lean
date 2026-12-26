module

public import Gsqg.Plane.Recovery.CompareOffsetSample
public import Gsqg.Plane.Recovery.OffsetOutput
public import Gsqg.Plane.Recovery.OffsetReady

/-!
# The half-width test on the closed physical time interval

At a matched amplitude the true speed equals the prediction clock. The
matrix is sampled at the same displacement used in the moving profile.
-/

@[expose] public section
noncomputable section

open Set Real

namespace Gsqg.Plane.Recovery.Offset

open MovingFrame ComparisonScales Scales
open Core.General (Space Scene shift)
open VelocityPhysical (cutoff)

set_option maxRecDepth 12000

variable {p : Core.Plan} {a : StripSpace.Parameters} {d : Scene p a} {n : ℕ}
  {A : Set (Space p a)} {K c B : ℝ} {q₀ : Field} {W : Path} {U : Velocity}

/-- The smallness field of the recovered matrix for every matched trial
whose comparison has reached the inner square. -/
theorem small (hr : p.Ready a) (s : d.Stage n A) (ham : s.Matched) (x : A)
    (out : Output (s.frame x) (p.params a n).R (a.width n) (p.params a n).M
      (Q p.b (n+1)) p.Cw p.γ (s.shift x) q₀ W U)
    (hc : 0 ≤ K ∧ ∀ z : Point, z ≠ 0 →
      ‖fderiv ℝ (cutoff a.α GevreyBump.ρ (p.params a n).d) z‖ ≤
        K * Kernel.radius z ^ (-2-a.α))
    (hb : Bounds a.α c p.γ K p.Cw p.C B p.b n)
    (hB : p.CV^2 / 3 ≤ B) (hcaps : ComparisonData.Caps a.α p.b)
    (ha : ∀ t : p.I, ‖shift x.val n t‖ ≤ p.γ/16)
    (hthird : ∀ t : p.I, StripGevrey.Third a.α (p.params a n).D p.CV (p.params a n).d
      (p.params a n).R (selfField d x.val (s.frame x) t))
    (hp : ∀ t : p.I, ∀ z, Kernel.radius z ≤ 2*p.γ → fhat d x.val (s.frame x) t z = 1)
    (hs : ∀ t : p.I, ∀ z : Point, ‖z‖ ≤ D a.α p.b n →
      |fhat d x.val (s.frame x) t z - W t (z + shift x.val n t)| ≤
        exp (-depth p.b p.Cw n / 2)) :
    ∀ t ∈ p.I, FirstStretch.Box (d.M (n+1) x.val t -
      PredictionRate.predicted (s.frame x) (TimeChange.speed a.α (H p.b (n+1)) p.T (s.frame x).g)
        (selfMatrix a.α (p.params a n).d W (shift x.val n)) t)
      (FirstStretch.error (L p.b (n+1)) / 2) := by
  intro r hr'
  let t : p.I := ⟨r,hr'⟩
  have hm : Measurable (W t) :=
    (continuousOn_univ.mp (out.cont.uncurry_left t.val t.property)).measurable
  have h := (sampled hr d x.val (s.frame x) t hm (out.range _ t.property)
    (out.plateau _ t.property) hc.1 hc.2 hb hB hcaps (speed_le hr s ham x t) (ha t)
    (hthird t) (hp t) (hs t)).2
  rw [speed_eq hr s ham x t] at h
  exact h

end Gsqg.Plane.Recovery.Offset

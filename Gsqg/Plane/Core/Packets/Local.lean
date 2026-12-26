module

public import Gsqg.Plane.Extension

/-!
# Restriction of a stored profile to one cell

A uniform support gap separates every later profile from the boundary of
the storage cell. On an open cover of the plane its restriction is either
the original profile or the zero function. These same two charts transfer
continuity of every spatial jet with respect to the parameters.
-/

@[expose] public section
noncomputable section

open Set Filter Real Metric
open scoped Topology ContDiff

namespace Gsqg.Plane.Core.Packets

open StripSpace

theorem mem_cell {z : Point} (hz : ‖z‖ ≤ π) : z ∈ cell := by
  rwa [← Successive.chart_eq_cell, Successive.Chart, mem_closedBall_zero_iff]

theorem neg_mem_cell (z : Point) : -z ∈ cell ↔ z ∈ cell := by
  rw [← Successive.chart_eq_cell, Successive.Chart, mem_closedBall_zero_iff,
    mem_closedBall_zero_iff, norm_neg]

variable {f g : Field} {z : Point}

theorem near (he : EqOn f g cell) (hz : ‖z‖ < π) : f =ᶠ[𝓝 z] g := by
  filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds hz)] with y hy
  exact he (mem_cell hy.le)

theorem far (hs : ∀ y, f y ≠ 0 → ‖y‖ ≤ π / 2) (hz : π / 2 < ‖z‖) :
    f =ᶠ[𝓝 z] fun _ => 0 := by
  filter_upwards [continuousAt_id.norm.eventually (lt_mem_nhds hz)] with y hy
  exact by_contra fun h => (hs y h).not_gt hy

theorem smooth (he : EqOn f g cell) (hs : ∀ y, f y ≠ 0 → ‖y‖ ≤ π / 2)
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ f := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  rcases lt_or_ge ‖y‖ π with hy|hy
  · exact hg.contDiffAt.congr_of_eventuallyEq (near he hy)
  · exact contDiffAt_const.congr_of_eventuallyEq (far hs ((half_lt_self pi_pos).trans_le hy))

theorem even (he : EqOn f g cell) (hs : ∀ y, f y ≠ 0 → ‖y‖ ≤ π / 2)
    (hg : ∀ y, g (-y) = g y) (y : Point) : f (-y) = f y := by
  rcases lt_or_ge ‖y‖ π with hy|hy
  · have hm := mem_cell hy.le
    rw [he ((neg_mem_cell _).mpr hm),he hm,hg]
  · have h := (half_lt_self pi_pos).trans_le hy
    rw [(far hs (show π / 2 < ‖-y‖ by rwa [norm_neg])).eq_of_nhds,(far hs h).eq_of_nhds]

variable {X : Type*} [TopologicalSpace X] {F G : X → Field}

theorem jets (he : ∀ x, EqOn (F x) (G x) cell) (hs : ∀ x y, F x y ≠ 0 → ‖y‖ ≤ π / 2)
    (k : ℕ) (hg : Continuous fun p : X × Point => iteratedFDeriv ℝ k (G p.1) p.2) :
    Continuous fun p : X × Point => iteratedFDeriv ℝ k (F p.1) p.2 := by
  apply continuous_iff_continuousAt.mpr
  intro p
  rcases lt_or_ge ‖p.2‖ π with hp|hp
  · apply hg.continuousAt.congr_of_eventuallyEq
    filter_upwards [continuous_snd.norm.continuousAt.eventually (gt_mem_nhds hp)] with q hq
    exact ((near (he q.1) hq).iteratedFDeriv ℝ k).eq_of_nhds
  · have hh := (half_lt_self pi_pos).trans_le hp
    have hc : Continuous fun q : X × Point =>
        iteratedFDeriv ℝ k (fun _ : Point => (0:ℝ)) q.2 :=
      ((contDiff_const : ContDiff ℝ ∞ (fun _ : Point => (0:ℝ))).continuous_iteratedFDeriv
        (by simp)).comp continuous_snd
    apply hc.continuousAt.congr_of_eventuallyEq
    filter_upwards [continuous_snd.norm.continuousAt.eventually (lt_mem_nhds hh)] with q hq
    exact ((far (hs q.1) hq).iteratedFDeriv ℝ k).eq_of_nhds

theorem values (h : Continuous fun p : X × Point => iteratedFDeriv ℝ 0 (F p.1) p.2) :
    Continuous fun p : X × Point => F p.1 p.2 := by
  exact base.continuous.comp h

end Gsqg.Plane.Core.Packets

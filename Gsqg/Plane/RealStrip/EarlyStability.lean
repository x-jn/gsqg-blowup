module

public import Gsqg.EarlyStability
public import Gsqg.Plane.RealStrip.StripMollify

@[expose] public section

/-!
# Stability on the full closed interval

The weighted estimate and moving-join comparison hold for arbitrary
solutions of the real transport equations. Only the final mollification
step needs the slice condition without a parity constraint.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.EarlyStability

open Set Filter Topology
open EarlyHigher (Time)
open EarlyTransport (read)
open Gsqg.EarlyStability (State Valid KernelBound Coefficients Join initial Ball)
open Gsqg.Plane.RealStrip.StripMollify (Slice initial_continuous_dependence)

variable {T : ℝ}

/-- Local uniform convergence of the initial trace implies global
uniform convergence of each jet after cutoff and convolution. -/
theorem mollified {R e u K d M : ℝ} {g : Point → Point}
    {s : ℕ → ℝ} {a : State T} {c : ∀ n, State (s n)}
    (hg : KernelBound d M g) (ha : Valid K g a) (hc : ∀ n, Valid K g (c n))
    (hT : 0 ≤ T) (hs : ∀ n, 0 ≤ s n) (hs' : Tendsto s atTop (𝓝 T))
    (hco : Coefficients a c) (hj : Join a c)
    (hf : Slice (read a.w 0)) (hF : ∀ n, Slice (read (c n).w 0))
    (hR : 1 ≤ R) (hu : 0 < u) (he : 0 < e) (k : ℕ) :
    TendstoUniformly
      (fun n => iteratedFDeriv ℝ k (Gsqg.StripMollify.initial R e u (read (c n).w 0)))
      (iteratedFDeriv ℝ k (Gsqg.StripMollify.initial R e u (read a.w 0))) atTop :=
  initial_continuous_dependence hf hF hR hu he
    (initial hg ha hc hT hs hs' hco hj) k

variable {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {U : X → ℝ → Point → ℝ}

/-- A converging sequence of observation points eventually stays in
one spatial ball, even when its limiting time is a joining time or
an endpoint of the closed physical interval. -/
theorem joint_of_ball
    (hc : ∀ x, ContinuousOn (U x).uncurry (Icc 0 T ×ˢ (univ : Set Point)))
    (h : ∀ (u : ℕ → X) x, Tendsto u atTop (𝓝 x) → ∀ R : ℝ,
      TendstoUniformlyOn (fun n => (U (u n)).uncurry) (U x).uncurry atTop
        (Icc 0 T ×ˢ Ball R)) :
    Continuous (fun p : X × Time T × Point => U p.1 p.2.1 p.2.2) := by
  rw [continuous_iff_seqContinuous]
  intro p a hp
  let z : ℕ → ℝ × Point := fun n => ((p n).2.1, (p n).2.2)
  have hz : Tendsto z atTop (𝓝 ((a.2.1 : ℝ), a.2.2)) :=
    ((continuous_subtypeVal.tendsto _).comp hp.snd_nhds.fst_nhds).prodMk_nhds
      hp.snd_nhds.snd_nhds
  have hv : Tendsto (fun n => U a.1 (z n).1 (z n).2) atTop (𝓝 (U a.1 a.2.1 a.2.2)) :=
    (hc a.1 _ ⟨a.2.1.property,trivial⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hz,Eventually.of_forall fun n =>
        ⟨(p n).2.1.property,trivial⟩⟩)
  let R := ‖a.2.2‖ + 1
  have hr : ‖a.2.2‖ < R := lt_add_one _
  have hb := h (fun n => (p n).1) a.1 hp.fst_nhds R
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hp.snd_nhds.snd_nhds.norm.eventually (gt_mem_nhds hr),
    Metric.tendstoUniformlyOn_iff.mp hb _ (half_pos hε),
    Metric.tendsto_nhds.mp hv _ (half_pos hε)] with n hn h₁ h₂
  have hm : z n ∈ Icc 0 T ×ˢ Ball R :=
    ⟨(p n).2.1.property,mem_closedBall_zero_iff.mpr hn.le⟩
  refine (dist_triangle _ (U a.1 (z n).1 (z n).2) _).trans_lt ?_
  exact (add_lt_add ((dist_comm _ _).trans_lt (h₁ _ hm)) h₂).trans_eq (add_halves _)

end Gsqg.Plane.RealStrip.EarlyStability

module

public import Gsqg.EarlySpectral
public import Gsqg.Plane.RealStrip.EarlyLate

@[expose] public section

/-!
# Spectral input to the real physical solution

The mixed measure, constant extension, and comparison at fixed
frequencies are unchanged. The same representation gives both a
global comparison at the respective joins and the estimates needed
for continuity on the entire closed slab.
-/

noncomputable section
open Set Filter Topology
namespace Gsqg.Plane.RealStrip.EarlySpectral

open Gsqg.EarlySpectral (Fourier Represents Primed same_time)
open Gsqg.EarlyLate (joined W_distance)
open Gsqg.EarlyData (initial matrix)
open Gsqg.ComparisonResidual (slab)
open Gsqg.Plane.RealStrip.EarlyLate (Graphs)
open Gsqg.Plane.RealStrip.EarlyUniform (Dependence)
open ClockContinuity (vel)
open TimeChange (freq)
open MovingFrame (Frame Mat)
open EarlyHigher (Time)
open EarlyKernel (Domain)

section Sequence

variable {X : Type*} {T M H α D C d R γ c₁ L f Q Q₀ B C₀ l c e a target : ℝ}
    {F₀ : Weighted.Front}
    {A : X → ℝ → Mat} {F : ∀ x, Frame T (A x)}
    {τ : X → ℝ} {b₀ : X → ℝ → ℝ} {m : ℕ}
    {q : X × Time T → Class α D C d R} {θ : X × Time T → ExteriorGaussian.Source}
    {ht : ∀ x, τ x ∈ Icc 0 T} {w : ∀ x, Domain (τ x) → ℝ}
    {G : X → LevelGraph.Point → ℝ} {V : X → Velocity} {x : X} {u : ℕ → X}
    {U : X → Fourier Q₀ F₀.ε}

/-- The two joining times can be in either order. The resulting
convergence is global in space since the horizontal argument is
identical at the assigned frequency threshold. -/
theorem join (h : Graphs F₀ F M H f Q q θ G w V)
    (hc : Represents T Q₀ F₀.ε τ (vel α H F) G U)
    (ha : ∀ y, ClockContinuity.lam f F y (τ y) = target)
    (hu : Primed U x u) :
    TendstoUniformly (fun n => joined F₀ F f G w (u n) (τ (u n)))
      (joined F₀ F f G w x (τ x)) atTop := by
  obtain ⟨P,hp⟩ := LevelVelocity.front_bound F₀
  have hf (y : X) := LevelVelocity.frequency (F y) (h.mat y)
    ((h.time y).1.trans (h.time y).2) h.positive
    (show Icc (τ y) T ⊆ Icc 0 T from Icc_subset_Icc (h.time y).1.le le_rfl)
  have ht (y : X) : τ y ≤ T := (h.time y).2.le
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hd⟩ := exists_pos_mul_lt hε (4*(P:ℝ))
  unfold Primed at hu
  filter_upwards [hu.eventually (gt_mem_nhds hδ)] with n hn z
  rw [h.late (le_refl (τ x)),h.late (le_refl (τ (u n)))]
  refine lt_of_le_of_lt (W_distance (X := z.1) (X' := z.1) (Y := z.2)
    (h.scalar x).admissible (h.scalar (u n)).admissible (uniqueDiffOn_Icc (h.time x).2)
    (uniqueDiffOn_Icc (h.time (u n)).2) (hf x).1 (hf (u n)).1
    (left_mem_Icc.mpr (ht x)) (left_mem_Icc.mpr (ht (u n))) hp hδ.le ?_) hd
  intro y hy
  have he : freq f T (F x).g (τ x) = freq f T (F (u n)).g (τ (u n)) :=
    (ha x).trans (ha (u n)).symm
  rw [he,hc.trace ht x _ hy,hc.trace ht (u n) _ hy]
  exact (same_time (hc.member x) (hc.member (u n)) _ _ hy).trans hn.le

variable [TopologicalSpace X] [FirstCountableTopology X]

/-- Reduction of (S5) to extended spectral convergence, with
projection and data topologies as in §5.11. -/
theorem outputs (h : Graphs F₀ F M H f Q q θ G w V)
    (hs : EarlyData.Solved m l c B C₀ M H f GevreyBump.ρ F q θ ht w)
    (hd : EarlyData.Data M γ c₁ L q θ)
    (hcoeff : ClockContinuity.Coefficients α H f Q₀ F b₀ τ)
    (hclock : ∀ x, TimeChange.Change (τ x) T (vel α H F x))
    (hc : Represents T Q₀ F₀.ε τ (vel α H F) G U)
    (hv : ∀ (u : ℕ → X) x, Tendsto u atTop (𝓝 x) → Primed U x u)
    (hu : ∀ x, ContinuousOn (joined F₀ F f G w x).uncurry (slab (Icc 0 T)))
    (he : 0 < e) (ha : 0 < a) :
    Dependence T (initial R e a w)
      (matrix α d GevreyBump.ρ T (joined F₀ F f G w)) (joined F₀ F f G w) := by
  exact h.outputs hs hd hcoeff (fun u x hux =>
    hc.converges (fun y => (ht y).1) hclock (hv u x hux) (hcoeff.limits h.positive ht hux).clock)
    hu he ha

end Sequence
end Gsqg.Plane.RealStrip.EarlySpectral

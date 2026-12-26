module

public import Gsqg.Plane.RealStrip.EarlyData
public import Gsqg.Plane.RealStrip.EarlyStability

@[expose] public section

/-!
# From moving joins to uniform dependence

A single estimate on each spatial ball controls the joined scalar at
all times. Its two consequences are convergence of the initial jets and
convergence of the derivative of the velocity at the origin.
-/

noncomputable section
open Set Filter Topology
namespace Gsqg.Plane.RealStrip.EarlyUniform

open EarlyKernel (Domain)
open EarlyHigher (Time)
open ExteriorGaussian (Source)
open MovingFrame (Mat Frame)
open Gsqg.EarlyData (initial matrix)
open Gsqg.EarlyStability (Stitched Late Plateau Ball)
open Gsqg.Plane.RealStrip.EarlyData (Data Solved state)
open Gsqg.Plane.RealStrip.EarlyStability (mollified joint_of_ball)

variable {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
  {α D B C d R M γ c₁ L T H f Q l c C₀ e a : ℝ}
  {A : X → ℝ → Mat} {F : ∀ x, Frame T (A x)}
  {t : X → ℝ} {b₀ : X → ℝ → ℝ}
  {q : X × Time T → Class α D C d R} {θ : X × Time T → Source}
  {ht : ∀ x, t x ∈ Icc 0 T} {w : ∀ x, Domain (t x) → ℝ}
  {u : ℕ → X} {x : X} {m : ℕ} {ρ : ℝ → ℝ} {U : X → ℝ → Point → ℝ}

/-- Dependence of the initial jet, the matrix path, and the entire
scalar before choosing a sampling path. -/
structure Dependence (T : ℝ) (q₀ : X → Field) (A : X → Time T → Mat)
    (U : X → ℝ → Point → ℝ) : Prop where
  value : ∀ z, Continuous fun x => q₀ x z
  jets : ∀ k, Continuous fun x => UniformFun.ofFun (iteratedFDeriv ℝ k (q₀ x))
  matrix : Continuous fun x => UniformFun.ofFun (A x)
  joint : Continuous fun p : X × Time T × Point => U p.1 p.2.1 p.2.2

set_option maxHeartbeats 600000 in
/-- The three limits use the same weighted comparison and the same
late overlap, for a single sequence and its limit. -/
theorem outputs
    (hd : Data M γ c₁ L q θ) (hs : Solved m l c B C₀ M H f ρ F q θ ht w)
    (hρ : ContDiff ℝ 2 ρ) (hr : ∀ x, 1 ≤ |x| → ρ x = 0)
    (hc : ClockContinuity.Coefficients α H f Q F b₀ t) (hf : 0 < f)
    (hp : ∀ y, Plateau T (U y)) (hu : Tendsto u atTop (𝓝 x))
    (st : ∀ y, Stitched (state M H F q θ ht w y) T (U y))
    (hl : Late (st x) (fun n => st (u n)))
    (he : 0 < e) (ha : 0 < a) :
    (∀ k, TendstoUniformly (fun n => iteratedFDeriv ℝ k (initial R e a w (u n)))
      (iteratedFDeriv ℝ k (initial R e a w x)) atTop) ∧
    TendstoUniformly (fun n => matrix α d ρ T U (u n)) (matrix α d ρ T U x) atTop ∧
    ∀ r : ℝ, TendstoUniformlyOn (fun n => (U (u n)).uncurry) (U x).uncurry atTop
      (Icc 0 T ×ˢ Ball r) := by
  have hh := hc.limits hf ht hu
  have hco := hd.coefficients hh hu ht w
  obtain ⟨K,hv,hv'⟩ := hs.uniform_valid hc.physical hu
  obtain ⟨_,hg⟩ := Gsqg.EarlyStability.kernel (κ := HeatKernel.coefficient α)
    hd.alpha hd.upper hρ (fun y hy => hr y hy.le) hd.cutoff
  refine ⟨?_,hl.gradient hρ hr hd.alpha hd.upper hd.cutoff hv hv' hh.joining hco (hp x)
    (fun n => hp (u n)),hl.ball hg hv hv' hh.joining hco⟩
  intro k
  exact mollified hg hv hv' (ht x).1 (fun n => (ht (u n)).1) hh.joining hco
    (hl.join hh.joining) (hs.slice x) (fun n => hs.slice (u n))
    (by linarith [hd.radius]) ha he k

set_option maxHeartbeats 600000 in
/-- The fixed compact support is common to the family. The topology
on its jets is the product over all orders of the uniform topologies. -/
theorem continuous_outputs
    (hd : Data M γ c₁ L q θ) (hs : Solved m l c B C₀ M H f ρ F q θ ht w)
    (hρ : ContDiff ℝ 2 ρ) (hr : ∀ x, 1 ≤ |x| → ρ x = 0)
    (hc : ClockContinuity.Coefficients α H f Q F b₀ t) (hf : 0 < f)
    (hp : ∀ y, Plateau T (U y))
    (st : ∀ y, Stitched (state M H F q θ ht w y) T (U y))
    (hl : ∀ (u : ℕ → X) x, Tendsto u atTop (𝓝 x) → Late (st x) (fun n => st (u n)))
    (hU : ∀ x, ContinuousOn (U x).uncurry (Icc 0 T ×ˢ (univ : Set Point)))
    (he : 0 < e) (ha : 0 < a) :
    Dependence T (initial R e a w) (matrix α d ρ T U) U := by
  have hh := fun (u : ℕ → X) x (hu : Tendsto u atTop (𝓝 x)) =>
    outputs hd hs hρ hr hc hf hp hu st (hl u x hu) he ha
  refine ⟨?_,?_,?_,joint_of_ball hU (fun u x hu => (hh u x hu).2.2)⟩
  · intro z
    rw [continuous_iff_seqContinuous]
    intro u x hu
    have hj := (((hh u x hu).1 0).tendsto_at z)
    have h₁ := ((continuousMultilinearCurryFin0 ℝ Point ℝ).continuous.tendsto
      (iteratedFDeriv ℝ 0 (initial R e a w x) z)).comp hj
    simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_def,
      LinearIsometryEquiv.apply_symm_apply] using h₁
  · intro k
    rw [continuous_iff_seqContinuous]
    intro u x hu
    exact UniformFun.tendsto_iff_tendstoUniformly.mpr ((hh u x hu).1 k)
  · rw [continuous_iff_seqContinuous]
    intro u x hu
    exact UniformFun.tendsto_iff_tendstoUniformly.mpr (hh u x hu).2.1

end Gsqg.Plane.RealStrip.EarlyUniform

module

public import Gsqg.FirstStageFamily
public import Gsqg.OuterOffer

@[expose] public section

/-!
# The initial-jet and matrix topology in Proposition 5.13(v)

The fixed-scale bounds hold for every order, uniformly in the forcing.
On the resulting compact subset of the product of jet spaces, pointwise
values determine the entire profile. The matrix output is continuously
parametrized in the uniform norm on the closed physical time interval.
-/

noncomputable section
namespace Gsqg.FirstStageContinuity

open Set Filter FirstStretch MovingFrame
open StripSpace (Parameters Profile bounded value value_derivatives continuous_value ofSmooth)
open StripMap (FirstResult)
open StripSource (Family)
open Outer (FirstStage FirstDatum firstMatrix Initial)
open FirstMatrix (Graph)
open FirstTransport (first)
open FirstStageFamily (Depends)
open scoped Topology ContDiff GraphFront

set_option maxRecDepth 12000

variable {a : Parameters} {γ τ f L α δ c C : ℝ} {P : Weighted.Front}
    {X : Type*} [TopologicalSpace X] {w : WaveResolvent.Space P 0}

def readout (a : Parameters) (p : a.first) := value p.val

theorem embedding (a : Parameters) : Topology.IsClosedEmbedding (readout a) := by
  let : CompactSpace a.first := isCompact_iff_compactSpace.mp (StripSpace.compact_profiles _ _ _)
  have hi : Function.Injective (readout a) := by
    intro p q he
    apply Subtype.ext
    funext n
    apply ContinuousMap.ext
    intro z
    have hh := congrArg (fun g : Field => iteratedFDeriv ℝ n g z) he
    change iteratedFDeriv ℝ n (value p.val) z = iteratedFDeriv ℝ n (value q.val) z at hh
    rwa [value_derivatives p.property.1,value_derivatives q.property.1] at hh
  exact Continuous.isClosedEmbedding
    (continuous_pi fun z => (continuous_value z).comp continuous_subtypeVal) hi

theorem jets (g : X → Field) (h : ∀ x, FirstResult a (g x))
    (hc : ∀ z, Continuous fun x => g x z) :
    Continuous fun x => ofSmooth (g x) (h x).smooth.1 := by
  let F : X → a.first := fun x => ⟨_,(h x).mem⟩
  have he : (readout a) ∘ F = g := by
    funext x z
    rfl
  have hF : Continuous F := (embedding a).isEmbedding.continuous_iff.mpr
    (he.symm ▸ continuous_pi hc)
  exact hF.subtypeVal

/-- In particular, the convergence is uniform on the period cell at
each order. The actual derivatives are spatial full Fréchet derivatives. -/
theorem uniform_on_cell (g : X → Field) (h : ∀ x, FirstResult a (g x))
    (hc : ∀ z, Continuous fun x => g x z) (x : X) (n : ℕ) :
    TendstoUniformlyOn (fun y => iteratedFDeriv ℝ n (g y)) (iteratedFDeriv ℝ n (g x))
      (𝓝 x) cell := by
  have h₀ := ((continuous_apply n).comp (jets g h hc)).tendsto x
  exact ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp h₀ cell isCompact_Icc

section Family

variable {v : Family a.enlarge (time (a.L 0))}

def initial (s : FirstStage a v γ c C f τ) (x : a.enlarge.space) : Profile :=
  ofSmooth (s.W x 0) (s.initial x).smooth.1

def path (s : FirstStage a v γ c C f τ) :
    C(a.enlarge.space,C(Icc 0 (time (a.L 0)),Mat)) :=
  (⟨_,s.matrix⟩ : C(a.enlarge.space × Icc 0 (time (a.L 0)),Mat)).curry

theorem pair (s : FirstStage a v γ c C f τ) :
    Continuous fun x => (initial s x,path s x) :=
  (jets (fun x => s.W x 0) s.initial s.continuous).prodMk (path s).continuous

theorem convergence (s : FirstStage a v γ c C f τ) (x : a.enlarge.space) :
    (∀ n : ℕ, TendstoUniformlyOn (fun y => iteratedFDeriv ℝ n (s.W y 0))
        (iteratedFDeriv ℝ n (s.W x 0)) (𝓝 x) cell) ∧
      TendstoUniformly
        (fun y t => firstMatrix v s.W y (t : Icc 0 (time (a.L 0))))
        (fun t => firstMatrix v s.W x t) (𝓝 x) :=
  ⟨uniform_on_cell (fun i => s.W i 0) s.initial s.continuous x,
    ContinuousMap.tendsto_iff_tendstoUniformly.mp ((path s).continuous.tendsto x)⟩

end Family

/-- The simultaneous choice of solutions for all data in the outer
parameter space can also be required to satisfy the full output topology. -/
theorem assigned (h : Initial a γ c C f τ) :
    ∀ v : Family a.enlarge (time (a.L 0)), FirstDatum (a := a) v γ →
      ∃ s : FirstStage a v γ c C f τ, Continuous fun x => (initial s x,path s x) :=
  fun v hv => ⟨(h v hv).some,pair _⟩

private theorem at_time {Y : Type*} [TopologicalSpace Y] (f : X × Y → ℝ) (y : Y)
    (h : Continuous f) : Continuous (fun x => f (x,y)) :=
  h.comp (continuous_id.prodMk continuous_const)

set_option maxHeartbeats 1000000 in
/-- The same argument works on the entire space of allowed cell sources,
with no reference to an outer fixed point or even to the outer iteration. -/
theorem outputs [FirstCountableTopology X] {Z : X → LevelGraph.Point → ℝ}
    (u : Depends P L f Z) (hg : ∀ i, Graph P w L f (Z i))
    (hL : 0 < L) (ha : 0 < α) (hu : α < 1) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hs : ∀ i t, t ∈ full L → SmoothPeriodic (first P f δ (Z i) t))
    (hi : ∀ i, FirstResult a (first P f δ (Z i) 0)) :
    ∃ A : C(X,C(full L,Mat)),
      (∀ i t, A i t =
        δ^α • fderiv ℝ (Synthesis.velocity α (first P f δ (Z i) t)) 0) ∧
      Continuous (fun i => (ofSmooth (first P f δ (Z i) 0) (hi i).smooth.1,A i)) := by
  let A := (⟨_,u.matrix hg hL ha hu hd hd' hs⟩ : C(X × full L,Mat)).curry
  refine ⟨A,fun _ _ => rfl,(jets _ hi ?_).prodMk A.continuous⟩
  intro z
  let t : full L := ⟨0,le_rfl,by unfold time; positivity⟩
  apply at_time (fun r : X × full L => first P f δ (Z r.1) r.2 z) t
  exact u.point hg hL δ z

end Gsqg.FirstStageContinuity

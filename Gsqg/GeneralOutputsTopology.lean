module

public import Gsqg.GeneralOutputs
public import Gsqg.StripSpace

@[expose] public section

/-!
# Restricting (S5) to input families

§6 uses the ordinary compact-open topology on every derivative. Here
we pass from the fixed compact support in Proposition 5.1 to exactly
the profile tower of the outer construction. The restriction to any
continuous family requires no countability hypothesis on the family.
-/

noncomputable section
namespace Gsqg.GeneralOutputs.S5

open Set Topology TopologicalSpace
open scoped ContDiff Distributions
open MovingFrame (Mat)
open EarlyHigher (Time)
open StripSpace (Tensor Profile ofSmooth)

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {R a T : ℝ} {q₀ : X → Field} {A : X → ℝ → Mat}

variable (h : S5 R a T q₀ A)

include h in
theorem comp {i : Y → X} (hi : Continuous i) :
    S5 R a T (q₀ ∘ i) (A ∘ i) :=
  ⟨fun y => h.smooth (i y),fun y => h.support (i y),fun y => h.time (i y),
    fun z => (h.value z).comp hi,fun k => (h.jets k).comp hi,h.matrix.comp hi⟩

def profile (x : X) : Profile := ofSmooth (q₀ x) (h.smooth x)

theorem profile_apply (x : X) (k : ℕ) (z : Point) :
    h.profile x k z = iteratedFDeriv ℝ k (q₀ x) z := rfl

theorem profile_value (x : X) : StripSpace.value (h.profile x) = q₀ x := by
  funext z
  simp only [StripSpace.value,profile_apply,iteratedFDeriv_zero_eq_comp,
    Function.comp_apply,StripSpace.base,LinearIsometryEquiv.apply_symm_apply]


include h in
theorem joint (k : ℕ) :
    Continuous fun z : X × Point => iteratedFDeriv ℝ k (q₀ z.1) z.2 := by
  have hf := h.fixed
  rw [ContDiffMapSupportedIn.continuous_iff_comp] at hf
  have hk := hf k
  have hj := (hk.comp (show Continuous (Prod.fst : X × Point → X) from continuous_fst)).eval
    continuous_snd
  simp only [Function.comp_def,ContDiffMapSupportedIn.structureMapCLM_top_apply] at hj
  exact hj

include h in
theorem joint_value : Continuous fun z : X × Point => q₀ z.1 z.2 := by
  simpa only [Function.comp_def,iteratedFDeriv_zero_eq_comp,
    LinearIsometryEquiv.apply_symm_apply] using
      (continuousMultilinearCurryFin0 ℝ Point ℝ).continuous.comp (h.joint 0)

include h in
theorem joint_matrix : Continuous fun z : X × Time T => A z.1 z.2 :=
  (h.continuous_trace.comp continuous_fst).eval continuous_snd

theorem continuous_profile : Continuous h.profile :=
  continuous_pi fun k => ContinuousMap.continuous_of_continuous_uncurry _ (h.joint k)

theorem outer : Continuous fun x => (h.profile x,h.trace x) :=
  h.continuous_profile.prodMk h.continuous_trace

/-- In particular all spatial derivatives converge uniformly on any
fixed compact set, jointly with the entire matrix time trace. -/
theorem restrict (K : Compacts Point) (k : ℕ) :
    Continuous fun x => ((h.profile x k).restrict (K : Set Point),h.trace x) := by
  refine Continuous.prodMk (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
    h.continuous_trace
  exact (h.joint k).comp (continuous_fst.prodMk continuous_snd.subtypeVal)


end Gsqg.GeneralOutputs.S5

module

public import Gsqg.GeneralEarly
public import Gsqg.FrameExistence

@[expose] public section

/-!
# Independence of time extensions and H4 representatives in (S1)–(S3)

An admissible strip datum fixes its matrix only on the closed time slab.
The normalised first column may be chosen by different existence
constructions on the ordinary strip and the outer ladder. The scalar
and initial datum below remain unchanged, even in the residual and
integrated estimate on the original assigned fields.
-/

noncomputable section
namespace Gsqg.GeneralEarly

open Set MeasureTheory
open MovingFrame (Frame Mat)
open ExteriorGaussian (Source)
open FrameExistence (Fundamental)
open scoped Topology

set_option maxRecDepth 12000
set_option maxHeartbeats 650000

variable {T : ℝ} {M N : ℝ → Mat}

/-- Equality of the actual first axis on the entire common closed slab. -/
theorem frames (F : Frame T M) (G : Frame T N)
    (hc : ContinuousOn N (Icc 0 T)) (he : EqOn M N (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, F.g t = G.g t ∧ F.e t = G.e t := by
  intro t ht
  obtain ⟨Y,hY,_⟩ := FrameExistence.exists_unique (ht.1.trans ht.2) hc
  have hM : Fundamental T M Y := by
    refine ⟨hY.initial,?_⟩
    intro u hu
    rw [he hu]
    exact hY.deriv u hu
  have hF := FrameExistence.frame_eq (hc.congr he) hM F ht
  have hG := FrameExistence.frame_eq hc hY G ht
  exact ⟨hF.1.trans hG.1.symm,hF.2.trans hG.2.symm⟩

theorem coefficients (F : Frame T M) (G : Frame T N)
    (hc : ContinuousOn N (Icc 0 T)) (he : EqOn M N (Icc 0 T)) (α l Hp : ℝ) :
    EqOn F.drift G.drift (Icc 0 T) ∧ EqOn (weight F α l Hp) (weight G α l Hp) (Icc 0 T) := by
  have h := frames F G hc he
  constructor
  · intro t ht
    funext z
    rw [MovingFrame.Frame.drift,MovingFrame.Frame.drift,he ht,(h _ ht).2]
  intro t ht
  unfold weight TimeChange.speed
  rw [(h _ ht).1,(h T (right_mem_Icc.mpr (ht.1.trans ht.2))).1]

/-- This also applies when one of the two fields is the pointwise
source used in a physical decomposition. -/
theorem convolution {f g : Field} (he : f =ᵐ[volume] g) (k : Point → Point) (z : Point) :
    Kernel.convolve k f z = Kernel.convolve k g z := by
  rw [Kernel.convolve_eq,Kernel.convolve_eq]
  exact integral_congr_ae (he.mono fun _ h => congrArg (· • _) h)

section Assigned

open StripSpace StripSource Scales
open ComparisonAssembly (Exterior)
open ComparisonGeneral (matrix_cont)

variable {a : Parameters} {b C CV γ Cw : ℝ} {j : ℕ}
    {A : a.space → ℝ → Mat} {F : ∀ x, Frame (b^40) (A x)}
    {G : AssignedExterior.Geometry F j C γ} {v : Family a (b^40)}
    {x : a.space} {E : Exterior G v GevreyBump.ρ CV Cw}
    {U : Frame (b^40) M} {V : Icc 0 (b^40) → Point → Point}
    {θ : Icc 0 (b^40) → Source} {V₀ V₁ : Velocity}
    {m : ℕ} {W : Path} {q₀ : Field} {B : ℕ → ℝ}

/-- Projection onto the physical result with an independently selected
frame. Neither the graph trace nor the mollifier is selected again. -/
theorem Result.transfer
    (h : Result U a.α (Cw+6) (L b j) (H b j) γ (Widths.w (L b j)) V θ V₀ V₁ W q₀ m B)
    (hM : EqOn M (A x) (Icc 0 (b^40)))
    (hV : ∀ t z, V t z = StripProjection.coord (E.V (x,t)) [] z)
    (hθ : ∀ t, (θ t : Field) =ᵐ[volume] v.source G.m γ (x,t)) :
    ComparisonResidual.Result E x W q₀ m B := by
  obtain ⟨hd,hw⟩ := coefficients U (F x) (matrix_cont G x) hM a.α (L b j) (H b j)
  have hs (t : ℝ) (ht : t ∈ Icc 0 (b^40)) :
      self U a.α (Cw+6) (L b j) (H b j) W t =
        ComparisonAssembly.self a.α (F x) j GevreyBump.ρ Cw W t := by
    funext z
    rw [self,hw ht]
    rfl
  refine ⟨h.smooth,h.profile,?_,?_,h.initial⟩
  · intro t z hz
    have hr := h.residual t z hz
    rw [assigned,hd t.property,hV t z,convolution (hθ t),hs t t.property] at hr
    exact hr
  refine le_of_eq_of_le ?_ h.integral
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (by positivity : 0 ≤ b^40)]
  intro t ht
  unfold ComparisonAssembly.supRate
  rw [hs t ht]

end Assigned
end Gsqg.GeneralEarly

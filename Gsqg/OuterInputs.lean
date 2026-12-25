module

public import Gsqg.OuterSelection

@[expose] public section

/-! The actual four inputs to a general strip and the first exterior
source. The maps below operate on the entire compact domain before any
fixed point is chosen. -/
noncomputable section
namespace Gsqg.Outer
open Set Filter StripSpace StripSpace.Parameters StripSource StripMap FirstStretch
  MeasureTheory MovingFrame

set_option maxRecDepth 12000

variable {α γ c C cA CA c₀ β lo hi τ Cρ CV Cw : ℝ} {ρ : ℝ → ℝ}
  {a : Parameters} {ha : 0 < a.α} {hu : a.α < 1}
  {hd : StripData.Conclusions a.enlarge}
  {v : Family a.enlarge (time (a.L 0))} {n : ℕ}

abbrev FirstDatum (v : Family a.enlarge (time (a.L 0))) (γ : ℝ) :=
  Admissible (volume.restrict cell) (firstRegion γ a.δ)
    (Real.exp (-(a.c/2) * a.L 0)) (v.firstSource γ)

structure Inputs (s : Stage (a := a) v ha hu hd c C τ n)
    (γ : ℝ) (ρ : ℝ → ℝ) (CV Cw : ℝ) where
  G : AssignedExterior.Geometry (b := a.L 0) (a := a.enlarge)
    (s.p.frame v n ha hu hd (Prediction.nonnegative _)) n C γ
  E : ComparisonAssembly.Exterior G v ρ CV Cw
  reference : Continuous fun z : a.enlarge.space × Icc 0 (time (a.L 0)) =>
    b₀ (s.p.base z.1) (s.frame z.1) z.2
  smooth : AssignedFixed.FieldData (a := a.enlarge) (b := a.L 0) a.α
    (Scales.D a.α (a.L 0) n) CV (ComparisonAssembly.cutoffLength a.α (a.L 0) Cw n)
    (Widths.Rb a.α (a.L n)) (fun p => StripProjection.coord (E.V p) [])
  rough : Admissible volume (region γ (Widths.Rb a.α (a.L n)))
    (Real.exp (-(a.c/2) * a.L (n+1))) (v.source G.m γ)

variable {s : Stage (a := a) v ha hu hd c C τ n}

/-- All assigned fields meet the strip conditions. The data are built
before testing for a match of outputs with the passive family. -/
theorem supply_inputs (hα : 0 < α) (h1 : α < 1) (hcut : HeatCutoff.Cutoff ρ Cρ)
    (hw : 0 ≤ Cw) (hC : 1 ≤ C) (hv : 1 ≤ CV) :
    ∀ᶠ b : ℝ in atTop, ∀ {a : Parameters}, a.α = α → a.L 0 = b →
    ∀ {ha : 0 < a.α} {hu : a.α < 1} {hd : StripData.Conclusions a.enlarge},
    a.L = Scales.L (a.L 0) → Small a.enlarge C →
    ∀ (v : Family a.enlarge (time (a.L 0))),
      FirstDatum (a := a) v γ ∧
      ∀ n (s : Stage (a := a) v ha hu hd c C τ n), Nonempty (Inputs s γ ρ CV Cw) := by
  have hm : 0 ≤ Cw + 6 := by linarith
  filter_upwards [AssignedFixed.assign hα h1 hm hcut hC hv] with b h
  intro a he eb ha hu hd hl hs v
  subst b
  refine ⟨(v.sources ha hu hd hs γ).1,?_⟩
  intro n s
  obtain ⟨G,⟨E⟩,_⟩ := h (a := a.enlarge) he hl v s.p n ha hu hd
    (Prediction.nonnegative _) (γ := γ) s.bounds
  obtain ⟨h₃,h₄⟩ := AssignedFixed.inputs E ha hu hd hs
  exact ⟨G,E,AssignedStretch.joint_reference s.p v n ha hu hd (Prediction.nonnegative _),h₃,h₄⟩

/-- A call to S on the projected field supplies exactly the data needed
for a single comparison. -/
structure Response {s : Stage (a := a) v ha hu hd c C τ n}
    (I : Inputs s γ ρ CV Cw) (c₀ β cA CA lo hi : ℝ) where
  p : Packet s c₀ β cA CA lo hi
  W : a.enlarge.space → Path
  strip : ∀ x, ComparisonAssembly.Strip I.E x (p.q x) (W x)
  matrix : ∀ x, ∀ t : Icc 0 (time (a.L 0)), p.A (x,t) =
    fderiv ℝ (Kernel.convolve
      (VelocityPhysical.cutoff a.α ρ (ComparisonAssembly.cutoffLength a.α (a.L 0) Cw n))
      (W x t)) 0

def Response.realize {I : Inputs s γ ρ CV Cw} (r : Response I c₀ β cA CA lo hi) :
    Realized s γ c₀ β cA CA lo hi ρ CV Cw :=
  ⟨r.p,I.G,I.E,r.W,r.strip,r.matrix⟩

end Gsqg.Outer

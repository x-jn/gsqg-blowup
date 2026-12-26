module

public import Gsqg.Plane.Core.Plan
public import Gsqg.Plane.Core.Input.Identity
public import Gsqg.Plane.Recovery.Frames
public import Gsqg.Plane.Recovery.FarKernel
public import Gsqg.GevreyBump

/-! # The three smooth terms and the source in the moving plane

All entries are evaluated on the true transported scalar. The singular
self-field and the young scalar in the central rectangle are assigned
to the strip equation.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace Gsqg.Plane.Recovery
open MovingFrame
open StripSpace (Parameters)

variable {p : Core.Plan} {a : Parameters} (d : Core.Scene p a)
  {n : ℕ} (x : a.enlarge.space) (F : Frame p.T (d.M n x)) (t : ℝ)

def motion : Motion a.α p.T (d.family.v x) :=
  ⟨d.family.Φ x, d.family.Ψ x, (d.family.flow x).toMotion⟩

def fhat : Field := Core.packet a x n ∘ d.family.Ψ x t ∘ F.A (a.width n) t

def phat : Field := Core.normalized a x n ∘ d.family.Ψ x t ∘ F.A (a.width n) t

def speed : ℝ := a.amplitude x.val (n+1) * (F.δ (a.width n) t) ^ (-a.α)

def late : ℝ := VelocitySplit.mass x (n+1) * (F.δ (a.width n) t) ^ (-a.α)

/-- The field before restricting the young scalar to the central rectangle. -/
def source : Field := fun z =>
  (F.δ (a.width n) t)^(-a.α) * Core.rest a x (n+1) (d.family.Ψ x t (F.A (a.width n) t z))

def prefixFieldVelocity (j : ℕ) : Point → Point :=
  Local.K a.α (Core.prefixField a d.q d.σ x j ∘ d.family.Ψ x t) + d.family.V x t

def old : Point → Point := fun z =>
  F.B (a.width n) t (prefixFieldVelocity d x t n (F.A (a.width n) t z) -
    d.M n x t (F.A (a.width n) t z))

def selfField : Point → Point :=
  Far.field a.α GevreyBump.ρ (p.params a n).d (speed d x F t) (fhat d x F t)

def outerField : Point → Point :=
  Far.field a.α GevreyBump.ρ (p.params a n).d (late d x F t)
    ((StripSource.region p.γ (p.params a n).R)ᶜ.indicator (phat d x F t))

def V₀ : Point → Point := old d x F t + selfField d x F t + outerField d x F t

theorem source_eq (h : Core.Box a) (z : Point) :
    source d x F t z = late d x F t * phat d x F t z := by
  simp only [source, late, phat, Function.comp_apply]
  rw [mul_comm (VelocitySplit.mass x (n+1)), mul_assoc, h.mass_normalized]

theorem late_eq (h : Core.Box a) :
    late d x F t = speed d x F t * (VelocitySplit.mass x (n+1) / a.amplitude x.val (n+1)) := by
  have hm := h.amplitude_pos x (n+1)
  rw [late, speed]
  field_simp

end Gsqg.Plane.Recovery

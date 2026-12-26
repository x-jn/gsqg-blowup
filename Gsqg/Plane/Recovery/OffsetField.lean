module

public import Gsqg.Plane.Core.General.Stage
public import Gsqg.Plane.Recovery.FarDisplaced
public import Gsqg.StripSource

/-! # The physical inputs of the translated strip equation

The packet, tail, and old field are stored in true coordinates. The
arguments of the external velocity and of the source are reference
coordinates. In particular the amplitude of the tail is the trial mass
even before the current amplitude has been matched.
-/

@[expose] public section
noncomputable section
open Set
namespace Gsqg.Plane.Recovery.Offset

open MovingFrame
open Core.General (Space Scene packet normalized amplitude mass rest prefixField shift)
open StripSpace (Parameters)

set_option maxRecDepth 12000
set_option maxHeartbeats 500000

variable {p : Core.Plan} {a : Parameters} (d : Scene p a)
  {n : ℕ} (x : Space p a) (F : Frame p.T (d.M n x)) (t : ℝ)

def fhat : Field := packet x n ∘ d.family.Ψ x t ∘ F.A (a.width n) t

def phat : Field := normalized x n ∘ d.family.Ψ x t ∘ F.A (a.width n) t

def speed : ℝ := amplitude x n * (F.δ (a.width n) t) ^ (-a.α)

def late : ℝ := mass x (n+1) * (F.δ (a.width n) t) ^ (-a.α)

def source : Field := fun z =>
  (F.δ (a.width n) t)^(-a.α) * rest x (n+1)
    (d.family.Ψ x t (F.A (a.width n) t (z - shift x n t)))

def prefixFieldVelocity (j : ℕ) : Point → Point :=
  Core.relativeK a.α (prefixField d.q d.σ x j ∘ d.family.Ψ x t) + d.family.V x t

def old : Point → Point := fun z =>
  F.B (a.width n) t (prefixFieldVelocity d x t n (F.A (a.width n) t z) -
    d.M n x t (F.A (a.width n) t z))

def selfField : Point → Point :=
  Far.shifted (Far.field a.α GevreyBump.ρ (p.params a n).d (speed d x F t)
    (fhat d x F t)) (shift x n t)

def outerField : Point → Point :=
  Far.shifted (Far.field a.α GevreyBump.ρ (p.params a n).d (late d x F t)
    (Far.Displaced.outside (StripSource.region p.γ (p.params a n).R) (shift x n t)
      (phat d x F t))) (shift x n t)

def V₀ : Point → Point :=
  (fun z => old d x F t (z - shift x n t)) + selfField d x F t + outerField d x F t

theorem old_zero (ht : t ∈ p.I) : old d x F t 0 = 0 := by
  have h : d.family.V x t 0 = 0 := by
    have hv := (d.family.background x).small _ ht 0
    rw [norm_zero,mul_zero,norm_le_zero_iff] at hv
    exact hv
  simp only [old,prefixFieldVelocity,Pi.add_apply,map_zero,Core.relativeK_zero,h,add_zero,sub_zero]

theorem V₀_shift (ht : t ∈ p.I) : V₀ d x F t (shift x n t) = 0 := by
  simp only [V₀,Pi.add_apply,sub_self,old_zero d x F t ht,selfField,outerField,
    Far.shifted_center,add_zero]

end Gsqg.Plane.Recovery.Offset

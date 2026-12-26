module

public import Gsqg.ComparisonSlow
public import Gsqg.Plane.RealStrip.SlowResult
public import Gsqg.Plane.RealStrip.EarlyGraph

@[expose] public section

/-!
# The slow graph for the real strip

The extension of the running frequency in the Fourier construction agrees
with the physical frequency only on the closed time slab. Replace it on
that slab, including both endpoint derivatives, before restricting the
physical velocity to the moving joining time.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.ComparisonSlow

open Set
open LevelGraph (W cylinder)
open LevelVelocity (slice transport_differential)
open StripTimes (q)
open SlowProfile (output)

set_option maxRecDepth 16000

variable {m : ℕ} {P : Weighted.Front} {α T D M R CV Cw l : ℝ}

theorem change_scale {H a : ℝ} {I : Set ℝ} {Y : LevelGraph.Point → ℝ}
    {lam lam' ν χ β : ℝ → ℝ} {g : Point → Point} {V : EarlyKernel.Domain a → Point}
    (h : EarlyGraph.Slow m P l H I Y lam ν χ β g V)
    (hl : EqOn lam lam' I) : EarlyGraph.Slow m P l H I Y lam' ν χ β g V := by
  have hw : EqOn (W (Weighted.p P) lam' Y) (W (Weighted.p P) lam Y) (cylinder I) := by
    rintro ⟨⟨t,x⟩,y⟩ hx
    rw [LevelGraph.W_eq_profile,LevelGraph.W_eq_profile,hl hx.1.1]
  have hsm := h.smooth.congr hw
  refine ⟨h.sub,h.regular,h.admissible,h.initial,?_,?_,hsm,?_⟩
  · intro t
    rw [← hl (h.sub t.property)]
    exact h.slices t
  · intro t
    rw [← hl (h.sub t.property)]
    exact h.size t
  · intro t x
    have ht := h.sub t.property
    have hs : slice (W (Weighted.p P) lam' Y) t = slice (W (Weighted.p P) lam Y) t :=
      funext fun z => hw (show ((t.val,z.1),z.2) ∈ cylinder I from ⟨⟨ht,trivial⟩,trivial⟩)
    have he := h.equation t x
    dsimp only at he ⊢
    rw [transport_differential h.smooth h.regular ht] at he
    rw [transport_differential hsm h.regular ht,hs,
      fderivWithin_congr' hw (show ((t.val,x.1),x.2) ∈ cylinder I from ⟨⟨ht,trivial⟩,trivial⟩)]
    exact he

def read (p : SlowStrip.Scales) (hp : p.T = T)
    (V : Icc 0 T → Class α D CV (D/(100*M)) R) (t : p.I) : Class α D CV (D/(100*M)) R :=
  V ⟨t,t.property.1,t.property.2.trans_eq hp⟩

/-- The same Fourier solution with all its estimates and uniqueness
property is retained, including the running minimum. -/
def Spectral (P : Weighted.Front) (m : ℕ) (l Cw K : ℝ) (lam ν χ β : ℝ → ℝ)
    (V : Icc 0 T → Class α D CV (D/(100*M)) R) (Y : LevelGraph.Point → ℝ) : Prop :=
  ∃ (p : SlowStrip.Scales) (hp : p.T = T) (u : p.Fourier (VerticalJet.domain P.ε) (m+2)),
    p.c = q l ^ (-(3*(Cw+6)+1)) * D ∧ p.L = l^2 ∧
    (∀ t ∈ Icc 0 T, p.scale t = lam t ∧ p.bar t = SlowStrip.running lam t) ∧
    SlowResult.Result P (D/(100*M)) l K ν χ β (read p hp V) u ∧ Y = output u

theorem Spectral.slow {a K : ℝ} {Y : LevelGraph.Point → ℝ} {lam ν χ β : ℝ → ℝ}
    {V : Icc 0 T → Class α D CV (D/(100*M)) R}
    (h : Spectral P m l Cw K lam ν χ β V Y) (ht : a ≤ T) :
    EarlyGraph.Slow m P l (m+2).factorial (Icc 0 T) Y lam ν χ β
      (VelocityPhysical.cutoff α GevreyBump.ρ (D/(100*M)))
      (fun z : EarlyKernel.Domain a =>
        ExteriorPotential.velocity (V (Gsqg.EarlyStability.incl ht z.1)) M z.2) := by
  obtain ⟨p,rfl,u,_,_,he,hs,rfl⟩ := h
  exact change_scale (hs.early (Icc_subset_Icc_right ht)) fun _ h => (he _ h).1

end Gsqg.Plane.RealStrip.ComparisonSlow

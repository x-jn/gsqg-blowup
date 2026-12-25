module

public import Gsqg.WaveKernel
public import Gsqg.KernelIdentification

@[expose] public section

/-!
# Physical multiplier of the linear wave equation

The same signed profile occurs in the subtracted constant shear and
in the smooth convolution. Identify both pieces before multiplying by
the signed frequency. At frequency zero the horizontal derivative
vanishes even if the input has a nonzero mean.
-/

noncomputable section
open MeasureTheory Set
open scoped Gsqg.GraphFront

namespace Gsqg.WaveAtomLinear

open Weighted (Front both)
open GraphFront (signed)
open VerticalJet (Jet domain coord)
open WaveResolvent (Space smoothTerm)
open WaveKernel (value)

variable (F : Front) (he : F.ε ≤ 1/10) {α : ℝ} (ha : 0 < α) (h1 : α < 1)
  {m : ℕ} {l : ℝ}

theorem domain_eq : both F = domain F.ε :=
  (KernelProfile.both_eq F).trans (union_comm _ _)

/-- The profile vanishes outside the two faces. Thus the term in the
physical symbol agrees with the whole-line convolution in the resolvent. -/
theorem integral_eq (α κ : ℝ) (u : Space F m) (y : ℝ) :
    (∫ t in domain F.ε, (FrozenKernel.G α |κ| (y-t) : ℂ) * signed F t * value F m u t) =
      smoothTerm F (α := α) |κ| u y := by
  rw [← domain_eq F, smoothTerm,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := both F)
      (f := fun v => (FrozenKernel.G α |κ| (y-v) : ℂ) * WaveResolvent.source F u v)
      (by intro v hv; rw [WaveResolvent.source, GraphExistence.rep_out _ hv, mul_zero])]
  simp only [WaveResolvent.source_eq, Pi.mul_apply, mul_assoc, value]

include he ha h1 in
theorem full_eq (κ : ℝ) (u : Space F m) (w : Jet (domain F.ε) m)
    (hw : ∀ v : ℝ, GraphIncrement.profile w v = value F m u v) (y : ℝ) :
    KernelInfinity.full α (signed F) κ y w =
      smoothTerm F (α := α) |κ| u y -
        ((∫ v, FrozenKernel.G α 0 v * Weighted.p F (y-v) : ℝ) : ℂ) * value F m u y := by
  have hs : KernelExpansion.shear α (KernelInfinity.coeff α) (fun _ => 1)
      (KernelInfinity.offset α) (signed F) (domain F.ε) y =
      (TruncatedDrift.U α F.ε (Weighted.p F) y : ℂ) :=
    KernelIdentification.infinite_shear ha h1 (KernelProfile.Signed.front F he) y
  rw [KernelInfinity.full, hs, WaveResolvent.drift_eq F ha h1 he]
  simp_rw [hw]
  rw [integral_eq F]
  ring

/-- The degenerate graph generator at radial frequency zero annihilates
every input. This argument never evaluates a divergent scalar multiplier. -/
theorem zero (u : Space F m) (y : both F) :
    coord (both F) m 0 (WaveResolvent.linear F ha h1 m 0 u) y = 0 := by
  rw [WaveResolvent.linear, ite_eq_right (lt_irrefl _), neg_zero]
  change coord (both F) m 0 (-GraphFront.graphOperator F ha h1 m 0 0 u) y = 0
  rw [map_neg, neg_apply, GraphFront.graphOperator_zero]
  simp

include he in
theorem multiplier (κ : ℝ) (u : Space F m) (w : Jet (domain F.ε) m)
    (hw : ∀ v : ℝ, GraphIncrement.profile w v = value F m u v) (y : both F) :
    ((κ : ℂ) * Complex.I) * KernelInfinity.full α (signed F) κ y w =
      value F m (WaveResolvent.linear F ha h1 m κ u) y := by
  by_cases hk : κ = 0
  · subst κ
    rw [value, Compactness.rep_of_mem _ y.property, zero]
    simp
  rw [full_eq F he ha h1 κ u w hw]
  simp only [value, Compactness.rep_of_mem _ y.property]
  rw [WaveResolvent.linear_zero F ha h1 m hk,
    ← WaveResolvent.term_eq F ha h1 (abs_pos.mpr hk), mul_comm (κ : ℂ)]

include he in
theorem linear_all (l : ℝ) (u : ℤ → Space F 1) (f : ℝ → Jet (domain F.ε) 1)
    (hf : ∀ k : ℤ, ∀ y : ℝ, GraphIncrement.profile (f k) y = value F 1 (u k) y)
    (x : ℝ) (y : domain F.ε) (k : ℤ) :
    KernelAssembly.linearDx α (signed F) l x y f k =
      Multilinear.phase (k*x) * value F 1 (WaveResolvent.linear F ha h1 1 (l*k) (u k)) y := by
  have hy : (y : ℝ) ∈ both F := (domain_eq F).ge y.property
  rw [KernelAssembly.linearDx, mul_comm (k:ℝ) l]
  exact congrArg (Multilinear.phase (k*x) * ·)
    (multiplier F he ha h1 (l*k) (u k) (f k) (hf k) ⟨y,hy⟩)

include he in
/-- Specialization to the positive wave scale and zero-mean series. -/
theorem linear (_hp : 0 < l) (u : ℤ → Space F 1) (_hu : u 0 = 0)
    (f : ℝ → Jet (domain F.ε) 1)
    (hf : ∀ k : ℤ, ∀ y : ℝ, GraphIncrement.profile (f k) y = value F 1 (u k) y)
    (x : ℝ) (y : domain F.ε) (k : ℤ) :
    KernelAssembly.linearDx α (signed F) l x y f k =
      Multilinear.phase (k*x) * value F 1 (WaveResolvent.linear F ha h1 1 (l*k) (u k)) y :=
  linear_all F he ha h1 l u f hf x y k

end Gsqg.WaveAtomLinear

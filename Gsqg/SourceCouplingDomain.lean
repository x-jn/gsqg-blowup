module

public import Gsqg.SourceCoupling
public import Gsqg.SlowProjection
public import Gsqg.GraphFront

@[expose] public section

/-!
# The nonlinear potential on the two physical strips

Pass from the front-indexed jet to the jet indexed by its numerical
width. At each arity the spectral product agrees almost everywhere
on the full product measure, including all atomic tuples.
-/
noncomputable section
open Set MeasureTheory Filter
open scoped Gsqg.GraphFront ENNReal
namespace Gsqg.SourceCouplingDomain

open Weighted (Front both)
open SlowProjection (front)
open VerticalJet (Jet domain)
open GraphLinear (Data)
open GraphLinearJet (space)
open KernelExpansion (form)
open Mixed (mixed)
open Multilinear (frequencies mode spectral)
open SourceCoupling (Q)
open GraphFront (signed)

variable {F : Front} (P : Data (both F)) (v : space mixed P.L (both F))
    {u : ℝ → Jet (domain F.ε) 1}

theorem diagonal_eq (hu : ∀ᵐ k ∂mixed, front F 1 (v.val k) = u k)
    (x : ℝ) (y : both F) (j : ℕ) :
    GraphDirectional.diagonal P v x y j =
      form mixed P.α P.c P.χ (fun t => (P.p t : ℂ)) P.L x y u j := by
  have hq : ∀ᵐ k ∂frequencies (Fin (j+2)) mixed, ∀ i,
      front F 1 (v.val (k i)) = u (k i) :=
    ae_all_iff.mpr fun i =>
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin (j+2) => mixed) i).ae hu
  rw [GraphDirectional.diagonal,GraphLinearJet.form_eq]
  apply integral_congr_ae
  filter_upwards [hq] with k hk
  have he (i : Fin (j+2)) : GraphIncrement.profile (u (k i)) =
      Compactness.rep (VerticalJet.coord (both F) 1 0 (v.val (k i))) := by
    rw [← hk i,GraphIncrement.profile]
    exact SlowProjection.reindex_rep (SlowProjection.both_eq F) _ _
  simp only [ModeIntegral.Family.term,GraphLinearJet.family,Pi.zero_apply,
    iteratedDeriv_zero,Fintype.card_fin,KernelTaylor.modeTerm,spectral,mode,he,
    VerticalJet.component_eq _ _ (Nat.zero_le 1)]
  rfl

theorem expand (hu : ∀ᵐ k ∂mixed, front F 1 (v.val k) = u k)
    (x : ℝ) (y : both F) :
    Q P v x y = ∑' j, form mixed P.α P.c P.χ (fun t => (P.p t : ℂ)) P.L x y u j :=
  tsum_congr (diagonal_eq P v hu x y)

theorem expand_signed (hu : ∀ᵐ k ∂mixed, front F 1 (v.val k) = u k)
    (x : ℝ) (y : both F) (hp : P.p = Weighted.p F) :
    Q P v x y = ∑' j, form mixed P.α P.c P.χ (signed F) P.L x y u j := by
  rw [expand P v hu,hp]
  rfl

theorem mass (hu : ∀ᵐ k ∂mixed, front F 1 (v.val k) = u k) (ρ : ℝ) (m : ℕ) :
    AnalyticGraph.mass mixed m ρ P.L v.val = AnalyticGraph.mass mixed m ρ P.L u := by
  apply lintegral_congr_ae
  filter_upwards [hu] with k hk
  rw [← hk,← ofReal_norm,← ofReal_norm,(front F 1).norm_map]

theorem synthesis (hu : ∀ᵐ k ∂mixed, front F 1 (v.val k) = u k) (x : ℝ) :
    front F 1 (StarProduct.synth mixed v.val x) = StarProduct.synth mixed u x := by
  let T := (front F 1).toContinuousLinearEquiv.toContinuousLinearMap
  change T (StarProduct.synth mixed v.val x) = _
  rw [← StarProduct.synth_map T v.property.2.1]
  apply integral_congr_ae
  filter_upwards [hu] with k hk
  exact congrArg (fun a : Jet (domain F.ε) 1 => Complex.exp (↑(k*x) * Complex.I) • a) hk

end Gsqg.SourceCouplingDomain

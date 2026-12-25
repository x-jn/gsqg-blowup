module

public import Gsqg.LateSourcePhysical
public import Gsqg.LateSpectralInput

@[expose] public section

/-!
# The common source in the signed selector

The same regular path enters the residual and difference estimates
and the proof of continuous dependence. The low-frequency scalar is
retained in the per-frequency right-hand side of the evolution.
-/
noncomputable section
open Set MeasureTheory Filter
open scoped Gsqg.GraphFront ComplexConjugate
namespace Gsqg.LateSourceAssembly

open Weighted (Front)
open LateSpace (Params Space)
open LateSpectralLimit (Ambient Frame Data)
open LateParameters (Prepared)
open LateContraction (ball)
open StripTimes (q)
open LateSourceAggregate (Remainder Estimates)
open LateSourceParts (discrepancy)
open LateSourceScale (Realizes Origin)
open LateSourcePhysical (Potential source st_src)
open LateSourceSymmetry (reflect)
open LateSpectralInput (read)

set_option maxRecDepth 8500
set_option maxHeartbeats 850000

variable {F : Front} {p : Params} {α d R x l Z C A b c₀ Λ B K : ℝ}
    {n₆ n₇ : ℕ} {ha : 0 < α} {h1 : α < 1} {hf : CriticalBand.Thin α F}

def Symmetric (p : Params) (U : LateSourceScale.Field F p) : Prop :=
  ∀ t x y, conj (U t x y) = U t x y ∧ U t (-x) (reflect y) = U t x y

theorem Symmetric.add {U V : LateSourceScale.Field F p}
    (h : Symmetric p U) (g : Symmetric p V) : Symmetric p (U+V) := by
  intro t x y
  simp only [Pi.add_apply,map_add,(h t x y).1,(g t x y).1,(h t x y).2,(g t x y).2,
    and_self]

theorem symmetric (P : Potential F p) (hl : Symmetric p P.linear)
    (hq : ∀ z, ‖z‖ ≤ ball p.Q → Symmetric p (P.quadratic z))
    (hs : ∀ z, ‖z‖ ≤ ball p.Q → Symmetric p (P.shear z))
    (he : ∀ z, ‖z‖ ≤ ball p.Q → Symmetric p (P.exterior z)) :
    ∀ z, ‖z‖ ≤ ball p.Q → Symmetric p (P.total z) :=
  fun z hz => ((hl.add (hq z hz)).add (hs z hz)).add (he z hz)

structure Bounds (ha : 0 < α) (h1 : α < 1) (hd : 8 ≤ d) (lam : ℝ → ℝ)
    (B : ℝ) (P : Potential F p) (r : Space F p → Ambient F p) : Prop where
  residual : Origin p lam (source ha h1 hd lam (fun z => read (r z)) 0)
  costs : Estimates p lam B (source ha h1 hd lam (fun z => read (r z)))
  represents : ∀ u, ‖u‖ ≤ ball p.Q → Realizes p (read (r u)) (P.total u)
  symmetry : ∀ u, ‖u‖ ≤ ball p.Q → Symmetric p (P.total u)

theorem bounds (hd : 8 ≤ d) {lam : ℝ → ℝ}
    (P : Potential F p) (r : Space F p → Ambient F p)
    (hl : ∀ t ∈ Icc p.a (-p.T), 0 ≤ lam t)
    (hK : 0 ≤ K) (hB : B = K+2)
    (hq : Potential.Quadratic p lam K P)
    (ht : Potential.Transport p lam P)
    (he : Potential.Exterior p lam P)
    (h₂ : ∀ u v : Space F p, Remainder p lam
      (discrepancy ha h1 hd lam u - discrepancy ha h1 hd lam v) ‖u-v‖)
    (hr : ∀ z, ‖z‖ ≤ ball p.Q → Realizes p (read (r z)) (P.total z))
    (hs : ∀ z, ‖z‖ ≤ ball p.Q → Symmetric p (P.total z)) :
    Bounds ha h1 hd lam B P r := by
  rw [hB]
  obtain ⟨h₀,hf⟩ := st_src ha h1 hd hl hK hr (P.terms hq ht he) h₂
  exact ⟨h₀,hf,hr,hs⟩

section Selector

variable (P : Prepared ha h1 hf R x l Z C A b c₀ Λ B n₆ n₇)
    (w : Frame x l c₀ Λ) (hd : 8 ≤ d)
    {U : Potential F (P.params w)}
    {r : Space F (P.params w) → Ambient F (P.params w)}

/-- Supply both estimates, the original symmetry, and the continuation
path for the exact same source. -/
def data (h : Bounds ha h1 hd w.κ B U r) : Data P w :=
  LateSpectralInput.data P w hd r h.costs h.represents
    (fun z hz t ξ y => (h.symmetry z hz t ξ y).1)
    (fun z hz t ξ y => (h.symmetry z hz t ξ y).2)

theorem data_source (h : Bounds ha h1 hd w.κ B U r) :
    (data P w hd h).f = source ha h1 hd w.κ (fun z => read (r z)) := rfl

theorem solution (h : Bounds ha h1 hd w.κ B U r) :
    let D := data P w hd h
    let z := D.solution
    Realizes (P.params w) (read (r z)) (U.total z) ∧
    D.f z = discrepancy ha h1 hd w.κ z + read (r z) :=
  ⟨h.represents _ (data P w hd h).equation.1,rfl⟩

end Selector
end Gsqg.LateSourceAssembly

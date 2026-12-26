module

public import Gsqg.Plane.RealStrip.LateSourceAssembly.Symmetry
public import Gsqg.Plane.RealStrip.LateSourcePhysical
public import Gsqg.Plane.RealStrip.LateSpectralInput

@[expose] public section

/-!
# Reality and estimates for the same selected forcing

The physical potential is real at each point. Its Fourier representative
enters the estimates and moving-slab continuity argument unchanged.
-/
noncomputable section
open Set
open scoped Gsqg.GraphFront
namespace Gsqg.Plane.RealStrip.LateSourceAssembly

open Weighted (Front)
open LateSpace (Params)
open Correction (Space Estimates)
open Gsqg.Plane.RealStrip.LateSpectralLimit (Ambient Frame Data)
open Gsqg.LateParameters (Prepared)
open LateContraction (ball)
open Gsqg.LateSourceAggregate (Remainder)
open Gsqg.Plane.RealStrip.LateSourceParts (discrepancy)
open Gsqg.LateSourceScale (Realizes Origin)
open Gsqg.Plane.RealStrip.LateSourcePhysical (Potential source st_src)
open Gsqg.LateSpectralInput (read)

set_option maxRecDepth 8500
set_option maxHeartbeats 850000

variable {F : Front} {p : Params} {α d R x l Z C A b c₀ Λ B K : ℝ}
    {n₆ n₇ : ℕ} {ha : 0 < α} {h1 : α < 1} {hf : CriticalBand.Thin α F}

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

/-- Supply both estimates, physical reality, and the continuation
path for the exact same source. -/
def data (h : Bounds ha h1 hd w.κ B U r) : Data P w :=
  RealStrip.LateSpectralInput.data P w hd r h.costs h.represents h.symmetry

theorem data_source (h : Bounds ha h1 hd w.κ B U r) :
    (data P w hd h).f = source ha h1 hd w.κ (fun z => read (r z)) := rfl

theorem solution (h : Bounds ha h1 hd w.κ B U r) :
    let D := data P w hd h
    let z := D.solution
    Realizes (P.params w) (read (r z)) (U.total z) ∧
    D.f z = discrepancy ha h1 hd w.κ z + read (r z) :=
  ⟨h.represents _ (data P w hd h).equation.1,rfl⟩

end Selector
end Gsqg.Plane.RealStrip.LateSourceAssembly

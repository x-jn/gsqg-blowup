module

public import Gsqg.EarlyFinal
public import Gsqg.Plane.RealStrip.StripMollify

@[expose] public section

noncomputable section
namespace Gsqg.Plane.RealStrip.EarlyFinal

open Set Filter Topology MeasureTheory
open EarlyKernel (Domain)
open EarlyTensor EarlyHigher StripTimes
open Gsqg.EarlyFinal (Solution referenceBound)

variable {m : ℕ} {l B c T : ℝ} {P : Weighted.Front}
    {ν χ r : ℝ → ℝ} {η f : Point → ℝ} {g : Point → Point}
    {V F : Domain T → Point} {w b : Domain T → ℝ}

namespace Solution
variable (h : Solution m l c g ν χ r η V F b f w)
include h

/-- (S3) for the explicit initial datum in st:q0. The all-orders
bound uses the mollifier, and each fixed-order bound uses only that
order of the reference scalar and lower orders. -/
theorem initial_s3 {R w₀ Cₘ : ℝ} (hl : 0 ≤ l) (hc : 0 < c) (hm : 2 ≤ m)
    (hb : BddJet m B b) (he : P.ε ≤ 1/10) (t : Time T)
    (h0 : ∀ x, b (t,x) = LevelComparison.scalar (Weighted.p P) 0 x)
    (hR : 1 ≤ R) (hw₀ : 0 < w₀) (hCM : 1 ≤ Cₘ) (hQ : 2*(4+B) ≤ q l) :
    let W := fun x => w (t,x)
    StripMollify.S3 R w₀ (q l^Cₘ) m (referenceBound P he) W
      (Gsqg.StripMollify.initial R (Real.exp (-4*q l^Cₘ)) w₀ W) := by
  obtain ⟨_,hw⟩ := h.bounded
  have hh : StripMollify.Slice (fun x => w (t,x)) := by
    refine ⟨?_,fun x => (h.profile t x).1,?_,?_⟩
    · exact (hw.slice t).of_le (by exact_mod_cast (show 1 ≤ m by omega))
    · intro x hx
      exact (h.profile t x).2.1 (by linarith)
    · intro x hx
      exact (h.profile t x).2.2 (by linarith)
  exact StripMollify.initial_s3 hR hw₀ (q_ge_one _) hCM hh
    (fun x => (h.gradient hl hc hm hb t x).trans hQ) (hw.slice t)
    (h.initial_bound hl hc hb he t h0)

end Solution

end Gsqg.Plane.RealStrip.EarlyFinal

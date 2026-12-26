module

public import Gsqg.GeneralInputs
public import Gsqg.LaterStretch
public import Gsqg.StripSource

/-!
# Reading a physical ordinary-strip input

Representatives of coefficients outside the time domains do not enter
the normalized frame. On the time slab its length and direction follow
from the uniqueness of the fundamental matrix.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace Gsqg.Plane.Core

open MovingFrame
open GeneralInputs (Params Paths Valid Admissible)
open Compactness (box rep)
open StripProjection (coord)
open StripSource (region)

set_option maxRecDepth 8000
set_option maxHeartbeats 500000

variable {s : Params} {u : GeneralInputs.Datum s} {M : ℝ → Mat} {b : ℝ → ℝ} {F : Frame s.T M}
  {V : s.I → Point → Point} {θ : s.I → Field}

/-- The ordinary-strip solver will see these four physical inputs on
their exact domains, and the same time-dependent change of coordinates. -/
structure InputReads (u : GeneralInputs.Datum s) (M : ℝ → Mat) (b : ℝ → ℝ)
    (F : Frame s.T M) (V : s.I → Point → Point) (θ : s.I → Field) : Prop where
  matrix : EqOn u.M M s.I
  reference : EqOn u.b₀ b s.Ip
  length : EqOn u.frame.g F.g s.I
  axis : EqOn u.frame.e F.e s.I
  field : ∀ t : s.I, EqOn (coord (u.p t) []) (V t) (box s.R)
  source : ∀ t : s.I, u.θ t =ᵐ[volume] (region s.γ s.R).indicator (θ t)

theorem input_admissible (hs : Valid s) {p : ℝ} (hp : p ≤ s.l)
    (hm : LaterStretch.Member s.c s.C s.τ s.l s.Hp p F b)
    {x : Paths s}
    (hM : EqOn (rep x.1) M s.I) (hb : EqOn (rep x.2.1) b s.Ip)
    (hr : ∀ t, ExteriorGaussian.Rough s.R s.γ s.c₁ s.L (x.2.2.2 t))
    (he : ∀ t, ∀ᵐ y ∂volume, x.2.2.2 t (-y) = x.2.2.2 t y) :
    Admissible s x := by
  have hi : s.Ip ⊆ s.I := Icc_subset_Icc_left hs.start
  have h : LaterStretch.Member s.c s.C s.τ s.l s.Hp p
      (LaterStretch.reframe F hM) (rep x.2.1) :=
    LaterStretch.transport _ hM.symm hb.symm hs.time.le hi hm
  exact ⟨fun t ht => EarlyStretch.box_of_norm (h.size t ht),
    ⟨_,h.grow.1,h.data hs.scale hs.height hs.limit hs.window hp⟩,hr,he⟩

namespace InputReads

theorem of_paths (hs : Valid s) (F : Frame s.T M)
    (hM : EqOn u.M M s.I) (hb : EqOn u.b₀ b s.Ip)
    (hv : ∀ t : s.I, EqOn (coord (u.p t) []) (V t) (box s.R))
    (hθ : ∀ t : s.I, u.θ t =ᵐ[volume] (region s.γ s.R).indicator (θ t)) :
    InputReads u M b F V θ := by
  obtain ⟨Y,hY,_⟩ := FrameExistence.exists_unique hs.time.le u.continuous
  have h₁ {t : ℝ} (ht : t ∈ s.I) := FrameExistence.frame_eq u.continuous hY u.frame ht
  have h₂ {t : ℝ} (ht : t ∈ s.I) := FrameExistence.frame_eq u.continuous hY (LaterStretch.reframe F hM) ht
  exact ⟨hM,hb,fun t ht => (h₁ ht).1.trans (h₂ ht).1.symm,
    fun t ht => (h₁ ht).2.trans (h₂ ht).2.symm,hv,hθ⟩

variable (h : InputReads u M b F V θ)
include h

theorem δ (w : ℝ) : EqOn (u.frame.δ w) (F.δ w) s.I := by
  intro t ht
  rw [Frame.δ,Frame.δ,h.length ht]

theorem O : EqOn u.frame.O F.O s.I := by
  intro t ht
  rw [Frame.O,Frame.O,h.axis ht]

theorem A (w : ℝ) : EqOn (u.frame.A w) (F.A w) s.I := by
  intro t ht
  rw [Frame.A,Frame.A,h.δ w ht,h.O ht]

theorem B (w : ℝ) : EqOn (u.frame.B w) (F.B w) s.I := by
  intro t ht
  rw [Frame.B,Frame.B,h.δ w ht,h.axis ht]

/-- Equality uses the source convention for convolution. This avoids
having to choose a common null set for all observation points. -/
theorem convolve (t : s.I) (k : Point → Point) (z : Point) :
    Kernel.convolve k (u.θ t) z =
      Kernel.convolve k ((region s.γ s.R).indicator (θ t)) z := by
  rw [Kernel.convolve_eq,Kernel.convolve_eq]
  apply integral_congr_ae
  filter_upwards [h.source t] with y hy using congrArg (fun a : ℝ => a • k (z-y)) hy

end InputReads
end Gsqg.Plane.Core

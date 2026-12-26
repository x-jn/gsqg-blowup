module

public import Gsqg.Plane.Core.General.Input.Velocity
public import Gsqg.Plane.Core.General.Offset
public import Gsqg.Plane.Core.General.Offset.Force
public import Gsqg.Plane.Core.General.Space

/-!
# The relative characteristic at a fixed point

The matrix used in the affine equation is sampled on the input
offset. When this offset agrees with the output, its contribution
cancels against the linear term in the forcing. The resulting
velocity is exactly the one in the strip transport equation.
-/

@[expose] public section
noncomputable section

namespace Gsqg.Plane.Core.General.Offset

open Set MovingFrame
open GeneralInputs (Params)
open StripSpace (Parameters)
open TimeChange (speed)
open Compactness (rep rep_of_mem)

variable {s : Params} {M : ℝ → Mat} {r : ℝ → ℝ}
    {F : Frame s.T M} {v : s.I → Point → Point} {w : s.I → Field}
    {u : RealStrip.Datum s}

theorem velocity_at (hread : InputReads u M r F v w) (a : RealStrip.Offset s.T s.l)
    (W : Path) (t : s.I) :
    speed s.α s.H s.T F.g t • RealStrip.sampleMatrix s.α s.d W a t (rep a.val t) +
      forcePath u a W t = stripVelocity u W t (rep a.val t) := by
  have h := force_cancel u a W t (0 : Mat)
  rw [show (0 : Mat) (a.val t) = 0 by rfl,zero_add,zero_add] at h
  rw [← hread.speed _ _ t.property,forcePath_at,stripVelocity_at,rep_of_mem _ t.property]
  exact h

/-- The relative ODE in (pl:ode), on the same physical frame that
will be used for projection recovery. -/
theorem fixed {p : Plan} {a : Parameters} {n : ℕ} {x : Space p a}
    {M : ℝ → Mat} {r : ℝ → ℝ} {F : Frame p.T M}
    {v : p.I → Point → Point} {w : p.I → Field}
    {u : RealStrip.Datum (p.params a n)} {W : Path}
    {h : RealStrip.Offset p.T (Scales.L p.b n)}
    (hread : InputReads u M r F v w) (he : offset x n = h)
    (hd : ∀ t ∈ p.I,
      let z := rep h.val
      HasDerivWithinAt z (F.drift t (z t) +
        speed a.α (Scales.H p.b (n+1)) p.T F.g t •
          RealStrip.sampleMatrix a.α (p.params a n).d W (offset x n) t (z t) +
        forcePath u (offset x n) W t) p.I t) :
    ∀ t ∈ p.I, HasDerivWithinAt (shift x n)
      (F.drift t (shift x n t) + stripVelocity u W t (shift x n t)) p.I t := by
  subst h
  intro t ht
  exact (hd t ht).congr_deriv ((add_assoc _ _ _).trans
    (congrArg (F.drift t (shift x n t) + ·) (velocity_at hread (offset x n) W ⟨t,ht⟩)))

set_option maxRecDepth 14000 in
set_option maxHeartbeats 2200000 in
/-- The selected offset over a family of physical trials. The
characteristic equation holds on the locus where the input and
the selected offset agree, before the new matrix is recovered. -/
theorem select_fixed {p : Plan} {a : Parameters} {n : ℕ}
    {X : Type*} [TopologicalSpace X] {x : X → Space p a}
    {M : X → ℝ → Mat} {r : X → ℝ → ℝ}
    {u : X → RealStrip.Datum (p.params a n)}
    {W : RealStrip.Datum (p.params a n) → Path} {D freq : ℝ}
    (hr : p.Ready a)
    (hs : Scale a.α p.τ p.c₀ p.β p.cA p.CA p.lo p.hi p.c p.C (Scales.L p.b n))
    (F : ∀ y, Frame p.T (M y))
    (hM : Continuous fun z : X × p.I => M z.1 z.2.val)
    (hx : Continuous x) (hu : Continuous u)
    (hw : RealStrip.Readout (p.params a n) D W)
    (hforce : ForceSmall (p.params a n) D 100)
    (hfreq : freq ∈ Icc p.lo p.hi)
    (old : ∀ y, LaterStretch.Member p.c p.C p.τ (Scales.L p.b n) (Scales.H p.b n)
      (Scales.p p.b n) (F y) (r y))
    (d : ∀ y, Matrix.Strip p.T (Scales.Q p.b (n+1)) (Scales.L p.b (n+1))
      (FirstScale.duration p.c₀ freq (Scales.L p.b (n+1))) p.β p.cA p.CA freq p.τ
      (speed a.α (Scales.H p.b (n+1)) p.T (F y).g)
      (RealStrip.sampleMatrix a.α (p.params a n).d (W (u y)) (offset (x y) n))) :
    ∃ h : C(X,RealStrip.Offset p.T (Scales.L p.b n)), ∀ y
      {v : p.I → Point → Point} {w : p.I → Field},
      InputReads (u y) (M y) (r y) (F y) v w → offset (x y) n = h y →
      ∀ t ∈ p.I, HasDerivWithinAt (shift (x y) n)
        ((F y).drift t (shift (x y) n t) +
          stripVelocity (u y) (W (u y)) t (shift (x y) n t)) p.I t := by
  let z : X → RealStrip.Offset p.T (Scales.L p.b n) := fun y => offset (x y) n
  let U : X → ℝ → Mat :=
    fun y => RealStrip.sampleMatrix a.α (p.params a n).d (W (u y)) (z y)
  let f : X → ℝ → Point := fun y => forcePath (u y) (z y) (W (u y))
  have ha : Continuous z := by
    have h : Continuous fun y => (x y) n := (continuous_apply n).comp hx
    exact h.snd.snd
  have hp := hu.prodMk ha
  have hU : Continuous fun q : X × p.I => U q.1 q.2.val :=
    hw.matrix.comp ((hp.comp continuous_fst).prodMk continuous_snd)
  have hf := forcePath_family (s := p.params a n) (X := X) (u := u) (a := z)
    (W := W) (D := D) (hr.valid n) hw hu ha
  have hb (y : X) (t : ℝ) (ht : t ∈ p.I) :=
    ForceSmall.path (s := p.params a n) (D := D) (W := W) hforce hw (u y) (z y) t ht
  obtain ⟨h,hd⟩ := select (p := p) (a := a) (n := n) (X := X)
    (M := M) (s := r) (U := U) (f := f) (freq := freq) hr hs F hM hU hf hb hfreq old d
  refine ⟨h,?_⟩
  intro y v w hread he
  exact fixed (p := p) (a := a) (n := n) (x := x y) (u := u y) (W := W (u y))
    (h := h y) (F := F y) (M := M y) (r := r y) (v := v) (w := w) hread he (hd y)

end Gsqg.Plane.Core.General.Offset

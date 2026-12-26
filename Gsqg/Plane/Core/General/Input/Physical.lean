module

public import Gsqg.Plane.Core.General.Packets.Tail
public import Gsqg.Plane.Core.Input.Physical
public import Gsqg.GeneralInputs
public import Gsqg.LaterStretch
public import Gsqg.StripSource

/-!
# Actual younger packets as the ordinary-strip source

The physical family here is already in the normalized coordinates of
the ordinary strips. The backward flow of this same family transports
every younger packet. The width estimates use the previous stretch.
-/

@[expose] public section
noncomputable section

open Set Real

namespace Gsqg.Plane.Core.General

open MovingFrame
open StripSpace (Parameters)

set_option maxRecDepth 8000
set_option maxHeartbeats 500000

variable {p : Plan} {a : Parameters} {X : Type} [TopologicalSpace X]

/-- Untruncated younger source at the ordinary strip indexed by n. -/
def tailInput (n : ℕ) (ι : X → Space p a) (Ψ : X → Velocity)
    {M : X → ℝ → Mat} (F : ∀ x, Frame p.T (M x)) (z : X × p.I) (Z : Point) : ℝ :=
  (F z.1).δ (a.width n) z.2 ^ (-a.α) *
    rest (ι z.1) (n+1) (Ψ z.1 z.2 ((F z.1).A (a.width n) z.2 (Z - shift (ι z.1) n z.2)))

namespace tailInput

variable {ι : X → Space p a} {Ψ : X → Velocity}
  {M : X → ℝ → Mat} {b : X → ℝ → ℝ}

theorem continuous_shift (n : ℕ) (hι : Continuous ι) :
    Continuous fun z : X × p.I => shift (ι z.1) n z.2 := by
  have hc : Continuous fun x : X => (offset (ι x) n).val :=
    ((continuous_apply n).comp hι).snd.snd.subtypeVal
  exact ((hc.comp continuous_fst).eval continuous_snd).congr
    fun z => (Compactness.rep_of_mem (offset (ι z.1) n).val z.2.property).symm

theorem continuous (h : p.Ready a) (n : ℕ) (hι : Continuous ι) (hΨ : Joint p.T Ψ)
    (F : ∀ x, Frame p.T (M x))
    (hM : Continuous fun z : X × p.I => M z.1 z.2) :
    Continuous (Function.uncurry (tailInput n ι Ψ F)) := by
  have hc := FrameExistence.frame_continuous h.time.le hM F
  have hd := hc.δ (a.width n)
  have hd' (z : X × p.I) : 0 < (F z.1).δ (a.width n) z.2 :=
    (F z.1).δ_pos (w := a.width n) (exp_pos _) z.2.property
  have hp : Continuous fun z : X × p.I => (F z.1).δ (a.width n) z.2 ^ (-a.α) :=
    hd.rpow_const fun z => Or.inl (hd' z).ne'
  have hA : Continuous fun z : (X × p.I) × Point =>
      (F z.1.1).A (a.width n) z.1.2 (z.2 - shift (ι z.1.1) n z.1.2) :=
    (hd.comp continuous_fst).smul ((hc.O.comp continuous_fst).clm_apply
      (continuous_snd.sub ((continuous_shift n hι).comp continuous_fst)))
  unfold Joint at hΨ
  have ht := hΨ.comp
    (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk hA))
  exact (hp.comp continuous_fst).mul
    ((h.rest_continuous (n+1)).comp ((hι.comp continuous_fst.fst).prodMk ht))

omit [TopologicalSpace X] in
theorem bound (hr : p.Ready a) (n : ℕ) (ι : X → Space p a) (Ψ : X → Velocity)
    (F : ∀ x, Frame p.T (M x))
    (hm : ∀ x, LaterStretch.Member p.c p.C p.τ (Scales.L p.b n) (Scales.H p.b n)
      (Scales.p p.b n) (F x) (b x))
    (z : X × p.I) (y : Point) :
    |tailInput n ι Ψ F z y| ≤ exp (-((p.params a n).c₁ * (p.params a n).L)) := by
  have hδ : exp (-2*p.C*a.L n) ≤ (F z.1).δ (a.width n) z.2 := by
    have hw := (Core.tailInput.width (hr.valid n) (hr.scale_large n)
      (hr.p_bound n) (hm z.1) z.2.property).1
    rw [StripSpace.Parameters.width,hr.scale]
    exact hw
  have hp := (exp_pos _).trans_le hδ
  let Z := Ψ z.1 z.2 ((F z.1).A (a.width n) z.2 (y - shift (ι z.1) n z.2))
  have ht := hr.rest_range (ι z.1) (n+1) Z
  have hpos := (Real.rpow_pos_of_pos hp (-a.α)).le
  have he : (p.params a n).L = a.L (n+1) := by rw [hr.scale]; rfl
  rw [tailInput,abs_of_nonneg (mul_nonneg hpos ht.1),he,← neg_mul]
  exact (mul_le_mul_of_nonneg_left (ht.2.trans (hr.tail_le (ι z.1) (n+1))) hpos).trans
    (hr.small.later n _ hδ)

end tailInput

end Gsqg.Plane.Core.General

module

public import Gsqg.Plane.Core.Packets.Tail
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

namespace Gsqg.Plane.Core

open MovingFrame
open GeneralInputs (Params Valid)
open StripSpace (Parameters)

set_option maxRecDepth 8000
set_option maxHeartbeats 500000

variable {T : ℝ} {s : Params} {a : Parameters} {X : Type} [TopologicalSpace X]

/-- Untruncated younger source at the ordinary strip indexed by n. -/
def tailInput (a : Parameters) (n : ℕ) (ι : X → a.enlarge.space) (Ψ : X → Velocity)
    {M : X → ℝ → Mat} (F : ∀ x, Frame T (M x)) (p : X × Icc 0 T) (Z : Point) : ℝ :=
  (F p.1).δ (a.width n) p.2 ^ (-a.α) *
    rest a (ι p.1) (n+1) (Ψ p.1 p.2 ((F p.1).A (a.width n) p.2 Z))

namespace tailInput

variable {n : ℕ} {ι : X → a.enlarge.space} {Ψ v Φ : X → Velocity}
  {M : X → ℝ → Mat} {b : X → ℝ → ℝ} {p : ℝ}

theorem continuous (h : Box a) (n : ℕ) (hι : Continuous ι) (hΨ : Joint T Ψ)
    (hT : 0 ≤ T) (F : ∀ x, Frame T (M x))
    (hM : Continuous fun z : X × Icc 0 T => M z.1 z.2) :
    Continuous (Function.uncurry (tailInput a n ι Ψ F)) := by
  have hc := FrameExistence.frame_continuous hT hM F
  have hd := hc.δ (a.width n)
  have hd' (z : X × Icc 0 T) : 0 < (F z.1).δ (a.width n) z.2 :=
    (F z.1).δ_pos (w := a.width n) (exp_pos _) z.2.property
  have hp : Continuous fun z : X × Icc 0 T => (F z.1).δ (a.width n) z.2 ^ (-a.α) :=
    hd.rpow_const fun z => Or.inl (hd' z).ne'
  have hA : Continuous fun z : (X × Icc 0 T) × Point =>
      (F z.1.1).A (a.width n) z.1.2 z.2 :=
    (hd.comp continuous_fst).smul ((hc.O.comp continuous_fst).clm_apply continuous_snd)
  unfold Joint at hΨ
  have ht := hΨ.comp
    (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk hA))
  exact (hp.comp continuous_fst).mul
    ((h.rest_continuous (n+1)).comp ((hι.comp continuous_fst.fst).prodMk ht))

omit [TopologicalSpace X] in
theorem even (h : Box a) (n : ℕ) (ι : X → a.enlarge.space)
    (hf : ∀ x, Flow T (v x) (Φ x) (Ψ x)) (F : ∀ x, Frame T (M x))
    (z : X × Icc 0 T) (y : Point) :
    tailInput a n ι Ψ F z (-y) = tailInput a n ι Ψ F z y := by
  have hi (y : Point) : Ψ z.1 z.2 (-y) = -(Ψ z.1 z.2 y) := by
    apply ((hf z.1).left z.2 z.2.property).injective
    rw [(hf z.1).right z.2 z.2.property _, (hf z.1).forward_odd z.2 z.2.property,
      (hf z.1).right z.2 z.2.property _]
  rw [tailInput,tailInput,map_neg,hi,h.rest_even]

theorem width (hs : Valid s) (hL : 4 ≤ s.l) (hp : p ≤ 2)
    {M : ℝ → Mat} {b : ℝ → ℝ} {G : Frame s.T M}
    (hm : LaterStretch.Member s.c s.C s.τ s.l s.Hp p G b)
    {t : ℝ} (ht : t ∈ s.I) :
    exp (-2*s.C*s.l) ≤ G.δ (Widths.w s.l) t ∧
      G.δ (Widths.w s.l) t ≤ 2 * exp (-√s.l) := by
  have h₀ := (hm.ratio 0 t le_rfl ht.1 ht.2).trans
    (mul_le_mul_of_nonneg_right hp (G.positive _ ht).le)
  rw [G.g_zero] at h₀
  have ht' : s.T ∈ s.I := right_mem_Icc.mpr hs.time.le
  have h₁ := (hm.ratio t s.T ht.1 ht.2 le_rfl).trans
    (mul_le_mul_of_nonneg_right hp (G.positive _ ht').le)
  exact Widths.width_bounds hs.hC hL (by linarith only [h₀]) h₁ hm.grow.2

omit [TopologicalSpace X] in
theorem bound (hs : Valid s) (h : Box a)
    (hsmall : StripSource.Small a.enlarge s.C)
    (hl : s.l = a.L n) (h₁ : s.c₁ = a.c/2) (hL : 4 ≤ s.l) (hp : p ≤ 2)
    (ι : X → a.enlarge.space) (Ψ : X → Velocity) (F : ∀ x, Frame s.T (M x))
    (hm : ∀ x, LaterStretch.Member s.c s.C s.τ s.l s.Hp p (F x) (b x))
    (z : X × s.I) (y : Point) :
    |tailInput a n ι Ψ F z y| ≤ exp (-(s.c₁*s.L)) := by
  have hδ : exp (-2*s.C*a.L n) ≤ (F z.1).δ (a.width n) z.2 := by
    have hw := (width hs hL hp (hm z.1) z.2.property).1
    rw [hl] at hw
    exact hw
  have hp' := (exp_pos _).trans_le hδ
  let Z := Ψ z.1 z.2 ((F z.1).A (a.width n) z.2 y)
  have ht := h.rest_range (ι z.1) (n+1) Z
  have hpos := (Real.rpow_pos_of_pos hp' (-a.α)).le
  have he : s.L = a.L (n+1) := by rw [Params.L,hl,h.step]; rfl
  rw [tailInput,abs_of_nonneg (mul_nonneg hpos ht.1),h₁,he,← neg_mul]
  exact (mul_le_mul_of_nonneg_left (ht.2.trans (h.tail_le (ι z.1) (n+1))) hpos).trans
    (hsmall.later n _ hδ)

end tailInput

end Gsqg.Plane.Core

module

public import Gsqg.Plane.Recovery.OldEstimates
public import Gsqg.OldGevrey

@[expose] public section

/-!
# Subtraction of the physical affine part in the actual moving frame

The large comparison box uses an exponential remainder bound. The smaller
Gevrey box uses a derivative estimate of every order with one common base.
Both use the gradient at the center of the full older field.
-/

noncomputable section

open Set Filter Real
open scoped Topology ContDiff
namespace Gsqg.Plane.Recovery.Old
open MovingFrame OldStrips OldGevrey StripRegions StripGevrey

variable {α C T t w : ℝ} {M : ℝ → Mat}

/-- Only the linear maps at the fixed time enter the spatial bound. -/
private def chart (F : Frame T M) (hw : 0 < w) (ht : t ∈ Icc 0 T) : Rect Unit where
  δ := fun _ => F.δ w t
  e := fun _ => F.e t
  r := fun _ => 1
  s := fun _ => 1
  pos := fun _ => F.δ_pos hw ht
  unit := fun _ => F.unit t ht
  width_cont := continuous_const
  axis_cont := continuous_const
  r_cont := continuous_const
  s_cont := continuous_const

private theorem transformed_bound (hC : 0 < C) :
    ∀ᶠ b : ℝ in atTop, ∀ {n : ℕ} {T t w ρ : ℝ} {M : ℝ → Mat} {F : Frame T M}
      {W : Point → Point}, 0 < w → t ∈ Icc 0 T → 0 < ρ →
      F.δ w t / ρ ≤ exp (-(9/10)*√(Scales.L b n)) →
      CenterBound C (Scales.H b n) ρ W → M t = fderiv ℝ W 0 →
      ∀ z : Point, ‖z‖ ≤ Scales.Q b (n+1)^5 * outer (Scales.L b n) →
        ‖F.B w t (W (F.A w t z) - M t (F.A w t z))‖ ≤ exp (-√(Scales.L b n)/2) := by
  filter_upwards [threshold (analytic C 1)] with b hs
  intro n T t w ρ M F W hw ht hρ hδ hW hm z hz
  let N := chart F hw ht
  have hd : 0 < N.δ () := N.pos ()
  have hg : N.δ () ≤ exp (-(9/10)*√(Scales.L b n)) * ρ := (div_le_iff₀ hρ).mp hδ
  obtain ⟨hq,hk,hh,hq'⟩ := hs n
  have hx := (N.forward_norm () z).2.trans (mul_le_mul_of_nonneg_left hz (by positivity))
  have he := (hW.estimates (hx.trans (fits hq hq' hρ hd hg))).2.2.2
  rw [← hm] at he
  have hu := he.trans (absorb hq hq' hρ hd hg (by unfold analytic; positivity)
    hk (Scales.H_pos _ _).le hh hx)
  let y := W (N.forward () z) - M t (N.forward () z)
  have hl := (N.forward_norm () (N.inverse () y)).1
  rw [N.forward_inverse] at hl
  change ‖y‖ ≤ _ at hu
  change ‖N.inverse () y‖ ≤ _
  exact le_of_mul_le_mul_left (hl.trans (by linarith only [hu])) hd

theorem rescale (ha : 0 < α) (hu : α < 1) (hC : 0 < C) :
    ∀ᶠ b : ℝ in atTop, ∀ {n : ℕ} {T t w ρ : ℝ} {M : ℝ → Mat} {F : Frame T M}
      {W : Point → Point}, 0 < w → t ∈ Icc 0 T → 0 < ρ →
      F.δ w t / ρ ≤ exp (-(9/10)*√(Scales.L b n)) →
      CenterBound C (Scales.H b n) ρ W → M t = fderiv ℝ W 0 →
      let G := fun z => F.B w t (W (F.A w t z) - M t (F.A w t z))
      ContDiff ℝ ∞ G ∧
      (∀ z : Point, ‖z‖ ≤ Scales.Q b (n+1)^5 * outer (Scales.L b n) →
        ‖G z‖ ≤ exp (-√(Scales.L b n)/2)) ∧
      (∀ d : ℝ, 0 < d → d ≤ Scales.D α b n →
        Third α (Scales.D α b n) (base C) d (Widths.Rb α (Scales.L b n)) G) := by
  filter_upwards [transformed_bound hC,
    uniform_scale (K := cost C) (η := 1/3) ha hu (by norm_num)] with b hsmall hgev
  intro n T t w ρ M F W hw ht hρ hδ hW hm G
  have hs : ContDiff ℝ ∞ G :=
    (F.B w t).contDiff.comp ((hW.smooth.sub (M t).contDiff).comp (F.A w t).contDiff)
  refine ⟨hs, hsmall hw ht hρ hδ hW hm, fun d hd hdD => ⟨fun _ _ => hs.contDiffAt,?_⟩⟩
  let N := chart F hw ht
  obtain ⟨hR,hDR,hnum⟩ := hgev n
  obtain ⟨hfit,hcost⟩ := hnum (N.δ ()) ρ (N.pos ()) hρ ((div_le_iff₀ hρ).mp hδ)
  intro v x hx
  refine rescaled_bound (V := W) (M := M t) N () hC (Scales.H_pos b n)
    hR hρ hd (hdD.trans hDR) hfit hW.smooth ?_ hcost v hx
  intro y hy
  have he := hW.estimates hy
  rw [hm]
  exact ⟨he.1,he.2.2.1,he.2.2.2⟩

end Gsqg.Plane.Recovery.Old

module

public import Gsqg.Plane.Recovery.CompareOffsetMatrix
public import Gsqg.Plane.Recovery.CompareOffsetScale
public import Gsqg.Plane.Recovery.FarOffset
public import Gsqg.Plane.Core.General.Terminal.Formula

/-!
# Recovery of the observed matrix for a general material center

The two physical observations are differentiated finite prefixes, with
the same exterior velocity. Their difference selects the current packet.
After the rotation, the centered self field is sampled at the true center
in reference coordinates. The remaining derivative comes from the signed
difference of the transported scalar and the translated profile.
-/

@[expose] public section
noncomputable section

open Set Real MeasureTheory

namespace Gsqg.Plane.Recovery.Offset

open Core.General (Space Scene amplitude packet shift)
open MovingFrame ComparisonScales Scales
open VelocityPhysical (cutoff)
open Gsqg.ComparisonDerivative (raw predicted)

set_option maxRecDepth 12000
set_option maxHeartbeats 800000

variable {p : Core.Plan} {a : StripSpace.Parameters} {n : ℕ} {K c B : ℝ}

/-- The material chart preserves the Euclidean plateau radius up to its
exact width factor. The sampling offset does not move the true center. -/
theorem plateau_iff (d : Scene p a) (x : Space p a) (F : Frame p.T (d.M n x)) (t : p.I)
    (r : ℝ) :
    (∀ z : Point, Kernel.radius z ≤ r → fhat d x F t z = 1) ↔
    (∀ z : Point, Kernel.radius z ≤ r * F.δ (a.width n) t →
      packet x n (d.family.Ψ x t z) = 1) := by
  have hw : 0 < a.width n := exp_pos _
  have hd := F.δ_pos hw t.property
  have hB (z : Point) : Kernel.radius (F.B (a.width n) t z) ≤ r ↔
      Kernel.radius z ≤ r * F.δ (a.width n) t := by
    change Kernel.radius ((F.δ (a.width n) t)⁻¹ • transpose (F.e t) z) ≤ r ↔ _
    rw [Kernel.radius_smul (inv_pos.mpr hd),
      Gsqg.ComparisonSmall.radius_transpose (F.unit _ t.property),inv_mul_le_iff₀ hd,
      mul_comm (F.δ (a.width n) t)]
  constructor
  · intro hp z hz
    simpa only [fhat,Function.comp_apply,F.A_B hw t.property] using hp _ ((hB z).mpr hz)
  · intro hp z hz
    exact hp (F.A (a.width n) t z) ((hB _).mp (by rw [F.B_A hw t.property]; exact hz))

/-- The background cancels in the two true observations. The derivative
of the centered self-field is evaluated at the displaced sample. -/
theorem measured_difference (hr : p.Ready a) (d : Scene p a) (x : Space p a)
    (F : Frame p.T (d.M n x)) (t : p.I)
    (hK : 0 ≤ K)
    (hg : ∀ z : Point, z ≠ 0 →
      ‖fderiv ℝ (cutoff a.α GevreyBump.ρ (p.params a n).d) z‖ ≤
        K * Kernel.radius z ^ (-2-a.α))
    (hcut : (p.params a n).d ≤ D a.α p.b n / 2)
    (hp : ∀ z, Kernel.radius z ≤ 2*p.γ → fhat d x F t z = 1)
    (hv : DifferentiableAt ℝ (selfField d x F t) (shift x n t)) (Z : Mat) :
    d.M (n+1) x t - predicted (d.M n x t) (F.e t) (speed d x F t) Z =
      (F.O t).comp ((fderiv ℝ (selfField d x F t) (shift x n t) +
        speed d x F t • (fderiv ℝ (Kernel.convolve
          (cutoff a.α GevreyBump.ρ (p.params a n).d) (fhat d x F t)) 0 - Z)).comp
            (transpose (F.e t))) := by
  let U := Local.K a.α (packet x n ∘ d.family.Ψ x t)
  let k := cutoff a.α GevreyBump.ρ (p.params a n).d
  have hw : 0 < a.width n := exp_pos _
  obtain ⟨hs,hc⟩ := (d.family.flow x).transported t.property (hr.packet_smooth x n)
    (hr.packet_compact x n)
  have hu : DifferentiableAt ℝ U 0 :=
    (Core.Terminal.K_smooth hr.box.αpos hr.box.αlt hs hc).differentiable (by simp) 0
  obtain ⟨hm,hk,hb⟩ := fhat_regular hr d x F t
  have hq := cutoff_differentiable hr.box.αpos hr.box.αlt hr.widths.positive
    (p.params a n).d_pos hcut hK hg hm.measurable hb
    (fun z hz => hp z ((Kernel.radius_le z).trans (by linarith)))
  have hsplit (z : Point) :
      F.B (a.width n) t (amplitude x n • (U (F.A (a.width n) t z) - U 0)) =
        selfField d x F t (z + shift x n t) + speed d x F t •
          (Kernel.convolve k (fhat d x F t) z - Kernel.convolve k (fhat d x F t) 0) :=
    Far.Displaced.relativeK_self hr.box.αpos hr.box.αlt GevreyBump.cutoff (p.params a n).d_pos
      F hw t.property (packet x n ∘ d.family.Ψ x t) hm.measurable hk hb
      (amplitude x n) (shift x n t) z
  have hraw : d.M (n+1) x t = raw (d.M n x t) (amplitude x n) U :=
    hr.observe_succ d.seed d.scale x n (d.family.flow x) (d.family.background x) t.property
  rw [hraw]
  exact rotated_difference F hw t.property hu hv hq hsplit _ Z

/-- Exact signed-error identity and the four numerical projection tests.
The estimate of the signed scalar is needed only on the inner square. -/
theorem sampled (hr : p.Ready a) (d : Scene p a) (x : Space p a)
    (F : Frame p.T (d.M n x)) (t : p.I) {W : Field}
    (hw : Measurable W) (hu : ∀ z, W z ∈ Icc (0:ℝ) 1)
    (hw₀ : ∀ z : Point, |z.2| ≤ 3/4 → W z = 1)
    (hK : 0 ≤ K)
    (hg : ∀ z : Point, z ≠ 0 →
      ‖fderiv ℝ (cutoff a.α GevreyBump.ρ (p.params a n).d) z‖ ≤
        K * Kernel.radius z ^ (-2-a.α))
    (hb : Bounds a.α c p.γ K p.Cw p.C B p.b n)
    (hB : p.CV^2 / 3 ≤ B) (hcaps : ComparisonData.Caps a.α p.b)
    (hν : |speed d x F t| ≤ 2 * H p.b (n+1))
    (ha : ‖shift x n t‖ ≤ p.γ/16)
    (hthird : StripGevrey.Third a.α (p.params a n).D p.CV (p.params a n).d
      (p.params a n).R (selfField d x F t))
    (hp : ∀ z, Kernel.radius z ≤ 2*p.γ → fhat d x F t z = 1)
    (hs : ∀ z : Point, ‖z‖ ≤ D a.α p.b n →
      |fhat d x F t z - W (z + shift x n t)| ≤ exp (-depth p.b p.Cw n / 2)) :
    let Z := fderiv ℝ (LevelVelocity.Kd GevreyBump.ρ a.α (p.params a n).d W) (shift x n t)
    let N := predicted (d.M n x t) (F.e t) (speed d x F t) Z
    let e := fhat d x F t - fun z => W (z + shift x n t)
    d.M (n+1) x t - N =
      (F.O t).comp ((fderiv ℝ (selfField d x F t) (shift x n t) +
        speed d x F t • fderiv ℝ (Kernel.convolve
          (cutoff a.α GevreyBump.ρ (p.params a n).d) e) 0).comp (transpose (F.e t))) ∧
    FirstStretch.Box (d.M (n+1) x t - N) (FirstStretch.error (L p.b (n+1)) / 2) := by
  have hR : 1 ≤ (p.params a n).R :=
    one_le_mul_of_one_le_of_one_le hb.gap (one_le_pow₀ (one_le_Q p.b (n+1)))
  have hz : shift x n t ∈ Compactness.box (p.params a n).R :=
    mem_closedBall_zero_iff.mpr (by linarith only [ha,hr.γle,hR])
  have hv := (hthird.smooth _ hz).differentiableAt (by simp)
  have hrot := measured_difference hr d x F t hK hg (cutoff_inside hb) hp hv
    (fderiv ℝ (LevelVelocity.Kd GevreyBump.ρ a.α (p.params a n).d W) (shift x n t))
  obtain ⟨hm,_,huq⟩ := fhat_regular hr d x F t
  obtain ⟨he,hsmall⟩ := cutoff_difference hr.box.αpos hr.box.αlt hr.widths.positive hr.γle
    (p.params a n).d_pos (cutoff_inside hb) hK hg hm.measurable huq hp hw hu hw₀ ha
    (exp_pos _).le hs
  have hself := third_bound (p.params a n).D_pos (p.params a n).d_pos hB hb.cutoff hz hthird
  have herr := charge_cutoff hr.box.αpos hr.box.αlt hr.widths.positive hr.widths.small
    hK hr.Cle (by linarith [hr.cw]) hb hν hsmall
  refine ⟨?_,box_of_rotated (F.unit _ t.property) hrot hself herr (cap_bound hcaps n)⟩
  rw [he] at hrot
  exact hrot

end Gsqg.Plane.Recovery.Offset

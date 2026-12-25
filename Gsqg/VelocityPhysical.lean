module

public import Gsqg.VelocitySplit
public import Gsqg.OldStrips
public import Gsqg.FlowJacobian

@[expose] public section

/-!
# Physical strips and the common-flow identity of Lemma 6.17

Use the same frame for the rough source, the unprojected velocity, and
the inverse labels of the full smooth solution. All estimates on the
square, including the cutoff margin, hold up to the closed time faces.
-/

noncomputable section
open Filter Set Real
open scoped Topology ContDiff
namespace Gsqg.VelocityPhysical

open MovingFrame StripSource StripSpace StripSpace.Parameters StripRegions VelocitySplit

variable {α T C Cρ γ d : ℝ} {ρ : ℝ → ℝ} {a : Parameters} {j : ℕ}
variable {M : ℝ → Mat} (F : Frame T M) (v : Family a T) (x : a.space)
  (t : Icc 0 T)

/-- The datum for the normalized transported tail of physical strip j+2. -/
def normalized (x : a.space) (j : ℕ) : Field :=
  fun y => (mass x (j+1))⁻¹ * a.series (Ioi (j+1)) x y

theorem normalized_unit (ha : StripData.Conclusions a) (j : ℕ) (y : Point) :
    normalized x j y ∈ Icc (0 : ℝ) 1 := by
  have hp := (mass_bounds ha x (j+1)).1
  have h : a.series (Ioi (j+1)) x y ∈ Icc (0:ℝ) (mass x (j+1)) :=
    tail_bound ha x (j+1) y
  exact ⟨mul_nonneg (inv_pos.mpr hp).le h.1, (inv_mul_le_iff₀ hp).mpr (by
    rw [mul_one]; exact h.2)⟩

theorem normalized_smooth (ha : StripData.Conclusions a) (j : ℕ) :
    SmoothPeriodic (normalized x j) := by
  have hs := ha.smooth (Ioi (j+1)) x
  exact ⟨contDiff_const.mul hs.1,fun y k => by rw [normalized,hs.2 y k]; rfl⟩

theorem relative_mass (ha : StripData.Conclusions a) (j : ℕ) :
    mass x (j+1) / a.amplitude x (j+1) ∈
      Icc (0:ℝ) (exp (-(a.c/2) * a.L (j+1))) := by
  have hp := ha.amplitudes x (j+1)
  exact ⟨(div_pos (mass_bounds ha x (j+1)).1 hp).le,
    (div_le_iff₀ hp).mpr ((ha.tails x (j+1)).2.2.1 (Nat.succ_ne_zero j))⟩

/-- The two pullbacks use the very same physical label. -/
def label (j : ℕ) (z : Point) :=
  FlowJacobian.back (v.solves x) t (F.A (a.width j) t z)

theorem strip_label (j : ℕ) (z : Point) :
    v.strip (j+1) (x,t) (F.A (a.width j) t z) =
      profile x (j+1) (label F v x t j z) := by
  rw [label,FlowJacobian.back_eq _ t.property]
  rfl

theorem tail_label (j : ℕ) (z : Point) :
    (mass x (j+1))⁻¹ * v.tail (j+1) (x,t) (F.A (a.width j) t z) =
      normalized x j (label F v x t j z) := by
  rw [label,FlowJacobian.back_eq _ t.property]
  rfl

set_option maxRecDepth 8192 in
/-- One threshold works simultaneously at all indices. -/
theorem cell_threshold (h1 : α ≤ 1) :
    ∀ᶠ b : ℝ in atTop, ∀ j : ℕ, ∀ δ : ℝ, δ ≤ 2 * Widths.w (Scales.L b j) →
      2 * δ * (2 * Widths.Rb α (Scales.L b j)) ≤ π/2 := by
  obtain ⟨L,hL⟩ := eventually_atTop.1
    ((Widths.tendsto_support h1).eventually (gt_mem_nhds (show 0 < π/16 by positivity)))
  filter_upwards [eventually_ge_atTop L,eventually_ge_atTop 1] with b hb hb' i δ hδ
  have hr : 0 ≤ Widths.Rb α (Scales.L b i) := by unfold Widths.Rb; positivity
  have hs := hL _ (hb.trans (Scales.initial_le_L hb' i))
  change Widths.Rb α (Scales.L b i) * Widths.w (Scales.L b i) < π/16 at hs
  linarith only [hs,mul_le_mul_of_nonneg_right hδ hr]

theorem frame_width (hg : 1/2 ≤ F.g t) (w : ℝ) (hw : 0 < w) : F.δ w t ≤ 2*w := by
  rw [Frame.δ,div_le_iff₀ (F.positive _ t.property)]
  linarith only [mul_le_mul_of_nonneg_left hg hw.le]

variable (P : a.space × Icc 0 T → Mat) (O N : Rect (a.space × Icc 0 T))

/-- The actual rough field of (ou:vt), retaining the moving-frame
parameters of the admissible source used by the strip solver. -/
theorem source_eq (m : Family.Frame a T C j) (γ : ℝ)
    (hδ : N.δ (x,t) = m.δ (x,t)) (he : rotation (N.e (x,t)) = m.O (x,t))
    (hr : N.r (x,t) = 2 * Widths.Rb a.α (a.L j)) (hs : N.s (x,t) = 2 * γ) :
    (box (N.r (x,t)) (N.s (x,t))).indicator (fun y =>
      N.δ (x,t) ^ (-a.α) * v.tail (j+1) (x,t) (N.forward (x,t) y)) =
    v.source m γ (x,t) := by
  rw [hr,hs,Rect.forward,hδ,he]
  rfl

theorem local_cell {X : Type*} [TopologicalSpace X] (N : Rect X) (p : X) {R : ℝ}
    (hr : N.r p ≤ 2*R) (hs : N.s p ≤ 2*R)
    (hc : 2 * N.δ p * (2*R) ≤ π/2) (hd : d ≤ 2*R)
    {ζ : Point} (hz : ‖ζ‖ ≤ 2*R) :
    N.region p ⊆ cell ∧ ‖N.forward p ζ‖ ≤ π/2 ∧ 2 * N.δ p * (‖ζ‖ + d) ≤ π := by
  have hp : 0 ≤ 2 * N.δ p := (mul_pos (by norm_num) (N.pos p)).le
  refine ⟨region_cell N p hr hs (hc.trans (by linarith [pi_pos])),
    (N.forward_norm p ζ).2.trans ((mul_le_mul_of_nonneg_left hz hp).trans hc),?_⟩
  rw [mul_add]
  linarith only [mul_le_mul_of_nonneg_left hz hp,mul_le_mul_of_nonneg_left hd hp,hc]

def rate (j : ℕ) := a.amplitude x (j+1) * F.δ (a.width j) t ^ (-a.α)

def cutoff (α : ℝ) (ρ : ℝ → ℝ) (d : ℝ) :=
  Kernel.velocity (Kernel.potential α (HeatKernel.coefficient α) ρ d⁻¹)

/-- The physical split in terms of the same data used by the outer map.
The zero-on-the-old-rectangle hypothesis concerns only the previous strips. -/
theorem pointwise (m : Family.Frame a T C j) (γ : ℝ) (ha : StripData.Conclusions a)
    (hα : 0 < a.α) (h1 : a.α < 1) (hc : HeatCutoff.Cutoff ρ Cρ)
    (hP : P (x,t) = M t) (hON : O.forward (x,t) = N.forward (x,t))
    (hδ : N.δ (x,t) = F.δ (a.width j) t) (he : N.e (x,t) = F.e t)
    (hm : N.δ (x,t) = m.δ (x,t)) (hm' : rotation (N.e (x,t)) = m.O (x,t))
    (hr : N.r (x,t) = 2 * Widths.Rb a.α (a.L j)) (hs : N.s (x,t) = 2*γ)
    (hO : ∀ y ∈ O.region (x,t), v.centeredSum j (x,t) y = 0)
    (hcell : 2 * N.δ (x,t) * (2 * Widths.Rb a.α (a.L j)) ≤ π/2)
    (hγ : γ ≤ Widths.Rb a.α (a.L j)) (hd : 0 < d) (hd' : d ≤ 2 * Widths.Rb a.α (a.L j))
    {ζ : Point} (hz : ‖ζ‖ ≤ 2 * Widths.Rb a.α (a.L j)) :
    F.residual (a.width j) (v.u x) t ζ = StripRemainder.raw v j P O N ρ d (x,t) ζ +
      Kernel.convolve (HeatAnalytic.plane a.α) (v.source m γ (x,t)) ζ +
      rate F x t j • Kernel.convolve (cutoff a.α ρ d) (profile x (j+1) ∘ label F v x t j) ζ +
      (rate F x t j * (mass x (j+1)/a.amplitude x (j+1))) • Kernel.convolve
        (cutoff a.α ρ d) ((StripSource.region γ (Widths.Rb a.α (a.L j)))ᶜ.indicator
          (normalized x j ∘ label F v x t j)) ζ := by
  have hA : N.forward (x,t) = F.A (a.width j) t := by rw [Rect.forward,hδ,he]; rfl
  have hB : N.inverse (x,t) = F.B (a.width j) t := by rw [Rect.inverse,hδ,he]; rfl
  obtain ⟨hn,hx,hy⟩ := local_cell N (x,t) hr.le
    (hs.le.trans (mul_le_mul_of_nonneg_left hγ (by norm_num))) hcell hd' hz
  have H := VelocitySplit.split v j ha hα h1 P O N (x,t) hON hO hn hd hc hx hy
  rw [source_eq v x t N m γ hm hm' hr hs] at H
  simp only [hA,hB,hP,hδ,hr,hs,strip_label F v x t,tail_label F v x t] at H
  exact H

theorem rate_eq {H : ℝ} (j : ℕ)
    (ha : a.amplitude x (j+1) = H * (a.width j / F.g T) ^ a.α) :
    rate F x t j = H * (F.g t / F.g T) ^ a.α := by
  rw [rate,ha]
  exact Widths.amplitude_identity (l := a.L j) (F.positive _ t.property)
    (F.positive T (right_mem_Icc.mpr (t.property.1.trans t.property.2)))

theorem scale_margins (hα : 0 < α) {b E : ℝ} (j : ℕ)
    (hγ : γ ≤ 1) (hE : 1 ≤ E) :
    γ ≤ Widths.Rb α (Scales.L b j) ∧
    0 < Scales.D α b j / (100*E) ∧
    Scales.D α b j / (100*E) ≤ 2 * Widths.Rb α (Scales.L b j) := by
  have hD : 1 ≤ Scales.D α b j := Real.one_le_exp (by positivity)
  have hr : Scales.D α b j ≤ Widths.Rb α (Scales.L b j) :=
    le_mul_of_one_le_right (zero_le_one.trans hD)
      (one_le_pow₀ (Scales.one_le_Q b (j+1)))
  have h₀ : 0 < Scales.D α b j := zero_lt_one.trans_le hD
  refine ⟨hγ.trans (hD.trans hr),div_pos h₀ (by linarith),?_⟩
  exact (div_le_self h₀.le (by linarith : 1 ≤ 100*E)).trans (by linarith)

set_option maxRecDepth 8192 in
/-- Equality with all geometric conditions discharged at one threshold
for the family. The previous induction step supplies the plateaux and the
width gap. The cutoffs have the actual radii of the strip map. -/
theorem at_scales (hα : 0 < α) (h1 : α < 1) :
    ∀ᶠ b : ℝ in atTop, ∀ {a : Parameters} {T C A E γ Cρ : ℝ} {j : ℕ}
      {M : ℝ → Mat} {ρ : ℝ → ℝ},
      a.α = α → a.L = Scales.L b → StripData.Conclusions a →
      HeatCutoff.Cutoff ρ Cρ → γ ≤ 1 → 1 ≤ E →
      ∀ (F : Frame T M) (v : Family a T) (x : a.space) (t : Icc 0 T)
        (P : a.space × Icc 0 T → Mat) (m : Family.Frame a T C j)
        (e : a.space × Icc 0 T → Point) (he : ∀ p, dot (e p) (e p) = 1)
        (hec : Continuous e) (B : a.space × Icc 0 T → ℝ) (hB : Continuous B),
      P (x,t) = M t → m.δ (x,t) = F.δ (a.width j) t →
      e (x,t) = F.e t → rotation (e (x,t)) = m.O (x,t) →
      1/2 ≤ F.g t → B (x,t) ≤ Scales.Q b (j+1)^4 →
      ∀ {r : ℕ → ℝ}, OldStrips.Prefix v (x,t) j r A →
      F.δ (a.width j) t ≤ exp (-(9/10)*√(Scales.L b j)) * r j →
      let R := Widths.Rb a.α (a.L j)
      let d := Scales.D a.α b j / (100*E)
      let O := older m.δ e m.pos he m.width_cont hec B hB (OldStrips.outer (Scales.L b j))
      let N := later m.δ e m.pos he m.width_cont hec R γ
      ∀ ζ : Point, ‖ζ‖ ≤ 2 * R →
      F.residual (a.width j) (v.u x) t ζ = StripRemainder.raw v j P O N ρ d (x,t) ζ +
        Kernel.convolve (HeatAnalytic.plane a.α) (v.source m γ (x,t)) ζ +
        rate F x t j • Kernel.convolve (cutoff a.α ρ d) (profile x (j+1) ∘ label F v x t j) ζ +
        (rate F x t j * (mass x (j+1)/a.amplitude x (j+1))) • Kernel.convolve
          (cutoff a.α ρ d) ((StripSource.region γ R)ᶜ.indicator
            (normalized x j ∘ label F v x t j)) ζ := by
  filter_upwards [cell_threshold h1.le, OldStrips.zero_box] with b hcell hzero
  intro a T C A E γ Cρ j M ρ ha hL hx hc hγ hE F v x t P m e he hec B hB
    hP hδ heF heO hg hb r hp hw R d O N ζ hz
  subst α
  obtain ⟨hγ',hd,hd'⟩ := scale_margins (b := b) hα j hγ hE
  have hR : a.L j = Scales.L b j := congrFun hL j
  rw [← hR] at hγ'
  have hd'' : d ≤ 2 * Widths.Rb a.α (a.L j) := by rw [hR]; exact hd'
  have hold : ∀ z ∈ O.region (x,t), v.centeredSum j (x,t) z = 0 := by
    apply hzero hp O
    · exact hδ.trans_le hw
    · change OldStrips.outer (Scales.L b j) * B (x,t) ≤ _
      have hpos : 0 < OldStrips.outer (Scales.L b j) := Real.exp_pos _
      calc
        _ ≤ OldStrips.outer (Scales.L b j) * Scales.Q b (j+1)^4 :=
          mul_le_mul_of_nonneg_left hb hpos.le
        _ ≤ _ := by linarith [mul_nonneg hpos.le (pow_nonneg (Scales.Q_pos b (j+1)).le 4)]
    · change OldStrips.outer (Scales.L b j) ≤ _
      linarith [show 0 < OldStrips.outer (Scales.L b j) from Real.exp_pos _]
  have hsmall : 2 * N.δ (x,t) * (2 * Widths.Rb a.α (a.L j)) ≤ π/2 := by
    rw [hR]
    apply hcell j
    change m.δ (x,t) ≤ _
    rw [hδ,← hR]
    exact frame_width F t hg (a.width j) (exp_pos _)
  exact pointwise F v x t P O N m γ hx hα h1 hc hP rfl hδ heF rfl heO rfl rfl
    hold hsmall hγ' hd hd'' hz

end Gsqg.VelocityPhysical

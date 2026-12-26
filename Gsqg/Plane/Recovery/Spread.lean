module

public import Gsqg.Plane.Recovery.SpreadMotion
public import Gsqg.Plane.Recovery.SpreadDirect

@[expose] public section

/-! # Uniform vertical support bounds for the transported packets -/

noncomputable section
namespace Gsqg.Plane.Recovery

open Set Filter Gsqg.MovingFrame Gsqg.Spread Gsqg.TrajectoryBox
open scoped Real

variable {α : ℝ}

/-- Uniform in the generation, the initial field and the flow. The split
velocity input only isolates the current tracer. All spreading and shell
bounds follow from the transport and the plane kernel. -/
theorem spread_direct_at_scales (ha : 0 < α) (hu : α < 1) :
    ∀ᶠ b : ℝ in atTop, ∀ (n : ℕ) {M : ℝ → Mat} {u : Velocity}
      (h : Motion α (b^40) u) (F : Frame (b^40) M) {w C : ℝ} (f : Field),
      let q := Scales.Q b (n+1)
      let R := SpreadPhysical.maxRadius b n
      let H := Scales.H b (n+1)
      Control F u w q H C (outerRadius b n) α →
      Continuous f → HasCompactSupport f → (∀ y, |f y| ≤ 1) →
      (∀ y, f y ≠ 0 → |y.2| ≤ 5/4 * w) →
      (∀ t : Icc (0:ℝ) (b^40), ∀ x : Point, ‖x‖ ≤ q^5 * outerRadius b n →
        |(F.residual w u t x).2| ≤ 1 + 2*H *
          ‖Local.K α (f ∘ h.Ψ t ∘ F.A w t) x - Local.K α (f ∘ h.Ψ t ∘ F.A w t) 0‖) →
      ∀ ρ : ℝ, 1 ≤ ρ → ρ ≤ R → height (SpreadMotion.occupied h F w f) ρ ≤
        q ^ (10 / α) * (1 + ρ * R ^ (-α)) := by
  obtain ⟨D,hD,hctl⟩ := SpreadKernel.control ha hu
  filter_upwards [SpreadPhysical.shell_scales α D, Scales.transport_scales 0] with b hcost htime
  intro n M u h F w C f q R H G hf hc hb hs hv
  have hd : 1 ≤ outerRadius b n := by
    rw [outerRadius_eq]
    exact Real.one_le_exp (by positivity)
  have hR : 1 ≤ R := Real.one_le_rpow hd (by norm_num)
  have hRL : R ≤ outerRadius b n := Real.rpow_le_self_of_one_le hd (by norm_num)
  have h0 : 0 ∈ SpreadMotion.occupied h F w f := mem_insert _ _
  refine SpreadDirect.spread ha hu (hcost n).2 hR
    (fun r hr _ => (height_spec h0 (zero_le_one.trans hr)).2)
    (SpreadMotion.physical_recurrence h G hu hR hRL (htime n).2.1 hD hctl
      (hcost n).1 hf hc hb hs hv)

/-- Version with the exponents used in the far-field Gevrey estimate. -/
theorem spread_at_scales (ha : 0 < α) (hu : α < 1) :
    ∀ᶠ b : ℝ in atTop, ∀ (n : ℕ) {M : ℝ → Mat} {u : Velocity}
      (h : Motion α (b^40) u) (F : Frame (b^40) M) {w C : ℝ} (f : Field),
      let q := Scales.Q b (n+1)
      let R := SpreadPhysical.maxRadius b n
      let H := Scales.H b (n+1)
      Control F u w q H C (outerRadius b n) α →
      Continuous f → HasCompactSupport f → (∀ y, |f y| ≤ 1) →
      (∀ y, f y ≠ 0 → |y.2| ≤ 5/4 * w) →
      (∀ t : Icc (0:ℝ) (b^40), ∀ x : Point, ‖x‖ ≤ q^5 * outerRadius b n →
        |(F.residual w u t x).2| ≤ 1 + 2*H *
          ‖Local.K α (f ∘ h.Ψ t ∘ F.A w t) x - Local.K α (f ∘ h.Ψ t ∘ F.A w t) 0‖) →
      ∃ U : Set Point, 0 ∈ U ∧
        (∀ t : Icc (0:ℝ) (b^40), ∀ z, f (h.Ψ t (F.A w t z)) ≠ 0 → z ∈ U) ∧
        ∀ ρ : ℝ, 1 ≤ ρ → ρ ≤ R → height U ρ ≤
          q ^ (10 / α + 8 * count α) * (ρ ^ (α/4) + ρ * R ^ (-α)) := by
  filter_upwards [spread_direct_at_scales ha hu] with b hspread
  intro n M u h F w C f q R H G hf hc hb hs hv
  refine ⟨SpreadMotion.occupied h F w f,mem_insert _ _,SpreadMotion.mem_occupied h,?_⟩
  intro ρ hρ hρ'
  exact (hspread n h F f G hf hc hb hs hv ρ hρ hρ').trans
    (SpreadDirect.relax ha (Scales.one_le_Q _ _) (hρ.trans hρ') ρ hρ)

end Gsqg.Plane.Recovery

module

public import Gsqg.Plane.Recovery.OldStrip
public import Gsqg.Plane.Recovery.OldRescale
public import Gsqg.Plane.Core.Packets.Waves
public import Gsqg.Plane.Core.Terminal.Transport

@[expose] public section

/-!
# Recovering the entire older field in the plane

All the waves are transported by the same physical flow. The matrix
subtracted in the moving rectangle is the observed derivative of their
finite sum together with the exterior field. The Gevrey base is chosen
before the large scale, the family of trials and the strip index.
-/

noncomputable section
open Set Filter Real
open scoped ContDiff Topology

namespace Gsqg.Plane.Recovery.Old
open MovingFrame OldStrips OldGevrey StripGevrey

variable {α γ C : ℝ}

private theorem inverse_odd {T t : ℝ} {u Φ Ψ : Velocity}
    (hf : Core.Flow T u Φ Ψ) (ht : t ∈ Icc 0 T) (z : Point) :
    Ψ t (-z) = -(Ψ t z) := by
  have he := hf.left t ht (-(Ψ t z))
  rwa [hf.forward_odd t ht, hf.right t ht z] at he

/-- The physical estimates on the central ball. The radius is capped by
one so the analytic bounds for the zoomed exterior field apply. -/
theorem physical_estimates (ha : 0 < α) (hu : α < 1) (hγ : 0 < γ) (hC : 0 < C) :
    ∃ A : ℝ, 0 < A ∧ ∀ {b : ℝ}, 0 < b → 8 ≤ log b →
      ∀ {a : StripSpace.Parameters} {R σ η : ℝ} {q : Field} {x : a.enlarge.space}
        {u Φ Ψ V : Velocity} {n : ℕ} {r : ℕ → ℝ → ℝ},
      a.α = α → Core.Box a → Core.Seed R q → 0 < σ → Core.Flow (b^40) u Φ Ψ →
      Core.Background C η (b^40) V → η ≤ 1 → Core.Plateaux a q σ γ b x Ψ n r →
      ∀ {t}, t ∈ Icc 0 (b^40) →
      CenterBound A (Scales.H b n) (min 1 (r n t))
        (Local.K α (Core.prefixField a q σ x n ∘ Ψ t) + V t) := by
  obtain ⟨A,hA,hk⟩ := single_bound ha hu
  refine ⟨combined α γ A C,combined_pos α hγ hA C,?_⟩
  intro b hb hl a R σ η q x u Φ Ψ V n r he h hq hσ hf hv hη hp t ht
  subst α
  let f (i : ℕ) := Core.wave a q σ x i ∘ Ψ t
  have hreg (i) : ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i) :=
    hf.transported ht (h.wave_smooth hq σ x i) (h.wave_compact hq hσ x i)
  have hρ : 0 < min 1 (r n t) := lt_min zero_lt_one (hp.pos n le_rfl t ht)
  rw [h.prefixField_velocity hq hσ x n hf ht]
  refine combine (r := fun i => r i t) (U := fun i => Local.K a.α (f i))
    hA hγ hb hl (fun i _ => h.height_pos hσ x i) (fun i hi => hp.pos i hi t ht)
    hρ (min_le_left _ _) (fun i hi => (min_le_right _ _).trans (hp.ordered i hi t ht))
    (fun i hi => hp.cost i hi t ht) ?_ ?_ ?_ hv ht hη hC
  · exact fun i _ => Core.Terminal.K_smooth ha hu (hreg i).1 (hreg i).2
  · intro i _
    apply K_even_zero
    intro z
    simp only [f, Function.comp_apply, inverse_odd hf ht, h.wave_even hq]
  · intro i hi z hz k
    exact hk (hp.pos i hi t ht) (hreg i).1.continuous (hreg i).2
      (fun y => h.wave_range hq σ x i (Ψ t y))
      (fun y hy => hp.plateau i hi t ht y hy.le) hz k

/-- Simultaneous physical Taylor control and Gevrey control of the
normalized older field, including the external velocity. -/
theorem results (ha : 0 < α) (hu : α < 1) (hγ : 0 < γ) (hC : 0 < C) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ b : ℝ in atTop,
      ∀ {a : StripSpace.Parameters} {R σ η : ℝ} {q : Field} {x : a.enlarge.space}
        {u Φ Ψ V : Velocity} {n : ℕ} {r : ℕ → ℝ → ℝ} {M : ℝ → Mat} {F : Frame (b^40) M},
      a.α = α → Core.Box a → Core.Seed R q → 0 < σ → Core.Flow (b^40) u Φ Ψ →
      Core.Background C η (b^40) V → η ≤ 1 → Core.Separated a q σ γ b x Ψ n r F →
      ∀ {t}, t ∈ Icc 0 (b^40) → M t = Core.observe α (Core.prefixField a q σ x n) Ψ V t →
      let W := Local.K α (Core.prefixField a q σ x n ∘ Ψ t) + V t
      let G := fun z => F.B (a.width n) t
        (W (F.A (a.width n) t z) - M t (F.A (a.width n) t z))
      ContDiff ℝ ∞ W ∧ ContDiff ℝ ∞ G ∧
      (∀ z : Point, ‖z‖ ≤ Scales.Q b (n+1)^5 * outer (Scales.L b n) →
        ‖G z‖ ≤ exp (-√(Scales.L b n)/2)) ∧
      (∀ d : ℝ, 0 < d → d ≤ Scales.D α b n →
        Third α (Scales.D α b n) B d (Widths.Rb α (Scales.L b n)) G) := by
  obtain ⟨A,hA,hp⟩ := physical_estimates ha hu hγ hC
  refine ⟨base A,base_ge A,?_⟩
  filter_upwards [rescale ha hu hA,eventually_gt_atTop 0,
    Real.tendsto_log_atTop.eventually_ge_atTop 8] with b hs hb hl
  intro a R σ η q x u Φ Ψ V n r M F he h hq hσ hf hv hη hsep t ht hm W G
  have hW := hp hb hl he h hq hσ hf hv hη hsep.toPlateaux ht
  have hρ : 0 < min 1 (r n t) := lt_min zero_lt_one (hsep.pos n le_rfl t ht)
  have hw : 0 < a.width n := Real.exp_pos _
  exact ⟨hW.smooth,hs (F := F) hw ht hρ (hsep.gap t ht) hW hm⟩

end Gsqg.Plane.Recovery.Old

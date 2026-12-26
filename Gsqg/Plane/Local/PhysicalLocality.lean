module

public import Gsqg.Plane.Local.Localized
public import Gsqg.Plane.Local.Localization
public import Gsqg.Plane.Local.RestoreSeparation
public import Gsqg.Plane.Local.DriftScale

/-!
# Localization for trials returned to physical space

The speed and length thresholds are uniform over every admissible trial.
Failure of existence on the normalized interval selects a finite lifespan.
All estimates use only shorter intervals where the solution is regular.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal

namespace Gsqg.Plane.Local

open Spatial Insertion MomentCorrection

variable {α T D R N δ B P : ℝ} {f q F G : Data} {x₀ : E} {θ : ScalarPath}
    {u : VectorPath} {Ω : Set E}

theorem restore_split (hN : 0 < N) (hd : 0 < δ)
    (hbg : background α N hd (shift (-x₀) f) + q = F + G) :
    f + shift x₀ (perturb α N hd q) = restoreAt α N hd x₀ F + restoreAt α N hd x₀ G := by
  rw [← map_add,← hbg]
  exact (shift_restore α hN hd f q x₀).symm

theorem restore_lifespan (hT : 0 < T) (hN : 0 < N) (hd : 0 < δ)
    (hbg : background α N hd (shift (-x₀) f) + q = F + G)
    (hfail : ¬ ExistsThrough α (F+G) T) (h : Maximal α (f + shift x₀ (perturb α N hd q)) θ u) :
    ∃ P : ℝ, 0 < P ∧ P ≤ T/N ∧
      lifetime α (f + shift x₀ (perturb α N hd q)) = ENNReal.ofReal P := by
  have hn : ¬ ExistsThrough α (f + shift x₀ (perturb α N hd q)) (T/N) := by
    rw [shift_existsThrough_restore hN hd x₀,hbg,div_mul_cancel₀ T hN.ne']
    exact hfail
  have hl := lifetime_le_of_not_closed (div_pos hT hN) hn
  have hfin := hl.trans_lt ENNReal.ofReal_lt_top
  exact ⟨_,ENNReal.toReal_pos h.positive.ne' hfin.ne,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hl).trans_eq
      (ENNReal.toReal_ofReal (div_pos hT hN).le),(ENNReal.ofReal_toReal hfin.ne).symm⟩

theorem restore_separated_before (ha : 0 < α) (hb : α < 1) (hN : 0 < N) (hd : 0 < δ)
    (hbg : background α N hd (shift (-x₀) f) + q = F + G)
    (hP : P ≤ T/N)
    (h : RegularBefore α (f + shift x₀ (perturb α N hd q)) P θ u)
    (hs : ∀ S θ u, S ≤ T → Solves α (F+G) S θ u →
      Separated S F G (R/2) (R/2) B 0 u) :
    SeparatedBefore P (restoreAt α N hd x₀ F) (restoreAt α N hd x₀ G)
      (δ*(R/2)) (δ*(R/2)) (N*δ^α*B*δ⁻¹) x₀ u := by
  intro S hS hSP
  have hst := (le_div_iff₀ hN).mp (hSP.le.trans hP)
  have hsol := h S hS hSP
  rw [restore_split hN hd hbg,← map_add] at hsol
  obtain ⟨ψ,hψ⟩ := normalized_solves hN hd hsol
  exact restore_separated hN hd (physical ha hb hψ) (hs (S*N) ψ _ hst hψ)

theorem localized_trial {r : ℝ} (ha : 0 < α) (hb : α < 1)
    (hT : 0 < T) (hD : 0 < D) (hR : 0 < R) (hΩ : IsOpen Ω) (hsub : ball x₀ r ⊆ Ω)
    (hN : 0 < N) (hd : 0 < δ)
    (hdrift : (datumSize α f + velocityConstant α * D * N * δ) * (T/N) + δ*(R/2) < r)
    (hjets : TwoJets D q) (hmass : (∫ y, ‖q y‖) ≤ D)
    (hbg : background α N hd (shift (-x₀) f) + q = F + G)
    (hfail : ¬ ExistsThrough α (F+G) T) (hB : 0 < B)
    (hs : ∀ S θ u, S ≤ T → Solves α (F+G) S θ u →
      Separated S F G (R/2) (R/2) B 0 u) :
    Localized α x₀ Ω (f + shift x₀ (perturb α N hd q)) := by
  obtain ⟨θ,u,h⟩ := exists_maximal ha hb (f + shift x₀ (perturb α N hd q))
  obtain ⟨P,hP,hPN,he⟩ := restore_lifespan hT hN hd hbg hfail h
  have hc := regular_before h hP he
  have hsep := restore_separated_before ha hb hN hd hbg hPN hc hs
  have hsup : SchwartzMap.seminorm ℝ 0 0 q ≤ D := by
    apply SchwartzMap.seminorm_le_bound ℝ 0 0 q hD.le
    intro y
    simpa only [pow_zero,one_mul] using hjets 0 (by decide) y
  obtain ⟨h₀,h₁⟩ := shift_perturb_bounds α hN hd hsup hmass x₀
  let V := datumSize α f + velocityConstant α * D * N * δ
  have hu : ∀ t ∈ Ico 0 P, ∀ x, ‖u t x‖ ≤ V :=
    fun _ ht => scaled_speed_before ha hb hc hD.le hN hd h₀ h₁ ht
  have hV : 0 ≤ V := (norm_nonneg _).trans (hu 0 (left_mem_Ico.mpr hP) 0)
  have hr : δ*(R/2)+V*P < r := by
    rw [add_comm]
    exact lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left hPN hV) le_rfl) hdrift
  rw [restore_split hN hd hbg] at h he ⊢
  exact localized_of_separated ha hb (by positivity) (by positivity) (by positivity)
    hP h he hsep hV hu hΩ hr hsub

/-- The two thresholds are independent of the eventual choice of trial. -/
theorem locality_threshold {α T D R : ℝ} (ha : 0 < α) (hb : α < 1)
    (hT : 0 < T) (hD : 0 < D) (hR : 0 < R)
    (f : Data) (x₀ : E) {Ω : Set E} (hΩ : IsOpen Ω) (hx : x₀ ∈ Ω) :
    ∃ N₀ δ₀ : ℝ, 0 < N₀ ∧ 0 < δ₀ ∧ ∀ N ≥ N₀, ∀ δ ∈ Ioc 0 δ₀,
      ∀ hd : 0 < δ, ∀ {q F G : Data},
      TwoJets D q → (∫ y, ‖q y‖) ≤ D →
      background α N hd (shift (-x₀) f) + q = F + G →
      ¬ ExistsThrough α (F+G) T →
      (∃ B : ℝ, 0 < B ∧ ∀ S θ u, S ≤ T → Solves α (F+G) S θ u →
        Separated S F G (R/2) (R/2) B 0 u) →
      Localized α x₀ Ω (f + shift x₀ (perturb α N hd q)) := by
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hx)
  obtain ⟨N₀,δ₀,hN₀,hδ₀,hdrift⟩ :=
    drift_threshold ha hb f hD.le hT (half_pos hR).le hr
  refine ⟨N₀,δ₀,hN₀,hδ₀,?_⟩
  rintro N hN δ hδ hd q F G hjets hmass hbg hfail ⟨B,hB,hs⟩
  exact localized_trial ha hb hT hD hR hΩ hsub (hN₀.trans_le hN) hd
    (hdrift N hN δ hδ) hjets hmass hbg hfail hB hs

end Gsqg.Plane.Local

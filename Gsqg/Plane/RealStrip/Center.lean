module

public import Gsqg.Plane.RealStrip.SelectedCenter
public import Gsqg.Plane.RealStrip.LateSourceMixed.General
public import Gsqg.Plane.RealStrip.LateCenter
public import Gsqg.Plane.RealStrip.EarlyCenter
public import Gsqg.Plane.RealStrip.GeneralMatrixProfiles

@[expose] public section

/-! # Uniform velocity bound at the reference point on the closed time interval -/

noncomputable section
namespace Gsqg.Plane.RealStrip.GeneralStrip

open Set Filter
open GeneralInputs (Params)
open Weighted (Front)
open Gsqg.Plane.RealStrip.GeneralWindowsProposition (Result)
open Gsqg.Plane.RealStrip.GeneralWaves (graph)
open Gsqg.Plane.RealStrip.GeneralMatrixProfiles (Output branchRates)
open StripTimes (epsilon)
open CriticalWindow (critical)
open Gsqg.ComparisonLateOn (Λ)
open Gsqg.EarlyLate (joined)
open GevreyBump (ρ)
open LevelVelocity (Kd)

set_option maxRecDepth 28000
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 150000

variable {α c₀ c₁ CV CM lo V N : ℝ}

/-- The threshold is chosen before the height, width, particular frame
and data paths. The early interval includes the join. -/
theorem center (ha : 0 < α) (hu : α < 1) (F : Front) (he : F.ε ≤ 1/10)
    (hf : CriticalBand.Thin α F)
    (c C τ : ℝ) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hle : c₀ ≤ c₁/16)
    (hCV : 1 ≤ CV) (hCM : 1 ≤ CM) (hlo : 0 < lo) (U : ℝ)
    (hV : 0 < V) (hN : 0 ≤ N) (R Z C' D : ℝ) (n₆ n₇ : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ {s : Params} {f : ℝ} {m : ℕ}
      (h : Result s F he lo f U D V N R Z C' n₆ n₇ m),
      s.α = α → s.c = c → s.C = C → s.τ = τ → s.c₀ = c₀ → s.c₁ = c₁ →
      s.CV = CV → s.CM = CM → s.l = l →
      ∀ w, Output F he (branchRates h.b) m h.b (graph h.w h.Y h.z) h.Y w →
      ∀ x : Datum s, ∀ t ∈ s.I,
        ‖Kd ρ s.α s.d (joined F (fun i : Datum s => i.frame) f (graph h.w h.Y h.z) w x t) 0‖ ≤
          epsilon s.l ^ (5/4:ℝ) := by
  obtain ⟨n,hp⟩ := LateSourceMixed.forcing_price ha hu F he c C τ hc₀ hc₁ hle hCV hCM hlo
    U hV hN R Z C' D n₆ n₇
  let K := Correction.coefficient F ha hu (critical ha hu hf 0) Z C' lo
  let B := Correction.degree α (Λ α) n₆ n
  have hs : 0 < min (c₀/2) (c₁/16) := lt_min (by positivity) (by positivity)
  filter_upwards [hp,LateCenter.late_center_budget F ha hu K B n₆ n₇,
    GeneralEarly.early_center_budget ha hu,GeneralEarly.early_small hs] with l hprice hlate hearly hsmall
  intro s f m h ea ec eC et e₀ e₁ ev em el w hw x t ht
  by_cases hjoin : t ≤ h.b.joining x
  · rw [← ea, ← el] at hearly
    rw [← e₀, ← e₁, ← el] at hsmall
    exact hearly (hw x) hsmall t ⟨ht.1,hjoin⟩
  have hd := h.close_base x n (hprice h ea ec eC et e₀ e₁ ev em el x)
  obtain ⟨u,hz⟩ := h.symmetric_base x
  have hbound := hlate h ea el x u hz
  subst α
  simp only [joined,Gsqg.ComparisonResidual.joined,Gsqg.ComparisonResidual.splice,
    ite_eq_right hjoin]
  exact hbound hd t ⟨(lt_of_not_ge hjoin).le,ht.2⟩

end Gsqg.Plane.RealStrip.GeneralStrip

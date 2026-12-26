module

public import Gsqg.Plane.RealStrip.LateSourceMixed
public import Gsqg.Plane.RealStrip.GeneralWindowsResult
public import Gsqg.Plane.RealStrip.GeneralActualStage
public import Gsqg.Plane.RealStrip.GeneralExteriorActual.Zero
public import Gsqg.Plane.RealStrip.GeneralQuadratic.Comparison
public import Gsqg.Plane.RealStrip.GeneralSource.Comparison
public import Gsqg.Plane.RealStrip.GeneralAssignedExterior.Comparison

@[expose] public section

/-!
# Comparing the two assigned right-hand sides on the same strip

The two inputs have the same matrix and reference shear. They determine
the same rescaled slab, wave and coefficient equation. The two physical
potentials are tested at one correction before any estimate is used.
The polynomial exponent is fixed before choosing the strip, the order
of the slow approximation or any of the exterior paths.
-/

noncomputable section
open Set Filter
namespace Gsqg.Plane.RealStrip.LateSourceMixed

open Weighted (Front)
open GeneralInputs (Params)
open Gsqg.Plane.RealStrip.GeneralWaves (params)
open Gsqg.Plane.RealStrip.GeneralWindowsProposition (Result)
open Gsqg.Plane.RealStrip.GeneralForcingFamily (assigned)
open Gsqg.Plane.RealStrip.GeneralSolved (forcing estimates)
open Gsqg.LateSpectralInput (read)
open Gsqg.LateSourceAggregate (Price)
open LateContraction (ball)
open Correction (Space)
open StripTimes (epsilon)
open SourceCutoff (power)

set_option maxRecDepth 24000
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 150000

variable {α c₀ c₁ CV CM lo V N : ℝ}

/-- The difference price holds on the full closed ball, with one
threshold for both windows and for all allowed inputs. -/
theorem forcing_price_ball (ha : 0 < α) (hu : α < 1) (F : Front) (he : F.ε ≤ 1/10)
    (c C τ : ℝ) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hle : c₀ ≤ c₁/16)
    (hCV : 1 ≤ CV) (hCM : 1 ≤ CM) (hlo : 0 < lo) (U : ℝ) (hV : 0 < V) (hN : 0 ≤ N)
    (R Z C' D : ℝ) (n₆ n₇ : ℕ) :
    ∃ k : ℕ, ∀ᶠ l : ℝ in atTop, ∀ {s : Params} {f : ℝ} {m : ℕ}
      (h : Result s F he lo f U D V N R Z C' n₆ n₇ m),
      s.α = α → s.c = c → s.C = C → s.τ = τ → s.c₀ = c₀ → s.c₁ = c₁ →
      s.CV = CV → s.CM = CM → s.l = l →
      ∀ x : Datum s,
      let x₀ := ofSymmetric (x.base h.b.valid)
      let g := forcing h.A h.w h.y h.d h.hd
      ∀ z : Space F (params h.A.scale.prepared h.w x), ‖z‖ ≤ ball s.Q →
      Price (params h.A.scale.prepared h.w x) (h.w.trace x).κ (g x z - g x₀ z)
        (s.Q ^ k * epsilon s.l ^ (3/2:ℝ)) (s.Q ^ k * epsilon s.l ^ 2) := by
  obtain ⟨B,n,hB,hquad⟩ :=
    GeneralQuadratic.uniform ha hu F he hc₀ hlo U V N n₆ n₇
  obtain ⟨j,hshear⟩ := GeneralTransport.uniform_mixed F α C U hlo hc₀ hV.le hN n₆ n₇
  have hext := GeneralAssignedExterior.comparison ha hu F hCV hCM hc₁ hlo hc₀ hle U hV hN n₆ n₇
  have hE := GeneralAssignedExterior.cost_nonneg hlo U hV.le hN
  refine ⟨degree n j (power n₇),?_⟩
  filter_upwards [hquad,hshear,hext,uniform F hB hE n j (power n₇) ha hu] with l hq hs hx hb
  intro s f m h ea ec eC et ec₀ ec₁ ev eM el x
  subst α c C τ c₀ c₁ CV CM l
  intro x₀ g z hz
  let r := h.A.scale.prepared
  let G := assigned h.w h.y h.d
  let Φ (i : Datum s) := LateSourceBridge.fields r (h.w.trace i) h.hd (G i)
  let u (i : Datum s) (a : Space F (params r h.w i)) :=
    read (LateSourceBridge.path r (h.w.trace i) he h.hd (G i) a)
  have H := estimates h.A h.w h.y h.d h.hd x
  have H₀ := estimates h.A h.w h.y h.d h.hd x₀
  refine hb (p := params r h.w x) (lam := (h.w.trace x).κ) h.hd
    (P := Φ x) (P₀ := Φ x₀) (z := z) (R := u x) (S := u x₀)
    (b := s.Q ^ j * epsilon s.l ^ 3) rfl rfl
    (Gsqg.LateParameters.Prepared.nonneg (h.w.trace x))
    (H.2.1.represents z hz) (H₀.2.1.represents z hz) ?_ ?_ ?_ ?_ le_rfl ?_
  · exact GeneralExteriorActual.linear_base (data := r) h.d h.w x h.y h.hd
  · exact GeneralExteriorActual.contribution_base (data := r) h.d h.w x h.y z h.hd
  · exact GeneralQuadratic.compare h.A h.w h.y h.d x h.hd hq z hz
  · exact GeneralSource.compare h.A.scale.toData h.w h.y h.d x h.hd hs z hz
  · exact GeneralAssignedExterior.compare h.A h.w h.y h.d x h.hd hx H.1 z hz

/-- Evaluate the difference at the fixed point for the zero exterior
fields. The two terms entering the common selector retain the stated
exponents on their respective windows. -/
theorem forcing_price (ha : 0 < α) (hu : α < 1) (F : Front) (he : F.ε ≤ 1/10)
    (c C τ : ℝ) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hle : c₀ ≤ c₁/16)
    (hCV : 1 ≤ CV) (hCM : 1 ≤ CM) (hlo : 0 < lo) (U : ℝ) (hV : 0 < V) (hN : 0 ≤ N)
    (R Z C' D : ℝ) (n₆ n₇ : ℕ) :
    ∃ k : ℕ, ∀ᶠ l : ℝ in atTop, ∀ {s : Params} {f : ℝ} {m : ℕ}
      (h : Result s F he lo f U D V N R Z C' n₆ n₇ m),
      s.α = α → s.c = c → s.C = C → s.τ = τ → s.c₀ = c₀ → s.c₁ = c₁ →
      s.CV = CV → s.CM = CM → s.l = l →
      ∀ x : Datum s,
      let x₀ := ofSymmetric (x.base h.b.valid)
      let g := forcing h.A h.w h.y h.d h.hd
      Price (params h.A.scale.prepared h.w x) (h.w.trace x).κ (g x (h.z x₀) - g x₀ (h.z x₀))
        (s.Q ^ k * epsilon s.l ^ (3/2:ℝ)) (s.Q ^ k * epsilon s.l ^ 2) := by
  obtain ⟨k,hk⟩ := forcing_price_ball ha hu F he c C τ hc₀ hc₁ hle hCV hCM hlo U hV hN
    R Z C' D n₆ n₇
  refine ⟨k,?_⟩
  filter_upwards [hk] with l hl
  intro s f m h ea ec eC et ec₀ ec₁ ev eM el x x₀ g
  exact hl h ea ec eC et ec₀ ec₁ ev eM el x (h.z x₀) (h.solution.fixed x₀).1

end Gsqg.Plane.RealStrip.LateSourceMixed

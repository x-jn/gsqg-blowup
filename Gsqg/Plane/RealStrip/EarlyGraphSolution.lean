module

public import Gsqg.Plane.RealStrip.EarlyGraph
public import Gsqg.Plane.RealStrip.EarlyTrace
public import Gsqg.Plane.RealStrip.EarlyFinal

@[expose] public section

noncomputable section
namespace Gsqg.Plane.RealStrip.EarlyGraph

open Set Filter Topology MeasureTheory
open EarlyKernel (Domain)
open EarlyTensor EarlyHigher Gsqg.EarlyFinal EarlyNumerics
open Gsqg.EarlyTrace (onTime background_mixed original)
open Gsqg.EarlyGraph (initial_slice)
open LevelVelocity (slice)
open LevelGraph (W)
open LevelComparison (domain rescale)
open StripTimes

variable {α C H c c₁ : ℝ} {ρ : ℝ → ℝ}

/-- Early transport for the selected graph at the join, including the
mollified initial datum. The constants controlling each derivative of
the mollified datum depend only on the reference front and the order. -/
theorem of_graphs (P : Weighted.Front) (he : P.ε ≤ 1/10) (n : ℕ)
    (hα : 0 < α) (h1 : α < 1) (κ : ℝ) (hρ : ContDiff ℝ 2 ρ)
    (hs : ∀ x, 1 < |x| → ρ x = 0)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (D E C₆ : ℝ) (hc : 0 < c) (hcc : c ≤ c₁/16) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ l : ℝ in atTop, ∀ (T d : ℝ), 0 < d →
      ∀ (ν χ r lam : ℝ → ℝ) (h : Frame l C T ν χ r lam), lam T = q l ^ exponent α →
      ∀ (η : Point → ℝ) (V F : Domain T → Point), Exterior (n+2) α l E c₁ η V F →
      ∀ (I I' : Set ℝ) (Y Z : LevelGraph.Point → ℝ),
      let g := Kernel.velocity (Kernel.potential α κ ρ d⁻¹)
      Slow (n+2) P l H I Y lam ν χ r g V →
      Late (n+2) P l T D C₆ c I' Z Y →
      let b := onTime (T := T) (W (Weighted.p P) lam Y)
      let f := slice (W (Weighted.p P) lam Z) T
      let t₀ : Time T := ⟨0,left_mem_Icc.mpr h.time⟩
      BddJet (n+3) B b ∧
      ∃ w, Solution (n+2) l c g ν χ r η V F b f w ∧
        (∀ (t : Time T) x, gradSize (fun y => w (t,y)) x ≤ q l) ∧
        (∀ (t : Time T) x, |w (t,x) - LevelComparison.scalar (Weighted.p P) 0 x| ≤
          target l c + epsilon l ^ 2) ∧
        ∀ R w₀ Cₘ : ℝ, 1 ≤ R → 0 < w₀ → 1 ≤ Cₘ →
          let w' := fun x => w (t₀,x)
          StripMollify.S3 R w₀ (q l^Cₘ) (n+2) (referenceBound P he) w'
            (Gsqg.StripMollify.initial R (Real.exp (-4*q l^Cₘ)) w₀ w') := by
  obtain ⟨B,hB,hb⟩ := background_mixed P he (n+3) H hH
  have ha : 0 ≤ exponent α := by unfold exponent; positivity
  obtain ⟨J,hj⟩ := EarlyTrace.eventual_terminal P he (n+1) (exponent α) D H C₆ c ha hc
  refine ⟨B,hB,?_⟩
  filter_upwards [hb,hj,st_early n hα h1 κ hρ hs hB hC E J hc hcc,
    eventually_ge_atTop 0,tendsto_q.eventually_ge_atTop (2*(4+B))]
    with l hb hj hsol hl hq
  intro T d hd ν χ r lam h hlam η V F hV I I' Y Z g hY hZ b f t₀
  let t₁ : Time T := ⟨T,right_mem_Icc.mpr h.time⟩
  obtain ⟨hwB,hwB'⟩ := hb hY.sub Y lam hY.slices hY.size hY.smooth.continuousOn
  have hsY : ContDiffOn ℝ (n+3:ℕ) (rescale Y T (lam T)) (domain P.ε) :=
    (hY.slices t₁).of_le (by exact_mod_cast (show n+3 ≤ n+4 by omega))
  obtain ⟨hprof,herr,hf⟩ := hj T Z Y lam hlam hsY hZ.smooth
    (fun i j hij => hY.size t₁ i j (by omega)) hZ.size I'
    hZ.admissible hZ.regular hZ.mem b B h.time hwB (fun _ => rfl)
  have hin : Inputs (n+2) α l B E J c c₁ g ν χ r η V F b f :=
    ⟨hV.cutoff,hV.exterior,hV.perturbation,hwB,
      original hY.sub hY.regular hY.smooth hY.equation,
      hY.profile,hf,hprof,herr⟩
  obtain ⟨w,hw⟩ := hsol T d hd ν χ r lam h η V F b f hin
  have hm : 2 ≤ n+2 := by omega
  have hb' := EarlySmooth.restrict_order (Nat.le_succ (n+2)) hwB
  refine ⟨hwB,w,hw,fun t x => (hw.gradient hl hc hm hb' t x).trans hq,?_,?_⟩
  · intro t x
    exact (abs_sub_le _ (b (t,x)) _).trans
      (add_le_add (hw.estimate t 0 0 (by omega) x) (hwB' t 0 0 (by omega) x))
  · intro R w₀ Cₘ hR hw₀ hCₘ
    exact Gsqg.Plane.RealStrip.EarlyFinal.Solution.initial_s3 hw hl hc hm hb' he t₀
      (initial_slice hY.admissible hY.initial) hR hw₀ hCₘ hq

end Gsqg.Plane.RealStrip.EarlyGraph

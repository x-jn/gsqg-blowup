module

public import Gsqg.ComparisonLate
public import Gsqg.Plane.RealStrip.ComparisonResidual

@[expose] public section

noncomputable section
namespace Gsqg.Plane.RealStrip.ComparisonLate

open Set Real Filter MeasureTheory Metric
open LevelGraph (bands)
open LevelVelocity (slice Kd)
open TimeChange StripTimes
open Gsqg.ComparisonLate (factor rate cost perturbation clock_budget perturbation_nonneg
  vertical_difference profile_bound Windows budget)
open Gsqg.ComparisonResidual (Vertical)
open Gsqg.Plane.RealStrip.ComparisonResidual (Profile)
open EarlyKernel (Domain)
open EarlyTransport (read)
open scoped Topology ContDiff

variable {p lam : ℝ → ℝ} {Z : LevelGraph.Point → ℝ}
  {e d α P Cρ D A : ℝ} {ρ : ℝ → ℝ} {l f T τ lo γ : ℝ} {ν : ℝ → ℝ}

/-- The vertical bound uses the support margin and comparison with the flat profile. -/
theorem late (h : LevelGraph.Admissible e (Icc τ T) p Z)
    (hρ : HeatCutoff.Cutoff ρ Cρ) (hα : 0 < α) (h1 : α < 1) (hd : 0 < d)
    (hD : 0 ≤ D) (hk : EarlyVelocity.Strip (5/4) D (VelocityPhysical.cutoff α ρ d))
    (hl : 0 < l) (hlo : 0 < lo) (hf : lo ≤ f) (hP : ∀ y, |p y| ≤ P) (hA : 0 ≤ A)
    (hc : Change τ T ν) (hv : ContinuousOn ν (Icc τ T))
    (hs : |clock T ν τ| ≤ q l ^ 2)
    (hw : ContDiffOn ℝ 1 (LevelGraph.W p lam Z) (LevelGraph.cylinder (Icc τ T)))
    (hz : ∀ t ∈ Icc τ T, ∀ x, ∀ y ∈ bands e,
      |Z ((t,x),y)| ≤ A * perturbation l f (clock T ν t))
    {Q : ℝ} (hp : Profile (Icc τ T) Q (slice (LevelGraph.W p lam Z))) :
    Vertical τ T (VelocityPhysical.cutoff α ρ d) ν
      (slice (LevelGraph.W p lam Z)) (fun t => factor D P A * rate T l f ν t)
      (factor D P A * cost l lo) := by
  obtain ⟨hi,hc'⟩ := clock_budget hl hlo hf hc hv hs
  have hP₀ : 0 ≤ P := (abs_nonneg _).trans (hP 0)
  have he : 0 ≤ factor D P A := by unfold factor; positivity
  refine ⟨hi.const_mul _,?_,?_⟩
  · rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left hc' he
  intro t ht z _
  have hq := perturbation_nonneg l f (clock T ν t)
  have hsize := vertical_difference h hρ hα h1 hd hk
    (LevelVelocity.slice_smooth hw ht).continuous
    (fun y hy => hp.support t ht y ((by norm_num : (115/100:ℝ) ≤ 5/4).trans hy.le))
    (by positivity : 0 ≤ 2 * P * (A * perturbation l f (clock T ν t)))
    (fun y => profile_bound h ht hP (mul_nonneg hA hq) y (hz t ht _)) z
  change |ν t * (Kd ρ α d (slice (LevelGraph.W p lam Z) t) z).2| ≤ _
  rw [abs_mul,abs_of_pos (hc.pos t ht)]
  refine (mul_le_mul_of_nonneg_left hsize (hc.pos t ht).le).trans_eq ?_
  unfold factor rate
  ring

/-- Both integrable majorants for (S2) at a single, data-independent
threshold. The same kernel constant works for the early transported
profile and for the signed difference from the flat profile. -/
theorem both (P : Weighted.Front) (hα : 0 < α) (h1 : α < 1)
    (hρ : HeatCutoff.Cutoff ρ Cρ) (hlo : 0 < lo) (hA : 0 ≤ A) (hγ : 0 < γ) :
    ∀ᶠ l : ℝ in atTop,
    ∀ {τ T C C' c d f S Q : ℝ} {m : ℕ} {g b bstar ν χ r lam : ℝ → ℝ}
      {η : Point → ℝ} {V F : Domain τ → Point} {bg w : Domain τ → ℝ}
      {Z : LevelGraph.Point → ℝ} {Z₁ : ℝ → ℝ → ℝ},
      0 < d → lo ≤ f → Gsqg.EarlyFinal.Frame l C τ ν χ r lam →
      Gsqg.EarlyFinal.Solution m l c (VelocityPhysical.cutoff α ρ d) ν χ r η V F bg
        (slice (LevelGraph.W (Weighted.p P) lam Z) τ) w →
      Late τ T α C' l (q l) S f g b bstar ν → ContinuousOn ν (Icc τ T) →
      LevelGraph.Admissible P.ε (Icc τ T) (Weighted.p P) Z →
      ContDiffOn ℝ 1 (LevelGraph.W (Weighted.p P) lam Z) (LevelGraph.cylinder (Icc τ T)) →
      Profile (Icc τ T) Q (slice (LevelGraph.W (Weighted.p P) lam Z)) →
      Windows l f S τ T A P.ε ν Z Z₁ →
      ∃ u₀ u₁ B₀ B₁,
        Vertical 0 τ (VelocityPhysical.cutoff α ρ d) ν (read w) u₀ B₀ ∧
        Vertical τ T (VelocityPhysical.cutoff α ρ d) ν
          (slice (LevelGraph.W (Weighted.p P) lam Z)) u₁ B₁ ∧
        B₀ + B₁ ≤ (nextScale l)⁻¹ ^ 37 ∧ (nextScale l)⁻¹ ^ 37 ≤ γ/8 := by
  obtain ⟨D,hD,hk⟩ := EarlyVelocity.strip_gsqg hα h1
    (show (0:ℝ) < 5/4 by norm_num) (HeatKernel.coefficient α)
    (hρ.smooth.of_le (by simp)) (fun x hx => hρ.support x hx.le)
  obtain ⟨M,hM⟩ := LevelVelocity.front_bound P
  have hm (y) : |Weighted.p P y| ≤ (M:ℝ) := by simpa [Real.norm_eq_abs] using hM y
  have hb := budget hlo hD.le (show 0 ≤ factor D M (A+1) by unfold factor; positivity) hγ
  have hL : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num)
  filter_upwards [hb,hL.eventually_ge_atTop 1,eventually_gt_atTop 0] with l hcost hL' hl
  intro τ T C C' c d f S Q m g b bstar ν χ r lam η V F bg w Z Z₁
    hd hf hframe hearly hc hv ha hw hp hz
  have hstrip : EarlyVelocity.Strip (5/4) D (VelocityPhysical.cutoff α ρ d) :=
    hk d⁻¹ (inv_pos.mpr hd).le
  have h₀ := Vertical.of_early (Gsqg.EarlyGraph.early_vertical hframe hearly hD.le hstrip)
  have h₁ := late ha hρ hα h1 hd hD.le hstrip hl hlo hf hm (by positivity : 0 ≤ A+1)
    hc.rescale hv hc.coefficients.length hw (hz.displacement hc.rescale hL' hA) hp
  exact ⟨_,_,_,_,h₀,h₁,hcost⟩

end Gsqg.Plane.RealStrip.ComparisonLate

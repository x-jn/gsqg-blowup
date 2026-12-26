module

public import Gsqg.LateSourceParts
public import Gsqg.Plane.RealStrip.SourceCutoffPrice
public import Gsqg.Plane.RealStrip.SourceQuadraticWindows

@[expose] public section

/-! # Cutoff and quadratic sources on real perturbations -/

noncomputable section
open Set Filter MeasureTheory
open scoped Gsqg.GraphFront
namespace Gsqg.Plane.RealStrip.LateSourceParts

open Weighted (Front both)
open LateSpace (Params J)
open Correction (Space raw)

open StripTimes (epsilon nextScale q)
open Gsqg.LateSourceAggregate
open Gsqg.SourceCutoffPrice (Matching Priced Reserve)
open SourceCutoff (Mass)
open Mixed (mixed)
open StripLinearLow (tiny)

export Gsqg.LateSourceParts
  (initial common_residual common_difference wave_residual Same agrees joined shear value Joint)

set_option maxRecDepth 6500
set_option maxHeartbeats 750000

variable {F : Front} {p : Params} {lam : ℝ → ℝ} {l α d : ℝ}

/-- Linear cutoff term T₂ with the scalar restored in the original source.
Difference and recombination commute before applying frequency selection. -/
def discrepancy (ha : 0 < α) (h1 : α < 1) (hd : 8 ≤ d) (lam : ℝ → ℝ)
    (x : Space F p) : Source F :=
  fun k t => SourceCutoff.discrepancy ha h1 hd F (lam t*k) (raw x k t)

theorem T₂ (ha : 0 < α) (h1 : α < 1) (hd : 8 ≤ d) (r : Reserve p l)
    (x y : Space F p)
    (h : Priced p lam
      (SourceCutoffPrice.regular ha h1 hd lam x - SourceCutoffPrice.regular ha h1 hd lam y)
      (SourceCutoffPrice.scalar α d lam x - SourceCutoffPrice.scalar α d lam y)
      (epsilon l * ‖x-y‖)) :
    Remainder p lam (discrepancy ha h1 hd lam x - discrepancy ha h1 hd lam y) ‖x-y‖ := by
  obtain ⟨v,hv,hb⟩ := h
  have hL := zero_lt_one.trans_le p.hL
  have hr : epsilon l * ‖x-y‖ ≤ subJ p ‖x-y‖ := mul_le_mul_of_nonneg_right
    (r.energy.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)))
    (norm_nonneg _)
  have hs : epsilon l * ‖x-y‖ ≤ subI p ‖x-y‖ := mul_le_mul_of_nonneg_right
    (r.early.trans (div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) (by norm_num)))
    (norm_nonneg _)
  refine (price_common hb hv hr hs).congr (Eventually.of_forall fun k _ =>
    Eventually.of_forall fun t => ?_)
  simp only [Pi.sub_apply,discrepancy,map_sub]
  rw [← SourceCutoffPrice.recombine ha h1 hd lam x k t,
    ← SourceCutoffPrice.recombine ha h1 hd lam y k t]
  abel

section Quadratic

open Gsqg.Plane.RealStrip.SourceQuadraticWindows (Background Budget Coeff Output source residual output Physical)
open LateContraction (ball)
open GraphLinear (Data)
open Gsqg.SourceCoupling (Represents)

/-- Keep the stronger charge for the two derivative slots. The explicit
output of the quadratic estimate uses half the energy envelope in each
slot, before relaxing to the derivative budget of Proposition 5.9. -/
theorem T₃ {u v : Space F p} {z : Coeff F p} {g j e : Cost}
    (hd : p.δ = tiny p.L)
    (h : Output p lam z ‖u-v‖ g j e) (he : ∀ k, 2 * j k = g k) :
    Remainder p lam (source z) ‖u-v‖ := by
  have hL := zero_lt_one.trans_le p.hL
  have hr : (p.L^70)⁻¹ * ‖u-v‖ / 16 ≤ subJ p ‖u-v‖ := by
    unfold subJ
    linarith only [show 0 ≤ (p.L^70)⁻¹ * ‖u-v‖ by positivity]
  have hs : tiny p.L * ‖u-v‖ / 16 ≤ subI p ‖u-v‖ := by
    unfold subI
    linarith only [show 0 ≤ tiny p.L * ‖u-v‖ by unfold tiny; positivity]
  have hj : Mass j (subJ p ‖u-v‖) := by
    have heq : j = fun k => (1/2:ℝ) * g k := funext fun k => by linarith only [he k]
    rw [heq]
    apply raise (h.energy.scale (by norm_num))
    exact (mul_le_of_le_one_left (by positivity) (by norm_num)).trans hr
  refine price_regular ?_ (raise h.energy hr) hj hj (raise h.early hs)
  filter_upwards [h.raw] with k hk
  intro hne
  rw [← hd]
  exact hk hne

open Gsqg.Plane.RealStrip.SourceQuadraticWindows (valid budget whole_path same_price)

theorem uniform_quadratic {c₀ : ℝ} (hc : 0 < c₀) (n₆ n₇ : ℕ) (Λ : ℝ) (P₀ : Data (both F))
    {lo : ℝ} (hlo : 0 < lo) (B : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ {p : Params}, p.L = nextScale l →
      ∀ {f : ℝ}, f ∈ Icc lo B → ∀ {lam shear : ℝ → ℝ},
      ∀ (y : Physical p c₀ f Λ n₆ n₇ lam shear),
      ∀ (P : Data (both F)), P.α = P₀.α → P.c = P₀.c → P.p = P₀.p →
      ∀ (x : Background F p lam) (u v : Space F p),
      ‖u‖ ≤ ball p.Q → ‖v‖ ≤ ball p.Q →
      ∃ z : Coeff F p, Represents mixed (residual y.slab P x u v) z ∧
        Remainder p lam (source z) ‖u-v‖ := by
  let D := 1+lo⁻¹
  have hD : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  have hl : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num)
  filter_upwards [hl.eventually (valid hc n₆ n₇ Λ),
    budget B (K := SourceQuadraticWindows.price P₀ D) ENNReal.toReal_nonneg] with l hg hbudget
  intro p hp f hf lam shear y P hα hc' hP x u v hu hv
  have hy := hg hp y
  have h₁ : 1 ≤ D * f :=
    (inv_mul_cancel₀ hlo.ne').symm.trans_le
      (mul_le_mul (le_add_of_nonneg_left zero_le_one) hf.1 hlo.le (zero_le_one.trans hD))
  have pay : Budget B p.L (SourceQuadraticWindows.price P D) (‖u‖+‖v‖) := by
    rw [same_price P P₀ hα hc' hP,hp]
    apply hbudget (by positivity)
    rw [two_mul,show q l = p.Q by rw [y.scale,hp]; rfl]
    exact add_le_add hu hv
  obtain ⟨z,hz,g,hg',hb⟩ := whole_path y.slab hy hf.2 P x u v hD h₁ pay
  have h := output y.slab hy hf.2 pay (norm_nonneg (u-v)) g hg' hb
  exact ⟨z,hz,T₃ hy.root h (fun _ => (mul_assoc _ _ _).symm)⟩

end Quadratic

section Cutoff
open Gsqg.Plane.RealStrip.SourceCutoffPrice (fundamental)
open EvolutionPhysical (Slab)

/-- The same truncation and wave graph give the linear wave error and
the linearized source on arbitrary graph differences. -/
theorem uniform_cutoff {lo : ℝ} (ha : 0 < α) (h1 : α < 1)
    (F : Front) (M U V : ℝ) (hlo : 0 < lo) (n : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∃ hd : 8 ≤ SourceCutoff.length α M l,
      ∀ {p : Params} {f Λ C : ℝ} {lam B Bhat : ℝ → ℝ}, Matching p l f →
      p.n₇ = n → Slab p.a p.T p.Q Λ f lam B →
      (∀ s ∈ Icc p.a 0, |Bhat s - B s| ≤ epsilon l ^ 2) →
      ContinuousOn Bhat (Icc p.a 0) →
      ∀ {x v : J F} {X : ℝ → Weighted.Pair F} {z : ℝ → J F},
      WaveVarying.Graph F ha h1 C (q l) (nextScale l) p.T p.a f lam B x v X z →
      C + 1/5 ≤ p.n₆ → lo ≤ f → f ≤ U → ‖v‖ ≤ V →
      Residual p lam (fundamental ha h1 hd lam B Bhat z) ∧
      ∀ u y : Space F p, Remainder p lam
        (discrepancy ha h1 hd lam u - discrepancy ha h1 hd lam y) ‖u-y‖ := by
  filter_upwards [SourceCutoffPrice.reserve,SourceCutoffPrice.T₂ ha h1 F M hlo n,
    SourceCutoffPrice.r₁ ha h1 F M U V hlo] with l hr h₂ h₁
  obtain ⟨hd,h₂⟩ := h₂
  obtain ⟨_,h₁⟩ := h₁
  refine ⟨hd,?_⟩
  intro p f Λ C lam B Bhat hp hn sl hB hc x v X z hg hN hf hU hv
  have r := hr p hp.Q hp.L
  exact ⟨common_residual r hp.L le_rfl (h₁ hp sl hB hc hg hN hf hU hv),
    fun u y => T₂ ha h1 hd r u y (h₂ hp hn sl hf u y)⟩

end Cutoff

end Gsqg.Plane.RealStrip.LateSourceParts

module

public import Gsqg.SourceCutoffPrice
public import Gsqg.Plane.RealStrip.LateOfRaw

@[expose] public section

/-!
# Cutoff terms for the selected source in Proposition 5.9

Use the same continuous representatives and norm as the complete
contraction space. We only split off a vertical constant for T₂. The two
unit modes in r₁ have unchanged weights and phases.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Gsqg.GraphFront

namespace Gsqg.Plane.RealStrip.SourceCutoffPrice
open Weighted (Front both)
open SourceCutoff (J Mass Prices)
open StripTimes (q nextScale epsilon)
open StripLinearLow (Raw tiny)
open StripLinearSplit (SourceJets)
open LateSpace (Params)
open Correction (Space raw)
open Correction (jet jet_mass jet_point jet_nonneg)
open LateContraction (Difference Cap)
open Mixed (mixed)
open EvolutionPhysical (Slab)
open WaveVarying (Graph modes)
open StripWave (mu terminal)
open StripLinearHigh (analytic)
set_option maxRecDepth 5000
set_option maxHeartbeats 700000

variable {F : Front} {p : Params} {α d l lo f Λ : ℝ} {lam B Bhat : ℝ → ℝ}

export Gsqg.SourceCutoffPrice (Priced Matching matching fundamental lower r₁ Reserve reserve raise coefficients)

variable (ha : 0 < α) (h1 : α < 1) (hd : 8 ≤ d)

def regular (lam : ℝ → ℝ) (x : Space F p) (k s : ℝ) :=
  SourceCutoff.remainder ha h1 hd F (lam s*k) (raw x k s)

def scalar (α d : ℝ) (lam : ℝ → ℝ) (x : Space F p) (k s : ℝ) :=
  SourceCutoff.rank F (lam s*k) (raw x k s) (α := α) (d := d)

theorem recombine (lam : ℝ → ℝ) (x : Space F p) (k s : ℝ) :
    regular ha h1 hd lam x k s + GraphDuhamel.constant F (scalar α d lam x k s) =
      SourceCutoff.discrepancy ha h1 hd F (lam s*k) (raw x k s) :=
  (SourceCutoff.split ha h1 hd F _ _).symm

theorem regular_sub (lam : ℝ → ℝ) (x y : Space F p) :
    regular ha h1 hd lam (x-y) =ᵐ[mixed] regular ha h1 hd lam x - regular ha h1 hd lam y := by
  filter_upwards [Correction.raw_sub x y] with k hk
  funext s
  simp only [regular,Pi.sub_apply,hk,map_sub]

theorem scalar_sub (α d : ℝ) (lam : ℝ → ℝ) (x y : Space F p) :
    scalar α d lam (x-y) =ᵐ[mixed] scalar α d lam x - scalar α d lam y := by
  have hm (u v : J F) : SourceCutoff.mean F (u-v) =
      SourceCutoff.mean F u - SourceCutoff.mean F v := by
    apply sub_eq_zero.mp
    rw [← norm_eq_zero,← GraphDuhamel.constant_norm (F := F)]
    simp only [map_sub,SourceCutoff.mean_eq,sub_self,norm_zero]
  filter_upwards [Correction.raw_sub x y] with k hk
  funext s
  simp only [scalar,SourceCutoff.rank,Pi.sub_apply,hk,hm,mul_sub]

/-- Substitute the actual element of the Banach space in the
two-window estimate. No bound on the graph difference or separate
measurability hypothesis is needed. -/
theorem direction (F : Front) (M : ℝ) (hlo : 0 < lo) (n : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∃ hd : 8 ≤ SourceCutoff.length α M l,
      ∀ {p : Params} {f Λ : ℝ} {lam B : ℝ → ℝ}, Matching p l f → p.n₇ = n →
      Slab p.a p.T p.Q Λ f lam B → lo ≤ f → ∀ x : Space F p,
      Priced p lam (regular ha h1 hd lam x) (scalar α (SourceCutoff.length α M l) lam x)
        (epsilon l * ‖x‖) := by
  filter_upwards [SourceCutoff.T₂ ha h1 F M hlo n] with l h
  obtain ⟨hd,H⟩ := h
  refine ⟨hd,?_⟩
  intro p f Λ lam B hp hn sl hf x
  subst n
  have hl := lower sl hf
  obtain ⟨g,hg,hout⟩ := H hp.prices sl.join.1 (ρ := p.ρ) hl
    (u := raw x) (jet_mass x) (Eventually.of_forall fun k _ =>
      ⟨jet_nonneg x 0 k, jet_nonneg x 1 k,by
        rw [← hp.Q]
        exact fun _ hs => jet_point x 0 k hs, by
        rw [← hp.Q]
        exact fun _ hs => jet_point x 1 k hs⟩)
  refine ⟨g,hg,?_⟩
  filter_upwards [hout] with k hk
  intro hne
  have hu := (Correction.raw_continuous x k).continuousOn (s := Icc p.a 0)
  have hpos : ∀ s ∈ Icc p.a 0, 0 < lam s := fun s hs => hlo.trans_le (hl s hs)
  rw [hp.Q,hp.L]
  exact ⟨SourceCutoff.Output.T₂_raw ha h1 hd (hk hne) sl.lip.choose_spec.continuousOn
    hpos hne hu, (hk hne).jets⟩

theorem T₂ (F : Front) (M : ℝ) (hlo : 0 < lo) (n : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∃ hd : 8 ≤ SourceCutoff.length α M l,
      ∀ {p : Params} {f Λ : ℝ} {lam B : ℝ → ℝ}, Matching p l f → p.n₇ = n →
      Slab p.a p.T p.Q Λ f lam B → lo ≤ f → ∀ x y : Space F p,
      Priced p lam (regular ha h1 hd lam x - regular ha h1 hd lam y)
        (scalar α (SourceCutoff.length α M l) lam x - scalar α (SourceCutoff.length α M l) lam y)
        (epsilon l * ‖x-y‖) := by
  filter_upwards [direction ha h1 F M hlo n] with l h
  obtain ⟨hd,H⟩ := h
  refine ⟨hd,?_⟩
  intro p f Λ lam B hp hn sl hf x y
  exact (H hp hn sl hf (x-y)).congr
    (regular_sub ha h1 hd lam x y) (scalar_sub α _ lam x y)

theorem Reserve.difference (r : Reserve p l) {g : ℝ → ℝ} (x : Space F p)
    (h : Mass g (epsilon l * ‖x‖)) :
    Difference p.L 1 ‖x‖ (LateContraction.energy p.Q p.a p.T p.h p.r₀ p.ω p.ρ (raw x))
      g g g g := by
  have he : 0 < epsilon l := Real.exp_pos _
  have hL : (p.L^70)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ p.hL)
  have hc := Cap.of_mass h
  have hj := hc.add hc
  refine ⟨⟨g,Cap.of_mass (raise h (mul_le_mul_of_nonneg_right
      (show epsilon l ≤ (p.L^70)⁻¹ by linarith [r.energy]) (norm_nonneg x))),?_⟩,
    ⟨by positivity,hj.meas,hj.bound.trans (ENNReal.ofReal_le_ofReal ?_)⟩,
    Cap.of_mass (raise h (mul_le_mul_of_nonneg_right
      (show epsilon l ≤ tiny p.L by linarith [r.early]) (norm_nonneg x)))⟩
  · exact Eventually.of_forall fun k => ⟨h.pos k,
      le_add_of_nonneg_left (mul_nonneg zero_le_one
        (add_nonneg (Correction.energy_nonneg x _) (Correction.energy_nonneg x _)))⟩
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [r.energy]) (norm_nonneg x)

end Gsqg.Plane.RealStrip.SourceCutoffPrice

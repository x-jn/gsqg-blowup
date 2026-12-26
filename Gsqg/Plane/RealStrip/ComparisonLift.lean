module

public import Gsqg.ComparisonLift
public import Gsqg.Plane.RealStrip.LateOfRaw
public import Gsqg.Plane.RealStrip.LateSynthesis
public import Gsqg.Plane.RealStrip.SelectionBasic

@[expose] public section

/-!
# Initial energy trace of the real correction

The common endpoint selector lifts either frequency sign without a parity
constraint on the vertical jet. Integrating its energy bound against the
mixed measure retains every integer atom and the original factor L⁵.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.ComparisonLift

open Set Filter MeasureTheory
open Weighted (Front)
open CriticalBand (Thin)
open GraphEnergy (iota)
open GraphEndpoint (Control)
open EvolutionPhysical (Slab)
open EvolutionFrozen (scaleQ)
open StripLinearLow (Ready)
open Gsqg.SlowProjection (front)
open LateSpace (Params)
open Correction (raw)
open Gsqg.Plane.RealStrip.LateSynthesis (row row_integrable)
open Mixed (mixed)
open scoped Gsqg.GraphFront Topology

export Gsqg.ComparisonLift (power exponent lift_signed lift_front omega)

set_option maxRecDepth 10000

variable {F : Front} {α b l CΛ Z C A c₀ : ℝ} {m n₆ : ℕ}
  {ha : 0 < α} {h₁ : α < 1} {hf : Thin α F} {lam B : ℝ → ℝ}
variable {p : Params} {z : Correction.Space F p}

def Selected (ha : 0 < α) (h₁ : α < 1) (hf : Thin α F)
    (w : Slab p.a p.T p.Q CΛ l lam B) (z : Correction.Space F p) : Prop :=
  ∀ᵐ k ∂mixed, ∀ hk : k ≠ 0, ∃ N y,
    LateContraction.Resolves ha h₁ hf w hk p.μ N y (raw z k)

open SourceCutoff (massCost)
open LateContraction (energy)

def budget (z : Correction.Space F p) : ℝ → ℝ :=
  massCost (energy p.Q p.a p.T p.h p.r₀ p.ω p.ρ (raw z))

theorem budget_pos (z : Correction.Space F p) (k : ℝ) : 0 ≤ budget z k :=
  mul_nonneg (by positivity) (Correction.energy_nonneg z k)

/-- On the first time window use only the energy component. At this
time the weight is exactly ω, independently of the frequency. -/
theorem energy_bound (z : Correction.Space F p) (h : p.a < -p.T) (k : ℝ) :
    ‖iota F 1 (raw z k p.a)‖ ≤ p.ω * budget z k := by
  have he := Correction.energy_point z k (left_mem_Icc.mpr p.ha.2)
  rw [StripLinearLow.weight,ite_eq_left h,GraphEnergy.iota_norm] at he
  refine le_trans ?_ (he.trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (Correction.energy_nonneg z k)
      (show 1 ≤ 1 + |k| by simp)) p.w.omega.le))
  exact (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_sqrt.mpr (by norm_num))).trans
    (le_mul_of_one_le_left (by positivity) (Real.one_le_exp
      (mul_nonneg (p.radius _ p.ha).1 (abs_nonneg _))))

def graph (z : Correction.Space F p) :=
  ComparisonTerminal.field mixed (row z p.a)

theorem compact (r : Ready ha h₁ hf Z C A c₀ p.L l n₆)
    (w : Slab p.a p.T p.Q CΛ l lam B) (hc : Control ha h₁ F m p.Q)
    (hq : p.Q = scaleQ p.L) (hμ : p.μ = (p.L^40)⁻¹)
    (he : F.ε ≤ 1/10) (hm : 1 ≤ m) (hs : Selected ha h₁ hf w z) :
    ComparisonTerminal.Trace F m
      ((7/2)^m * ((p.Q ^ power α CΛ m * p.ω) * (p.L^5 * ‖z‖))) (graph z) := by
  let D := p.Q ^ power α CΛ m * p.ω
  have hd : 0 ≤ D := mul_nonneg (pow_nonneg (zero_le_one.trans p.w.large) _) p.w.omega.le
  have hh := Correction.energy_mass z
  have hI : Integrable (budget z) mixed := hh.summable
  have hp (k : ℝ) : 0 ≤ D * budget z k := mul_nonneg hd (budget_pos z k)
  have hb : (∫ k, D * budget z k ∂mixed) ≤ D * (p.L^5 * ‖z‖) := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hh.price hd
  refine (ComparisonTerminal.compact he hm (row_integrable z p.a).1
    (show 1 ≤ (7/2:ℝ) by norm_num) (hI.const_mul D) (Eventually.of_forall hp) ?_).transfer
    (fun _ _ => rfl) (mul_le_mul_of_nonneg_left hb (by positivity))
  filter_upwards [hs] with k hk
  by_cases h : k = 0
  · subst k
    refine ⟨0,?_,by rw [norm_zero]; exact hp _,fun _ => rfl⟩
    rw [map_zero,LateSynthesis.row_zero]
  obtain ⟨N,y,hf'⟩ := hk h
  obtain ⟨v,hv,hb',ho⟩ := lift_signed r w hc hq hμ hm h hf'
  refine ⟨front F m v,lift_front hm hv,?_,fun ht => by rw [ho ht,map_zero]⟩
  rw [LinearIsometryEquiv.norm_map]
  exact hb'.trans ((mul_le_mul_of_nonneg_left
    (energy_bound z (by linarith [w.start,w.time]) k)
    (pow_nonneg (zero_le_one.trans p.w.large) _)).trans_eq (mul_assoc _ _ _).symm)

open LateSelection (Scale Problem)
open StripTimes (q nextScale)
open LevelComparison (errorWeight)

variable {S : Problem F p}

theorem cost (d : Scale S Z C A b c₀) (he : p.L = nextScale l)
    (hQ : 4 ≤ p.Q) (hl : p.L ≤ p.Q) (hz : ‖z‖ ≤ LateContraction.ball p.Q) (C₆ : ℝ) :
    (7/2)^m * ((p.Q ^ power S.α S.Λ m * p.ω) * (p.L^5 * ‖z‖)) ≤
      q l ^ exponent S.α S.Λ C₆ m p.n₆ * errorWeight c₀ C₆ l := by
  have hq : 0 < p.Q := zero_lt_one.trans_le p.w.large
  have hp : 0 < p.L := zero_lt_one.trans_le p.hL
  have hω := p.w.omega
  have hb : ‖z‖ ≤ 1 :=
    hz.trans (Real.rpow_le_one_of_one_le_of_nonpos p.w.large (by norm_num))
  have hw : p.L^5 * ‖z‖ ≤ p.Q^5 :=
    (mul_le_of_le_one_right (by positivity) hb).trans (pow_le_pow_left₀ hp.le hl _)
  have hₘ := pow_le_pow_left₀ (by norm_num : 0 ≤ (7/2:ℝ)) (show (7/2:ℝ) ≤ p.Q by linarith) m
  refine (mul_le_mul hₘ (mul_le_mul_of_nonneg_left hw (by positivity))
    (by positivity) (by positivity)).trans_eq ?_
  have heq : p.Q = q l := by rw [d.q,he]; rfl
  rw [errorWeight,← mul_assoc (q l ^ exponent S.α S.Λ C₆ m p.n₆),
    ← Real.rpow_add (StripTimes.q_pos l),exponent,sub_add_cancel,Real.rpow_natCast,
    ← heq,← he,omega d,pow_add,pow_add,pow_add]
  ring

/-- Applied to the fixed point itself. Regularity and the representative
identity are required for its actual forcing, with both signs retained. -/
theorem correction (d : Scale S Z C A b c₀) (he : p.L = nextScale l)
    (hQ : 4 ≤ p.Q) (hl : p.L ≤ p.Q) (hε : F.ε ≤ 1/10)
    (hm : 1 ≤ m) (hc : Control S.ha S.h1 F m p.Q) {N : LateSelection.Source F}
    (hr : Correction.Regular p N) (hz : ‖z‖ ≤ LateContraction.ball p.Q)
    (hu : Correction.rep z =ᵐ[mixed] S.result N) (C₆ : ℝ) :
    ComparisonTerminal.Trace F m
      (q l ^ exponent S.α S.Λ C₆ m p.n₆ * errorWeight c₀ C₆ l) (graph z) := by
  have hs : Selected S.ha S.h1 S.hc.thin S.sl z := by
    filter_upwards [Correction.resolves_rep S hr hu] with k hk
    exact fun h => ⟨N k,0,hk h⟩
  exact (compact d.ready S.sl hc d.q d.mu hε hm hs).transfer
    (fun _ _ => rfl) (cost d he hQ hl hz C₆)

end Gsqg.Plane.RealStrip.ComparisonLift

module

public import Gsqg.StripInitial
public import Gsqg.FirstTrace
public import Gsqg.LateSelection
public import Gsqg.ComparisonTerminal

@[expose] public section

/-!
# The initial correction in Proposition 5.9

Lift only the energy trace at the joining time. The source of the first
order graph is never differentiated. The terminal direction in the
higher-order space has exactly the same energy datum, so the projected
energy equation gives the lifted trace on each nonzero branch.
-/

noncomputable section
namespace Gsqg.ComparisonLift

open Set Filter MeasureTheory
open Weighted (Front both)
open CriticalBand (Thin)
open GraphContinuity (selector Space Coeff)
open GraphEnergy (iota)
open GraphEndpoint (Control factor freeze)
open EvolutionPhysical (Slab)
open EvolutionSelected (degree cutoff)
open EvolutionFrozen (scaleQ)
open StripLinearLow (datum endpoint Ready)
open VerticalJet (Jet)
open scoped GraphFront Topology

set_option maxRecDepth 10000

variable {F : Front} {α a b s T Q k μ l CΛ Z C A c₀ L : ℝ} {m n₆ : ℕ}
  {ha : 0 < α} {h₁ : α < 1} {hf : Thin α F}
  {N : ℝ → Space F 1} {x : Space F 1}

section Selector
variable {δ M : ℝ} {c : Coeff δ M a b} {D : Exceptional.Parameters} {d : ℕ}

theorem selector_trace (h : EvolutionGrowth.Regime α Q a b d c.κ c.B)
    (hc : Control ha h₁ F m Q) (hm : 1 ≤ m) (hs : s ∈ Icc a b)
    (ht : GraphEndpoint.Tests F ha h₁ c hs D k l)
    (hfirst : Control ha h₁ F 1 Q)
    (hx : GraphEndpoint.Data F (freeze ha h₁ c hs)
      (freeze ha h₁ c (right_mem_Icc.mpr (hs.1.trans hs.2))) l (iota F 1 x) (D.branch k))
    (hN : IntervalIntegrable N volume a b) :
    let z := selector ha h₁ c hN hs x D k a
    ∃ v : Space F m, iota F m v = iota F 1 z ∧ ‖v‖ ≤ factor Q d m * ‖iota F 1 z‖ := by
  obtain ⟨y,hy,_,hb⟩ := GraphEndpoint.endpoint hc hs ht
  obtain ⟨w,_,hu,_⟩ := GraphEndpoint.endpoint hfirst hs ht
  have hi : iota F 1 x = iota F m y := by
    have he : x = GraphFront.lower F hm y := (hu x hx).trans (hu _ (by
      rw [JetCompact.iota_lower]
      exact hy)).symm
    rw [he,JetCompact.iota_lower]
  have hz := GraphEndpoint.selector_energy h ha h₁ hs hN x D k
  rw [hi] at hz
  cases he : D.branch k <;> rw [he] at hz hb
  · have he₀ : iota F 1 (selector ha h₁ c hN hs x D k a) = 0 := hz.2.1
    exact ⟨0,by rw [he₀,map_zero],by rw [he₀,norm_zero,norm_zero,mul_zero]⟩
  · exact GraphEndpoint.projected_initial h hc
      (right_mem_Icc.mpr (hs.1.trans hs.2)) hb.1 hb.2 hz
  exact GraphEndpoint.projected_initial h hc hs hb.1 hb.2 hz

end Selector

variable {lam B : ℝ → ℝ}

def power (α CΛ : ℝ) (m : ℕ) :=
  (EvolutionGrowth.exponent (degree α CΛ) + 3) * (12*(m+1))

theorem lift_positive (r : Ready ha h₁ hf Z C A c₀ L l n₆)
    (w : Slab a T (scaleQ L) CΛ l lam B) (hc : Control ha h₁ F m (scaleQ L))
    (hm : 1 ≤ m) (hk : 0 < k) (hx : datum ha h₁ hf w hk ((L^40)⁻¹) x)
    (hN : IntervalIntegrable N volume a 0) :
    let z := selector ha h₁ (w.coeff hk) hN w.join x (endpoint ha h₁ hf w hk ((L^40)⁻¹)) k a
    ∃ v : Space F m, iota F m v = iota F 1 z ∧
      ‖v‖ ≤ scaleQ L ^ power α CΛ m * ‖iota F 1 z‖ ∧ (7/2 < k → v = 0) := by
  dsimp only
  by_cases ho : k < scaleQ L ^ (-cutoff α CΛ) ∨ 7/2 < k
  · rw [StripInitial.outside ha h₁ hf w hk ho hN]
    exact ⟨0,by simp⟩
  obtain ⟨hlo,hhi⟩ := not_or.mp ho
  let p := w.coeff hk
  have hreg : EvolutionGrowth.Regime α (scaleQ L) a 0 (degree α CΛ) p.κ p.B :=
    EvolutionGrowth.Regime.of_Lambda1 (CΛ := CΛ) (C₁ := cutoff α CΛ)
      (lam := lam) (B := B) w.start_neg r.growth w.frequency r.inverse w.final.symm.le
      (le_of_not_gt hlo) (le_of_not_gt hhi) w.nonnegative w.lip.choose_spec
      w.lipB.choose_spec w.anti w.antiB w.derivative
  have hκ : l*k = p.κ 0 := by change l*k = lam 0*k; rw [w.final]
  have ht := GraphEndpoint.physical_tests (c := p) (k := k) (le := lam (-T))
    hf ha h₁ w.join (scaleQ L ^ (-cutoff α CΛ))
    (inv_nonneg.mpr (pow_nonneg r.scale.le 40)) w.frequency.le hκ rfl
  obtain ⟨v,hv,hb⟩ := selector_trace hreg hc hm w.join ht r.control hx hN
  exact ⟨v,hv,hb,fun hk => (hhi hk).elim⟩

/-- The two signs are related by conjugation of the whole jet, after
the graph and scalar sources have been recombined. -/
theorem lift_signed (r : Ready ha h₁ hf Z C A c₀ L l n₆)
    (w : Slab a T Q CΛ l lam B) (hc : Control ha h₁ F m Q)
    (hq : Q = scaleQ L) (hμ : μ = (L^40)⁻¹)
    (hm : 1 ≤ m) {k : ℝ} (hk : k ≠ 0)
    {y : ℝ → ℂ} {f : ℝ → Space F 1}
    (hs : LateContraction.Resolves ha h₁ hf w hk μ N y f) :
    ∃ v : Space F m, iota F m v = iota F 1 (f a) ∧
      ‖v‖ ≤ Q ^ power α CΛ m * ‖iota F 1 (f a)‖ ∧ (7/2 < |k| → v = 0) := by
  subst Q μ
  obtain ⟨u,hu,hh⟩ := hs
  split at hh
  · obtain ⟨g,hg⟩ := hh
    rw [hg (left_mem_Icc.mpr w.start_neg.le)]
    exact lift_positive r w hc hm (abs_pos.mpr hk) hu g
  obtain ⟨g,hg⟩ := hh
  obtain ⟨v,hv,hb,ho⟩ := lift_positive r w hc hm (abs_pos.mpr hk) hu g
  rw [hg (left_mem_Icc.mpr w.start_neg.le),StripLinearHigh.reflect]
  refine ⟨GraphNegative.jet (both F) m v,?_,?_,?_⟩
  · rw [GraphNegative.iota_jet,hv,GraphNegative.iota_jet]
    rfl
  · rw [GraphNegative.jet_norm,GraphNegative.iota_jet,GraphNegative.pair_norm]
    exact hb
  intro hm'
  exact norm_eq_zero.mp ((GraphNegative.jet_norm _ _ _).trans (norm_eq_zero.mpr (ho hm')))

open SlowProjection (front lower)

theorem reindex_lower {E U : Set ℝ} [CompactSpace E] [CompactSpace U]
    (h : E = U) (hm : 1 ≤ m) (v : Jet E m) :
    lower hm (SlowProjection.reindex h m v) = SlowProjection.reindex h 1 (lower hm v) := by
  subst U
  rfl

theorem lift_front (hm : 1 ≤ m) {v : Space F m} (hv : iota F m v = iota F 1 x) :
    lower hm (front F m v) = front F 1 x := by
  have he : lower hm v = x := FirstTrace.compatible hm hv.symm
  rw [front,front,reindex_lower,he]

open LateSpace (Params raw)
open LateSynthesis (row row_integrable)
open Mixed (mixed)

variable {p : Params} {z : LateSpace.Space F p}

def Selected (ha : 0 < α) (h₁ : α < 1) (hf : Thin α F)
    (w : Slab p.a p.T p.Q CΛ l lam B) (z : LateSpace.Space F p) : Prop :=
  ∀ᵐ k ∂mixed, ∀ hk : k ≠ 0, ∃ N y,
    LateContraction.Resolves ha h₁ hf w hk p.μ N y (raw z k)

open SourceCutoff (massCost)
open LateContraction (energy)

def budget (z : LateSpace.Space F p) : ℝ → ℝ :=
  massCost (energy p.Q p.a p.T p.h p.r₀ p.ω p.ρ (raw z))

theorem budget_pos (z : LateSpace.Space F p) (k : ℝ) : 0 ≤ budget z k :=
  mul_nonneg (by positivity) (LateContraction.energy_nonneg z k)

/-- On the first time window use only the energy component. At this
time the weight is exactly ω, independently of the frequency. -/
theorem energy_bound (z : LateSpace.Space F p) (h : p.a < -p.T) (k : ℝ) :
    ‖iota F 1 (raw z k p.a)‖ ≤ p.ω * budget z k := by
  have he := LateContraction.energy_point z k (left_mem_Icc.mpr p.ha.2)
  rw [StripLinearLow.weight,ite_eq_left h,GraphEnergy.iota_norm] at he
  refine le_trans ?_ (he.trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (LateContraction.energy_nonneg z k)
      (show 1 ≤ 1 + |k| by simp)) p.w.omega.le))
  exact (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_sqrt.mpr (by norm_num))).trans
    (le_mul_of_one_le_left (by positivity) (Real.one_le_exp
      (mul_nonneg (p.radius _ p.ha).1 (abs_nonneg _))))

def graph (z : LateSpace.Space F p) :=
  ComparisonTerminal.field mixed (row z p.a)

theorem compact (r : Ready ha h₁ hf Z C A c₀ p.L l n₆)
    (w : Slab p.a p.T p.Q CΛ l lam B) (hc : Control ha h₁ F m p.Q)
    (hq : p.Q = scaleQ p.L) (hμ : p.μ = (p.L^40)⁻¹)
    (he : F.ε ≤ 1/10) (hm : 1 ≤ m) (hs : Selected ha h₁ hf w z) :
    ComparisonTerminal.Trace F m
      ((7/2)^m * ((p.Q ^ power α CΛ m * p.ω) * (p.L^5 * ‖z‖))) (graph z) := by
  let D := p.Q ^ power α CΛ m * p.ω
  have hd : 0 ≤ D := mul_nonneg (pow_nonneg (zero_le_one.trans p.w.large) _) p.w.omega.le
  have hh := LateContraction.energy_mass z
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

def exponent (α CΛ C₆ : ℝ) (m n₆ : ℕ) : ℝ := ((m + power α CΛ m + 5 + n₆ : ℕ) : ℝ) - C₆

variable {S : Problem F p} {C₆ : ℝ}

theorem omega (d : Scale S Z C A b c₀) :
    p.ω = p.Q ^ p.n₆ * ((p.L ^ 78)⁻¹ * Real.exp (-c₀*p.L)) := by
  have hp : 0 < p.h := d.stretch.symm ▸ mul_pos (d.low.trans_le d.lower) p.w.pos
  rw [d.endpoint,EvolutionFrozen.radius,d.initial,d.duration,
    show p.h * -(c₀*p.L/p.h) = -c₀*p.L by field_simp]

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
    (hr : LateSelection.Regular p N) (hz : ‖z‖ ≤ LateContraction.ball p.Q)
    (hu : LateSpace.rep z =ᵐ[mixed] S.result N) (C₆ : ℝ) :
    ComparisonTerminal.Trace F m
      (q l ^ exponent S.α S.Λ C₆ m p.n₆ * errorWeight c₀ C₆ l) (graph z) := by
  have hs : Selected S.ha S.h1 S.hc.thin S.sl z := by
    filter_upwards [S.resolves_rep hr hu] with k hk
    exact fun h => ⟨N k,0,hk h⟩
  exact (compact d.ready S.sl hc d.q d.mu hε hm hs).transfer
    (fun _ _ => rfl) (cost d he hQ hl hz C₆)

end Gsqg.ComparisonLift

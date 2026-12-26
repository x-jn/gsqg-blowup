module

public import Gsqg.StripSourceTransfer
public import Gsqg.Plane.RealStrip.LateSynthesis
public import Gsqg.Plane.RealStrip.SourceQuadraticWindows

@[expose] public section

/-!
# The exterior difference T₆ in the late contraction space

Lemma 5.8(ii). The factors involving powers of Q can be paid in one
estimate here, since the input to the averaged composition costs ε².
The wave and background enter before the projection to nonzero outputs.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Gsqg.GraphFront Gsqg.CompositionCauchy
namespace Gsqg.Plane.RealStrip.StripSourceTransfer

open Weighted (Front)
open VerticalJet (Jet coord coordCLM)
open Mixed (mixed)
open StarProduct (synth synth_map)
open Wiener (joint star)
open ModeLeibniz (profile)
open LateSpace (Params)
open Correction (Space)
open LateContraction (ball)
open StripLinearLow (weight tiny)
open StripTimes (q epsilon nextScale)
open StripSourceSix (Input LateData)
open StripSourceAverage
open Gsqg.SourceCutoffPrice (Matching Priced)
open Gsqg.Plane.RealStrip.SourceQuadraticWindows (width cap input input_nonneg input_bound Physical)
open StripSourceResidual (charge Solution)
open scoped Real

set_option maxRecDepth 4096
set_option maxHeartbeats 900000

variable {F : Front} {p : Params} {l α c₀ c₁ m C f Λ lo hi : ℝ}
    {n₆ n₇ : ℕ} {lam shear : ℝ → ℝ}

export Gsqg.StripSourceTransfer (Coeff Span faces re scale shift RealValued height
  height_mem one_time Data radius room_left room_right priced align initial room₀)

section Directions

def row (z : Space F p) (s k : ℝ) := re F.ε (LateSynthesis.row z s k)

theorem row_int (z : Space F p) (s : ℝ) : Integrable (row z s) mixed :=
  (re F.ε).toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp
    (LateSynthesis.row_integrable z s)

theorem row_value (z : Space F p) (s x : ℝ) (y : profile F.ε) :
    value (row z s) x y = GraphIncrement.profile
      (synth mixed (LateSynthesis.row z s) x) y := by
  let L := (re F.ε).toContinuousLinearEquiv.toContinuousLinearMap
  change coord _ 1 0 (synth mixed (fun k => L (LateSynthesis.row z s k)) x) y = _
  rw [synth_map L (LateSynthesis.row_integrable z s)]
  have h := congrFun (SlowProjection.reindex_rep (faces F.ε)
    (synth mixed (LateSynthesis.row z s) x) 0) y
  rw [Compactness.rep_of_mem _ y.property] at h
  exact h

theorem row_real (z : Space F p) (s x : ℝ) (y : profile F.ε) :
    value (row z s) x y = ((value (row z s) x y).re : ℂ) := by
  rw [row_value]
  have hy : (y:ℝ) ∈ VerticalJet.domain F.ε := by rw [faces]; exact y.property
  exact Complex.ext rfl (LateSynthesis.real_graph z s x y hy)

theorem row_cont (z : Space F p) (h : LateSynthesis.radiusOK p f) (x : ℝ)
    (y : profile F.ε) : Continuous (fun s => value (row z s) x y) := by
  let L := (re F.ε).toContinuousLinearEquiv.toContinuousLinearMap
  have h₁ := (LateSynthesis.synthesis_continuous z h 0).comp
    (continuous_id.prodMk (continuous_const (y := x)))
  have he (s : ℝ) : value (row z s) x y =
      coordCLM _ 1 0 y (L (LateSynthesis.synthesis z 0 s x)) := by
    unfold value
    rw [LateSynthesis.synthesis_zero,← synth_map L (LateSynthesis.row_integrable z s)]
    rfl
  simp_rw [he]
  exact (coordCLM _ 1 0 y).continuous.comp (L.continuous.comp h₁)

def direction (z : Space F p) (k : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (SourceCutoff.massCost (input z) k)

theorem direction_mass (z : Space F p) :
    AEMeasurable (direction z) mixed ∧ total (direction z) ≤ ENNReal.ofReal ‖z‖ := by
  have h : SourceCutoff.Mass (input z) ‖z‖ := Correction.jet_mass z
  refine ⟨h.summable.1.aemeasurable.ennreal_ofReal,?_⟩
  have hn : ∀ᵐ k ∂mixed, 0 ≤ SourceCutoff.massCost (input z) k := ae_of_all _ fun k =>
    mul_nonneg (by positivity) (h.pos k)
  unfold total direction
  rw [← ofReal_integral_eq_lintegral_ofReal h.summable hn]
  exact ENNReal.ofReal_le_ofReal h.price

theorem row_bound (z : Space F p) (s : Span p) (k : ℝ) :
    joint 1 (p.ρ s) 1 k * ‖row z s k‖ₑ ≤ ENNReal.ofReal (width p s) * direction z k := by
  have hw := SourceQuadraticWindows.width_pos p s
  rw [Input.joint_eq,← ofReal_norm,← ENNReal.ofReal_mul (by
    unfold TimeWeight.horizontal; positivity),direction,← ENNReal.ofReal_mul hw.le]
  apply ENNReal.ofReal_le_ofReal
  rw [TimeWeight.horizontal,SourceCutoff.massCost,row,LinearIsometryEquiv.norm_map,
    LateSynthesis.row,LinearIsometryEquiv.norm_map,mul_comm (Real.exp _),
    mul_assoc,mul_left_comm (width _ _)]
  exact mul_le_mul_of_nonneg_left (input_bound z k s) (by positivity)

def control (hi : ℝ) (z : Space F p) := bump (ENNReal.ofReal (cap hi p.L)) (direction z)

theorem row_control (z : Space F p) (hy : SourceQuadraticWindows.Valid p Λ)
    (w : Physical p c₀ f Λ n₆ n₇ lam shear) (hf : f ≤ hi) (s : Span p) :
    Bound (p.ρ s) (row z s) (control hi z) := by
  have hb : width p s ≤ cap hi p.L := by
    refine le_trans ?_ (hy.bounded w.slab hf s)
    apply le_mul_of_one_le_right (SourceQuadraticWindows.width_pos _ _).le
    exact le_add_of_nonneg_right (SourceQuadraticWindows.positive w.slab s).le
  exact ae_of_all _ fun k => (row_bound z s k).trans (mul_le_mul_left
    (ENNReal.ofReal_le_ofReal hb) _)

def change (l : ℝ) (z : Space F p) := bump (ENNReal.ofReal (scale l p.n₇)) (direction z)

theorem change_total (l : ℝ) (z : Space F p) :
    total (change l z) ≤ ENNReal.ofReal (scale l p.n₇ * ‖z‖) := by
  have hq := StripTimes.q_pos l
  rw [change,bump_total ENNReal.ofReal_ne_top,ENNReal.ofReal_mul
    (by unfold scale; positivity : 0 ≤ scale l p.n₇)]
  exact mul_le_mul_right (direction_mass z).2 _

theorem direction_scaled (m : Matching p l f) (u v : Space F p) (s : Span p) :
    Scaled (p.ρ s) norm (row u s - row v s)
      (ENNReal.ofReal (weight p.T p.h p.r₀ p.ω s)) (change l (u-v)) := by
  have h : width p s ≤ weight p.T p.h p.r₀ p.ω s * scale l p.n₇ := by
    rw [width,m.Q,mul_comm,scale]
    exact max_le (m.prices.price zero_le_one _) (m.prices.price le_rfl _)
  filter_upwards [Correction.raw_sub u v] with k hk
  have he : (row u s - row v s) k = row (u-v) s k := by
    simp only [Pi.sub_apply,row,LateSynthesis.row,hk,map_sub]
  rw [sizeAt,ofReal_norm,he,change,bump,← mul_assoc,← ENNReal.ofReal_mul
    (p.w.omega.le.trans (p.w.low _))]
  exact (row_bound (u-v) s k).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal h) _)

theorem control_room {G : Majorant} (hG : total G ≤ 1/64) (u v : Space F p)
    (hu : cap hi p.L * (‖u‖ + ‖v‖) ≤ 1/64) :
    total (G + control hi u + control hi v) ≤ 1/32 := by
  have hc : 0 ≤ cap hi p.L := le_trans (by norm_num) (SourceQuadraticWindows.cap_large _ p.hL)
  have ha (z : Space F p) : AEMeasurable (control hi z) mixed :=
    aemeasurable_const.fun_mul (direction_mass z).1
  simp only [total,Pi.add_apply]
  rw [lintegral_add_right' _ (ha v), lintegral_add_right' _ (ha u), add_assoc]
  change total G + (total (control hi u) + total (control hi v)) ≤ _
  rw [control,control,bump_total ENNReal.ofReal_ne_top,bump_total ENNReal.ofReal_ne_top,
    ← mul_add]
  refine (add_le_add hG (mul_le_mul_right
    (add_le_add (direction_mass u).2 (direction_mass v).2) _)).trans ?_
  rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),← ENNReal.ofReal_mul hc]
  refine (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hu)).trans ?_
  rw [ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_one]
  norm_num
  rw [← two_mul]
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_mul,ENNReal.toReal_div]

end Directions

theorem real_row (z : Space F p) (s : ℝ) : RealValued (F := F) (row z s) := row_real z s

section Budget

theorem price (hα : 0 < α) (hlo : 0 < lo) (n : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ {p : Params}, p.n₇ = n →
    ∀ {U : Majorant}, total U ≤ ENNReal.ofReal (16*((1+lo⁻¹)*epsilon l^2)) →
    ∀ (z : Space F p),
    total (star mixed (change l z) U) < ⊤ ∧
      SourceCutoff.Mass (charge l (star mixed (change l z) U)) (epsilon l * ‖z‖) := by
  filter_upwards [SourceCutoff.absorb hα (C := 128*(1+lo⁻¹)) (by positivity)
    (SourceCutoff.power n) 0] with l h
  intro p hn U hU z
  have hq := StripTimes.q_pos l
  have hd := SourceCutoff.length_pos α 0 l
  have hs : 0 < scale l p.n₇ := by unfold scale; positivity
  have ht := SourceCutoff.tiny_pos l
  have hb := (star_total (change l z) U).trans (mul_le_mul' (change_total l z) hU)
  rw [← ENNReal.ofReal_mul (by positivity)] at hb
  refine ⟨hb.trans_lt ENNReal.ofReal_lt_top,
    StripSourceResidual.charge_mass (by positivity)
      (Wiener.measurable_star ..).aemeasurable hb ?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ ht,scale,hn]
  have hy : 128*(1+lo⁻¹)*epsilon l^2*q l ^ SourceCutoff.power n ≤ epsilon l*tiny (nextScale l) :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (Real.rpow_nonneg hd.le (-α))) (by positivity)) (by positivity)) h
  exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_right hy
    (norm_nonneg z)).trans_eq (by ring))

end Budget

section Inputs

variable {T : Type*} {D : Input T} {τ : Span p → T} {Z : Span p → Coeff F} {G : Majorant}

def displaced (D : Input T) (τ : Span p → T) (Z : Span p → Coeff F)
    (z : Space F p) (s : Span p) (x : ℝ) (y : profile F.ε) :=
  D.physical (τ s) x (height (F := F) (Z s) (row z s) x y)

def difference (D : Input T) (τ : Span p → T) (Z : Span p → Coeff F)
    (u v : Space F p) (s : Span p) (x : ℝ) (y : profile F.ε) :=
  displaced D τ Z u s x y - displaced D τ Z v s x y

theorem displaced_measurable (d : Data D τ F Z G) (z : Space F p)
    (hr : LateSynthesis.radiusOK p f) (hz : ∀ s : Span p, Bound (p.ρ s) (row z s) (control hi z))
    (hg : total (G + control hi z) ≤ 1/32)
    (x : ℝ) (y : profile F.ε) : Measurable (fun s => displaced D τ Z z s x y) := by
  let X (s : Span p) := x / D.a (τ s)
  let Y (s : Span p) := height (F := F) (Z s) (row z s) x y
  have hx : Continuous X := continuous_const.div d.dilation (fun s => (D.dil_pos _).ne')
  have hy : Continuous Y := continuous_const.add ((d.continuous x y).add
    ((row_cont z hr x y).re.comp continuous_subtypeVal))
  have hy' (s : Span p) : |Y s| ∈ Icc (1/2 : ℝ) (3/2) :=
    height_mem d.small (p.radius s ⟨p.ha.1.trans s.property.1,s.property.2⟩).1
      (d.graph s).1 (row_int z s) (d.graph s).2 (hz s) hg x y
  have hc : Continuous (fun s => ExteriorJets.potential D.α (D.rough (τ s)) (X s,Y s)) :=
    ExteriorJets.continuous_partials D.positive D.subcritical hx hy d.rough
      (fun s => D.mass (τ s)) d.slab hy' 0 0
  have hm := StripSourceResidual.smooth_time D (τ := τ) d.dilation.measurable
    d.reciprocal d.polynomial hy.measurable.complex_ofReal x
  simp only [displaced,Input.physical,smul_add]
  exact hm.add (d.reciprocal.smul (Complex.continuous_ofReal.comp hc).measurable)

def cost (D : Input T) (G : Majorant) (hi l : ℝ) (u v : Space F p) :=
  star mixed (change l (u-v)) (common D G (control hi u) (control hi v))

theorem direction_solution (m : Matching p l D.f) (w : Physical p c₀ D.f Λ n₆ n₇ lam shear)
    (hy : SourceQuadraticWindows.Valid p Λ) (hf : D.f ≤ hi) (d : Data D τ F Z G)
    (u v : Space F p) (hg : total (G + control hi u + control hi v) ≤ 1/32)
    (ht : total (cost D G hi l u v) < ⊤) :
    ∃ U, Solution F l p.μ p.T p.h p.r₀ p.ω p.a p.n₇ lam p.ρ
      (cost D G hi l u v) (difference D τ Z u v) U := by
  obtain ⟨hρ,hr,hρ'⟩ := radius m D.lower w.slab.join.1
  have hu := row_control u hy w hf
  have hv := row_control v hy w hf
  refine StripSourceResidual.select m.prices w.slab.join.1
    (fun s hs => (SourceQuadraticWindows.positive w.slab ⟨s,hs⟩).le)
    hr (Wiener.measurable_star ..).aemeasurable ht ?_ ?_
  · intro x y
    exact (displaced_measurable d u hρ hu (room_left hg) x y).sub
      (displaced_measurable d v hρ hv (room_right hg) x y)
  · intro s
    exact one_time D (τ s) d.small (hρ' s).1 (hρ' s).2
      (d.graph s).1 (row_int u s) (row_int v s)
      (d.graph s).2 (hu s) (hv s) hg (d.real s) (real_row u s) (real_row v s)
      (d.slab s) (direction_scaled m u v s)

end Inputs

section Actual

/-- T₆ for the speed and smooth and rough physical data, with no
frequency hypothesis on either correction except its ball membership.
The cost, raw linear data, source jets, the identity in physical space
and the common measurable representative use exactly the same output. -/
theorem T₆ (hα : 0 < α) (ha : α < 1) (hC : 0 < C) (hm : 0 ≤ m)
    (hlo : 0 < lo) (hc₁ : 0 < c₁) (hc : 0 < c₀)
    (F : Front) (hi Λ : ℝ) (n₆ n₇ : ℕ) :
    ∀ᶠ l : ℝ in atTop,
    ∃ hΞ : 2 * ExteriorSmooth.bandwidth C (StripSourceSix.count m l)
        (StripSourceSix.width α l) ≤ 1,
    ∀ (D : LateData α C c₁ lo m l) {p : Params} {lam shear : ℝ → ℝ}
      (τ : Span p → Icc D.t₀ D.T) (Z : Span p → Coeff F) (G : Majorant),
    D.f ≤ hi → Matching p l D.f → Physical p c₀ D.f Λ n₆ n₇ lam shear →
    let d := D.input hα ha hC hm hlo hΞ
    Data d τ F Z G →
    ∀ u v : Space F p, ‖u‖ ≤ ball p.Q → ‖v‖ ≤ ball p.Q →
    let g := cost d G hi l u v
    SourceCutoff.Mass (charge l g) (epsilon l * ‖u-v‖) ∧
    ∃ U, Solution F l p.μ p.T p.h p.r₀ p.ω p.a p.n₇ lam p.ρ g (difference d τ Z u v) U ∧
      Priced p lam (StripSourceResidual.output F p.ρ (weight p.T p.h p.r₀ p.ω) g U) 0
        (epsilon l * ‖u-v‖) := by
  have hL : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num : (0:ℝ)<5/4)
  filter_upwards [late_costs hα ha hC hm hlo hc₁ 0,
    hL.eventually (SourceQuadraticWindows.valid hc n₆ n₇ Λ),
    SourceQuadraticWindows.budget hi (K := 0) le_rfl,
    price (F := F) hα hlo n₇] with l hx hy hroom hprice
  obtain ⟨hΞ,hx⟩ := hx
  refine ⟨hΞ,?_⟩
  intro D p lam shear τ Z G hf hp w d hD u v hu hv g
  have hcap : cap hi p.L * (‖u‖+‖v‖) ≤ 1/64 := by
    rw [hp.L]
    apply (hroom (a := ‖u‖ + ‖v‖) (by positivity) ?_).small
    rw [two_mul,← hp.Q]
    exact add_le_add hu hv
  have hs := control_room hD.room u v hcap
  have hcost := (hx D G (control hi u) (control hi v) hs).1
  obtain ⟨ht,hg⟩ := hprice w.seven hcost (u-v)
  obtain ⟨U,hU⟩ := direction_solution hp w (hy hp.L w) hf hD u v hs ht
  exact ⟨hg,U,hU,priced hp hg hU⟩

open StripSourceResidual (start back waveCap atoms travel)
variable {A Cb : ℝ} {D : LateData α C c₁ lo m l}
    {B : Icc (start D) 0 → Coeff F} {x : ℝ → ℤ → SourceTail.J F 1}
    {G : Majorant} {g : ℤ → ℝ}

/-- Specialization to the very same clock, background, travelling modes
and tail used for r₆ and r₇, with no new assumptions on these functions. -/
theorem actual (hα : 0 < α) (ha : α < 1) (hC : 0 < C) (hm : 0 ≤ m)
    (hlo : 0 < lo) (hc₁ : 0 < c₁) (hc : 0 < c₀) (hB : 0 ≤ Cb)
    (F : Front) (hi Λ A : ℝ) (n₆ n₇ : ℕ) :
    ∀ᶠ l : ℝ in atTop,
    ∃ hΞ : 2 * ExteriorSmooth.bandwidth C (StripSourceSix.count m l)
        (StripSourceSix.width α l) ≤ 1,
    ∀ (D : LateData α C c₁ lo m l) {p : Params} (hs : p.a = start D)
      {shear : ℝ → ℝ} {B : Icc (start D) 0 → Coeff F}
      {x : ℝ → ℤ → SourceTail.J F 1} {G : Majorant} {g : ℤ → ℝ},
    D.f ≤ hi → Matching p l D.f →
    Physical p c₀ D.f Λ n₆ n₇ (StripSourceResidual.dilation D) shear →
    StripSourceResidual.Data D F c₀ Cb A n₆ n₇ p.ρ B x G g →
    ∀ u v : Space F p, ‖u‖ ≤ ball p.Q → ‖v‖ ≤ ball p.Q →
    let d := D.input hα ha hC hm hlo hΞ
    let Z := initial D hs B x
    let lam := StripSourceResidual.dilation D
    let M := cost d (G + waveCap (2*StripWave.terminal (nextScale l)) g) hi l u v
    SourceCutoff.Mass (charge l M) (epsilon l * ‖u-v‖) ∧
    ∃ U, Solution F l p.μ p.T p.h p.r₀ p.ω p.a p.n₇ lam p.ρ M
      (difference d (back D ∘ align hs) Z u v) U ∧
      Priced p lam (StripSourceResidual.output F p.ρ (weight p.T p.h p.r₀ p.ω) M U) 0
        (epsilon l * ‖u-v‖) := by
  filter_upwards [T₆ hα ha hC hm hlo hc₁ hc F hi Λ n₆ n₇,
    room₀ A Cb,eventually_gt_atTop (0:ℝ)] with l hh hroom hl
  obtain ⟨hΞ,ht⟩ := hh
  refine ⟨hΞ,?_⟩
  intro D p hs shear B x G g hf hp w h u v hu hv
  exact ht D _ _ _ hf hp w (Gsqg.StripSourceTransfer.Data.of_residual hα ha hC hm hlo hΞ hB hl hs h hroom) u v hu hv

end Actual
end Gsqg.Plane.RealStrip.StripSourceTransfer

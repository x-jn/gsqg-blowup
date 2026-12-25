module

public import Gsqg.StripSourceResidual
public import Gsqg.LateSynthesis
public import Gsqg.SourceCutoffPrice
public import Gsqg.SourceQuadraticWindows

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
namespace Gsqg.StripSourceTransfer

open Weighted (Front)
open VerticalJet (Jet coord coordCLM)
open Mixed (mixed)
open StarProduct (synth synth_map)
open Wiener (joint star)
open ModeLeibniz (profile)
open LateSpace (Params Space raw)
open LateContraction (ball)
open StripLinearLow (weight tiny)
open StripTimes (q epsilon nextScale)
open StripSourceSix (Input LateData)
open StripSourceAverage
open SourceCutoffPrice (Matching Priced)
open SourceQuadraticWindows (width cap input input_nonneg input_bound Physical)
open StripSourceResidual (charge Solution)
open scoped Real

set_option maxRecDepth 4096
set_option maxHeartbeats 900000

variable {F : Front} {p : Params} {l α c₀ c₁ m C f Λ lo hi : ℝ}
    {n₆ n₇ : ℕ} {lam shear : ℝ → ℝ}

abbrev Coeff (F : Front) := StripSourceResidual.Space F.ε
abbrev Span (p : Params) := Icc p.a (0:ℝ)

section Directions

theorem faces (e : ℝ) : VerticalJet.domain e = profile e := union_comm _ _

def re (e : ℝ) := SlowProjection.reindex (faces e) 1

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
  have h : SourceCutoff.Mass (input z) ‖z‖ := LateContraction.jet_mass z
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

def scale (l : ℝ) (n : ℕ) := 2 * q l ^ SourceCutoff.power n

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
  filter_upwards [LateSpace.raw_sub u v] with k hk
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

section Segment

variable {T : Type*} (D : Input T) {G H J : Majorant} {Z B C : Coeff F} {ρ : ℝ}

/-- Pointwise physical displacement. -/
def shift (U : Coeff F) (x : ℝ) (y : profile F.ε) := (value U x y).re

def RealValued (U : Coeff F) : Prop :=
  ∀ x y, value U x y = ((shift (F := F) U x y) : ℂ)

theorem real_row (z : Space F p) (s : ℝ) : RealValued (F := F) (row z s) := row_real z s

theorem segment_small (hρ : 0 ≤ ρ) (hZ : Integrable Z mixed)
    (hB : Integrable B mixed) (hC : Integrable C mixed)
    (hz : Bound ρ Z G) (hb : Bound ρ B H) (hc : Bound ρ C J)
    (hg : total (G+H+J) ≤ 1/32)
    (x : ℝ) (y : profile F.ε) (θ : ℝ) (ht : θ ∈ Icc (0:ℝ) 1) :
    ‖value Z x y + value C x y + (θ:ℂ) * (value B x y - value C x y)‖ < 3/20 := by
  have hp := path_bound hz hb hc
  have hf := hg.trans_lt (show (1:ℝ≥0∞)/32 < ⊤ by finiteness)
  have h := (hp.graph (path_integrable hZ hB hC).1 hf).synth_bound hρ x
  have h' := point_norm (E := profile F.ε) ⟨θ,ht⟩ y (synth mixed (path Z B C) x)
  rw [path_synth hZ hB hC] at h' h
  have he : value Z x y + value C x y + (θ:ℂ) * (value B x y - value C x y) =
      point ⟨θ,ht⟩ y (segment (synth mixed Z x) (synth mixed B x) (synth mixed C x)) := by
    change _ = coordCLM _ 1 0 y (segment _ _ _ ⟨θ,ht⟩)
    rw [segment_apply,map_add,map_add,map_smul,map_smul]
    simp only [value,smul_eq_mul]
    ring
  rw [he]
  exact ((h'.trans h).trans (ENNReal.toReal_mono (by finiteness) (hp.mass.trans hg))).trans_lt
    (by norm_num [ENNReal.toReal_div])

def height (Z B : Coeff F) (x : ℝ) (y : profile F.ε) :=
  (y:ℝ) + (shift (F := F) Z x y + shift (F := F) B x y)

theorem height_mem (he : F.ε ≤ 1/10) (hρ : 0 ≤ ρ)
    (hZ : Integrable Z mixed) (hB : Integrable B mixed)
    (hz : Bound ρ Z G) (hb : Bound ρ B H) (hg : total (G+H) ≤ 1/32)
    (x : ℝ) (y : profile F.ε) :
    |height (F := F) Z B x y| ∈ Icc (1/2:ℝ) (3/2) := by
  apply StripSourceResidual.band (y := y) he
  have h := StripSourceResidual.small_shift hρ (hZ.add hB)
    (StripSourceResidual.sum_bound hz hb) hg x y
  rw [StripSourceResidual.value_add hZ hB] at h
  exact (Complex.abs_re_le_norm _).trans_lt h

theorem fundamental (t : T) (he : F.ε ≤ 1/10) (hρ : 0 ≤ ρ)
    (hZ : Integrable Z mixed) (hB : Integrable B mixed) (hC : Integrable C mixed)
    (hz : Bound ρ Z G) (hb : Bound ρ B H) (hc : Bound ρ C J)
    (hg : total (G+H+J) ≤ 1/32) (rz : RealValued (F := F) Z)
    (rb : RealValued (F := F) B) (rc : RealValued (F := F) C)
    (hs : ∀ᵐ p ∂volume, D.rough t p ≠ 0 → p ∈ ExteriorGaussian.slab)
    (x : ℝ) (y : profile F.ε) :
    (value B x y - value C x y) * segmentIntegral D t Z B C x y =
      D.physical t x (height (F := F) Z B x y) - D.physical t x (height (F := F) Z C x y) := by
  let v := shift (F := F) B x y - shift (F := F) C x y
  let b := height (F := F) Z C x y
  let L (θ : ℝ) := b + θ*v
  let f (θ : ℝ) := (D.field t).value mixed x ((y:ℂ) +
    (value Z x y + value C x y + (θ:ℂ)*(value B x y - value C x y)))
  have hL (θ : ℝ) : (L θ : ℂ) = (y:ℂ) +
      (value Z x y + value C x y + (θ:ℂ)*(value B x y - value C x y)) := by
    unfold L b v height
    push_cast
    rw [rz x y,rb x y,rc x y]
    ring
  have hv : (v:ℂ) = value B x y - value C x y := by
    rw [rb x y,rc x y]
    exact Complex.ofReal_sub ..
  have hf : IntegrableOn f (Icc (0:ℝ) 1) :=
    segment_integrable D t he hρ hZ hB hC hz hb hc hg x y
  have hd : ∀ θ ∈ uIcc (0:ℝ) 1, HasDerivAt (fun s => D.physical t x (L s))
      ((value B x y - value C x y)*f θ) θ := by
    rw [uIcc_of_le zero_le_one]
    intro θ hθ
    have hmem : (L θ:ℂ) ∈ ExteriorJets.discs := by
      apply CompositionCauchy.disc_inclusion he y.property
      rw [Metric.mem_closedBall,dist_eq_norm,hL,add_sub_cancel_left]
      exact (segment_small (F := F) hρ hZ hB hC hz hb hc hg x y θ hθ).le
    have hL' : HasDerivAt L v θ := by
      simpa only [one_mul,L] using ((hasDerivAt_id' θ).mul_const v).const_add b
    have h := (D.physical_derivative t x hmem hs).scomp θ hL'
    rw [Complex.real_smul,hv,hL] at h
    exact h
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr (hf.const_mul _))
  have h₁ : L 1 = height (F := F) Z B x y := by unfold L b height v; ring
  have h₀ : L 0 = b := by simp [L]
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,
    integral_const_mul,h₁,h₀] at h
  exact h

theorem one_time (t : T) (he : F.ε ≤ 1/10) (hρ : 0 ≤ ρ) (hr : ρ ≤ D.f / 16)
    (hZ : Integrable Z mixed) (hB : Integrable B mixed) (hC : Integrable C mixed)
    (hz : Bound ρ Z G) (hb : Bound ρ B H) (hc : Bound ρ C J)
    (hg : total (G+H+J) ≤ 1/32) (rz : RealValued (F := F) Z)
    (rb : RealValued (F := F) B) (rc : RealValued (F := F) C)
    (hs : ∀ᵐ p ∂volume, D.rough t p ≠ 0 → p ∈ ExteriorGaussian.slab)
    {K : Majorant} {w : ℝ} (hd : Scaled ρ norm (B-C) (ENNReal.ofReal w) K) :
    ∃ V : Coeff F, Integrable V mixed ∧
      Scaled ρ norm V (ENNReal.ofReal w) (star mixed K (common D G H J)) ∧
      ∀ x y, value V x y =
        D.physical t x (height (F := F) Z B x y) - D.physical t x (height (F := F) Z C x y) := by
  obtain ⟨A,hA,ha,hx⟩ := average_graph D t he hρ hr (path_integrable hZ hB hC)
    (path_bound hz hb hc) hg
  obtain ⟨V,hV,hy,hv⟩ := transfer hρ hA ha (hB.sub hC)
  refine ⟨V,hV,hv norm (norm_cont _) prod_one _ ENNReal.ofReal_ne_top _ hd,?_⟩
  intro x y
  rw [value,hy,VerticalJet.coordCLM_zero_prod,hx,integral_eq D t hZ hB hC,
    CompositionFirst.synthesis_sub hB hC,map_sub]
  exact fundamental D t he hρ hZ hB hC hz hb hc hg rz rb rc hs x y

end Segment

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

/-- Hypotheses available from the background construction and H3/H4.
The corrections are arbitrary elements of the actual late Banach space. -/
structure Data (D : Input T) (τ : Span p → T) (F : Front)
    (Z : Span p → Coeff F) (G : Majorant) : Prop where
  small : F.ε ≤ 1/10
  room : total G ≤ 1/64
  graph : ∀ s, Integrable (Z s) mixed ∧ Bound (p.ρ s) (Z s) G
  real : ∀ s, RealValued (F := F) (Z s)
  continuous : ∀ x y, Continuous (fun s => shift (F := F) (Z s) x y)
  dilation : Continuous (D.a ∘ τ)
  reciprocal : Measurable (D.b ∘ τ)
  polynomial : ∀ q ≤ D.N, Measurable (fun e : Span p × ℝ => D.smooth (τ e.1) q e.2)
  rough : Continuous (D.rough ∘ τ)
  slab : ∀ s, ∀ᵐ z ∂volume, D.rough (τ s) z ≠ 0 → z ∈ ExteriorGaussian.slab

def displaced (D : Input T) (τ : Span p → T) (Z : Span p → Coeff F)
    (z : Space F p) (s : Span p) (x : ℝ) (y : profile F.ε) :=
  D.physical (τ s) x (height (F := F) (Z s) (row z s) x y)

def difference (D : Input T) (τ : Span p → T) (Z : Span p → Coeff F)
    (u v : Space F p) (s : Span p) (x : ℝ) (y : profile F.ε) :=
  displaced D τ Z u s x y - displaced D τ Z v s x y

theorem radius (m : Matching p l f) (hf : 0 < f) (ht : p.a ≤ -p.T) :
    LateSynthesis.radiusOK p (f/16/2) ∧ Measurable p.ρ ∧
      ∀ s : Span p, p.ρ s ∈ Icc 0 (f/16) := by
  have hp : p.T ≤ (q l)^2 := by rw [← m.Q]; linarith [p.ha.1]
  have hb (s : ℝ) (hs : s ∈ p.I) : p.ρ s ∈ Icc (f/16/2) (f/16) := by
    rw [m.radius]
    apply StripLinearHigh.analytic_bounds (StripTimes.q_pos l) m.positive hp hf
    rw [← m.Q]
    exact hs
  refine ⟨⟨by positivity,fun s => (hb s s.property).1⟩,?_,?_⟩
  · rw [m.radius]
    unfold StripLinearHigh.analytic
    fun_prop
  · intro s
    have h := hb s ⟨p.ha.1.trans s.property.1,s.property.2⟩
    exact ⟨(by positivity : 0 ≤ f/16/2).trans h.1,h.2⟩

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

theorem room_left {g h b : Majorant} (hc : total (g+h+b) ≤ 1/32) :
    total (g+h) ≤ 1/32 := by
  refine le_trans (lintegral_mono ?_) hc
  intro k
  exact le_add_of_nonneg_right (show 0 ≤ b k from bot_le)

theorem room_right {g h b : Majorant} (hc : total (g+h+b) ≤ 1/32) :
    total (g+b) ≤ 1/32 := by
  rw [add_right_comm] at hc
  exact room_left hc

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

theorem priced (m : Matching p l f) {A : ℝ} {P : Span p → ℝ → profile F.ε → ℂ}
    {U : ℝ → Coeff F} (hG : SourceCutoff.Mass (charge l G) A)
    (h : Solution F l p.μ p.T p.h p.r₀ p.ω p.a p.n₇ lam p.ρ G P U) :
    Priced p lam (StripSourceResidual.output F p.ρ (weight p.T p.h p.r₀ p.ω) G U) 0 A := by
  refine ⟨_,hG,?_⟩
  filter_upwards with k
  intro _
  rw [m.Q,m.L]
  exact h.raw k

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

def align {a : ℝ} (ha : p.a = a) (s : Span p) : Icc a 0 :=
  ⟨s,by rw [← ha]; exact s.property⟩

def initial (D : LateData α C c₁ lo m l) (hs : p.a = start D)
    (B : Icc (start D) 0 → Coeff F) (x : ℝ → ℤ → SourceTail.J F 1) (s : Span p) :=
  B (align hs s) + travel F D x (align hs s)

theorem room₀ (A Cb : ℝ) :
    ∀ᶠ l : ℝ in atTop,
      Cb*epsilon l^3 + 2*StripWave.terminal (nextScale l)*A ≤ 1/64 := by
  filter_upwards [StripSourceResidual.room_eventually (2*A) (2*Cb)] with l h
  linarith only [h]

theorem Data.of_residual (hα : 0 < α) (ha : α < 1) (hC : 0 < C) (hm : 0 ≤ m)
    (hlo : 0 < lo) (hΞ : 2 * ExteriorSmooth.bandwidth C (StripSourceSix.count m l)
      (StripSourceSix.width α l) ≤ 1)
    (hB : 0 ≤ Cb) (hl : 0 < l) (hs : p.a = start D)
    (h : StripSourceResidual.Data D F c₀ Cb A n₆ n₇ p.ρ B x G g)
    (hu : Cb*epsilon l^3 + 2*StripWave.terminal (nextScale l)*A ≤ 1/64) :
    Data (D.input hα ha hC hm hlo hΞ) (back D ∘ align hs) F (initial D hs B x)
      (G + waveCap (2*StripWave.terminal (nextScale l)) g) := by
  let W := 2*StripWave.terminal (nextScale l)
  have hw : 0 ≤ W := by
    have hL : 0 < nextScale l := Real.rpow_pos_of_pos hl _
    unfold W StripWave.terminal
    positivity
  have hc := h.graphs hα ha hC hm hlo hΞ hB hl (hu.trans (by norm_num))
  have he : Continuous (align hs) := continuous_subtypeVal.subtype_mk _
  refine ⟨h.small,?_,?_,fun s => h.real (align hs s),fun X y => (h.graph X y).comp he,
    hc.dilation.comp he,hc.reciprocal.comp he.measurable,?_,hc.rough.comp he,
    fun s => hc.slab (align hs s)⟩
  · have hj := StripSourceResidual.atoms_control h.wave
    have hj' : AEMeasurable (waveCap W g) mixed := aemeasurable_const.fun_mul hj.1
    simp only [total,Pi.add_apply]
    rw [lintegral_add_right' _ hj']
    change total G + total (bump (ENNReal.ofReal W) (atoms g)) ≤ _
    rw [bump_total ENNReal.ofReal_ne_top]
    refine (add_le_add h.budget (mul_le_mul_right hj.2 _)).trans ?_
    have hp := (tsum_nonneg h.wave.pos).trans h.wave.cost
    have hε : 0 < epsilon l := Real.exp_pos _
    rw [← ENNReal.ofReal_mul hw,← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (ENNReal.ofReal_le_ofReal hu).trans_eq (by norm_num [ENNReal.ofReal_div_of_pos])
  · intro s
    obtain ⟨hb,hb'⟩ := hc.background (align hs s)
    obtain ⟨ht,ht',_⟩ := hc.travel (align hs s)
    exact ⟨hb.add ht,StripSourceResidual.sum_bound hb' ht'⟩
  · exact fun j hj => (hc.polynomial j hj).comp
      ((he.measurable.comp measurable_fst).prodMk measurable_snd)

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
  exact ht D _ _ _ hf hp w (Data.of_residual hα ha hC hm hlo hΞ hB hl hs h hroom) u v hu hv

end Actual
end Gsqg.StripSourceTransfer

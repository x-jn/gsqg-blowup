module

public import Gsqg.SourceShearWindows
public import Gsqg.Plane.RealStrip.LateOfRaw

@[expose] public section

/-!
# Two-window shear estimates for real graphs

The analytic weights, product estimates, gluing at the common endpoint
and costs are unchanged. Only the correction graph uses the larger space.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Gsqg.GraphFront
namespace Gsqg.Plane.RealStrip.SourceShearWindows

open Weighted (Front both)
open LateSpace (Params J)
open Correction (Space raw)
open SourceShear
open Mixed
open StripLinearLow (weight second slot tiny Raw)
open StripLinearSplit (denom SourceJets)
open SourceCutoff (Mass massCost)
open StarProduct (synth)

set_option maxRecDepth 4096
set_option maxHeartbeats 550000

variable {F : Front} {p : Params} {I : Type*} [TopologicalSpace I] [CompactSpace I]
  {r w : I → ℝ} {M N : ℝ}


export Gsqg.SourceShearWindows
  (Profile Left Right restrictTo w₂ w₁ pert raise represented Whole glue row base difference
   restrict_meas denom_le early_denom slowMap slowGraph fundamental tail pairCost tail_size
   First Last Inputs resid baseCost gain latePrice lateBase Clocks baseGoal joinGoal diffGoal
   earlyGoal Budget budgets Channels channels Numbers numbers parameters clocks inverseClock
   physical_frequency uniform)

section Perturb
open Correction (jet jet_nonneg jet_mass jet_point)

def graph (z : Space F p) : Profile F := fun t => synth mixed (fun k => raw z k t)

theorem graph_sub (z y : Space F p) : graph (z-y) = graph z - graph y := by
  funext t x
  have hi (u : Space F p) : Integrable (fun k => raw u k t) mixed :=
    eval_int (Correction.rep_integrable u) (p.clamp t)
  simp only [graph,synth,Pi.sub_apply]
  rw [← integral_sub (Push.integrable_phase (S := fun k => k) (hi z) measurable_id x)
    (Push.integrable_phase (S := fun k => k) (hi y) measurable_id x)]
  exact integral_congr_ae ((Correction.raw_sub z y).mono fun k hk => by simp only [hk,smul_sub])

set_option maxHeartbeats 900000 in
theorem graph_size [Nonempty I] (z : Space F p) (s : I → ℝ) (hs : Continuous s)
    (ht : ∀ t, s t ∈ Icc p.a 0)
    (hw : Continuous w) (hw' : ∀ t, 0 < w t)
    (hb : ∀ t, ∀ i : Fin 2, denom p.Q p.μ p.T p.h p.r₀ p.ω p.n₇ i.val (s t) ≤ w t) :
    Size (fun t => p.ρ (s t)) w (fun t => graph z (s t)) ‖z‖ := by
  have hρ := p.continuous.comp_continuous hs (fun t =>
    show s t ∈ p.I from ⟨p.ha.1.trans (ht t).1,(ht t).2⟩)
  have hu : Continuous p.clamp :=
    (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _
  let R (k : ℝ) : Curve I (both F) := ⟨fun t => raw z k (s t),
    (Correction.raw_continuous z k).comp hs⟩
  have hm : AEStronglyMeasurable R mixed := restrict_meas (hu.comp hs) (Correction.rep_meas z)
  refine Size.of_slots hρ hw hw' R hm w (fun _ => le_rfl)
    (jet z 0) (jet z 1) (jet_mass z).summable (jet_mass z).price ?_
  refine ae_of_all _ fun k => ⟨jet_nonneg z _ _, fun t => ?_⟩
  have hi (i : Fin 2) := (jet_point z i k (ht t)).trans
    (mul_le_mul_of_nonneg_right (hb t i) (jet_nonneg z _ _))
  exact ⟨hi 0,hi 1⟩

end Perturb

def diff (e b : ℝ → ℝ) (u z Z : Profile F) (x y : Space F p) : Profile F :=
  fourth e (GraphFront.axis F 1) (graph x - graph y) +
    fifth b u (z+Z) (graph x) (graph y) (graph x - graph y)

section Assembly

variable {ε K C D : ℝ} {e b : ℝ → ℝ} {u z Z : Profile F}

theorem Clocks.earlyZ (h : Clocks p ε K e b) (x : Space F p) :
    First p (fun _ => K*p.ω) (graph x) ‖x‖ := by
  have : Nonempty (Left p) := ⟨⟨-p.T,h.start,le_rfl⟩⟩
  refine graph_size x _ continuous_subtypeVal
    (fun t => ⟨t.property.1,t.property.2.trans (neg_nonpos.mpr h.finish)⟩)
    h.first.perturb h.first.perturb_pos ?_
  exact fun t i => (denom_le (h.rate.trans (by norm_num)) _ i).trans
    (early_denom h.param h.enough t.property.2)

theorem Clocks.lateZ (h : Clocks p ε K e b) (x : Space F p) :
    Last p (pert p) (graph x) ‖x‖ := by
  have : Nonempty (Right p) := ⟨⟨0,neg_nonpos.mpr h.finish,le_rfl⟩⟩
  exact graph_size x _ continuous_subtypeVal
    (fun t => ⟨h.start.trans t.property.1,t.property.2⟩)
    h.last.perturb h.last.perturb_pos (fun t => denom_le (h.rate.trans (by norm_num)) _)

theorem estimates (h : Clocks p ε K e b) (i : Inputs p ε C D N u z Z)
    (x y : Space F p) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    First p (fun _ => p.ω) (resid F b u z Z) (2*K*ε * baseCost F C D N) ∧
    Last p (w₂ p) (resid F b u z Z) (lateBase p * baseCost F C D N) ∧
    First p (fun _ => p.ω) (diff e b u z Z x y)
      (gain F C D N (K*ε^2) (ε^2) * ‖x-y‖) ∧
    Last p (w₂ p) (diff e b u z Z x y)
      (gain F C D N ε (latePrice p) * ‖x-y‖) := by
  have d₀ := Clocks.earlyZ h (x-y)
  have d₁ := Clocks.lateZ h (x-y)
  rw [graph_sub] at d₀ d₁
  have a₀ := Clocks.earlyZ h x
  have b₀ := Clocks.earlyZ h y
  have a₁ := Clocks.lateZ h x
  have b₁ := Clocks.lateZ h y
  unfold First at d₀ a₀ b₀
  unfold Last at d₁ a₁ b₁
  obtain ⟨hR₀,hF₀,hG₀⟩ := h.first.sources (fun _ => h.tail₀) (GraphFront.axis F 1)
    i.slow₀ i.pair₀ i.tail₀ (a₀.mono hx) (b₀.mono hy) d₀
  obtain ⟨hR₁,hF₁,hG₁⟩ := h.last.sources (fun t => h.tail₁ _ t.property) (GraphFront.axis F 1)
    i.slow₁ i.pair₁ i.tail₁ (a₁.mono hx) (b₁.mono hy) d₁
  refine ⟨?_,?_,?_,?_⟩
  · rw [baseCost,mul_add]
    exact hR₀
  · rw [baseCost,mul_add]
    exact hR₁
  · rw [gain,add_mul,mul_assoc,mul_assoc (ε^2)]
    exact hF₀.add hG₀ h.first.rad_pos
  · rw [gain,add_mul,mul_assoc,mul_assoc (latePrice p)]
    exact hF₁.add hG₁ h.last.rad_pos

end Assembly

section Integrated
open LateContraction (Base Difference energy ball)
open Correction (energy_nonneg)

variable {ε K C D : ℝ} {e b : ℝ → ℝ} {u z Z : Profile F}

/-- Actual source envelopes for r₂ and for T₄+T₅. All estimates for a
given component refer to one and the same Fourier representative. -/
theorem integrated (h : Clocks p ε K e b) (i : Inputs p ε C D N u z Z)
    (hb : Budget F p.L p.Q ε K C D N)
    (x y : Space F p) (hx : ‖x‖ ≤ ball p.Q) (hy : ‖y‖ ≤ ball p.Q) :
    (∃ B g j,
      Channels p (resid F b u z Z) B g j (joinGoal p.L) (baseGoal p.Q) ∧
      Base p.Q p.L (fun k => 2*g k) g g j) ∧
    (∃ B g j,
      Channels p (diff e b u z Z x y) B g j
        (earlyGoal p.L*‖x-y‖) (diffGoal p.L*‖x-y‖) ∧
      Difference p.L 1 ‖x-y‖ (energy p.Q p.a p.T p.h p.r₀ p.ω p.ρ (raw (x-y)))
        (fun k => 2*g k) g g j) := by
  have hball : ball p.Q ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos p.w.large (by norm_num)
  have hμ := h.rate.trans (by norm_num : (1:ℝ)/2 ≤ 1)
  obtain ⟨h₀,h₁,h₂,h₃⟩ := estimates h i x y (hx.trans hball) (hy.trans hball)
  constructor
  · obtain ⟨B,g,j,hg,hj,hs⟩ := glue h.start h.finish h.pos h₀ h₁
    refine ⟨B,g,j,channels hs hg hj hμ h.pos hb.base₀ hb.base₁,
      base (zero_le_one.trans p.hL) hg hj ?_ ?_⟩
    · have hh := hb.base₁
      unfold baseGoal at hh
      unfold lateBase
      linarith only [hh,(Real.rpow_pos_of_pos (zero_lt_one.trans_le p.w.large) (-(1/6))).le]
    · exact hb.base₀.trans (div_le_self (Real.rpow_nonneg (Real.exp_pos _).le _) (by norm_num))
  obtain ⟨B,g,j,hg,hj,hs⟩ := glue h.start h.finish h.pos h₂ h₃
  have he := mul_le_mul_of_nonneg_right hb.diff₀ (norm_nonneg (x-y))
  have hd := mul_le_mul_of_nonneg_right hb.diff₁ (norm_nonneg (x-y))
  rw [mul_assoc] at hd
  refine ⟨B,g,j,channels hs hg hj hμ h.pos he hd,
    difference (energy_nonneg (x-y)) hg hj ?_ ?_ ?_⟩
  · exact hd.trans (mul_le_mul_of_nonneg_right
      (div_le_self (inv_nonneg.mpr (pow_nonneg (zero_le_one.trans p.hL) _)) (by norm_num))
      (norm_nonneg _))
  · refine hd.trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
    exact (div_le_self (inv_nonneg.mpr (pow_nonneg (zero_le_one.trans p.hL) _))
      (by norm_num)).trans (inv_le_one_of_one_le₀ (one_le_pow₀ p.hL))
  exact he.trans (mul_le_mul_of_nonneg_right
    (div_le_self (Real.exp_pos _).le (by norm_num)) (norm_nonneg _))

end Integrated

open LateContraction (Base Difference energy ball)

/-- r₂ has one representative, independent of the two perturbations.
Each pair of perturbations has its own difference representative. -/
def Delivery (p : Params) (e b : ℝ → ℝ) (u z Z : Profile F) : Prop :=
  (∃ B g j,
    Channels p (resid F b u z Z) B g j (joinGoal p.L) (baseGoal p.Q) ∧
    Base p.Q p.L (fun k => 2*g k) g g j) ∧
  (∀ x y : Space F p, ‖x‖ ≤ ball p.Q → ‖y‖ ≤ ball p.Q → ∃ B g j,
    Channels p (diff e b u z Z x y) B g j (earlyGoal p.L*‖x-y‖) (diffGoal p.L*‖x-y‖) ∧
    Difference p.L 1 ‖x-y‖ (energy p.Q p.a p.T p.h p.r₀ p.ω p.ρ (raw (x-y)))
      (fun k => 2*g k) g g j)

theorem delivery {ε K C D : ℝ} {e b : ℝ → ℝ} {u z Z : Profile F}
    (h : Clocks p ε K e b) (i : Inputs p ε C D N u z Z)
    (hb : Budget F p.L p.Q ε K C D N) : Delivery p e b u z Z := by
  have h₀ : ‖(0 : Space F p)‖ ≤ ball p.Q := by
    rw [norm_zero]
    exact (Real.rpow_pos_of_pos (zero_lt_one.trans_le p.w.large) _).le
  exact ⟨(integrated h i hb 0 0 h₀ h₀).1,fun x y hx hy => (integrated h i hb x y hx hy).2⟩

end Gsqg.Plane.RealStrip.SourceShearWindows

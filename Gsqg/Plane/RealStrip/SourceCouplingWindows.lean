module

public import Gsqg.SourceCouplingWindows
public import Gsqg.Plane.RealStrip.SourceQuadraticWindows

@[expose] public section

/-!
# Direction estimates for general real corrections

The mixed wave and the slow input use the same background data as in
the symmetric case. Only the direction added to this pair changes.
The energy estimate retains both shifts of the actual energy profile.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Gsqg.GraphFront ENNReal
namespace Gsqg.Plane.RealStrip.SourceCouplingWindows

open GraphLinear (Data tau)
open GraphLinearJet (space)
open SourceCoupling
open SourceMajorant
open Mixed (mixed)
open VerticalJet (Jet component component_eq)
open Weighted (Front both)
open GraphBounds (weightedNorm)
open GraphFront (phi)
open LateSpace (Params)
open Correction (Space raw)
open StripLinearLow (tiny)
open StripLinearSplit (val)
open LateContraction (energy)
open Correction (jet jet_nonneg energy_nonneg jet_point energy_point)
open Wiener (analytic bracket)
open KernelSeries (density)

set_option maxHeartbeats 550000
set_option maxRecDepth 5000

variable {p : Params} {F : Front} {P : Data (both F)}
variable (z : Space F p)

def direction (k : ℝ) := energy p.Q p.a p.T p.h p.r₀ p.ω p.ρ (raw z) k

def Venergy := (Correction.fv_meas z).ennreal_ofReal.mk _
def Vjet (i : Fin 2) := (Correction.fi_meas z i).ennreal_ofReal.mk _

theorem energy_meas : Measurable (Venergy z) :=
  (Correction.fv_meas z).ennreal_ofReal.measurable_mk

theorem jet_meas (i : Fin 2) : Measurable (Vjet z i) :=
  (Correction.fi_meas z i).ennreal_ofReal.measurable_mk

theorem energy_rep : Venergy z =ᵐ[mixed] fun k => ENNReal.ofReal (direction z k) :=
  (Correction.fv_meas z).ennreal_ofReal.ae_eq_mk.symm

theorem jet_rep (i : Fin 2) : Vjet z i =ᵐ[mixed] fun k => ENNReal.ofReal (jet z i k) :=
  (Correction.fi_meas z i).ennreal_ofReal.ae_eq_mk.symm

theorem energy_size :
    moment mixed (Venergy z) ≤ ENNReal.ofReal (p.L^5) * ENNReal.ofReal ‖z‖ := by
  have he := (LateContraction.Cap.of_mass (Correction.energy_mass z)).bound
  have hL := zero_lt_one.trans_le p.hL
  rw [LateContraction.mass_eq_moment,ENNReal.ofReal_mul (by positivity)] at he
  exact (moment_mono (energy_rep z).le).trans he

theorem jet_size :
    moment mixed (Vjet z 0) + moment mixed (Vjet z 1) ≤ ENNReal.ofReal ‖z‖ := by
  have he := (LateContraction.Cap.of_mass (Correction.jet_mass z)).bound
  rw [LateContraction.mass_eq_moment] at he
  rw [← moment_add (jet_meas z 0)]
  refine (moment_mono ?_).trans he
  filter_upwards [jet_rep z 0,jet_rep z 1] with k h₀ h₁
  rw [Pi.add_apply,h₀,h₁,ENNReal.ofReal_add (jet_nonneg z _ _) (jet_nonneg z _ _)]

export Gsqg.SourceCouplingWindows
  (W D B G weight_pos second_pos slot_mul slot_pos graph_pos denom_mono
   simultaneous eps eps_pos sqrt_eps graph_rate amp_pos lateTail Background)

variable {s : ℝ} {l : ℝ} {u : space mixed l (both F)}

theorem energy_scaled (hP : P.p = Weighted.p F) (hs : s ∈ Icc p.a 0)
    (hu : u.val =ᵐ[mixed] fun k => raw z k s) :
    Scaled mixed (p.ρ s) (tau P u.val) (ENNReal.ofReal (W p s)) (Venergy z) := by
  refine ⟨GraphLinear.measurable_tau P _ u.property.1,energy_meas z,?_⟩
  filter_upwards [hu,energy_rep z] with k hk he
  rw [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,he,FirstNonlinearT.tau_eq hP,hk,analytic,
    ← ENNReal.ofReal_mul (weight_pos p s).le,← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal (energy_point z k hs)

theorem jet_scaled (hs : s ∈ Icc p.a 0)
    (hu : u.val =ᵐ[mixed] fun k => raw z k s) (i : Fin 2) :
    Scaled mixed (p.ρ s) (value u.val i) (ENNReal.ofReal (D p i s)) (Vjet z i) := by
  refine ⟨((component (both F) 1 i).continuous.comp_stronglyMeasurable
    u.property.1).measurable.eNorm,jet_meas z i,?_⟩
  filter_upwards [hu,jet_rep z i] with k hk he
  have h : value u.val i k = ENNReal.ofReal (val i (raw z k s)) := by
    rw [value,hk,← ofReal_norm,component_eq _ _ (Nat.le_of_lt_succ i.isLt)]
    rfl
  rw [Pi.mul_apply,h,Pi.smul_apply,smul_eq_mul,he,analytic,
    ← ENNReal.ofReal_mul (show 0 ≤ D p i s from (p.w.denom_pos _ _).le),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal (jet_point z i k hs)

def jets := Vjet z 0 + Vjet z 1

theorem jets_meas : Measurable (jets z) := (jet_meas z 0).add (jet_meas z 1)

theorem charge_size :
    bracket mixed 0 (SourceQuadratic.charge (jets z)) ≤ ENNReal.ofReal ‖z‖ := by
  rw [SourceQuadratic.bracket_charge (jets_meas z),jets,moment_add (jet_meas z 0)]
  exact jet_size z

theorem density_scaled (hμ : p.μ ≤ 1) (hs : s ∈ Icc p.a 0)
    (hu : u.val =ᵐ[mixed] fun k => raw z k s) (hl : 0 ≤ l) :
    Scaled mixed (p.ρ s) (density l u.val)
      (ENNReal.ofReal (D p 1 s) * ENNReal.ofReal (max 1 l))
      (SourceQuadratic.charge (jets z)) := by
  refine SourceQuadratic.with_horizontal (fun k => ‖u.val k‖ₑ) (le_max_left ..)
    hl (le_max_right ..) (show StronglyMeasurable u.val from u.property.1).measurable.eNorm
    (jets_meas z) ?_
  filter_upwards [(jet_scaled z hs hu 0).bound,(jet_scaled z hs hu 1).bound] with k h₀ h₁
  rw [jet_value,mul_add,jets,Pi.add_apply,mul_add]
  exact add_le_add (h₀.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (denom_mono p hμ s)) _)) h₁

theorem energy_shifts :
    ∀ᵐ k ∂mixed, Venergy z (k-1) + Venergy z (k+1) =
      ENNReal.ofReal (direction z (k-1) + direction z (k+1)) := by
  have h (n : ℤ) : ∀ᵐ k ∂mixed, Venergy z (k-n) = ENNReal.ofReal (direction z (k-n)) :=
    LateContraction.ae_shift (P := fun k => Venergy z k = ENNReal.ofReal (direction z k)) n
      (energy_rep z)
  filter_upwards [h 1,h (-1)] with k h₁ h₂
  norm_num only [Int.cast_neg,Int.cast_one,sub_neg_eq_add] at h₁ h₂
  rw [h₁,h₂]
  exact (ENNReal.ofReal_add (energy_nonneg z _) (energy_nonneg z _)).symm

open Gsqg.Plane.RealStrip.SourceQuadraticWindows (real_control Interval toSpace toSpace_cont toSpace_ae)

namespace Background
variable (d : Background p P)

export Gsqg.SourceCouplingWindows.Background (K weightCost Layer Early Late Both)

/-- For T₁ we retain both wave slots in the background and use the
graph-space representative for the direction. -/
def tangent (z : Space F p) : TimeData mixed P d.l where
  nonneg := d.pair.nonneg
  scale := d.pair.scale
  x := fun s => d.pair.x s + d.pair.z s
  z := fun s => toSpace z (d.l s) (d.pair.nonneg s) s
  hx k := (d.pair.hx k).add (d.pair.hz k)
  hz := toSpace_cont z d.l d.pair.nonneg

theorem tangent_sum (s : Interval p) :
    ((tangent d z).x s).val = (d.pair.x s).val + d.main s + d.tail s := by
  change (d.pair.x s).val + (d.pair.z s).val = _
  rw [d.wave,add_assoc]

theorem tangent_ae (s : Interval p) :
    ((tangent d z).z s).val =ᵐ[mixed] fun k => raw z k s :=
  (toSpace_ae z).mono fun _ hk => hk _ (d.pair.nonneg s) s

theorem tangent_energy (hP : P.p = Weighted.p F) (s : Interval p) :
    Scaled mixed (p.ρ s) (tau P ((tangent d z).z s).val)
      (ENNReal.ofReal (W p s)) (Venergy z) :=
  energy_scaled z hP s.property (tangent_ae z d s)

theorem tangent_jets (s : Interval p) (i : Fin 2) :
    Scaled mixed (p.ρ s) (value ((tangent d z).z s).val i)
      (ENNReal.ofReal (D p i s)) (Vjet z i) :=
  jet_scaled z s.property (tangent_ae z d s) i

theorem tangent_charge (hμ : p.μ ≤ 1) (s : Interval p) :
    Scaled mixed (p.ρ s) (density (d.l s) ((tangent d z).z s).val)
      (d.weightCost s) (SourceQuadratic.charge (jets z)) :=
  density_scaled z hμ s.property (tangent_ae z d s) (d.pair.nonneg s)

namespace Layer
variable {d} {I : Set ℝ} {w t : ℝ → ℝ} (b : d.Layer I w t)

export Gsqg.SourceCouplingWindows.Background.Layer (profile measurable pair)

theorem tangent {s : Interval p} (hs : (s:ℝ) ∈ I) :
    Scaled mixed (p.ρ s) (density (d.l s) ((Background.tangent d z).x s).val) b.r b.profile := by
  rw [tangent_sum z d]
  exact (b.inputs s hs).joint.relax (b.amplitude s hs)
    (b.measurable hs) (Eventually.of_forall fun _ => le_rfl)

end Layer

namespace Both
variable {d} (c : d.Both)

export Gsqg.SourceCouplingWindows.Background.Both
  (left early_meas late_meas background size measurable moment_eq joint radius_nonneg
   mainCost normalized graphCost earlySize earlyCost restrictTime timePath right_sub
   left_sub extract extract_cont extract_eq rhs energy_path Bounds Prices MixedPath r₄)

theorem sum (s : Interval p) :
    Scaled mixed (p.ρ s) (density (d.l s) ((tangent d z).x s).val) 1 c.background := by
  rcases le_total (s:ℝ) (-p.T) with hs|hs
  · exact (Layer.tangent z c.early (s := s) ⟨s.property.1,hs⟩).unit.relax le_rfl c.measurable
      (Eventually.of_forall fun _ => le_self_add)
  · exact (Layer.tangent z c.late (s := s) ⟨hs,s.property.2⟩).unit.relax le_rfl c.measurable
      (Eventually.of_forall fun _ => le_add_self)

theorem output {a : ℝ≥0∞} (ha : ∀ s, d.weightCost s ≤ a)
    (hs : c.size + a * ENNReal.ofReal ‖z‖ ≤ 1/32) :
    ∃ N, Represents mixed (tangent d z).diff N := by
  have hv : Measurable (SourceQuadratic.charge (jets z)) :=
    (tangent_charge z d c.rate c.left).right
  have hsmall := envelope_size (r := 1) (a := a) (μ := mixed) c.measurable hv
  rw [one_mul,c.moment_eq] at hsmall
  refine (tangent d z).exists_direction (Or.inl rfl)
    (R := fun s : Interval p => p.ρ s) (radius_nonneg p)
    (hsmall.trans ((add_le_add le_rfl (mul_le_mul_right (charge_size z) _)).trans hs)) ?_
  exact fun s => (sum z c s).add ((tangent_charge z d c.rate s).relax
    (ha s) hv (Eventually.of_forall fun _ => le_rfl))

variable {N : ℝ → C(Interval p, Jet (both F) 1)}
    (hN : Represents mixed (tangent d z).diff N)

def packet (z : Space F p) {N : ℝ → C(Interval p, Jet (both F) 1)}
    (hN : Represents mixed (tangent d z).diff N)
    {I : Set ℝ} {w t : ℝ → ℝ} (b : d.Layer I w t)
    (s : Interval p) (hs : (s:ℝ) ∈ I) :
    Direction mixed (d.K s) (p.ρ s) (ENNReal.ofReal ((eps p)^3))
      (ENNReal.ofReal (w s)) (ENNReal.ofReal (t s)) b.slow b.main b.tail (fun k => N k s) :=
  ⟨(d.pair.x s).val,d.main s,d.tail s,b.inputs s hs,(tangent d z).x s,
    (tangent d z).z s,tangent_sum z d s,hN.slices s,hN.sum s⟩

def err := energyError P mixed c.late.r (ENNReal.ofReal ((p.L⁻¹)^76)) c.late.profile (Venergy z)

theorem err_meas : Measurable (err z c) := by
  unfold err energyError tailCore
  exact measurable_const.fun_mul ((measurable_const.fun_mul (Wiener.measurable_star ..)).add
    (measurable_const.fun_mul (Wiener.measurable_sandwich ..)))

theorem err_size :
    moment mixed (err z c) ≤ energyCost P (moment mixed c.late.profile) *
      (ENNReal.ofReal ((p.L⁻¹)^71) * ENNReal.ofReal ‖z‖) :=
  energyError_rate P (Or.inl rfl) c.late_meas (energy_meas z) c.late.small
    (zero_lt_one.trans_le p.hL) (energy_size z)

include hN in
theorem late_energy (hp : P.p = Weighted.p F) (s : Interval p) (hs : (s:ℝ) ∈ Icc (-p.T) 0) :
    ∀ᵐ k ∂mixed, analytic (p.ρ s) k * ENNReal.ofReal (weightedNorm (phi F) (N k s)) ≤
      ENNReal.ofReal (B p s) * (leading P (moment mixed c.late.main) (Venergy z) + err z c) k := by
  let D₁ := packet z hN c.late s hs
  obtain ⟨G,hG,hW⟩ := D₁.resolve (Or.inl rfl) (radius_nonneg p s)
    (c.late.amplitude s hs) c.late.small
  obtain ⟨h₀,h₁,h₂,-⟩ := c.normalized hs
  have he := T₁_normalized (Or.inl rfl) (radius_nonneg p s) D₁.control D₁.add
    (tangent_energy z d hp s) le_rfl (c.late.amplitude s hs) hG h₀ h₁ h₂
  filter_upwards [he,hW] with k hk hw
  change N k s = _ at hw
  rw [hw,← FirstNonlinearT.tau_eq hp]
  exact hk

variable {I : Set ℝ} {w t : ℝ → ℝ} (b : d.Layer I w t)

def graphPair (a : ℝ≥0∞) :=
  graphControl (K₀ P * a) mixed b.r b.profile (Vjet z 0) +
    (graphControl (K₁ P * a) mixed b.r b.profile (Vjet z 1) +
      graphControl (K₁ P * a) mixed b.r b.profile (Vjet z 0))

theorem graphMeas (a : ℝ≥0∞) : Measurable (graphPair z b a) := by
  unfold graphPair graphControl body
  exact (measurable_const.fun_mul (Wiener.measurable_sandwich ..)).add
    ((measurable_const.fun_mul (Wiener.measurable_sandwich ..)).add
      (measurable_const.fun_mul (Wiener.measurable_sandwich ..)))

theorem graphSize (a : ℝ≥0∞) (hb : Measurable b.profile) :
    moment mixed (graphPair z b a) ≤ graphCost b a * ENNReal.ofReal ‖z‖ := by
  have h₀ : Measurable (graphControl (K₀ P * a) mixed b.r b.profile (Vjet z 0)) :=
    measurable_const.fun_mul (Wiener.measurable_sandwich ..)
  have h₁ : Measurable (graphControl (K₁ P * a) mixed b.r b.profile (Vjet z 1)) :=
    measurable_const.fun_mul (Wiener.measurable_sandwich ..)
  rw [graphPair,moment_add h₀,moment_add h₁]
  have h (i : Fin 2) (j : ℝ≥0∞) :=
    graphControl_mass (a := j*a) (Or.inl rfl) hb (jet_meas z i) b.small
  refine (add_le_add (h 0 (K₀ P)) (add_le_add (h 1 (K₁ P)) (h 0 (K₁ P)))).trans ?_
  refine le_trans ?_ (mul_le_mul_right (jet_size z) _)
  unfold graphCost
  rw [add_mul,add_mul,add_mul]
  refine add_le_add (le_trans ?_ (mul_le_mul_right
    (show moment mixed (Vjet z 0) ≤ moment mixed (Vjet z 0) + moment mixed (Vjet z 1)
      from le_self_add) _)) ?_
  · exact le_of_eq (by ac_rfl)
  · exact le_of_eq (by ring)

include hN c in
theorem graph_bounds {s : Interval p} (hs : (s:ℝ) ∈ I) {a b₀ b₁ : ℝ≥0∞}
    (h₀ : (ENNReal.ofReal ((eps p)^3) + ENNReal.ofReal (w s) + ENNReal.ofReal (t s)) *
      ENNReal.ofReal (D p 0 s) ≤ b₀ * a)
    (h₁ : (ENNReal.ofReal ((eps p)^3) + ENNReal.ofReal (w s) + ENNReal.ofReal (t s)) *
      ENNReal.ofReal (D p 1 s) ≤ b₁ * a) :
    ∀ᵐ k ∂mixed, analytic (p.ρ s) k * ENNReal.ofReal (val 0 (N k s)) ≤
        b₀ * graphControl (K₀ P * a) mixed b.r b.profile (Vjet z 0) k ∧
      analytic (p.ρ s) k * ENNReal.ofReal (val 1 (N k s)) ≤ b₁ *
        (graphControl (K₁ P * a) mixed b.r b.profile (Vjet z 1) k +
          graphControl (K₁ P * a) mixed b.r b.profile (Vjet z 0) k) := by
  let D₁ := packet z hN b s hs
  obtain ⟨G,hG,hW⟩ := D₁.resolve (Or.inl rfl) (radius_nonneg p s)
    (b.amplitude s hs) b.small
  have he := T₁_graph (Or.inl rfl) (radius_nonneg p s) D₁.control D₁.add
    (tangent_jets z d s 0) (tangent_jets z d s 1) (b.amplitude s hs) hG
  have h' := (mul_le_mul_right (ENNReal.ofReal_le_ofReal (denom_mono p c.rate s)) _).trans h₁
  filter_upwards [he,hW] with k hk hw
  change N k s = _ at hw
  have hh (i : Fin 2) : ENNReal.ofReal (val i (N k s)) = value (series G) i k := by
    rw [hw,value,← ofReal_norm,component_eq _ _ (Nat.le_of_lt_succ i.isLt)]
    rfl
  rw [hh,hh]
  constructor
  · refine hk.1.trans ((mul_le_mul_right (mul_le_mul_left h₀ _) _).trans_eq ?_)
    simp only [graphControl,Pi.smul_apply,smul_eq_mul,show K₀ (d.K s) = K₀ P by rfl,Layer.profile]
    ring
  · refine hk.2.trans ((mul_le_mul_right (add_le_add (mul_le_mul_left h₁ _)
      (mul_le_mul_left h' _)) _).trans_eq ?_)
    simp only [graphControl,Pi.smul_apply,smul_eq_mul,show K₁ (d.K s) = K₁ P by rfl,Layer.profile]
    ring

include hN in
theorem late_graph (s : Interval p) (hs : (s:ℝ) ∈ Icc (-p.T) 0) (i : Fin 2) :
    ∀ᵐ k ∂mixed, analytic (p.ρ s) k * ENNReal.ofReal (val i (N k s)) ≤
      ENNReal.ofReal (G p i s) * graphPair z c.late 2 k := by
  have hr := (c.normalized hs).2.2.2
  have he := graph_bounds z c hN c.late (s := s) hs
    (graph_rate p hs.1 rfl hr 0) (graph_rate p hs.1 rfl hr 1)
  filter_upwards [he] with k hk
  fin_cases i
  · exact hk.1.trans (mul_le_mul_right le_self_add _)
  · exact hk.2.trans (mul_le_mul_right le_add_self _)

include hN in
theorem early_graph {a : ℝ} (s : Interval p) (hs : (s:ℝ) ∈ Icc p.a (-p.T))
    (hd : D p 1 s ≤ p.ω*a) :
    ∀ᵐ k ∂mixed, analytic (p.ρ s) k * ENNReal.ofReal ‖N k s‖ ≤
      ENNReal.ofReal p.ω * graphPair z c.early (earlyCost p a) k := by
  have hb : earlySize p * ENNReal.ofReal (D p 1 s) ≤ ENNReal.ofReal p.ω * earlyCost p a := by
    refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal hd) _).trans_eq ?_
    rw [ENNReal.ofReal_mul p.w.omega.le,earlyCost,mul_left_comm]
  have he := graph_bounds z c hN c.early (s := s) hs
    ((mul_le_mul_right (ENNReal.ofReal_le_ofReal (denom_mono p c.rate s)) _).trans hb) hb
  filter_upwards [he] with k hk
  have hi : ‖N k s‖ₑ = ENNReal.ofReal (val 0 (N k s)) + ENNReal.ofReal (val 1 (N k s)) := by
    have hv (i : Fin 2) : ENNReal.ofReal (val i (N k s)) = value (fun k => N k s) i k := by
      rw [value,← ofReal_norm,component_eq _ _ (Nat.le_of_lt_succ i.isLt)]
      rfl
    rw [hv,hv]
    exact jet_value (fun k => N k s) k
  rw [ofReal_norm,hi,mul_add,graphPair,Pi.add_apply,Pi.add_apply,mul_add]
  exact add_le_add hk.1 hk.2

def starPair (z : Space F p) (A : ℝ) (g : ℝ → ℝ) (k : ℝ) :=
  if k = 0 then 0 else A * (direction z (k-1)+direction z (k+1)) + g k

theorem star_pos {A : ℝ} {g : ℝ → ℝ} (ha : 0 ≤ A) (hg : ∀ k, 0 ≤ g k) (k : ℝ) :
    0 ≤ starPair z A g k := by
  unfold starPair
  split
  · exact le_rfl
  exact add_nonneg (mul_nonneg ha (add_nonneg (energy_nonneg z _) (energy_nonneg z _))) (hg _)

variable {A : ℝ} {v g f : ℝ → ℝ}

include hN in
theorem late_real (hp : P.p = Weighted.p F) (ha : 0 ≤ A) (hc : c.mainCost ≤ ENNReal.ofReal A)
    (h₀ : ∀ k, 0 ≤ g k)
    (hg : ∀ᵐ k ∂mixed, k ≠ 0 → err z c k = ENNReal.ofReal (g k)) :
    ∀ᵐ k ∂mixed, k ≠ 0 → ∀ s ∈ Icc (-p.T) 0,
      Real.exp (p.ρ s * |k|) * weightedNorm (phi F) (extract N k s) ≤
        B p s * starPair z A g k := by
  have h : ∀ᵐ k ∂mixed, k ≠ 0 → (leading P (moment mixed c.late.main) (Venergy z) + err z c) k ≤
      ENNReal.ofReal (starPair z A g k) := by
    filter_upwards [hg,energy_shifts z] with k hk he
    intro hn
    have hx : 0 ≤ direction z (k-1)+direction z (k+1) :=
      add_nonneg (energy_nonneg z _) (energy_nonneg z _)
    rw [Pi.add_apply,leading,he,hk hn,starPair,ite_eq_right hn,
      ENNReal.ofReal_add (mul_nonneg ha hx) (h₀ k),ENNReal.ofReal_mul ha]
    exact add_le_add (mul_le_mul_left hc _) le_rfl
  have hh := simultaneous (N := energyPath P (timePath c.right_sub N)) (R := p.ρ)
    (Y := B p) (fun s _ => second_pos p s) (fun s => by
      simp only [energyPath,ContinuousMap.coe_mk,energy_path hp]
      exact late_energy z c hN hp (restrictTime p c.right_sub s) s.property)
    (star_pos z ha h₀) h
  filter_upwards [hh] with k hk
  intro hn s hs
  rw [extract_eq N k (c.right_sub hs),← energy_path hp]
  exact hk hn ⟨s,hs⟩

include hN in
theorem graph_real (h₀ : ∀ k, 0 ≤ g k)
    (hg : ∀ᵐ k ∂mixed, k ≠ 0 → graphPair z c.late 2 k = ENNReal.ofReal (g k))
    (i : Fin 2) :
    ∀ᵐ k ∂mixed, k ≠ 0 → ∀ s ∈ Icc (-p.T) 0,
      Real.exp (p.ρ s * |k|) * val i (extract N k s) ≤ G p i s * g k := by
  let Z := timePath c.right_sub N
  let M (k : ℝ) : C(↥(Icc (-p.T) 0),ℝ) :=
    ⟨fun s => val i (Z k s),((VerticalJet.coord (both F) 1 i).continuous.comp (Z k).continuous).norm⟩
  have hh := simultaneous (N := M) (R := p.ρ) (Y := G p i)
    (fun _ hs => graph_pos p hs.1 i)
    (fun s => late_graph z c hN (restrictTime p c.right_sub s) s.property i)
    h₀ (hg.mono fun _ h hn => (h hn).le)
  filter_upwards [hh] with k hk
  intro hn s hs
  rw [extract_eq N k (c.right_sub hs)]
  exact hk hn ⟨s,hs⟩

include hN in
theorem early_real {a : ℝ} (hd : ∀ s ∈ Icc p.a (-p.T), D p 1 s ≤ p.ω*a)
    (h₀ : ∀ k, 0 ≤ g k)
    (hg : ∀ᵐ k ∂mixed, k ≠ 0 → graphPair z c.early (earlyCost p a) k = ENNReal.ofReal (g k)) :
    ∀ᵐ k ∂mixed, k ≠ 0 → ∀ s ∈ Icc p.a (-p.T),
      Real.exp (p.ρ s * |k|) * ‖extract N k s‖ ≤ p.ω * g k := by
  have hh := simultaneous (N := normPath (timePath c.left_sub N)) (R := p.ρ)
    (Y := fun _ => p.ω) (fun _ _ => p.w.omega)
    (fun s => early_graph z c hN (restrictTime p c.left_sub s) s.property (hd _ s.property))
    h₀ (hg.mono fun _ h hn => (h hn).le)
  filter_upwards [hh] with k hk
  intro hn s hs
  rw [extract_eq N k (c.left_sub hs)]
  exact hk hn ⟨s,hs⟩

open Gsqg.LateSourceAggregate (Leading subI subJ)

theorem T₁ {a : ℝ} {b : ℝ≥0∞} (hP : P.p = Weighted.p F) (hc : c.Prices A a)
    (hb : ∀ s, d.weightCost s ≤ b) (hs : c.size + b * ENNReal.ofReal ‖z‖ ≤ 1/32)
    (lam : ℝ → ℝ) :
    ∃ N, Represents mixed (tangent d z).diff N ∧
      Leading p lam (rhs N) A ‖z‖ (direction z) := by
  obtain ⟨N,hN⟩ := output z c hb hs
  have hL := zero_lt_one.trans_le p.hL
  have ht : 0 < tiny p.L := Real.exp_pos _
  have hA := hc.nonneg
  have he : moment mixed (err z c) ≤ ENNReal.ofReal (subJ p ‖z‖) := by
    refine (err_size z c).trans ((mul_le_mul_left hc.loss _).trans_eq ?_)
    rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity),subJ]
    have he' : p.L/8*(p.L⁻¹)^71 = (p.L^70)⁻¹/8 := by field_simp
    rw [he']
  obtain ⟨g,hg,hge⟩ := real_control (by unfold subJ; positivity) (err_meas z c).aemeasurable he
  have hj : moment mixed (graphPair z c.late 2) ≤ ENNReal.ofReal ((A/2)*‖z‖) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    exact (graphSize z _ 2 c.late_meas).trans (mul_le_mul_left hc.jets _)
  obtain ⟨u,hu,hue⟩ := real_control (by positivity) (graphMeas z _ 2).aemeasurable hj
  have hi : moment mixed (graphPair z c.early (earlyCost p a)) ≤ ENNReal.ofReal (subI p ‖z‖) := by
    rw [subI,ENNReal.ofReal_mul (by positivity)]
    exact (graphSize z _ _ c.early_meas).trans (mul_le_mul_left hc.early _)
  obtain ⟨w,hw,hwe⟩ := real_control (by unfold subI; positivity)
    (graphMeas z _ _).aemeasurable hi
  have h : Bounds p N (starPair z A g) u w :=
    ⟨⟨by simp [starPair],hu.zero,hw.zero⟩,
      fun k => ⟨star_pos z hA hg.pos k,hu.pos k,hw.pos k⟩,
      early_real z c hN hc.width hw.pos hwe,
      late_real z c hN hP hA hc.shift hg.pos hge,
      graph_real z c hN hu.pos hue⟩
  exact ⟨N,hN,_,_,_,_,_,_,g,h.split lam,hg,
    Eventually.of_forall (fun _ hk => by simp [starPair,hk]),
    LateSourceAggregate.raise (LateSourceAggregate.mass_add hu hu) (by linarith),hw⟩

end Both
end Background
end Gsqg.Plane.RealStrip.SourceCouplingWindows

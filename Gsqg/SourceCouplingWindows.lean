module

public import Gsqg.LateSourceAggregate
public import Gsqg.SourceQuadraticLift
public import Gsqg.SourceCouplingPath
public import Gsqg.LateOfRaw
public import Gsqg.FirstNonlinearT

@[expose] public section

/-!
# Closed strip windows for the coupling and mixed source

Take a measurable representative of each input seminorm in the graph
space, leaving the integer atoms unchanged. Apply the simultaneous
estimates to Fourier paths, then remove the zero output.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Gsqg.GraphFront ENNReal
namespace Gsqg.SourceCouplingWindows

open GraphLinear (Data tau)
open GraphLinearJet (space)
open SourceCoupling
open SourceMajorant
open Mixed (mixed)
open VerticalJet (Jet component component_eq)
open Weighted (Front both)
open GraphBounds (weightedNorm)
open GraphFront (phi)
open LateSpace (Params Space raw)
open StripLinearLow (weight second Raw slot tiny)
open StripLinearSplit (denom val)
open SourceCutoff (Mass massCost)
open LateContraction (energy jet jet_nonneg energy_nonneg jet_point energy_point)
open Wiener (analytic bracket)
open KernelSeries (density)

set_option maxHeartbeats 550000
set_option maxRecDepth 5000

variable {p : Params} {F : Front} {P : Data (both F)} {U V : Profile}
variable (z : Space F p)

def direction (k : ℝ) := energy p.Q p.a p.T p.h p.r₀ p.ω p.ρ (raw z) k

def Venergy := (LateSpace.fv_meas z).ennreal_ofReal.mk _
def Vjet (i : Fin 2) := (LateSpace.fi_meas z i).ennreal_ofReal.mk _

theorem energy_meas : Measurable (Venergy z) :=
  (LateSpace.fv_meas z).ennreal_ofReal.measurable_mk

theorem jet_meas (i : Fin 2) : Measurable (Vjet z i) :=
  (LateSpace.fi_meas z i).ennreal_ofReal.measurable_mk

theorem energy_rep : Venergy z =ᵐ[mixed] fun k => ENNReal.ofReal (direction z k) :=
  (LateSpace.fv_meas z).ennreal_ofReal.ae_eq_mk.symm

theorem jet_rep (i : Fin 2) : Vjet z i =ᵐ[mixed] fun k => ENNReal.ofReal (jet z i k) :=
  (LateSpace.fi_meas z i).ennreal_ofReal.ae_eq_mk.symm

theorem energy_size :
    moment mixed (Venergy z) ≤ ENNReal.ofReal (p.L^5) * ENNReal.ofReal ‖z‖ := by
  have he := (LateContraction.Cap.of_mass (LateContraction.energy_mass z)).bound
  have hL := zero_lt_one.trans_le p.hL
  rw [LateContraction.mass_eq_moment,ENNReal.ofReal_mul (by positivity)] at he
  exact (moment_mono (energy_rep z).le).trans he

theorem jet_size :
    moment mixed (Vjet z 0) + moment mixed (Vjet z 1) ≤ ENNReal.ofReal ‖z‖ := by
  have he := (LateContraction.Cap.of_mass (LateContraction.jet_mass z)).bound
  rw [LateContraction.mass_eq_moment] at he
  rw [← moment_add (jet_meas z 0)]
  refine (moment_mono ?_).trans he
  filter_upwards [jet_rep z 0,jet_rep z 1] with k h₀ h₁
  rw [Pi.add_apply,h₀,h₁,ENNReal.ofReal_add (jet_nonneg z _ _) (jet_nonneg z _ _)]

def W (p : Params) (s : ℝ) := weight p.T p.h p.r₀ p.ω s
def D (p : Params) (i : ℕ) (s : ℝ) := denom p.Q p.μ p.T p.h p.r₀ p.ω p.n₇ i s
def B (p : Params) (s : ℝ) := second p.T p.h p.r₀ p.ω (tiny p.L) s
def G (p : Params) (i : ℕ) (s : ℝ) := B p s * slot p.Q p.μ p.T p.h p.r₀ p.n₇ i s

theorem weight_pos (p : Params) (s : ℝ) : 0 < W p s :=
  p.w.omega.trans_le (p.w.low s)

theorem second_pos (p : Params) (s : ℝ) : 0 < B p s := by
  have hp := weight_pos p s
  change 0 < W p s ^ 2 + tiny p.L * W p s
  unfold tiny
  positivity

theorem slot_mul (p : Params) {s : ℝ} (hs : -p.T ≤ s) (i : ℕ) :
    D p i s = W p s * slot p.Q p.μ p.T p.h p.r₀ p.n₇ i s := by
  rw [D,denom,ite_eq_right (not_lt.mpr hs)]
  rfl

theorem slot_pos (p : Params) {s : ℝ} (hs : -p.T ≤ s) (i : ℕ) :
    0 < slot p.Q p.μ p.T p.h p.r₀ p.n₇ i s :=
  pos_of_mul_pos_right ((slot_mul p hs i) ▸ (show 0 < D p i s from p.w.denom_pos _ _))
    (weight_pos p s).le

theorem graph_pos (p : Params) {s : ℝ} (hs : -p.T ≤ s) (i : ℕ) :
    0 < G p i s := mul_pos (second_pos p s) (slot_pos p hs i)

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

theorem denom_mono (p : Params) (hp : p.μ ≤ 1) (s : ℝ) :
    D p 0 s ≤ D p 1 s := by
  have hQ := p.w.large
  have hn : p.Q^((1+0)*p.n₇) ≤ p.Q^((1+1)*p.n₇) :=
    pow_le_pow_right₀ hQ (by omega)
  unfold D denom
  apply mul_le_mul_of_nonneg_left _ (weight_pos p s).le
  split
  · exact hn
  have hp' := p.w.pos
  have hh : 1 ≤ p.μ⁻¹ := (one_le_inv₀ hp').mpr hp
  unfold slot
  rw [← inv_pow,← inv_pow]
  exact add_le_add (pow_le_pow_right₀ hh (by norm_num))
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hn (EvolutionFrozen.radius_pos p.w.amp _ _).le)
      (EvolutionFrozen.radius_pos p.w.amp _ _).le)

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

open SourceQuadraticWindows (real_control Interval toSpace toSpace_cont toSpace_ae)

section Windows

variable {I : Set ℝ} {Y R : ℝ → ℝ}

theorem simultaneous {N : ℝ → C(↥I,ℝ)} (hY : ∀ s ∈ I, 0 < Y s)
    (hm : ∀ s : I, ∀ᵐ k ∂mixed,
      analytic (R s) k * ENNReal.ofReal (N k s) ≤ ENNReal.ofReal (Y s) * U k)
    {g : ℝ → ℝ} (hg : ∀ k, 0 ≤ g k)
    (hu : ∀ᵐ k ∂mixed, k ≠ 0 → U k ≤ ENNReal.ofReal (g k)) :
    ∀ᵐ k ∂mixed, k ≠ 0 → ∀ s : I, Real.exp (R s * |k|) * N k s ≤ Y s * g k := by
  have hb := sup_control (A := fun s : I => Y s) (R := fun s : I => R s)
    (N := N) (H := U) (fun s => hY s s.property) hm
  filter_upwards [hb,hu] with k hk he
  intro hne s
  have hh := (le_iSup (fun t : I => ENNReal.ofReal (N k t) *
    Push.radiusWeight (Y t)⁻¹ (R t) k) s).trans (hk.trans (he hne))
  have hp := hY s s.property
  have hr := (mul_le_mul_right hh (ENNReal.ofReal (Y s)))
  have hw : Push.radiusWeight (Y s)⁻¹ (R s) k =
      ENNReal.ofReal (Y s)⁻¹ * analytic (R s) k :=
    ENNReal.ofReal_mul (inv_nonneg.mpr hp.le)
  rw [hw,mul_left_comm,← mul_assoc (ENNReal.ofReal (Y s)),
    ← ENNReal.ofReal_mul hp.le,mul_inv_cancel₀ hp.ne',ENNReal.ofReal_one,one_mul,
    mul_comm _ (analytic _ _),analytic,← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul hp.le] at hr
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hp.le (hg k))).mp hr

def eps (p : Params) := (tiny p.L)^2

theorem eps_pos (p : Params) : 0 < eps p := by unfold eps tiny; positivity

theorem sqrt_eps (p : Params) : Real.sqrt (eps p) = tiny p.L :=
  Real.sqrt_sq (Real.exp_pos _).le

theorem graph_rate {s : ℝ} {e w t : ℝ≥0∞} (p : Params) (hs : -p.T ≤ s)
    (hw : w = ENNReal.ofReal (W p s))
    (hr : (e+w+t)*w ≤ 2*ENNReal.ofReal (B p s)) (i : ℕ) :
    (e+w+t)*ENNReal.ofReal (D p i s) ≤ ENNReal.ofReal (G p i s) * 2 := by
  rw [slot_mul p hs,G,ENNReal.ofReal_mul (weight_pos p s).le,← hw,
    ENNReal.ofReal_mul (second_pos p s).le]
  exact graph_late_payment hr

theorem amp_pos {p : Params} {s : ℝ} : 0 ≤ D p 1 s := (p.w.denom_pos _ _).le

def lateTail (p : Params) (s : ℝ) := p.L^2*(W p s)^2

end Windows

/-- In this pair x is the slow graph and z is the wave. -/
structure Background (p : Params) (P : Data (both F)) where
  l : Interval p → ℝ
  pair : TimeData mixed P l
  main : Interval p → ℝ → Jet (both F) 1
  tail : Interval p → ℝ → Jet (both F) 1
  wave : ∀ s, (pair.z s).val = main s + tail s

namespace Background
variable (d : Background p P)

def K (s : Interval p) := atScale P (d.l s) (d.pair.nonneg s)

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
    ((d.tangent z).x s).val = (d.pair.x s).val + d.main s + d.tail s := by
  change (d.pair.x s).val + (d.pair.z s).val = _
  rw [d.wave,add_assoc]

theorem tangent_ae (s : Interval p) :
    ((d.tangent z).z s).val =ᵐ[mixed] fun k => raw z k s :=
  (toSpace_ae z).mono fun _ hk => hk _ (d.pair.nonneg s) s

theorem tangent_energy (hP : P.p = Weighted.p F) (s : Interval p) :
    Scaled mixed (p.ρ s) (tau P ((d.tangent z).z s).val)
      (ENNReal.ofReal (W p s)) (Venergy z) :=
  energy_scaled z hP s.property (d.tangent_ae z s)

theorem tangent_jets (s : Interval p) (i : Fin 2) :
    Scaled mixed (p.ρ s) (value ((d.tangent z).z s).val i)
      (ENNReal.ofReal (D p i s)) (Vjet z i) :=
  jet_scaled z s.property (d.tangent_ae z s) i

def weightCost (s : Interval p) :=
  ENNReal.ofReal (D p 1 s) * ENNReal.ofReal (max 1 (d.l s))

theorem tangent_charge (hμ : p.μ ≤ 1) (s : Interval p) :
    Scaled mixed (p.ρ s) (density (d.l s) ((d.tangent z).z s).val)
      (d.weightCost s) (SourceQuadratic.charge (jets z)) :=
  density_scaled z hμ s.property (d.tangent_ae z s) (d.pair.nonneg s)

structure Layer (I : Set ℝ) (w t : ℝ → ℝ) where
  slow : Profile
  main : Profile
  tail : Profile
  r : ℝ≥0∞
  inputs : ∀ s : Interval p, (s:ℝ) ∈ I → Inputs mixed (d.K s) (p.ρ s)
    (d.pair.x s).val (d.main s) (d.tail s) (ENNReal.ofReal ((eps p)^3))
      (ENNReal.ofReal (w s)) (ENNReal.ofReal (t s)) slow main tail
  amplitude : ∀ s ∈ I, ENNReal.ofReal ((eps p)^3) + ENNReal.ofReal (w s) +
    ENNReal.ofReal (t s) ≤ r
  small : r * moment mixed (slow+main+tail) ≤ 1/32

abbrev Early := d.Layer (Icc p.a (-p.T)) (fun _ => p.ω) (fun _ => eps p * p.ω)
abbrev Late := d.Layer (Icc (-p.T) 0) (W p) (lateTail p)

namespace Layer
variable {d} {I : Set ℝ} {w t : ℝ → ℝ} (b : d.Layer I w t)

def profile := b.slow + b.main + b.tail

theorem measurable {s : Interval p} (hs : (s:ℝ) ∈ I) : Measurable b.profile :=
  (b.inputs s hs).joint.right

theorem tangent {s : Interval p} (hs : (s:ℝ) ∈ I) :
    Scaled mixed (p.ρ s) (density (d.l s) ((d.tangent z).x s).val) b.r b.profile := by
  rw [d.tangent_sum z]
  exact (b.inputs s hs).joint.relax (b.amplitude s hs)
    (b.measurable hs) (Eventually.of_forall fun _ => le_rfl)

theorem pair {s : Interval p} (hs : (s:ℝ) ∈ I) :
    Scaled mixed (p.ρ s) (d.pair.envelope s) 1 (b.r • b.profile) := by
  rw [TimeData.envelope,d.wave]
  obtain ⟨h₁,h₂⟩ := two_inputs (b.inputs s hs)
  have hh := h₁.add h₂
  refine hh.mono hh.left (measurable_const.fun_mul (b.measurable hs))
    (Eventually.of_forall fun _ => le_rfl) (Eventually.of_forall fun k => ?_)
  simp only [profile,Pi.add_apply,Pi.smul_apply,smul_eq_mul,one_mul]
  rw [← add_mul,← add_assoc]
  exact mul_le_mul_left (b.amplitude s hs) _

end Layer

structure Both where
  early : d.Early
  late : d.Late
  join : -p.T ∈ Icc p.a 0
  rate : p.μ ≤ 1
  two : 2 ≤ p.L
  small : tiny p.L ≤ (p.L⁻¹)^76
  upper : ∀ s ∈ Icc (-p.T) 0, W p s ≤ 2*(p.L⁻¹)^78

namespace Both
variable {d} (c : d.Both)

def left : Interval p := ⟨-p.T,c.join⟩

theorem early_meas : Measurable c.early.profile :=
  c.early.measurable (s := c.left) ⟨c.join.1,le_rfl⟩

theorem late_meas : Measurable c.late.profile :=
  c.late.measurable (s := c.left) ⟨le_rfl,c.join.2⟩

def background := c.early.r • c.early.profile + c.late.r • c.late.profile

def size := c.early.r * moment mixed c.early.profile + c.late.r * moment mixed c.late.profile

theorem measurable : Measurable c.background :=
  (show Measurable (c.early.r • c.early.profile) from
    measurable_const.fun_mul c.early_meas).add (measurable_const.fun_mul c.late_meas)

theorem moment_eq : moment mixed c.background = c.size := by
  rw [background,moment_add (f := c.early.r • c.early.profile)
    (measurable_const.fun_mul c.early_meas),moment_scale _ c.early_meas,
    moment_scale _ c.late_meas]
  rfl

theorem joint (s : Interval p) :
    Scaled mixed (p.ρ s) (d.pair.envelope s) 1 c.background := by
  rcases le_total (s:ℝ) (-p.T) with hs|hs
  · exact (c.early.pair (s := s) ⟨s.property.1,hs⟩).relax le_rfl c.measurable
      (Eventually.of_forall fun _ => le_self_add)
  · exact (c.late.pair (s := s) ⟨hs,s.property.2⟩).relax le_rfl c.measurable
      (Eventually.of_forall fun _ => le_add_self)

theorem sum (s : Interval p) :
    Scaled mixed (p.ρ s) (density (d.l s) ((d.tangent z).x s).val) 1 c.background := by
  rcases le_total (s:ℝ) (-p.T) with hs|hs
  · exact (c.early.tangent z (s := s) ⟨s.property.1,hs⟩).unit.relax le_rfl c.measurable
      (Eventually.of_forall fun _ => le_self_add)
  · exact (c.late.tangent z (s := s) ⟨hs,s.property.2⟩).unit.relax le_rfl c.measurable
      (Eventually.of_forall fun _ => le_add_self)

theorem radius_nonneg (p : Params) (s : Interval p) : 0 ≤ p.ρ s :=
  (p.radius s ⟨p.ha.1.trans s.property.1,s.property.2⟩).1

theorem output {a : ℝ≥0∞} (ha : ∀ s, d.weightCost s ≤ a)
    (hs : c.size + a * ENNReal.ofReal ‖z‖ ≤ 1/32) :
    ∃ N, Represents mixed (d.tangent z).diff N := by
  have hv : Measurable (SourceQuadratic.charge (jets z)) :=
    (d.tangent_charge z c.rate c.left).right
  have hsmall := envelope_size (r := 1) (a := a) (μ := mixed) c.measurable hv
  rw [one_mul,c.moment_eq] at hsmall
  refine (d.tangent z).exists_direction (Or.inl rfl)
    (R := fun s : Interval p => p.ρ s) (radius_nonneg p)
    (hsmall.trans ((add_le_add le_rfl (mul_le_mul_right (charge_size z) _)).trans hs)) ?_
  exact fun s => (c.sum z s).add ((d.tangent_charge z c.rate s).relax
    (ha s) hv (Eventually.of_forall fun _ => le_rfl))



variable {N : ℝ → C(Interval p, Jet (both F) 1)}
    (hN : Represents mixed (d.tangent z).diff N)

def packet (z : Space F p) {N : ℝ → C(Interval p, Jet (both F) 1)}
    (hN : Represents mixed (d.tangent z).diff N)
    {I : Set ℝ} {w t : ℝ → ℝ} (b : d.Layer I w t)
    (s : Interval p) (hs : (s:ℝ) ∈ I) :
    Direction mixed (d.K s) (p.ρ s) (ENNReal.ofReal ((eps p)^3))
      (ENNReal.ofReal (w s)) (ENNReal.ofReal (t s)) b.slow b.main b.tail (fun k => N k s) :=
  ⟨(d.pair.x s).val,d.main s,d.tail s,b.inputs s hs,(d.tangent z).x s,
    (d.tangent z).z s,d.tangent_sum z s,hN.slices s,hN.sum s⟩

def mainCost := H P * moment mixed c.late.main

def err := energyError P mixed c.late.r (ENNReal.ofReal ((p.L⁻¹)^76)) c.late.profile (Venergy z)

theorem err_meas : Measurable (c.err z) := by
  unfold err energyError tailCore
  exact measurable_const.fun_mul ((measurable_const.fun_mul (Wiener.measurable_star ..)).add
    (measurable_const.fun_mul (Wiener.measurable_sandwich ..)))

theorem err_size :
    moment mixed (c.err z) ≤ energyCost P (moment mixed c.late.profile) *
      (ENNReal.ofReal ((p.L⁻¹)^71) * ENNReal.ofReal ‖z‖) :=
  energyError_rate P (Or.inl rfl) c.late_meas (energy_meas z) c.late.small
    (zero_lt_one.trans_le p.hL) (energy_size z)

include c in
theorem normalized {s : ℝ} (hs : s ∈ Icc (-p.T) 0) :
    let a := ENNReal.ofReal ((p.L⁻¹)^76)
    let b := ENNReal.ofReal (B p s)
    let e := ENNReal.ofReal ((eps p)^3)
    let u := ENNReal.ofReal (W p s)
    let t := ENNReal.ofReal (lateTail p s)
    u*u ≤ b ∧ (e+t)*u ≤ 2*a*b ∧ (e+u+t)*(e+u+t)*u ≤ 15*a*b ∧
      (e+u+t)*u ≤ 2*b := by
  have hh := late_controls (eps_pos p).le (weight_pos p s).le c.two
    ((sqrt_eps p).le.trans c.small) (c.upper s hs)
  unfold w₂ at hh
  rw [sqrt_eps] at hh
  exact hh

include hN in
theorem late_energy (hp : P.p = Weighted.p F) (s : Interval p) (hs : (s:ℝ) ∈ Icc (-p.T) 0) :
    ∀ᵐ k ∂mixed, analytic (p.ρ s) k * ENNReal.ofReal (weightedNorm (phi F) (N k s)) ≤
      ENNReal.ofReal (B p s) * (leading P (moment mixed c.late.main) (Venergy z) + c.err z) k := by
  let D₁ := packet z hN c.late s hs
  obtain ⟨G,hG,hW⟩ := D₁.resolve (Or.inl rfl) (radius_nonneg p s)
    (c.late.amplitude s hs) c.late.small
  obtain ⟨h₀,h₁,h₂,-⟩ := c.normalized hs
  have he := T₁_normalized (Or.inl rfl) (radius_nonneg p s) D₁.control D₁.add
    (d.tangent_energy z hp s) le_rfl (c.late.amplitude s hs) hG h₀ h₁ h₂
  filter_upwards [he,hW] with k hk hw
  change N k s = _ at hw
  rw [hw,← FirstNonlinearT.tau_eq hp]
  exact hk

variable {I : Set ℝ} {w t : ℝ → ℝ} (b : d.Layer I w t)

def graphCost (a : ℝ≥0∞) := (K₀ P + K₁ P) * a * (moment mixed b.profile * 2)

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
    (d.tangent_jets z s 0) (d.tangent_jets z s 1) (b.amplitude s hs) hG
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
  have he := c.graph_bounds z hN c.late (s := s) hs
    (graph_rate p hs.1 rfl hr 0) (graph_rate p hs.1 rfl hr 1)
  filter_upwards [he] with k hk
  fin_cases i
  · exact hk.1.trans (mul_le_mul_right le_self_add _)
  · exact hk.2.trans (mul_le_mul_right le_add_self _)

def earlySize (p : Params) := ENNReal.ofReal ((eps p)^3) + ENNReal.ofReal p.ω +
  ENNReal.ofReal (eps p * p.ω)

def earlyCost (p : Params) (a : ℝ) := earlySize p * ENNReal.ofReal a

include hN in
theorem early_graph {a : ℝ} (s : Interval p) (hs : (s:ℝ) ∈ Icc p.a (-p.T))
    (hd : D p 1 s ≤ p.ω*a) :
    ∀ᵐ k ∂mixed, analytic (p.ρ s) k * ENNReal.ofReal ‖N k s‖ ≤
      ENNReal.ofReal p.ω * graphPair z c.early (earlyCost p a) k := by
  have hb : earlySize p * ENNReal.ofReal (D p 1 s) ≤ ENNReal.ofReal p.ω * earlyCost p a := by
    refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal hd) _).trans_eq ?_
    rw [ENNReal.ofReal_mul p.w.omega.le,earlyCost,mul_left_comm]
  have he := c.graph_bounds z hN c.early (s := s) hs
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

def restrictTime (p : Params) {I : Set ℝ} (h : I ⊆ Icc p.a 0) (s : I) :
    Interval p := ⟨s,h s.property⟩

def timePath {I : Set ℝ} (h : I ⊆ Icc p.a 0) (N : ℝ → C(Interval p, Jet (both F) 1))
    (k : ℝ) : C(↥I,Jet (both F) 1) :=
  ⟨fun s => N k (restrictTime p h s),
    (N k).continuous.comp (continuous_subtypeVal.subtype_mk _)⟩

include c in
theorem right_sub : Icc (-p.T) 0 ⊆ Icc p.a 0 := Icc_subset_Icc c.join.1 le_rfl

include c in
theorem left_sub : Icc p.a (-p.T) ⊆ Icc p.a 0 := Icc_subset_Icc le_rfl c.join.2

def extract (N : ℝ → C(Interval p, Jet (both F) 1)) (k t : ℝ) : Jet (both F) 1 :=
  N k ⟨max p.a (min t 0),le_max_left _ _,max_le p.ha.2 (min_le_right _ _)⟩

theorem extract_cont (N : ℝ → C(Interval p, Jet (both F) 1)) (k : ℝ) :
    Continuous (extract N k) :=
  (N k).continuous.comp ((continuous_const.max
    (continuous_id.min continuous_const)).subtype_mk _)

theorem extract_eq (N : ℝ → C(Interval p, Jet (both F) 1)) (k : ℝ)
    {s : ℝ} (hs : s ∈ Icc p.a 0) : extract N k s = N k ⟨s,hs⟩ := by
  unfold extract
  apply congrArg (N k)
  exact Subtype.ext (by simp [min_eq_left hs.2,max_eq_right hs.1])

def rhs (N : ℝ → C(Interval p, Jet (both F) 1)) (k t : ℝ) :=
  if k = 0 then 0 else extract N k t

theorem energy_path (hp : P.p = Weighted.p F) (x : Jet (both F) 1) :
    ‖GraphLinear.energy P (component (both F) 1 0 x)‖ = weightedNorm (phi F) x := by
  apply (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _)
    (by rw [← LateSpace.en_norm]; exact norm_nonneg _)).mp
  rw [ofReal_norm,GraphLinear.energy_eNorm]
  exact FirstNonlinearT.tau_eq hp (fun _ => x) 0

def starPair (z : Space F p) (A : ℝ) (g : ℝ → ℝ) (k : ℝ) :=
  if k = 0 then 0 else A * (direction z (k-1)+direction z (k+1)) + g k

theorem star_pos {A : ℝ} {g : ℝ → ℝ} (ha : 0 ≤ A) (hg : ∀ k, 0 ≤ g k) (k : ℝ) :
    0 ≤ starPair z A g k := by
  unfold starPair
  split
  · exact le_rfl
  exact add_nonneg (mul_nonneg ha (add_nonneg (energy_nonneg z _) (energy_nonneg z _))) (hg _)

structure Bounds (p : Params) (N : ℝ → C(Interval p, Jet (both F) 1)) (v g w : ℝ → ℝ) : Prop where
  zero : v 0 = 0 ∧ g 0 = 0 ∧ w 0 = 0
  pos : ∀ k, 0 ≤ v k ∧ 0 ≤ g k ∧ 0 ≤ w k
  early : ∀ᵐ k ∂mixed, k ≠ 0 → ∀ s ∈ Icc p.a (-p.T),
      Real.exp (p.ρ s * |k|) * ‖extract N k s‖ ≤ p.ω * w k
  late : ∀ᵐ k ∂mixed, k ≠ 0 → ∀ s ∈ Icc (-p.T) 0,
      Real.exp (p.ρ s * |k|) * weightedNorm (phi F) (extract N k s) ≤ B p s * v k
  graph : ∀ i : Fin 2, ∀ᵐ k ∂mixed, k ≠ 0 → ∀ s ∈ Icc (-p.T) 0,
      Real.exp (p.ρ s * |k|) * val i (extract N k s) ≤ G p i s * g k

variable {A : ℝ} {v g f : ℝ → ℝ}

include hN in
theorem late_real (hp : P.p = Weighted.p F) (ha : 0 ≤ A) (hc : c.mainCost ≤ ENNReal.ofReal A)
    (h₀ : ∀ k, 0 ≤ g k)
    (hg : ∀ᵐ k ∂mixed, k ≠ 0 → c.err z k = ENNReal.ofReal (g k)) :
    ∀ᵐ k ∂mixed, k ≠ 0 → ∀ s ∈ Icc (-p.T) 0,
      Real.exp (p.ρ s * |k|) * weightedNorm (phi F) (extract N k s) ≤
        B p s * starPair z A g k := by
  have h : ∀ᵐ k ∂mixed, k ≠ 0 → (leading P (moment mixed c.late.main) (Venergy z) + c.err z) k ≤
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
      exact c.late_energy z hN hp (restrictTime p c.right_sub s) s.property)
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
    (fun s => c.late_graph z hN (restrictTime p c.right_sub s) s.property i)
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
    (fun s => c.early_graph z hN (restrictTime p c.left_sub s) s.property (hd _ s.property))
    h₀ (hg.mono fun _ h hn => (h hn).le)
  filter_upwards [hh] with k hk
  intro hn s hs
  rw [extract_eq N k (c.left_sub hs)]
  exact hk hn ⟨s,hs⟩

open LateSourceAggregate (Leading Residual subI subJ baseI baseJ)
open StripLinearSplit (SourceJets)

theorem Bounds.aggregate {w : ℝ → ℝ} (hc : Bounds p N v g w) (lam : ℝ → ℝ) :
    LateSourceAggregate.Bounds p lam (rhs N) 0 v g g w := by
  filter_upwards [hc.early,hc.late,hc.graph 0,hc.graph 1] with k hI hJ h₀ h₁
  intro hn
  have he : rhs N k = extract N k := by funext s; simp [rhs,hn]
  rw [he]
  obtain ⟨hv,hg,hw⟩ := hc.pos k
  have hj : SourceJets p.Q p.μ p.T p.h p.r₀ p.ω (tiny p.L) |k| (g k) (g k)
      p.n₇ p.ρ (extract N k) (fun _ => 0) := by
    refine ⟨hg,hg,?_,?_⟩
    · simpa only [norm_zero,mul_zero,add_zero] using! h₀ hn
    · exact h₁ hn
  refine ⟨hj.toRaw hv hw (extract_cont N k).aestronglyMeasurable aestronglyMeasurable_const ?_ ?_,hj⟩
  · simpa only [norm_zero,mul_zero,add_zero] using hI hn
  · simpa only [norm_zero,mul_zero,add_zero] using! hJ hn

theorem Bounds.split {w : ℝ → ℝ} (hc : Bounds p N v g w) (lam : ℝ → ℝ) :
    LateSourceAggregate.Split p lam (rhs N) (rhs N) 0 v g g w := by
  refine ⟨?_,⟨hc.zero.1,hc.zero.2.1,hc.zero.2⟩,hc.aggregate lam⟩
  exact Eventually.of_forall fun k _ => Eventually.of_forall fun s => by simp

structure Prices (A a : ℝ) : Prop where
  nonneg : 0 ≤ A
  shift : c.mainCost ≤ ENNReal.ofReal A
  loss : energyCost P (moment mixed c.late.profile) ≤ ENNReal.ofReal (p.L/8)
  jets : graphCost c.late 2 ≤ ENNReal.ofReal (A/2)
  early : graphCost c.early (earlyCost p a) ≤ ENNReal.ofReal (tiny p.L/8)
  width : ∀ s ∈ Icc p.a (-p.T), D p 1 s ≤ p.ω*a

theorem T₁ {a : ℝ} {b : ℝ≥0∞} (hP : P.p = Weighted.p F) (hc : c.Prices A a)
    (hb : ∀ s, d.weightCost s ≤ b) (hs : c.size + b * ENNReal.ofReal ‖z‖ ≤ 1/32)
    (lam : ℝ → ℝ) :
    ∃ N, Represents mixed (d.tangent z).diff N ∧
      Leading p lam (rhs N) A ‖z‖ (direction z) := by
  obtain ⟨N,hN⟩ := c.output z hb hs
  have hL := zero_lt_one.trans_le p.hL
  have ht : 0 < tiny p.L := Real.exp_pos _
  have hA := hc.nonneg
  have he : moment mixed (c.err z) ≤ ENNReal.ofReal (subJ p ‖z‖) := by
    refine (c.err_size z).trans ((mul_le_mul_left hc.loss _).trans_eq ?_)
    rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity),subJ]
    have he' : p.L/8*(p.L⁻¹)^71 = (p.L^70)⁻¹/8 := by field_simp
    rw [he']
  obtain ⟨g,hg,hge⟩ := real_control (by unfold subJ; positivity) (c.err_meas z).aemeasurable he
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
      c.early_real z hN hc.width hw.pos hwe,
      c.late_real z hN hP hA hc.shift hg.pos hge,
      c.graph_real z hN hu.pos hue⟩
  exact ⟨N,hN,_,_,_,_,_,_,g,h.split lam,hg,
    Eventually.of_forall (fun _ hk => by simp [starPair,hk]),
    LateSourceAggregate.raise (LateSourceAggregate.mass_add hu hu) (by linarith),hw⟩

/-- The three graph Hamiltonians in r₄ use one common parameter
and are evaluated before the output is restricted to k≠0. -/
structure MixedPath (d : Background p P) (N : ℝ → C(Interval p, Jet (both F) 1)) : Prop where
  integral : Integrable N mixed
  slices : ∀ s, Integrable (fun k => N k s) mixed
  inverse : ∀ s a (y : both F), component (both F) 1 0
    (StarProduct.synth mixed (fun k => N k s) a) y =
    Q (d.K s) (d.pair.x s + d.pair.z s) a y -
      Q (d.K s) (d.pair.x s) a y - Q (d.K s) (d.pair.z s) a y

theorem mixed_path (hs : c.size ≤ 1/32) : ∃ N, MixedPath d N := by
  have hb := (moment_zero_bound (μ := mixed) c.measurable).trans (c.moment_eq.le.trans hs)
  obtain ⟨N,hN,hi,he⟩ := d.pair.exists_cross (Or.inl rfl)
    (R := fun s : Interval p => p.ρ s) (radius_nonneg p) hb c.joint
  exact ⟨N,hN,hi,he⟩

def mixedEnvelope (a : ℝ≥0∞) := a • r₄Major P mixed b.r b.profile

def mixedPrice :=
  let m := moment mixed b.profile
  mixedCost P * (m * 2 * m) + residualCost P * (m * m * m * 2)

theorem mixed_meas (a : ℝ≥0∞) : Measurable (mixedEnvelope b a) := by
  unfold mixedEnvelope r₄Major higher body
  exact measurable_const.fun_mul ((measurable_const.fun_mul (Wiener.measurable_sandwich ..)).add
    (measurable_const.fun_mul (Wiener.measurable_sandwich ..)))

theorem mixed_mass (a : ℝ≥0∞) (hb : Measurable b.profile) :
    moment mixed (mixedEnvelope b a) ≤ a * mixedPrice b := by
  have hm : Measurable (r₄Major P mixed b.r b.profile) := by
    unfold r₄Major higher body
    exact (measurable_const.fun_mul (Wiener.measurable_sandwich ..)).add
      (measurable_const.fun_mul (Wiener.measurable_sandwich ..))
  rw [mixedEnvelope,moment_scale _ hm]
  exact mul_le_mul_right (r₄_mass P (Or.inl rfl) hb b.small) _

theorem cross (hN : MixedPath d N) {s : Interval p} (hs : (s:ℝ) ∈ I)
    (ht₀ : 0 ≤ t s) (ht : t s ≤ w s) (hw : 0 < w s) (hsum : w s + t s ≤ 1) :
    ∀ᵐ k ∂mixed, analytic (p.ρ s) k * ENNReal.ofReal ‖N k s‖ ≤
      ENNReal.ofReal (w s) * mixedEnvelope b (2*ENNReal.ofReal ((eps p)^3)) k := by
  let q : Cross mixed (d.K s) (p.ρ s) (ENNReal.ofReal ((eps p)^3))
      (ENNReal.ofReal (w s)) (ENNReal.ofReal (t s)) b.slow b.main b.tail (fun k => N k s) :=
    ⟨(d.pair.x s).val,d.main s,d.tail s,b.inputs s hs,d.pair.x s,d.pair.z s,rfl,
      d.wave s,hN.slices s,hN.inverse s⟩
  have he : ENNReal.ofReal (w s) + ENNReal.ofReal (t s) ≤ 1 := by
    rw [← ENNReal.ofReal_add hw.le ht₀,← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hsum
  filter_upwards [q.bound (Or.inl rfl) (radius_nonneg p s) (b.amplitude s hs)
    b.small he] with k hk
  rw [ofReal_norm]
  change analytic (p.ρ s) k * ‖N k s‖ₑ ≤
    ENNReal.ofReal ((eps p)^3)*(ENNReal.ofReal (w s)+ENNReal.ofReal (t s)) *
      r₄Major P mixed b.r b.profile k at hk
  refine hk.trans ((mul_le_mul_left
    (mul_le_mul_right (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ht)) _) _).trans_eq ?_)
  simp only [mixedEnvelope,Pi.smul_apply,smul_eq_mul]
  ring

include c in
theorem half (s : ℝ) (hs : s ∈ Icc (-p.T) 0) : W p s ≤ 1/2 := by
  have hL := zero_lt_one.trans_le p.hL
  have hp := inv_le_one_of_one_le₀ p.hL
  have he := (inv_le_inv₀ hL (by norm_num : (0:ℝ)<2)).mpr c.two
  have hh := pow_le_pow_left₀ (by positivity) he 2
  exact (c.upper s hs).trans ((mul_le_mul_of_nonneg_left
    ((pow_le_pow_of_le_one (by positivity) hp (by norm_num : 2 ≤ 78)).trans hh)
      (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num))

include c in
theorem tail_le (s : ℝ) (hs : s ∈ Icc (-p.T) 0) : lateTail p s ≤ W p s := by
  have hL := zero_lt_one.trans_le p.hL
  have hp := inv_le_one_of_one_le₀ p.hL
  have he := (inv_le_inv₀ hL (by norm_num : (0:ℝ)<2)).mpr c.two
  have h₁ : p.L^2 * W p s ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (c.upper s hs) (sq_nonneg p.L)).trans ?_
    rw [show p.L^2 * (2*(p.L⁻¹)^78) = 2*(p.L⁻¹)^76 by field_simp]
    have hj := (pow_le_of_le_one (by positivity) hp (by norm_num : 76 ≠ 0)).trans he
    linarith
  rw [lateTail,sq (W p s),← mul_assoc]
  exact mul_le_of_le_one_left (weight_pos p s).le h₁

def scaleI (p : Params) := 2 * ENNReal.ofReal ((eps p)^3)
def scaleJ (p : Params) := ENNReal.ofReal (tiny p.L)⁻¹ * scaleI p

theorem cross_early (hN : MixedPath d N) (s : Interval p)
    (hs : (s:ℝ) ∈ Icc p.a (-p.T)) :
    ∀ᵐ k ∂mixed, analytic (p.ρ s) k * ENNReal.ofReal ‖N k s‖ ≤
      ENNReal.ofReal p.ω * mixedEnvelope c.early (scaleI p) k := by
  have hω := p.w.omega
  have he := eps_pos p
  have h₀ : tiny p.L ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.rpow_nonneg
      (zero_le_one.trans p.hL) _)) (by norm_num))
  have h₁ : eps p * p.ω ≤ p.ω := mul_le_of_le_one_left hω.le
    (pow_le_one₀ (Real.exp_pos _).le h₀)
  have h₂ := (p.w.low 0).trans (c.half 0 ⟨c.join.2,le_rfl⟩)
  exact cross c.early hN (s := s) hs (mul_nonneg he.le hω.le) h₁ hω
    (show p.ω + eps p * p.ω ≤ 1 by linarith)

theorem cross_late (hN : MixedPath d N) (s : Interval p)
    (hs : (s:ℝ) ∈ Icc (-p.T) 0) :
    ∀ᵐ k ∂mixed, analytic (p.ρ s) k * ENNReal.ofReal ‖N k s‖ ≤
      ENNReal.ofReal (B p s) * mixedEnvelope c.late (scaleJ p) k := by
  have ht := c.tail_le s hs
  have hδ : 0 < tiny p.L := Real.exp_pos _
  have he : W p s ≤ B p s * (tiny p.L)⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ hδ,mul_comm]
    exact le_add_of_nonneg_left (sq_nonneg (W p s))
  filter_upwards [cross c.late hN (s := s) hs
    (show 0 ≤ lateTail p s by unfold lateTail; positivity) ht (weight_pos p s)
    (by linarith [c.half s hs])] with k hk
  refine hk.trans ((mul_le_mul_left (ENNReal.ofReal_le_ofReal he) _).trans_eq ?_)
  rw [ENNReal.ofReal_mul (second_pos p s).le]
  simp only [mixedEnvelope,scaleJ,scaleI,Pi.smul_apply,smul_eq_mul]
  ac_rfl

theorem cross_I (hN : MixedPath d N) (h₀ : ∀ k, 0 ≤ g k)
    (hg : ∀ᵐ k ∂mixed, k ≠ 0 → mixedEnvelope c.early (scaleI p) k = ENNReal.ofReal (g k)) :
    ∀ᵐ k ∂mixed, k ≠ 0 → ∀ s ∈ Icc p.a (-p.T),
      Real.exp (p.ρ s * |k|) * ‖extract N k s‖ ≤ p.ω * g k := by
  have hh := simultaneous (N := normPath (timePath c.left_sub N)) (R := p.ρ)
    (Y := fun _ => p.ω) (fun _ _ => p.w.omega)
    (fun s => c.cross_early hN (restrictTime p c.left_sub s) s.property)
    h₀ (hg.mono fun _ h hn => (h hn).le)
  filter_upwards [hh] with k hk
  intro hn s hs
  rw [extract_eq N k (c.left_sub hs)]
  exact hk hn ⟨s,hs⟩

theorem cross_J (hN : MixedPath d N) (h₀ : ∀ k, 0 ≤ g k)
    (hg : ∀ᵐ k ∂mixed, k ≠ 0 → mixedEnvelope c.late (scaleJ p) k = ENNReal.ofReal (g k)) :
    ∀ᵐ k ∂mixed, k ≠ 0 → ∀ s ∈ Icc (-p.T) 0,
      Real.exp (p.ρ s * |k|) * ‖extract N k s‖ ≤ B p s * g k := by
  have hh := simultaneous (N := normPath (timePath c.right_sub N)) (R := p.ρ)
    (Y := B p) (fun s _ => second_pos p s)
    (fun s => c.cross_late hN (restrictTime p c.right_sub s) s.property)
    h₀ (hg.mono fun _ h hn => (h hn).le)
  filter_upwards [hh] with k hk
  intro hn s hs
  rw [extract_eq N k (c.right_sub hs)]
  exact hk hn ⟨s,hs⟩

include c in
theorem slot_one (s : ℝ) (i : ℕ) :
    1 ≤ slot p.Q p.μ p.T p.h p.r₀ p.n₇ i s := by
  have hp := p.w.pos
  have hq := zero_lt_one.trans_le p.w.large
  have hs := EvolutionFrozen.radius_pos p.w.amp p.h s
  have ht := EvolutionFrozen.radius_pos p.w.amp p.h (-p.T)
  unfold slot
  rw [← inv_pow]
  exact (one_le_pow₀ ((one_le_inv₀ hp).mpr c.rate)).trans (le_add_of_nonneg_right (by positivity))

theorem r₄ (hs : c.size ≤ 1/32)
    (hi : scaleI p * mixedPrice c.early ≤ ENNReal.ofReal (baseI p))
    (hj : scaleJ p * mixedPrice c.late ≤ ENNReal.ofReal (baseJ p / 2)) (lam : ℝ → ℝ) :
    ∃ N, MixedPath d N ∧ Residual p lam (rhs N) := by
  have hq := zero_lt_one.trans_le p.w.large
  have h₀ : 0 ≤ baseJ p := by unfold baseJ; positivity
  have h₁ : 0 ≤ baseI p := by unfold baseI LateSourceAggregate.early; positivity
  obtain ⟨N,hN⟩ := c.mixed_path hs
  obtain ⟨w,hw,hwe⟩ := real_control h₁ (mixed_meas c.early (scaleI p)).aemeasurable
    ((mixed_mass c.early _ c.early_meas).trans hi)
  obtain ⟨g,hg,hge⟩ := real_control (div_nonneg h₀ (by norm_num : (0:ℝ) ≤ 2))
    (mixed_meas c.late (scaleJ p)).aemeasurable ((mixed_mass c.late _ c.late_meas).trans hj)
  have hv : Mass (fun k => 2*g k) (baseJ p) :=
    LateSourceAggregate.raise (hg.scale (by norm_num : (0:ℝ) ≤ 2)) (by linarith)
  have hlast := c.cross_J hN hg.pos hge
  have hb : Bounds p N (fun k => 2*g k) g w := by
    refine ⟨⟨hv.zero,hg.zero,hw.zero⟩,fun k => ⟨hv.pos _,hg.pos _,hw.pos _⟩,
      c.cross_I hN hw.pos hwe,?_,?_⟩
    · filter_upwards [hlast] with k hk
      intro hn s htime
      refine (mul_le_mul_of_nonneg_left (SourceCutoff.weighted_le _) (Real.exp_pos _).le).trans ?_
      rw [mul_left_comm,mul_left_comm (B p s)]
      exact mul_le_mul_of_nonneg_left (hk hn s htime) (by norm_num)
    · intro i
      filter_upwards [hlast] with k hk
      intro hn s htime
      refine (mul_le_mul_of_nonneg_left (VerticalJet.norm_coord_le _ _ i _) (Real.exp_pos _).le).trans
        ((hk hn s htime).trans ?_)
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (second_pos p s).le (c.slot_one s i)) (hg.pos k)
  have h' := LateSourceAggregate.raise hg (show baseJ p / 2 ≤ baseJ p by linarith)
  exact ⟨N,hN,LateSourceAggregate.price_regular (hb.aggregate lam) hv h' h' hw⟩

end Both
end Background
end Gsqg.SourceCouplingWindows

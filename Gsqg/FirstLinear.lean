module

public import Gsqg.FirstScale
public import Gsqg.FirstLinearSplit
public import Gsqg.GraphSymmetry
public import Gsqg.FirstAnalytic
public import Gsqg.FirstTrace
public import Gsqg.StripLinearHigh

@[expose] public section

/-!
# Linear selection on the full first-strip lattice

At the step of Proposition 5.13 labelled (st:lin1), frequencies are
measured in the x variable. The strict frozen splitting is applied to
all positive lattice modes. Only after evaluation of the source is its
zero output deleted. The analytic multiplier is evaluated separately
at each time before any supremum is taken.
-/

noncomputable section
open MeasureTheory Set Filter
open Gsqg.Weighted (Front Pair both)
open Gsqg.FirstAnalytic (rho fv)
open Gsqg.VerticalJet (Jet)
open Gsqg.GraphEnergy (iota iota_norm)
open Gsqg.GraphDuhamel (constant constant_norm source_input)
open Gsqg.GraphFront (phi)
open Gsqg.GraphBounds (weightedNorm)
open Gsqg.EvolutionFrozen (radius Source budget starNorm solution branchRate)
open Gsqg.Dispersion (input modes)
open Gsqg.CriticalBand (Thin)
open Gsqg.CriticalWindow (critical critical_spec)
open Gsqg.WeightedGroup (S)
open Gsqg.StripLinearLow (force)
open Gsqg.StripLinearHigh (reflect scalar)
open scoped Gsqg.GraphFront ComplexConjugate

namespace Gsqg.FirstLinear

set_option maxHeartbeats 800000
set_option maxRecDepth 2400

variable {F : Front} {T k l r₀ V C L Z A U α μ s : ℝ}
    {N f : ℝ → Jet (both F) 1} {z : ℝ → ℂ} {G : ℝ → Pair F}
    {ha : 0 < α} {h1 : α < 1} {hf : Thin α F}

/-- The frozen solution on a positive radial frequency. -/
def select (ha : 0 < α) (h1 : α < 1) (hf : Thin α F)
    (l k μ T : ℝ) (G : ℝ → Pair F) : ℝ → Pair F :=
  let P := input ha h1 (le_refl 0) (l*k)
  let τ := branchRate ha h1 hf (le_refl 0) (l*k)
  solution F P (modes F P) τ (l*μ) T G

/-- A common scale for all frequencies. The graph constant U is fixed
independently of L and of the steering data. -/
structure Ready (ha : 0 < α) (h1 : α < 1) (hf : Thin α F)
    (Z C U L l μ T : ℝ) : Prop where
  control : GraphEndpoint.Control ha h1 F 1 U
  group : 0 < C
  level : 1 ≤ L
  pos : 0 < μ
  time : 0 < T
  product : μ*T = 1
  weight : 0 < l
  lower : 3/4*critical ha h1 hf 0 ≤ l
  upper : l ≤ critical ha h1 hf 0
  fundamental : branchRate ha h1 hf (le_refl 0) l = μ
  budget : ∀ k, 1 ≤ EvolutionFrozen.budget Z k μ L
  low : ∀ k ∈ Ioc 0 (7/2:ℝ), ∀ M ≥ 0, ∀ G : ℝ → Pair F,
    Source (l*k) (l*μ) 1 T M G → ∀ t ∈ Icc (-T) 0,
    ‖select ha h1 hf l k μ T G t‖ ≤ EvolutionFrozen.budget Z k μ L / 4 * M * radius (l*μ) 1 t
  high : ∀ k ≥ (7/2:ℝ), ∀ t : ℝ, ‖S F (input ha h1 (le_refl 0) (l*k)) t‖ ≤ C

/-- Use c₀ = λ_f/L in Lemma 4.4. This gives exactly the interval
[−L^40,0], so neither of the two Duhamel integrals changes endpoints. -/
theorem ready (ha : 0 < α) (h1 : α < 1) :
    ∃ e > 0, ∃ Z > 0, ∀ F : Front, ∀ hf : Thin α F, F.ε ≤ e →
    ∃ C > 0, ∃ U > 0, ∀ κ₂ c A, ∀ D : SpectralBounds.RateData α κ₂ (critical ha h1 hf 0) c A
      (branchRate ha h1 hf (le_refl 0)),
    ∀ᶠ L : ℝ in atTop, Ready ha h1 hf Z C U L (D.frequency (L^40)⁻¹) (L^40)⁻¹ (L^40) := by
  obtain ⟨e,he,_,Z,hZ,hfrozen⟩ := EvolutionFrozen.physical_frozen_uniform ha h1
  obtain ⟨e',he',hctrl⟩ := GraphEndpoint.uniform ha h1
  obtain ⟨C,hC,hs⟩ := WeightedStable.uniform_high ha h1
  refine ⟨min e e',lt_min he he',Z,hZ,?_⟩
  intro F hf hthin
  obtain ⟨hF,hF'⟩ := le_min_iff.mp hthin
  obtain ⟨U,hU,hu⟩ := hctrl F hF' 1
  let A₀ := critical ha h1 hf 0
  have hA : 0 < A₀ := (critical_spec ha h1 hf (le_refl 0)).pos
  let δ := min 1 (A₀/2)
  have hd : δ ∈ Ioc (0:ℝ) 1 := ⟨lt_min one_pos (by positivity),min_le_left _ _⟩
  refine ⟨C/Real.sqrt δ,div_pos hC (Real.sqrt_pos.2 hd.1),U,hU,?_⟩
  intro κ₂ c A D
  filter_upwards [hfrozen F hf hF κ₂ c A D,D.scaled_frequency,eventually_ge_atTop A₀,
    eventually_ge_atTop (1:ℝ),StripLinearLow.budget_large hZ] with L he hs' hL₀ hL hb
  let μ := (L^40)⁻¹
  let l := D.frequency μ
  obtain ⟨hp,hr,hlo,hhi,_⟩ := hs'
  have hμ : 0 < μ := inv_pos.mpr (pow_pos hp _)
  have hl : 0 < l := lt_of_lt_of_le (mul_pos (by norm_num : (0:ℝ)<3/4) hA) hlo
  have hc : l/L ∈ Ioc (0:ℝ) 1 := ⟨div_pos hl hp,(div_le_one hp).mpr (hhi.le.trans hL₀)⟩
  refine ⟨hu U le_rfl,div_pos hC (Real.sqrt_pos.2 hd.1),hL,hμ,pow_pos hp _,
    inv_mul_cancel₀ (pow_pos hp 40).ne',hl,hlo,hhi.le,hr,hb,?_,?_⟩
  · intro k hk M hM G hG t ht
    have hh := he.2 0 le_rfl (Real.rpow_pos_of_pos (Real.exp_pos _) _).le k hk (l/L) hc
    have ht' : l/L*L/(l*μ) = L^40 := by
      rw [div_mul_cancel₀ _ hp.ne']
      unfold μ
      field_simp
    dsimp only at hh
    rw [ht'] at hh
    exact hh.1 1 one_pos M hM G hG t ht
  · intro k hk t
    have hx : A₀ + δ ≤ l*k := by
      have hb := mul_le_mul hlo hk (by norm_num) hl.le
      linarith only [hb,hA,show δ ≤ A₀/2 from min_le_right _ _]
    exact hs F hf δ hd (l*k) hx 0 le_rfl t

theorem realized (ha : 0 < α) (h1 : α < 1) :
    ∃ Z > 0, ∃ F : Front, ∃ hf : Thin α F, ∃ C > 0, ∃ U > 0, ∃ κ₂ c A,
    ∃ D : SpectralBounds.RateData α κ₂ (critical ha h1 hf 0) c A
      (branchRate ha h1 hf (le_refl 0)),
    ∀ᶠ L : ℝ in atTop, Ready ha h1 hf Z C U L (D.frequency (L^40)⁻¹) (L^40)⁻¹ (L^40) := by
  obtain ⟨e,he,Z,hZ,hh⟩ := ready ha h1
  obtain ⟨F,hf,hF,κ₂,c,A,D⟩ := EvolutionFrozen.physical_inputs ha h1 he
  obtain ⟨C,hC,U,hU,hu⟩ := hh F hf hF
  exact ⟨Z,hZ,F,hf,C,hC,U,hU,κ₂,c,A,D,hu κ₂ c A D⟩

variable (w : Ready ha h1 hf Z C U L l μ T)
include w

/-- Equality at k = 1 is on the unsplit side. -/
theorem fundamental (G : ℝ → Pair F) :
    select ha h1 hf l 1 μ T G =
      EvolutionFrozen.forward F (input ha h1 (le_refl 0) l) T 1 G := by
  rw [select,mul_one,w.fundamental]
  exact EvolutionFrozen.at_equality (by
    rw [show (input ha h1 (le_refl 0) l).κ = l from ite_eq_left w.weight]) _ _ _

theorem stable (hk : 7/2 ≤ k) :
    branchRate ha h1 hf (le_refl 0) (l*k) = 0 := by
  have hA := (critical_spec ha h1 hf (le_refl 0)).pos
  have he : critical ha h1 hf 0 ≤ l*k := by
    linarith only [hA,mul_le_mul w.lower hk (by norm_num) w.weight.le]
  exact ite_eq_right (fun h => (not_lt.mpr he) h.2)

theorem high_formula (hk : 7/2 ≤ k) (G : ℝ → Pair F) :
    select ha h1 hf l k μ T G =
      EvolutionFrozen.forward F (input ha h1 (le_refl 0) (l*k)) T 1 G := by
  rw [select,stable w hk,solution,mul_zero,ite_eq_right (not_lt.mpr (mul_pos w.weight w.pos).le)]

omit w in
theorem input_eq (ha : 0 < α) (h1 : α < 1) (hl : 0 < l) (hk : 0 < k) :
    (input ha h1 (le_refl 0) (l*k)).κ = l*k := ite_eq_left (mul_pos hl hk)

theorem radius_bounds (hs : s ∈ Icc (-T) 0) :
    radius (l*μ) 1 s ≤ 1 ∧
    1 ≤ Real.exp (critical ha h1 hf 0) * radius (l*μ) 1 s := by
  rw [radius,one_mul,← Real.exp_add]
  have ht : l*μ*T = l := by rw [mul_assoc,w.product,mul_one]
  have hh := mul_pos w.weight w.pos
  exact ⟨Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hh.le hs.2),
    Real.one_le_exp_iff.mpr (by linarith only [ht,w.upper,mul_le_mul_of_nonneg_left hs.1 hh.le])⟩

/-- N and z denote the varying and the vertically constant summands. -/
structure Input (l T k r₀ V : ℝ) (N : ℝ → Jet (both F) 1) (z : ℝ → ℂ) : Prop where
  level : 0 ≤ V
  graph : IntervalIntegrable N volume (-T) 0
  scalar : IntervalIntegrable z volume (-T) 0
  bound : ∀ t ∈ Icc (-T) 0, Real.exp (rho l T t*k) *
    (weightedNorm (phi F) (N t) + min 1 k * ‖z t‖) ≤ r₀^2 * V

def size (A l k : ℝ) :=
  if k ≤ 7/2 then 14*A+2 else (2+(l*k)⁻¹)*(l*k)

def forcing (l k : ℝ) (N : ℝ → Jet (both F) 1) (z : ℝ → ℂ) :=
  force (fun _ => l) k N z

omit w in
theorem high_source (hl : 0 < l) (hk : 7/2 ≤ k) (u : Input l T k r₀ V N z)
    (hs : s ∈ Icc (-T) 0) :
    Real.exp (rho l T s*k) * ‖forcing l k N z s‖ ≤ r₀^2 * V * l * k := by
  have hk' : 1 ≤ k := by linarith
  have hk₀ := zero_le_one.trans hk'
  have hn : Real.exp (rho l T s*k) * (weightedNorm (phi F) (N s) + ‖constant F (z s)‖)
      ≤ r₀^2*V := by
    simpa only [constant_norm,min_eq_left hk',one_mul] using u.bound s hs
  rw [forcing,force,GraphDuhamel.source_norm (κ := fun _ => l*k) (u := s)
    (mul_nonneg hl.le hk₀),Pi.add_apply,mul_comm (r₀^2 * V)]
  exact GraphDuhamel.source_late hk₀ le_rfl hl.le hn

theorem source (hk : 0 < k) (u : Input l T k r₀ V N z) :
    let A := critical ha h1 hf 0
    Source (l*k) (l*μ) 1 T (size A l k * Real.exp A * (r₀^2 * V))
      (forcing l k N z) := by
  intro A
  have hT := neg_nonpos.mpr w.time.le
  have hm := StripLinearLow.force_measurable (k := k) (continuousOn_const (c := l))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp u.graph).aestronglyMeasurable
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp u.scalar).aestronglyMeasurable
  have hv := u.level
  have hl := w.weight
  have hA : 0 < A := hl.trans_le w.upper
  refine ⟨hm,Eventually.of_forall ?_⟩
  intro t ht
  have hp := (FirstAnalytic.bounds hl w.time ht).1
  have he := Real.one_le_exp_iff.mpr (mul_nonneg (show 0 ≤ rho l T t by linarith) hk.le)
  have hz : 0 ≤ size A l k := by unfold size; split <;> positivity
  have hs : starNorm (l*k) (forcing l k N z t) ≤ size A l k * (r₀^2*V) := by
    unfold size
    split
    next h =>
      have hi := (norm_nonneg _).trans (GraphDuhamel.iota_le_weighted (N t))
      have h0 := add_nonneg hi (mul_nonneg (le_min zero_le_one hk.le) (norm_nonneg (z t)))
      have hb := (le_mul_of_one_le_left h0 he).trans (u.bound t ht)
      exact (StripLinearLow.star_late ⟨hk,h⟩ hl w.upper (lam := fun _ => l) (t := t)
        hl.le (by linarith)).trans (mul_le_mul_of_nonneg_left hb (by positivity))
    next h =>
      have hb := (le_mul_of_one_le_left (norm_nonneg _) he).trans (high_source hl (le_of_not_ge h) u ht)
      exact (EvolutionFrozen.starNorm_upper (mul_pos hl hk) _).trans
        ((mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring))
  exact hs.trans ((le_mul_of_one_le_right (by positivity : 0 ≤ size A l k * (r₀^2*V))
    (radius_bounds w ht).2).trans_eq (by ring))

def lowCost (A : ℝ) := Real.exp (A*(7/2)) * ((14*A+2) * Real.exp A) / 4

theorem low (hk : k ∈ Ioc 0 (7/2)) (u : Input l T k r₀ V N z)
    (hs : s ∈ Icc (-T) 0) :
    Real.exp (rho l T s*k) * ‖select ha h1 hf l k μ T (forcing l k N z) s‖ ≤
      lowCost (critical ha h1 hf 0) * budget Z k μ L * (r₀^2 * V) := by
  let A := critical ha h1 hf 0
  have hv := u.level
  have hA : 0 < A := w.weight.trans_le w.upper
  have hm : 0 ≤ size A l k * Real.exp A * (r₀^2 * V) := by
    rw [size,ite_eq_left hk.2]
    positivity
  have hX := w.low k hk _ hm _ (source w hk.1 u) s hs
  have hb := zero_le_one.trans (w.budget k)
  have he : Real.exp (rho l T s*k) ≤ Real.exp (A*(7/2)) := by
    have ht := (FirstAnalytic.bounds w.weight w.time hs).2
    have hu : rho l T s ≤ A := by linarith only [ht,w.upper,hA,w.weight]
    exact Real.exp_le_exp.mpr (mul_le_mul hu hk.2 hk.1.le hA.le)
  have hj := hX.trans (mul_le_of_le_one_right (by positivity) (radius_bounds w hs).1)
  rw [size,ite_eq_left hk.2] at hj
  refine (mul_le_mul he hj (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
  unfold lowCost A
  ring

theorem high (hk : 7/2 ≤ k) (u : Input l T k r₀ V N z)
    (hs : s ∈ Icc (-T) 0) :
    Real.exp (rho l T s*k) * ‖select ha h1 hf l k μ T (forcing l k N z) s‖ ≤
      32*C*T*(r₀^2*V) := by
  have hk' : 0 < k := by linarith
  have hc := w.group
  have hv := u.level
  let P := input ha h1 (le_refl 0) (l*k)
  have hv' := source w hk' u
  have he : P.κ = l*k := input_eq ha h1 w.weight hk'
  rw [← he] at hv'
  have hi := hv'.interval s 1 (left_mem_Icc.mpr (neg_nonpos.mpr w.time.le)) hs
  rw [high_formula w hk,EvolutionFrozen.forward]
  refine (FirstAnalytic.absorb (M := C*(r₀^2*V)) w.weight hk'.le w.time hs
    (by positivity) hi ?_).trans_eq (by ring)
  intro t ht
  have ht' : t ∈ Icc (-T) 0 := ⟨ht.1,ht.2.trans hs.2⟩
  change Real.exp (rho l T t*k) * ‖S F P (s-t) (forcing l k N z t)‖ ≤ _
  refine (mul_le_mul_of_nonneg_left ((S F P (s-t)).le_of_opNorm_le (w.high k hk (s-t)) _)
    (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (high_source w.weight hk u ht') hc.le).trans_eq ?_
  ring

def coeff (A C : ℝ) := Real.sqrt 2 * max (lowCost A) (32*C)

theorem positive (hk : 0 < k) (hr : 0 < r₀) (u : Input l T k r₀ V N z) :
    let X := select ha h1 hf l k μ T (forcing l k N z)
    ∃ f : ℝ → Jet (both F) 1,
      GraphFront.Solution F 1 ha h1 (fun _ => l*k) (fun _ => 0)
        (N + fun t => constant F (z t)) (-T) 0 (-T) (f (-T)) f ∧
      ContinuousOn f (Icc (-T) 0) ∧
      EqOn (fun t => iota F 1 (f t)) X (Icc (-T) 0) ∧
      ‖f (-T)‖ ≤ U * ‖iota F 1 (f (-T))‖ ∧
      fv l T k r₀ f ≤ coeff (critical ha h1 hf 0) C *
        StripLinearHigh.rate Z k μ L T * r₀ * V := by
  intro X
  let P := input ha h1 (le_refl 0) (l*k)
  let A := critical ha h1 hf 0
  let τ := branchRate ha h1 hf (le_refl 0) (l*k)
  have hκ : P.κ = l*k := input_eq ha h1 w.weight hk
  obtain ⟨x,hx,hb⟩ := FirstTrace.initial ha h1 hf (T := T) w.control w.weight hk
    w.pos.le (forcing l k N z)
  change iota F 1 x = X (-T) at hx
  change ‖x‖ ≤ U * ‖X (-T)‖ at hb
  have hsrc := source w hk u
  rw [← hκ] at hsrc
  have hsol := EvolutionFrozen.solution_solves hsrc w.time.le (modes F P) τ

  have he : GraphEnergy.generator F ha h1 (l*k) 0 =
      (WeightedConjugacy.block F P).restrictScalars ℝ := by
    rw [GraphEnergy.generator,dite_eq_left ⟨mul_pos w.weight hk,le_rfl⟩]
    exact congrArg (fun p => (WeightedConjugacy.block F p).restrictScalars ℝ)
      (HyperplaneGrowth.input_eq ⟨α,l*k,0,ha,h1,mul_pos w.weight hk,le_rfl⟩).symm
  have hsol' : GraphExistence.Solves (fun _ => GraphEnergy.generator F ha h1 (l*k) 0)
      (forcing l k N z) (-T) 0 (-T) (iota F 1 x) X := by
    rw [he,hx]
    exact hsol
  have ht := neg_nonpos.mpr w.time.le
  obtain ⟨f,hf',hc,hi⟩ := GraphEnergy.graph_of_energy
    (κ := fun _ => l*k) (B := fun _ => 0) (hα := ha) (h1 := h1)
    (fun _ _ => mul_pos w.weight hk) continuousOn_const (fun _ _ => le_rfl)
    continuousOn_const (source_input u.graph u.scalar) (left_mem_Icc.mpr ht) hsol'
  refine ⟨f,by rw [hf'.2.1]; exact hf',hc,fun _ hs => (hi _ hs).1,?_,?_⟩
  · rw [hf'.2.1,hx]
    exact hb
  have : Nonempty (Icc (-T) (0:ℝ)) := ⟨⟨0,ht,le_rfl⟩⟩
  apply ciSup_le
  intro t
  have hv := u.level
  rw [div_le_iff₀ hr,(hi _ t.property).2.2,mul_left_comm]

  unfold coeff StripLinearHigh.rate
  split
  next h =>
    have hcost := mul_le_mul_of_nonneg_right (le_max_left (lowCost A) (32*C))
      (zero_le_one.trans (w.budget k))
    exact (mul_le_mul_of_nonneg_left
      ((low w ⟨hk,h⟩ u t.property).trans (mul_le_mul_of_nonneg_right hcost (by positivity)))
      (Real.sqrt_nonneg _)).trans_eq (by ring)
  next h =>
    have hcost := mul_le_mul_of_nonneg_right (le_max_right (lowCost A) (32*C)) w.time.le
    exact (mul_le_mul_of_nonneg_left
      ((high w (le_of_not_ge h) u t.property).trans
        (mul_le_mul_of_nonneg_right hcost (by positivity)))
      (Real.sqrt_nonneg _)).trans_eq (by ring)

/-- The three scalar controls in (st:lin1). -/
structure Raw (l T k r₀ μ V V₀ V₁ : ℝ) (N : ℝ → Jet (both F) 1) (z : ℝ → ℂ) : Prop where
  v : 0 ≤ V
  v₀ : 0 ≤ V₀
  v₁ : 0 ≤ V₁
  measurable : AEStronglyMeasurable N (volume.restrict (Icc (-T) 0))
  scalar : AEStronglyMeasurable z (volume.restrict (Icc (-T) 0))
  bound : ∀ t ∈ Icc (-T) 0, Real.exp (rho l T t*k) *
    (weightedNorm (phi F) (N t) + min 1 k * ‖z t‖) ≤ r₀^2 * V
  zero : ∀ t ∈ Icc (-T) 0, Real.exp (rho l T t*k) *
    (‖VerticalJet.coord (both F) 1 0 (N t)‖ + min 1 k * ‖z t‖) ≤ r₀^2 * (μ^3)⁻¹ * V₀
  first : ∀ t ∈ Icc (-T) 0, Real.exp (rho l T t*k) *
    ‖VerticalJet.coord (both F) 1 1 (N t)‖ ≤ r₀^2 * (μ^5)⁻¹ * V₁

variable {V₀ V₁ : ℝ}

omit w in
theorem Raw.input (hl : 0 < l) (hT : 0 < T) (hk : 0 < k)
    (u : Raw l T k r₀ μ V V₀ V₁ N z) : Input l T k r₀ V N z := by
  let K := r₀^2 * (μ^3)⁻¹ * V₀ + r₀^2 * (μ^5)⁻¹ * V₁
  have hm := lt_min (one_pos : (0:ℝ)<1) hk
  have he : ∀ᵐ t ∂volume.restrict (Icc (-T) 0), ‖N t‖ + min 1 k*‖z t‖ ≤ K := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hp := (FirstAnalytic.bounds hl hT ht).1
    have hx := Real.one_le_exp_iff.mpr (mul_nonneg (show 0 ≤ rho l T t by linarith) hk.le)
    refine (le_mul_of_one_le_left (by positivity) hx).trans ?_
    rw [VerticalJet.norm_eq_sum,Fin.sum_univ_two,add_right_comm,mul_add]
    exact add_le_add (u.zero _ ht) (u.first _ ht)
  refine ⟨u.v,?_,?_,u.bound⟩
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le (neg_nonpos.mpr hT.le)]
    refine (integrableOn_const (C := K) measure_Icc_lt_top.ne).mono' u.measurable ?_
    filter_upwards [he] with t ht using (le_add_of_nonneg_right (by positivity)).trans ht
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le (neg_nonpos.mpr hT.le)]
    refine (integrableOn_const (C := K/min 1 k) measure_Icc_lt_top.ne).mono' u.scalar ?_
    filter_upwards [he] with t ht
    rw [le_div_iff₀ hm,mul_comm]
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans ht

omit w in
theorem Raw.reflect (u : Raw l T k r₀ μ V V₀ V₁ N z) :
    Raw l T k r₀ μ V V₀ V₁ (StripLinearHigh.reflect N) (StripLinearHigh.scalar z) := by
  refine ⟨u.v,u.v₀,u.v₁,(GraphNegative.jet (both F) 1).continuous.comp_aestronglyMeasurable
    u.measurable,Complex.conjCLE.continuous.comp_aestronglyMeasurable u.scalar,?_,?_,?_⟩
  · simpa only [StripLinearHigh.reflect,StripLinearHigh.scalar,StripLinearHigh.norm_jet,Complex.norm_conj] using u.bound
  · simpa only [StripLinearHigh.reflect,StripLinearHigh.scalar,GraphNegative.coord_jet,norm_star,Complex.norm_conj] using u.zero
  simpa only [StripLinearHigh.reflect,GraphNegative.coord_jet,norm_star] using u.first

/-- The zero output is imposed on the assembled forcing. -/
def energy (ha : 0 < α) (h1 : α < 1) (hf : Thin α F) (l k μ T : ℝ)
    (N : ℝ → Jet (both F) 1) (z : ℝ → ℂ) : ℝ → Pair F :=
  if k = 0 then 0
  else if 0 < k then select ha h1 hf l k μ T (forcing l k N z)
  else fun t => GraphNegative.pair F
    (select ha h1 hf l |k| μ T (forcing l |k| (reflect N) (scalar z)) t)

omit w in
theorem energy_zero (N : ℝ → Jet (both F) 1) (z : ℝ → ℂ) :
    energy ha h1 hf l 0 μ T N z = 0 := ite_eq_left rfl

omit w in
theorem forcing_zero (N : ℝ → Jet (both F) 1) (z : ℝ → ℂ) : forcing l 0 N z = 0 := by
  funext t
  simp [forcing,force,GraphEnergy.source]

omit w in
theorem reverse (hk : k < 0) (hl : 0 < l)
    (hu : GraphFront.Solution F 1 ha h1 (fun _ => l*|k|) (fun _ => 0)
      (reflect N + fun t => constant F (scalar z t)) (-T) 0 (-T) (f (-T)) f) :
    StripLinearHigh.Equation ha h1 k (-T) (fun _ => l) (fun _ => 0) N z (reflect f) := by
  let c : GraphContinuity.Coeff (l*|k|) (l*|k|) (-T) 0 :=
    { κ := fun _ => l*|k|
      B := fun _ => 0
      positive := mul_pos hl (abs_pos.mpr hk.ne)
      contκ := continuousOn_const
      contB := continuousOn_const
      inside := fun _ _ => ⟨⟨le_rfl,le_rfl⟩,le_rfl,(mul_pos hl (abs_pos.mpr hk.ne)).le⟩ }
  have he := (GraphNegative.graph_iff c ha h1
    (reflect N + fun t => constant F (scalar z t)) (-T) (f (-T)) f).mp hu
  simp only [Pi.add_apply,reflect,scalar,map_add (GraphNegative.jet (both F) 1),
    StripLinearHigh.constant_jet,GraphNegative.jet_involutive _ _ _,starRingEnd_self_apply] at he
  rw [StripLinearHigh.Equation,ite_eq_right (not_lt.mpr hk.le)]
  exact he

/-- The split initial correction lies on the real growing line. The
bracket with the decaying mode is purely imaginary, so division by
2 i τ creates no phase. -/
theorem initial_real
    (hg : ∀ t ∈ Icc (-T) 0, GraphSymmetry.reflect F (G t) = G t) :
    GraphSymmetry.reflect F (select ha h1 hf l k μ T G (-T)) =
      select ha h1 hf l k μ T G (-T) := by
  let P := input ha h1 (le_refl 0) (l*k)
  let τ := branchRate ha h1 hf (le_refl 0) (l*k)
  let p := modes F P
  let r := Dispersion.regime ha h1 (le_refl 0) (l*k)
  have h0 := mul_pos w.weight w.pos
  change GraphSymmetry.reflect F (solution F P p τ (l*μ) T G (-T)) =
    solution F P p τ (l*μ) T G (-T)
  by_cases h : l*μ < P.κ*τ
  · have hp := EvolutionComparison.strict_mode ha h1 hf (x := l*k) (le_refl 0) h0.le h
    have ht := pos_of_mul_pos_right (h0.trans h) P.hk.le
    have hm (t : ℝ) := GraphSymmetry.mode_fixed (r := r) hp t
    have hi (t : ℝ) (ht' : t ∈ Icc (-T) 0) :
        conj (FirstTrace.scalar F P p τ T G t) = FirstTrace.scalar F P p τ T G t := by
      have hh := GraphSymmetry.bracket_imaginary F (hm (-τ)) (hg t ht')
      rw [Indefinite.bracket_pair] at hh
      have he : conj (WeightedGroup.bracket F (ModeScale.eigenmode F p (-τ) Complex.I) (G t)) =
          -WeightedGroup.bracket F (ModeScale.eigenmode F p (-τ) Complex.I) (G t) := hh
      rw [FirstTrace.scalar,map_mul,Complex.conj_ofReal,WeightedGroup.coeff_bracket F p ht.ne',
        map_div₀,he,map_mul,map_mul,Complex.conj_I,Complex.conj_ofReal,map_ofNat,mul_neg,
        neg_mul,neg_div_neg_eq]

    have he : conj (∫ t in -T..0, FirstTrace.scalar F P p τ T G t) =
        ∫ t in -T..0, FirstTrace.scalar F P p τ T G t := by
      rw [intervalIntegral.integral_of_le (neg_nonpos.mpr w.time.le),← integral_conj]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht' => hi t (Ioc_subset_Icc_self ht')
    rw [solution,ite_eq_left h,FirstTrace.split_initial hp,GraphSymmetry.reflect_smul,
      map_neg,he,hm τ]
  rw [EvolutionFrozen.solution_initial (le_of_not_gt h),map_zero]

theorem odd (hk : 0 < k) (u : Input l T k r₀ V N z)
    (hi : EqOn (fun t => iota F 1 (f t))
      (select ha h1 hf l k μ T (forcing l k N z)) (Icc (-T) 0))
    (hN : ∀ t ∈ Icc (-T) 0, ∀ x ∈ both F,
      GraphEnergy.toFun F 1 (N t + constant F (z t)) (-x) =
        conj (GraphEnergy.toFun F 1 (N t + constant F (z t)) x)) :
    ∀ t ∈ Icc (-T) 0, ∀ x ∈ both F,
      GraphEnergy.toFun F 1 (f t) (-x) = -conj (GraphEnergy.toFun F 1 (f t) x) := by
  let P := input ha h1 (le_refl 0) (l*k)
  let X := select ha h1 hf l k μ T (forcing l k N z)
  let c : GraphContinuity.Coeff (l*k) (l*k) (-T) 0 :=
    { κ := fun _ => l*k
      B := fun _ => 0
      positive := mul_pos w.weight hk
      contκ := continuousOn_const
      contB := continuousOn_const
      inside := fun _ _ => ⟨⟨le_rfl,le_rfl⟩,le_rfl,(mul_pos w.weight hk).le⟩ }
  have hg (t : ℝ) (ht : t ∈ Icc (-T) 0) : GraphSymmetry.reflect F (forcing l k N z t) =
      forcing l k N z t := (GraphSymmetry.fixed_iff F _).mpr
        (GraphSymmetry.source_real F 1 (fun _ => l*k) (N + fun t => constant F (z t)) t (hN t ht))

  have hX : GraphExistence.Solves (fun t => GraphEnergy.generator F ha h1 (c.κ t) (c.B t))
      (forcing l k N z) (-T) 0 (-T) (X (-T)) X := by
    have hκ : P.κ = l*k := input_eq ha h1 w.weight hk
    have hsrc := source w hk u
    rw [← hκ] at hsrc
    have he : GraphEnergy.generator F ha h1 (l*k) 0 =
        (WeightedConjugacy.block F P).restrictScalars ℝ := by
      rw [GraphEnergy.generator,dite_eq_left ⟨mul_pos w.weight hk,le_rfl⟩]
      exact congrArg (fun p => (WeightedConjugacy.block F p).restrictScalars ℝ)
        (HyperplaneGrowth.input_eq ⟨α,l*k,0,ha,h1,mul_pos w.weight hk,le_rfl⟩).symm
    change GraphExistence.Solves (fun _ => GraphEnergy.generator F ha h1 (l*k) 0) _ _ _ _ _ _
    rw [he]
    exact EvolutionFrozen.solution_solves hsrc w.time.le (modes F P)
      (branchRate ha h1 hf (le_refl 0) (l*k))
  have ht := neg_nonpos.mpr w.time.le
  have hint := GraphEnergy.source_integrable (κ := fun _ => l*k) ht continuousOn_const
    (source_input u.graph u.scalar)
  intro t ht'
  rw [← GraphSymmetry.graph_iff,← GraphSymmetry.fixed_iff,show iota F 1 (f t) = X t from hi ht']
  exact GraphSymmetry.invariant (c := c) (left_mem_Icc.mpr ht) (initial_real w hg) hint
    ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hg)) hX t ht'

section Difference
variable {N' : ℝ → Jet (both F) 1} {z' : ℝ → ℂ} {W W₀ W₁ : ℝ}

omit w in
theorem forcing_sub :
    forcing l k (N - N') (z - z') = forcing l k N z - forcing l k N' z' := by
  funext t
  simp only [forcing,force,GraphEnergy.source,Pi.sub_apply,Pi.add_apply,
    map_sub,map_add,smul_add,smul_sub]
  abel

theorem select_sub (hk : 0 < k) (hs : s ∈ Icc (-T) 0)
    (u : Input l T k r₀ V N z) (u' : Input l T k r₀ W N' z') :
    select ha h1 hf l k μ T (forcing l k (N-N') (z-z')) s =
      select ha h1 hf l k μ T (forcing l k N z) s -
        select ha h1 hf l k μ T (forcing l k N' z') s := by
  have h := source w hk u
  have h' := source w hk u'
  rw [← input_eq ha h1 w.weight hk] at h h'
  rw [forcing_sub]
  exact EvolutionFrozen.solution_sub h h' hs _ _

/-- Subtraction commutes with the selected path at every time.
Integrability of each Duhamel summand precedes this identity. -/
theorem energy_sub (hs : s ∈ Icc (-T) 0)
    (u : Raw l T |k| r₀ μ V V₀ V₁ N z) (u' : Raw l T |k| r₀ μ W W₀ W₁ N' z') :
    energy ha h1 hf l k μ T (N-N') (z-z') s =
      energy ha h1 hf l k μ T N z s - energy ha h1 hf l k μ T N' z' s := by
  by_cases he : k = 0
  · subst k
    simp [energy_zero]
  have hp := abs_pos.mpr he
  unfold energy
  simp only [ite_eq_right he]
  split
  next hk =>
    rw [abs_of_pos hk] at u u'
    exact select_sub w hk hs (u.input w.weight w.time hk) (u'.input w.weight w.time hk)
  have hN : reflect (N-N') = reflect N - reflect N' := by
    funext t; simp only [reflect,Pi.sub_apply,map_sub]
  have hz : scalar (z-z') = scalar z - scalar z' := by
    funext t; simp only [scalar,Pi.sub_apply,map_sub]
  dsimp only
  rw [hN,hz,select_sub w hp hs (u.reflect.input w.weight w.time hp)
    (u'.reflect.input w.weight w.time hp),map_sub]

omit w in
theorem energy_conj (hk : 0 < k) :
    energy ha h1 hf l (-k) μ T (reflect N) (scalar z) s =
      GraphNegative.pair F (energy ha h1 hf l k μ T N z s) := by
  have h₁ : reflect (reflect N) = N := funext fun _ => GraphNegative.jet_involutive _ _ _
  have h₂ : scalar (scalar z) = z := by
    funext t; simp only [scalar,starRingEnd_self_apply]
  have hn : -k < 0 := neg_neg_of_pos hk
  rw [energy,energy,ite_eq_right hn.ne,ite_eq_right (not_lt.mpr hn.le),
    ite_eq_right hk.ne',ite_eq_left hk,abs_neg,abs_of_pos hk,h₁,h₂]

omit w in
theorem graph_conj {f' : ℝ → Jet (both F) 1} (hk : 0 < k)
    (hi : EqOn (fun t => iota F 1 (f t)) (energy ha h1 hf l k μ T N z) (Icc (-T) 0))
    (hi' : EqOn (fun t => iota F 1 (f' t))
      (energy ha h1 hf l (-k) μ T (reflect N) (scalar z)) (Icc (-T) 0)) :
    EqOn f' (reflect f) (Icc (-T) 0) := by
  intro t ht
  apply GraphEnergy.iota_injective F 1
  refine (hi' ht).trans ?_
  rw [energy_conj hk,reflect,GraphNegative.iota_jet]
  exact congrArg (GraphNegative.pair F) (hi ht).symm

end Difference

def freq (m : ℕ) (j : ℤ) := (j:ℝ) / (m:ℝ)

theorem initial_zero (hk : 7/2 ≤ |k|) :
    energy ha h1 hf l k μ T N z (-T) = 0 := by
  have h (p : ℝ) (hp : 7/2 ≤ p) (g : ℝ → Pair F) :
      select ha h1 hf l p μ T g (-T) = 0 := by
    rw [high_formula w hp,EvolutionFrozen.forward,intervalIntegral.integral_same]
  unfold energy
  split
  · rfl
  split
  next hp =>
    rw [abs_of_pos hp] at hk
    exact h k hk _
  dsimp only
  rw [h |k| hk,map_zero]

/-- Only finitely many modes can require an initial correction. -/
theorem finite_trace {m : ℕ} (hm : 0 < m)
    {N : ℤ → ℝ → Jet (both F) 1} {z : ℤ → ℝ → ℂ} {f : ℤ → ℝ → Jet (both F) 1}
    (h : ∀ j, EqOn (fun t => iota F 1 (f j t))
      (energy ha h1 hf l (freq m j) μ T (N j) (z j)) (Icc (-T) 0)) :
    (Function.support fun j => f j (-T)).Finite := by
  refine (Set.finite_Icc (-(4*(m:ℤ))) (4*(m:ℤ))).subset ?_
  intro j hj
  have hh : |freq m j| < 7/2 := by
    by_contra! he
    apply hj
    apply GraphEnergy.iota_injective F 1
    exact (h j (left_mem_Icc.mpr (neg_nonpos.mpr w.time.le))).trans
      ((initial_zero w he).trans (map_zero _).symm)
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  rw [freq,abs_div,abs_of_pos hp,div_lt_iff₀ hp] at hh
  have hu : |(j:ℝ)| ≤ 4 * m := by linarith
  have hu' : |j| ≤ 4 * (m:ℤ) := by exact_mod_cast hu
  exact abs_le.mp hu'

open Gsqg.FirstLinearSplit (fi)
open Gsqg.StripLinearSplit (val Graph)

variable {D : ℝ}

/-- The two graph estimates at fixed scales. The single constant D
will be chosen before L, k and the three source controls. -/
def Vertical (ha : 0 < α) (h1 : α < 1) (F : Front) (D U L l μ T : ℝ) : Prop :=
  ∀ k r₀ V₀ V₁ : ℝ, 0 < r₀ →
    ∀ f N : ℝ → Jet (both F) 1, ∀ z : ℝ → ℂ,
    Graph ha h1 k (-T) (fun _ => l) (fun _ => 0) f N z →
    ‖f (-T)‖ ≤ U * ‖iota F 1 (f (-T))‖ → 0 ≤ V₀ → 0 ≤ V₁ →
    (∀ t ∈ Icc (-T) 0, Real.exp (rho l T t*k)*(val 0 (N t) + min 1 k*‖z t‖) ≤
      r₀^2*(μ^3)⁻¹*V₀) →
    (∀ t ∈ Icc (-T) 0, Real.exp (rho l T t*k)*val 1 (N t) ≤ r₀^2*(μ^5)⁻¹*V₁) →
    fi l T k r₀ μ 0 f ≤ μ*fv l T k r₀ f + D*T*r₀*V₀ ∧
    fi l T k r₀ μ 1 f ≤ L^2*μ*(fv l T k r₀ f + fi l T k r₀ μ 0 f) + D*T*r₀*V₁

omit w in
theorem uniform (ha : 0 < α) (h1 : α < 1) :
    ∃ e > 0, ∃ Z > 0, ∀ F : Front, ∀ hf : Thin α F, F.ε ≤ e →
    ∃ C > 0, ∃ U > 0, ∃ D > 0, ∀ κ₂ c A,
    ∀ R : SpectralBounds.RateData α κ₂ (critical ha h1 hf 0) c A
      (branchRate ha h1 hf (le_refl 0)),
    ∀ᶠ L : ℝ in atTop,
      let μ := (L^40)⁻¹
      let l := R.frequency μ
      Ready ha h1 hf Z C U L l μ (L^40) ∧ Vertical ha h1 F D U L l μ (L^40) := by
  obtain ⟨e,he,Z,hZ,hh⟩ := ready ha h1
  refine ⟨e,he,Z,hZ,?_⟩
  intro F hf hF
  obtain ⟨C,hC,U,hU,hu⟩ := hh F hf hF
  obtain ⟨D,hD,hd⟩ := FirstLinearSplit.uniform (F := F) ha h1
    (critical_spec ha h1 hf (le_refl 0)).pos U
  refine ⟨C,hC,U,hU,D,hD,?_⟩
  intro κ₂ c A R
  filter_upwards [hu κ₂ c A R,hd] with L hw hv
  exact ⟨hw,hv _ ⟨hw.lower,hw.upper⟩⟩

structure Bounds (C D Z L l μ T k r₀ V V₀ V₁ : ℝ)
    (f : ℝ → Jet (both F) 1) : Prop where
  energy : fv l T k r₀ f ≤ C * StripLinearHigh.rate Z k μ L T * r₀ * V
  zero : fi l T k r₀ μ 0 f ≤ μ * fv l T k r₀ f + D*T*r₀*V₀
  first : fi l T k r₀ μ 1 f ≤ L^2*μ*(fv l T k r₀ f + fi l T k r₀ μ 0 f) + D*T*r₀*V₁

omit w in
theorem Bounds.reflect (hb : Bounds C D Z L l μ T k r₀ V V₀ V₁ f) :
    Bounds C D Z L l μ T k r₀ V V₀ V₁ (StripLinearHigh.reflect f) := by
  constructor
  · simpa only [FirstLinearSplit.fv_reflect] using hb.energy
  · simpa only [FirstLinearSplit.fi_reflect,FirstLinearSplit.fv_reflect] using hb.zero
  simpa only [FirstLinearSplit.fi_reflect,FirstLinearSplit.fv_reflect] using hb.first

theorem positive_bounds (hD : Vertical ha h1 F D U L l μ T)
    (hk : 0 < k) (hr : 0 < r₀) (u : Raw l T k r₀ μ V V₀ V₁ N z) :
    let X := select ha h1 hf l k μ T (forcing l k N z)
    ∃ f : ℝ → Jet (both F) 1,
      GraphFront.Solution F 1 ha h1 (fun _ => l*k) (fun _ => 0)
        (N + fun t => constant F (z t)) (-T) 0 (-T) (f (-T)) f ∧
      ContinuousOn f (Icc (-T) 0) ∧
      EqOn (fun t => iota F 1 (f t)) X (Icc (-T) 0) ∧
      Bounds (coeff (critical ha h1 hf 0) C) D Z L l μ T k r₀ V V₀ V₁ f := by
  have hg := u.input w.weight w.time hk
  obtain ⟨f,hf',hc,hi,hu,hv⟩ := positive w hk hr hg
  have g : Graph ha h1 k (-T) (fun _ => l) (fun _ => 0) f N z :=
    ⟨fun _ _ => w.weight,fun _ _ => le_rfl,continuousOn_const,continuousOn_const,
      hk,hg.graph,hg.scalar,hf'⟩
  obtain ⟨h₀,h₁⟩ := hD k r₀ V₀ V₁ hr f N z g hu u.v₀ u.v₁ u.zero u.first
  exact ⟨f,hf',hc,hi,hv,h₀,h₁⟩

/-- The three estimates of (st:lin1) at a signed nonzero frequency,
with a solution continuous on the closed physical interval. -/
theorem st_lin1 (hD : Vertical ha h1 F D U L l μ T)
    (hk : k ≠ 0) (hr : 0 < r₀) (u : Raw l T |k| r₀ μ V V₀ V₁ N z) :
    ∃ f : ℝ → Jet (both F) 1,
      StripLinearHigh.Equation ha h1 k (-T) (fun _ => l) (fun _ => 0) N z f ∧
      ContinuousOn f (Icc (-T) 0) ∧
      EqOn (fun t => iota F 1 (f t)) (energy ha h1 hf l k μ T N z) (Icc (-T) 0) ∧
      Bounds (coeff (critical ha h1 hf 0) C) D Z L l μ T |k| r₀ V V₀ V₁ f := by
  rcases lt_or_gt_of_ne hk with hn | hp
  · obtain ⟨f,hg,hc,hi,hb⟩ := positive_bounds w hD (abs_pos.mpr hk) hr u.reflect
    refine ⟨reflect f,reverse hn w.weight hg,
      (GraphNegative.jet (both F) 1).continuous.comp_continuousOn hc,?_,hb.reflect⟩
    intro t ht
    rw [energy,ite_eq_right hk,ite_eq_right (not_lt.mpr hn.le)]
    change iota F 1 (GraphNegative.jet (both F) 1 (f t)) = _
    rw [GraphNegative.iota_jet]
    exact congrArg (GraphNegative.pair F) (hi ht)
  · rw [abs_of_pos hp] at u ⊢
    obtain ⟨f,hg,hc,hi,hb⟩ := positive_bounds w hD hp hr u
    refine ⟨f,?_,hc,?_,hb⟩
    · rw [StripLinearHigh.Equation,ite_eq_left hp,abs_of_pos hp]
      exact hg
    rw [energy,ite_eq_right hk,ite_eq_left hp]
    exact hi

omit w in
/-- Uniqueness of the graph representing the selected energy path. -/
theorem unique {f' : ℝ → Jet (both F) 1}
    (h : EqOn (fun t => iota F 1 (f t)) G (Icc (-T) 0))
    (h' : EqOn (fun t => iota F 1 (f' t)) G (Icc (-T) 0)) :
    EqOn f f' (Icc (-T) 0) := fun _ ht =>
  GraphEnergy.iota_injective F 1 ((h ht).trans (h' ht).symm)



omit w in
theorem freq_ne {m : ℕ} (hm : 0 < m) {j : ℤ} (hj : j ≠ 0) : freq m j ≠ 0 :=
  div_ne_zero (by exact_mod_cast hj) (by positivity)

/-- One simultaneous family for the full lattice m⁻¹ℤ. No regularity
or norm hypothesis is placed on the assembled input at the zero output
frequency, whose solution is set to zero. -/
theorem lattice (hD : Vertical ha h1 F D U L l μ T) (hr : 0 < r₀)
    {m : ℕ} (hm : 0 < m)
    (N : ℤ → ℝ → Jet (both F) 1) (z : ℤ → ℝ → ℂ) (V V₀ V₁ : ℤ → ℝ)
    (hz : V 0 = 0 ∧ V₀ 0 = 0 ∧ V₁ 0 = 0)
    (hu : ∀ j : ℤ, j ≠ 0 → Raw l T |freq m j| r₀ μ (V j) (V₀ j) (V₁ j) (N j) (z j)) :
    ∃ f : ℤ → ℝ → Jet (both F) 1, f 0 = 0 ∧ ∀ j : ℤ,
      (j ≠ 0 → StripLinearHigh.Equation ha h1 (freq m j) (-T)
        (fun _ => l) (fun _ => 0) (N j) (z j) (f j)) ∧
      ContinuousOn (f j) (Icc (-T) 0) ∧
      EqOn (fun t => iota F 1 (f j t))
        (energy ha h1 hf l (freq m j) μ T (N j) (z j)) (Icc (-T) 0) ∧
      Bounds (coeff (critical ha h1 hf 0) C) D Z L l μ T |freq m j| r₀
        (V j) (V₀ j) (V₁ j) (f j) := by
  have hh (j : ℤ) : ∃ f : ℝ → Jet (both F) 1, (j = 0 → f = 0) ∧
      (j ≠ 0 → StripLinearHigh.Equation ha h1 (freq m j) (-T)
        (fun _ => l) (fun _ => 0) (N j) (z j) f) ∧
      ContinuousOn f (Icc (-T) 0) ∧
      EqOn (fun t => iota F 1 (f t))
        (energy ha h1 hf l (freq m j) μ T (N j) (z j)) (Icc (-T) 0) ∧
      Bounds (coeff (critical ha h1 hf 0) C) D Z L l μ T |freq m j| r₀
        (V j) (V₀ j) (V₁ j) f := by
    by_cases hj : j = 0
    · subst j
      refine ⟨0,fun _ => rfl,fun hj => (hj rfl).elim,continuousOn_const,?_,?_⟩
      · intro t _
        simp [freq,energy_zero]
      constructor <;> simp [FirstLinearSplit.fv_zero w.time.le,FirstLinearSplit.fi_zero w.time.le,
        hz.1,hz.2.1,hz.2.2]
    obtain ⟨f,hg,hf,hi,hb⟩ := st_lin1 w hD (freq_ne hm hj) hr (hu j hj)
    exact ⟨f,fun he => (hj he).elim,fun _ => hg,hf,hi,hb⟩
  choose f h using hh
  exact ⟨f,(h 0).1 rfl,fun j => (h j).2⟩

omit w in
/-- The actual first strip, with its rounded period count and powers
of L. All constants precede L and the choice of input coefficients. -/
theorem physical (ha : 0 < α) (h1 : α < 1) :
    ∃ Z > 0, ∃ F : Front, ∃ hf : Thin α F, ∃ C > 0, ∃ D > 0, ∃ κ₂ c A,
    ∃ R : SpectralBounds.RateData α κ₂ (critical ha h1 hf 0) c A
      (branchRate ha h1 hf (le_refl 0)),
    ∀ᶠ L : ℝ in atTop,
      let μ := (L^40)⁻¹
      let l := R.frequency μ
      let T := L^40
      let r₀ := (L^78)⁻¹
      let m := FirstScale.waveCount α L
      0 < m ∧ ∀ (N : ℤ → ℝ → Jet (both F) 1) (z : ℤ → ℝ → ℂ) (V V₀ V₁ : ℤ → ℝ),
        (V 0 = 0 ∧ V₀ 0 = 0 ∧ V₁ 0 = 0) →
        (∀ j : ℤ, j ≠ 0 → Raw l T |freq m j| r₀ μ (V j) (V₀ j) (V₁ j) (N j) (z j)) →
        ∃ f : ℤ → ℝ → Jet (both F) 1, f 0 = 0 ∧ (Function.support fun j => f j (-T)).Finite ∧
          ∀ j : ℤ,
            (j ≠ 0 → StripLinearHigh.Equation ha h1 (freq m j) (-T)
              (fun _ => l) (fun _ => 0) (N j) (z j) (f j)) ∧
            ContinuousOn (f j) (Icc (-T) 0) ∧
            EqOn (fun t => iota F 1 (f j t))
              (energy ha h1 hf l (freq m j) μ T (N j) (z j)) (Icc (-T) 0) ∧
            Bounds C D Z L l μ T |freq m j| r₀ (V j) (V₀ j) (V₁ j) (f j) := by
  obtain ⟨e,he,Z,hZ,hh⟩ := uniform ha h1
  obtain ⟨F,hf,hF,κ₂,c,A,R⟩ := EvolutionFrozen.physical_inputs ha h1 he
  obtain ⟨C,hC,U,_,D,hD,hu⟩ := hh F hf hF
  have hc : 0 < coeff (critical ha h1 hf 0) C :=
    mul_pos (by positivity) (lt_max_of_lt_right (by positivity))
  refine ⟨Z,hZ,F,hf,_,hc,D,hD,κ₂,c,A,R,?_⟩
  filter_upwards [hu κ₂ c A R,eventually_ge_atTop (2:ℝ)] with L hs hL
  intro μ l T r₀ m
  have hm : 0 < m := (FirstScale.first_amplitude_pos ha h1 hL hs.1.weight).1
  have hr : 0 < r₀ := inv_pos.mpr (pow_pos (zero_lt_one.trans_le hs.1.level) 78)
  refine ⟨hm,?_⟩
  intro N z V V₀ V₁ hz hv
  obtain ⟨f,hf₀,he⟩ := lattice hs.1 hs.2 hr hm N z V V₀ V₁ hz hv
  exact ⟨f,hf₀,finite_trace hs.1 hm (fun j => (he j).2.2.1),he⟩

end Gsqg.FirstLinear

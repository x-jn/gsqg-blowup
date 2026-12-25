module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Gsqg.EvolutionPhysical
public import Gsqg.EvolutionEstimates
public import Gsqg.EvolutionSource
public import Gsqg.GraphDuhamel

@[expose] public section

/-!
# The small and middle frequency energy estimate of st:lin

The component of the scalar vertical source in the singular slot is
exactly zero. We keep this cancellation before taking the star norm.
The output supremum will include the left constant extension and both
values at the joining time.
-/

noncomputable section
open MeasureTheory Set Filter
open Gsqg.Weighted (Front Pair H both)
open Gsqg.GraphEnergy (iota iota_norm source)
open Gsqg.GraphDuhamel (constant constant_value constant_norm iota_le iota_le_weighted)
open Gsqg.GraphFront (phi)
open Gsqg.GraphBounds (weightedNorm)
open Gsqg.EvolutionFrozen (radius radius_pos Source starNorm budget)
open Gsqg.VerticalJet (Jet)
open scoped Gsqg.GraphFront

namespace Gsqg.StripLinearLow

variable {F : Front} {Q a T CΛ k l m A R h r₀ ω c V W t : ℝ}
    {ρ lam B w₂ : ℝ → ℝ} {N f : ℝ → Jet (both F) 1} {z : ℝ → ℂ}

theorem constant_fst (z : ℂ) : (iota F 1 (constant F z)).fst = 0 := by
  apply Lp.ext
  filter_upwards [GraphEnergy.iota_coordinates F 1 (constant F z), Weighted.ae_plus F,
    Lp.coeFn_zero ℂ 2 (Weighted.μ F)] with y hy hmem hz
  have hp : y ∈ both F := Or.inl hmem
  have hm : -y ∈ both F := Or.inr (by simpa using hmem)
  rw [hy.1,hz,GraphEnergy.toFun,Compactness.rep_of_mem _ hp,
    Compactness.rep_of_mem _ hm,constant_value,constant_value]
  simp

theorem star_constant (l : ℝ) (z : ℂ) :
    starNorm l (iota F 1 (constant F z)) ≤ ‖z‖ := by
  rw [starNorm,constant_fst,norm_zero,mul_zero,zero_add]
  exact (WithLp.norm_snd_le (H F) _).trans ((iota_le _).trans_eq (constant_norm z))

/-- The source in energy variables including both parts of N. -/
def force (lam : ℝ → ℝ) (k : ℝ) (N : ℝ → Jet (both F) 1) (z : ℝ → ℂ) :=
  source F 1 (fun t => lam t*k) (N + fun t => constant F (z t))

theorem force_norm (hk : 0 ≤ lam t*k) :
    ‖force lam k N z t‖ ≤ lam t*k * (‖N t‖ + ‖z t‖) := by
  rw [force,GraphDuhamel.source_norm (κ := fun u => lam u*k) (u := t) hk,Pi.add_apply]
  exact mul_le_mul_of_nonneg_left ((iota_le _).trans
    ((norm_add_le _ _).trans_eq (by rw [constant_norm]))) hk

theorem star_smul (x : Pair F) (s : ℂ) (k : ℝ) :
    starNorm k (s • x) = ‖s‖ * starNorm k x := by
  change (1+k⁻¹) * ‖s • x.fst‖ + ‖s • x.snd‖ = _
  rw [norm_smul,norm_smul,starNorm]
  ring

/-- Cancellation of the factor (λ_f k)⁻¹ in the odd slot, and the
stronger min(1,k) on the constant input, including arbitrarily small k. -/
theorem star_late (hk : k ∈ Ioc 0 (7/2)) (hl : 0 < l) (hA : l ≤ A)
    (hp : 0 ≤ lam t) (hu : lam t ≤ 2*l) :
    starNorm (l*k) (force lam k N z t) ≤
      (14*A+2) * (weightedNorm (phi F) (N t) + min 1 k * ‖z t‖) := by
  have hA' := hl.trans_le hA
  have hκ := mul_pos hl hk.1
  have hs := mul_nonneg hp hk.1.le
  have ht : lam t*k ≤ 7*A :=
    (mul_le_mul (hu.trans (mul_le_mul_of_nonneg_left hA zero_le_two))
      hk.2 hk.1.le (by positivity)).trans_eq (by ring)
  have hd : lam t*k * (l*k)⁻¹ ≤ 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hκ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hu hk.1.le
  have h₁ : lam t*k * (2 + (l*k)⁻¹) ≤ 14*A+2 := by linarith
  have h₂ : lam t*k ≤ (14*A+2)*min 1 k := by
    rcases le_total (1:ℝ) k with he|he
    · rw [min_eq_left he,mul_one]; linarith
    rw [min_eq_right he]
    exact mul_le_mul_of_nonneg_right (by linarith) hk.1.le
  rw [force,source,Pi.add_apply,map_add,star_smul,norm_mul,Complex.norm_I,one_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs]
  have hx := EvolutionFrozen.starNorm_add hκ (iota F 1 (N t)) (iota F 1 (constant F (z t)))
  have hn := (EvolutionFrozen.starNorm_upper hκ (iota F 1 (N t))).trans
    (mul_le_mul_of_nonneg_left (iota_le_weighted _) (by positivity))
  refine (mul_le_mul_of_nonneg_left (hx.trans (add_le_add hn (star_constant _ _))) hs).trans ?_
  rw [mul_add,mul_add (14*A+2),← mul_assoc,← mul_assoc _ (min 1 k)]
  exact add_le_add (mul_le_mul_of_nonneg_right h₁
    ((norm_nonneg _).trans (iota_le_weighted _))) (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))

theorem force_measurable (hl : ContinuousOn lam (Icc a 0))
    (hN : AEStronglyMeasurable N (volume.restrict (Icc a 0)))
    (hz : AEStronglyMeasurable z (volume.restrict (Icc a 0))) :
    AEStronglyMeasurable (force lam k N z) (volume.restrict (Icc a 0)) := by
  have hc : ContinuousOn (fun t => Complex.I * ((lam t*k : ℝ) : ℂ)) (Icc a 0) :=
    continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (hl.mul continuousOn_const))
  have hn := hN.add ((constant F).continuous.comp_aestronglyMeasurable hz)
  exact (hc.aestronglyMeasurable measurableSet_Icc).smul
    ((iota F 1).continuous.comp_aestronglyMeasurable hn)

/-- The early norm pays one extra power of Q for the bounded range
of k. No inverse of k occurs in this bound. -/
theorem early (hk : k ∈ Ioc 0 (7/2)) (hq : 4 ≤ Q)
    (hp : 0 ≤ lam t) (hl : lam t ≤ Q^CΛ) (hr : 0 ≤ ρ t)
    (hN : Real.exp (ρ t*k) * (‖N t‖ + lam t*k*‖z t‖) ≤ ω*W) :
    ‖force lam k N z t‖ ≤ Q^(⌈CΛ⌉₊ + 1) * (ω*W) := by
  have hq' : 1 ≤ Q := by linarith
  have h1 : 1 ≤ Q^(⌈CΛ⌉₊+1) := one_le_pow₀ hq'
  have hq₀ := zero_lt_one.trans_le hq'
  have hκ := mul_nonneg hp hk.1.le
  have hκ' : lam t*k ≤ Q^(⌈CΛ⌉₊+1) := by
    rw [pow_succ]
    apply mul_le_mul _ (show k ≤ Q by linarith only [hk.2,hq]) hk.1.le (by positivity)
    rw [← Real.rpow_natCast]
    exact hl.trans (Real.rpow_le_rpow_of_exponent_le hq' (Nat.le_ceil _))
  have he := Real.one_le_exp_iff.mpr (mul_nonneg hr hk.1.le)
  have hn := (le_mul_of_one_le_left (by positivity : 0 ≤ ‖N t‖ + lam t*k*‖z t‖) he).trans hN
  refine (force_norm hκ).trans ((le_trans ?_
    (mul_le_mul_of_nonneg_left hn (zero_le_one.trans h1))))
  rw [mul_add,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right hκ' (norm_nonneg _))
    (le_mul_of_one_le_left (mul_nonneg hκ (norm_nonneg _)) h1)

/-- Convert st:w1 and the late source seminorm to the n_J bound. -/
theorem late (hk : k ∈ Ioc 0 (7/2)) (hl : 0 < l) (hA : l ≤ A) (hr : 0 ≤ ρ t)
    (hp : 0 ≤ lam t) (hu : lam t ≤ 2*l) (hv : 0 ≤ V)
    (hw : w₂ t ≤ 4*r₀*radius h r₀ t)
    (hN : Real.exp (ρ t*k) * (weightedNorm (phi F) (N t) + min 1 k * ‖z t‖) ≤ w₂ t * V) :
    starNorm (l*k) (force lam k N z t) ≤ 4*(14*A+2)*r₀*V * radius h r₀ t := by
  have hA' := hl.trans_le hA
  have hn := (norm_nonneg _).trans (iota_le_weighted (N t))
  have he := Real.one_le_exp_iff.mpr (mul_nonneg hr hk.1.le)
  have hm := mul_nonneg (le_min zero_le_one hk.1.le) (norm_nonneg (z t))
  have hb := (le_mul_of_one_le_left (add_nonneg hn hm) he).trans
    (hN.trans (mul_le_mul_of_nonneg_right hw hv))
  exact (star_late hk hl hA hp hu).trans
    ((mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring))


variable {n n₆ p : ℕ} {δ : ℝ}

/-- The jump uses the J value at the joining point. -/
def weight (T h r₀ ω t : ℝ) :=
  if t < -T then ω else radius h r₀ t + ω

def second (T h r₀ ω δ t : ℝ) :=
  weight T h r₀ ω t ^ 2 + δ * weight T h r₀ ω t

theorem weight_pos (hr : 0 < r₀) (hw : 0 < ω) (T h t : ℝ) :
    0 < weight T h r₀ ω t := by
  unfold weight
  split
  · exact hw
  exact add_pos (radius_pos hr _ _) hw

/-- First inequality of (st:w1), including the joining point. The
parameter δ is the square root of the exponentially small error. -/
theorem second_le (hq : 0 < Q) (hr : 0 < r₀) (hh : 0 ≤ h) (hd : 0 ≤ δ)
    (he : ω = Q^n₆ * radius h r₀ (-T)) (ho : 2*ω^2 ≤ r₀*radius h r₀ (-T))
    (hδ : δ*(1+Q^n₆) ≤ r₀) (ht : t ∈ Icc (-T) 0) :
    second T h r₀ ω δ t ≤ 4*r₀*radius h r₀ t := by
  have hm : radius h r₀ (-T) ≤ radius h r₀ t :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ht.1 hh)) hr.le
  have hp := radius_pos hr h t
  have hu : radius h r₀ t ≤ r₀ := mul_le_of_le_one_right hr.le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hh ht.2))
  have hw : ω ≤ Q^n₆ * radius h r₀ t := he.trans_le
    (mul_le_mul_of_nonneg_left hm (by positivity))
  have hsum : δ * (radius h r₀ t + ω) ≤ r₀ * radius h r₀ t := by
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl hw) hd).trans ?_
    rw [← one_add_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hδ hp.le
  rw [second,weight,ite_eq_right (not_lt.mpr ht.1)]
  nlinarith only [sq_nonneg (radius h r₀ t - ω), hsum,
    mul_le_mul_of_nonneg_right hu hp.le,ho.trans (mul_le_mul_of_nonneg_left hm hr.le)]

section Energy

variable {E : Type*} [NormedAddCommGroup E] {X : ℝ → E} {J : ℝ}

/-- Dividing the two estimates of Proposition 4.5 by the same piecewise
weight keeps the coefficient of J independent of Q. The polynomial on
the early source can grow with the chosen exponent n₆. -/
theorem divide (hq : 1 ≤ Q) (hc : 1 ≤ c) (hj : 0 ≤ J) (hw : 0 ≤ W)
    (hr : 0 < r₀) (hn : n ≤ n₆) (ha : a ≤ -T)
    (he : ω = Q^n₆ * radius h r₀ (-T))
    (hX : EvolutionEstimates.Bounds Q a (-T) 0 c (Q^p*(ω*W)) J (radius h r₀) n X)
    (ht : t ≤ 0) :
    ‖X (max a t)‖ ≤ (c*J + Q^(n+p+n₆)*W) * weight T h r₀ ω t := by
  have hq' := zero_lt_one.trans_le hq
  have hr' := radius_pos hr h (-T)
  have hw' : 0 < ω := by rw [he]; positivity
  have hb : Q^n*(J*radius h r₀ (-T)) ≤ c*J*ω := by
    calc
      _ = J * (Q^n * radius h r₀ (-T)) := by ring
      _ ≤ c*J*ω := by
        apply mul_le_mul (le_mul_of_one_le_left hj hc) _ (by positivity) (by positivity)
        rw [he]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq hn) hr'.le
  unfold weight
  split
  next hearly =>
    have hm : max a t ∈ Icc a (-T) := ⟨le_max_left _ _,max_le ha hearly.le⟩
    refine (hX.early _ hm).trans ?_
    rw [mul_add,add_mul,add_comm]
    refine add_le_add hb ?_
    rw [← mul_assoc, ← pow_add]
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hq (Nat.le_add_right (n+p) n₆)) (by positivity : 0 ≤ ω*W)).trans_eq
      (by ring)
  next hlate =>
    have hm := le_of_not_gt hlate
    have ht' := radius_pos hr h t
    rw [max_eq_right (ha.trans hm)]
    refine (hX.final t ⟨hm,ht⟩).trans ?_
    have hc' : Q^n*(Q^p*(ω*W)*radius h r₀ t / radius h r₀ (-T)) =
        Q^(n+p+n₆)*W*radius h r₀ t := by
      rw [he,pow_add,pow_add]
      field_simp
    rw [mul_add (Q^n),hc']
    linarith only [hb,show 0 ≤ Q^(n+p+n₆)*W*ω by positivity]

end Energy


/-- fᵛ includes the constant continuation left of a. -/
def fv (Q a T h r₀ ω k : ℝ) (ρ : ℝ → ℝ) (f : ℝ → Jet (both F) 1) : ℝ :=
  ⨆ t : Icc (-(Q^2)) (0:ℝ),
    Real.exp (ρ t * k) * weightedNorm (phi F) (f (max a t)) / weight T h r₀ ω t

def loss (R : ℝ) := Real.exp (R*(7/2)) * Real.sqrt 2

theorem fv_of_bounds {X : ℝ → Pair F}
    (hk : k ∈ Ioc 0 (7/2)) (hq : 1 ≤ Q) (hc : 1 ≤ c)
    (hA : 0 ≤ A) (hv : 0 ≤ V) (hw : 0 ≤ W)
    (hr : 0 < r₀) (hn : n ≤ n₆) (ha : a ≤ -T) (hT : 0 ≤ T)
    (he : ω = Q^n₆ * radius h r₀ (-T))
    (hρ : ∀ t ∈ Icc (-(Q^2)) (0:ℝ), ρ t ∈ Icc 0 R) (hR : loss R ≤ Q)
    (hX : EvolutionEstimates.Bounds Q a (-T) 0 c (Q^p*(ω*W))
      (4*(14*A+2)*r₀*V) (radius h r₀) n X)
    (hf : EqOn X (fun t => iota F 1 (f t)) (Icc a 0)) :
    fv Q a T h r₀ ω k ρ f ≤
      (loss R * (4*(14*A+2))) * c * r₀ * V + Q^(n+p+n₆+1) * W := by
  have hq' := zero_lt_one.trans_le hq
  have he' : 0 < ω := by rw [he]; exact mul_pos (pow_pos hq' _) (radius_pos hr h _)
  have : Nonempty (Icc (-(Q^2)) (0:ℝ)) := ⟨⟨0,neg_nonpos.mpr (sq_nonneg _),le_rfl⟩⟩
  apply ciSup_le
  intro t
  have hu : max a (t:ℝ) ∈ Icc a 0 :=
    ⟨le_max_left _ _,max_le (by linarith) t.property.2⟩
  have hD : Real.exp (ρ t * k) * Real.sqrt 2 ≤ loss R := by
    have htr := hρ t t.property
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul htr.2 hk.2 hk.1.le (htr.1.trans htr.2))) (by positivity)
  have hx := divide hq hc (by positivity) hw hr hn ha he hX t.property.2
  rw [hf hu] at hx
  rw [div_le_iff₀ (weight_pos hr he' _ _ _),iota_norm,← mul_assoc]
  have hD' : 0 < loss R := by unfold loss; positivity
  refine (mul_le_mul hD hx (norm_nonneg _) hD'.le).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (weight_pos hr he' _ _ _).le
  rw [mul_add,pow_succ Q (n+p+n₆)]
  exact add_le_add (le_of_eq (by ring))
    ((le_of_eq (by ring) : loss R * (Q ^ (n+p+n₆)*W) ≤ Q ^ (n+p+n₆)*loss R*W).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR (by positivity)) hw))


section Physical

open EvolutionPhysical (Slab AtScale)
open GraphEndpoint (Data Selected freeze parameters)
open EvolutionSelected (degree cutoff)
open EvolutionFrozen (scaleQ branchRate)
open CriticalBand (Thin)
open CriticalWindow (critical)
open EvolutionEstimates (cost)

variable {α μ Z C c₀ L : ℝ} {ha : 0 < α} {h1 : α < 1} {hf : Thin α F}

def endpoint (ha : 0 < α) (h1 : α < 1) (hf : Thin α F)
    (w : Slab a T Q CΛ l lam B) (hk : 0 < k) (μ : ℝ) :=
  parameters F ha h1 hf (w.coeff hk) w.join (Q^(-cutoff α CΛ)) μ l (lam (-T))

def datum (ha : 0 < α) (h1 : α < 1) (hf : Thin α F)
    (w : Slab a T Q CΛ l lam B) (hk : 0 < k) (μ : ℝ)
    (x : Jet (both F) 1) : Prop :=
  Data F (freeze ha h1 (w.coeff hk) w.join)
    (freeze ha h1 (w.coeff hk) (right_mem_Icc.mpr w.start_neg.le))
    (critical ha h1 hf (B 0)) (iota F 1 x) ((endpoint ha h1 hf w hk μ).branch k)

theorem unique_datum {U : ℝ} (hU : GraphEndpoint.Control ha h1 F 1 U)
    (hf : Thin α F) (w : Slab a T Q CΛ l lam B) (hk : 0 < k) (hμ : 0 ≤ μ) :
    ∃! x, datum ha h1 hf w hk μ x := by
  let C := w.coeff hk
  have hκ : l*k = C.κ 0 := by change l*k = lam 0*k; rw [w.final]
  have ht := GraphEndpoint.physical_tests (c := C) (k := k) (le := lam (-T))
    hf ha h1 w.join (Q^(-cutoff α CΛ)) hμ w.frequency.le hκ rfl
  obtain ⟨x,hx,hu,_⟩ := GraphEndpoint.endpoint hU w.join ht
  exact ⟨x,hx,hu⟩

/-- The selector of Lemma 4.8 is also the energy selector on the
small-frequency region, without a lower bound for k. -/
theorem actual_selection (ha : 0 < α) (h1 : α < 1) (hf : Thin α F)
    (w : Slab a T Q CΛ l lam B) (hk : k ∈ Ioc 0 (7/2))
    (hq : EvolutionGrowth.threshold α ≤ Q) (hl : l⁻¹ ≤ Q)
    (hN : IntervalIntegrable N volume a 0) (hz : IntervalIntegrable z volume a 0)
    (x : Jet (both F) 1) (μ : ℝ) :
    let C := w.coeff hk.1
    let D := endpoint ha h1 hf w hk.1 μ
    let f := GraphContinuity.selector ha h1 C (GraphDuhamel.source_input hN hz) w.join x D k
    Selected F ha h1 C (-T) (iota F 1 x) (D.branch k) (force lam k N z)
      (fun t => iota F 1 (f t)) := by
  intro C D f
  by_cases hlow : k < D.k₁
  · have hb : D.branch k = .zeroInitial := ite_eq_left (Or.inl hlow)
    unfold f GraphContinuity.selector
    rw [hb]
    have hv := GraphContinuity.solve_energy ha h1 C (GraphDuhamel.source_input hN hz)
      (left_mem_Icc.mpr w.start_neg.le) 0
    rw [map_zero] at hv
    exact hv
  have hreg : EvolutionGrowth.Regime α Q a 0 (degree α CΛ) C.κ C.B :=
    EvolutionGrowth.Regime.of_Lambda1 (CΛ := CΛ) (C₁ := cutoff α CΛ) (lam := lam) (B := B)
      w.start_neg hq w.frequency hl w.final.symm.le (le_of_not_gt hlow) hk.2 w.nonnegative
      w.lip.choose_spec w.lipB.choose_spec w.anti w.antiB w.derivative
  exact GraphEndpoint.selector_energy hreg ha h1 w.join (GraphDuhamel.source_input hN hz) x D k


/-- A small- or middle-frequency source, with exactly the two source
bounds entering the estimate for fᵛ. Integrability here is needed for
the chosen representative of the graph selector. -/
structure Input (Q a T CΛ l k A R h r₀ ω V W : ℝ) (n₆ : ℕ)
    (lam ρ w₂ : ℝ → ℝ) (N : ℝ → Jet (both F) 1) (z : ℝ → ℂ) : Prop where
  q : 4 ≤ Q
  cap : Q^(-(1/2):ℝ) ≤ l
  upper : l ≤ A
  rate : 0 < r₀
  late : 0 ≤ V
  early : 0 ≤ W
  amp : ω = Q^n₆ * radius h r₀ (-T)
  strip : ∀ t ∈ Icc (-(Q^2)) (0:ℝ), ρ t ∈ Icc 0 R
  loss : StripLinearLow.loss R ≤ Q
  square : ∀ t ∈ Icc (-T) 0, w₂ t ≤ 4*r₀*radius h r₀ t
  regular : IntervalIntegrable N volume a 0
  scalar : IntervalIntegrable z volume a 0
  first : ∀ t ∈ Icc a (-T),
    Real.exp (ρ t*k) * (‖N t‖ + lam t*k*‖z t‖) ≤ ω*W
  last : ∀ t ∈ Icc (-T) 0,
    Real.exp (ρ t*k) * (weightedNorm (phi F) (N t) + min 1 k*‖z t‖) ≤ w₂ t*V

theorem Input.transfer (w : Slab a T Q CΛ l lam B) (hk : k ∈ Ioc 0 (7/2))
    (u : Input Q a T CΛ l k A R h r₀ ω V W n₆ lam ρ w₂ N z) :
    AEStronglyMeasurable (force lam k N z) (volume.restrict (Icc a 0)) ∧
    (∀ᵐ t, t ∈ Icc a (-T) → ‖force lam k N z t‖ ≤ Q^(⌈CΛ⌉₊+1) * (ω*W)) ∧
    Source (l*k) h r₀ T (4*(14*A+2)*r₀*V) (force lam k N z) := by
  have hm := force_measurable (k := k) w.lip.choose_spec.continuousOn
    ((intervalIntegrable_iff_integrableOn_Icc_of_le w.start_neg.le).mp u.regular).aestronglyMeasurable
    ((intervalIntegrable_iff_integrableOn_Icc_of_le w.start_neg.le).mp u.scalar).aestronglyMeasurable
  have hρ (t : ℝ) (ht : t ∈ Icc a 0) : 0 ≤ ρ t :=
    (u.strip t ⟨(abs_le.mp w.duration).1.trans ht.1,ht.2⟩).1
  have hl (t : ℝ) (ht : t ∈ Icc a 0) : 0 ≤ lam t :=
    w.final_pos.le.trans (w.anti ht (right_mem_Icc.mpr w.start_neg.le) ht.2)
  refine ⟨hm,Eventually.of_forall ?_,hm.mono_measure
    (Measure.restrict_mono (Icc_subset_Icc_left w.join.1) le_rfl),Eventually.of_forall ?_⟩
  · intro t ht
    have ht' : t ∈ Icc a 0 := ⟨ht.1,ht.2.trans w.join.2⟩
    have hu := EvolutionSelected.upper w.start_neg w.lip.choose_spec.continuousOn
      w.lipB.choose_spec.continuousOn w.derivative t ht'
    exact StripLinearLow.early hk u.q (hl t ht') ((le_add_of_nonneg_right (w.nonnegative t ht')).trans hu)
      (hρ t ht') (u.first t ht)
  · intro t ht
    have ht' : t ∈ Icc a 0 := ⟨w.join.1.trans ht.1,ht.2⟩
    have hu : lam t ≤ 2*l := by
      linarith only [w.late t (w.join_late ht),u.cap,w.nonnegative t ht',le_abs_self (lam t-l)]
    exact StripLinearLow.late hk w.frequency u.upper (hρ t ht') (hl t ht') hu u.late (u.square t ht) (u.last t ht)

/-- The precise power paid by the early input. -/
def exponent (α CΛ : ℝ) (n₆ : ℕ) :=
  cost (degree α CΛ) 1 + (⌈CΛ⌉₊+1) + n₆ + 1

set_option maxHeartbeats 900000 in
/-- Lemma 5.7, fᵛ for k ≤ 7/2. This uses the graph selector itself
with its canonical hyperplane, even when the late threshold equals h. -/
theorem low_branch (ev : AtScale ha h1 hf L l Z C)
    (hc : c₀ ∈ Ioc (0:ℝ) 1) (hk : k ∈ Ioc 0 (7/2))
    (hq : EvolutionGrowth.threshold α ≤ scaleQ L) (hl : l⁻¹ ≤ scaleQ L)
    (hb : 1 ≤ budget Z k (L^40)⁻¹ L)
    (hn : cost (degree α CΛ) 1 ≤ n₆) :
    let μ := (L^40)⁻¹
    let Q := scaleQ L
    let T := c₀*L/(l*μ)
    ∀ w : Slab a T Q CΛ l lam B,
    ∀ u : Input Q a T CΛ l k A R (l*μ) r₀ ω V W n₆ lam ρ w₂ N z,
    ∀ x, datum ha h1 hf w hk.1 μ x →
    let D := endpoint ha h1 hf w hk.1 μ
    let f := GraphContinuity.selector ha h1 (w.coeff hk.1)
      (GraphDuhamel.source_input u.regular u.scalar) w.join x D k
    fv Q a T (l*μ) r₀ ω k ρ f ≤ (loss R*(4*(14*A+2))) * budget Z k μ L * r₀ * V +
      Q ^ exponent α CΛ n₆ * W := by
  intro μ Q T w u x hx D f
  obtain ⟨hm,he,hj⟩ := u.transfer w hk
  have hq' : 1 ≤ Q := le_trans (by norm_num : (1:ℝ) ≤ 4) u.q
  have hp := zero_lt_one.trans_le hq'
  have hw := u.early
  have hr := u.rate
  have hA := w.frequency.trans_le u.upper
  have hv := u.late
  have ho : 0 < ω := by rw [u.amp]; exact mul_pos (pow_pos hp _) (radius_pos hr (l*μ) _)
  have hest := (ev c₀ hc a CΛ lam B w).1 k hk r₀ hr
    (Q^(⌈CΛ⌉₊+1) * (ω*W)) (by positivity) (4*(14*A+2)*r₀*V) (by positivity) _ hm he hj
  have hX := actual_selection ha h1 hf w hk hq hl u.regular u.scalar x μ
  have hbound := hest.2 (iota F 1 x) (fun t => iota F 1 (f t)) hx hX
  exact fv_of_bounds hk hq' hb hA.le hv hw hr hn w.join.1 w.time u.amp u.strip u.loss
    hbound (fun {_} _ => rfl)


section Scales

open Real (exp log)
variable {η ξ : ℝ}

theorem subpower (n : ℕ) (hη : 0 < η) (hξ : 0 < ξ) :
    ∀ᶠ L : ℝ in atTop, scaleQ L ^ n ≤ exp (η * L^ξ) := by
  have h := ((isLittleO_log_rpow_rpow_atTop 2 hξ).const_mul_left (n:ℝ)).def hη
  filter_upwards [eventually_gt_atTop 0,h] with L hL hb
  rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos hL ξ).le] at hb
  rw [scaleQ, ← Real.exp_natCast_mul, Real.exp_le_exp]
  exact (Real.le_norm_self _).trans hb

theorem budget_large (hZ : 0 < Z) :
    ∀ᶠ L : ℝ in atTop, ∀ k, 1 ≤ budget Z k (L^40)⁻¹ L := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop Z⁻¹] with L hL hL'
  intro k
  have hp := zero_lt_one.trans_le hL
  have hu : (L^40)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL)
  have hz : 1 ≤ Z*L := by
    rw [← inv_le_iff_one_le_mul₀' hZ]
    exact hL'
  unfold budget
  split
  · rw [le_div_iff₀ (by positivity),one_mul]
    exact (pow_le_one₀ (n := 2) (by positivity) hu).trans (hz.trans
      (mul_le_mul_of_nonneg_left (by nlinarith) hZ.le))
  rw [le_div_iff₀ (by positivity),one_mul]
  exact ((mul_le_of_le_one_right (by positivity) (Real.sqrt_le_one.mpr hu)).trans hu).trans hz

def tiny (L : ℝ) := exp (-(L^(1/15:ℝ))/2)

set_option maxRecDepth 2400 in
theorem second_eventually (hc : 0 < c₀) (n₆ : ℕ) :
    ∀ᶠ L : ℝ in atTop,
      let Q := scaleQ L
      let r₀ := (L^78)⁻¹
      ∀ h > 0,
        let T := c₀ * L / h
        let ω := Q^n₆ * radius h r₀ (-T)
        ∀ t ∈ Icc (-T) 0, second T h r₀ ω (tiny L) t ≤ 4*r₀*radius h r₀ t := by
  filter_upwards [eventually_gt_atTop (0:ℝ),EvolutionPhysical.tendsto_scale.eventually_ge_atTop 2,
    Real.tendsto_log_atTop.eventually_ge_atTop 1,
    subpower (n₆+n₆+1) hc (show (0:ℝ)<1 by norm_num),
    subpower (n₆+1+78) (show (0:ℝ)<1/2 by norm_num) (show (0:ℝ)<1/15 by norm_num)]
    with L hL hq hl hf hd
  intro Q r₀ h hh T ω t ht
  have hp : 0 < Q := zero_lt_one.trans_le (one_le_two.trans hq)
  have hm : L ≤ Q := by
    rw [show Q = exp (log L ^ 2) from rfl, ← Real.log_le_log_iff hL (Real.exp_pos _),
      Real.log_exp]
    nlinarith
  have hr : 0 < r₀ := by unfold r₀; positivity
  refine second_le (δ := tiny L) (T := T) (n₆ := n₆) hp hr hh.le (Real.exp_pos _).le (show ω = Q^n₆*radius h r₀ (-T) from rfl)
    ?_ ?_ ht
  · have ht' : h * -T = -(c₀*L) := by unfold T; field_simp
    have he : radius h r₀ (-T) = r₀ * exp (-(c₀*L)) := by rw [radius,ht']
    rw [Real.rpow_one] at hf
    have hq' : 2 * (Q^n₆)^2 * exp (-(c₀*L)) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (by positivity),one_mul,
        sq, ← pow_add,mul_comm]
      exact (mul_le_mul_of_nonneg_left hq (by positivity)).trans hf
    unfold ω
    rw [he]
    calc
      _ = (2*(Q^n₆)^2*exp (-(c₀*L))) * (r₀ * (r₀ * exp (-(c₀*L)))) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hq'
  · have h1 : 1 + Q^n₆ ≤ Q^(n₆+1) := by
      rw [pow_succ]
      have hu : 1 ≤ Q^n₆ := one_le_pow₀ (one_le_two.trans hq)
      exact (show 1 + Q^n₆ ≤ Q^n₆ * 2 by linarith).trans
        (mul_le_mul_of_nonneg_left hq (by positivity))
    have h2 : (1 + Q^n₆) * L^78 ≤ exp (1/2*L^(1/15:ℝ)) :=
      (mul_le_mul h1 (pow_le_pow_left₀ hL.le hm 78) (by positivity) (by positivity)).trans
        ((pow_add Q (n₆+1) 78).symm.le.trans hd)
    unfold tiny r₀
    rw [show -(L^(1/15:ℝ))/2 = -(1/2 * L^(1/15:ℝ)) by ring,
      Real.exp_neg, inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _), inv_mul_eq_div,
      le_div_iff₀ (by positivity)]
    exact h2


/-- Concrete simultaneous large-scale conditions. The box for
the operator-valued equations can depend on k. This threshold cannot. -/
structure Ready (ha : 0 < α) (h1 : α < 1) (hf : Thin α F)
    (Z C A c₀ L l : ℝ) (n₆ : ℕ) : Prop where
  equation : AtScale ha h1 hf L l Z C
  growth : EvolutionGrowth.threshold α ≤ scaleQ L
  size : 4 ≤ scaleQ L
  scale : 0 < L
  inverse : l⁻¹ ≤ scaleQ L
  cap : scaleQ L ^ (-(1/2):ℝ) ≤ l
  upper : l ≤ A
  loss : StripLinearLow.loss A ≤ scaleQ L
  budget : ∀ k, 1 ≤ EvolutionFrozen.budget Z k (L^40)⁻¹ L
  control : GraphEndpoint.Control ha h1 F 1 (scaleQ L)
  square : ∀ h > 0,
    let T := c₀ * L / h
    let r₀ := (L^78)⁻¹
    let ω := scaleQ L^n₆ * radius h r₀ (-T)
    ∀ t ∈ Icc (-T) 0, second T h r₀ ω (tiny L) t ≤ 4*r₀*radius h r₀ t

theorem ready (ha : 0 < α) (h1 : α < 1) :
    ∃ e > 0, ∃ Z > 0, ∀ F : Front, ∀ hf : Thin α F, F.ε ≤ e →
    ∃ C ≥ 1, ∀ κ₂ c A, ∀ D : SpectralBounds.RateData α κ₂ (critical ha h1 hf 0) c A
      (branchRate ha h1 hf (le_refl 0)),
    ∀ c₀ > 0, ∀ n₆ : ℕ, ∀ᶠ L : ℝ in atTop,
      Ready ha h1 hf Z C (critical ha h1 hf 0) c₀ L (D.frequency (L^40)⁻¹) n₆ := by
  obtain ⟨e,he,_,Z,hZ,hv⟩ := EvolutionPhysical.ev_E ha h1
  obtain ⟨e',he',hctrl⟩ := GraphEndpoint.uniform ha h1
  refine ⟨min e e',lt_min he he',Z,hZ,?_⟩
  intro F hf hthin
  obtain ⟨he₁,he₂⟩ := le_min_iff.mp hthin
  obtain ⟨C,hC,hev⟩ := hv F hf he₁
  obtain ⟨U,_,hu⟩ := hctrl F he₂ 1
  refine ⟨C,hC,?_⟩
  intro κ₂ c A D c₀ hc n₆
  let b := 3/4 * critical ha h1 hf 0
  have hb : 0 < b := mul_pos (by norm_num) (CriticalWindow.critical_spec ha h1 hf le_rfl).pos
  have hq := EvolutionPhysical.tendsto_scale
  filter_upwards [hev κ₂ c A D,hq.eventually_ge_atTop (EvolutionGrowth.threshold α),
    hq.eventually_ge_atTop 4,hq.eventually_ge_atTop b⁻¹,hq.eventually_ge_atTop ((b⁻¹)^2),
    hq.eventually_ge_atTop (loss (critical ha h1 hf 0)),hq.eventually_ge_atTop U,
    budget_large hZ,second_eventually hc n₆,D.scaled_frequency]
    with L hv hq₁ hq₂ hq₃ hq₄ hl hu' hbu hsq hs
  have hl₀ : b ≤ D.frequency (L^40)⁻¹ := hs.2.2.1
  refine ⟨hv,hq₁,hq₂,hs.1,(inv_anti₀ hb hl₀).trans hq₃,?_,
    hs.2.2.2.1.le,hl,hbu,hu _ hu',hsq⟩
  · have hp : 0 < scaleQ L := by linarith
    rw [Real.rpow_neg hp.le, ← Real.sqrt_eq_rpow]
    apply le_trans _ hl₀
    have h : b⁻¹ ≤ Real.sqrt (scaleQ L) := (Real.le_sqrt_of_sq_le hq₄)
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hb) h

end Scales

/-- On J the two derivative slots have finite multipliers. They may be
large, but no such multiplier enters the bound for fᵛ. -/
def slot (Q μ T h r₀ : ℝ) (n₇ i : ℕ) (t : ℝ) :=
  (μ^(3+2*i))⁻¹ + Q^((1+i)*n₇)*radius h r₀ (-T)/radius h r₀ t

theorem slot_continuous (Q μ T h : ℝ) (hr : 0 < r₀) (n₇ i : ℕ) :
    Continuous (slot Q μ T h r₀ n₇ i) :=
  continuous_const.add (continuous_const.div (continuous_const.mul
    (continuous_const.mul continuous_id).rexp) (fun x => (radius_pos hr h x).ne'))

theorem second_continuous (T h r₀ ω δ : ℝ) :
    ContinuousOn (second T h r₀ ω δ) (Icc (-T) 0) := by
  have hc : ContinuousOn (weight T h r₀ ω) (Icc (-T) 0) := by
    have hc' : Continuous (fun t => radius h r₀ t + ω) := by unfold radius; fun_prop
    exact hc'.continuousOn.congr fun _ ht => ite_eq_right (not_lt.mpr ht.1)
  exact (hc.pow 2).add (continuousOn_const.mul hc)

structure Raw (Q μ a T h r₀ ω δ k V W : ℝ) (lam ρ : ℝ → ℝ)
    (N : ℝ → Jet (both F) 1) (z : ℝ → ℂ) : Prop where
  late : 0 ≤ V
  early : 0 ≤ W
  measurable : AEStronglyMeasurable N (volume.restrict (Icc a 0))
  scalar : AEStronglyMeasurable z (volume.restrict (Icc a 0))
  first : ∀ t ∈ Icc a (-T),
    Real.exp (ρ t*k) * (‖N t‖ + lam t*k*‖z t‖) ≤ ω*W
  last : ∀ t ∈ Icc (-T) 0,
    Real.exp (ρ t*k) * (weightedNorm (phi F) (N t) + min 1 k*‖z t‖) ≤ second T h r₀ ω δ t*V
  jets : ∃ n₇ : ℕ, ∃ v₀ v₁ : ℝ, ∀ t ∈ Icc (-T) 0,
    Real.exp (ρ t*k) * (‖VerticalJet.coord (both F) 1 0 (N t)‖ + min 1 k * ‖z t‖) ≤
      second T h r₀ ω δ t * slot Q μ T h r₀ n₇ 0 t * v₀ ∧
    Real.exp (ρ t*k) * ‖VerticalJet.coord (both F) 1 1 (N t)‖ ≤
      second T h r₀ ω δ t * slot Q μ T h r₀ n₇ 1 t * v₁

theorem Raw.integrable (w : Slab a T Q CΛ l lam B) (hk : 0 < k) (hr : 0 < r₀)
    (hρ : ∀ t ∈ Icc (-(Q^2)) (0:ℝ), ρ t ∈ Icc 0 R)
    (u : Raw Q μ a T h r₀ ω δ k V W lam ρ N z) :
    IntervalIntegrable N volume a 0 ∧ IntervalIntegrable z volume a 0 := by
  obtain ⟨n₇,v₀,v₁,hjet⟩ := u.jets
  let m := min (l*k) (min 1 k)
  have hm : 0 < m := lt_min (mul_pos w.frequency hk) (lt_min zero_lt_one hk)
  let b := fun t => second T h r₀ ω δ t * slot Q μ T h r₀ n₇ 0 t * v₀ +
                    second T h r₀ ω δ t * slot Q μ T h r₀ n₇ 1 t * v₁
  have hc : ContinuousOn b (Icc (-T) 0) := by
    have hs := second_continuous T h r₀ ω δ
    exact ((hs.mul (slot_continuous Q μ T h hr n₇ 0).continuousOn).mul continuousOn_const).add
      ((hs.mul (slot_continuous Q μ T h hr n₇ 1).continuousOn).mul continuousOn_const)
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let K := max (ω*W) M
  have he : ∀ᵐ t ∂volume.restrict (Icc a 0), ‖N t‖ + m*‖z t‖ ≤ K := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hp := (hρ t ⟨(abs_le.mp w.duration).1.trans ht.1,ht.2⟩).1
    have hx := Real.one_le_exp_iff.mpr (mul_nonneg hp hk.le)
    refine (le_mul_of_one_le_left (by positivity) hx).trans ?_
    rcases le_total t (-T) with hi|hj
    · have hl : l ≤ lam t := w.final.symm.le.trans
        (w.anti ht (right_mem_Icc.mpr w.start_neg.le) ht.2)
      have hz : m ≤ lam t*k := (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hl hk.le)
      exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right hz (norm_nonneg _))) (Real.exp_pos _).le).trans
        ((u.first t ⟨ht.1,hi⟩).trans (le_max_left _ _))
    have ht' : t ∈ Icc (-T) 0 := ⟨hj,ht.2⟩
    have hb : b t ≤ K := (Real.le_norm_self _).trans ((hM t ht').trans (le_max_right _ _))
    rw [VerticalJet.norm_eq_sum,Fin.sum_univ_two,add_right_comm,mul_add]
    refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))) (Real.exp_pos _).le)
      le_rfl).trans ?_
    exact (add_le_add (hjet t ht').1 (hjet t ht').2).trans hb
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le w.start_neg.le,
    intervalIntegrable_iff_integrableOn_Icc_of_le w.start_neg.le]
  constructor
  · refine (integrableOn_const (C := K) measure_Icc_lt_top.ne).mono' u.measurable ?_
    filter_upwards [he] with t ht using (le_add_of_nonneg_right (by positivity)).trans ht
  · refine (integrableOn_const (C := K/m) measure_Icc_lt_top.ne).mono' u.scalar ?_
    filter_upwards [he] with t ht
    rw [le_div_iff₀ hm,mul_comm]
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans ht



set_option maxRecDepth 2400 in
set_option maxHeartbeats 800000 in
/-- The physical statement. The quantifier for the canonical endpoint
precedes the forcing and the same graph selector works for all four
finite controls. The scalar source need not vanish at small k. -/
theorem st_lin (s : Ready ha h1 hf Z C A c₀ L l n₆)
    (hc : c₀ ∈ Ioc (0:ℝ) 1) (hk : k ∈ Ioc 0 (7/2))
    (hn : cost (degree α CΛ) 1 ≤ n₆) :
    let Q := scaleQ L
    let μ := (L^40)⁻¹
    let h := l*μ
    let T := c₀*L/h
    let r₀ := (L^78)⁻¹
    let ω := Q^n₆ * radius h r₀ (-T)
    ∀ w : Slab a T Q CΛ l lam B,
    ∃ x, datum ha h1 hf w hk.1 μ x ∧ (∀ y, datum ha h1 hf w hk.1 μ y → y = x) ∧
      ∀ ρ : ℝ → ℝ, (∀ t ∈ Icc (-(Q^2)) (0:ℝ), ρ t ∈ Icc 0 A) →
      ∀ (N : ℝ → Jet (both F) 1) (z : ℝ → ℂ) (V W : ℝ),
      Raw Q μ a T h r₀ ω (tiny L) k V W lam ρ N z →
      ∃ g : IntervalIntegrable (N + fun t => constant F (z t)) volume a 0,
        let D := endpoint ha h1 hf w hk.1 μ
        let f := GraphContinuity.selector ha h1 (w.coeff hk.1) g w.join x D k
        fv Q a T h r₀ ω k ρ f ≤ (loss A*(4*(14*A+2))) * budget Z k μ L * r₀ * V +
          Q ^ exponent α CΛ n₆ * W := by
  intro Q μ h T r₀ ω w
  have hμ : 0 < μ := inv_pos.mpr (pow_pos s.scale 40)
  have hh := mul_pos w.frequency hμ
  have hr : 0 < r₀ := inv_pos.mpr (pow_pos s.scale 78)
  obtain ⟨x,hx,hu⟩ := unique_datum s.control hf w hk.1 hμ.le
  refine ⟨x,hx,hu,?_⟩
  intro ρ hρ N z V W u
  obtain ⟨hN,hz⟩ := u.integrable w hk.1 hr hρ
  have v : Input Q a T CΛ l k A A h r₀ ω V W n₆ lam ρ (second T h r₀ ω (tiny L)) N z :=
    ⟨s.size,s.cap,s.upper,hr,u.late,u.early,rfl,hρ,s.loss,s.square h hh,hN,hz,u.first,u.last⟩
  exact ⟨GraphDuhamel.source_input hN hz,
    low_branch s.equation hc hk s.growth s.inverse (s.budget k) hn w v x hx⟩


/-- Nonvacuous choices of front and frequency, with a common threshold
for all k. The two conclusions concern the same paths and scales. -/
theorem realized (ha : 0 < α) (h1 : α < 1) :
    ∃ Z > 0, ∃ F : Front, ∃ hf : Thin α F, ∃ C ≥ 1, ∃ κ₂ c A,
    ∃ D : SpectralBounds.RateData α κ₂ (critical ha h1 hf 0) c A
      (branchRate ha h1 hf (le_refl 0)),
    ∀ c₀ ∈ Ioc (0:ℝ) 1, ∀ n₆ : ℕ, ∀ᶠ L : ℝ in atTop,
      let l := D.frequency (L^40)⁻¹
      let T := c₀ * L / (l * (L^40)⁻¹)
      let Q := scaleQ L
      Ready ha h1 hf Z C (critical ha h1 hf 0) c₀ L l n₆ ∧
        ∀ CΛ ≥ (3:ℝ), Slab (-Q) T Q CΛ l (fun _ => l) (fun t => (1-t)/Q^3) := by
  obtain ⟨e,he,Z,hZ,hh⟩ := ready ha h1
  obtain ⟨F,hf,hf',κ₂,c,A,D⟩ := EvolutionFrozen.physical_inputs ha h1 he
  obtain ⟨C,hC,hu⟩ := hh F hf hf'
  refine ⟨Z,hZ,F,hf,C,hC,κ₂,c,A,D,?_⟩
  intro c₀ hc n₆
  filter_upwards [hu κ₂ c A D c₀ hc.1 n₆, EvolutionPhysical.eventually_slabs D] with L hs hw
  exact ⟨hs,fun CΛ hCΛ => (hw c₀ hc CΛ hCΛ).1⟩

theorem tiny_eq_sqrt (L : ℝ) : tiny L = Real.sqrt (Real.exp (-(L^(1/15:ℝ)))) := by
  rw [← Real.sqrt_sq (show 0 ≤ tiny L from (Real.exp_pos _).le),tiny,sq,
    ← Real.exp_add,add_halves]

end Physical
end Gsqg.StripLinearLow

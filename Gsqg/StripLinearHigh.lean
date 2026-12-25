module

public import Gsqg.StripLinearLow
public import Gsqg.GraphNegative

@[expose] public section

/-!
# The full energy slot of the linear strip estimate

Apply Proposition 4.5 to the high frequencies in Lemma 5.7. The graph
vanishes at the initial time in this branch, which is essential when
extending it to the longer time interval at a larger analytic radius.
For the negative frequencies conjugation acts both on the input and on
the output. In particular the sign change applies to the generator and
to the entire forcing, while the radial parameters stay positive.
-/

noncomputable section
open MeasureTheory Set Filter
open Gsqg.Weighted (Front Pair both)
open Gsqg.VerticalJet (Jet coord)
open Gsqg.GraphEnergy (iota iota_norm)
open Gsqg.GraphDuhamel (constant constant_norm source_input)
open Gsqg.GraphFront (phi)
open Gsqg.GraphBounds (weightedNorm)
open Gsqg.EvolutionFrozen (radius radius_pos scaleQ budget)
open Gsqg.EvolutionSelected (degree)
open Gsqg.EvolutionEstimates (cost)
open Gsqg.EvolutionPhysical (Slab)
open Gsqg.CriticalBand (Thin)
open Gsqg.StripLinearLow (weight second loss tiny fv force Raw Ready datum endpoint)
open Gsqg.GraphNegative (jet pair)
open scoped Gsqg.GraphFront ComplexConjugate

namespace Gsqg.StripLinearHigh

variable {F : Front} {Q a T CΛ k l h r₀ ω V W C L Z A c₀ α μ t δ : ℝ}
    {lam B ρ : ℝ → ℝ} {N f : ℝ → Jet (both F) 1} {z : ℝ → ℂ}
    {ha : 0 < α} {h1 : α < 1} {hf : Thin α F} {n₆ : ℕ}

/-- Piecewise affine analytic radius, normalized to λ_f/16 at −Q². -/
def analytic (Q T l t : ℝ) :=
  l/16 - (l/16)/(4*Q^2) * (min t (-T) + Q^2) - (l/16)/(4*T) * max (t+T) 0

structure Strip (a Q T l A : ℝ) (ρ : ℝ → ℝ) : Prop where
  bounds : ∀ t ∈ Icc (-(Q^2)) (0:ℝ), ρ t ∈ Icc 0 A
  early : ∀ t ∈ Icc a (-T), ∀ r ∈ Icc a t,
    (l/16)/(4*Q^2) * (t-r) ≤ ρ r - ρ t
  late : ∀ t ∈ Icc (-T) 0, ∀ r ∈ Icc (-T) t,
    (l/16)/(4*T) * (t-r) ≤ ρ r - ρ t

theorem analytic_bounds (hq : 0 < Q) (hT : 0 < T) (hT' : T ≤ Q^2)
    (hl : 0 < l) (ht : t ∈ Icc (-(Q^2)) (0:ℝ)) :
    analytic Q T l t ∈ Icc (l/16/2) (l/16) := by
  unfold analytic
  have hq' : min t (-T) + Q^2 ∈ Icc 0 (Q^2) := by
    constructor
    · have hm := le_min ht.1 (neg_le_neg hT')
      linarith
    · exact add_le_of_nonpos_left ((min_le_left _ _).trans ht.2)
  have hm : max (t+T) 0 ∈ Icc 0 T :=
    ⟨le_max_right _ _,max_le (add_le_of_nonpos_left ht.2) hT.le⟩
  have hx := mul_le_mul_of_nonneg_left hq'.2 (by positivity : 0 ≤ (l/16)/(4*Q^2))
  have hy := mul_le_mul_of_nonneg_left hm.2 (by positivity : 0 ≤ (l/16)/(4*T))
  rw [show l/16/(4*Q^2)*Q^2 = l/16/4 by field_simp] at hx
  rw [show l/16/(4*T)*T = l/16/4 by field_simp] at hy
  constructor
  · linarith
  exact (sub_le_self _ (mul_nonneg (by positivity) hm.1)).trans
    (sub_le_self _ (mul_nonneg (by positivity) hq'.1))

theorem analytic_strip (w : Slab a T Q CΛ l lam B) (hq : 0 < Q)
    (hT : 0 < T) (hA : l ≤ A) : Strip a Q T l A (analytic Q T l) := by
  constructor
  · intro t ht
    have hT' : T ≤ Q^2 := by linarith only [(abs_le.mp w.duration).1,w.join.1]
    have hu := analytic_bounds hq hT hT' w.frequency ht
    exact ⟨(by linarith only [hu.1,w.frequency]),(by linarith only [hu.2,w.frequency,hA])⟩
  · intro t ht r hr
    rw [analytic,analytic,min_eq_left ht.2,min_eq_left (hr.2.trans ht.2),
      max_eq_right (show t+T ≤ 0 by linarith [ht.2]),
      max_eq_right (show r+T ≤ 0 by linarith [hr.2,ht.2])]
    exact le_of_eq (by ring)
  · intro t ht r hr
    rw [analytic,analytic,min_eq_right ht.1,min_eq_right hr.1,
      max_eq_left (show 0 ≤ t+T by linarith [ht.1]),
      max_eq_left (show 0 ≤ r+T by linarith [hr.1])]
    exact le_of_eq (by ring)

def power (CΛ : ℝ) := 1 + (⌈CΛ⌉₊ + ⌈CΛ⌉₊) + 3 + 2 + 1

def initial (Q CΛ ω W l : ℝ) :=
  Q ^ CΛ * (Q ^ CΛ * (ω*W)) * (4*Q^2/(l/16))

theorem initial_le (hq : 4 ≤ Q) (hi : l⁻¹ ≤ Q) (hl : 0 < l)
    (hw : 0 ≤ W) (he : 0 ≤ ω) :
    Real.sqrt 2 * initial Q CΛ ω W l ≤ Q^power CΛ * W * ω := by
  have hq' : 1 ≤ Q := by linarith
  have hp := zero_lt_one.trans_le hq'
  have hd : Q^CΛ ≤ Q^⌈CΛ⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hq' (Nat.le_ceil _)
  have hs : Real.sqrt 2 ≤ Q^1 := by rw [pow_one]; apply Real.sqrt_le_iff.mpr; constructor <;> nlinarith
  have h6 : (64:ℝ) ≤ Q^3 := by
    exact (show (64:ℝ) = 4^3 by norm_num).trans_le (pow_le_pow_left₀ (by norm_num) hq _)
  have hm := mul_le_mul hd hd (by positivity) (by positivity)
  have hc := mul_le_mul hs hm (by positivity) (by positivity)
  have hu := mul_le_mul hc h6 (by positivity) (by positivity)
  have hv := mul_le_mul_of_nonneg_right hu (sq_nonneg Q)
  have hi' : l⁻¹ ≤ Q^1 := by rwa [pow_one]
  have hb := mul_le_mul hv hi' (by positivity) (by positivity)
  rw [← pow_add,← pow_add,← pow_add,← pow_add,← pow_add] at hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hw) he)
  unfold initial
  exact le_of_eq (by field_simp; ring)

theorem divide (hq : 4 ≤ Q) (hi : l⁻¹ ≤ Q) (hl : 0 < l)
    (hw : 0 ≤ W) (he : 0 < ω) (hv : 0 ≤ V) (hr : 0 < r₀) (hc : 0 ≤ C)
    (hT : 0 < T) (hf : f a = 0)
    (hI : ∀ t ∈ Icc a (-T), Real.exp (ρ t*k) * weightedNorm (phi F) (f t) ≤
      Real.sqrt 2 * initial Q CΛ ω W l)
    (hJ : ∀ t ∈ Icc (-T) 0, Real.exp (ρ t*k) * weightedNorm (phi F) (f t) ≤
      Real.sqrt 2 * (initial Q CΛ ω W l + 128*C*T*(4*r₀*weight T h r₀ ω t*V))) :
    fv Q a T h r₀ ω k ρ f ≤
      (Real.sqrt 2 * 512*C)*T*r₀*V + Q^power CΛ * W := by
  have hq' : 0 < Q := by linarith
  have : Nonempty (Icc (-(Q^2)) (0:ℝ)) := ⟨⟨0,neg_nonpos.mpr (sq_nonneg _),le_rfl⟩⟩
  have hb := initial_le (CΛ := CΛ) hq hi hl hw he.le
  apply ciSup_le
  intro t
  rw [div_le_iff₀ (StripLinearLow.weight_pos hr he _ _ _)]
  rcases le_total (t:ℝ) a with ht|ht
  · rw [max_eq_left ht,hf,iota_norm,map_zero,norm_zero,mul_zero,mul_zero]
    exact mul_nonneg (by positivity) (StripLinearLow.weight_pos hr he _ _ _).le
  rw [max_eq_right ht]
  rcases lt_or_ge (t:ℝ) (-T) with ht'|ht'
  · rw [weight,ite_eq_left ht',add_mul]
    exact ((hI _ ⟨ht,ht'.le⟩).trans hb).trans (le_add_of_nonneg_left (by positivity))
  have he' : ω ≤ weight T h r₀ ω t := by
    rw [weight,ite_eq_right (not_lt.mpr ht')]
    exact le_add_of_nonneg_left (radius_pos hr _ _).le
  refine (hJ t ⟨ht',t.property.2⟩).trans ?_
  rw [mul_add,add_mul,add_comm]
  exact add_le_add (le_of_eq (by ring))
    (hb.trans (mul_le_mul_of_nonneg_left he' (by positivity)))

set_option maxRecDepth 2400
set_option maxHeartbeats 900000

/-- Quantitative high-frequency estimate for the solution with zero
initial graph. It includes the full interval down to −Q². -/
theorem high_branch (s : Ready ha h1 hf Z C A c₀ L l n₆) (hC : 1 ≤ C)
    (hc : c₀ ∈ Ioc (0:ℝ) 1) (hk : 7/2 ≤ k) :
    let Q := scaleQ L
    let μ := (L^40)⁻¹
    let h := l*μ
    let T := c₀*L/h
    let r₀ := (L^78)⁻¹
    let ω := Q^n₆ * radius h r₀ (-T)
    Slab a T Q CΛ l lam B → Strip a Q T l A ρ →
    Raw Q μ a T h r₀ ω (tiny L) k V W lam ρ N z →
    GraphFront.Solution F 1 ha h1 (fun t => lam t*k) B
      (N + fun t => constant F (z t)) a 0 a 0 f →
    fv Q a T h r₀ ω k ρ f ≤
      (Real.sqrt 2 * 512*C)*T*r₀*V + Q^power CΛ * W := by
  intro Q μ h T r₀ ω w hρ u hg
  have hμ : 0 < μ := inv_pos.mpr (pow_pos s.scale 40)
  have hh := mul_pos w.frequency hμ
  have hT : 0 < T := div_pos (mul_pos hc.1 s.scale) hh
  have hr : 0 < r₀ := inv_pos.mpr (pow_pos s.scale 78)
  have hq : 1 ≤ Q := (by norm_num : (1:ℝ) ≤ 4).trans s.size
  have hp := zero_lt_one.trans_le hq
  have he : 0 < ω := mul_pos (pow_pos hp n₆) (radius_pos hr h _)
  have hk' : 0 < k := by linarith
  have hk₁ : 1 ≤ k := by linarith
  have hD := Real.one_le_rpow hq (show 0 ≤ CΛ by linarith only [w.large])
  have hl (t : ℝ) (ht : t ∈ Icc a 0) : 0 < lam t :=
    w.final_pos.trans_le (w.anti ht (right_mem_Icc.mpr w.start_neg.le) ht.2)
  have hI (t : ℝ) (ht : t ∈ Icc a (-T)) : lam t ≤ Q^CΛ := by
    have ht' : t ∈ Icc a 0 := ⟨ht.1,ht.2.trans w.join.2⟩
    exact (le_add_of_nonneg_right (w.nonnegative t ht')).trans
      (EvolutionSelected.upper w.start_neg w.lip.choose_spec.continuousOn
        w.lipB.choose_spec.continuousOn w.derivative t ht')
  have hJ (t : ℝ) (ht : t ∈ Icc (-T) 0) : lam t ≤ 32*(l/16) := by
    have ht' : t ∈ Icc a 0 := ⟨w.join.1.trans ht.1,ht.2⟩
    linarith only [w.late t (w.join_late ht),w.nonnegative t ht',s.cap,le_abs_self (lam t-l)]
  have hw (t : ℝ) (_ : t ∈ Icc (-T) 0) : 0 ≤ weight T h r₀ ω t :=
    (StripLinearLow.weight_pos hr he T h t).le
  have h₂ (t : ℝ) (ht : t ∈ Icc (-T) 0) (r : ℝ) (hr' : r ∈ Icc (-T) t) :
      second T h r₀ ω (tiny L) r ≤ 4*r₀*weight T h r₀ ω t := by
    refine (s.square h hh r ⟨hr'.1,hr'.2.trans ht.2⟩).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [weight,ite_eq_right (not_lt.mpr ht.1)]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hr'.2 hh.le)) hr.le).trans (le_add_of_nonneg_right he.le)
  obtain ⟨Φ,hΦ,hfinal,htotal⟩ := (s.equation c₀ hc a CΛ lam B w).2 k hk
  obtain ⟨hN,hz⟩ := u.integrable w hk' hr hρ.bounds
  have hNI (t : ℝ) (ht : t ∈ Icc a (-T)) :
      Real.exp (ρ t*k) * (‖N t‖ + lam t*k*‖constant F (z t)‖) ≤ ω*W := by
    rw [constant_norm]; exact u.first t ht
  have hNJ (t : ℝ) (ht : t ∈ Icc (-T) 0) :
      Real.exp (ρ t*k) * (weightedNorm (phi F) (N t) + ‖constant F (z t)‖) ≤
        second T h r₀ ω (tiny L) t * V := by
    simpa only [constant_norm,min_eq_left hk₁,one_mul] using u.last t ht
  have hC' := zero_le_one.trans hC
  have est := GraphDuhamel.st_lin_high hΦ w.join hk hp hD hC'
    (show 0 < l/16 by linarith only [w.frequency]) hT w.lip.choose_spec.continuousOn
    hl w.nonnegative hI hJ htotal hfinal hρ.early hρ.late (mul_nonneg he.le u.early)
    u.late hr.le hw h₂ (source_input hN hz) hNI hNJ hg
  exact divide s.size s.inverse w.frequency u.early he u.late hr hC' hT
    hg.2.1 est.1 est.2

/-- Uniform choices of the constant and exponent in the energy estimate.
The budget at the overlapping boundary k = 7/2 is the frozen budget. -/
def coeff (A C : ℝ) := max (loss A*(4*(14*A+2))) (Real.sqrt 2*512*C)

def exponent (α CΛ : ℝ) (n₆ : ℕ) := max (StripLinearLow.exponent α CΛ n₆) (power CΛ)

def rate (Z k μ L T : ℝ) := if k ≤ 7/2 then budget Z k μ L else T

def graph (ha : 0 < α) (h1 : α < 1) (hf : Thin α F) (w : Slab a T Q CΛ l lam B)
    (hk : 0 < k) (μ : ℝ) (x : Jet (both F) 1)
    (g : IntervalIntegrable (N + fun t => constant F (z t)) volume a 0) :=
  GraphContinuity.selector ha h1 (w.coeff hk) g w.join x (endpoint ha h1 hf w hk μ) k

theorem graph_solution (ha : 0 < α) (h1 : α < 1) (hf : Thin α F)
    (w : Slab a T Q CΛ l lam B) (hk : 0 < k) (μ : ℝ) (x : Jet (both F) 1)
    (g : IntervalIntegrable (N + fun t => constant F (z t)) volume a 0) :
    let f := graph ha h1 hf w hk μ x g
    GraphFront.Solution F 1 ha h1 (fun t => lam t*k) B
      (N + fun t => constant F (z t)) a 0 a (f a) f := by
  let D := endpoint ha h1 hf w hk μ
  let y := GraphContinuity.branchTrace ha h1 (w.coeff hk) (N + fun t => constant F (z t))
    w.join x (D.branch k)
  have h := GraphContinuity.solve_graph ha h1 (w.coeff hk) g
    (left_mem_Icc.mpr w.start_neg.le) y
  intro f
  have he : f a = y := h.2.1
  rw [he]
  exact h

theorem active (ha : 0 < α) (h1 : α < 1) (hf : Thin α F)
    (w : Slab a T Q CΛ l lam B) (hk : 0 < k)
    (hq : EvolutionGrowth.threshold α ≤ Q) (hl : l⁻¹ ≤ Q)
    (hn : (endpoint ha h1 hf w hk μ).branch k ≠ .zeroInitial) :
    EvolutionGrowth.Regime α Q a 0 (degree α CΛ) (w.coeff hk).κ (w.coeff hk).B := by
  let D := endpoint ha h1 hf w hk μ
  have hlo : D.k₁ ≤ k := le_of_not_gt fun h => hn (ite_eq_left (Or.inl h))
  have hhi : k ≤ 7/2 := le_of_not_gt fun h => hn (ite_eq_left (Or.inr (Or.inl h)))
  exact EvolutionGrowth.Regime.of_Lambda1 (CΛ := CΛ) (C₁ := EvolutionSelected.cutoff α CΛ)
    (lam := lam) (B := B) w.start_neg hq w.frequency hl w.final.symm.le hlo hhi
    w.nonnegative w.lip.choose_spec w.lipB.choose_spec w.anti w.antiB w.derivative

/-- The same selection realizes Lemma 4.7(ii) for the graph estimates. -/
theorem trace_bound (w : Slab a T Q CΛ l lam B) (hk : 0 < k)
    (hq : EvolutionGrowth.threshold α ≤ Q) (hl : l⁻¹ ≤ Q)
    (hU : GraphEndpoint.Control ha h1 F 1 Q) (hμ : 0 ≤ μ)
    {x : Jet (both F) 1} (hx : datum ha h1 hf w hk μ x)
    (g : IntervalIntegrable (N + fun t => constant F (z t)) volume a 0) :
    let f := graph ha h1 hf w hk μ x g
    ‖f a‖ ≤ GraphEndpoint.factor Q (degree α CΛ) 1 * ‖iota F 1 (f a)‖ := by
  intro f
  let D := endpoint ha h1 hf w hk μ
  by_cases hb : D.branch k = .zeroInitial
  · have he : f a = 0 := GraphEndpoint.selector_zero ha h1 (w.coeff hk) w.join hb g x
    rw [he,map_zero,norm_zero,norm_zero,mul_zero]
  have hreg := active ha h1 hf w hk hq hl hb
  have hκ : l*k = (w.coeff hk).κ 0 := by change l*k = lam 0*k; rw [w.final]
  have ht := GraphEndpoint.physical_tests (c := w.coeff hk) (k := k) (le := lam (-T))
    hf ha h1 w.join (Q^(-EvolutionSelected.cutoff α CΛ)) hμ w.frequency.le hκ rfl
  obtain ⟨u,_,hu,hcost⟩ := GraphEndpoint.endpoint hU w.join ht
  have he : x = u := hu x hx
  subst u
  exact GraphEndpoint.selected_bound hreg hU w.join hcost g

theorem positive (s : Ready ha h1 hf Z C A c₀ L l n₆) (hC : 1 ≤ C)
    (hc : c₀ ∈ Ioc (0:ℝ) 1) (hk : 0 < k)
    (hn : cost (degree α CΛ) 1 ≤ n₆) :
    let Q := scaleQ L
    let μ := (L^40)⁻¹
    let h := l*μ
    let T := c₀*L/h
    let r₀ := (L^78)⁻¹
    let ω := Q^n₆ * radius h r₀ (-T)
    ∀ w : Slab a T Q CΛ l lam B, Strip a Q T l A ρ →
    Raw Q μ a T h r₀ ω (tiny L) k V W lam ρ N z →
    ∀ x, datum ha h1 hf w hk μ x →
    ∀ g : IntervalIntegrable (N + fun t => constant F (z t)) volume a 0,
      fv Q a T h r₀ ω k ρ (graph ha h1 hf w hk μ x g) ≤
        coeff A C * rate Z k μ L T * r₀ * V + Q^exponent α CΛ n₆*W := by
  intro Q μ h T r₀ ω w hρ u x hx g
  have hq : 1 ≤ Q := (by norm_num : (1:ℝ) ≤ 4).trans s.size
  have hr : 0 < r₀ := inv_pos.mpr (pow_pos s.scale 78)
  unfold rate
  split
  next hk' =>
    obtain ⟨hN,hz⟩ := u.integrable w hk hr hρ.bounds
    have v : StripLinearLow.Input Q a T CΛ l k A A h r₀ ω V W n₆ lam ρ
        (second T h r₀ ω (tiny L)) N z :=
      ⟨s.size,s.cap,s.upper,hr,u.late,u.early,rfl,hρ.bounds,s.loss,
        s.square h (mul_pos w.frequency (inv_pos.mpr (pow_pos s.scale 40))),hN,hz,u.first,u.last⟩
    refine (StripLinearLow.low_branch s.equation hc ⟨hk,hk'⟩ s.growth s.inverse
      (s.budget k) hn w v x hx).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans (s.budget k))) hr.le)
      u.late) (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq (le_max_left _ _)) u.early)
  next hk' =>
    have hhi := lt_of_not_ge hk'
    let D := endpoint ha h1 hf w hk μ
    have hb : D.branch k = .zeroInitial := ite_eq_left (Or.inr (Or.inl hhi))
    have hg := graph_solution ha h1 hf w hk μ x g
    have he : graph ha h1 hf w hk μ x g a = 0 :=
      GraphEndpoint.selector_zero ha h1 (w.coeff hk) w.join hb g x
    dsimp only at hg
    rw [he] at hg
    refine (high_branch s hC hc hhi.le w hρ u hg).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) w.time) hr.le) u.late)
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq (le_max_right _ _)) u.early)

def reflect (N : ℝ → Jet (both F) 1) : ℝ → Jet (both F) 1 :=
  fun t => jet (both F) 1 (N t)

def scalar (z : ℝ → ℂ) : ℝ → ℂ := fun t => conj (z t)

theorem constant_jet (F : Front) (u : ℂ) :
    jet (both F) 1 (constant F u) = constant F (conj u) := by
  have hd (v : ℂ) : coord (both F) 1 1 (constant F v) = 0 := by
    ext y : 1
    change coord (both F) 1 1 (v •
      VerticalJet.ofContDiffOn (both F) 1 (GraphFront.unique_diff F)
        (fun _ => 1) contDiffOn_const) y = 0
    simp [iteratedDerivWithin_const]
  apply VerticalJet.ext
  intro i
  rw [GraphNegative.coord_jet]
  fin_cases i
  · apply ContinuousMap.ext
    intro y
    change conj (coord (both F) 1 0 (constant F u) y) = coord (both F) 1 0 (constant F (conj u)) y
    rw [GraphDuhamel.constant_value,GraphDuhamel.constant_value]
  · change star (coord (both F) 1 1 (constant F u)) = coord (both F) 1 1 (constant F (conj u))
    rw [hd,hd,star_zero]

theorem norm_jet (u : Jet (both F) 1) :
    weightedNorm (phi F) (jet (both F) 1 u) = weightedNorm (phi F) u := by
  rw [iota_norm,iota_norm,GraphNegative.iota_jet,GraphNegative.pair_norm]

theorem fv_reflect :
    fv Q a T h r₀ ω k ρ (reflect f) = fv Q a T h r₀ ω k ρ f := by
  simp only [fv,reflect,norm_jet]

theorem raw_reflect (u : Raw Q μ a T h r₀ ω δ k V W lam ρ N z) :
    Raw Q μ a T h r₀ ω δ k V W lam ρ (reflect N) (scalar z) := by
  refine ⟨u.late,u.early,(jet (both F) 1).continuous.comp_aestronglyMeasurable u.measurable,
    Complex.conjCLE.continuous.comp_aestronglyMeasurable u.scalar,?_,?_,?_⟩
  · simpa only [reflect,scalar,GraphNegative.jet_norm,Complex.norm_conj] using u.first
  · simpa only [reflect,scalar,norm_jet,Complex.norm_conj] using u.last
  obtain ⟨n,u₀,u₁,hu⟩ := u.jets
  refine ⟨n,u₀,u₁,?_⟩
  simpa only [reflect,scalar,GraphNegative.coord_jet,norm_star,Complex.norm_conj] using hu

theorem force_reflect :
    (fun t => pair F (force lam k (reflect N) (scalar z) t)) = force lam (-k) N z := by
  funext t
  rw [force,force,GraphEnergy.source,GraphEnergy.source,GraphNegative.pair_smul,
    ← GraphNegative.iota_jet,Pi.add_apply,Pi.add_apply,reflect,scalar,
    map_add (jet (both F) 1),GraphNegative.jet_involutive _ _ _,constant_jet]
  simp only [starRingEnd_self_apply,map_mul,Complex.conj_I,Complex.conj_ofReal,mul_neg,
    Complex.ofReal_neg,neg_mul]

/-- Identification of the selected graph with the energy solution.
The zero-initial branch is treated separately, since a frequency lower
bound would be false for arbitrarily small k. -/
theorem graph_selected (ha : 0 < α) (h1 : α < 1) (hf : Thin α F)
    (w : Slab a T Q CΛ l lam B) (hk : 0 < k)
    (hq : EvolutionGrowth.threshold α ≤ Q) (hl : l⁻¹ ≤ Q)
    (μ : ℝ) (x : Jet (both F) 1)
    (g : IntervalIntegrable (N + fun t => constant F (z t)) volume a 0) :
    GraphEndpoint.Selected F ha h1 (w.coeff hk) (-T) (iota F 1 x)
      ((endpoint ha h1 hf w hk μ).branch k) (force lam k N z)
      (fun t => iota F 1 (graph ha h1 hf w hk μ x g t)) := by
  let D := endpoint ha h1 hf w hk μ
  by_cases hb : D.branch k = .zeroInitial
  · unfold graph GraphContinuity.selector
    rw [show (endpoint ha h1 hf w hk μ).branch k = .zeroInitial from hb]
    have he := GraphContinuity.solve_energy ha h1 (w.coeff hk) g
      (left_mem_Icc.mpr w.start_neg.le) 0
    rw [map_zero] at he
    exact he
  exact GraphEndpoint.selector_energy (active ha h1 hf w hk hq hl hb) ha h1 w.join g x D k

theorem negative_selected (ha : 0 < α) (h1 : α < 1) (hf : Thin α F)
    (w : Slab a T Q CΛ l lam B) (hk : 0 < k)
    (hq : EvolutionGrowth.threshold α ≤ Q) (hl : l⁻¹ ≤ Q)
    (μ : ℝ) (x : Jet (both F) 1)
    (g : IntervalIntegrable (reflect N + fun t => constant F (scalar z t)) volume a 0) :
    GraphNegative.NegativeSelected F ha h1 (w.coeff hk) (-T) (pair F (iota F 1 x))
      ((endpoint ha h1 hf w hk μ).branch k) (force lam (-k) N z)
      (fun t => iota F 1 (reflect (graph ha h1 hf w hk μ x g) t)) := by
  let D := endpoint ha h1 hf w hk μ
  have h := graph_selected ha h1 hf w hk hq hl μ x g
  simp only [reflect,GraphNegative.iota_jet]
  rw [← force_reflect]
  by_cases hb : D.branch k = .zeroInitial
  · rw [show (endpoint ha h1 hf w hk μ).branch k = .zeroInitial from hb] at h ⊢
    have he := (GraphNegative.energy_iff (w.coeff hk) ha h1 _ a 0 _).mp h
    rw [map_zero] at he
    exact he
  exact (GraphNegative.selected_iff (active ha h1 hf w hk hq hl hb) w.join ha h1 _ _ _ _).mp h

/-- The signed equation retains |k| inside the radial kernel. The source
is the supplied graph and scalar at the signed input frequency. -/
def Equation (ha : 0 < α) (h1 : α < 1) (k a : ℝ) (lam B : ℝ → ℝ)
    (N : ℝ → Jet (both F) 1) (z : ℝ → ℂ) (f : ℝ → Jet (both F) 1) : Prop :=
  if 0 < k then GraphFront.Solution F 1 ha h1 (fun t => lam t*|k|) B
      (N + fun t => constant F (z t)) a 0 a (f a) f
  else GraphExistence.Solves (fun t => -GraphFront.graphOperator F ha h1 1 (lam t*|k|) (B t))
    (fun t => (-Complex.I * ((lam t*|k| : ℝ):ℂ)) • (N t + constant F (z t))) a 0 a (f a) f

def Selected (ha : 0 < α) (h1 : α < 1) (hf : Thin α F) (w : Slab a T Q CΛ l lam B)
    (hk : k ≠ 0) (μ : ℝ) (x : Jet (both F) 1) (N : ℝ → Jet (both F) 1)
    (z : ℝ → ℂ) (f : ℝ → Jet (both F) 1) : Prop :=
  let hp := abs_pos.mpr hk
  let D := endpoint ha h1 hf w hp μ
  if 0 < k then GraphEndpoint.Selected F ha h1 (w.coeff hp) (-T) (iota F 1 x)
      (D.branch |k|) (force lam k N z) (fun t => iota F 1 (f t))
  else GraphNegative.NegativeSelected F ha h1 (w.coeff hp) (-T) (pair F (iota F 1 x))
      (D.branch |k|) (force lam k N z) (fun t => iota F 1 (f t))

theorem reflected_equation (ha : 0 < α) (h1 : α < 1) (hf : Thin α F)
    (w : Slab a T Q CΛ l lam B) (hk : k < 0) (μ : ℝ) (x : Jet (both F) 1)
    (g : IntervalIntegrable (reflect N + fun t => constant F (scalar z t)) volume a 0) :
    Equation ha h1 k a lam B N z
      (reflect (graph ha h1 hf w (abs_pos.mpr hk.ne) μ x g)) := by
  have hp := abs_pos.mpr hk.ne
  let f := graph ha h1 hf w hp μ x g
  have h := graph_solution ha h1 hf w hp μ x g
  have he := (GraphNegative.graph_iff (w.coeff hp) ha h1
    (reflect N + fun t => constant F (scalar z t)) a (f a) f).mp h
  simp only [Pi.add_apply,reflect,scalar,map_add (jet (both F) 1),constant_jet,
    GraphNegative.jet_involutive _ _ _,starRingEnd_self_apply] at he
  rw [Equation,ite_eq_right (not_lt.mpr hk.le)]
  exact he

/-- Lemma 5.7, energy estimate at every nonzero real frequency. The
direction x is fixed before the source. The solution satisfies the
signed graph equation and the signed energy selection simultaneously,
including the initial trace bound needed by the derivative slots. -/
theorem st_lin (s : Ready ha h1 hf Z C A c₀ L l n₆) (hC : 1 ≤ C)
    (hc : c₀ ∈ Ioc (0:ℝ) 1) (hk : k ≠ 0)
    (hn : cost (degree α CΛ) 1 ≤ n₆) :
    let Q := scaleQ L
    let μ := (L^40)⁻¹
    let h := l*μ
    let T := c₀*L/h
    let r₀ := (L^78)⁻¹
    let ω := Q^n₆ * radius h r₀ (-T)
    let p := |k|
    let hp : 0 < p := abs_pos.mpr hk
    ∀ w : Slab a T Q CΛ l lam B, Strip a Q T l A ρ →
    ∃ x, datum ha h1 hf w hp μ x ∧
      (∀ y, datum ha h1 hf w hp μ y → y = x) ∧
      ∀ (N : ℝ → Jet (both F) 1) (z : ℝ → ℂ) (V W : ℝ),
      Raw Q μ a T h r₀ ω (tiny L) p V W lam ρ N z →
      ∃ f, Equation ha h1 k a lam B N z f ∧ Selected ha h1 hf w hk μ x N z f ∧
        ‖f a‖ ≤ GraphEndpoint.factor Q (degree α CΛ) 1 * ‖iota F 1 (f a)‖ ∧
        fv Q a T h r₀ ω p ρ f ≤
          coeff A C * rate Z p μ L T * r₀ * V + Q^exponent α CΛ n₆*W := by
  intro Q μ h T r₀ ω p hp w hρ
  have hr : 0 < r₀ := inv_pos.mpr (pow_pos s.scale 78)
  have hμ : 0 < μ := inv_pos.mpr (pow_pos s.scale 40)
  obtain ⟨x,hx,hu⟩ := StripLinearLow.unique_datum s.control hf w hp hμ.le
  refine ⟨x,hx,hu,?_⟩
  intro N z V W u
  by_cases hpos : 0 < k
  · obtain ⟨hN,hz⟩ := u.integrable w hp hr hρ.bounds
    let g := source_input hN hz
    let f := graph ha h1 hf w hp μ x g
    refine ⟨f,?_,?_,trace_bound w hp s.growth s.inverse s.control hμ.le hx g,
      positive s hC hc hp hn w hρ u x hx g⟩
    · rw [Equation,ite_eq_left hpos]
      exact graph_solution ha h1 hf w hp μ x g
    · unfold Selected
      dsimp only
      rw [ite_eq_left hpos,show force lam k N z = force lam |k| N z by rw [abs_of_pos hpos]]
      exact graph_selected ha h1 hf w hp s.growth s.inverse μ x g
  have hneg : k < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hk
  have v := raw_reflect u
  obtain ⟨hN,hz⟩ := v.integrable w hp hr hρ.bounds
  let g := source_input hN hz
  let f := graph ha h1 hf w hp μ x g
  refine ⟨reflect f,reflected_equation ha h1 hf w hneg μ x g,?_,?_,?_⟩
  · unfold Selected
    dsimp only
    rw [ite_eq_right hpos,show force lam k N z = force lam (-|k|) N z by rw [abs_of_neg hneg,neg_neg]]
    exact negative_selected ha h1 hf w hp s.growth s.inverse μ x g
  · rw [reflect,GraphNegative.jet_norm,GraphNegative.iota_jet,GraphNegative.pair_norm]
    exact trace_bound w hp s.growth s.inverse s.control hμ.le hx g
  rw [fv_reflect]
  exact positive s hC hc hp hn w hρ v x hx g

end Gsqg.StripLinearHigh

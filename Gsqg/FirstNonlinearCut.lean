module

public import Gsqg.FirstMultiplier
public import Gsqg.SourceCutoff
public import Gsqg.GraphEnergy
public import Gsqg.FirstAnalyticMajorant

@[expose] public section

/-!
# The first strip, Proposition 5.13, Step 4

The regular part of the linear cutoff acts on the full vertical jet. The
rank-one part, including the horizontal periodic correction, pairs against
the energy component only. At k = 0 both outputs are projected out. All
suprema over time are taken with the analytic weight inside the supremum.
-/

noncomputable section

namespace Gsqg.FirstNonlinearCut

open Filter Set MeasureTheory
open scoped ENNReal Real ContDiff Gsqg.GraphFront
open Weighted (Front both)
open SourceCutoff (J)
open GraphFront (phi psi)
open GraphBounds (weightedNorm)
open VerticalJet (coord)
open GraphDuhamel (constant)
open FirstAnalyticMajorant (size size_mul size_add)
open FirstMultiplier (difference coeff)
open GevreyBump (ρ)

variable {I : Type*} {F : Front} {α P l c : ℝ} {N : ℕ} {r : I → ℝ}
variable (ha : 0 < α) (h₁ : α < 1) (hP : 64 ≤ P)

theorem eighth (hp : 64 ≤ P) : 8 ≤ P / 8 := by linarith

/-- The regular part R_d at the physical wavenumber κ = l k. -/
def regular (l : ℝ) (u : I → ℝ → J F) (t : I) (k : ℝ) : J F :=
  if k = 0 then 0 else SourceCutoff.remainder ha h₁ (eighth hP) F (l*k) (u t k)

/-- The y-independent part N⁰. Here e is the trace of the periodic correction. -/
def rank (α P l : ℝ) (e : ℝ → ℝ) (u : I → ℝ → J F) (t : I) (k : ℝ) : ℂ :=
  difference ρ α P l k e * SourceCutoff.mean F (u t k)

@[simp] theorem regular_zero (l : ℝ) (u : I → ℝ → J F) (t : I) :
    regular ha h₁ hP l u t 0 = 0 := ite_eq_left rfl

@[simp] theorem rank_zero (α P l : ℝ) (e : ℝ → ℝ) (u : I → ℝ → J F) (t : I) :
    rank α P l e u t 0 = 0 := by simp [rank]

/-- Exact reconstruction of D'_d - D' + E⁰ away from the projected mode. -/
theorem reconstitute (l : ℝ) (e : ℝ → ℝ) (u : I → ℝ → J F) (t : I) {k : ℝ} (hk : k ≠ 0) :
    SourceCutoff.discrepancy ha h₁ (eighth hP) F (l*k) (u t k) +
        constant F (coeff P (l*k) e * SourceCutoff.mean F (u t k)) =
      regular ha h₁ hP l u t k + constant F (rank α P l e u t k) := by
  rw [SourceCutoff.split, add_assoc, ← map_add, regular, ite_eq_right hk, rank, difference,
    ite_eq_right hk, add_mul]
  rfl

/-- Cauchy–Schwarz against both faces, retaining τ rather than the jet norm. -/
theorem mean_weighted (u : J F) :
    ‖SourceCutoff.mean F u‖ ≤ √2 * weightedNorm (phi F) u := by
  have h := (Graph.zeroth_convolution (K := fun _ : ℝ => (1:ℂ))
    (α := 1) (g := 1) (κ := 1) (by norm_num) (by norm_num)
    aestronglyMeasurable_const (.of_forall fun _ => by simp) (GraphFront.phi_mem F)
    (GraphBounds.weighted_mem (GraphFront.psi_mem F) u) (GraphFront.mass F)).2
  rw [SourceCutoff.mean]
  simp only [Pi.mul_apply] at h
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := both F)
    (f := fun z => (1:ℂ) * phi F z *
      (psi F z * Compactness.rep (coord (both F) 1 0 u) z)) (by
        intro z hz
        simp [GraphExistence.rep_out _ hz])] at h
  rw [← GraphFront.norm_weight F 1, weightedNorm, GraphFront.factor]
  simpa only [Pi.mul_apply, one_mul, mul_one, Complex.ofReal_one, norm_mul,
    Complex.norm_I, Real.one_rpow, mul_assoc] using h

theorem energy_le (u : J F) : weightedNorm (phi F) u ≤ 2 * ‖u‖ := by
  rw [GraphEnergy.norm_embed]
  exact (GraphEnergy.norm_le F 1 u).trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) (norm_nonneg _))

def graph (N : ℕ) (r : I → ℝ) (u : I → ℝ → J F) :=
  size N r (fun t k => ‖u t k‖ₑ)

def energy (N : ℕ) (r : I → ℝ) (u : I → ℝ → J F) :=
  size N r (fun t k => ENNReal.ofReal (weightedNorm (phi F) (u t k)))

def value (N : ℕ) (r : I → ℝ) (i : Fin 2) (u : I → ℝ → J F) :=
  size N r (fun t k => ‖coord (both F) 1 i (u t k)‖ₑ)

def rankMass (N : ℕ) (r : I → ℝ) (z : I → ℝ → ℂ) :=
  size N r (fun t k => ENNReal.ofReal (min 1 |k|) * ‖z t k‖ₑ)

theorem grid_le {u v : I → ℝ → ℝ≥0∞}
    (h : ∀ t (n : ℤ), u t ((n:ℝ)/N) ≤ v t ((n:ℝ)/N)) :
    size N r u ≤ size N r v :=
  tsum_le_tsum fun n => iSup_mono fun t => mul_le_mul_right (h t n) _

theorem size_bound {u v : I → ℝ → ℝ≥0∞} {A : ℝ≥0∞}
    (h : ∀ t (n : ℤ), u t ((n:ℝ)/N) ≤ A * v t ((n:ℝ)/N)) :
    size N r u ≤ A * size N r v := by
  rw [← size_mul]
  exact grid_le h

theorem from_graph (N : ℕ) (r : I → ℝ) (u : I → ℝ → J F) :
    energy N r u ≤ 2 * graph N r u ∧ ∀ i, value N r i u ≤ graph N r u := by
  constructor
  · apply size_bound
    intro t n
    rw [← ofReal_norm, show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (energy_le _)
  · intro i
    apply grid_le
    intro t n
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (VerticalJet.norm_coord_le _ _ _ _)

theorem to_graph (N : ℕ) (r : I → ℝ) (u : I → ℝ → J F) :
    graph N r u ≤ value N r 0 u + value N r 1 u := by
  refine le_trans (grid_le ?_) (size_add N r _ _)
  intro t n
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, VerticalJet.norm_eq_sum (both F) 1,
    Fin.sum_univ_two, ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]

theorem regular_bound (F : Front) :
    ∃ A : ℝ, 0 < A ∧ ∀ P, ∀ hp : 64 ≤ P, ∀ (l : ℝ) (N : ℕ) {I : Type*} (r : I → ℝ) (u : I → ℝ → J F),
      graph N r (regular ha h₁ hp l u) ≤
        ENNReal.ofReal (A * P ^ (-1-α)) * graph N r u := by
  obtain ⟨K,hK,h⟩ := SourceCutoff.regular ha h₁ F
  refine ⟨K / 8 ^ (-1-α),by positivity,?_⟩
  intro P hp l N I r u
  have hp' : 0 < P := by linarith
  apply size_bound
  intro t n
  by_cases hz : (n:ℝ)/N = 0
  · rw [hz, regular_zero, ← ofReal_norm, norm_zero, ENNReal.ofReal_zero]
    exact bot_le
  rw [regular, ite_eq_right hz, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    ((h (P/8) (eighth hp) (l*((n:ℝ)/N))).trans_eq ?_) (norm_nonneg _))
  rw [Real.div_rpow hp'.le (by norm_num)]
  ring

/-- Pairing only against τ is essential for the loss at small nonzero modes.
The symbol bound is needed only on the support of the input. -/
theorem rank_bound {B : ℝ} (e : ℝ → ℝ) (u : I → ℝ → J F) (hB : 0 ≤ B)
    (h : ∀ t (n : ℤ), let k := (n:ℝ)/N
      k ≠ 0 → u t k ≠ 0 → min 1 |k| * ‖difference ρ α P l k e‖ ≤ B) :
    rankMass N r (rank α P l e u) ≤ ENNReal.ofReal (B * √2) * energy N r u := by
  apply size_bound
  intro t n
  let k := (n:ℝ)/N
  change ENNReal.ofReal (min 1 |k|) * ‖rank α P l e u t k‖ₑ ≤
    ENNReal.ofReal _ * ENNReal.ofReal (weightedNorm (phi F) (u t k))
  by_cases hk : k = 0
  · simp [hk]
  by_cases hu : u t k = 0
  · have hm : SourceCutoff.mean F 0 = 0 := by simp [SourceCutoff.mean, Compactness.rep]
    simp [rank, hu, hm]
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (le_min zero_le_one (abs_nonneg _)),
    ← ENNReal.ofReal_mul (by positivity), rank, norm_mul, ← mul_assoc, mul_assoc B]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul (h t n hk hu) (mean_weighted _)
    (norm_nonneg _) hB)

/-- The wave has integer frequencies on the finer grid. No restriction on
the size of its constant coefficient is needed for the high-mode estimate. -/
def IntegerModes (u : I → ℝ → J F) : Prop :=
  ∀ t k, u t k ≠ 0 → ∃ n : ℤ, k = (n:ℝ)

/-- In particular, the zero-extension of an integer wave to the first grid. -/
theorem IntegerModes.assemble (u : I → ℤ → J F) :
    IntegerModes (fun t => Mixed.assemble 0 (u t)) := by
  intro t k hk
  have h : k ∈ range Mixed.integers := by
    by_contra he
    exact hk (by simp [Mixed.assemble, he])
  obtain ⟨n,hn⟩ := h
  exact ⟨n,hn.symm⟩

/-- Drop one horizontal derivative from the wave bound of Step 4. -/
theorem graph_moment (N : ℕ) (r : I → ℝ) (u : I → ℝ → J F) :
    graph N r u ≤ size N r (fun t k => (1 + ENNReal.ofReal |k|) * ‖u t k‖ₑ) := by
  apply grid_le
  intro t n
  exact le_mul_of_one_le_left' le_self_add

theorem wave_bound {B : ℝ} (e : ℝ → ℝ) (u : I → ℝ → J F)
    (hw : IntegerModes u) (hB : 0 ≤ B)
    (h : ∀ n : ℤ, let k := (n:ℝ)/N
      1 ≤ |k| → ‖difference ρ α P l k e‖ ≤ B) :
    rankMass N r (rank α P l e u) ≤ ENNReal.ofReal (B * √2) * energy N r u := by
  refine rank_bound e u hB ?_
  intro t n k hk hu
  obtain ⟨m,hm⟩ := hw t k hu
  have hm0 : m ≠ 0 := by rintro rfl; simp [hm] at hk
  have h1 : 1 ≤ |k| := by rw [hm]; exact_mod_cast Int.one_le_abs hm0
  rw [min_eq_left h1, one_mul]
  exact h n h1

/-- Before normalizing by r₀² and Λᵢ. -/
structure Bound (N : ℕ) (r : I → ℝ) (G : I → ℝ → J F) (z : I → ℝ → ℂ) (B : ℝ≥0∞) :
    Prop where
  tau : energy N r G ≤ B
  sigma0 : value N r 0 G ≤ B
  sigma1 : value N r 1 G ≤ B
  scalar : rankMass N r z ≤ B

theorem bound {G : I → ℝ → J F} {z : I → ℝ → ℂ} {B : ℝ≥0∞}
    (hg : 2 * graph N r G ≤ B) (hz : rankMass N r z ≤ B) : Bound N r G z B := by
  obtain ⟨he,hv⟩ := from_graph N r G
  have hv' : graph N r G ≤ B := (le_mul_of_one_le_left' (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans hg
  exact ⟨he.trans hg, (hv 0).trans hv', (hv 1).trans hv', hz⟩

section Scale

/-- The ceiling in the choice N = ⌈L^(200/α)⌉ cannot hurt. This estimate
uses only the fixed upper bound on λ_f. -/
theorem power {A L : ℝ} (hL : 0 < L) (ha : 0 < α) (hl : l ∈ Ioc 0 A) :
    let P := 2*π / (l/(FirstScale.waveCount α L : ℝ))
    P ^ (-α) ≤ A^α / L^200 := by
  intro P
  have hn : L ^ (200/α) ≤ (FirstScale.waveCount α L : ℝ) := Nat.le_ceil _
  have hn' := (Real.rpow_pos_of_pos hL (200/α)).trans_le hn
  have hl' := hl.1
  have h0 : 0 < P := by unfold P; positivity
  have h : P⁻¹ ≤ A / L ^ (200/α) := by
    rw [show P⁻¹ = (l / (FirstScale.waveCount α L:ℝ))/(2*π) from inv_div _ _]
    exact (div_le_self (by positivity) (by linarith [Real.pi_gt_three])).trans
      (div_le_div₀ (hl'.le.trans hl.2) hl.2 (by positivity) hn)
  rw [Real.rpow_neg h0.le, ← Real.inv_rpow h0.le]
  refine (Real.rpow_le_rpow (by positivity) h ha.le).trans_eq ?_
  rw [Real.div_rpow (hl'.le.trans hl.2) (by positivity),
    ← Real.rpow_mul hL.le, div_mul_cancel₀ _ ha.ne', ← Real.rpow_natCast]
  norm_num

private theorem absorb {C M L : ℝ} {n : ℕ} (hL : 0 < L) (he : C*M ≤ L) :
    C * (M / L^(n+1)) ≤ (L^n)⁻¹ := by
  rw [← mul_div_assoc, div_le_iff₀ (by positivity), pow_succ, ← mul_assoc,
    inv_mul_cancel₀ (by positivity), one_mul]
  exact he

include ha h₁ in
theorem cost {C : ℝ} (hC : 0 ≤ C) (A : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ l ∈ Ioc 0 A,
      let P := 2*π / (l/(FirstScale.waveCount α L : ℝ))
      C * P ^ (-α) ≤ (L^199)⁻¹ ∧ C * P ^ (-1-α) ≤ (L^399)⁻¹ := by
  filter_upwards [eventually_ge_atTop (2:ℝ), FirstMultiplier.period_large ha h₁ 1 A,
    eventually_ge_atTop (C*A^α), eventually_ge_atTop (C*(A^α)^2)] with L hL hP h1 h2
  intro l hl P
  have h0 : 0 < L := by linarith
  have hp : 1 ≤ P := le_trans (by norm_num) (hP l hl).1
  have hp' : 0 < P := zero_lt_one.trans_le hp
  have ht : P ^ (-α) ≤ A^α / L^200 := power h0 ha hl
  constructor
  · exact (mul_le_mul_of_nonneg_left ht hC).trans (absorb h0 h1)
  · have hs : P ^ (-1-α) ≤ (A^α)^2 / L^400 := by
      calc
        _ ≤ P ^ (-α + -α) := Real.rpow_le_rpow_of_exponent_le hp (by linarith)
        _ = (P ^ (-α))^2 := by rw [Real.rpow_add hp', sq]
        _ ≤ (A^α/L^200)^2 := pow_le_pow_left₀ (by positivity) ht 2
        _ = _ := by rw [div_pow, ← pow_mul]
    exact (mul_le_mul_of_nonneg_left hs hC).trans (absorb h0 h2)

end Scale


/-- A common constant for the two high-mode estimates, and a separate
low-mode cost. Uniform in the radius function and in the time set. -/
theorem estimates (F : Front) (hc : 0 < c) (K : ℕ → ℝ) :
    ∃ B D : ℝ, 0 < B ∧ 0 < D ∧
      ∀ {N : ℕ}, 0 < N → ∀ l, c ≤ l →
      let P := 2*π / (l/(N:ℝ))
      ∀ hp : 64 ≤ P, 8/c^2 ≤ P → ∀ e, FirstMultiplier.Trace P α e K →
      ∀ {I : Type*} (r : I → ℝ) (u : I → ℝ → J F),
      2 * graph N r (regular ha h₁ hp l u) ≤
        ENNReal.ofReal (B * P ^ (-1-α)) * graph N r u ∧
      rankMass N r (rank α P l e u) ≤
        ENNReal.ofReal (D * P ^ (-α)) * energy N r u ∧
      (IntegerModes u → rankMass N r (rank α P l e u) ≤
        ENNReal.ofReal (B * P ^ (-1-α)) * graph N r u) := by
  obtain ⟨A,hA,hg⟩ := regular_bound ha h₁ F
  obtain ⟨J₀,hJ,hj⟩ := FirstMultiplier.low_difference TruncatedDrift.gevrey_window
    GevreyBump.cutoff.smooth GevreyBump.even ha h₁ hc K
  obtain ⟨H,hH,hh⟩ := FirstMultiplier.high_difference TruncatedDrift.gevrey_window
    GevreyBump.cutoff.smooth GevreyBump.even ha h₁ hc K
  refine ⟨max (2*A) (2*H*√2), J₀*√2, lt_max_of_lt_left (by positivity), by positivity, ?_⟩
  intro N hN l hl P hp hd e he I r u
  have h0 : 0 < P := by linarith
  have hlat := FirstMultiplier.lattice hN (hc.trans_le hl)
  refine ⟨?_,?_,?_⟩
  · refine (mul_le_mul_right (hg P hp l N r u) 2).trans ?_
    rw [← mul_assoc, show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num), ← mul_assoc]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) _
  · rw [mul_right_comm J₀]
    exact rank_bound e u (by positivity) fun _ n _ _ => hj P l _ e hp hl he (hlat n)
  · intro hw
    refine (wave_bound e u hw (B := H*P^(-1-α)) (by positivity)
      (fun n => hh P l _ e hp hd hl he (hlat n))).trans ?_
    refine (mul_le_mul_right (from_graph N r u).1 _).trans ?_
    rw [← mul_assoc, mul_comm _ (2:ℝ≥0∞), show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num), mul_right_comm H, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))) _

private theorem transfer {M A a y p z : ℝ} {d g X : ℝ≥0∞} (hp : 0 ≤ p) (hA : 0 ≤ A)
    (ha : 0 ≤ a) (hd : d ≤ ENNReal.ofReal (A*p) * g)
    (hg : g ≤ ENNReal.ofReal (M*a) * X)
    (hc : A*M*p ≤ y) (hy : y*a ≤ z) : d ≤ ENNReal.ofReal z * X := by
  refine hd.trans ((mul_le_mul_right hg _).trans ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc, mul_right_comm A]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
    ((mul_le_mul_of_nonneg_right hc ha).trans hy)) X

private theorem wave_power {L : ℝ} (hL : 1 ≤ L) :
    (L^399)⁻¹ * (L^78)⁻¹ ≤ (L^476)⁻¹ := by
  rw [← mul_inv, ← pow_add]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hL (by norm_num))

private theorem energy_power {L : ℝ} (hL : 1 ≤ L) :
    (L^199)⁻¹ * (L^73)⁻¹ ≤ (L^266)⁻¹ := by
  rw [← mul_inv, ← pow_add]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hL (by norm_num))

private theorem graph_power {L : ℝ} (hL : 1 ≤ L) :
    (L^399)⁻¹ * L^122 ≤ (L^266)⁻¹ := by
  have h : 0 < L := zero_lt_one.trans_le hL
  rw [inv_mul_eq_div, ← one_div (L^266), div_le_div_iff₀ (by positivity) (by positivity),
    one_mul, ← pow_add]
  exact pow_le_pow_right₀ hL (by norm_num)

/-- At the rounded period of §5.13, the integer wave and the arbitrary
lattice difference give the required powers before division by r₀².
There is no restriction on the time set or the variation of r. -/
theorem actual (F : Front) (hc : 0 < c) (A : ℝ) {M : ℝ} (hM : 0 ≤ M)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f 1) :
    ∀ᶠ L : ℝ in atTop, ∀ l ∈ Icc c A,
      let N := FirstScale.waveCount α L
      let P := 2*π / (l/(N:ℝ))
      let e := FirstMultiplier.dilate f P α
      ∃ hP : 64 ≤ P, ∀ {I : Type*} (r : I → ℝ) (u : I → ℝ → J F),
        (IntegerModes u → graph N r u ≤ ENNReal.ofReal (M * (L^78)⁻¹) →
          Bound N r (regular ha h₁ hP l u) (rank α P l e u) (ENNReal.ofReal ((L^476)⁻¹))) ∧
        (∀ Z : ℝ≥0∞, graph N r u ≤ ENNReal.ofReal (L^122) * Z →
          energy N r u ≤ ENNReal.ofReal ((L^73)⁻¹) * Z →
          Bound N r (regular ha h₁ hP l u) (rank α P l e u) (ENNReal.ofReal ((L^266)⁻¹) * Z)) := by
  obtain ⟨K,hK⟩ := FirstMultiplier.trace_scaled hf hp α
  obtain ⟨B,D,hB,hD,h⟩ := estimates ha h₁ F hc K
  filter_upwards [eventually_ge_atTop (2:ℝ), FirstMultiplier.period_large ha h₁ c A,
    cost ha h₁ (mul_nonneg hB.le hM) A, cost ha h₁ hB.le A,
    cost ha h₁ hD.le A] with L hL hP hW hG hE
  intro l hl N P e
  have hl' : l ∈ Ioc 0 A := ⟨hc.trans_le hl.1, hl.2⟩
  obtain ⟨hp',hd⟩ := hP l hl'
  have hp0 : 0 < P := lt_of_lt_of_le (by norm_num) hp'
  have hN : 0 < N := (FirstScale.first_amplitude_pos ha h₁ hL hl'.1).1
  have h1 : 1 ≤ L := by linarith
  have h0 : 0 < L := by linarith
  refine ⟨hp',?_⟩
  intro I r u
  obtain ⟨hg,he,hw⟩ := h hN l hl.1 hp' hd e (hK P hp0) r u
  constructor
  · intro hu hs
    have hs' : graph N r u ≤ ENNReal.ofReal (M * (L^78)⁻¹) * 1 := by rwa [mul_one]
    have applyWave {d : ℝ≥0∞} (hd : d ≤ ENNReal.ofReal (B * P ^ (-1-α)) * graph N r u) :
        d ≤ ENNReal.ofReal ((L^476)⁻¹) := by
      rw [← mul_one (ENNReal.ofReal _)]
      exact transfer (p := P ^ (-1-α)) (a := (L^78)⁻¹)
        (by positivity) hB.le (by positivity) hd hs' (hW l hl').2 (wave_power h1)
    exact bound (applyWave hg) (applyWave (hw hu))
  · intro Z hz hu
    have hg' : graph N r u ≤ ENNReal.ofReal (1 * L^122) * Z := by rwa [one_mul]
    have he' : energy N r u ≤ ENNReal.ofReal (1 * (L^73)⁻¹) * Z := by rwa [one_mul]
    have hb' : B*1 * P^(-1-α) ≤ (L^399)⁻¹ := by rw [mul_one]; exact (hG l hl').2
    have hc' : D*1 * P^(-α) ≤ (L^199)⁻¹ := by rw [mul_one]; exact (hE l hl').1
    exact bound (transfer (p := P ^ (-1-α)) (a := L^122)
      (by positivity) hB.le (by positivity) hg hg' hb' (graph_power h1))
      (transfer (p := P ^ (-α)) (a := (L^73)⁻¹) (by positivity) hD.le (by positivity)
        he he' hc' (energy_power h1))

section Dependence

/-- The scalar pairing is continuous linear, including at the jet endpoints. -/
def pairing (F : Front) : J F →L[ℂ] ℂ := by
  have hi : Function.Injective (constant F) := by
    intro a b hab
    rw [← sub_eq_zero, ← norm_eq_zero, ← GraphDuhamel.constant_norm (F := F),
      map_sub, hab, sub_self, norm_zero]
  let m : J F →ₗ[ℂ] ℂ := {
    toFun := SourceCutoff.mean F
    map_add' := by
      intro x y
      apply hi
      rw [map_add, SourceCutoff.mean_eq, SourceCutoff.mean_eq, SourceCutoff.mean_eq, map_add]
    map_smul' := by
      intro a x
      apply hi
      simp only [RingHom.id_apply, map_smul, SourceCutoff.mean_eq] }
  exact m.mkContinuous _ (SourceCutoff.mean_bound F)

theorem regular_sub (l : ℝ) (u v : I → ℝ → J F) :
    regular ha h₁ hP l (u-v) = regular ha h₁ hP l u - regular ha h₁ hP l v := by
  funext t k
  by_cases hk : k = 0 <;> simp [regular, hk]

theorem rank_sub (α P l : ℝ) (e : ℝ → ℝ) (u v : I → ℝ → J F) :
    rank α P l e (u-v) = rank α P l e u - rank α P l e v := by
  funext t k
  change difference ρ α P l k e * pairing F (u t k - v t k) =
    difference ρ α P l k e * pairing F (u t k) - difference ρ α P l k e * pairing F (v t k)
  rw [map_sub, mul_sub]

theorem continuous_time [TopologicalSpace I] (l : ℝ) (e : ℝ → ℝ)
    (u : I → ℝ → J F) (k : ℝ) (hu : Continuous (fun t => u t k)) :
    Continuous (fun t => regular ha h₁ hP l u t k) ∧
    Continuous (fun t => rank α P l e u t k) := by
  constructor
  · by_cases hk : k = 0
    · subst k
      simp only [regular_zero]
      exact continuous_const
    simp only [regular, ite_eq_right hk]
    exact (SourceCutoff.remainder ha h₁ (eighth hP) F (l*k)).continuous.comp hu
  · exact (continuous_const (y := difference ρ α P l k e)).mul ((pairing F).continuous.comp hu)

end Dependence
end Gsqg.FirstNonlinearCut

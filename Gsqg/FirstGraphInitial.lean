module

public import Gsqg.FirstParity
public import Gsqg.FirstMultiplier
public import Gsqg.SlowProfile

@[expose] public section

/-!
# Initial graph on the first strip

The initial remainder is a trigonometric polynomial, even when the source
has infinitely many lattice frequencies. Strict splitting is essential here.
We estimate derivatives of any given order on the two closed bands using
the growing eigenvector at that order. All orders describe the same trace.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Gsqg.GraphFront Real ContDiff ENNReal

namespace Gsqg.FirstGraphInitial

open Weighted (Front both)
open FirstMass (Family Scalar Admissible size)
open FirstLinear (Ready freq energy)
open VerticalJet (Jet component coord)
open GraphEnergy (iota toFun)
open LevelComparison (Bounded domain)
open CriticalBand (Thin)

set_option maxHeartbeats 600000
set_option maxRecDepth 2000

variable {F : Front} {m N : ℕ} {α L l μ T C Z U k R : ℝ}
  {ha : 0 < α} {h1 : α < 1} {hf : Thin α F}
  {f A : Family F} {b : Scalar}

/-- Positive and negative frequencies use the same strict test. -/
def splitMode (ha : 0 < α) (h1 : α < 1) (hf : Thin α F) (l k μ : ℝ) : Prop :=
  0 < |k| ∧ l*μ < l*|k| * EvolutionFrozen.branchRate ha h1 hf (le_refl 0) (l*|k|)

theorem unsplit (hl : 0 < l) (h : ¬ splitMode ha h1 hf l k μ)
    (u : ℝ → Jet (both F) 1) (z : ℝ → ℂ) :
    energy ha h1 hf l k μ T u z (-T) = 0 := by
  by_cases hk : k = 0
  · subst k; rw [FirstLinear.energy_zero]; rfl
  have hp := abs_pos.mpr hk
  have ht := not_lt.mp (fun hh => h ⟨hp,hh⟩)
  have he := FirstLinear.input_eq ha h1 hl hp
  have ht' : (Dispersion.input ha h1 (le_refl 0) (l*|k|)).κ *
      EvolutionFrozen.branchRate ha h1 hf (le_refl 0) (l*|k|) ≤ l*μ := by rw [he]; exact ht
  rw [energy,ite_eq_right hk]
  split
  next hpos =>
    rw [abs_of_pos hpos] at ht'
    exact FirstTrace.initial_zero ht' _ _ _
  dsimp only
  rw [FirstLinear.select,FirstTrace.initial_zero ht',map_zero]

theorem lift_energy (hc : GraphEndpoint.Control ha h1 F m R)
    (hl : 0 < l) (hμ : 0 ≤ μ) (k : ℝ) (u : ℝ → Jet (both F) 1) (z : ℝ → ℂ) :
    ∃ v : Jet (both F) m, iota F m v = energy ha h1 hf l k μ T u z (-T) ∧
      ‖v‖ ≤ R * ‖energy ha h1 hf l k μ T u z (-T)‖ := by
  by_cases hk : k = 0
  · subst k; rw [FirstLinear.energy_zero]; exact ⟨0,by simp⟩
  rw [energy,ite_eq_right hk]
  split
  next hpos => exact FirstTrace.initial ha h1 hf hc hl hpos hμ _
  exact FirstTrace.negative ha h1 hf hc hl (abs_pos.mpr hk) hμ _

def box (N : ℕ) : Finset ℤ := Finset.Icc (-(4 * (N : ℤ))) (4 * (N : ℤ))

theorem outside (hN : 0 < N) {j : ℤ} (hj : j ∉ box N) :
    7/2 ≤ |freq N j| := by
  by_contra! hh
  have hp : (0:ℝ) < N := by positivity
  rw [freq,abs_div,abs_of_pos hp,div_lt_iff₀ hp] at hh
  have hu : |(j:ℝ)| ≤ 4 * N := by linarith
  have hu' : |j| ≤ 4 * (N:ℤ) := by exact_mod_cast hu
  exact hj (Finset.mem_Icc.mpr (abs_le.mp hu'))

/-- The Fourier graph is written on the full lattice. -/
def graph (l T : ℝ) (N : ℕ) (f : Family F) (z : Point) : ℝ :=
  (∑' j : ℤ, Multilinear.phase (freq N j * (l*z.1)) * toFun F 1 (f j (-T)) z.2).re

theorem graph_eq (hN : 0 < N) {u : FirstParity.Coeff F}
    (hu : Integrable u (Mixed.first N hN)) (he : ∀ j, u (Mixed.firstGrid N hN j) = f j (-T))
    (l : ℝ) (z : Point) :
    graph l T N f z = (FirstParity.field hN u (l*z.1) z.2).re := by
  rw [FirstParity.field_tsum hu]
  simp only [he]
  simp only [graph,Mixed.firstGrid_apply,freq]

def shift (l : ℝ) (N : ℕ) (j : ℤ) : ℝ := l * freq N (-j)

theorem phase (l : ℝ) (N : ℕ) (j : ℤ) (x : ℝ) :
    FirstMultiplier.phase (shift l N j) x = Multilinear.phase (freq N j * (l*x)) := by
  unfold shift freq FirstMultiplier.phase Multilinear.phase
  congr 1
  push_cast
  ring

theorem periodic (hl : 0 < l) (hN : 0 < N) (T : ℝ) (f : Family F) (x y : ℝ) :
    graph l T N f (x + 2*π/(l/N),y) = graph l T N f (x,y) := by
  unfold graph
  apply congrArg Complex.re
  apply tsum_congr
  intro j
  dsimp only
  rw [← phase,← phase,show FirstMultiplier.phase (shift l N j) (x+2*π/(l/N)) =
    FirstMultiplier.phase (shift l N j) x from FirstMultiplier.lattice hN hl (-j) x]

/-- Horizontal derivatives after inserting the physical scale λ_f. -/
def horizontal (l : ℝ) (N : ℕ) (v : ℤ → Jet (both F) m) (i : ℕ) (x : ℝ) :=
  ∑ j ∈ box N, (FirstMultiplier.phase (shift l N j) x *
    (-Complex.I * (shift l N j : ℂ))^i) • v j

theorem chain (l : ℝ) (N : ℕ) (v : ℤ → Jet (both F) m) :
    SlowProfile.Chain (horizontal l N v) := by
  intro i x
  unfold horizontal
  apply HasDerivAt.fun_sum
  intro j _
  rw [pow_succ',← mul_assoc]
  exact ((FirstMultiplier.phase_deriv (shift l N j) x).mul_const _).smul_const (v j)

theorem horizontal_bound {v : ℤ → Jet (both F) m} {i n : ℕ} (hi : i ≤ n)
    {l K : ℝ} (hl : 0 < l) (hv : ∑ j ∈ box N, ‖v j‖ ≤ K) (x : ℝ) (hN : 0 < N) :
    ‖horizontal l N v i x‖ ≤ (1+4*l)^n * K := by
  have h : ∀ j ∈ box N, |shift l N j| ≤ 1+4*l := by
    intro j hj
    have hj' : |j| ≤ 4 * (N:ℤ) := abs_le.mpr (Finset.mem_Icc.mp hj)
    have hp : 0 < (N:ℝ) := by positivity
    have hv' : |(j:ℝ)| ≤ 4 * (N:ℝ) := by exact_mod_cast hj'
    rw [shift,abs_mul,abs_of_pos hl,freq,abs_div,Int.cast_neg,abs_neg,abs_of_pos hp]
    linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).mpr hv') hl.le]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans
    ((Finset.mul_sum _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left hv (by positivity))))
  intro j hj
  rw [norm_smul,norm_mul,FirstMultiplier.phase_norm,one_mul,norm_pow,norm_mul,norm_neg,
    Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (abs_nonneg _) (h j hj) _).trans
    (pow_le_pow_right₀ (by linarith) hi)) (norm_nonneg _)

/-- Selection is the pointwise identity provided by the linear lattice solve. -/
def Selected (ha : 0 < α) (h1 : α < 1) (hf : Thin α F) (l μ T : ℝ)
    (N : ℕ) (f A : Family F) (b : Scalar) : Prop :=
  ∀ j, EqOn (fun t => iota F 1 (f j t))
    (energy ha h1 hf l (freq N j) μ T (A j) (b j)) (Icc (-T) 0)

section Selection
variable (w : Ready ha h1 hf Z C U L l μ T) (s : Selected ha h1 hf l μ T N f A b)
include w s

theorem only_split {j : ℤ} (hj : f j (-T) ≠ 0) :
    splitMode ha h1 hf l (freq N j) μ ∧ |freq N j| < 7/2 := by
  have h : energy ha h1 hf l (freq N j) μ T (A j) (b j) (-T) ≠ 0 := by
    intro he
    apply hj
    apply GraphEnergy.iota_injective F 1
    exact (s j (left_mem_Icc.mpr (neg_nonpos.mpr w.time.le))).trans
      (he.trans (map_zero _).symm)
  exact ⟨by_contra fun ht => h (unsplit w.weight ht _ _),
    lt_of_not_ge (fun ht => h (FirstLinear.initial_zero w ht))⟩

theorem vertical (hc : GraphEndpoint.Control ha h1 F (m+1) R) :
    ∃ v : ℤ → Jet (both F) (m+1), (∀ j, GraphFront.lower F (show 1 ≤ m+1 by omega)
      (v j) = f j (-T)) ∧ ∀ j, ‖v j‖ ≤ R * ‖iota F 1 (f j (-T))‖ := by
  choose v hv hb using fun j => lift_energy (hf := hf) (T := T) hc w.weight w.pos.le
    (freq N j) (A j) (b j)
  have he (j : ℤ) : iota F 1 (f j (-T)) =
      energy ha h1 hf l (freq N j) μ T (A j) (b j) (-T) :=
    s j (left_mem_Icc.mpr (neg_nonpos.mpr w.time.le))
  exact ⟨v,fun j => FirstTrace.compatible (by omega) ((he j).trans (hv j).symm),
    fun j => by rw [he]; exact hb j⟩

theorem graph_sheet (hN : 0 < N) {v : ℤ → Jet (both F) (m+1)}
    (hv : ∀ j, GraphFront.lower F (show 1 ≤ m+1 by omega) (v j) = f j (-T)) :
    graph l T N f = SlowProfile.sheet 0 (horizontal l N v 0) := by
  funext z
  rw [graph,tsum_eq_sum (s := box N)]
  · rw [SlowProfile.sheet,SlowProfile.get_eq,VerticalJet.component_eq _ _ (Nat.zero_le _)]
    have eq (j : ℤ) : toFun F 1 (f j (-T)) z.2 = toFun F (m+1) (v j) z.2 := by
      rw [← hv,toFun,toFun,GraphFront.lower_zero]
    simp only [horizontal,pow_zero,mul_one,phase,map_sum,map_smul,eq]
    by_cases hz : z.2 ∈ both F
    · simp only [toFun,Compactness.rep_of_mem _ hz,sum_apply,smul_apply,smul_eq_mul]
      rfl
    simp only [toFun,GraphExistence.rep_out _ hz,mul_zero,Finset.sum_const_zero]
  intro j hj
  have hz : f j (-T) = 0 := by
    by_contra hp
    exact (not_lt.mpr (outside hN hj)) (only_split w s hp).2
  simp [hz,toFun,VerticalJet.rep_zero]

end Selection

open FirstLinearSplit (energy_bound fv_nonneg fi_nonneg)

/-- Initial energy uses the least favorable discount L⁻⁵. -/
theorem energy_size (hL : 1 ≤ L) (hl : 0 < l) (hk : 0 ≤ k)
    {x : ℝ → Jet (both F) 1} (hx : ContinuousOn x (Icc (-(L^40)) 0)) :
    ‖iota F 1 (x (-(L^40)))‖ ≤ (L^73)⁻¹ * size L l k x := by
  have hp := zero_lt_one.trans_le hL
  let T := L^40
  let μ := T⁻¹
  let r := (L^78)⁻¹
  let d := StripLinearNorm.discount L μ k
  let X := FirstAnalytic.fv l T k r x
  let Y := FirstLinearSplit.fi l T k r μ 0 x
  let W := FirstLinearSplit.fi l T k r μ 1 x
  have ht : 0 < T := pow_pos hp _
  have hm : 0 < μ := inv_pos.mpr ht
  have hr : 0 < r := inv_pos.mpr (pow_pos hp _)
  have hX : 0 ≤ X := fv_nonneg ht.le hx hr l k
  have hY : 0 ≤ Y := fi_nonneg ht.le hx hr hm l k 0
  have hW : 0 ≤ W := fi_nonneg ht.le hx hr hm l k 1
  have hd : (L^5)⁻¹ ≤ d := by
    unfold d StripLinearNorm.discount
    split
    · exact le_rfl
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hL)
  have he := energy_bound hx hr l k (left_mem_Icc.mpr (neg_nonpos.mpr ht.le))
  rw [FirstAnalytic.rho_initial] at he
  have hx' := GraphDuhamel.iota_le_weighted (x (-T))
  refine hx'.trans ((le_mul_of_one_le_left ((norm_nonneg _).trans hx')
    (Real.one_le_exp_iff.mpr (show 0 ≤ l/16 * k by positivity))).trans (he.trans ?_))
  change r*X ≤ (L^73)⁻¹ * ((1+k) * (d*X+Y+W))
  rw [show r = (L^73)⁻¹ * (L^5)⁻¹ by unfold r; field_simp,mul_assoc]
  have hd' := (inv_nonneg.mpr (pow_nonneg hp.le 5)).trans hd
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hd hX).trans
    ((le_add_of_le_of_nonneg (le_add_of_nonneg_right hY) hW).trans
      (le_mul_of_one_le_left (by positivity) (by linarith)))) (by positivity)

theorem mass (hL : 1 ≤ L) (hl : 0 < l)
    (h : ∀ j, ContinuousOn (f j) (Icc (-(L^40)) 0))
    {a : ℝ} (ha' : 0 ≤ a) (ha : FirstMass.nm L l N f ≤ ENNReal.ofReal a) :
    ∑ j ∈ box N, ‖iota F 1 (f j (-(L^40)))‖ ≤ (L^73)⁻¹ * a := by
  have hp := zero_lt_one.trans_le hL
  have hb (j : ℤ) := energy_size hL hl (show 0 ≤ FirstMass.p N j from abs_nonneg _) (h j)
  refine (Finset.sum_le_sum fun j _ => hb j).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply (ENNReal.ofReal_le_ofReal_iff ha').mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => nonneg_of_mul_nonneg_right
    ((norm_nonneg _).trans (hb j)) (by positivity))]
  exact (sum_le_tsum _).trans ha

/-- This bound applies also to a difference of selected remainders.
No power of the size of the lattice occurs in the constant. -/
theorem difference (w : Ready ha h1 hf Z C U L l (L^40)⁻¹ (L^40))
    (s : Selected ha h1 hf l (L^40)⁻¹ (L^40) N f A b)
    (hc : GraphEndpoint.Control ha h1 F (m+1) R) (hr : 0 ≤ R) (hN : 0 < N)
    (hcont : ∀ j, ContinuousOn (f j) (Icc (-(L^40)) 0))
    {a : ℝ} (ha' : 0 ≤ a) (hb : FirstMass.nm L l N f ≤ ENNReal.ofReal a) :
    Bounded (domain F.ε) m (2^m * ((1+4*l)^m * (R * ((L^73)⁻¹ * a))))
      (graph l (L^40) N f) := by
  obtain ⟨v,hv,hb'⟩ := vertical w s hc
  have hl := w.weight
  have hp := zero_lt_one.trans_le w.level
  have hsum : ∑ j ∈ box N, ‖v j‖ ≤ R * ((L^73)⁻¹ * a) := by
    refine (Finset.sum_le_sum fun j _ => hb' j).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (mass w.level hl hcont ha' hb) hr
  have hu := LevelComparison.dense_domain F.small.1
  have hg := chain l N v
  rw [domain,← LevelVelocity.both_eq] at hu
  rw [graph_sheet w s hN hv,domain,← LevelVelocity.both_eq]
  apply Bounded.of_mixed (uniqueDiffOn_univ.prod (GraphFront.unique_diff F)) hu
    (hg.smooth (GraphFront.both_local F) (GraphFront.unique_diff F) 0 0 (by omega)) (by positivity)
  intro i j hij z hz
  rw [hg.identity (GraphFront.both_local F) (show i+j ≤ m+1 by omega) hz]
  exact (SlowProfile.get_bound _ _ (interior_subset hz).2).trans
    (horizontal_bound (by omega) hl hsum z.1 hN)

end Gsqg.FirstGraphInitial

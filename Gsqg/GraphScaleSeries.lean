module

public import Gsqg.GraphScale
public import Gsqg.GraphTameHigh

@[expose] public section

/-!
# Joint scale and cutoff variation of the nonlinear graph series

Lemma 3.20(c), second estimate. We compare the actual Fourier tuples
before pushing forward by addition. At most m+2 slots are estimated
with the high norm, even when both the phase and the overall horizontal
derivative are charged to different slots.
-/

noncomputable section
open MeasureTheory Set Filter Finset
open scoped ENNReal
namespace Gsqg.GraphScaleSeries

open GraphScale (rescale profileCost profile_cost_bound)
open Multilinear (majorant strip frequencies mode spectral phase norm_phase)
open VerticalJet (Jet component)
open ModeCount (Index slots degree through value ell)
open ModeIntegral (Family bound_rep)
open Compactness (rep)
open TruncatedDrift (Window)
open GraphTameHigh (Profile)
open GraphFrequency (StripMeasure)

variable {m n : ℕ} {E : Set ℝ} [CompactSpace E]
    {ρ : ℝ → ℝ} {L l d b r : ℝ}
    {a : Index (Fin n)} (P : Family (Fin n) E (m+1))

/-- A common notation for both the finite and infinite cutoff. -/
structure Change (χ : ℝ → ℝ) (b : ℝ) : Prop where
  nonneg : 0 ≤ b
  measurable : Measurable χ
  bound : ∀ x, |χ x| ≤ 1
  kind : χ = (fun _ => 1) ∨ ∃ (ρ : ℝ → ℝ) (d : ℝ),
    Window ρ ∧ 8 ≤ d ∧ χ = (fun x => ρ (x/d)) ∧ b = d

variable {χ : ℝ → ℝ}

def replace (hχ : Change χ b) : Family (Fin n) E (m+1) :=
  { P with χ := χ, cutoff := hχ.measurable, cutoff_bound := hχ.bound }

def error (α b : ℝ) := b^(-1-α)

theorem error_zero {α : ℝ} (hα : 0 < α) : error α 0 = 0 :=
  Real.zero_rpow (by linarith)

def tailCost (α : ℝ) := 12 * 2^(α+1) / (α+1)
def massK (α : ℝ) := ∫ z, majorant α z ∂strip
def cost (_α c : ℝ) (q : ℝ → ℂ) (m : ℕ) := c * profileCost q m

theorem cost_pos : 0 ≤ cost P.α P.c P.q m :=
  mul_nonneg P.nonneg ((norm_nonneg _).trans (profile_cost_bound P (Nat.zero_le m) 0))

theorem massK_nonneg (α : ℝ) : 0 ≤ massK α := integral_nonneg (Multilinear.majorant_nonneg α)

theorem tailCost_nonneg {α : ℝ} (hα : 0 < α) : 0 ≤ tailCost α := by
  unfold tailCost
  positivity

def order (m : ℕ) (S : Finset (Fin n)) (i : Fin n) := if i ∈ S then m+1 else 1

def W (L : ℝ) (S : Finset (Fin n)) (i : Fin n) (t : ℝ) :=
  ell P.A L i (order m S i) t

theorem W_pos (hL : 0 ≤ L) (S : Finset (Fin n)) (i : Fin n) (t : ℝ) :
    0 ≤ W P L S i t := ModeCount.ell_nonneg P.A L hL ..

def block (L : ℝ) (S : Finset (Fin n)) (k : Fin n → ℝ) :=
  ∏ j, W P L S j (k j)

theorem block_pos (hL : 0 ≤ L) (S : Finset (Fin n)) (k : Fin n → ℝ) :
    0 ≤ block P L S k := prod_nonneg fun _ _ => W_pos P hL ..

def height (a : Index (Fin n)) (k : Fin n → ℝ) (j : Fin n) :=
  value P.A j (a (some j)) (k j) + value P.A j (a (some j)+1) (k j)

theorem height_pos (a : Index (Fin n)) (k : Fin n → ℝ) (i : Fin n) :
    0 ≤ height P a k i := add_nonneg (norm_nonneg _) (norm_nonneg _)

theorem height_le (ha : (∑ j, a j) ≤ m) (hL : 0 ≤ L) {S : Finset (Fin n)}
    (hs : slots a ⊆ S) (k : Fin n → ℝ) (j : Fin n) :
    (1+L*|k j|) * height P a k j ≤ W P L S j (k j) := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hn : a (some j)+1 ≤ order m S j := by
    unfold order
    split
    · exact Nat.succ_le_succ ((ModeLeibniz.degree_le a (some j)).trans ha)
    · have : ¬ 0 < a (some j) := fun h => by
        have := hs (ModeCount.mem_slots.mpr h)
        contradiction
      omega
  have ht : ({a (some j), a (some j)+1} : Finset ℕ) ⊆ range (order m S j+1) := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    exact mem_range.mpr (by omega)
  have h := sum_le_sum_of_subset_of_nonneg (f := fun t => value P.A j t (k j)) ht
    (fun _ _ _ => norm_nonneg _)
  simpa [height] using h

def amplitudes (a : Index (Fin n)) (k : Fin n → ℝ) (j : Fin n) :=
  rep (component E (m+1) (a (some j)) (P.A j (k j)))

theorem amp_meas (a : Index (Fin n)) (k : Fin n → ℝ) (j : Fin n) :
    Measurable (amplitudes P a k j) := by
  unfold amplitudes
  rw [← KernelFubini.ext_eq_rep]
  exact ModeContinuity.ext_measurable
    (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace E)).measurableSet _

theorem amp_bound (a : Index (Fin n)) (k : Fin n → ℝ)
    (j : Fin n) (t : ℝ) (ht : t ∈ E) : ‖amplitudes P a k j t‖ ≤ height P a k j :=
  (bound_rep _ ht).trans (le_add_of_nonneg_right (norm_nonneg _))

theorem amp_diff (ha : (∑ j, a j) ≤ m) (k : Fin n → ℝ)
    (j : Fin n) (t : ℝ) (ht : t ∈ E) (u : ℝ) (hu : u ∈ E) :
    ‖amplitudes P a k j t - amplitudes P a k j u‖ ≤ 2 * |t-u| * height P a k j :=
  GraphScale.chord P _ ((ModeLeibniz.degree_le a (some j)).trans ha) ht hu

theorem term_le (ha : (∑ j, a j) ≤ m) (hL : P.lambda ≤ L) {S : Finset (Fin n)}
    (hs : slots a ⊆ S) (k : Fin n → ℝ) (y : E) :
    ‖P.term a 0 k y‖ ≤ cost P.α P.c P.q m * 8^n * massK P.α * block P L S k := by
  obtain ⟨s,_,hs'⟩ := Finset.exists_subset_card_eq
    (show n - 2 ≤ (univ : Finset (Fin n)).card by simp)
  have hn : 2 ≤ n := by simpa using P.card
  have hr := (ModeLeibniz.degree_le a none).trans ha
  let B := fun j (_ : ℝ) => height P a k j
  let U := fun j (_ : ℝ) => amplitudes P a k j
  have hU : Multilinear.Inputs (Measure.dirac 0) s P.lambda y E U B := by
    refine ⟨by rw [hs', Fintype.card_fin]; omega, P.scale, y.property,
      fun j => (amp_meas P a k j).comp measurable_snd, fun j _ => amp_bound P a k j,
      fun j _ _ => amp_diff P ha k j y y.property, fun _ _ => integrable_dirac (by simp),
      fun _ _ => integrable_dirac (by simp)⟩
  have hK := CauchyKernel.coefficient_bound (Fintype.card (Fin n)-1) y P.alpha_pos
    P.alpha_lt P.nonneg P.cutoff P.cutoff_bound
    (P.regular.continuous_iteratedDeriv (a none) (Nat.cast_le.mpr (by omega)))
    (profile_cost_bound P hr) (fun _ ht => P.support_iterated (by omega) ht)
  rw [Nat.sub_add_cancel (le_trans (by norm_num) P.card)] at hK
  have h := (Multilinear.mode_estimate 0 P.alpha_pos P.alpha_lt hU hK k).2
  unfold Family.term spectral
  rw [norm_mul, norm_phase,one_mul]
  refine h.trans ?_
  rw [Fintype.card_fin, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg (cost_pos P) (by positivity))
    (massK_nonneg P.α))
  have hp := P.scale
  have hL' := hp.trans hL
  unfold block
  apply prod_le_prod₀
  · intro j _
    have hb := height_pos P a k j
    unfold Multilinear.weight B
    split <;> positivity
  · intro j _
    have hb := height_pos P a k j
    refine le_trans ?_ (height_le P ha hL' hs k j)
    unfold Multilinear.weight B
    split
    · gcongr
    · exact le_mul_of_one_le_left hb (by simp; positivity)

theorem cut_term (ha : (∑ j, a j) ≤ m) (hL : 0 ≤ L) {S : Finset (Fin n)}
    (hs : slots a ⊆ S) (hP : P.χ = fun _ => 1) (hχ : Change χ b)
    (k : Fin n → ℝ) (y : E) :
    ‖(replace P hχ).term a 0 k y - P.term a 0 k y‖ ≤
      cost P.α P.c P.q m * 8^n * tailCost P.α * error P.α b * block P L S k := by
  obtain ⟨s,_,hs'⟩ := Finset.exists_subset_card_eq
    (show n - 2 ≤ (univ : Finset (Fin n)).card by simp)
  have hn : 2 ≤ n := by simpa using P.card
  have hr := (ModeLeibniz.degree_le a none).trans ha
  simp only [Family.term,spectral,replace, hP, ← mul_sub, norm_mul,norm_phase,one_mul]
  have hc := cost_pos P
  have ht := tailCost_nonneg P.alpha_pos
  have hz : 0 ≤ error P.α b := Real.rpow_nonneg hχ.nonneg _
  have hw := block_pos P hL S k
  rcases hχ.kind with he|⟨ρ,d,hρ,hd,he,rfl⟩
  · rw [he,sub_self,norm_zero]
    positivity
  rw [he]
  have h := Schur.cutoff_sup k P.scale P.alpha_pos P.alpha_lt P.nonneg hd
    hρ.measurable hρ.range hρ.plateau
    (P.regular.continuous_iteratedDeriv (a none) (Nat.cast_le.mpr (by omega)))
    (profile_cost_bound P hr) (fun _ ht => P.support_iterated (by omega) ht)
    (amp_meas P a k) (amp_bound P a k)
    (l := height P a k) (s := s) (fun j _ => amp_diff P ha k j)
    (m := Fintype.card (Fin n)-1) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin,hs']; omega) y.property
  refine h.trans ?_
  have hw' : ∏ j, height P a k j ≤ block P L S k := by
    apply prod_le_prod₀ (fun j _ => height_pos P ..)
    intro j _
    refine le_trans ?_ (height_le P ha hL hs k j)
    exact le_mul_of_one_le_left (height_pos P ..) (le_add_of_nonneg_right (by positivity))
  rw [Fintype.card_fin, show n-1+1=n by omega]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hw' (by positivity :
    0 ≤ cost P.α P.c P.q m * 8^n * tailCost P.α * error P.α b))
  unfold cost tailCost error
  ring

/-- Every term in the telescoping estimate has at most m+1 exceptional
slots, the extra one paying for the horizontal phase. -/
def pool (L : ℝ) (a : Index (Fin n)) (k : Fin n → ℝ) :=
  ∑ i, block P L (insert i (slots a)) k

theorem to_pool {k : Fin n → ℝ} (hL : 0 ≤ L) {C v : ℝ} (hC : 0 ≤ C)
    (h : ∀ S, slots a ⊆ S → v ≤ C * block P L S k) :
    v ≤ C * pool P L a k := by
  let i : Fin n := ⟨0,by have hn := P.card; rw [Fintype.card_fin] at hn; omega⟩
  refine (h _ (Finset.subset_insert i _)).trans (mul_le_mul_of_nonneg_left ?_ hC)
  exact single_le_sum (f := fun j => block P L (insert j (slots a)) k)
    (fun j _ => block_pos P hL ..) (mem_univ i)

theorem change_term (ha : (∑ j, a j) ≤ m) (hl : 0 ≤ l) (hL : 0 < L)
    (hL' : L ≤ P.lambda) (k : Fin n → ℝ) (y : E) :
    ‖P.term a 0 k y - (rescale P l hl).term a 0 k y‖ ≤
      (4 * cost P.α P.c P.q m * 8^n * massK P.α * |P.lambda-l| / L) *
        pool P (max P.lambda l) a k := by
  let M := max P.lambda l
  have hM : L ≤ M := hL'.trans (le_max_left ..)
  have hp := hL.le.trans hM
  have hs (i j : Fin n) :
      GraphScale.factor P M i (slots a) j (k j) ≤
        (if j = i then L⁻¹ else 1) * W P M (insert i (slots a)) j (k j) := by
    by_cases hj : j = i
    · subst j
      simp only [GraphScale.factor,W,order,mem_insert_self,ite_true,ell]
      rw [← div_eq_inv_mul,le_div_iff₀ hL,mul_right_comm,mul_comm |k i|]
      apply mul_le_mul
      · exact (mul_le_mul_of_nonneg_right hM (abs_nonneg _)).trans
          (le_add_of_nonneg_left zero_le_one)
      · exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ _))
          (fun _ _ _ => norm_nonneg _)
      · exact sum_nonneg fun _ _ => norm_nonneg _
      · positivity
    · simp [GraphScale.factor,W,order,hj]
  refine (GraphScale.term_bound P hl ha k y).trans ?_
  have H := cost_pos P
  have hK := massK_nonneg P.α
  rw [pool,mul_sum,mul_sum]
  apply sum_le_sum
  intro i _
  have hb := prod_le_prod₀ (s := univ)
    (fun j _ => GraphScale.factor_nonneg P hp i (slots a) j (k j))
    (fun j _ => hs i j)
  refine (mul_le_mul_of_nonneg_left hb (GraphScale.prefactor_nonneg P l)).trans_eq ?_
  rw [prod_mul_distrib]
  simp [prod_ite_eq']
  unfold GraphScale.prefactor cost massK block
  dsimp only [M]
  ring


def sensitivity (α c : ℝ) (q : ℝ → ℂ) (m : ℕ) (L : ℝ) :=
  cost α c q m * (5 * massK α / L + tailCost α)

theorem sensitivity_pos (hL : 0 < L) : 0 ≤ sensitivity P.α P.c P.q m L :=
  mul_nonneg (cost_pos P)
    (add_nonneg (div_nonneg (mul_nonneg (by norm_num) (massK_nonneg _)) hL.le)
      (tailCost_nonneg P.alpha_pos))

theorem combine {x y z : ℂ} {A M f B U I T e : ℝ}
    (hL : 0 < L) (hM : L ≤ M) (hl : 0 ≤ l) (hml : l ≤ M)
    (hB : 0 ≤ B) (hU : 0 ≤ U) (hA : 0 ≤ A) (hI : 0 ≤ I) (hT : 0 ≤ T) (he : 0 ≤ e)
    (hx : ‖x‖ ≤ A*B*I*U)
    (hy : ‖x-y‖ ≤ 4*A*B*I*|f-l| / L * U)
    (hz : ‖z-y‖ ≤ A*B*T*e*U) :
    ‖(f:ℂ)*x - (l:ℂ)*z‖ ≤ M * (A * (5*I/L + T) * B * (|f-l| + e)) * U := by
  have hp := hL.trans_le hM
  have hxy : ‖x-z‖ ≤ 4*A*B*I*|f-l| / L * U + A*B*T*e*U :=
    (norm_sub_le_norm_sub_add_norm_sub x y z).trans (add_le_add hy (by rwa [norm_sub_rev]))
  rw [show (f:ℂ)*x - (l:ℂ)*z = ((f-l:ℝ):ℂ)*x + (l:ℂ)*(x-z) by push_cast; ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg hl]
  refine (add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
    (mul_le_mul hml hxy (norm_nonneg _) hp.le)).trans ?_
  have ht : |f-l| * (A*B*I*U) ≤ M/L * (|f-l| * (A*B*I*U)) :=
    le_mul_of_one_le_left (by positivity) ((one_le_div hL).mpr hM)
  refine (add_le_add ht le_rfl).trans ?_
  calc
    _ = M * (A * (5*I/L*|f-l| + T*e) * B) * U := by ring
    _ ≤ _ := by
      rw [mul_right_comm _ B (|f-l|+e),mul_assoc A (5*I/L+T)]
      apply mul_le_mul_of_nonneg_right _ hU
      apply mul_le_mul_of_nonneg_left _ hp.le
      apply mul_le_mul_of_nonneg_right _ hB
      apply mul_le_mul_of_nonneg_left _ hA
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hT) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) he)

def alternate (hl : 0 ≤ l) (hχ : Change χ b) := replace (rescale P l hl) hχ

def multiplier (k : Fin n → ℝ) (f : ℝ) : ℂ :=
  Complex.I * (∑ i, k i : ℝ) * (f : ℂ)

def entry (hl : 0 ≤ l) (hχ : Change χ b) (a : Index (Fin n)) (k : Fin n → ℝ) (y : E) :=
  multiplier k P.lambda * P.term a 0 k y - multiplier k l * (alternate P hl hχ).term a 0 k y

/-- Sum over the two distinguished slots, before adding their indices
to the set of higher-order inputs. -/
def price (L : ℝ) (S : Finset (Fin n)) (j : Fin n) (k : Fin n → ℝ) :=
  (1+L*|k j|) * block P L S k

def bill (L : ℝ) (a : Index (Fin n)) (k : Fin n → ℝ) :=
  ∑ i, ∑ j, price P L (insert i (slots a)) j k

theorem pool_pos (hL : 0 ≤ L) (a : Index (Fin n)) (k : Fin n → ℝ) :
    0 ≤ pool P L a k := sum_nonneg fun _ _ => block_pos P hL ..

theorem bill_pos (hL : 0 ≤ L) (a : Index (Fin n)) (k : Fin n → ℝ) :
    0 ≤ bill P L a k := sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (by positivity) (block_pos P hL ..)

theorem entry_bound (hP : P.χ = fun _ => 1) (hχ : Change χ b) (hl : 0 ≤ l)
    (hL : 0 < L) (hL' : L ≤ P.lambda) (ha : (∑ j, a j) ≤ m)
    (k : Fin n → ℝ) (y : E) :
    ‖entry P hl hχ a k y‖ ≤ sensitivity P.α P.c P.q m L * 8^n *
      (|P.lambda-l| + error P.α b) * bill P (max P.lambda l) a k := by
  let M := max P.lambda l
  have hp := P.scale.trans (le_max_left P.lambda l)
  have hc := cost_pos P
  have hi := massK_nonneg P.α
  have ht := tailCost_nonneg P.alpha_pos
  have he : 0 ≤ error P.α b := Real.rpow_nonneg hχ.nonneg _
  have hw := sensitivity_pos P hL
  have ha' := to_pool P (a := a) (k := k) hp
    (by positivity : 0 ≤ cost P.α P.c P.q m * 8^n * massK P.α)
    (fun _ hs => term_le P ha (le_max_left ..) hs k y)
  have ht' := to_pool P (a := a) (k := k) hp
    (by positivity : 0 ≤ cost P.α P.c P.q m * 8^n * tailCost P.α * error P.α b)
    (fun _ hs => cut_term (rescale P l hl) ha hp hs hP hχ k y)
  have hh := combine hL (hL'.trans (le_max_left ..)) hl (le_max_right ..)
    (by positivity) (pool_pos P hp a k) hc hi ht he ha' (change_term P ha hl hL hL' k y) ht'
  have hs : |∑ i, k i| * M ≤ ∑ j, (1+M*|k j|) := by
    rw [mul_comm]
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) hp).trans ?_
    rw [mul_sum]
    exact sum_le_sum fun j _ => le_add_of_nonneg_left zero_le_one
  unfold entry multiplier
  rw [mul_assoc, mul_assoc (Complex.I * _), ← mul_sub, norm_mul,norm_mul,Complex.norm_I,
    one_mul, Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans ?_
  let C := sensitivity P.α P.c P.q m L * 8^n * (|P.lambda-l| + error P.α b)
  change |∑ i, k i| * (M * C * pool P M a k) ≤ _
  have hu := pool_pos P hp a k
  have hC : 0 ≤ C := by unfold C; positivity
  calc
    _ = (|∑ i, k i| * M) * C * pool P M a k := by ring
    _ ≤ (∑ j, (1+M*|k j|)) * C * pool P M a k := by gcongr
    _ = _ := by
      change _ = C * bill P M a k
      unfold bill price pool
      simp_rw [← sum_mul, ← mul_sum]
      ring





def scaled (k : Fin n → ℝ) :=
  multiplier k P.lambda • ModeVarying.lower (Nat.le_succ m) (P.coefficientJet 0 k)

def difference (hl : 0 ≤ l) (hχ : Change χ b) (k : Fin n → ℝ) :=
  scaled P k - scaled (alternate P hl hχ) k

theorem tuple_bound (hP : P.χ = fun _ => 1) (hχ : Change χ b) (hl : 0 ≤ l)
    (hL : 0 < L) (hL' : L ≤ P.lambda) (k : Fin n → ℝ) :
    ‖difference P hl hχ k‖ ≤ sensitivity P.α P.c P.q m L * 8^n *
      (|P.lambda-l| + error P.α b) * ∑ a ∈ through (Fin n) m,
        (ModeCount.multiplicity a : ℝ) * bill P (max P.lambda l) a k := by
  have hp := P.scale.trans (le_max_left P.lambda l)
  have he : 0 ≤ error P.α b := Real.rpow_nonneg hχ.nonneg _
  have hw := sensitivity_pos P hL
  rw [GraphTame.norm_range,ModeCount.sum_through,mul_sum]
  refine sum_le_sum fun r hr => ?_
  have hr' := Nat.le_of_lt_succ (mem_range.mp hr)
  have hr'' := hr'.trans (Nat.le_succ m)
  refine (ContinuousMap.norm_le _ (mul_nonneg (by positivity)
    (sum_nonneg fun a _ => mul_nonneg (Nat.cast_nonneg _) (bill_pos P hp ..)))).mpr ?_
  intro y
  unfold difference scaled
  rw [map_sub,sub_apply,map_smul,map_smul,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
    ModeVarying.lower_component _ hr',ModeVarying.lower_component _ hr',
    P.coefficientJet_leibniz hr'', (alternate P hl hχ).coefficientJet_leibniz hr'',
    mul_sum,mul_sum,← sum_sub_distrib]
  refine (norm_sum_le ..).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun a ha => ?_
  have ha' := (ModeCount.mem_degree.mp (show a ∈ degree (Fin n) r from ha)).trans_le hr'
  rw [mul_left_comm (multiplier ..),mul_left_comm (multiplier ..),← mul_sub,
    norm_mul,Complex.norm_natCast,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (entry_bound P hP hχ hl hL hL' ha' k y)
    (Nat.cast_nonneg _)

open Wiener (analytic bracket joint horizontal)
open AnalyticGraph (mass IsGraph)
open KernelFrequency (Output)
open GraphTameHigh (weight cut)

variable {μ : Measure ℝ} [SigmaFinite μ]

omit [SigmaFinite μ] in
theorem push_mass {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {M : (Fin n → ℝ) → X} {G : ℝ → X} (h : Output μ M G) (r L : ℝ) :
    mass μ 0 r L G ≤
      ∫⁻ k, ‖M k‖ₑ * analytic r (∑ i, k i) ∂frequencies (Fin n) μ := by
  let S (k : Fin n → ℝ) := ∑ i, k i
  have hs : Measurable S := by unfold S; fun_prop
  have hμ : μ.withDensity (fun k => ‖G k‖ₑ) ≤
      ((frequencies (Fin n) μ).withDensity (fun k => ‖M k‖ₑ)).map S := by
    refine Measure.le_iff.mpr fun s hms => ?_
    rw [withDensity_apply _ hms,Measure.map_apply hs hms,withDensity_apply _ (hs hms),
      ← ofReal_integral_norm_eq_lintegral_eNorm h.result.integrableOn,
      ← ofReal_integral_norm_eq_lintegral_eNorm h.source.integrableOn]
    exact ENNReal.ofReal_le_ofReal (h.bound (normSeminorm ℝ X) continuous_norm s hms)
  simp only [mass,joint,pow_zero,mul_one]
  change (∫⁻ k, ((fun k => ‖G k‖ₑ) * analytic r) k ∂μ) ≤ _
  rw [← lintegral_withDensity_eq_lintegral_mul₀ h.result.1.eNorm
    (Wiener.measurable_analytic r).aemeasurable]
  refine (lintegral_mono' hμ (le_refl _)).trans_eq ?_
  rw [lintegral_map (Wiener.measurable_analytic r) hs]
  exact lintegral_withDensity_eq_lintegral_mul₀ h.source.1.eNorm
    ((Wiener.measurable_analytic r).comp hs).aemeasurable

theorem product_estimate (hm : Push.FrequencyMeasure μ) (hr : 0 ≤ r)
    {H : Fin n → ℝ → ℝ≥0∞} (hH : ∀ i, Measurable (H i)) :
    (∫⁻ k, (∏ i, H i (k i)) * analytic r (∑ i, k i) ∂frequencies (Fin n) μ) ≤
       ∏ i, bracket μ r (H i) := by
  have he := KernelSeries.bracket_tuple hm hr hH
  have hme : Measurable (fun k : Fin n → ℝ => analytic r (∑ i, k i)) :=
    (Wiener.measurable_analytic r).comp (show Measurable (fun k : Fin n → ℝ => ∑ i, k i)
        by fun_prop)
  rw [bracket,hm.star_spec,Wiener.mass,lintegral_map (Wiener.measurable_analytic r)
    (by fun_prop),lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hme] at he
  exact he

variable {f : ℝ → Jet E (m+1)}

def slot (f : ℝ → Jet E (m+1)) (L : ℝ) (S : Finset (Fin n)) (i : Fin n) :=
  if i ∈ S then (fun t => ‖f t‖ₑ * (1+horizontal L t)^2) else weight L 1 f

theorem slot_meas (hf : StronglyMeasurable f) (L : ℝ) (S : Finset (Fin n)) (i : Fin n) :
    Measurable (slot f L S i) := by
  unfold slot
  split
  · exact hf.eNorm.mul ((measurable_const.add (Wiener.measurable_horizontal _)).pow_const _)
  · exact GraphTameHigh.weight_measurable hf ..

theorem slot_bound (hf : P.A = fun _ => f) (_hL : 0 ≤ L) (hc : L ≤ 2*P.lambda)
    (S : Finset (Fin n)) (i j : Fin n) (t : ℝ) :
    (if i = j then ENNReal.ofReal (1+L*|t|) else 1) *
      ENNReal.ofReal (W P L S i t) ≤
      (if i = j then 2 else 1) * 2 * slot f P.lambda (insert j S) i t := by
  have hp := P.scale
  have h : 1 + L*|t| ≤ 2 * (1+P.lambda*|t|) := by
    nlinarith [mul_le_mul_of_nonneg_right hc (abs_nonneg t)]
  have hw : ENNReal.ofReal (W P L S i t) ≤ 2 * weight P.lambda (order m S i) f t := by
    unfold W ell value weight
    rw [hf,← show ENNReal.ofReal 2 = 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h
      (sum_nonneg (fun _ _ => norm_nonneg _)))
  have ht : weight P.lambda (order m S i) f t ≤ ‖f t‖ₑ * (1+horizontal P.lambda t) := by
    have h' := GraphTameHigh.weight_mono hp
      (show order m S i ≤ m+1 by unfold order; split <;> omega) f t
    rw [GraphTameHigh.weight_top hp] at h'
    exact h'
  by_cases hi : i = j
  · have hx : ENNReal.ofReal (1+L*|t|) ≤ 2 * (1+horizontal P.lambda t) := by
      simpa only [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
        ENNReal.ofReal_add zero_le_one (mul_nonneg hp (abs_nonneg _)),
        show ENNReal.ofReal 2 = 2 by norm_num, ENNReal.ofReal_one, horizontal] using ENNReal.ofReal_le_ofReal h
    simp only [hi,slot,mem_insert_self,ite_true] at *
    refine (mul_le_mul' hx (hw.trans (mul_le_mul_right ht _))).trans_eq ?_
    ring
  · simp only [slot,Finset.mem_insert,hi,false_or,ite_false,one_mul]
    by_cases hs : i ∈ S
    · simp only [hs,ite_true]
      refine (hw.trans (mul_le_mul_right ht _)).trans ?_
      exact mul_le_mul_right (mul_le_mul_right (by simpa using
        (pow_le_pow_right₀ (show 1 ≤ 1+horizontal P.lambda t from le_add_right le_rfl)
          (by decide : 1 ≤ 2))) _) _
    · simp only [hs,ite_false]
      simpa [order,hs] using hw

theorem price_bound (hf : P.A = fun _ => f) (hL : 0 ≤ L) (hc : L ≤ 2*P.lambda)
    (S : Finset (Fin n)) (j : Fin n) (k : Fin n → ℝ) :
    ENNReal.ofReal (price P L S j k) ≤ 2 * 2^n *
      ∏ i, slot f P.lambda (insert j S) i (k i) := by
  have h := prod_le_prod₀ (s := univ) (fun _ _ => zero_le) (fun i _ => slot_bound P hf hL hc S i j (k i))
  unfold price block
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_prod_of_nonneg
    (fun _ _ => W_pos P hL ..)]
  simp only [prod_mul_distrib, Fintype.prod_ite_eq',prod_const,card_univ,Fintype.card_fin] at h
  exact h


/-- The low order norm supplies a geometric gain at every slot but
m+2. This uses the high order norm at least twice, even if the two
distinguished slots coincide. -/
theorem count {X H : ℝ≥0∞} (hx : X ≤ H) (hs : X ≤ 1/64)
    (hn : 2 ≤ n) {S : Finset (Fin n)} (hc : S.card ≤ m+2) :
    (∏ i, if i ∈ S then H else X) ≤
      H^2*(1+H)^m * 64^m * (1/64)^(n-2) := by
  have hc' : max S.card 2 ≤ (univ : Finset (Fin n)).card :=
    max_le (card_le_univ _) (by simpa)
  obtain ⟨T,hT,hT',hT''⟩ := exists_subsuperset_card_eq (subset_univ S) (le_max_left ..) hc'
  have hT₂ : 2 ≤ T.card := hT''.symm ▸ le_max_right ..
  have h₁ : (∏ i, if i ∈ S then H else X) ≤ ∏ i, if i ∈ T then H else X := by
    refine prod_le_prod₀ (fun _ _ => zero_le) fun i _ => ?_
    by_cases h : i ∈ S
    · simp [h,hT h]
    · simp only [h,ite_false]
      split <;> first | exact hx | exact le_rfl
  refine h₁.trans ?_
  have he : (∏ i, if i ∈ T then H else X) = H^T.card * X^(n-T.card) := by
    rw [← prod_sdiff hT',mul_comm,← show (∏ _i ∈ T, H) = H^T.card from prod_const _,
      ← show (∏ _i ∈ univ \ T, X) = X^(n-T.card) by simp [card_sdiff_of_subset hT']]
    congr 1
    · apply prod_congr rfl; intro i hi; simp [hi]
    · apply prod_congr rfl; intro i hi; simp [(mem_sdiff.mp hi).2]
  let u := T.card-2
  have hu : u ≤ m := by unfold u; omega
  have htn : T.card ≤ n := by simpa using card_le_univ T
  have ht : H^T.card ≤ H^2 * (1+H)^m := by
    conv_lhs => rw [show T.card = 2+u by unfold u; omega,pow_add]
    exact mul_le_mul_right ((pow_le_pow_left₀ zero_le (le_add_left (le_refl H)) u).trans
      (pow_le_pow_right₀ (le_add_right le_rfl) hu)) _
  have hv : (64:ℝ≥0∞) * (1/64) = 1 := by
    rw [one_div,ENNReal.mul_inv_cancel (by norm_num) (by finiteness)]
  rw [he]
  refine (mul_le_mul' ht (pow_le_pow_left₀ zero_le hs _)).trans ?_
  rw [mul_assoc (H^2*(1+H)^m)]
  apply mul_le_mul_right
  conv_rhs => rw [show n-2=u+(n-T.card) by unfold u; omega,pow_add,← mul_assoc]
  exact le_mul_of_one_le_left' (by
    refine le_trans ?_ (mul_le_mul_left
      (pow_le_pow_right₀ (show (1:ℝ≥0∞) ≤ 64 by norm_num) hu) ((1/64)^u))
    rw [← mul_pow,hv,one_pow])

def budget (m n : ℕ) (H : ℝ≥0∞) := H^2*(1+H)^m * 64^m * (1/64)^(n-2)

theorem slot_integral (hm : StripMeasure μ) (hr : 0 ≤ r) (hL : 0 ≤ L)
    (hf : StronglyMeasurable f) (hs : cut μ r L 1 f ≤ 1/64)
    (hn : 2 ≤ n) {S : Finset (Fin n)} (hc : S.card ≤ m+2) :
    (∫⁻ k, (∏ i, slot f L S i (k i)) * analytic r (∑ i, k i) ∂frequencies (Fin n) μ) ≤
      budget m n (mass μ 2 r L f) := by
  have hx : cut μ r L 1 f ≤ mass μ 2 r L f := by
    have h := GraphTameHigh.cut_mono (μ := μ) (ρ := r) hL (by omega : 1 ≤ m+1) f
    rw [GraphTameHigh.cut_top hL hf.aestronglyMeasurable] at h
    exact h.trans (AnalyticGraph.mass_mono (by decide : 1 ≤ 2) le_rfl ..)
  refine (product_estimate hm.frequency hr (slot_meas hf L S)).trans ?_
  refine le_trans (le_of_eq ?_) (count hx hs hn hc)
  refine prod_congr rfl fun i _ => ?_
  unfold slot
  split
  · exact (AnalyticGraph.mass_bracket hf.aestronglyMeasurable).symm
  · rfl


def invoice (f : ℝ → Jet E (m+1)) (r L : ℝ) (a : Index (Fin n)) (k : Fin n → ℝ) :=
  ∑ i, ∑ j, (∏ t, slot f L (insert j (insert i (slots a))) t (k t)) *
    analytic r (∑ i, k i)

theorem invoice_meas (hf : StronglyMeasurable f) (r L : ℝ) (a : Index (Fin n)) :
    Measurable (invoice f r L a) := by
  have hu := slot_meas (n := n) hf L
  have hv := Wiener.measurable_analytic r
  unfold invoice
  fun_prop

theorem invoice_bound (hf : P.A = fun _ => f) (hL : 0 ≤ L) (hc : L ≤ 2*P.lambda)
    (r : ℝ) (a : Index (Fin n)) (k : Fin n → ℝ) :
    ENNReal.ofReal (bill P L a k) * analytic r (∑ i,k i) ≤
      2 * 2^n * invoice f r P.lambda a k := by
  have hp (i j : Fin n) : 0 ≤ price P L (insert i (slots a)) j k :=
    mul_nonneg (by positivity) (block_pos P hL ..)
  unfold bill invoice
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => sum_nonneg (fun j _ => hp i j)),
    sum_mul,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => hp i j),sum_mul,mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_left (price_bound P hf hL hc ..) _

theorem invoice_integral (hm : StripMeasure μ) (hr : 0 ≤ r) (hL : 0 ≤ L)
    (hf : StronglyMeasurable f) (hs : cut μ r L 1 f ≤ 1/64)
    (hn : 2 ≤ n) (ha : (∑ j, a j) ≤ m) :
    (∫⁻ k, invoice f r L a k ∂frequencies (Fin n) μ) ≤
      (n:ℝ≥0∞)^2 * budget m n (mass μ 2 r L f) := by
  have hu := slot_meas (n := n) hf L
  have hv := Wiener.measurable_analytic r
  unfold invoice
  rw [lintegral_finsetSum _ (by intros; fun_prop)]
  refine le_trans (b := ∑ _i : Fin n, ∑ _j : Fin n, budget m n (mass μ 2 r L f)) ?_
    (le_of_eq (by simp [pow_two,mul_assoc]))
  apply sum_le_sum
  intro i _
  rw [lintegral_finsetSum _ (by intros; fun_prop)]
  refine sum_le_sum fun j _ => slot_integral hm hr hL hf hs hn ?_
  have := (ModeCount.slots_card a).trans ha
  have := Finset.card_insert_le i (slots a)
  have := Finset.card_insert_le j (insert i (slots a))
  omega

def charge (f : ℝ → Jet E (m+1)) (r L : ℝ) (n : ℕ) (k : Fin n → ℝ) :=
  ∑ a ∈ through (Fin n) m, (ModeCount.multiplicity a : ℝ≥0∞) * invoice f r L a k

theorem charge_bound (hf : P.A = fun _ => f)
    (hP : P.χ = fun _ => 1) (hχ : Change χ b) (hl : 0 ≤ l)
    (hL : 0 < L) (hL' : L ≤ P.lambda) (hc : max P.lambda l ≤ 2*P.lambda)
    (r : ℝ) (k : Fin n → ℝ) :
    ‖difference P hl hχ k‖ₑ * analytic r (∑ i, k i) ≤
      ENNReal.ofReal (sensitivity P.α P.c P.q m L * 8^n * (|P.lambda-l| + error P.α b)) *
      (2 * 2^n) * charge f r P.lambda n k := by
  have h := ENNReal.ofReal_le_ofReal (tuple_bound P hP hχ hl hL hL' k)
  have hm := P.scale.trans (le_max_left P.lambda l)
  have ht (a : Index (Fin n)) :=
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (ModeCount.multiplicity a)) (bill_pos P hm a k)
  rw [ofReal_norm,ENNReal.ofReal_mul' (sum_nonneg (fun a _ => ht a)),
    ENNReal.ofReal_sum_of_nonneg (fun a _ => ht a)] at h
  refine (mul_le_mul_left h _).trans ?_
  rw [mul_assoc,mul_assoc _ (2 * (2:ℝ≥0∞)^n)]
  apply mul_le_mul_right
  rw [charge,sum_mul,mul_sum]
  apply sum_le_sum
  intro a _
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,mul_assoc,mul_left_comm
    (2*(2:ℝ≥0∞)^n)]
  exact mul_le_mul_right (invoice_bound P hf hm hc ..) _

theorem multiplicity_sum (m n : ℕ) :
    ∑ a ∈ through (Fin n) m, (ModeCount.multiplicity a : ℝ≥0∞) ≤
      ((m:ℝ≥0∞)+1) * ((n:ℝ≥0∞)+1)^m := by
  rw [← Nat.cast_sum]
  norm_cast
  rw [ModeCount.sum_through]
  simp_rw [ModeCount.degree_mass,Fintype.card_fin]
  exact (sum_le_sum (s := range (m+1)) (fun i hi =>
    Nat.pow_le_pow_right (by omega : 0 < n+1) (Nat.le_of_lt_succ (mem_range.mp hi)))).trans_eq
    (by rw [sum_const,card_range,smul_eq_mul])

theorem charge_integral (hm : StripMeasure μ) (hr : 0 ≤ r) (hL : 0 ≤ L)
    (hf : StronglyMeasurable f) (hs : cut μ r L 1 f ≤ 1/64) (hn : 2 ≤ n) :
    (∫⁻ k, charge f r L n k ∂frequencies (Fin n) μ) ≤
      (((m:ℝ≥0∞)+1) * ((n:ℝ≥0∞)+1)^m) * ((n:ℝ≥0∞)^2 * budget m n (mass μ 2 r L f)) := by
  refine le_trans ?_ (mul_le_mul_left (multiplicity_sum m n) _)
  unfold charge
  rw [lintegral_finsetSum _ (fun a _ => measurable_const.fun_mul (invoice_meas hf r L a)),
    sum_mul]
  apply sum_le_sum
  intro a ha
  rw [lintegral_const_mul _ (invoice_meas hf ..)]
  exact mul_le_mul_right (invoice_integral hm hr hL hf hs hn (ModeCount.mem_through.mp ha)) _


open GraphSlots (shifted)
open AnalyticGraph (dX)
open StarProduct (synth)

def total (k : Fin n → ℝ) := ∑ i, (shifted P i).coefficientJet 0 k

theorem total_scaled (k : Fin n → ℝ) :
    ModeVarying.lower (Nat.le_succ m) (total P k) = scaled P k := by
  rw [total,GraphDerivative.summed_coefficient,map_smul,scaled]
  congr 1
  unfold multiplier
  push_cast
  ring

theorem realize (hm : StripMeasure μ) (hr : 0 ≤ r)
    (hA : ∀ i, IsGraph μ 1 r P.lambda (P.A i)) :
    ∃ G H, Integrable G μ ∧
      (∀ x (y : E), component E (m+1) 0 (synth μ G x) y = P.form μ 0 x y) ∧
      Output μ (total P) H ∧ H =ᵐ[μ] dX P.lambda G := by
  have hd := fun a ha => GraphSlots.vertical_domain P (a := a) hr
    (fun i => GraphSlots.of_full (hA i)) ha
  have hs := fun i a ha => GraphSlots.shifted_domain P (a := a) hr hA i ha
  have hi := P.coefficientJet_integrable 0 (hd 0 (by simp)) (fun a ha => hd a ha.le)
  obtain ⟨G,h⟩ := KernelFrequency.output hm.frequency hi
  obtain ⟨H,hH,he⟩ := GraphDerivative.derivative_output P hm h (fun i =>
    (shifted P i).coefficientJet_integrable 0 (hs i 0 (by simp)) (fun a ha => hs i a ha.le))
  exact ⟨G,H,h.result,GraphDerivative.form_inverse P h hd,hH,he⟩

/-- First push, then differentiate or subtract, without making any
pointwise choice of the representatives at exceptional frequencies. -/
theorem subtract {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y] (T : X →L[ℂ] Y)
    {M N : (Fin n → ℝ) → X} {F H : ℝ → X} (hm : StripMeasure μ)
    (hM : Output μ M F) (hN : Output μ N H) :
    ∃ G, Output μ (fun k => T (M k - N k)) G ∧ G =ᵐ[μ] fun t => T (F t - H t) := by
  obtain ⟨G,hG⟩ := KernelFrequency.output hm.frequency
    (T.integrable_comp (hM.source.sub hN.source))
  refine ⟨G,hG, hm.injective hG.result (T.integrable_comp (hM.result.sub hN.result)) ?_⟩
  funext x
  let S (k : Fin n → ℝ) := ∑ i, k i
  have hS : Measurable S := by unfold S; fun_prop
  have h1 := Push.integrable_phase hM.source hS x
  have h2 := Push.integrable_phase hN.source hS x
  have h3 := Push.integrable_phase hM.result measurable_id x
  have h4 := Push.integrable_phase hN.result measurable_id x
  rw [GraphFrequency.synth_phase,← hG.phase,GraphFrequency.synth_phase]
  have he := T.integral_comp_comm (h1.sub h2)
  have he' := T.integral_comp_comm (h3.sub h4)
  have hu := hM.phase x
  have hv := hN.phase x
  simp only [Pi.sub_apply,S,id_eq,← map_smul, smul_sub,phase,mul_comm Complex.I]
    at he he' hu hv ⊢
  simp only [id_eq,S] at h1 h2 h3 h4
  rw [he,he',integral_sub h1 h2,integral_sub h3 h4,hu,hv]

structure Represents (μ : Measure ℝ) [SigmaFinite μ] (hl : 0 ≤ l) (hχ : Change χ b)
    (D : ℝ → Jet E m) : Prop where
  source : Output μ (difference P hl hχ) D
  modes : ∃ G H : ℝ → Jet E (m+1), Integrable G μ ∧ Integrable H μ ∧
    (∀ x (y : E), component E (m+1) 0 (synth μ G x) y = P.form μ 0 x y) ∧
    (∀ x (y : E), component E (m+1) 0 (synth μ H x) y = (alternate P hl hχ).form μ 0 x y) ∧
    D =ᵐ[μ] fun t => ModeVarying.lower (Nat.le_succ m) (dX P.lambda G t - dX l H t)

theorem representative (hm : StripMeasure μ) (hr : 0 ≤ r)
    (hl : 0 ≤ l) (hχ : Change χ b) (hc : l ≤ 2*P.lambda)
    (hA : ∀ i, IsGraph μ 1 r P.lambda (P.A i)) :
    ∃ D, Represents P μ hl hχ D := by
  have hA' (i) : IsGraph μ 1 r l (P.A i) := by
    refine ⟨(hA i).measurable,?_⟩
    exact (TameNorm.compare_mass hl P.scale (by norm_num : (1:ℝ) ≤ 2) hc _).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hA i).finite)
  obtain ⟨G,U,hG,hGI,hU,he⟩ := realize P hm hr hA
  obtain ⟨H,V,hH,hHI,hV,he'⟩ := realize (alternate P hl hχ) hm hr hA'
  obtain ⟨D,hD,hd⟩ := subtract (ModeVarying.lower (E := E) (Nat.le_succ m)) hm hU hV
  refine ⟨D,?_,G,H,hG,hH,hGI,hHI,?_⟩
  · simp only [map_sub,total_scaled] at hD
    exact hD
  · filter_upwards [hd,he,he'] with t ht hu hv
    rw [ht,hu,hv]
    rfl

def coefficient (α c : ℝ) (q : ℝ → ℂ) (m : ℕ) (L : ℝ) :=
  ENNReal.ofReal (sensitivity α c q m L) * 8 * (m+1:ℝ≥0∞) *
    2^m * GraphTameHigh.poly (m+2) * 64^m

theorem coefficient_finite (α c : ℝ) (q : ℝ → ℂ) (m : ℕ) (L : ℝ) :
    coefficient α c q m L < ⊤ := by
  have := GraphTameHigh.poly_lt (m+2)
  unfold coefficient
  finiteness

theorem geometric {α c : ℝ} {q : ℝ → ℂ} {η : ℝ} {H : ℝ≥0∞}
    (h : 0 ≤ sensitivity α c q m L) (j : ℕ) :
    ENNReal.ofReal (sensitivity α c q m L * 8^(j+2) * η) *
      (2 * 2^(j+2)) * ((((m:ℝ≥0∞)+1) * ((↑(j+2:ℕ):ℝ≥0∞)+1)^m) *
        ((↑(j+2:ℕ):ℝ≥0∞)^2 * budget m (j+2) H)) ≤
      coefficient α c q m L * ENNReal.ofReal η * H^2 * (1+H)^m * (2⁻¹)^j := by
  have hp : ((j:ℝ≥0∞)+2+1)^m ≤ 2^m * ((j:ℝ≥0∞)+2)^m := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ zero_le
    rw [two_mul]
    exact add_le_add le_rfl (le_add_left (by norm_num))
  have hz : (16:ℝ≥0∞) * 2 * (1 / 64) = 2⁻¹ := by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num
  unfold budget coefficient
  rw [Nat.add_sub_cancel,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul h,
    ENNReal.ofReal_pow (by norm_num),show ENNReal.ofReal 8 = 8 by norm_num]
  push_cast
  refine (mul_le_mul_right (mul_le_mul_left (mul_le_mul_right hp _) _) _).trans ?_
  have hg := GraphTameHigh.poly_le (m+2) j
  let K := ENNReal.ofReal (sensitivity α c q m L) * 8 * (m+1:ℝ≥0∞) * 2^m *
    64^m * ENNReal.ofReal η * H^2 * (1+H)^m * 2^j * (1/64)^j
  refine le_trans (le_of_eq ?_) ((mul_le_mul_right hg K).trans_eq ?_)
  · unfold K
    rw [pow_add 2 j,pow_add ((j:ℝ≥0∞)+2) m]
    ring
  · unfold K
    rw [← hz,mul_pow,mul_pow]
    ring


theorem mode_mass {j : ℕ} (P : Family (Fin (j+2)) E (m+1))
    (hm : StripMeasure μ) (hr : 0 ≤ r) (hf : StronglyMeasurable f)
    (hA : P.A = fun _ => f) (hs : cut μ r P.lambda 1 f ≤ 1/64)
    (hP : P.χ = fun _ => 1) (hχ : Change χ b) (hl : 0 ≤ l)
    (hL : 0 < L) (hL' : L ≤ P.lambda) (hc : l ≤ 2*P.lambda)
    {D : ℝ → Jet E m} (hD : Represents P μ hl hχ D) :
    mass μ 0 r P.lambda D ≤
      coefficient P.α P.c P.q m L * ENNReal.ofReal (|P.lambda-l| + error P.α b) *
      mass μ 2 r P.lambda f ^ 2 * (1+mass μ 2 r P.lambda f)^m * (2⁻¹)^j := by
  refine (push_mass hD.source r P.lambda).trans ?_
  have hl' := max_le (by linarith [P.scale] : P.lambda ≤ 2*P.lambda) hc
  refine (lintegral_mono (charge_bound P hA hP hχ hl hL hL' hl' r)).trans ?_
  rw [lintegral_const_mul' _ _ (by finiteness)]
  exact (mul_le_mul_right (charge_integral hm hr P.scale hf hs (by omega : 2 ≤ j+2)) _).trans
    (geometric (sensitivity_pos P hL) j)

/-- Infinite window, encoded with a vanishing cutoff error. -/
theorem uncut : Change (fun _ => 1) 0 :=
  ⟨le_rfl,measurable_const,fun _ => by simp,Or.inl rfl⟩

theorem finite (hρ : Window ρ) (hd : 8 ≤ d) : Change (fun x => ρ (x/d)) d :=
  ⟨by linarith,hρ.measurable.comp (by fun_prop),fun _ => hρ.bound _,
    Or.inr ⟨ρ,d,hρ,hd,rfl,rfl⟩⟩

variable (Q : Profile E (m+1))

def diagonal (hf : StronglyMeasurable f) (j : ℕ) :=
  Q.family (r := j) (A := fun _ => f) (fun _ => hf)

def constant (α c : ℝ) (q : ℝ → ℂ) (m : ℕ) (L : ℝ) :=
  2 * coefficient α c q m L

theorem constant_finite (α c : ℝ) (q : ℝ → ℂ) (m : ℕ) (L : ℝ) :
    constant α c q m L < ⊤ :=
  ENNReal.mul_lt_top (by finiteness) (coefficient_finite ..)

/-- Lemma 3.20(c), second estimate. The diagonal of the actual
multilinear operator is used at each degree. No spectral gap, reality
condition or upper bound on the reference scale is needed here. -/
theorem nl_lam_c_nonlinear (hm : StripMeasure μ) (hr : 0 ≤ r)
    (hf : StronglyMeasurable f) (hF : IsGraph μ 2 r Q.L f)
    (hs : cut μ r Q.L 1 f ≤ 1/64)
    (hQ : Q.χ = fun _ => 1) (hχ : Change χ b)
    (hL : 0 < L) (hL' : L ≤ Q.L) (hc : |l-Q.L| ≤ Q.L/2) :
    ∃ (hl : 0 ≤ l) (D : ℕ → ℝ → Jet E m),
      (∀ j, Represents (diagonal Q hf j) μ hl hχ (D j)) ∧
      Wiener.Absolute μ (joint 0 r Q.L) D ∧
      IsGraph μ 0 r Q.L (fun t => ∑' j, D j t) ∧
      mass μ 0 r Q.L (fun t => ∑' j, D j t) ≤
        constant Q.α Q.c Q.w m L * ENNReal.ofReal (|l-Q.L| + error Q.α b) *
          mass μ 2 r Q.L f ^ 2 * (1+mass μ 2 r Q.L f)^m := by
  have hl : 0 ≤ l := by linarith [(abs_le.mp hc).1]
  have hu : l ≤ 2*Q.L := by linarith [(abs_le.mp hc).2]
  have he (j : ℕ) := representative (diagonal Q hf j) hm hr hl hχ hu
    (fun _ => hF.mono (by decide : 1 ≤ 2) le_rfl)
  choose D hD using he
  let U := constant Q.α Q.c Q.w m L * ENNReal.ofReal (|l-Q.L| + error Q.α b) *
    mass μ 2 r Q.L f ^ 2 * (1+mass μ 2 r Q.L f)^m
  have hU : U < ⊤ := by
    have := constant_finite Q.α Q.c Q.w m L
    have := hF.finite
    unfold U
    finiteness
  have htotal : (∑' j, mass μ 0 r Q.L (D j)) ≤ U := by
    refine (tsum_le_tsum (fun j => mode_mass (diagonal Q hf j) hm hr hf rfl hs
      hQ hχ hl hL hL' hu (hD j))).trans_eq ?_
    change (∑' j : ℕ, coefficient Q.α Q.c Q.w m L * ENNReal.ofReal (|Q.L-l| + error Q.α b) *
      mass μ 2 r Q.L f ^ 2 * (1+mass μ 2 r Q.L f)^m * (2⁻¹)^j) = _
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two,abs_sub_comm]
    unfold U constant
    ring
  have ha : Wiener.Absolute μ (joint 0 r Q.L) D :=
    ⟨fun j => (hD j).source.result.aestronglyMeasurable,htotal.trans_lt hU⟩
  have hb := (ha.bound (Wiener.measurable_joint ..)).trans htotal
  exact ⟨hl,D,hD,ha,⟨(ha.integrable (AnalyticGraph.one_le_joint 0 hr Q.L)).1,
    hb.trans_lt hU⟩,hb⟩

end Gsqg.GraphScaleSeries

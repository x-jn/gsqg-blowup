module

public import Gsqg.GraphTame
public import Gsqg.GraphBounds
public import Gsqg.WaveKernel
public import Gsqg.WaveBootstrap

@[expose] public section

/-!
# Tame bounds for the Fourier atoms of the unstable wave

For a single tuple of input frequencies the estimate is pointwise, including
at lattice atoms. The two free slots can change with the Leibniz summand
and with the slot receiving the horizontal derivative. This gives the
arity-uniform constants needed in the recursion of Proposition 3.18.
-/

noncomputable section
open MeasureTheory Finset
open scoped ENNReal
namespace Gsqg.WaveTame

open ModeIntegral ModeCount VerticalJet

variable {n m : ℕ} {E : Set ℝ} [CompactSpace E]

def factorX (l : ℝ) (k : Fin n → ℝ) : Option (Fin n) → ℝ
  | none => 1
  | some i => l * |k i|

theorem factorX_nonneg {l : ℝ} (hl : 0 ≤ l) (k : Fin n → ℝ) (u : Option (Fin n)) :
    0 ≤ factorX l k u := by
  cases u <;> simp only [factorX] <;> positivity

theorem splitX {l : ℝ} (hl : 0 ≤ l) (k : Fin n → ℝ) :
    1 + l * |∑ j, k j| ≤ ∑ u, factorX l k u := by
  rw [Fintype.sum_option]
  simp only [factorX, ← Finset.mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) hl)

section Atoms

variable (P : Family (Fin n) E m) (k : Fin n → ℝ) {a : Index (Fin n)}
    {u : Option (Fin n)} {s : Finset (Fin n)}

/-- Real constant in the pointwise kernel estimate, separated from the
arity factor. No sup over the frequency scale is needed. -/
def base (α c : ℝ) (q : ℝ → ℂ) (r : ℕ) : ℝ :=
  |c * GraphTame.profileSize q r * ∫ z, Multilinear.majorant α z ∂Multilinear.strip|

theorem base_nonneg (α c : ℝ) (q : ℝ → ℂ) (r : ℕ) : 0 ≤ base α c q r := abs_nonneg _

theorem factorX_product (hs : Selected m a u s) :
    factorX P.lambda k u * (∏ j, factor P.A P.lambda a none s j (k j)) =
      ∏ j, factor P.A P.lambda a u s j (k j) := by
  cases u with
  | none => rw [factorX, one_mul]
  | some i =>
    have hi : i ∉ s := fun h => hs.free _ h rfl
    rw [← Finset.mul_prod_erase _ _ (mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => factor P.A P.lambda a (some i) s j (k j)) (mem_univ i),
      ← mul_assoc, factor_horizontal P.A P.lambda a hi P.scale,
      factor_free P.A P.lambda a hi (by simp : (none : Option (Fin n)) ≠ some i),
      factorX]
    refine congrArg (fun v : ℝ => P.lambda * |k i| * value P.A i (a (some i)) (k i) * v) ?_
    refine prod_congr rfl fun j hj => ?_
    have hij : (some i : Option (Fin n)) ≠ some j := by
      exact fun h => (mem_erase.mp hj).1 (Option.some.inj h).symm
    simp only [factor, Multilinear.weight, KernelFubini.size, KernelFubini.amplitude,
      KernelFubini.slope, input_other P.A P.lambda hij]
    rfl

/-- Lemma 3.6 at one real frequency tuple. The auxiliary Dirac measure
supplies integrability in the input interface. The bound itself holds
for every k, with no exceptional set. -/
theorem term_bound (ha : a ∈ through (Fin n) m) (hs : Selected m a u s) (x : ℝ) (y : E) :
    factorX P.lambda k u * ‖P.term a x k y‖ ≤
      (∏ j, factor P.A P.lambda a u s j (k j)) * (base P.α P.c P.q (a none) * 8^n) := by
  have hr := (ModeLeibniz.degree_le a none).trans (mem_through.mp ha)
  have hg := KernelFubini.geometry_intervals P.small P.upper
    (show ModeLeibniz.plus P.ε = _ from rfl) (show ModeLeibniz.minus P.ε = _ from rfl) P.shape
  have hi := KernelFubini.inputs (m := fun _ => m) (μ := Measure.dirac 0)
    P.A (fun j => a (some j)) hg hs.1 (hs.positive P.order) P.scale P.measurable
    (fun _ _ => integrable_dirac (by finiteness)) (fun _ _ => integrable_dirac (by finiteness)) y y.property
  have hc := CauchyKernel.coefficient_bound_card P.alpha_pos P.alpha_lt P.nonneg
    P.cutoff P.cutoff_bound (P.regular.continuous_iteratedDeriv _ (Nat.cast_le.mpr hr))
    (GraphTame.profile_bound P _ hr) (fun _ ht => P.support_iterated hr ht) hi
  have hb := (Multilinear.mode_estimate x P.alpha_pos P.alpha_lt hi hc k).2
  rw [ModeIntegral.Family.term, Multilinear.spectral, norm_mul, Multilinear.norm_phase,
    one_mul, ← GraphFrequency.scalar_eq P, ← factorX_product P k hs, mul_assoc]
  refine mul_le_mul_of_nonneg_left (hb.trans ?_) (factorX_nonneg P.scale k u)
  change (∏ j, factor P.A P.lambda a none s j (k j)) * _ ≤ _
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun j _ =>
    factor_nonneg P.A P.lambda P.scale a none s j (k j))
  rw [Fintype.card_fin, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)

/-- A selected two-free-slot estimate for each differentiated term. -/
def charge (a : Index (Fin n)) (u : Option (Fin n)) : ℝ :=
  if ha : a ∈ through (Fin n) m then
    (∏ j, factor P.A P.lambda a u (exists_selected P.card ha u).choose j (k j)) *
      (base P.α P.c P.q (a none) * 8^n)
  else 0

theorem charge_nonneg (a : Index (Fin n)) (u : Option (Fin n)) : 0 ≤ charge P k a u := by
  unfold charge
  split
  · exact mul_nonneg (prod_nonneg fun _ _ => factor_nonneg P.A P.lambda P.scale ..)
      (mul_nonneg (base_nonneg ..) (by positivity))
  · exact le_rfl

theorem charge_bound (ha : a ∈ through (Fin n) m) (u : Option (Fin n)) (x : ℝ) (y : E) :
    factorX P.lambda k u * ‖P.term a x k y‖ ≤ charge P k a u := by
  rw [charge, dite_eq_left ha]
  exact term_bound P k ha (exists_selected P.card ha u).choose_spec x y

theorem charge_le (ha : a ∈ through (Fin n) m) (u : Option (Fin n)) (d : Fin n → ℕ)
    (hd : need a (exists_selected P.card ha u).choose ≤ d) :
    charge P k a u ≤
      (∏ j, (1 + P.lambda * |k j|) * GraphBounds.size (d j) (P.A j (k j))) *
        (base P.α P.c P.q (a none) * 8^n) := by
  rw [charge, dite_eq_left ha]
  exact mul_le_mul_of_nonneg_right
    (prod_le_prod₀ (fun _ _ => factor_nonneg P.A P.lambda P.scale ..)
      (fun j _ => factor_bound P.A P.lambda P.scale
        (exists_selected P.card ha u).choose_spec (hd j) (k j)))
    (mul_nonneg (base_nonneg ..) (by positivity))

theorem component_bound {r : ℕ} (hr : r ≤ m) (x : ℝ) (u : Option (Fin n)) :
    factorX P.lambda k u * ‖component E m r (P.coefficientJet x k)‖ ≤
      ∑ a ∈ degree (Fin n) r, (multiplicity a : ℝ) * charge P k a u := by
  have hu := factorX_nonneg P.scale k u
  rw [← Real.norm_of_nonneg hu, ← norm_smul, ContinuousMap.norm_le _
    (sum_nonneg fun a _ => mul_nonneg (Nat.cast_nonneg _) (charge_nonneg P k a u))]
  intro y
  rw [smul_apply, norm_smul, Real.norm_of_nonneg hu, P.coefficientJet_leibniz hr]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le ..) hu).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [norm_mul, Complex.norm_natCast, mul_left_comm]
  have ht := mem_through.mpr ((mem_degree.mp ha).trans_le hr)
  exact mul_le_mul_of_nonneg_left (charge_bound P k ht u x y) (Nat.cast_nonneg _)

theorem sum_bound (x : ℝ) :
    (1 + P.lambda * |∑ j, k j|) * ‖P.coefficientJet x k‖ ≤
      ∑ a ∈ through (Fin n) m, ∑ u, (multiplicity a : ℝ) * charge P k a u := by
  refine (mul_le_mul_of_nonneg_right (splitX P.scale k) (norm_nonneg _)).trans ?_
  rw [GraphTame.norm_range, Finset.sum_mul, Finset.sum_comm]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [Finset.mul_sum, sum_through]
  exact Finset.sum_le_sum fun r hr => component_bound P k (Nat.le_of_lt_succ (mem_range.mp hr)) x u

end Atoms

section FirstOrder

def envelope (α c : ℝ) (q : ℝ → ℂ) :=
  max (base α c q 0) (base α c q 1)

theorem envelope_nonneg (α c : ℝ) (q : ℝ → ℂ) :
    0 ≤ envelope α c q := (base_nonneg ..).trans (le_max_left ..)

variable (P : Family (Fin n) E 1) (k : Fin n → ℝ)

/-- Both the derivative on the coefficient and the derivative on a
profile input fit the same arity-independent envelope. -/
theorem charge_first {a : Index (Fin n)} (ha : a ∈ through (Fin n) 1) (u : Option (Fin n)) :
    charge P k a u ≤
      (∏ j, (1 + P.lambda * |k j|) * ‖P.A j (k j)‖) *
        (envelope P.α P.c P.q * 8^n) := by
  have hs := (exists_selected P.card ha u).choose_spec
  have hb := charge_le P k ha u (fun _ => 1) (hs.first ha)
  simp only [GraphBounds.size_eq_norm] at hb
  refine hb.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ?_ (by positivity)) ?_)
  · have ha' := (ModeLeibniz.degree_le a none).trans (mem_through.mp ha)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha' with h|h
    · rw [h]; exact le_max_left ..
    · rw [h]; exact le_max_right ..
  · have := P.scale
    exact prod_nonneg fun _ _ => by positivity

theorem first_order (x : ℝ) :
    (1 + P.lambda * |∑ j, k j|) * ‖P.coefficientJet x k‖ ≤
      (3 * envelope P.α P.c P.q) * ((n:ℝ)^2 * 8^n) *
        (∏ j, (1 + P.lambda * |k j|) * ‖P.A j (k j)‖) := by
  let R := (∏ j, (1 + P.lambda * |k j|) * ‖P.A j (k j)‖) *
        (envelope P.α P.c P.q * 8^n)
  have hR : 0 ≤ R := by
    have := P.scale
    exact mul_nonneg (prod_nonneg fun _ _ => by positivity)
      (mul_nonneg (envelope_nonneg ..) (by positivity))
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by simpa using P.card)
  have hm : (∑ a ∈ through (Fin n) 1, ∑ _u : Option (Fin n), (multiplicity a : ℝ)) =
      2 + 3 * (n:ℝ) + (n:ℝ)^2 := by
    exact_mod_cast (show (∑ a ∈ through (Fin n) 1, ∑ _u : Option (Fin n), ModeCount.multiplicity a) =
      2 + 3 * n + n^2 by simpa only [Fintype.card_fin] using
        (first_order_mass (ι := Fin n)))
  calc
    _ ≤ _ := sum_bound P k x
    _ ≤ (∑ a ∈ through (Fin n) 1, ∑ _u : Option (Fin n), (multiplicity a : ℝ)) * R := by
      simp only [sum_mul]
      exact sum_le_sum fun a ha => sum_le_sum fun u _ =>
        mul_le_mul_of_nonneg_left (charge_first P k ha u) (Nat.cast_nonneg _)
    _ ≤ 3 * (n:ℝ)^2 * R := by
      rw [hm]
      exact mul_le_mul_of_nonneg_right (by nlinarith) hR
    _ = _ := by unfold R; ring

end FirstOrder

section HigherOrder

/-- Real-valued version of the arity count in Lemma 3.8(c).
Every term is finite here, including at individual atoms. -/
theorem count_real (hn : 2 ≤ Fintype.card (Fin n))
    (T : Index (Fin n) → Option (Fin n) → ℝ)
    (H : Fin n → ℝ) (R : Finset (Fin n) → ℝ)
    (ht : ∀ a u, 0 ≤ T a u) (hh : ∀ i, 0 ≤ H i) (hr : ∀ s, 0 ≤ R s)
    (h : ∀ a ∈ through (Fin n) m, ∀ u, T a u ≤ R (slots a) ∨
      ∃ i, exceptional m a i ∧ T a u ≤ H i) :
    (∑ a ∈ through (Fin n) m, ∑ u, (multiplicity a : ℝ) * T a u) ≤
      ((4*n^2 : ℕ) : ℝ) * (∑ i, H i) +
      ((2*(m+1)^(m+1)*n : ℕ) : ℝ) * ∑ S ∈ supports (Fin n) m, R S := by
  have hc := ModeCount.tame_c (m := m) hn (fun a u => ENNReal.ofReal (T a u))
    (fun i => ENNReal.ofReal (H i)) (fun s => ENNReal.ofReal (R s)) (by
      intro a ha u
      rcases h a ha u with hs | ⟨i,hi,hu⟩
      · exact Or.inl (ENNReal.ofReal_le_ofReal hs)
      · exact Or.inr ⟨i,hi,ENNReal.ofReal_le_ofReal hu⟩)
  rw [Fintype.card_fin] at hc
  have ht' (a : Index (Fin n)) (u : Option (Fin n)) :
      0 ≤ (multiplicity a : ℝ) * T a u := mul_nonneg (Nat.cast_nonneg _) (ht a u)
  have hh' := mul_nonneg (Nat.cast_nonneg (α := ℝ) (4*n^2)) (sum_nonneg
    (s := (univ : Finset (Fin n))) (fun i _ => hh i))
  have hr' := mul_nonneg (Nat.cast_nonneg (α := ℝ) (2*(m+1)^(m+1)*n))
    (sum_nonneg (s := supports (Fin n) m) (fun s _ => hr s))
  apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg hh' hr')).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun a _ => sum_nonneg fun u _ => ht' a u),
    ENNReal.ofReal_add hh' hr', ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_sum_of_nonneg (fun i _ => hh i),
    ENNReal.ofReal_sum_of_nonneg (fun s _ => hr s)]
  simp only [ENNReal.ofReal_natCast]
  refine le_trans (le_of_eq ?_) hc
  refine sum_congr rfl fun a _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun u _ => ht' a u)]
  exact sum_congr rfl fun u _ => by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

def lowerEnvelope (α c : ℝ) (q : ℝ → ℂ) (m : ℕ) : ℝ :=
  ∑ r ∈ range (m+1), base α c q r

theorem lowerEnvelope_nonneg (α c : ℝ) (q : ℝ → ℂ) (m : ℕ) :
    0 ≤ lowerEnvelope α c q m := sum_nonneg fun _ _ => base_nonneg ..

variable (P : Family (Fin n) E m) (k : Fin n → ℝ)

/-- One marked input (highest derivative) or a subset of marked inputs
(lower derivatives), with the original horizontal weight in every slot. -/
def marked (d : Fin n → ℕ) : ℝ :=
  ∏ j, (1 + P.lambda * |k j|) * GraphBounds.size (d j) (P.A j (k j))

theorem marked_nonneg (d : Fin n → ℕ) : 0 ≤ marked P k d := by
  have := P.scale
  exact prod_nonneg fun _ _ => mul_nonneg (by positivity) (GraphBounds.size_nonneg ..)

theorem higher_order (hm : 2 ≤ m) (x : ℝ) :
    (1 + P.lambda * |∑ j, k j|) * ‖P.coefficientJet x k‖ ≤
      (4 * base P.α P.c P.q 0) * ((n:ℝ)^2 * 8^n) *
        (∑ z, marked P k (highOrder m z)) +
      (2 * (m+1:ℝ)^(m+1) * lowerEnvelope P.α P.c P.q m) * ((n:ℝ) * 8^n) *
        ∑ S ∈ supports (Fin n) m, marked P k (lowOrder m S) := by
  let H (i : Fin n) := marked P k (highOrder m i) * (base P.α P.c P.q 0 * 8^n)
  let R (S : Finset (Fin n)) :=
    marked P k (lowOrder m S) * (lowerEnvelope P.α P.c P.q m * 8^n)
  have hh (i : Fin n) : 0 ≤ H i :=
    mul_nonneg (marked_nonneg ..) (mul_nonneg (base_nonneg ..) (by positivity))
  have hr (s : Finset (Fin n)) : 0 ≤ R s :=
    mul_nonneg (marked_nonneg ..) (mul_nonneg (lowerEnvelope_nonneg ..) (by positivity))
  have ht (a : Index (Fin n)) (ha : a ∈ through (Fin n) m) (u : Option (Fin n)) :
      charge P k a u ≤ R (slots a) ∨ ∃ i, exceptional m a i ∧ charge P k a u ≤ H i := by
    have hs := (exists_selected P.card ha u).choose_spec
    rcases hs.cases hm ha with ho | ⟨i,hi,h0,_,ho⟩
    · left
      refine (charge_le P k ha u _ ho).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right ?_ (by positivity)) (marked_nonneg ..))
      exact single_le_sum (f := base P.α P.c P.q) (fun _ _ => base_nonneg ..)
        (mem_range.mpr (Nat.lt_succ_of_le
          ((ModeLeibniz.degree_le a none).trans (mem_through.mp ha))))
    · right
      refine ⟨i,hi,?_⟩
      have h' := charge_le P k ha u _ ho
      rw [h0] at h'
      exact h'
  refine (sum_bound P k x).trans ((count_real P.card (charge P k) H R
    (charge_nonneg P k) hh hr ht).trans_eq ?_)
  unfold H R
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  push_cast
  ring

end HigherOrder

section Application

open Weighted (Front both)
open WaveCoefficients (AtomBound Tame Formal A B X seed Coeff)
open WaveBootstrap (weight weight_nonneg shift)
open WaveResolvent (Space Bounds costAll)
open WaveRadius (Low radius lowCost)
open scoped Gsqg.GraphFront

variable (F : Front) (he : F.ε ≤ 1 / 10) {α : ℝ} (ha : 0 < α) (h1 : α < 1)
  (l : ℝ) (hl : 0 ≤ l)

/-- The constant for the actual front depends on the profile and α alone. -/
def constant (α : ℝ) : ℝ :=
  3 * envelope α (HeatKernel.coefficient α) (GraphFront.signed F)

theorem constant_nonneg (α : ℝ) : 0 ≤ constant F α :=
  mul_nonneg (by norm_num) (envelope_nonneg ..)

theorem atoms : AtomBound (weight l) (constant F α)
    (WaveKernel.matrix F he ha h1 l hl 1 le_rfl) := by
  refine ⟨WaveKernel.zero F he ha h1 l hl 1 le_rfl,
    WaveKernel.left F he ha h1 l hl 1 le_rfl, WaveKernel.right F he ha h1 l hl 1 le_rfl, ?_⟩
  intro i hi t f
  rw [WaveKernel.matrix_eq F he ha h1 l hl 1 le_rfl hi, weight, Int.cast_sum]
  exact first_order (WaveKernel.family F he ha h1 l hl 1 le_rfl hi f) (fun j => (t j : ℝ)) 0

theorem tame : Tame (weight l) (constant F α) (WaveKernel.forms F he ha h1 l hl 1 le_rfl) :=
  (atoms F he ha h1 l hl).tame (weight_nonneg hl)

variable {l} {μ C H D : ℝ} {M : ℕ → ℝ} {v : Space F 1} {Z : Coeff (Space F 1)}

/-- The coefficient of each projected majorant in (nl:claim). -/
def multiplier (α : ℝ) (M : ℕ → ℝ) : ℝ :=
  M 1 * (constant F α * (2^2 * 8^2))

theorem projected (hb : Bounds F ha h1 l μ C M)
    (hz : Formal l (WaveSpectrum.family F ha h1 1 l μ)
      (WaveKernel.forms F he ha h1 l hl 1 le_rfl)
      (seed v (GraphNegative.jet (both F) 1 v)) Z) :
    (∀ n, 0 ≤ A (weight l) Z n) ∧ (∀ n, 0 ≤ B (weight l) Z n) ∧ B (weight l) Z 1 = 0 ∧
    (∀ n, 2 ≤ n → B (weight l) Z n ≤ multiplier F α M *
      WaveBootstrap.fan (A (weight l) Z + B (weight l) Z) 2 n) ∧
    (∀ n, 2 ≤ n → A (weight l) Z n ≤ multiplier F α M * (μ^2)⁻¹ *
      (WaveBootstrap.cross (A (weight l) Z + B (weight l) Z) (B (weight l) Z) n +
        WaveBootstrap.fan (A (weight l) Z + B (weight l) Z) 3 n)) :=
  hz.projected (WaveSpectrum.invertible_tail F ha h1 hb 1) (WaveSpectrum.estimate_tail F ha h1 hb 1)
    (WaveKernel.adds F he ha h1 l hl 1 le_rfl) (tame F he ha h1 l hl) (constant_nonneg F α)
    (hb.pos_m 1).le (weight_nonneg hl)

/-- Lower bound on the first-order bootstrap constant. Higher-order
estimates may enlarge this before fixing the common radius. -/
def threshold (H : ℝ) (M : ℕ → ℝ) : ℝ :=
  max (2 * (1+H) * costAll F ha h1 1) (WaveBootstrap.cost (multiplier F α M))

theorem lifted_norm {e : Space F 0} (h : WaveSpectrum.Leading F ha h1 l μ e)
    (hv : coord (both F) 1 0 v = coord (both F) 0 0 e) :
    1 ≤ ‖v‖ := by
  have h0 : ‖coord (both F) 0 0 e‖ = 1 := by
    rw [← GraphBounds.size_zero, GraphBounds.size_eq_norm, h.norm]
  rw [← h0, ← hv, VerticalJet.norm_eq_sum (both F) 1 v]
  exact single_le_sum (f := fun j => ‖coord (both F) 1 j v‖)
    (fun _ _ => norm_nonneg _) (mem_univ 0)

/-- Independent of vertical order, as required for a common radius. -/
def topCost (α : ℝ) : ℝ := 4 * base α (HeatKernel.coefficient α) (GraphFront.signed F) 0

def lowerCost (α : ℝ) (m : ℕ) : ℝ :=
  2 * (m+1:ℝ)^(m+1) * lowerEnvelope α (HeatKernel.coefficient α) (GraphFront.signed F) m

theorem topCost_nonneg (α : ℝ) : 0 ≤ topCost F α :=
  mul_nonneg (by norm_num) (base_nonneg ..)

theorem lowerCost_nonneg (α : ℝ) (m : ℕ) : 0 ≤ lowerCost F α m :=
  mul_nonneg (by positivity) (lowerEnvelope_nonneg ..)

/-- The exact two terms of the marked-product estimate on the
true infinite-strip kernel. -/
theorem higher (l : ℝ) (hl : 0 ≤ l) (m : ℕ) (hm : 2 ≤ m) {i : ℕ} (hi : 2 ≤ i)
    (t : Fin i → ℤ) (a : Fin i → Space F m) :
    weight l (∑ j, t j) * ‖WaveKernel.matrix F he ha h1 l hl m (by omega) i t a‖ ≤
      topCost F α * ((i:ℝ)^2 * 8^i) *
        (∑ z, ∏ j, weight l (t j) * GraphBounds.size (highOrder m z j) (a j)) +
      lowerCost F α m * ((i:ℝ) * 8^i) * ∑ S ∈ supports (Fin i) m,
        ∏ j, weight l (t j) * GraphBounds.size (lowOrder m S j) (a j) := by
  have hm' : 1 ≤ m := by omega
  rw [WaveKernel.matrix_eq F he ha h1 l hl m hm' hi, weight, Int.cast_sum]
  exact higher_order (WaveKernel.family F he ha h1 l hl m hm' hi a)
    (fun j => (t j : ℝ)) hm 0

/-- The same eigenfunction, its normalized first-order lift, and the
actual formal solution. The norm majorants below apply to this Z. -/
structure Solution (l μ : ℝ) (hl : 0 ≤ l) (v : Space F 1)
    (Z : Coeff (Space F 1)) : Prop where
  leading : ∃ e, WaveSpectrum.Leading F ha h1 l μ e ∧
    coord (both F) 1 0 v = coord (both F) 0 0 e
  symmetry : WavePhase.Symmetric F v
  norm : ‖v‖ ∈ Set.Icc 1 (costAll F ha h1 1)
  formal : Formal l (WaveSpectrum.family F ha h1 1 l μ)
    (WaveKernel.forms F he ha h1 l hl 1 le_rfl)
    (seed v (GraphNegative.jet (both F) 1 v)) Z

variable {F he ha h1 hl}

theorem Solution.low (h : Solution F he ha h1 l μ hl v Z)
    (hb : Bounds F ha h1 l μ C M) (hh : l ≤ H) (hd : threshold F ha h1 H M ≤ D)
    {r : ℝ} (hr : 0 ≤ r) :
    Low (A (weight l) Z 1) μ r D
      (shift (A (weight l) Z)) (shift (B (weight l) Z)) ∧
    B (weight l) Z 1 = 0 ∧ A (weight l) Z 2 = 0 :=
  WaveBootstrap.projected_low h.formal (WaveSpectrum.invertible_tail F ha h1 hb 1)
    (WaveSpectrum.estimate_tail F ha h1 hb 1) (WaveKernel.adds F he ha h1 l hl 1 le_rfl)
    (tame F he ha h1 l hl) (constant_nonneg F α) (hb.pos_m 1).le ⟨hl,hh⟩ h.norm
    ((GraphNegative.jet_norm _ _ v).trans_le h.norm.2) hd hr

/-- A nonempty radius, valid even for the least admissible D. -/
theorem Solution.radius_mem (h : Solution F he ha h1 l μ hl v Z)
    (hh : l ≤ H) (hd : threshold F ha h1 H M ≤ D) :
    radius D ∈ Set.Ioc (0:ℝ) 1 := by
  have hH := hl.trans hh
  have hn := (norm_nonneg v).trans h.norm.2
  exact WaveRadius.radius_mem ((show 0 ≤ 2 * (1+H) * costAll F ha h1 1 by positivity).trans
    ((le_max_left ..).trans hd))

/-- The two bounds of (nl:N6b) with summability and the smallness
used in Step 3. In particular the third-order gain on the first
harmonic has not been spent on the off-resonant modes. -/
theorem Solution.converges (h : Solution F he ha h1 l μ hl v Z)
    (hb : Bounds F ha h1 l μ C M) (hh : l ≤ H) (hd : threshold F ha h1 H M ≤ D)
    (hμ : μ ∈ Set.Ioc (0:ℝ) 1) {r : ℝ} (hr : r ∈ Set.Icc 0 (radius D * μ)) :
    Summable (fun n : ℕ => r^(n+2) * B (weight l) Z (n+2)) ∧
    (∑' n : ℕ, r^(n+2) * B (weight l) Z (n+2)) ≤ lowCost D * r^2 ∧
    Summable (fun n : ℕ => r^(n+3) * A (weight l) Z (n+3)) ∧
    (∑' n : ℕ, r^(n+3) * A (weight l) Z (n+3)) ≤ lowCost D * (μ^2)⁻¹ * r^3 ∧
    Summable (fun n : ℕ => r^(n+1) * X (weight l) Z (n+1)) ∧
    (∑' n : ℕ, r^(n+1) * X (weight l) Z (n+1)) ≤ 1/32 :=
  WaveBootstrap.projected_converges h.formal (WaveSpectrum.invertible_tail F ha h1 hb 1)
    (WaveSpectrum.estimate_tail F ha h1 hb 1) (WaveKernel.adds F he ha h1 l hl 1 le_rfl)
    (tame F he ha h1 l hl) (constant_nonneg F α) (hb.pos_m 1).le ⟨hl,hh⟩ h.norm
    ((GraphNegative.jet_norm _ _ v).trans_le h.norm.2) hd hμ hr

variable (ha h1)
open Filter
open scoped Topology

/-- Existence of the first-order wave coefficients with the actual
front and full-plane kernel throughout a left neighborhood of the
critical wavenumber. The same C, M and hence the same threshold work
throughout this neighborhood. -/
theorem physical :
    ∃ ε : ℝ, 0 < ε ∧ ∀ F : Front, F.ε ≤ ε → ∀ h : CriticalBand.Thin α F,
      let K := CriticalWindow.critical ha h1 h 0
      ∃ he : F.ε ≤ 1/10, ∃ C : ℝ, ∃ M : ℕ → ℝ, ∀ᶠ l in 𝓝[<] K,
        let μ := WaveSpectrum.rate F ha h1 l
        l ∈ Set.Ico (3/4*K) K ∧ μ ∈ Set.Ioc (0:ℝ) 1 ∧ Bounds F ha h1 l μ C M ∧
        ∃ hl : 0 < l, ∃ v Z, Solution F he ha h1 l μ hl.le v Z := by
  obtain ⟨ε,hε,hs⟩ := WavePhase.physical_modes ha h1
  refine ⟨min ε (1/10), by positivity, ?_⟩
  intro F hf h K
  obtain ⟨hε',he⟩ := le_min_iff.mp hf
  obtain ⟨C,M,hu⟩ := hs F hε' h
  refine ⟨he,C,M,?_⟩
  filter_upwards [hu] with l hl
  obtain ⟨hl',hm,⟨e,hg,hsym⟩,hb⟩ := hl
  have hk : 0 < K := (CriticalWindow.critical_spec ha h1 h le_rfl).pos
  have hp : 0 < l := (show 0 < 3/4*K by positivity).trans_le hl'.1
  obtain ⟨v,hv,hn,hr⟩ := WavePhase.physical_recurrence F ha h1 hb hp hg 1
  obtain ⟨Z,hz,_⟩ := hr (WaveKernel.forms F he ha h1 l hp.le 1 le_rfl)
  exact ⟨hl',hm,hb,hp,v,Z,⟨e,hg,hv⟩, WavePhase.lift_symmetry F hv hsym,
    ⟨lifted_norm F ha h1 hg hv,hn⟩,hz⟩

end Application

end Gsqg.WaveTame

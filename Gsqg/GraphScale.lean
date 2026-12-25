module

public import Gsqg.KernelCutoff
public import Gsqg.ModeVarying
public import Gsqg.GraphTame
public import Gsqg.GraphFront
public import Gsqg.ModeRowDiff
public import Gsqg.TruncatedGeneral

@[expose] public section

/-!
# Changing the horizontal scale in graph coordinates

Lemma 3.20 (`nl:lam`). Each summand of the telescoping difference contains
one horizontal frequency and one horizontal distance. The latter must be
kept when integrating the kernel on the unbounded strip.
-/

noncomputable section

open MeasureTheory Set Filter Finset
open scoped ENNReal
open Gsqg.Multilinear Gsqg.CauchyKernel

namespace Gsqg.GraphScale

variable {n m : ℕ} {α c l l' L Q : ℝ} {χ : ℝ → ℝ} {q : ℝ → ℂ}

/-- Telescoping with a separate bound at each slot. -/
theorem telescope {f g : Fin n → ℂ} {b : Fin n → ℝ}
    (hf : ∀ i, ‖f i‖ ≤ b i) (hg : ∀ i, ‖g i‖ ≤ b i) :
    ‖(∏ i, f i) - ∏ i, g i‖ ≤
      ∑ i, ‖f i - g i‖ * ∏ j ∈ univ.erase i, b j := by
  have e := prod_sub_ordered univ f (fun i => f i - g i)
  simp only [sub_sub_cancel] at e
  rw [e, sub_sub_cancel]
  refine (norm_sum_le ..).trans (sum_le_sum fun i _ => ?_)
  have he : univ.erase i =
      (univ.filter (fun j => j < i)) ∪ (univ.filter (fun j => i < j)) := by
    ext j
    simp
  have hd : Disjoint (univ.filter (fun j => j < i)) (univ.filter (fun j => i < j)) := by
    exact disjoint_left.mpr fun j hj hj' =>
      (not_lt_of_ge (mem_filter.mp hj).2.le) (mem_filter.mp hj').2
  rw [norm_mul, norm_mul, norm_prod, norm_prod, mul_assoc, he, prod_union hd]
  gcongr
  · exact prod_nonneg fun j _ => (norm_nonneg _).trans (hg j)
  · exact hg _
  · exact hf _

theorem displacement {a : ℝ → ℝ → ℂ} {k x y b : ℝ} {z : ℝ × ℝ}
    (ha : ‖a k (y-z.2)‖ ≤ b) :
    ‖delta l x y a k z - delta l' x y a k z‖ ≤ |l-l'| * |k| * |z.1| * b := by
  rw [delta, delta, sub_sub_sub_cancel_left, ← sub_mul, norm_mul]
  refine mul_le_mul ?_ ha (norm_nonneg _) (by positivity)
  have h := phase_displacement (k*(x-l*z.1)) ((l-l')*k*z.1)
  rwa [show k*(x-l*z.1)+(l-l')*k*z.1=k*(x-l'*z.1) by ring, abs_mul, abs_mul] at h

theorem delta_min {a : ℝ → ℝ → ℂ} {k x y b : ℝ} {z : ℝ × ℝ}
    (hl : 0 ≤ l) (hL : l ≤ L) (ha : ‖a k y‖ ≤ b) (hb : ‖a k (y-z.2)‖ ≤ b)
    (hd : ‖a k y - a k (y-z.2)‖ ≤ 2 * |z.2| * b) :
    ‖delta l x y a k z‖ ≤ (2*min 1 ‖z‖) * ((1+L*|k|)*b) := by
  have hp := (norm_nonneg _).trans ha
  have hLp := hl.trans hL
  rcases le_total 1 ‖z‖ with hz|hz
  · rw [min_eq_left hz, mul_one]
    exact (delta_free ha hb).trans (by nlinarith [mul_nonneg (mul_nonneg hLp (abs_nonneg k)) hp])
  · rw [min_eq_right hz, mul_right_comm]
    exact (delta_lipschitz hl hb hd).trans (by gcongr)

/-- A single integrable majorant, independent of the cutoff. In the
far field the extra horizontal distance costs one power of decay. -/
theorem kernel_displacement (hn : 2 ≤ n) (h₀ : 0 < α) (h₁ : α < 1)
    (hc : 0 ≤ c) (hχ : ∀ r, |χ r| ≤ 1) (q : ℝ → ℂ) (y : ℝ)
    {z : ℝ × ℝ} (hz : |z.2| ≤ 3) :
    ‖coefficient (n-1) α c χ q y z‖ * (|z.1| * (2*min 1 ‖z‖)^(n-1)) ≤
      4*c*8^n*‖q (y-z.2)‖*majorant α z := by
  have hu : n-1+1 = n := by omega
  have ht := majorant_nonneg α z
  have hm : 0 ≤ min 1 ‖z‖ := by positivity
  suffices h : ‖coefficient (n-1) α c χ q y z‖ * (|z.1| * (min 1 ‖z‖)^(n-1)) ≤
      4 * (c*4^n*‖q (y-z.2)‖*majorant α z) by
    rw [mul_pow, mul_left_comm |z.1|, ← mul_assoc, mul_right_comm]
    refine (mul_le_mul h (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.sub_le n 1))
      (by positivity) (by positivity)).trans_eq ?_
    rw [show (8:ℝ)=4*2 by norm_num, mul_pow]
    ring
  by_cases hr : |z.1| ≤ 4
  · have hn' : (range (n-2)).card + 2 = n-1+1 := by rw [card_range]; omega
    have hk := Schur.near_kernel hn' h₀ h₁ hc hχ q y z
    rw [card_range,hu] at hk
    have hw : min 1 ‖z‖ ^ (n-1) ≤ ‖z‖^(n-2) := by
      refine (pow_le_pow_of_le_one hm (min_le_left ..) (by omega : n-2 ≤ n-1)).trans ?_
      exact pow_le_pow_left₀ hm (min_le_right ..) _
    refine (mul_le_mul_of_nonneg_left (mul_le_mul hr hw (by positivity) (by norm_num))
      (norm_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hk (by norm_num)
  · have ha : 4 < |z.1| := lt_of_not_ge hr
    have h : z ≠ 0 := by intro h; subst z; norm_num at ha
    have hk : ‖coefficient (n-1) α c χ q y z‖ ≤
        c*4^n*‖q (y-z.2)‖*|z.1|^(-α-2) := by
      rw [coefficient, ite_eq_right h]
      conv_rhs => arg 1; arg 1; arg 2; rw [← hu]
      apply Schur.normalize hc (by positivity)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      refine (mul_le_mul_of_nonneg_right (hχ z.1) (abs_nonneg _)).trans ?_
      rw [one_mul]
      exact vertical_far (by omega) h₀ h₁ hc ha.le hz
    have hw : min 1 ‖z‖ ^ (n-1) ≤ 1 := pow_le_one₀ hm (min_le_left ..)
    have he : ‖z‖ = |z.1| := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_eq_left (by linarith)]
    refine (mul_le_mul hk (mul_le_mul_of_nonneg_left hw (abs_nonneg _))
      (by positivity) (by positivity)).trans ?_
    rw [mul_one, mul_assoc, ← Real.rpow_add_one (by linarith : |z.1| ≠ 0),
      show -α-2+1= -(1+α) by ring]
    have he' : majorant α z = |z.1|^(-(1+α)) := by rw [majorant, he]
    rw [← he']
    exact le_mul_of_one_le_left (by positivity) (by norm_num)

section Tuple

variable {g : Fin n → ℝ → ℂ} {b B : Fin n → ℝ} {E : Set ℝ}

/-- The slot in which the phase has changed uses only the sup norm `b`.
Every other slot uses the first-derivative bound `B`. -/
def charge (k b B : Fin n → ℝ) (L : ℝ) (i : Fin n) :=
  |k i| * b i * ∏ j ∈ univ.erase i, (1+L*|k j|)*B j

theorem mode_difference (hn : 2 ≤ n) (k : Fin n → ℝ) (hl : 0 ≤ l) (hl' : 0 ≤ l')
    (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hχ : Measurable χ) (hχb : ∀ r, |χ r| ≤ 1)
    (hqc : Continuous q) (hqb : ∀ t, ‖q t‖ ≤ Q) (hs : ∀ t ∉ E, q t = 0)
    (hm : ∀ i, Measurable (g i)) (hg : ∀ i, ∀ t ∈ E, ‖g i t‖ ≤ b i)
    (hb : ∀ i, b i ≤ B i)
    (hd : ∀ i, ∀ t ∈ E, ∀ u ∈ E, ‖g i t - g i u‖ ≤ 2 * |t-u| * B i)
    {y : ℝ} (hy : y ∈ E) :
    let M := fun u => mode (coefficient (n-1) α c χ q y) u y (fun i _ => g i) k
    ‖M l - M l'‖ ≤
      4*c*8^n*Q*(∫ z, majorant α z ∂strip)*|l-l'| * ∑ i, charge k b B (max l l') i := by
  let a := fun (i : Fin n) (_ : ℝ) => g i
  let K := coefficient (n-1) α c χ q y
  let F := fun u => integrand K u 0 y a k
  let L := max l l'
  have hL : 0 ≤ L := hl.trans (le_max_left ..)
  have hp (i) := (norm_nonneg _).trans (hg i _ hy)
  have hB (i) := (hp i).trans (hb i)
  have hQ := (norm_nonneg _).trans (hqb y)
  have hK := coefficient_bound (n-1) y h₀ h₁ hc hχ hχb hqc hqb hs
  rw [show n-1+1=Fintype.card (Fin n) by rw [Fintype.card_fin]; omega] at hK
  have hi (u : ℝ) (hu : 0 ≤ u) : Integrable (F u) strip := by
    obtain ⟨s,_,hs'⟩ := Finset.exists_subset_card_eq
      (show n - 2 ≤ (univ : Finset (Fin n)).card by simp)
    have ha : Inputs (Measure.dirac 0) s u y E a (fun i _ => B i) := by
      refine ⟨by rw [hs',Fintype.card_fin]; omega, hu, hy,
        fun j => (hm j).comp measurable_snd, fun j _ t ht => (hg j t ht).trans (hb j),
        fun j _ _ t ht => hd j y hy t ht, fun _ _ => integrable_dirac (by simp),
        fun _ _ => integrable_dirac (by simp)⟩
    exact (mode_estimate 0 h₀ h₁ ha hK k).1
  let C := 4*c*8^n*Q*|l-l'| * ∑ i, charge k b B L i
  have hmj : ∀ᵐ z ∂strip, ‖F l z - F l' z‖ ≤ C * majorant α z := by
    filter_upwards [Schur.strip_height] with z hz
    have ht := majorant_nonneg α z
    have hw (j) : 0 ≤ (1+L*|k j|)*B j := by have := hB j; positivity
    have hv (i) : 0 ≤ ∏ j ∈ univ.erase i, (1+L*|k j|)*B j := prod_nonneg fun j _ => hw j
    by_cases hy' : y-z.2 ∈ E
    · let D := fun u i => delta u 0 y (a i) (k i) z
      have hd' (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ L) (j : Fin n) :
          ‖D u j‖ ≤ (2*min 1 ‖z‖)*((1+L*|k j|)*B j) := by
        apply delta_min hu hu' ((hg j y hy).trans (hb j)) ((hg j _ hy').trans (hb j))
        simpa only [sub_sub_cancel, a] using hd j y hy _ hy'
      change ‖K z * (∏ j, D l j) - K z * (∏ j, D l' j)‖ ≤ _
      rw [← mul_sub, norm_mul]
      refine (mul_le_mul_of_nonneg_left
        (telescope (hd' l hl (le_max_left ..)) (hd' l' hl' (le_max_right ..)))
        (norm_nonneg _)).trans ?_
      unfold C
      rw [mul_sum, mul_sum, sum_mul]
      refine sum_le_sum fun i _ => ?_
      have hdi : ‖D l i - D l' i‖ ≤ |l-l'| *|k i| *|z.1| *b i := displacement (hg i _ hy')
      rw [prod_mul_distrib, prod_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
      have hk := (kernel_displacement hn h₀ h₁ hc hχb q y hz).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hqb _) (by positivity)) ht)
      have hv' := hv i
      have hp' := hp i
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hdi (by positivity)) (norm_nonneg _)).trans ?_
      change ‖K z‖ * _ ≤ _
      calc
        _ = ‖K z‖ * (|z.1| *(2*min 1 ‖z‖)^(n-1)) *
              (|l-l'| * charge k b B L i) := by unfold charge; ring
        _ ≤ 4*c*8^n*Q*majorant α z * (|l-l'| * charge k b B L i) :=
          mul_le_mul_of_nonneg_right hk (by unfold charge; positivity)
        _ = _ := by ring
    · have hk : K z = 0 := by simp [K, coefficient, hs _ hy']
      simp only [F, integrand, hk, zero_mul, sub_self, norm_zero]
      have : 0 ≤ ∑ i, charge k b B L i := sum_nonneg fun i _ => by
        have := hp i
        exact mul_nonneg (by positivity) (hv i)
      unfold C
      positivity
  have h := norm_integral_le_of_norm_le ((majorant_integrable h₀ h₁).const_mul C) hmj
  rw [integral_sub (hi l hl) (hi l' hl'), integral_const_mul] at h
  unfold F at h
  rw [integral_mode, integral_mode, ← mul_sub, norm_mul, norm_phase, one_mul] at h
  refine h.trans_eq ?_
  dsimp only [C,L]
  ring

end Tuple

open VerticalJet (Jet component)
open ModeIntegral (Family bound_rep)
open ModeCount (Index slots degree supports value ell)
open Compactness (rep)
open GraphTame (profileSize)

variable {E : Set ℝ} [CompactSpace E]
variable (P : Family (Fin n) E (m+1))

/-- Only the frequency scale changes. In particular both families use
the same weight function, cutoff, and input coefficients. -/
def rescale (l : ℝ) (hl : 0 ≤ l) : Family (Fin n) E (m+1) :=
  { P with lambda := l, scale := hl }

include P in
theorem chord (u : Jet E (m+1)) {r : ℕ} (hr : r ≤ m) {t v : ℝ} (ht : t ∈ E) (hv : v ∈ E) :
    ‖rep (component E (m+1) r u) t - rep (component E (m+1) r u) v‖ ≤
      2 * |t-v| * (‖component E (m+1) r u‖ + ‖component E (m+1) (r+1) u‖) := by
  have H : KernelFubini.Geometry E (ModeLeibniz.plus P.ε) (ModeLeibniz.minus P.ε) :=
    KernelFubini.geometry_intervals P.small P.upper rfl rfl P.shape
  refine profile_difference H.plus H.minus H.separation
    (fun x hx => (bound_rep _ (H.union.ge hx)).trans (le_add_of_nonneg_right (norm_nonneg _)))
    ?_ (H.union.le ht) (H.union.le hv)
  intro J hJ
  have hs : J ⊆ E := by
    rw [H.union]
    rcases (show J = ModeLeibniz.plus P.ε ∨ J = ModeLeibniz.minus P.ε by
      simpa using hJ) with rfl|rfl
    · exact subset_union_left
    · exact subset_union_right
  have hd (x) (hx : x ∈ J) :=
    (ModeIntegral.derivative_component P.pieces u (Nat.lt_succ_of_le hr) (hs hx)).mono hs
  refine ⟨fun x hx => (hd x hx).differentiableWithinAt, fun x hx => ?_⟩
  rw [(hd x hx).derivWithin (H.regular J hJ x hx)]
  exact (bound_rep _ (hs hx)).trans (le_add_of_nonneg_left (norm_nonneg _))

/-- At fixed frequency, sigma_m of the horizontal derivative in the
special slot and ell_1 or ell_(m+1) in every other slot. -/
def factor (L : ℝ) (i : Fin n) (S : Finset (Fin n)) (j : Fin n) (t : ℝ) :=
  if j = i then |t| * ∑ r ∈ range (m+1), value P.A j r t
  else ell P.A L j (if j ∈ S then m+1 else 1) t

theorem factor_nonneg (hL : 0 ≤ L) (i : Fin n) (S : Finset (Fin n)) (j : Fin n) (t : ℝ) :
    0 ≤ factor P L i S j t := by
  unfold factor
  split
  · exact mul_nonneg (abs_nonneg _) (sum_nonneg fun _ _ => norm_nonneg _)
  · exact ModeCount.ell_nonneg P.A L hL _ _ _

theorem factor_measurable (L : ℝ) (i : Fin n) (S : Finset (Fin n)) (j : Fin n) :
    Measurable (factor P L i S j) := by
  have hv (r : ℕ) : Measurable (value P.A j r) :=
    ((component E (m+1) r).continuous.comp_stronglyMeasurable (P.measurable j)).norm.measurable
  unfold factor ell
  split
  · exact (show Measurable (fun t : ℝ => |t|) by fun_prop).fun_mul (Finset.measurable_sum (range (m+1)) (fun r _ => hv r))
  · exact (show Measurable (fun t : ℝ => 1+L*|t|) by fun_prop).fun_mul
      (Finset.measurable_sum (range ((if j ∈ S then m+1 else 1)+1)) (fun r _ => hv r))

theorem charge_le {a : Index (Fin n)} (ha : (∑ j, a j) ≤ m)
    (hL : 0 ≤ L) (k : Fin n → ℝ) (i : Fin n) :
    charge k (fun j => value P.A j (a (some j)) (k j))
      (fun j => value P.A j (a (some j)) (k j) + value P.A j (a (some j)+1) (k j)) L i ≤
      ∏ j, factor P L i (slots a) j (k j) := by
  have hd (j : Fin n) := (ModeLeibniz.degree_le a (some j)).trans ha
  rw [← mul_prod_erase _ _ (mem_univ i)]
  unfold charge
  refine mul_le_mul ?_ ?_ (prod_nonneg fun _ _ => mul_nonneg (by positivity)
    (add_nonneg (norm_nonneg _) (norm_nonneg _))) (factor_nonneg P hL ..)
  · rw [factor, ite_eq_left rfl]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact single_le_sum (f := fun r => value P.A i r (k i))
      (fun _ _ => norm_nonneg _) (mem_range.mpr (Nat.lt_succ_of_le (hd i)))
  · apply prod_le_prod₀ (fun _ _ => mul_nonneg (by positivity)
      (add_nonneg (norm_nonneg _) (norm_nonneg _)))
    intro j hj
    rw [factor, ite_eq_right (mem_erase.mp hj).1, ell]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hr : a (some j)+1 ≤ (if j ∈ slots a then m+1 else 1) := by
      simp only [ModeCount.mem_slots]
      split <;> have := hd j <;> omega
    have hs : ({a (some j), a (some j)+1} : Finset ℕ) ⊆
        range ((if j ∈ slots a then m+1 else 1)+1) := by
      intro r hr'
      simp only [Finset.mem_insert,Finset.mem_singleton] at hr'
      exact mem_range.mpr (by omega)
    have h := sum_le_sum_of_subset_of_nonneg (f := fun r => value P.A j r (k j)) hs
      (fun _ _ _ => norm_nonneg _)
    simpa [value] using h

/-- A common profile constant valid for every allocation of at most
m vertical derivatives. This definition has no dependence on n. -/
def profileCost (q : ℝ → ℂ) (m : ℕ) :=
  ∑ r ∈ range (m+1), profileSize q r

theorem profile_cost_bound {r : ℕ} (hr : r ≤ m) (t : ℝ) :
    ‖iteratedDeriv r P.q t‖ ≤ profileCost P.q m := by
  refine (GraphTame.profile_bound P r (by omega) t).trans ?_
  apply single_le_sum _ (mem_range.mpr (Nat.lt_succ_of_le hr))
  exact fun j hj => (norm_nonneg _).trans (GraphTame.profile_bound P j (mem_range.mp hj).le t)

def prefactor (α c : ℝ) (q : ℝ → ℂ) (m n : ℕ) (l l' : ℝ) :=
  4*c*8^n*profileCost q m*(∫ z, majorant α z ∂strip)*|l-l'|

theorem prefactor_nonneg (l' : ℝ) : 0 ≤ prefactor P.α P.c P.q m n P.lambda l' := by
  have hc := P.nonneg
  have hq := (norm_nonneg _).trans (profile_cost_bound P (Nat.zero_le m) 0)
  have hI := integral_nonneg (μ := strip) (f := majorant P.α) (majorant_nonneg P.α)
  unfold prefactor
  positivity

theorem term_bound (hl' : 0 ≤ l') {a : Index (Fin n)} (ha : (∑ j, a j) ≤ m)
    (k : Fin n → ℝ) (y : E) :
    ‖P.term a 0 k y - (rescale P l' hl').term a 0 k y‖ ≤
      prefactor P.α P.c P.q m n P.lambda l' *
        ∑ i, ∏ j, factor P (max P.lambda l') i (slots a) j (k j) := by
  let b := fun j => value P.A j (a (some j)) (k j)
  let B := fun j => b j + value P.A j (a (some j)+1) (k j)
  let g := fun j => rep (component E (m+1) (a (some j)) (P.A j (k j)))
  have hr := (ModeLeibniz.degree_le a none).trans ha
  have hm (j) : Measurable (g j) := by
    unfold g
    rw [← KernelFubini.ext_eq_rep]
    exact ModeContinuity.ext_measurable
      (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace E)).measurableSet _
  have h := mode_difference (n := n) (by simpa using P.card) k P.scale hl'
    P.alpha_pos P.alpha_lt P.nonneg P.cutoff P.cutoff_bound
    (P.regular.continuous_iteratedDeriv (a none) (Nat.cast_le.mpr (by omega)))
    (profile_cost_bound P hr) (fun _ ht => P.support_iterated (by omega) ht) hm
    (b := b) (B := B) (fun _ _ ht => bound_rep _ ht)
    (fun _ => le_add_of_nonneg_right (norm_nonneg _))
    (fun j _ ht _ hv => chord P _ ((ModeLeibniz.degree_le a (some j)).trans ha) ht hv)
    y.property
  unfold Family.term spectral
  rw [← mul_sub, norm_mul, norm_phase, one_mul,Fintype.card_fin]
  exact h.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum fun i _ => charge_le P ha (P.scale.trans (le_max_left ..)) k i)
    (prefactor_nonneg P l'))

/-- The summation in 3.20(a) omits the special slot even if it has
vertical derivatives. -/
def subsets (m : ℕ) (i : Fin n) := (supports (Fin n) m).filter (fun S => i ∉ S)

theorem mass (i : Fin n) {r : ℕ} (hr : r ≤ m) {S : Finset (Fin n)}
    (hs : S ∈ subsets m i) :
    ∑ a ∈ (degree (Fin n) r).filter (fun a => (slots a).erase i = S), ModeCount.multiplicity a ≤
      (m+2)^m := by
  have hc : (insert i S).card ≤ m+1 := by
    rw [card_insert_of_notMem (mem_filter.mp hs).2]
    exact Nat.succ_le_succ (ModeCount.mem_supports.mp (mem_filter.mp hs).1)
  refine le_trans ?_ ((ModeCount.slots_mass (insert i S) r).trans_le
    ((Nat.pow_le_pow_left (Nat.succ_le_succ hc) r).trans
      (Nat.pow_le_pow_right (by omega : 0 < m+2) hr)))
  apply sum_le_sum_of_subset
  intro a ha
  obtain ⟨h, rfl⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨h, fun j hj => ?_⟩
  by_cases he : j = i
  · exact mem_insert.mpr (.inl he)
  · exact mem_insert.mpr (.inr (mem_erase.mpr ⟨he,hj⟩))

theorem factor_erase (L : ℝ) (i : Fin n) (S : Finset (Fin n)) (j : Fin n) (t : ℝ) :
    factor P L i S j t = factor P L i (S.erase i) j t := by
  by_cases hj : j = i <;> simp [factor,hj]

theorem collect (i : Fin n) (R : Finset (Fin n) → ℝ) (hp : ∀ S, 0 ≤ R S)
    (he : ∀ S, R S = R (S.erase i)) {r : ℕ} (hr : r ≤ m) :
    ∑ a ∈ degree (Fin n) r, (ModeCount.multiplicity a : ℝ) * R (slots a) ≤
      (↑((m+2)^m) : ℝ) * ∑ S ∈ subsets m i, R S := by
  have hs : ∀ a ∈ degree (Fin n) r, (slots a).erase i ∈ subsets m i := by
    intro a ha
    exact mem_filter.mpr ⟨ModeCount.mem_supports.mpr
      ((Finset.card_le_card (erase_subset i (slots a))).trans
        ((ModeCount.slots_card a).trans ((ModeCount.mem_degree.mp ha).trans_le hr))),
      by simp⟩
  rw [← sum_fiberwise_of_maps_to hs,mul_sum]
  apply sum_le_sum
  intro S hS
  calc
    _ = (∑ a ∈ (degree (Fin n) r).filter (fun a => (slots a).erase i = S),
        (ModeCount.multiplicity a : ℝ)) * R S := by
      rw [sum_mul]
      exact sum_congr rfl fun a ha => by rw [he (slots a), (mem_filter.mp ha).2]
    _ ≤ _ := by
      rw [← Nat.cast_sum]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mass i hr hS)) (hp S)

/-- Norm of one vertical coordinate of the difference. -/
theorem derivative_bound (hl' : 0 ≤ l') (k : Fin n → ℝ) {r : ℕ} (hr : r ≤ m) :
    ‖component E (m+1) r (P.coefficientJet 0 k - (rescale P l' hl').coefficientJet 0 k)‖ ≤
      prefactor P.α P.c P.q m n P.lambda l' * (↑((m+2)^m) : ℝ) *
        ∑ i, ∑ S ∈ subsets m i, ∏ j, factor P (max P.lambda l') i S j (k j) := by
  let R := fun (i : Fin n) (S : Finset (Fin n)) =>
    ∏ j, factor P (max P.lambda l') i S j (k j)
  have hp (i S) : 0 ≤ R i S := prod_nonneg fun j _ =>
    factor_nonneg P (P.scale.trans (le_max_left ..)) i S j _
  have he (i S) : R i S = R i (S.erase i) :=
    prod_congr rfl fun _ _ => factor_erase P ..
  have hC := prefactor_nonneg P l'
  have hR : 0 ≤ ∑ i, ∑ S ∈ subsets m i, R i S :=
    sum_nonneg fun i _ => sum_nonneg fun S _ => hp i S
  refine (ContinuousMap.norm_le _ (mul_nonneg (mul_nonneg hC (Nat.cast_nonneg _)) hR)).mpr ?_
  intro y
  have hr' := hr.trans (Nat.le_succ m)
  rw [map_sub, sub_apply, P.coefficientJet_leibniz hr',
    (rescale P l' hl').coefficientJet_leibniz hr', ← sum_sub_distrib]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ prefactor P.α P.c P.q m n P.lambda l' *
          ∑ a ∈ degree (Fin n) r, (ModeCount.multiplicity a : ℝ) * ∑ i, R i (slots a) := by
      rw [mul_sum]
      apply sum_le_sum
      intro a ha
      have ha' := (ModeCount.mem_degree.mp (show a ∈ degree (Fin n) r from ha)).trans_le hr
      rw [← mul_sub, norm_mul, Complex.norm_natCast, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (term_bound P hl' ha' k y) (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hC
      simp_rw [mul_sum]
      rw [sum_comm]
      exact sum_le_sum fun i _ => (collect i (R i) (hp i) (he i) hr).trans_eq
        (mul_sum _ _ _)

def constant (α c : ℝ) (q : ℝ → ℂ) (m : ℕ) :=
  4*c*profileCost q m*(∫ z, majorant α z ∂strip)*(↑((m+2)^m) : ℝ)*(m+1)

/-- Difference in the C^m sum norm before the pushforward by frequency addition. -/
theorem tuple_bound (hl' : 0 ≤ l') (k : Fin n → ℝ) :
    ‖ModeVarying.lower (Nat.le_succ m)
      (P.coefficientJet 0 k - (rescale P l' hl').coefficientJet 0 k)‖ ≤
      constant P.α P.c P.q m * 8^n * |P.lambda-l'| *
        ∑ i, ∑ S ∈ subsets m i, ∏ j, factor P (max P.lambda l') i S j (k j) := by
  rw [GraphTame.norm_range]
  refine (sum_le_sum (s := range (m+1)) (g := fun _ =>
    prefactor P.α P.c P.q m n P.lambda l' * (↑((m+2)^m) : ℝ) *
      ∑ i, ∑ S ∈ subsets m i, ∏ j, factor P (max P.lambda l') i S j (k j))
    (fun r hr => ?_)).trans_eq ?_
  · rw [ModeVarying.lower_component _ (Nat.le_of_lt_succ (mem_range.mp hr))]
    exact derivative_bound P hl' k (Nat.le_of_lt_succ (mem_range.mp hr))
  · rw [sum_const, card_range, nsmul_eq_mul]
    unfold prefactor constant
    push_cast
    ring

open KernelFrequency (Output)
open GraphFrequency (StripMeasure)
open StarProduct (synth)

variable {μ : Measure ℝ} [SigmaFinite μ]

/-- Push the full sum forward without assigning different output
densities to the different estimates. -/
theorem push_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {M : (Fin n → ℝ) → X} {G : ℝ → X} (h : Output μ M G)
    (hm : Push.FrequencyMeasure μ)
    {C : ℝ} {w : Fin n → Finset (Fin n) → Fin n → ℝ → ℝ}
    (hw : ∀ i S j k, 0 ≤ w i S j k) (hw' : ∀ i S j, Measurable (w i S j))
    (hM : ∀ k, ‖M k‖ ≤ C * ∑ i, ∑ S ∈ subsets m i, ∏ j, w i S j (k j)) :
    ∀ᵐ k ∂μ, ‖G k‖ₑ ≤ ENNReal.ofReal C *
      ∑ i, ∑ S ∈ subsets m i, Push.star μ (fun j t => ENNReal.ofReal (w i S j t)) k := by
  let W := fun i S j t => ENNReal.ofReal (w i S j t)
  let T := fun i S (k : Fin n → ℝ) => ∏ j, W i S j (k j)
  have hW (i S) : Measurable (Push.star μ (W i S)) := Measure.measurable_rnDeriv _ _
  have ht (i S) : Measurable (T i S) :=
    Finset.measurable_prod _ (fun j _ => (hw' i S j).ennreal_ofReal.comp (measurable_pi_apply j))
  have he (i) (s : Set ℝ) (hs : MeasurableSet s) :
      (∫⁻ t in s, ∑ S ∈ subsets m i, Push.star μ (W i S) t ∂μ) =
        ∫⁻ k in (fun k => ∑ j, k j) ⁻¹' s, ∑ S ∈ subsets m i, T i S k
          ∂frequencies (Fin n) μ := by
    rw [lintegral_finsetSum _ (fun S _ => hW i S), lintegral_finsetSum _ (fun S _ => ht i S)]
    exact sum_congr rfl fun S _ => hm.setLIntegral_star _ hs
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀ h.result.1.eNorm ?_
  intro s hs _
  change _ ≤ ∫⁻ t in s, ENNReal.ofReal C *
    ∑ i, ∑ S ∈ subsets m i, Push.star μ (W i S) t ∂μ
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum _ (fun i _ => Finset.measurable_fun_sum _ (fun S _ => hW i S))]
  simp_rw [fun i => he i s hs]
  rw [← lintegral_finsetSum _ (fun i _ => Finset.measurable_fun_sum _ (fun S _ => ht i S)),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans ?_ (lintegral_mono (f := fun k => ‖M k‖ₑ) ?_)
  · rw [← ofReal_integral_norm_eq_lintegral_eNorm h.result.integrableOn,
      ← ofReal_integral_norm_eq_lintegral_eNorm h.source.integrableOn]
    exact ENNReal.ofReal_le_ofReal (h.bound (normSeminorm ℝ X) continuous_norm s hs)
  · intro k
    have hp (i S) := prod_nonneg (s := univ) (fun j _ => hw i S j (k j))
    have hp' (i) := sum_nonneg (s := subsets m i) (fun S _ => hp i S)
    have h' := ENNReal.ofReal_le_ofReal (hM k)
    rw [ofReal_norm, ENNReal.ofReal_mul' (sum_nonneg fun i _ => hp' i),
      ENNReal.ofReal_sum_of_nonneg (fun i _ => hp' i)] at h'
    refine h'.trans_eq ?_
    apply congrArg (fun u => ENNReal.ofReal C * u)
    apply sum_congr rfl
    intro i _
    rw [ENNReal.ofReal_sum_of_nonneg (fun S _ => hp i S)]
    exact sum_congr rfl fun S _ => ENNReal.ofReal_prod_of_nonneg (fun j _ => hw i S j (k j))


omit [SigmaFinite μ] in
/-- The single input hypothesis in 3.20(a) supplies the domains of
all intermediate integrals at either scale. -/
theorem domain (hL : P.lambda ≤ L)
    (hA : ∀ i, Integrable (ell P.A L i (m+1)) μ)
    (a : Index (Fin n)) (ha : (∑ j, a j) ≤ m+1) : P.Domain μ a := by
  have h (i) (r) : Integrable (fun t => (1+P.lambda*|t|) * value P.A i r t) μ := by
    have hv : StronglyMeasurable (value P.A i r) :=
      ((component E (m+1) r).continuous.comp_stronglyMeasurable (P.measurable i)).norm
    apply (hA i).mono' ((show Continuous (fun t => 1+P.lambda*|t|) by fun_prop
      ).stronglyMeasurable.mul hv).aestronglyMeasurable
    refine ae_of_all _ fun k => ?_
    have hp := P.scale
    have hv' := ModeCount.value_nonneg P.A i r k
    change ‖(1+P.lambda*|k|) * value P.A i r k‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hv'), ell]
    unfold value
    rw [← GraphTame.norm_range]
    exact mul_le_mul (by gcongr) (VerticalJet.norm_component_le E (m+1) r (P.A i k)) hv' (by
      have := hp.trans hL
      positivity)
  obtain ⟨s,hs,hd⟩ := GraphSlots.largest_two P.card ha
  refine ⟨s,hs,fun i hi => by have := hd i hi; omega, ?_, ?_⟩
  · intro i _
    apply (h i (a (some i))).mono'
      ((component E (m+1) _).continuous.comp_stronglyMeasurable (P.measurable i)
      ).norm.aestronglyMeasurable
    refine ae_of_all _ fun k => ?_
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right
      (mul_nonneg P.scale (abs_nonneg _)))
  · intro i _
    simp only [mul_add]
    exact (h i (a (some i))).add (h i (a (some i)+1))

def difference (hl' : 0 ≤ l') (k : Fin n → ℝ) :=
  ModeVarying.lower (Nat.le_succ m)
    (P.coefficientJet 0 k - (rescale P l' hl').coefficientJet 0 k)

theorem coeff_int (hL : P.lambda ≤ L)
    (hA : ∀ i, Integrable (ell P.A L i (m+1)) μ) (x : ℝ) :
    Integrable (P.coefficientJet x) (frequencies (Fin n) μ) :=
  P.coefficientJet_integrable x (domain P hL hA 0 (by simp))
    (fun a ha => domain P hL hA a ha.le)

theorem synth_difference (hl' : 0 ≤ l')
    (hA : ∀ i, Integrable (ell P.A (max P.lambda l') i (m+1)) μ)
    {G : ℝ → Jet E m} (hG : Output μ (difference P hl') G)
    (x : ℝ) (y : E) :
    component E m 0 (synth μ G x) y =
      P.form μ 0 x y - (rescale P l' hl').form μ 0 x y := by
  let Q := rescale P l' hl'
  let T := ModeVarying.lower (E := E) (Nat.le_succ m)
  have h₁ := coeff_int P (le_max_left ..) hA x
  have h₂ := coeff_int Q (show Q.lambda ≤ max P.lambda l' from le_max_right ..) hA x
  have he : synth μ G x = T (∫ k, P.coefficientJet x k - Q.coefficientJet x k
      ∂frequencies (Fin n) μ) := by
    have hh : Integrable (fun k => P.coefficientJet x k - Q.coefficientJet x k)
        (frequencies (Fin n) μ) := h₁.sub h₂
    rw [GraphFrequency.synth_phase, ← hG.phase, ← T.integral_comp_comm hh]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    change _ • T (P.coefficientJet 0 k - Q.coefficientJet 0 k) = _
    rw [← map_smul, smul_sub, GraphDerivative.phase_jet, GraphDerivative.phase_jet]
  rw [he,ModeVarying.lower_component _ (Nat.zero_le m),integral_sub h₁ h₂,
    map_sub, sub_apply, ModeIntegral.component_integral h₁, ModeIntegral.component_integral h₂]
  simp_rw [Family.coefficientJet_zero]
  rfl

set_option maxHeartbeats 600000 in
/-- Lemma 3.20(a), including mixed or purely atomic measures. G is an
actual Fourier density of the difference of the two forms. -/
theorem nl_lam_a (hm : StripMeasure μ) (hl' : 0 ≤ l')
    (hA : ∀ i, Integrable (ell P.A (max P.lambda l') i (m+1)) μ) :
    ∃ G : ℝ → Jet E m, Integrable G μ ∧
      (∀ x (y : E), component E m 0 (synth μ G x) y =
        P.form μ 0 x y - (rescale P l' hl').form μ 0 x y) ∧
      ∀ᵐ t ∂μ, ‖G t‖ₑ ≤ ENNReal.ofReal (constant P.α P.c P.q m * 8^n * |P.lambda-l'|) *
        ∑ i, ∑ S ∈ subsets m i, Push.star μ
          (fun j k => ENNReal.ofReal (factor P (max P.lambda l') i S j k)) t := by
  have h₁ := coeff_int P (le_max_left ..) hA 0
  have h₂ := coeff_int (rescale P l' hl') (show l' ≤ max P.lambda l' from le_max_right ..)
    hA 0
  have hi : Integrable (difference P hl') (frequencies (Fin n) μ) :=
    (ModeVarying.lower (E := E) (Nat.le_succ m)).integrable_comp (h₁.sub h₂)
  obtain ⟨G,hG⟩ := KernelFrequency.output (n := n) (X := Jet E m) hm.frequency hi
  refine ⟨G,hG.result,synth_difference P hl' hA hG,?_⟩
  apply push_bound (m := m) (n := n) (w := factor P (max P.lambda l'))
    (C := constant P.α P.c P.q m * 8^n * |P.lambda-l'|) hG hm.frequency
  · exact factor_nonneg P (P.scale.trans (le_max_left ..))
  · exact factor_measurable P _
  · exact tuple_bound P hl'


section Linear

open GraphExistence (Window convolveJetCLM flat_prod)
open Weighted (Front both)
open VerticalJet (prodCLM coord)
open scoped Gsqg.GraphFront

variable (F : Front) (m : ℕ)

def linear (K : C(Window,ℂ)) (D : Jet (both F) m →L[ℂ] Jet (both F) m) :=
  convolveJetCLM (GraphFront.both_local F) (prodCLM (both F) m (GraphFront.profile F m))
    (flat_prod (GraphFront.profile_flat F m)) K - D

def linearCost := volume.real (both F) * ‖prodCLM (both F) m (GraphFront.profile F m)‖

theorem linearCost_nonneg : 0 ≤ linearCost F m := by unfold linearCost; positivity

/-- The scale-independent drift cancels before the vertical derivative
is taken. The norm includes the endpoint traces on both faces. -/
theorem linear_sub (D : Jet (both F) m →L[ℂ] Jet (both F) m) (K H : C(Window,ℂ))
    (u : Jet (both F) m) :
    ‖linear F m K D u - linear F m H D u‖ ≤ linearCost F m * ‖K-H‖ * ‖u‖ := by
  unfold linear
  rw [sub_apply, sub_apply, sub_sub_sub_cancel_right]
  let T := convolveJetCLM (GraphFront.both_local F)
    (prodCLM (both F) m (GraphFront.profile F m)) (flat_prod (GraphFront.profile_flat F m))
  have h : ‖T (K-H) u‖ ≤ linearCost F m * ‖K-H‖ * ‖u‖ :=
    GraphExistence.norm_convolveJet (GraphFront.both_local F)
      (prodCLM (both F) m (GraphFront.profile F m)) (flat_prod (GraphFront.profile_flat F m))
      (K-H) u
  rw [map_sub, sub_apply] at h
  exact h

theorem linear_zero (D : Jet (both F) m →L[ℂ] Jet (both F) m) (K : C(Window,ℂ))
    (u : Jet (both F) m) (y : both F) :
    coord (both F) m 0 (linear F m K D u) y =
      (∫ z in both F, GraphExistence.extend K (y-z) *
        (GraphFront.signed F z * rep (coord (both F) m 0 u) z)) -
      coord (both F) m 0 (D u) y := by
  simp only [linear, map_sub, sub_apply,
    GraphExistence.coord_convolveJetCLM, VerticalJet.coord_zero_prod,
    VerticalJet.rep_mul, GraphFront.profile_eq, Pi.mul_apply]

variable {k : ℝ} (hα : 0 < α) (h1 : α < 1)

def infiniteKernel (κ : ℝ) := (GraphFront.kernel hα h1 κ).restrict Window

/-- Uniform kernel bound in the window in the scale variables, for
either sign of the horizontal frequency. -/
theorem infinite_lip (hl : 0 < l) (hl' : 0 < l') (hk : k ≠ 0) :
    ‖infiniteKernel hα h1 (l*|k|) - infiniteKernel hα h1 (l'*|k|)‖ ≤
      FrozenKernel.frequencyConstant α 0 * |l-l'| * |k| * (min l l' * |k|)^(α-2) := by
  have hp := abs_pos.mpr hk
  have hc := FrozenKernel.frequencyConstant_pos h1 0
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro v
  change ‖GraphFront.kernel hα h1 (l*|k|) v - GraphFront.kernel hα h1 (l'*|k|) v‖ ≤ _
  rw [GraphFront.kernel_apply hα h1 (by positivity), GraphFront.kernel_apply hα h1
    (by positivity), ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rcases le_total l l' with h|h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    exact (ModeRowDiff.kernel_lip h1 (mul_pos hl hp) le_rfl
      (mul_le_mul_of_nonneg_right h hp.le) v).trans_eq (by ring)
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h), abs_sub_comm]
    exact (ModeRowDiff.kernel_lip h1 (mul_pos hl' hp) le_rfl
      (mul_le_mul_of_nonneg_right h hp.le) v).trans_eq (by ring)

theorem nl_lam_b_infinite (hl : 0 < l) (hl' : 0 < l') (hk : k ≠ 0)
    (D : Jet (both F) m →L[ℂ] Jet (both F) m) (u : Jet (both F) m) :
    ‖linear F m (infiniteKernel hα h1 (l*|k|)) D u -
      linear F m (infiniteKernel hα h1 (l'*|k|)) D u‖ ≤
      linearCost F m * FrozenKernel.frequencyConstant α 0 * |l-l'| * |k| *
        (min l l' * |k|)^(α-2) * ‖u‖ := by
  refine (linear_sub F m D _ _ u).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (infinite_lip hα h1 hl hl' hk)
      (linearCost_nonneg F m)) (norm_nonneg u)).trans_eq ?_
  ring

end Linear

end Gsqg.GraphScale

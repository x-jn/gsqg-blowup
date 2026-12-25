module

public import Gsqg.GraphEnergy

@[expose] public section

/-!
# Backward regularity and the initial direction in Lemma 4.7(ii)

The involution on energy pairs is realized by multiplication by the sign
on both vertical faces. Its action preserves all the vertical jet norms.
The homogeneous evolution is estimated backwards order by order.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
open Gsqg.Weighted (Front plus both Pair H)
open Gsqg.GraphFront Gsqg.GraphEnergy Gsqg.VerticalJet
open Gsqg.Compactness (rep rep_of_mem)

namespace Gsqg.GraphInitial

section Sign
variable (F : Front) (m : ℕ)

theorem nonzero {x : ℝ} (hx : x ∈ both F) : x ≠ 0 := by
  intro h
  subst x
  rw [both_eq] at hx
  rcases hx with h|h
  · linarith [h.2, Weighted.left_pos F]
  · linarith [h.1, Weighted.left_pos F]

/-- The sign is locally constant even in relative neighborhoods of an
endpoint. -/
theorem sign_local {x : ℝ} (hx : x ∈ both F) :
    ∀ᶠ y in 𝓝 x, Real.sign y = Real.sign x := by
  rcases lt_or_gt_of_ne (nonzero F hx) with h|h
  · filter_upwards [Iio_mem_nhds h] with y hy
    rw [Real.sign_of_neg hy, Real.sign_of_neg h]
  · filter_upwards [Ioi_mem_nhds h] with y hy
    rw [Real.sign_of_pos hy, Real.sign_of_pos h]

def signFun : C(both F,ℂ) :=
  ⟨fun x => (Real.sign x : ℂ), continuous_iff_continuousAt.mpr fun x =>
    (continuousAt_const (y := (Real.sign x : ℂ))).congr (by
      filter_upwards [continuous_subtypeVal.continuousAt.eventually
        (sign_local F x.property)] with y hy
      exact congrArg Complex.ofReal hy.symm)⟩

theorem sign_norm (y : both F) : ‖signFun F y‖ = 1 := by
  change ‖(Real.sign (y:ℝ) : ℂ)‖ = _
  rcases lt_or_gt_of_ne (nonzero F y.property) with h|h
  · simp [Real.sign_of_neg h]
  · simp [Real.sign_of_pos h]

theorem sign_isometry (f : C(both F,ℂ)) : ‖signFun F * f‖ = ‖f‖ := by
  have h (y : both F) : ‖(signFun F * f) y‖ = ‖f y‖ := by
    rw [mul_apply, norm_mul, sign_norm, one_mul]
  apply le_antisymm
  · rw [ContinuousMap.norm_le _ (norm_nonneg _)]
    intro y
    rw [h]
    exact f.norm_coe_le_norm _
  · rw [ContinuousMap.norm_le _ (norm_nonneg _)]
    intro y
    rw [← h]
    exact (signFun F * f).norm_coe_le_norm _

/-- Multiplication by j at every derivative order. -/
def twist (f : Jet (both F) m) : Jet (both F) m :=
  VerticalJet.mk (both F) m (fun i => signFun F * coord (both F) m i f)
    (by
      intro i x hx
      rw [rep_mul, rep_mul, Pi.mul_apply]
      refine ((VerticalJet.deriv (both F) m (both_local F) f i x hx).const_mul
        (rep (signFun F) x)).congr_of_eventuallyEq_of_mem ?_ hx
      filter_upwards [self_mem_nhdsWithin, (sign_local F hx).filter_mono nhdsWithin_le_nhds]
        with y hy he
      simp only [Pi.mul_apply, rep_of_mem _ hx, rep_of_mem _ hy]
      exact congrArg (fun z : ℝ => (z : ℂ) * coord (both F) m i.castSucc f ⟨y,hy⟩) he)

theorem norm_twist (f : Jet (both F) m) : ‖twist F m f‖ = ‖f‖ := by
  rw [norm_eq_sum, norm_eq_sum _ _ f]
  simp only [twist, coord_mk, sign_isometry]

theorem twist_apply (f : Jet (both F) m) {y : ℝ} (hy : y ∈ both F) :
    toFun F m (twist F m f) y = (Real.sign y : ℂ) * toFun F m f y := by
  rw [toFun, toFun, rep_of_mem _ hy, rep_of_mem _ hy]
  rfl

/-- This is exactly the swap X ↦ X^flat used in §4. -/
theorem twist_energy (f : Jet (both F) m) :
    iota F m (twist F m f) = (Indefinite.flat (H F)).op (iota F m f) := by
  have he : ∀ᵐ y ∂Weighted.μ F,
      (iota F m (twist F m f)).fst y = (iota F m f).snd y ∧
      (iota F m (twist F m f)).snd y = (iota F m f).fst y := by
    filter_upwards [iota_coordinates F m f, iota_coordinates F m (twist F m f),
      Weighted.ae_pos F, Weighted.ae_plus F] with y hu hv hy h
    have hy₁ : y ∈ both F := Or.inl h
    have hy₂ : -y ∈ both F := Or.inr (by simpa using h)
    rw [hu.1, hu.2, hv.1, hv.2, twist_apply F m f hy₁, twist_apply F m f hy₂,
      Real.sign_of_pos hy.1, Real.sign_of_neg (neg_lt_zero.mpr hy.1)]
    simp [sub_eq_add_neg]
  apply (WeightedConjugacy.coords F).injective
  exact Prod.ext (Lp.ext (he.mono fun _ h => h.1)) (Lp.ext (he.mono fun _ h => h.2))

theorem flat_norm (v : Pair F) : ‖(Indefinite.flat (H F)).op v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
    WithLp.prod_norm_sq_eq_of_L2]
  exact add_comm _ _

/-- Both selected initial directions are arbitrary scalar multiples of the
swapped homogeneous solution. No lower bound on the scalar is needed. -/
theorem scaled_flat (f : Jet (both F) m) (Y : Pair F) (hy : iota F m f = Y)
    (c : ℂ) {L : ℝ} (hf : ‖f‖ ≤ L * ‖Y‖) :
    ∃ g, iota F m g = c • (Indefinite.flat (H F)).op Y ∧
      ‖g‖ ≤ L * ‖c • (Indefinite.flat (H F)).op Y‖ := by
  refine ⟨c • twist F m f, by rw [map_smul, twist_energy, hy], ?_⟩
  rw [norm_smul, norm_twist, norm_smul, flat_norm, mul_left_comm L]
  exact mul_le_mul_of_nonneg_left hf (norm_nonneg _)

end Sign

section Projection
open GraphBounds (size)
variable {F : Front} {m n : ℕ}

theorem lower_size (hn : n ≤ m) (u : Jet (both F) m) {i : ℕ} (hi : i ≤ n) :
    size i (lower F hn u) = size i u := by
  apply Finset.sum_congr rfl
  intro j hj
  rw [lower_component F hn u j ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hi)]

theorem lower_norm (hn : n ≤ m) (u : Jet (both F) m) :
    ‖lower F hn u‖ = size n u := by
  rw [← GraphBounds.size_eq_norm, lower_size hn u le_rfl]

theorem lower_weight (hn : n ≤ m) (u : Jet (both F) m) :
    GraphBounds.weightedNorm (phi F) (lower F hn u) =
      GraphBounds.weightedNorm (phi F) u := by
  simp only [GraphBounds.weightedNorm, lower_zero]

theorem size_le (hn : n ≤ m) (u : Jet (both F) m) : size n u ≤ ‖u‖ := by
  rw [← GraphBounds.size_eq_norm]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hn))
    (fun _ _ _ => norm_nonneg _)

end Projection

section Backward
open GraphBounds (size)
variable {F : Front} {m n : ℕ} {α a b : ℝ} {hα : 0 < α} {h1 : α < 1}
    {κ B : ℝ → ℝ} {f : ℝ → Jet (both F) m} {x : Jet (both F) m}
    (hf : Solution F m hα h1 κ B (fun _ => 0) a b b x f)
    (hk : ∀ t ∈ Icc a b, 0 < κ t) (hc : ContinuousOn κ (Icc a b))
    (hB : ∀ t ∈ Icc a b, 0 ≤ B t) (hBc : ContinuousOn B (Icc a b))

def costSum (F : Front) (n : ℕ) (hα : 0 < α) (h1 : α < 1) :=
  ∑ i ∈ Finset.range n, cost F n hα h1 (i+1)

def rhs (n : ℕ) (hα : 0 < α) (h1 : α < 1) (κ B : ℝ → ℝ)
    (f : ℝ → Jet (both F) m) (t : ℝ) :=
  FrozenKernel.g α * Real.sqrt 2 * κ t ^ α * GraphBounds.weightedNorm (phi F) (f t) +
    costSum F n hα h1 * (κ t * (1+B t) * size (n-1) (f t))

include hf hk hc hB hBc in
theorem backward_raw (hn : n ≤ m) {s : ℝ} (hs : s ∈ Icc a b) :
    size n (f s) ≤ size n (f b) + ∫ t in s..b, rhs n hα h1 κ B f t := by
  have he := hf.lower_order hn
  have hN : IntervalIntegrable (fun _ => lower F hn 0) volume a b := intervalIntegrable_const
  have h := he.all_orders hk hc hB hBc hN hs (right_mem_Icc.mpr (hs.1.trans hs.2)) hs.2
  simp only [map_zero, norm_zero, mul_zero, add_zero, lower_weight,
    lower_size hn _ (Nat.sub_le n 1), lower_norm] at h
  exact (sub_le_iff_le_add'.mp (abs_sub_le_iff.mp h).2)

include hk hc hBc in
theorem continuous_rhs (n : ℕ) (hfc : ContinuousOn f (Icc a b)) :
    ContinuousOn (rhs n hα h1 κ B f) (Icc a b) :=
  ((continuousOn_const.mul (hc.rpow_const fun t ht => Or.inl (hk t ht).ne')).mul
    (GraphBounds.weighted_continuousOn (phi_mem F) hfc)).add
      (continuousOn_const.mul ((hc.mul (continuousOn_const.add hBc)).mul
        (GraphBounds.continuous_size _ hfc)))

theorem continuous_cost (n : ℕ) {Y : ℝ → Pair F} (hY : ContinuousOn Y (Icc a b))
    (hfc : ContinuousOn f (Icc a b)) :
    ContinuousOn (Graph.backwardCost (fun t => ‖Y t‖) (fun i t => size i (f t)) n) (Icc a b) := by
  cases n with
  | zero => exact hY.norm
  | succ n => exact hY.norm.add (GraphBounds.continuous_size _ hfc)

theorem rhs_le (Y : ℝ → Pair F) {R t : ℝ}
    (hy : iota F m (f t) = Y t)
    (hlo : FrozenKernel.g α * Real.sqrt 2 * κ t ^ α * Real.sqrt 2 ≤ R)
    (hhi : costSum F n hα h1 * (κ t * (1+B t)) ≤ R) :
    rhs n hα h1 κ B f t ≤
      R * Graph.backwardCost (fun t => ‖Y t‖) (fun i t => size i (f t)) n t := by
  rw [rhs, iota_norm, hy, ← mul_assoc _ (Real.sqrt 2) ‖Y t‖]
  have hl := mul_le_mul_of_nonneg_right hlo (norm_nonneg (Y t))
  cases n with
  | zero =>
    simpa only [costSum, Finset.range_zero, Finset.sum_empty, zero_mul, add_zero,
      Graph.backwardCost] using hl
  | succ n =>
    simp only [Graph.backwardCost, Nat.add_sub_cancel]
    rw [mul_add R, ← mul_assoc (costSum F _ hα h1)]
    exact add_le_add hl (mul_le_mul_of_nonneg_right hhi (GraphBounds.size_nonneg n (f t)))


variable {Y : ℝ → Pair F} {R : ℝ}

include hk hc hB hBc in
/-- Derive the backward estimate for the concrete energy path from the
terminal graph bound and forward propagation of the energy norm. -/
theorem backward_graph (hab : a ≤ b)
    (hY : GraphExistence.Solves (fun t => generator F hα h1 (κ t) (B t))
      (fun _ => 0) a b b (Y b) Y)
    (hterm : ∃ x : Jet (both F) m, iota F m x = Y b ∧ ‖x‖ ≤ R * ‖Y b‖)
    (hprop : ∀ s ∈ Icc a b, ∀ t ∈ Icc s b, ‖Y t‖ ≤ R * ‖Y s‖)
    (hR : 3 ≤ R) (hT : b-a ≤ R)
    (hlo : ∀ t ∈ Icc a b, FrozenKernel.g α * Real.sqrt 2 * κ t ^ α * Real.sqrt 2 ≤ R)
    (hhi : ∀ n ≤ m, ∀ t ∈ Icc a b, costSum F n hα h1 * (κ t * (1+B t)) ≤ R) :
    ∀ s ∈ Icc a b, ∃ u : Jet (both F) m, iota F m u = Y s ∧
      ‖u‖ ≤ R ^ (4*(m+1)) * ‖Y s‖ := by
  obtain ⟨z,hz,hz'⟩ := hterm
  have hy : GraphExistence.Solves (fun t => generator F hα h1 (κ t) (B t))
      (source F m κ (fun _ => 0)) a b b (iota F m z) Y := by
    have hs : source F m κ (fun _ => 0) = (fun _ => 0) := by
      funext t
      rw [source, map_zero, smul_zero]
    rw [hs, hz]
    exact hY
  obtain ⟨f,hf,hfc,he⟩ := graph_of_energy hk hc hB hBc intervalIntegrable_const
    (right_mem_Icc.mpr hab) hy
  have hYc : ContinuousOn Y (Icc a b) := hY.1.continuousOn.mono Icc_subset_uIcc
  have hI (i : ℕ) (s : ℝ) (hs : s ∈ Icc a b) :
      IntervalIntegrable (fun t => R * Graph.backwardCost (fun u => ‖Y u‖)
        (fun j u => size j (f u)) i t) volume s b :=
    ((continuousOn_const.mul (continuous_cost i hYc hfc)).mono
      (uIcc_subset_Icc hs (right_mem_Icc.mpr hab))).intervalIntegrable
  intro s hs
  refine ⟨f s,(he s hs).1,?_⟩
  rw [← GraphBounds.size_eq_norm]
  refine Graph.backward_iteration m (U := fun t => ‖Y t‖) (F := fun i t => size i (f t))
    hR hT (fun _ _ => norm_nonneg _) hprop ?_ (fun i _ => hI i) ?_ s hs
  · intro i hi
    rw [hf.2.1]
    exact (size_le hi _).trans hz'
  · intro i hi t ht
    refine (backward_raw hf hk hc hB hBc hi ht).trans (add_le_add le_rfl ?_)
    apply intervalIntegral.integral_mono_on ht.2
      ((continuous_rhs (hα := hα) (h1 := h1) hk hc hBc i hfc).mono
        (uIcc_subset_Icc ht (right_mem_Icc.mpr hab))).intervalIntegrable (hI i t ht)
    intro u hu
    have hu' : u ∈ Icc a b := ⟨ht.1.trans hu.1, hu.2⟩
    exact rhs_le Y (he u hu').1 (hlo u hu') (hhi i hi u hu')

/-- The scale used by the backward iteration only has to dominate the
fixed profile constants once, for finitely many orders. -/
def threshold (F : Front) (m : ℕ) (hα : 0 < α) (h1 : α < 1) : ℝ :=
  3 + |FrozenKernel.g α * Real.sqrt 2 * Real.sqrt 2| +
    ∑ i ∈ Finset.range (m+1), |costSum F i hα h1|

theorem threshold_bounds (hR : threshold F m hα h1 ≤ R) :
    3 ≤ R ∧ FrozenKernel.g α * Real.sqrt 2 * Real.sqrt 2 ≤ R ∧
      ∀ n ≤ m, costSum F n hα h1 ≤ R := by
  have hsum : 0 ≤ ∑ i ∈ Finset.range (m+1), |costSum F i hα h1| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  unfold threshold at hR
  refine ⟨by linarith [abs_nonneg (FrozenKernel.g α * Real.sqrt 2 * Real.sqrt 2)],
    by linarith [le_abs_self (FrozenKernel.g α * Real.sqrt 2 * Real.sqrt 2)], ?_⟩
  intro i hi
  refine (le_abs_self _).trans ((Finset.single_le_sum
    (f := fun i => |costSum F i hα h1|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans ?_)
  linarith [abs_nonneg (FrozenKernel.g α * Real.sqrt 2 * Real.sqrt 2)]

include hk hc hB hBc in
/-- Lemma 4.7(ii) for an arbitrary scalar multiple of the swapped initial
vector. R is any common polynomial majorant for the energy propagation,
the terminal graph norm, the coefficients and the interval length. -/
theorem initial_direction (hab : a ≤ b)
    (hY : GraphExistence.Solves (fun t => generator F hα h1 (κ t) (B t))
      (fun _ => 0) a b b (Y b) Y)
    (hterm : ∃ x : Jet (both F) m, iota F m x = Y b ∧ ‖x‖ ≤ R * ‖Y b‖)
    (hprop : ∀ s ∈ Icc a b, ∀ t ∈ Icc s b, ‖Y t‖ ≤ R * ‖Y s‖)
    (hR : threshold F m hα h1 ≤ R) (hT : b-a ≤ R)
    (hk' : ∀ t ∈ Icc a b, κ t ≤ R) (hB' : ∀ t ∈ Icc a b, 1+B t ≤ R)
    (c : ℂ) :
    ∃ g : Jet (both F) m, iota F m g = c • (Indefinite.flat (H F)).op (Y a) ∧
      ‖g‖ ≤ R ^ (12*(m+1)) * ‖c • (Indefinite.flat (H F)).op (Y a)‖ := by
  obtain ⟨h₃,hg,hs⟩ := threshold_bounds hR
  have h₁ : 1 ≤ R := by linarith
  have h₀ : 0 ≤ R := by linarith
  have hr : R ≤ R^3 := le_self_pow₀ h₁ (by norm_num)
  have hlo (t : ℝ) (ht : t ∈ Icc a b) :
      FrozenKernel.g α * Real.sqrt 2 * κ t ^ α * Real.sqrt 2 ≤ R^3 := by
    rw [mul_right_comm]
    have he := (Real.rpow_le_rpow (hk t ht).le (hk' t ht) hα.le).trans
      (Real.rpow_le_self_of_one_le h₁ h1.le)
    exact (mul_le_mul hg he (Real.rpow_nonneg (hk t ht).le _) h₀).trans
      (by rw [← sq]; exact pow_le_pow_right₀ h₁ (by norm_num))
  have hhi (i : ℕ) (hi : i ≤ m) (t : ℝ) (ht : t ∈ Icc a b) :
      costSum F i hα h1 * (κ t * (1+B t)) ≤ R^3 := by
    have hb' : 0 ≤ 1 + B t := add_nonneg zero_le_one (hB t ht)
    rw [show R^3 = R * (R*R) by ring]
    exact mul_le_mul (hs i hi) (mul_le_mul (hk' t ht) (hB' t ht) hb' h₀)
      (mul_nonneg (hk t ht).le hb') h₀
  obtain ⟨f,hf,hf'⟩ := backward_graph hk hc hB hBc hab hY
    (R := R^3) (m := m) (by
      obtain ⟨x,hx,hx'⟩ := hterm
      exact ⟨x,hx,hx'.trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))⟩)
    (fun s hs t ht => (hprop s hs t ht).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _)))
    (h₃.trans hr) (hT.trans hr) hlo hhi a (left_mem_Icc.mpr hab)
  rw [← pow_mul, show 3*(4*(m+1)) = 12*(m+1) by ring] at hf'
  exact scaled_flat F m f (Y a) hf c hf'


include hk hc hB hBc in
/-- The polynomial conclusion for X(s₀) or ℓ(s₀). In the zero case the
selection rule need not produce a scalar or a nonzero vector. -/
theorem polynomial_initial {Q : ℝ} {d : ℕ} (hab : a ≤ b)
    (hY : GraphExistence.Solves (fun t => generator F hα h1 (κ t) (B t))
      (fun _ => 0) a b b (Y b) Y)
    (hterm : ∃ x : Jet (both F) m, iota F m x = Y b ∧ ‖x‖ ≤ Q^d * ‖Y b‖)
    (hprop : ∀ s ∈ Icc a b, ∀ t ∈ Icc s b, ‖Y t‖ ≤ Q^d * ‖Y s‖)
    (hR : threshold F m hα h1 ≤ Q^d) (hT : b-a ≤ Q^d)
    (hk' : ∀ t ∈ Icc a b, κ t ≤ Q^d) (hB' : ∀ t ∈ Icc a b, 1+B t ≤ Q^d)
    (X : Pair F) (hX : X ≠ 0 → ∃ c : ℂ, X = c • (Indefinite.flat (H F)).op (Y a)) :
    ∃ g : Jet (both F) m, iota F m g = X ∧ ‖g‖ ≤ Q^(d * (12*(m+1))) * ‖X‖ := by
  by_cases hx : X = 0
  · exact ⟨0, by simp [hx], by simp [hx]⟩
  obtain ⟨c,hc'⟩ := hX hx
  rw [hc', pow_mul]
  exact initial_direction hk hc hB hBc hab hY hterm hprop hR hT hk' hB' c

end Backward

section Hyperplane

open scoped NNReal
open WeightedBlock (Regime physical)

variable (F : Front) {α : ℝ} (hα : 0 < α) (h1 : α < 1)

/-- The actual diagonal energy operator diag(D,K) on the two-component
space, with scalar field restricted to ℝ for differentiation in time. -/
def diagonal (k B : ℝ) : Pair F →L[ℝ] Pair F :=
  Indefinite.block
    ((FrozenParam.family F hα h1 1 (k,B)).restrictScalars ℝ)
    ((FrozenParam.family F hα h1 (-1) (k,B)).restrictScalars ℝ)

theorem diagonal_eq (r : Regime) :
    diagonal F r.hα r.h1 r.κ r.B =
      Indefinite.block ((WeightedBlock.D F (physical r)).restrictScalars ℝ)
        ((WeightedBlock.K F (physical r)).restrictScalars ℝ) := by
  rw [diagonal, FrozenParam.family_physical F r 1, FrozenParam.family_physical F r (-1)]
  rfl

theorem diagonal_symmetric {k B : ℝ} (hk : 0 < k) (hB : 0 ≤ B) :
    Indefinite.Symmetric (diagonal F hα h1 k B) := by
  let r : Regime := ⟨α,k,B,hα,h1,hk,hB⟩
  rw [diagonal_eq F r]
  exact Indefinite.symmetric_block (WeightedBlock.D_symm F (physical r))
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (WeightedBlock.K_sa F (physical r)))

theorem diagonal_velocity {k B : ℝ} (hk : 0 < k) (hB : 0 ≤ B) (v : Pair F) :
    Indefinite.velocity (Indefinite.flat (H F)) k (diagonal F hα h1 k B) v =
      generator F hα h1 k B v := by
  let r : Regime := ⟨α,k,B,hα,h1,hk,hB⟩
  rw [diagonal_eq F r, generator_apply F hα h1 hk hB]
  rfl

variable {F hα h1} {a b N Q : ℝ} {κ B : ℝ → ℝ} {Y : ℝ → Pair F}
    (hk : ∀ t ∈ Icc a b, 0 < κ t) (hc : ContinuousOn κ (Icc a b))
    (hB : ∀ t ∈ Icc a b, 0 ≤ B t) (hBc : ContinuousOn B (Icc a b))
    (hA : ∀ t ∈ Icc a b, ∀ v, ‖generator F hα h1 (κ t) (B t) v‖ ≤ N * ‖v‖)
    (hY : Indefinite.Solves (Indefinite.flat (H F)) κ
      (fun t => diagonal F hα h1 (κ t) (B t)) Y a b)

include hk hB hA in
theorem velocity_bound :
    ∀ t ∈ Icc a b, ∀ v, ‖Indefinite.velocity (Indefinite.flat (H F))
      (κ t) (diagonal F hα h1 (κ t) (B t)) v‖ ≤ N * ‖v‖ := by
  intro t ht v
  rw [diagonal_velocity F hα h1 (hk t ht) (hB t ht)]
  exact hA t ht v

include hk hB hA hY in
theorem energy_strong (hab : a < b) (hN : 0 ≤ N) :
    GraphExistence.Solves (fun t => generator F hα h1 (κ t) (B t)) (fun _ => 0)
      a b b (Y b) Y := by
  obtain ⟨_,hs⟩ := Indefinite.solution_lipschitz _ hab hY hN (velocity_bound hk hB hA)
  rw [← uIcc_of_le hab.le] at hs
  refine ⟨hs.absolutelyContinuousOnInterval, rfl, ?_⟩
  apply (ae_restrict_iff' measurableSet_Icc).mp
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ht' := Ioo_subset_Icc_self ht
  rw [add_zero, ← diagonal_velocity F hα h1 (hk t ht') (hB t ht')]
  exact (hY t ht').hasDerivAt (Icc_mem_nhds ht.1 ht.2)

include hk hc hB hBc hA hY in
/-- The hypotheses on the terminal energy hyperplane and the dissipation
are those used in Lemma 4.2(a). The growth input to the backward iteration
is now a consequence, including on each shorter time interval. -/
theorem from_hyperplane {m d : ℕ} {K : ℝ≥0} (hab : a < b)
    (hQ : 2 ≤ Q) (hN : 1 ≤ N) (hN' : N * Q^3 ≤ Q^d)
    (hLip : LipschitzOnWith K (fun t => diagonal F hα h1 (κ t) (B t)) (Icc a b))
    (hL : ∀ t ∈ Icc a b, ‖diagonal F hα h1 (κ t) (B t)‖ ≤ N)
    (hd : Indefinite.Decreasing (fun t => diagonal F hα h1 (κ t) (B t)) a b (1/(2*Q^3)))
    (hnull : Indefinite.bracket (Indefinite.flat (H F)) (Y b) (Y b) = 0)
    (hpos : ∀ v, Indefinite.bracket (Indefinite.flat (H F)) (Y b) v = 0 →
      0 ≤ Indefinite.energy (diagonal F hα h1 (κ b) (B b)) v)
    (hterm : ∃ x : Jet (both F) m, iota F m x = Y b ∧ ‖x‖ ≤ Q^d * ‖Y b‖)
    (hR : threshold F m hα h1 ≤ Q^d) (hT : b-a ≤ Q^d)
    (hk' : ∀ t ∈ Icc a b, κ t ≤ Q^d) (hB' : ∀ t ∈ Icc a b, 1+B t ≤ Q^d)
    (X : Pair F) (hX : X ≠ 0 → ∃ c : ℂ, X = c • (Indefinite.flat (H F)).op (Y a)) :
    ∃ g : Jet (both F) m, iota F m g = X ∧ ‖g‖ ≤ Q^(d * (12*(m+1))) * ‖X‖ := by
  have hsym : ∀ t ∈ Icc a b, Indefinite.Symmetric (diagonal F hα h1 (κ t) (B t)) :=
    fun t ht => diagonal_symmetric F hα h1 (hk t ht) (hB t ht)
  have ho := (Indefinite.bracket_constant _ hsym hY hY b
    (right_mem_Icc.mpr hab.le)).symm.trans hnull
  have hp := (Indefinite.homogeneous_bound _ hab.le hQ hN hLip hsym hL
    (velocity_bound hk hB hA) hd hY hY hpos ho).2
  refine polynomial_initial hk hc hB hBc hab.le
    (energy_strong hk hB hA hY hab (zero_le_one.trans hN))
    hterm ?_ hR hT hk' hB' X hX
  intro s hs t ht
  exact (hp s hs t ⟨hs.1.trans ht.1, ht.2⟩ ht.1).trans
    (mul_le_mul_of_nonneg_right hN' (norm_nonneg _))

end Hyperplane
end Gsqg.GraphInitial

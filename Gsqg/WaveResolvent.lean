module

public import Gsqg.TruncatedDrift
public import Gsqg.GraphInitial

@[expose] public section

/-!
# Resolvent regularity for the wave recursion (nl:res)

The radial frequency x is positive. The real spectral parameter z may
have either sign. In particular the equation for a negative horizontal
mode becomes the positive-frequency equation with z replaced by −z.
The estimates use the sum norm on vertical jets on the two closed faces.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff
open Gsqg.GraphFront Gsqg.GraphExistence Gsqg.GraphBounds Gsqg.VerticalJet
open Gsqg.Weighted (Front both)
open Gsqg.Compactness (rep rep_of_mem)
open Gsqg.TruncatedDrift (cU cU_pos U)

namespace Gsqg.WaveResolvent

variable (F : Front) {α : ℝ} (ha : 0 < α) (h1 : α < 1)
variable {x z : ℝ} {m n : ℕ}

abbrev Space (m : ℕ) := Jet (both F) m

/-- The actual frozen operator z − L at positive frequency x and B=0. -/
def shift (m : ℕ) (x z : ℝ) : Space F m →L[ℝ] Space F m :=
  z • ContinuousLinearMap.id ℝ (Space F m) - graphOperator F ha h1 m x 0

theorem shift_apply (m : ℕ) (x z : ℝ) (u : Space F m) :
    shift F ha h1 m x z u = (z : ℂ) • u - graphOperator F ha h1 m x 0 u := by
  simp [shift, Complex.coe_smul]

theorem lower_shift (h : n ≤ m) (u : Space F m) :
    lower F h (shift F ha h1 m x z u) = shift F ha h1 n x z (lower F h u) := by
  rw [shift_apply, shift_apply, map_sub, map_smul, lower_operator]

theorem lower_inj (h : n ≤ m) : Function.Injective (lower F h) := by
  intro a b e
  apply coord_zero_injective _ _ (both_local F) (unique_diff F)
  exact congrArg (coord (both F) n 0) e

include ha h1 in
theorem drift_eq (he : F.ε ≤ 1/10) (y : ℝ) :
    U α F.ε (Weighted.p F) y = ∫ v, FrozenKernel.G α 0 v * Weighted.p F (y-v) := by
  rw [TruncatedDrift.U_frozen ha h1 (KernelProfile.Signed.front F he),
    ← integral_sub_left_eq_self _ volume y]
  simp only [sub_sub_self]
  rw [← KernelProfile.both_eq F]
  simp_rw [mul_comm (Weighted.p F _) _]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro v hv
  simp [Weighted.p, phi_out F hv]

include ha h1 in
/-- Complex form of the one derivative gain. The source, rather than an
arbitrary representative of the solution, has compact support and is smooth
across the endpoints. -/
theorem complex_gain (hx : 0 < x) {f : ℝ → ℂ} (hf : ContDiff ℝ n f)
    (hs : HasCompactSupport f) :
    ContDiff ℝ (n+1 : ℕ) (fun y => ∫ v, (FrozenKernel.G α x (y-v) : ℂ) * f v) := by
  have hr := FrontGain.gain ha h1 hx.le (Complex.reCLM.contDiff.comp hf)
    (hs.comp_left (g := Complex.reCLM) (map_zero _))
  have hi := FrontGain.gain ha h1 hx.le (Complex.imCLM.contDiff.comp hf)
    (hs.comp_left (g := Complex.imCLM) (map_zero _))
  have hh := (Complex.ofRealCLM.contDiff.comp hr).add
    ((Complex.ofRealCLM.contDiff.comp hi).mul (contDiff_const (c := Complex.I)))
  convert hh using 1
  funext y
  have hI : Integrable (fun v => (FrozenKernel.G α x (y-v) : ℂ) * f v) :=
    ((Complex.continuous_ofReal.comp ((FrozenKernel.G_continuous ha h1 hx.le).comp
      (continuous_const.sub continuous_id))).mul hf.continuous).integrable_of_hasCompactSupport
        hs.mul_left
  apply Complex.ext
  · simpa [RCLike.re_eq_complex_re, Complex.mul_re] using (integral_re hI).symm
  · simpa [RCLike.im_eq_complex_im, Complex.mul_im] using (integral_im hI).symm

def source (u : Space F m) : ℝ → ℂ :=
  rep (coord (both F) m 0 (prodCLM (both F) m (profile F m) u))

theorem source_eq (u : Space F m) :
    source F u = signed F * rep (coord (both F) m 0 u) := by
  rw [source, coord_zero_prod, rep_mul, profile_eq]

def smoothTerm (x : ℝ) (u : Space F m) (y : ℝ) :=
  ∫ v, (FrozenKernel.G α x (y-v) : ℂ) * source F u v

include ha h1 in
theorem term_gain (hx : 0 < x) (u : Space F m) :
    ContDiff ℝ (m+1 : ℕ) (smoothTerm F (α := α) x u) :=
  complex_gain ha h1 hx (flat_contDiff (both_local F) (flat_prod (profile_flat F m) u))
    (rep_hasCompactSupport _)

theorem term_eq (hx : 0 < x) (u : Space F m) (y : both F) :
    smoothTerm F (α := α) x u y =
    ∫ v in both F, extend ((kernel ha h1 x).restrict Window) (y-v) *
      (signed F v * rep (coord (both F) m 0 u) v) := by
  rw [smoothTerm, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := both F)
    (f := fun v => (FrozenKernel.G α x (y-v) : ℂ) * source F u v)
    (by intro v hv; rw [source, rep_out _ hv, mul_zero])]
  refine setIntegral_congr_fun (both_compact F).measurableSet ?_
  intro v hv
  dsimp only
  rw [extend_diff (both_small F) _ y.property hv, kernel_apply ha h1 hx.le,
    source_eq, Pi.mul_apply]

def divisor (α x z y : ℝ) :=
  (z : ℂ) + Complex.I * (x : ℂ) * (U α F.ε (Weighted.p F) y : ℂ)

/-- Pointwise undivided form of (nl:ellip). -/
theorem shift_zero (he : F.ε ≤ 1/10) (hx : 0 < x) (u : Space F m) (y : both F) :
    coord (both F) m 0 (shift F ha h1 m x z u) y =
      divisor F α x z y * coord (both F) m 0 u y -
        Complex.I * x * smoothTerm F (α := α) x u y := by
  rw [shift_apply, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, graphOperator_zero,
    term_eq F ha h1 hx, divisor, drift_eq F ha h1 he, zero_mul, add_zero]
  ring


/-- The front avoids the imaginary axis, with a constant independent of
z and of the number of derivatives. -/
def Separated (F : Front) (α x z : ℝ) :=
  ∀ y : both F, x * cU α ≤ ‖divisor F α x z y‖

theorem lift_one (he : F.ε ≤ 1/10) (hx : 0 < x) (hd : Separated F α x z)
    (u : Space F m) (f : Space F (m+1))
    (hu : shift F ha h1 m x z u = lower F (Nat.le_succ m) f) :
    ∃ v : Space F (m+1), lower F (Nat.le_succ m) v = u ∧
      shift F ha h1 (m+1) x z v = f := by
  have hD : ∀ y ∈ both F, divisor F α x z y ≠ 0 := by
    intro y hy
    exact norm_pos_iff.mp ((mul_pos hx (cU_pos ha h1)).trans_le (hd ⟨y,hy⟩))
  let a := rep (coord (both F) (m+1) 0 f)
  let b := smoothTerm F (α := α) x u
  have hA : ContDiffOn ℝ (m+1 : ℕ) a (both F) :=
    contDiffOn_rep _ _ (both_local F) (unique_diff F) f
  have hB : ContDiff ℝ (m+1 : ℕ) b := term_gain F ha h1 hx u
  have hD' : ContDiff ℝ (m+1 : ℕ) (divisor F α x z) :=
    contDiff_const.add (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      ((TruncatedDrift.U_smooth ha h1 (KernelProfile.Signed.front F he)).of_le (by simp))))
  have hg : ContDiffOn ℝ (m+1 : ℕ) (fun y => (a y + Complex.I * x * b y) *
      (divisor F α x z y)⁻¹) (both F) :=
    (hA.add (contDiffOn_const.mul hB.contDiffOn)).mul (hD'.contDiffOn.inv hD)
  obtain ⟨v,hv,_⟩ := (contDiffOn_iff_unique_jet _ _ (both_local F) (unique_diff F) _).mp hg
  have hl : lower F (Nat.le_succ m) v = u := by
    apply coord_zero_injective _ _ (both_local F) (unique_diff F)
    apply ContinuousMap.ext
    intro y
    have h := congrArg (fun w => coord (both F) m 0 w y) hu
    rw [shift_zero F ha h1 he hx, lower_zero] at h
    rw [lower_zero, hv]
    unfold a b
    rw [rep_of_mem _ y.property]
    change (coord (both F) (m+1) 0 f y + _)*_ = _
    rw [← h, sub_add_cancel, mul_comm (divisor _ _ _ _ _), mul_inv_cancel_right₀ (hD y y.property)]
  refine ⟨v, hl, lower_inj F (Nat.le_succ m) ?_⟩
  rw [lower_shift, hl, hu]

/-- Bijectivity on continuous functions lifts without any additional
spectral assumption or one-sided trace convention. -/
theorem bijective (he : F.ε ≤ 1/10) (hx : 0 < x) (hd : Separated F α x z)
    (h : Function.Bijective (shift F ha h1 0 x z)) (m : ℕ) :
    Function.Bijective (shift F ha h1 m x z) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    constructor
    · intro u v e
      apply lower_inj F (Nat.le_succ m)
      apply ih.1
      rw [← lower_shift, ← lower_shift, e]
    · intro f
      obtain ⟨u,hu⟩ := ih.2 (lower F (Nat.le_succ m) f)
      obtain ⟨v,_,hv⟩ := lift_one F ha h1 he hx hd u f hu
      exact ⟨v,hv⟩


section Estimate

/-- Freeze the costs from the evolution estimates at B=0. -/
def loss (m : ℕ) := |cost F (m+1) ha h1 (m+1)|

theorem loss_nonneg (m : ℕ) : 0 ≤ loss F ha h1 m := abs_nonneg _

theorem lower_terms (hx : 0 < x) (u : Space F (m+1)) (y : both F) :
    ‖residual x (kernel ha h1 x) (profile F (m+1)) (field F (m+1) ha h1 0)
      u (m+1) y‖ ≤ loss F ha h1 m * (x * size m u) := by
  let H := control F (m+1) ha h1 (a := 0) (b := 0) (κ := fun _ => x)
    (B := fun _ => 0) (fun _ _ => hx) continuousOn_const (fun _ _ => le_rfl) continuousOn_const
  have h := H.bound_succ (profile_flat F (m+1)) (both_local F) (fun _ => u)
    (lt_add_one m) (t := 0) ⟨le_rfl,le_rfl⟩ y
  refine h.trans ?_
  change cost F (m+1) ha h1 (m+1) * (x * (1+0) * size m u) ≤ _
  rw [add_zero, mul_one]
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hx.le (size_nonneg _ _))

theorem diagonal (he : F.ε ≤ 1/10) (u : Space F m) (hi : n ≤ m) (y : both F) :
    divisor F α x z y * component (both F) m n u y =
      component (both F) m n (shift F ha h1 m x z u) y +
      residual x (kernel ha h1 x) (profile F m) (field F m ha h1 0) u n y := by
  rw [GraphBounds.residual, GraphBounds.convolution_eq (both_small F), component_eq _ _ hi, shift_apply,
    map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, graphOperator,
    generator_apply, map_smul, map_sub, smul_apply, sub_apply, smul_eq_mul, coord_convolveJetCLM,
    field_eq, divisor, drift_eq F ha h1 he, zero_mul, add_zero]
  ring

/-- The gain estimate (nl:gain) with the same leading coefficient in
every positive order. No resolvent bound is used here. -/
theorem gain (he : F.ε ≤ 1/10) (hx : 0 < x) (hd : Separated F α x z)
    {u f : Space F (m+1)} (h : shift F ha h1 (m+1) x z u = (Complex.I * x) • f) :
    ‖component (both F) (m+1) (m+1) u‖ ≤
      (cU α)⁻¹ * ‖component (both F) (m+1) (m+1) f‖ +
      (cU α)⁻¹ * loss F ha h1 m * size m u := by
  have hc := cU_pos ha h1
  have hl := loss_nonneg F ha h1 m
  have hs := size_nonneg m u
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro y
  have h' := diagonal F ha h1 (x := x) (z := z) he u (le_refl _) y
  rw [h, map_smul, smul_apply, smul_eq_mul] at h'
  let D := component (both F) (m+1) (m+1)
  apply le_of_mul_le_mul_left _ (mul_pos hx hc)
  calc
    _ ≤ ‖divisor F α x z y‖ * ‖D u y‖ :=
      mul_le_mul_of_nonneg_right (hd y) (norm_nonneg _)
    _ = ‖divisor F α x z y * D u y‖ := (norm_mul _ _).symm
    _ ≤ ‖Complex.I * x * D f y‖ + loss F ha h1 m * (x * size m u) := by
      unfold D
      rw [h']
      exact (norm_add_le _ _).trans (add_le_add le_rfl (lower_terms F ha h1 hx u y))
    _ ≤ x * ‖D f‖ + loss F ha h1 m * (x * size m u) := by
      rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx,
        one_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left ((D f).norm_coe_le_norm y) hx.le) le_rfl
    _ = _ := by
      unfold D
      field_simp

/-- Cost for absorbing all lower derivatives into the zeroth order
term of u and the full norm of the right-hand side. -/
def costAll : ℕ → ℝ
  | 0 => 1
  | n+1 => (1 + (cU α)⁻¹ * loss F ha h1 n) * costAll n + (cU α)⁻¹

theorem costAll_pos (m : ℕ) : 0 < costAll F ha h1 m := by
  induction m with
  | zero => rw [costAll]; exact one_pos
  | succ n ih =>
    have hc := cU_pos ha h1
    have hl := loss_nonneg F ha h1 n
    rw [costAll]
    positivity

theorem split_norm (u : Space F (m+1)) :
    ‖u‖ = size m u + ‖component (both F) (m+1) (m+1) u‖ := by
  rw [← size_eq_norm, size, Finset.sum_range_succ]
  rfl

theorem estimate (he : F.ε ≤ 1/10) (hx : 0 < x) (hd : Separated F α x z)
    {u f : Space F m} (h : shift F ha h1 m x z u = (Complex.I * x) • f) :
    ‖u‖ ≤ costAll F ha h1 m * (‖coord (both F) m 0 u‖ + ‖f‖) := by
  have hc := cU_pos ha h1
  induction m with
  | zero =>
    rw [costAll, one_mul, ← size_zero, size_eq_norm]
    exact le_add_of_nonneg_right (norm_nonneg _)
  | succ m ih =>
    have hp := costAll_pos F ha h1 m
    have hl := loss_nonneg F ha h1 m
    have hu := ih (u := lower F (Nat.le_succ m) u) (f := lower F (Nat.le_succ m) f)
      (by rw [← lower_shift, h, map_smul])
    rw [GraphInitial.lower_norm, lower_zero, GraphInitial.lower_norm] at hu
    have hu' := hu.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (GraphInitial.size_le (Nat.le_succ m) f)) hp.le)
    let D := component (both F) (m+1) (m+1)
    let N := ‖coord (both F) (m+1) 0 u‖ + ‖f‖
    have hN : ‖D f‖ ≤ N := (norm_component_le _ _ _ f).trans
      (le_add_of_nonneg_left (norm_nonneg _))
    rw [split_norm, costAll]
    refine (add_le_add le_rfl (gain F ha h1 he hx hd h)).trans ?_
    calc
      _ = (1+(cU α)⁻¹ * loss F ha h1 m) * size m u + (cU α)⁻¹ * ‖D f‖ := by
        unfold D; ring
      _ ≤ (1+(cU α)⁻¹ * loss F ha h1 m) * (costAll F ha h1 m * N) + (cU α)⁻¹ * N :=
        add_le_add (mul_le_mul_of_nonneg_left hu' (by positivity))
          (mul_le_mul_of_nonneg_left hN (by positivity))
      _ = _ := by unfold N; ring

/-- A continuous eigenfunction is represented by smooth compatible jets,
with estimates independent of frequency, spectral parameter and mode. -/
theorem eigen_jets (he : F.ε ≤ 1/10) (hx : 0 < x) (hd : Separated F α x z)
    {u : Space F 0} (hu : shift F ha h1 0 x z u = 0) (m : ℕ) :
    ∃ v : Space F m, coord (both F) m 0 v = coord (both F) 0 0 u ∧
      shift F ha h1 m x z v = 0 ∧ ‖v‖ ≤ costAll F ha h1 m * ‖u‖ := by
  induction m with
  | zero => exact ⟨u,rfl,hu,by rw [costAll,one_mul]⟩
  | succ m ih =>
    obtain ⟨v,hv,hv',_⟩ := ih
    obtain ⟨w, hw, hw'⟩ := lift_one F ha h1 he hx hd v 0 (by rw [map_zero,hv'])
    have h₀ : coord (both F) (m+1) 0 w = coord (both F) 0 0 u := by
      rw [← lower_zero F (Nat.le_succ m), hw, hv]
    refine ⟨w,h₀,hw',?_⟩
    have hb := estimate F ha h1 he hx hd (u := w) (f := 0) (by rw [smul_zero, hw'])
    rw [h₀,norm_zero,add_zero] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (norm_coord_le _ _ _ u)
      (costAll_pos F ha h1 _).le)

theorem eigen_smooth (he : F.ε ≤ 1/10) (hx : 0 < x) (hd : Separated F α x z)
    {u : Space F 0} (hu : shift F ha h1 0 x z u = 0) :
    ContDiffOn ℝ ∞ (rep (coord (both F) 0 0 u)) (both F) := by
  rw [contDiffOn_infty]
  intro m
  obtain ⟨v,hv,_,_⟩ := eigen_jets F ha h1 he hx hd hu m
  rw [← hv]
  exact contDiffOn_rep _ _ (both_local F) (unique_diff F) v

end Estimate

section Signed

/-- Both signs of the physical horizontal frequency. -/
def linear (m : ℕ) (κ : ℝ) : Space F m →L[ℝ] Space F m :=
  if 0 < κ then graphOperator F ha h1 m κ 0 else -graphOperator F ha h1 m (-κ) 0

def pencil (m : ℕ) (κ z : ℝ) : Space F m →L[ℝ] Space F m :=
  z • ContinuousLinearMap.id ℝ (Space F m) - linear F ha h1 m κ

def spectral (κ z : ℝ) : ℝ := if 0 < κ then z else -z

theorem abs_spectral (κ z : ℝ) : |spectral κ z| = |z| := by
  unfold spectral; split <;> simp

theorem pencil_apply (m : ℕ) (κ z : ℝ) (u : Space F m) :
    pencil F ha h1 m κ z u = (z:ℂ) • u - linear F ha h1 m κ u := by
  simp [pencil, Complex.coe_smul]

private theorem graph_neg (m : ℕ) (k : ℝ) (u : Space F m) :
    (-graphOperator F ha h1 m k 0) u = -graphOperator F ha h1 m k 0 u := rfl

theorem linear_zero (m : ℕ) {κ : ℝ} (hk : κ ≠ 0) (u : Space F m) (y : both F) :
    coord (both F) m 0 (linear F ha h1 m κ u) y =
      Complex.I * (κ : ℂ) *
      ((∫ v in both F, extend ((kernel ha h1 |κ|).restrict Window) (y-v) *
        (signed F v * rep (coord (both F) m 0 u) v)) -
      ((∫ v, FrozenKernel.G α 0 v * Weighted.p F (y-v) : ℝ) : ℂ) *
        coord (both F) m 0 u y) := by
  rcases lt_or_gt_of_ne hk with h | h
  · rw [linear, ite_eq_right (not_lt.mpr h.le), abs_of_neg h, graph_neg,
      map_neg, neg_apply, graphOperator_zero]
    simp
  · rw [linear, ite_eq_left h, abs_of_pos h, graphOperator_zero]
    simp

variable {κ : ℝ}

theorem scaled_iff (hk : κ ≠ 0) (u f : Space F m) :
    pencil F ha h1 m κ z u = (Complex.I * κ) • f ↔
      shift F ha h1 m |κ| (spectral κ z) u = (Complex.I * (|κ| : ℝ)) • f := by
  rcases lt_or_gt_of_ne hk with h|h
  · rw [pencil_apply, shift_apply, spectral, linear, ite_eq_right (not_lt.mpr h.le),
      ite_eq_right (not_lt.mpr h.le), abs_of_neg h]
    simp only [graph_neg, Complex.ofReal_neg, neg_smul, mul_neg]
    rw [show -((z:ℂ) • u) - graphOperator F ha h1 m (-κ) 0 u =
      -((z:ℂ) • u - -graphOperator F ha h1 m (-κ) 0 u) by abel, neg_inj]
  · rw [pencil_apply, shift_apply, spectral, linear, ite_eq_left h, ite_eq_left h, abs_of_pos h]

theorem pencil_bijective (hk : κ ≠ 0)
    (h : Function.Bijective (shift F ha h1 m |κ| (spectral κ z))) :
    Function.Bijective (pencil F ha h1 m κ z) := by
  rcases lt_or_gt_of_ne hk with ht|ht
  · rw [abs_of_neg ht, spectral, ite_eq_right (not_lt.mpr ht.le)] at h
    have e : ∀ u, pencil F ha h1 m κ z u = -shift F ha h1 m (-κ) (-z) u := by
      intro u
      rw [pencil_apply, linear, ite_eq_right (not_lt.mpr ht.le), graph_neg,
        shift_apply, Complex.ofReal_neg, neg_smul]
      abel
    constructor
    · intro u v h'
      rw [e,e,neg_inj] at h'
      exact h.1 h'
    · intro f
      obtain ⟨u,hu⟩ := h.2 (-f)
      exact ⟨u, by rw [e,hu,neg_neg]⟩
  · rw [abs_of_pos ht, spectral, ite_eq_left ht] at h
    rw [pencil, linear, ite_eq_left ht]
    exact h

/-- The multiplier used at each nonresonant step in (nl:rec). -/
def R (h : Function.Bijective (pencil F ha h1 m κ z)) (f : Space F m) : Space F m :=
  (Equiv.ofBijective (pencil F ha h1 m κ z) h).symm ((Complex.I * κ) • f)

theorem R_eq (h : Function.Bijective (pencil F ha h1 m κ z)) (f : Space F m) :
    pencil F ha h1 m κ z (R F ha h1 h f) = (Complex.I * κ) • f :=
  (Equiv.ofBijective (pencil F ha h1 m κ z) h).apply_symm_apply _

theorem R_unique (h : Function.Bijective (pencil F ha h1 m κ z)) {f u : Space F m}
    (hu : pencil F ha h1 m κ z u = (Complex.I * κ) • f) :
    u = R F ha h1 h f := h.1 (hu.trans (R_eq F ha h1 h f).symm)

end Signed

section Uniform
variable {κ D θ : ℝ}

/-- All information used from the shifted resolvent on continuous functions. -/
structure BaseInverse (x z M : ℝ) : Prop where
  onto : Function.Bijective (shift F ha h1 0 x z)
  bound : ∀ u f : Space F 0, shift F ha h1 0 x z u = (Complex.I * x) • f →
    ‖u‖ ≤ M * ‖f‖

def cm (D : ℝ) (m : ℕ) := costAll F ha h1 m * (D+1)

def topCost (D : ℝ) (m : ℕ) :=
  (cU α)⁻¹ * loss F ha h1 m * cm F ha h1 D m

theorem uniform (he : F.ε ≤ 1/10) (hx : 0 < x) (hd : Separated F α x z)
    (hD : 0 ≤ D) (ht : 1 ≤ θ) (hb : BaseInverse F ha h1 x z (D*θ))
    {u f : Space F m} (h : shift F ha h1 m x z u = (Complex.I * x) • f) :
    ‖u‖ ≤ cm F ha h1 D m * θ * ‖f‖ := by
  have h0 := hb.bound (lower F (Nat.zero_le m) u) (lower F (Nat.zero_le m) f)
    (by rw [← lower_shift, h, map_smul])
  rw [GraphInitial.lower_norm, GraphInitial.lower_norm, size_zero] at h0
  have ht' := zero_le_one.trans ht
  have h0' := h0.trans (mul_le_mul_of_nonneg_left
    (GraphInitial.size_le (Nat.zero_le m) f) (mul_nonneg hD ht'))
  refine (estimate F ha h1 he hx hd h).trans ?_
  calc
    _ ≤ costAll F ha h1 m * (D*θ*‖f‖ + θ*‖f‖) :=
      mul_le_mul_of_nonneg_left (add_le_add h0' (le_mul_of_one_le_left (norm_nonneg _) ht))
        (costAll_pos F ha h1 m).le
    _ = _ := by unfold cm; ring

theorem highest (he : F.ε ≤ 1/10) (hx : 0 < x) (hd : Separated F α x z)
    (hD : 0 ≤ D) (ht : 1 ≤ θ) (hb : BaseInverse F ha h1 x z (D*θ))
    {u f : Space F (m+1)} (h : shift F ha h1 (m+1) x z u = (Complex.I * x) • f) :
    ‖component (both F) (m+1) (m+1) u‖ ≤
      (cU α)⁻¹ * ‖component (both F) (m+1) (m+1) f‖ +
      topCost F ha h1 D m * θ * size m f := by
  have hc := cU_pos ha h1
  have hl := loss_nonneg F ha h1 m
  have h' := uniform F ha h1 he hx hd hD ht hb
    (u := lower F (Nat.le_succ m) u) (f := lower F (Nat.le_succ m) f)
    (by rw [← lower_shift, h, map_smul])
  rw [GraphInitial.lower_norm, GraphInitial.lower_norm] at h'
  refine (gain F ha h1 he hx hd h).trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ (cU α)⁻¹ * loss F ha h1 m)).trans ?_
  unfold topCost
  exact le_of_eq (by ring)

theorem unscaled {M : ℝ} (hk : κ ≠ 0)
    (hb : ∀ u f : Space F m, pencil F ha h1 m κ z u = (Complex.I * κ) • f →
      ‖u‖ ≤ M * ‖f‖) (u : Space F m) :
    ‖u‖ ≤ M / |κ| * ‖pencil F ha h1 m κ z u‖ := by
  have hi : Complex.I * (κ:ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hk)
  have h := hb u ((Complex.I * κ)⁻¹ • pencil F ha h1 m κ z u)
    (by rw [smul_inv_smul₀ hi])
  rw [norm_smul, norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, ← mul_assoc, ← div_eq_mul_inv] at h
  exact h

end Uniform

section Recursion

/-- Nonresonant indices of the formal equation. -/
structure Admissible (n : ℕ) (k : ℤ) : Prop where
  degree : 1 ≤ n
  mode : k ≠ 0
  nonresonant : |k| = 1 → 2 ≤ n

def theta (μ : ℝ) (k : ℤ) := if |k| = 1 then (μ^2)⁻¹ else 1

theorem theta_ge {μ : ℝ} (hμ : 0 < μ) (hμ' : μ ≤ 1) (k : ℤ) : 1 ≤ theta μ k := by
  unfold theta
  split
  · exact one_le_inv₀ (by positivity : 0 < μ^2) |>.mpr (by nlinarith)
  · exact le_rfl

/-- All three estimates in (nl:res). The constants are chosen before
the mode, degree, and inputs, with a separate highest-order coefficient. -/
structure Bounds (l μ C : ℝ) (M : ℕ → ℝ) : Prop where
  pos : 0 < C
  pos_m : ∀ m, 0 < M m
  bij : ∀ m n k, Admissible n k →
    Function.Bijective (pencil F ha h1 m (l*k) (n*(l*μ)))
  full : ∀ m n k, Admissible n k → ∀ u f : Space F m,
    pencil F ha h1 m (l*k) (n*(l*μ)) u = (Complex.I * ((l*k : ℝ):ℂ)) • f →
    ‖u‖ ≤ M m * theta μ k * ‖f‖
  zero : ∀ m n k, Admissible n k → ∀ u f : Space F m,
    pencil F ha h1 m (l*k) (n*(l*μ)) u = (Complex.I * ((l*k : ℝ):ℂ)) • f →
    ‖coord (both F) m 0 u‖ ≤ C * theta μ k * ‖coord (both F) m 0 f‖
  top : ∀ m n k, Admissible n k → ∀ u f : Space F (m+1),
    pencil F ha h1 (m+1) (l*k) (n*(l*μ)) u = (Complex.I * ((l*k : ℝ):ℂ)) • f →
    ‖component (both F) (m+1) (m+1) u‖ ≤
      C * ‖component (both F) (m+1) (m+1) f‖ + M (m+1) * theta μ k * size m f
  inverse : ∀ m n k, Admissible n k → 2 ≤ |k| → ∀ u : Space F m,
    ‖u‖ ≤ M m / |(k:ℝ)| * ‖pencil F ha h1 m (l*k) (n*(l*μ)) u‖

def orderConst (D L : ℝ) (m : ℕ) :=
  max (max (cm F ha h1 D m) (cm F ha h1 D m / L)) (topCost F ha h1 D (m-1))

variable {l μ D L : ℝ}

theorem from_base (he : F.ε ≤ 1/10) (hL : 0 < L) (hl : L ≤ l)
    (hμ : 0 < μ) (hμ' : μ ≤ 1) (hD : 0 < D)
    (hd : ∀ x : ℝ, 0 < x → ∀ z : ℝ, Separated F α x z)
    (h : ∀ n k, Admissible n k →
      BaseInverse F ha h1 |l*k| (spectral (l*k) (n*(l*μ))) (D*theta μ k)) :
    Bounds F ha h1 l μ (max D (cU α)⁻¹) (orderConst F ha h1 D L) := by
  have hl' := hL.trans_le hl
  have hx : ∀ k : ℤ, k ≠ 0 → l*(k:ℝ) ≠ 0 :=
    fun _ hk => mul_ne_zero hl'.ne' (Int.cast_ne_zero.mpr hk)
  have hm (m : ℕ) : 0 < cm F ha h1 D m := mul_pos (costAll_pos F ha h1 m) (by positivity)
  have hcm (m : ℕ) : cm F ha h1 D m ≤ orderConst F ha h1 D L m :=
    le_max_of_le_left (le_max_left _ _)
  refine ⟨lt_max_of_lt_left hD, fun m => (hm m).trans_le (hcm m), ?_, ?_, ?_, ?_, ?_⟩
  · intro m n k hk
    have hp := hx k hk.mode
    exact pencil_bijective F ha h1 hp (bijective F ha h1 he (abs_pos.mpr hp)
      (hd _ (abs_pos.mpr hp) _) (h n k hk).onto m)
  · intro m n k hk u f eq
    have hp := hx k hk.mode
    have ht := theta_ge hμ hμ' k
    have b := uniform F ha h1 he (abs_pos.mpr hp) (hd _ (abs_pos.mpr hp) _)
      hD.le ht (h n k hk) ((scaled_iff F ha h1 hp u f).mp eq)
    exact b.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hcm m) (zero_le_one.trans ht)) (norm_nonneg _))
  · intro m n k hk u f eq
    have ht := theta_ge hμ hμ' k
    have hp := hx k hk.mode
    have h' := (scaled_iff F ha h1 hp u f).mp eq
    have b := (h n k hk).bound (lower F (Nat.zero_le m) u) (lower F (Nat.zero_le m) f)
      (by rw [← lower_shift, h', map_smul])
    rw [GraphInitial.lower_norm, GraphInitial.lower_norm, size_zero, size_zero] at b
    exact b.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans ht)) (norm_nonneg _))
  · intro m n k hk u f eq
    have hp := hx k hk.mode
    have ht := theta_ge hμ hμ' k
    have b := highest F ha h1 he (abs_pos.mpr hp) (hd _ (abs_pos.mpr hp) _)
      hD.le ht (h n k hk) ((scaled_iff F ha h1 hp u f).mp eq)
    have hm' : topCost F ha h1 D m ≤ orderConst F ha h1 D L (m+1) := le_max_right _ _
    exact b.trans (add_le_add
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hm' (zero_le_one.trans ht)) (size_nonneg _ _)))
  · intro m n k hk hk' u
    have hp := hx k hk.mode
    have ht : theta μ k = 1 := ite_eq_right (show |k| ≠ 1 by omega)
    have hb : ∀ u f : Space F m, pencil F ha h1 m (l*k) (n*(l*μ)) u =
        (Complex.I * ((l*k : ℝ):ℂ)) • f → ‖u‖ ≤ cm F ha h1 D m * ‖f‖ := by
      intro a b eq
      have hc := uniform F ha h1 he (abs_pos.mpr hp) (hd _ (abs_pos.mpr hp) _)
        hD.le (theta_ge hμ hμ' k) (h n k hk) ((scaled_iff F ha h1 hp a b).mp eq)
      rwa [ht, mul_one] at hc
    refine (unscaled F ha h1 hp hb u).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [abs_mul, abs_of_pos hl', ← div_div]
    refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
    exact (div_le_div_of_nonneg_left (hm m).le hL hl).trans
      (le_max_of_le_left (le_max_right _ _))

end Recursion

end Gsqg.WaveResolvent

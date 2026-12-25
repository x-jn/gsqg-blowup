module

public import Gsqg.FrontGain
public import Gsqg.FrozenQuotient
public import Gsqg.ModeScale
public import Gsqg.WeightedConjugacy

@[expose] public section

/-!
# Smooth representatives of the real unstable modes

In Lemma 2.6 the endpoint quotients must be recovered from the equations:
an arbitrary weighted equivalence class has no such trace. We first solve
the pointwise two by two system. All divisions use a strictly positive
determinant. The resulting functions represent the prescribed L² pair
and agree on the closed interval with any other continuous quotients.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped InnerProductSpace ComplexOrder ComplexConjugate ContDiff Topology

namespace Gsqg.ModeSmooth

open Weighted WeightedBlock ModeScale Coercivity

variable (F : Front)

/-- A representative of the quotient by φ, defined modulo μ initially. -/
def Represents (v : H F) (f : ℝ → ℝ) : Prop :=
  ∀ᵐ x ∂μ F, v x = ((F.φ x * f x : ℝ) : ℂ)

theorem unique {v : H F} {f g : ℝ → ℝ} (hf : Represents F v f) (hg : Represents F v g)
    (cf : ContinuousOn f (plus F)) (cg : ContinuousOn g (plus F)) :
    EqOn f g (plus F) := by
  refine Measure.eqOn_Icc_of_ae_eq volume (left_lt_right F).ne ?_ cf cg
  filter_upwards [hf,hg,ae_pos F] with x h₁ h₂ hx
  exact mul_left_cancel₀ hx.2.ne' (Complex.ofReal_injective (h₁.symm.trans h₂))

theorem represents_profile : Represents F (profile F) (fun _ => 1) := by
  filter_upwards [profile_ae F] with x hx
  simp [hx]

def R (G : Kernel) (s : ℝ) (v : H F) (x : ℝ) := (row F (kernel F G s) v x).re

lemma real_row (G : Kernel) (s : ℝ) {v : H F} (hv : IsReal F v) (x : ℝ) :
    row F (kernel F G s) v x = (R F G s v x : ℂ) := by
  have hs : star v = v := by
    apply Lp.ext
    filter_upwards [star_ae F v, hv] with y hy hi
    rw [hy]
    exact Complex.ext (by simp) (by simp [hi])
  have he : conj (row F (kernel F G s) v x) = row F (kernel F G s) v x := by
    rw [row, ← integral_conj]
    apply integral_congr_ae
    filter_upwards [star_ae F v] with y hy
    rw [hs] at hy
    simp only [mulProfile,kernel,map_mul,Complex.conj_ofReal, ← hy]
  have him := congrArg Complex.im he
  rw [Complex.conj_im] at him
  exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)

variable (P : Data) (τ : ℝ) (v : H F × H F)

def det (x : ℝ) := (U F P).value x ^ 2 + τ^2

def first (x : ℝ) :=
  ((U F P).value x * R F P.G 1 v.1 x - τ^2 * R F P.G (-1) v.2 x) / det F P τ x

def second (x : ℝ) :=
  (R F P.G 1 v.1 x + (U F P).value x * R F P.G (-1) v.2 x) / det F P τ x

variable {τ}

theorem det_pos (ht : 0 < τ) (x : ℝ) : 0 < det F P τ x :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos ht)

theorem system (ht : 0 < τ) (x : ℝ) :
    (U F P).value x * first F P τ v x + τ^2 * second F P τ v x = R F P.G 1 v.1 x ∧
    (U F P).value x * second F P τ v x - first F P τ v x = R F P.G (-1) v.2 x := by
  have hd := (det_pos F P ht x).ne'
  unfold first second
  constructor <;> field_simp <;> unfold det <;> ring

lemma difference_ae (s : ℝ) (w : H F) :
    ∀ᵐ x ∂μ F, (difference F (U F P) (kernel F P.G s) w x).re =
      (U F P).value x * (w x).re - F.φ x * R F P.G s w x := by
  let A := kernel F P.G s
  filter_upwards [Lp.coeFn_sub (mult F (U F P) w) (operator F A w),
    mult_ae F (U F P) w, operator_ae F A w] with x hs hm ho
  change ((mult F (U F P) w - operator F A w) x).re = _
  rw [hs,Pi.sub_apply,hm,ho]
  simp only [mulProfile,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,R,A]

lemma real_point {z : ℂ} {w : ℝ} (hi : z.im = 0) (hr : z.re = w) : z = w :=
  Complex.ext hr hi

/-- The original pair is recovered almost everywhere. No trace of an
arbitrary L² class at either endpoint is used in this argument. -/
theorem represents (ht : 0 < τ) (hp : RealPair F P τ v) :
    Represents F v.1 (first F P τ v) ∧ Represents F v.2 (second F P τ v) := by
  have h : ∀ᵐ x ∂μ F, v.1 x = ((F.φ x * first F P τ v x : ℝ) : ℂ) ∧
      v.2 x = ((F.φ x * second F P τ v x : ℝ) : ℂ) := by
    filter_upwards [difference_ae F P 1 v.1, difference_ae F P (-1) v.2,
      Lp.coeFn_smul ((-τ^2 : ℝ) : ℂ) v.2,hp.2.1,hp.2.2] with x hd hk hs h₁ h₂
    change (D F P v.1 x).re = _ at hd
    change (K F P v.2 x).re = _ at hk
    rw [hp.1.1] at hk
    rw [hp.1.2.1,hs,Pi.smul_apply,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero] at hd
    have he := (det_pos F P ht x).ne'
    refine ⟨real_point h₁ ?_,real_point h₂ ?_⟩
    · rw [first,← mul_div_assoc,eq_div_iff he,det]
      linarith only [congrArg ((U F P).value x * ·) hd, congrArg (τ^2 * ·) hk]
    · rw [second,← mul_div_assoc,eq_div_iff he,det]
      linarith only [hd,congrArg ((U F P).value x * ·) hk]
  exact ⟨h.mono fun _ hx => hx.1, h.mono fun _ hx => hx.2⟩

/-- The positive half of φ², with a zero extension across a neighborhood
of the origin. -/
def weight (y : ℝ) := if 0 < y then F.φ y ^ 2 else 0

lemma weight_eq {y : ℝ} (hy : y ∈ plus F) : weight F y = F.φ y ^ 2 :=
  ite_eq_left ((left_pos F).trans_le hy.1)

lemma weight_zero {y : ℝ} (hy : y ∉ plus F) : weight F y = 0 := by
  unfold weight
  split
  · next h => rw [F.vanishes y (by rwa [abs_of_pos h]),zero_pow (by norm_num)]
  · rfl

lemma weight_smooth : ContDiff ℝ ∞ (weight F) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : 0 < y
  · refine (F.smooth.pow 2).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hy] with z hz
    exact ite_eq_left hz
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ((le_of_not_gt hy).trans_lt (left_pos F))] with z hz
    exact weight_zero F (fun he => hz.not_ge he.1)

def pack (g : ℝ → ℝ) (x : ℝ) := weight F x * g x

lemma pack_support (g : ℝ → ℝ) : HasCompactSupport (pack F g) := by
  refine HasCompactSupport.of_support_subset_isCompact (K := plus F) isCompact_Icc ?_
  intro y hy
  by_contra he
  exact hy (by rw [pack,weight_zero F he,zero_mul])

lemma pack_smooth {n : ℕ} {g : ℝ → ℝ} (hg : ∀ y ∈ plus F, ContDiffAt ℝ n g y) :
    ContDiff ℝ n (pack F g) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ plus F
  · exact ((weight_smooth F).of_le (by simp)).contDiffAt.mul (hg _ hy)
  · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(show IsClosed (plus F) from isClosed_Icc).isOpen_compl.mem_nhds hy] with z hz
    rw [pack,weight_zero F hz,zero_mul]

theorem R_packed {w : H F} {g : ℝ → ℝ} (hw : Represents F w g) (G : Kernel) (s x : ℝ) :
    R F G s w x = ∫ y, M G s x y * pack F g y := by
  have he : row F (kernel F G s) w x = ((∫ y, M G s x y * pack F g y : ℝ) : ℂ) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := plus F)
      (f := fun y => M G s x y * pack F g y) (by
        intro y hy
        simp [pack,weight_zero F hy]),row,← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hw,ae_plus F] with y hy hy'
    simp only [kernel,mulProfile,hy,pack,weight_eq F hy',Complex.ofReal_mul,
      Complex.ofReal_pow]
    ring
  rw [R,he,Complex.ofReal_re]

theorem R_profile (G : Kernel) (s x : ℝ) :
    R F G s (profile F) x = average F (M G s x) := by
  rw [R_packed F (represents_profile F),WeightedBlock.average]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := plus F)
      (f := fun y => M G s x y * pack F (fun _ => 1) y) (by
        intro y hy
        simp [pack,weight_zero F hy])]
  apply integral_congr_ae
  filter_upwards [ae_plus F] with y hy
  simp [pack,weight_eq F hy]

theorem R_continuous (G : Kernel) (s : ℝ) (w : H F) : Continuous (R F G s w) :=
  Complex.continuous_re.comp (FrozenGround.row_continuous_global F G s w)

theorem continuous (ht : 0 < τ) :
    Continuous (first F P τ v) ∧ Continuous (second F P τ v) := by
  have hu := FrozenGround.U_continuous_global F P
  have hx := R_continuous F P.G 1 v.1
  have hy := R_continuous F P.G (-1) v.2
  have hd : Continuous (det F P τ) := (hu.pow 2).add continuous_const
  have hn : ∀ x, det F P τ x ≠ 0 := fun x => (det_pos F P ht x).ne'
  exact ⟨((hu.mul hx).sub (continuous_const.mul hy)).div hd hn,
    (hx.add (hu.mul hy)).div hd hn⟩

variable (r : Regime)

/-- An even kernel and both signs s are treated by reflecting the
evaluation argument, while the input stays supported on E₊. -/
theorem R_split {w : H F} {g : ℝ → ℝ} (hw : Represents F w g)
    (hg : Continuous (pack F g)) {j : ℝ} (hj : 0 ≤ j) (s x : ℝ) :
    R F (physicalKernel r hj) s w x =
    (∫ y, FrozenKernel.G r.α j (x-y) * pack F g y) +
      s * ∫ y, FrozenKernel.G r.α j (-x-y) * pack F g y := by
  have hi (z : ℝ) : Integrable (fun y => FrozenKernel.G r.α j (z-y) * pack F g y) :=
    (((FrozenKernel.G_continuous r.hα r.h1 hj).comp
      (continuous_const.sub continuous_id)).mul hg).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (pack_support F g))
  rw [R_packed F hw,← integral_const_mul,← integral_add (hi x) ((hi (-x)).const_mul s)]
  apply integral_congr_ae
  filter_upwards with y
  rw [show -x-y = -(x+y) by ring,FrozenKernel.G_even]
  simp only [M,physicalKernel]
  ring

/-- (fr:gain), regularity part for the true mixed-branch integral.
Only local differentiability at the closed positive interval is needed. -/
theorem R_gain {n : ℕ} {w : H F} {g : ℝ → ℝ} (hw : Represents F w g)
    (hg : ∀ y ∈ plus F, ContDiffAt ℝ n g y) {j : ℝ} (hj : 0 ≤ j) (s : ℝ) :
    ContDiff ℝ (n+1 : ℕ) (R F (physicalKernel r hj) s w) := by
  have hp := pack_smooth F hg
  have hc := FrontGain.gain r.hα r.h1 hj hp (pack_support F g)
  rw [funext (R_split F r hw hp.continuous hj s)]
  exact hc.add (contDiff_const.mul (hc.comp contDiff_id.neg))

theorem U_smooth : ContDiff ℝ ∞ (U F (physical r)).value := by
  have he : (U F (physical r)).value = fun x =>
      r.B*x + R F (physical r).G₀ (-1) (profile F) x := by
    funext x
    rw [R_profile]
    rfl
  rw [he,contDiff_infty]
  intro n
  exact (contDiff_const.mul contDiff_id).add
    ((R_gain F r (n := n) (represents_profile F) (fun _ _ => contDiffAt_const)
       (le_refl 0) (-1)).of_le (by simp))

theorem smooth_aux (ht : 0 < τ) (hp : RealPair F (physical r) τ v) (n : ℕ) :
    ContDiff ℝ n (first F (physical r) τ v) ∧ ContDiff ℝ n (second F (physical r) τ v) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero,contDiff_zero]
    exact continuous F _ v ht
  | succ n ih =>
    have hv := represents F _ v ht hp
    have hx := R_gain F r (n := n) hv.1 (fun _ _ => ih.1.contDiffAt) r.hk.le 1
    have hy := R_gain F r (n := n) hv.2 (fun _ _ => ih.2.contDiffAt) r.hk.le (-1)
    have hu : ContDiff ℝ (n+1 : ℕ) (U F (physical r)).value := (U_smooth F r).of_le (by simp)
    have hd : ContDiff ℝ (n+1 : ℕ) (det F (physical r) τ) := (hu.pow 2).add contDiff_const
    have hn : ∀ x, det F (physical r) τ x ≠ 0 := fun x => (det_pos F _ ht x).ne'
    exact ⟨((hu.mul hx).sub (contDiff_const.mul hy)).div hd hn,
      (hx.add (hu.mul hy)).div hd hn⟩

/-- Both real quotients extend smoothly through the endpoints. -/
theorem smooth (ht : 0 < τ) (hp : RealPair F (physical r) τ v) :
    ContDiff ℝ ∞ (first F (physical r) τ v) ∧ ContDiff ℝ ∞ (second F (physical r) τ v) :=
  ⟨contDiff_infty.mpr fun n => (smooth_aux F v r ht hp n).1,
   contDiff_infty.mpr fun n => (smooth_aux F v r ht hp n).2⟩

/-- The same regularization argument for the scalar equation used in
(fr:smooth)(ii). Positivity of U−m is needed only on the positive front. -/
theorem ground_smooth {w : H F} {t : ℝ}
    (hw : D F (physical r) w = (t : ℂ) • w) (hr : IsReal F w)
    (hl : ∀ x ∈ plus F, t < (U F (physical r)).value x) :
    ∃ g, Represents F w g ∧ ∀ x ∈ plus F, ContDiffAt ℝ ∞ g x := by
  let P := physical r
  let A := fun x => (U F P).value x - t
  let g := fun x => R F P.G 1 w x / A x
  have hn (x : ℝ) (hx : x ∈ plus F) : A x ≠ 0 := (sub_pos.mpr (hl x hx)).ne'
  have he : Represents F w g := by
    filter_upwards [hr,difference_ae F P 1 w,Lp.coeFn_smul (t : ℂ) w,ae_plus F] with x hi hd hs hx
    change (D F (physical r) w x).re = _ at hd
    rw [hw,hs,Pi.smul_apply,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero] at hd
    refine real_point hi ?_
    dsimp only [g]
    rw [← mul_div_assoc,eq_div_iff (hn x hx)]
    unfold A
    linarith only [hd]
  have hA : ContDiff ℝ ∞ A := (U_smooth F r).sub contDiff_const
  have h (n : ℕ) : ∀ x ∈ plus F, ContDiffAt ℝ n g x := by
    induction n with
    | zero =>
      intro x hx
      rw [Nat.cast_zero,contDiffAt_zero]
      refine ⟨{y | A y ≠ 0}, hA.continuous.continuousAt.eventually_ne (hn x hx), ?_⟩
      exact (R_continuous F P.G 1 w).continuousOn.div hA.continuous.continuousOn (fun _ hy => hy)
    | succ n ih =>
      intro x hx
      exact (R_gain F r he ih r.hk.le 1).contDiffAt.div
        (hA.of_le (by simp)).contDiffAt (hn x hx)
  exact ⟨g,he,fun x hx => contDiffAt_infty.mpr (fun n => h n x hx)⟩

section Signs

variable {d c C k L δ J : ℝ}

lemma row_approx {x : ℝ} (hx : x ∈ plus F) (hb : Bounds F P d c C δ)
    (w : H F) :
    ‖row F (kernel F P.G 1) w x • profile F - T F P 1 w‖ ≤ 2 * δ * ‖w‖ := by
  let A := kernel F P.G 1
  let u := profile F
  have hδ := F.small.1.trans_le hb.thin
  have h (y : ℝ) (hy : y ∈ plus F) : ‖row F A w y - row F A w 1‖ ≤ δ * ‖w‖ := by
    refine row_oscillation F A hy (one_mem F) hδ.le ?_ w
    intro z hz
    simp only [A,kernel,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact hb.oscillation y hy z hz
  change ‖row F A w x • u - operator F A w‖ ≤ _
  refine le_trans ?_ (show 2 * δ * ‖w‖ * ‖u‖ ≤ _ by rw [show ‖u‖ = 1 from unit F,mul_one])
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (row F A w x • u) (operator F A w),
    Lp.coeFn_smul (row F A w x) u, operator_ae F A w, profile_ae F,ae_plus F] with y hs hm ht hu hy
  change u y = _ at hu
  rw [hs,Pi.sub_apply,hm,Pi.smul_apply,smul_eq_mul,ht,mulProfile,hu,
    mul_comm (F.φ y : ℂ),← sub_mul,norm_mul]
  refine mul_le_mul_of_nonneg_right ((norm_sub_le_norm_sub_add_norm_sub _ (row F A w 1) _).trans ?_) (norm_nonneg _)
  rw [norm_sub_rev _ (row F A w y)]
  linarith only [h x hx,h y hy]

/-- First equation after subtracting both profile coefficients. Compare
with the projection of the equation onto u to cancel the large rank-one
part without taking a supremum of the singular kernel. -/
lemma first_residual {x : ℝ} (hx : x ∈ plus F)
    (hb : Bounds F P d c C δ) (hp : RealPair F P τ v) :
    |R F P.G 1 v.1 x - (U F P).value x * amp F v.1 - τ^2 * amp F v.2| ≤
      4 * δ * (1 + P.B) * ‖v.1‖ := by
  let u := profile F
  let X := row F (kernel F P.G 1) v.1 x
  let A := mult F (U F P) v.1 - ((U F P).value x : ℂ) • v.1
  let B := X • u - T F P 1 v.1
  have hA : ‖A‖ ≤ 2 * δ * (1+P.B) * ‖v.1‖ := by
    apply mult_oscillation
    intro y hy
    refine (abs_sub_le _ ((U F P).value 1) _).trans ?_
    rw [abs_sub_comm _ ((U F P).value x)]
    linarith only [U_oscillation F P hb x hx, U_oscillation F P hb y hy]
  have hB : ‖B‖ ≤ 2 * δ * ‖v.1‖ := row_approx F P hx hb v.1
  have hu : ⟪u,u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K,show ‖u‖ = 1 from unit F]; simp
  have he : (⟪u, A+B⟫_ℂ).re =
      R F P.G 1 v.1 x - (U F P).value x * amp F v.1 - τ^2 * amp F v.2 := by
    rw [show A+B = D F P v.1 + X • u - ((U F P).value x : ℂ) • v.1 by
      change _ - _ + (_ - _) = (mult F (U F P) v.1 - T F P 1 v.1) + _ - _
      abel]
    rw [hp.1.2.1,inner_sub_right,inner_add_right,inner_smul_right,inner_smul_right,hu,mul_one,
      inner_smul_right,Complex.sub_re,Complex.add_re]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,X,u,R,amp]
    ring
  rw [← he]
  refine (Complex.abs_re_le_norm _).trans ((amplitude_bound F (A+B)).trans
    ((norm_add_le _ _).trans ?_))
  have hδ := F.small.1.trans_le hb.thin
  linarith only [hA,hB,mul_nonneg (mul_nonneg hδ.le P.hB) (norm_nonneg v.1)]

abbrev γ (x : ℝ) := gamma F (U F P) (kernel F P.G (-1)) x

lemma gamma_residual {x : ℝ} (hx : x ∈ plus F) (hp : RealPair F P τ v)
    (hg : ∀ y ∈ plus F, |γ F P y - γ F P 1| ≤ J * δ * θ P) :
    |amp F v.1 - γ F P x * amp F v.2| ≤ 2 * J * δ * θ P * ‖v.2‖ := by
  let u := profile F
  let Z := K F P u - (γ F P x : ℂ) • u
  have hz : ‖Z‖ ≤ 2 * J * δ * θ P := by
    refine le_trans ?_ (show 2 * J * δ * θ P * ‖u‖ ≤ _ by rw [show ‖u‖ = 1 from unit F,mul_one])
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    have hK : ∀ᵐ y ∂μ F, K F P u y = (γ F P y : ℂ) * u y :=
      K_profile F _ _ (kernel_symmetric F _ _)
    filter_upwards [Lp.coeFn_sub (K F P u) ((γ F P x : ℂ) • u),
      Lp.coeFn_smul (γ F P x : ℂ) u,hK,ae_plus F] with y hs hm hk hy
    rw [hs,Pi.sub_apply,hm,Pi.smul_apply,smul_eq_mul,hk,← sub_mul,← Complex.ofReal_sub,
      norm_mul,Complex.norm_real,Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ((abs_sub_le _ (γ F P 1) _).trans ?_) (norm_nonneg _)
    rw [abs_sub_comm _ (γ F P x)]
    linarith only [hg x hx,hg y hy]
  have he : (⟪Z,v.2⟫_ℂ).re = amp F v.1 - γ F P x * amp F v.2 := by
    have hs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (K_sa F P)
    rw [show Z = _ - _ from rfl,inner_sub_left,inner_smul_left,hs.apply_clm,hp.1.1,Complex.conj_ofReal]
    simp [Complex.mul_re,u,amp]
  rw [← he]
  exact (Complex.abs_re_le_norm _).trans
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _)))

lemma minus_cut {x : ℝ} (hx : x ∈ plus F) {w : H F} (hw : IsReal F w) :
    R F P.G (-1) (cut (profile F) w) x =
      R F P.G (-1) w x - ((U F P).value x - γ F P x) * amp F w := by
  let A := kernel F P.G (-1)
  let u := profile F
  have he : row F A (cut u w) x = row F A w x - (amp F w : ℂ) * row F A u x := by
    rw [row,row,row,← integral_const_mul,← integral_sub (row_integrable F A w hx)
      ((row_integrable F A u hx).const_mul _),cut_apply,show ⟪u,w⟫_ℂ = _ from real_inner hw]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub w ((amp F w : ℂ) • u),Lp.coeFn_smul (amp F w : ℂ) u] with y h₁ h₂
    simp only [mulProfile,h₁,Pi.sub_apply,h₂,Pi.smul_apply,smul_eq_mul]
    ring
  rw [row_profile F A (kernel_symmetric F _ _) hx] at he
  change (row F A (cut u w) x).re = (row F A w x).re - _ * amp F w
  rw [he,γ,gamma,sub_sub_cancel,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_comm]

theorem minus_bound {x : ℝ} (hx : x ∈ plus F) (w : H F) :
    |R F (physical r).G (-1) w x| ≤ |D₀ r.α| * ‖w‖ := by
  refine (Complex.abs_re_le_norm _).trans ?_
  refine (norm_integral_le_of_norm_le ((weighted_L1 F w).norm.const_mul |D₀ r.α|) ?_).trans ?_
  · filter_upwards [ae_plus F] with y hy
    obtain ⟨hn,hb⟩ := minus_bounds F r r.hk.le hx hy
    simp only [kernel,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((abs_of_nonneg hn).le.trans
      (hb.trans ((base_bounds F r hx hy).2.trans (le_abs_self _)))) (norm_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (weighted_L1_le F w) (abs_nonneg _)

def cost (D c Y J : ℝ) := (|D| * Y + 2 * J * (1 / √c)) * (2 / √c)

lemma Y_pos (hd : 0 < d) (hc : 0 < c) (hC : 0 < C) (hk : 0 < k) (hL : 0 < L) :
    0 < Y d c C k L := by
  have := X_pos hd c C k L
  unfold Y
  positivity

lemma cost_pos {D y : ℝ} (hc : 0 < c) (hy : 0 < y) (hJ : 0 < J) :
    0 < cost D c y J := by
  unfold cost
  positivity

lemma residual_cost {θ a δ B c D J y η e : ℝ} (hθ : 0 < θ) (_ha : 0 < a)
    (hδ : 0 < δ) (hB : 0 ≤ B) (hc : 0 < c) (hJ : 0 < J) (hy : 0 < y)
    (hl : √c / 2 * √θ ≤ a) (hh : η * √θ ≤ 1 / √c)
    (he : e ≤ y * δ * (√θ / (1+B))) :
    |D| * e + 2 * J * δ * θ * η ≤ cost D c y J * δ * a := by
  have h₁ : e ≤ y * δ * √θ :=
    he.trans (mul_le_mul_of_nonneg_left (div_le_self (by positivity) (by linarith)) (by positivity))
  have h₂ : 2 * J * δ * θ * η ≤ 2 * J * (1 / √c) * δ * √θ := by
    have h := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2 * J * δ * √θ by positivity)
    rw [mul_mul_mul_comm _ _ η,Real.mul_self_sqrt hθ.le] at h
    linarith only [h]
  have h₃ : √θ ≤ 2 / √c * a := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [hl]
  refine le_trans (b := (|D| *y + 2*J*(1/√c))*δ*√θ) ?_ ?_
  · linarith only [h₂,mul_le_mul_of_nonneg_left h₁ (abs_nonneg D)]
  · unfold cost
    linarith only [mul_le_mul_of_nonneg_left h₃
      (show 0 ≤ (|D| *y + 2*J*(1/√c))*δ by positivity)]

lemma second_residual {x : ℝ} (hx : x ∈ plus F)
    (hb : Control F (physical r) d c C δ k L)
    (hp : RealPair F (physical r) τ v) (ht : Unstable F (physical r) d c C τ)
    (hs : Sizes F (physical r) v c C (X d c C k L) δ)
    (hm : m F (physical r) < 0) (hJ : 0 < J)
    (hg : ∀ y ∈ plus F, |γ F (physical r) y - γ F (physical r) 1| ≤ J * δ * θ (physical r)) :
    |R F (physical r).G (-1) v.2 x - (U F (physical r)).value x * amp F v.2 + amp F v.1| ≤
      cost (D₀ r.α) c (Y d c C k L) J * δ * amp F v.1 := by
  let P := physical r
  have hY := Y_pos hb.bounds.hd hb.bounds.hc (show 0 < C by linarith [hb.bounds.hC]) hb.hk hb.hL
  have h₁ := minus_bound F r hx (cut (profile F) v.2)
  have h₂ := gamma_residual F P v hx hp hg
  have h₃ := residual_cost (D := D₀ r.α) (θ_pos P) hs.pos (F.small.1.trans_le hb.bounds.thin)
    P.hB hb.bounds.hc hJ hY hs.lower hs.height.2 (hb.eta_two hp hs hm ht.lower).1
  refine le_trans ?_ ((add_le_add h₁ h₂).trans h₃)
  refine le_trans ?_ (abs_add_le _ _)
  rw [minus_cut F _ hx hp.2.2]
  exact le_of_eq (congrArg (fun t : ℝ => |t|) (by dsimp only [P]; ring))

/-- Invert the system for the centered quotients. No bound on τ enters
this estimate, because the second residual is weighted by τ². -/
lemma eliminate {u t a b x y A B : ℝ} (hu : 0 < u) (ht : 0 ≤ t)
    (h₁ : |u*x + t*y - u*a - t*b| ≤ u * A)
    (h₂ : |u*y - x - u*b + a| ≤ B) :
    |x-a| ≤ max A B := by
  have hid : (u^2 + t) * (x-a) =
      u * (u*x+t*y-u*a-t*b) - t * (u*y-x-u*b+a) := by ring
  apply (mul_le_mul_iff_right₀ (show 0 < u^2+t by positivity)).mp
  conv_lhs => lhs; rw [← abs_of_pos (show 0 < u^2+t by positivity)]
  rw [← abs_mul,hid]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hu,abs_of_nonneg ht,add_mul,sq,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (h₁.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hu.le)) hu.le)
    (mul_le_mul_of_nonneg_left (h₂.trans (le_max_right _ _)) ht)

def coefficient (α d c C k L J : ℝ) := max (2/d) (cost (D₀ α) c (Y d c C k L) J)

/-- Uniform endpoint control for the quotient itself. -/
theorem first_close {x : ℝ} (hx : x ∈ plus F)
    (hb : Control F (physical r) d c C δ k L)
    (hp : RealPair F (physical r) τ v) (ht : Unstable F (physical r) d c C τ)
    (hs : Sizes F (physical r) v c C (X d c C k L) δ)
    (hm : m F (physical r) < 0) (hJ : 0 < J)
    (hg : ∀ y ∈ plus F, |γ F (physical r) y - γ F (physical r) 1| ≤ J * δ * θ (physical r)) :
    |first F (physical r) τ v x - amp F v.1| ≤
      coefficient r.α d c C k L J * δ * amp F v.1 := by
  let P := physical r
  have hd := hb.bounds.hd
  have hB := P.hB
  have hδ := F.small.1.trans_le hb.bounds.thin
  have hU := U_lower F _ hb.bounds x hx
  have hu : 0 < (U F P).value x :=
    (show 0 < 4*d*(1+P.B) by positivity).trans_le hU
  have h₁ := first_residual F _ v hx hb.bounds hp
  have h₂ := second_residual F v r hx hb hp ht hs hm hJ hg
  obtain ⟨e₁,e₂⟩ := system F P v ht.positive x
  rw [← e₁] at h₁
  rw [← e₂] at h₂
  rw [coefficient,max_mul_of_nonneg _ _ hδ.le,max_mul_of_nonneg _ _ hs.pos.le]
  refine eliminate hu (sq_nonneg _) (le_trans h₁ ?_) h₂
  refine le_trans (mul_le_mul_of_nonneg_left hs.width.2
    (show 0 ≤ 4 * δ * (1+P.B) by positivity)) ?_
  have ha := hs.pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hU (by positivity))
  change 4 * δ * (1+P.B) * (2 * amp F v.1) ≤ 4 * d * (1+P.B) * (2/d * δ * amp F v.1)
  field_simp
  exact le_rfl

/-- Strict positivity of both representatives, using positivity of the
inverse only after obtaining the sign of the first component. -/
theorem second_dominates (hb : Bounds F P d c C δ)
    (hp : RealPair F P τ v) (ht : 0 < τ)
    (hg : ∀ x ∈ plus F, 0 < first F P τ v x) :
    ∀ x ∈ plus F, 0 < first F P τ v x / (U F P).value x ∧
      first F P τ v x / (U F P).value x ≤ second F P τ v x := by
  have hu (x : ℝ) (hx : x ∈ plus F) : 0 < (U F P).value x :=
    (show 0 < 4*d*(1+P.B) by have := hb.hd; have := P.hB; positivity).trans_le
      (U_lower F _ hb x hx)
  obtain ⟨hξ,hη⟩ := represents F _ v ht hp
  have hnn : Nonnegative F v.1 := by
    filter_upwards [hξ,ae_pos F,ae_plus F] with x h hp hx
    rw [h,Complex.ofReal_re,Complex.ofReal_im]
    exact ⟨(mul_pos hp.2 (hg _ hx)).le,rfl⟩
  obtain ⟨w,⟨hw,_,hrel⟩,_⟩ := K_inverse_domination F (U F P) _
    (kernel_symmetric F _ _) hb.nonnegative hu (mul_pos hb.hc (θ_pos P))
    (WeightedBlock.K_lower F P hb) hnn
  have hw' := (ContinuousLinearMap.isUnit_iff_bijective.mp (K_unit F P hb)).1
    (hw.trans hp.1.1.symm)
  rw [hw'] at hrel
  let f := fun x => first F P τ v x / (U F P).value x
  let g := second F P τ v
  have hf : ContinuousOn f (plus F) := (continuous F P v ht).1.continuousOn.div
    (FrozenGround.U_continuous F P) (fun _ hx => (hu _ hx).ne')
  have hg' : ContinuousOn g (plus F) := (continuous F P v ht).2.continuousOn
  have he : (fun x => max (f x) (g x)) =ᵐ[μ F] g := by
    filter_upwards [hξ,hη,hrel,ae_pos F] with x h₁ h₂ h₃ hx
    apply max_eq_right
    have hh := h₃.2
    rw [h₁,h₂,Complex.ofReal_re,Complex.ofReal_re,mul_div_assoc] at hh
    exact (mul_le_mul_iff_right₀ hx.2).mp hh
  have he' := Measure.eqOn_Icc_of_ae_eq volume (left_lt_right F).ne he (hf.sup hg') hg'
  intro x hx
  exact ⟨div_pos (hg x hx) (hu x hx), max_eq_right_iff.mp (he' hx)⟩

/-- The two canonical quotients for the same normalized pair, with the
original strict interior signs stated for the unweighted representatives. -/
structure Representatives (τ : ℝ) (v : H F × H F) (N δ : ℝ) : Prop where
  represents₁ : Represents F v.1 (first F P τ v)
  represents₂ : Represents F v.2 (second F P τ v)
  smooth₁ : ContDiff ℝ ∞ (first F P τ v)
  smooth₂ : ContDiff ℝ ∞ (second F P τ v)
  close : ∀ x ∈ plus F, |first F P τ v x - amp F v.1| ≤ N * δ * amp F v.1
  small : N * δ * amp F v.1 ≤ amp F v.1 / 2
  positive : ∀ x ∈ plus F, 0 < first F P τ v x
  inverse : ∀ x ∈ plus F, 0 < first F P τ v x / (U F P).value x ∧
    first F P τ v x / (U F P).value x ≤ second F P τ v x
  interior : ∀ x ∈ Ioo (1-F.ε) (1+F.ε),
    0 < F.φ x * first F P τ v x ∧ 0 < F.φ x * second F P τ v x

theorem representatives
    (hb : Control F (physical r) d c C δ k L)
    (hp : RealPair F (physical r) τ v) (ht : Unstable F (physical r) d c C τ)
    (hs : Sizes F (physical r) v c C (X d c C k L) δ)
    (hm : m F (physical r) < 0) (hJ : 0 < J)
    (hg : ∀ y ∈ plus F, |γ F (physical r) y - γ F (physical r) 1| ≤ J * δ * θ (physical r))
    (he : coefficient r.α d c C k L J * δ ≤ 1 / 2) :
    Representatives F (physical r) τ v (coefficient r.α d c C k L J) δ := by
  have h₁ := represents F _ v ht.positive hp
  have h₂ := smooth F v r ht.positive hp
  let P := physical r
  have hs' : coefficient r.α d c C k L J * δ * amp F v.1 ≤ amp F v.1 / 2 := by
    linarith only [mul_le_mul_of_nonneg_right he hs.pos.le]
  have hclose (x : ℝ) (hx : x ∈ plus F) := first_close F v r hx hb hp ht hs hm hJ hg
  have hpos (x : ℝ) (hx : x ∈ plus F) : 0 < first F P τ v x := by
    dsimp only [P]
    linarith only [(abs_le.mp (hclose x hx)).1, hs', hs.pos]
  have hi := second_dominates F P v hb.bounds hp ht.positive hpos
  refine ⟨h₁.1,h₁.2,h₂.1,h₂.2,hclose,hs',hpos,hi,fun x hx => ?_⟩
  have hx' : x ∈ plus F := ⟨hx.1.le,hx.2.le⟩
  exact ⟨mul_pos (F.pos _ hx) (hpos _ hx'),
    mul_pos (F.pos _ hx) ((hi x hx').1.trans_le (hi x hx').2)⟩

theorem uniform_gamma {α : ℝ} (hα : 0 < α) (h1 : α < 1) :
    ∃ J : ℝ, 0 < J ∧ ∀ F : Front, ∀ r : Regime, r.α = α → ∀ y ∈ plus F,
      |γ F (physical r) y - γ F (physical r) 1| ≤ J * error α F.ε * θ (physical r) := by
  obtain ⟨a,b,ha,hb,hR⟩ := FrozenKernel.R_bounds hα h1
  refine ⟨2+6*b,by positivity,?_⟩
  intro F r hr
  subst α
  exact gamma_oscillation F r ha hb hR

/-- Lemma 2.6(i) and qualitative smoothness in (ii). The uniform constants,
including the final thickness, precede the frequency, profile and shear. -/
theorem physical_representatives {α : ℝ} (hα : 0 < α) (h1 : α < 1) :
    ∃ c C k L N ε : ℝ, 0 < c ∧ 0 < C ∧ 0 < k ∧ 0 < L ∧ 0 < N ∧
      0 < ε ∧ ε ≤ 1/4 ∧
      ∀ F : Front, F.ε ≤ ε → ∀ r : Regime, r.α = α → m F (physical r) < 0 →
        ∃ τ, Unstable F (physical r) (d₀ α) c C τ ∧
          ∀ v, RealPair F (physical r) τ v →
            Estimates F (physical r) v (d₀ α) c C (error α F.ε) k L ∧
            Representatives F (physical r) τ v N (error α F.ε) := by
  obtain ⟨c,C,k,L,hc,hC,hk,hL,hu⟩ := uniform_control hα h1
  obtain ⟨J,hJ,hg⟩ := uniform_gamma hα h1
  have hd := d₀_pos hα h1
  let N := coefficient α (d₀ α) c C k L J
  have hN : 0 < N := lt_max_of_lt_left (by positivity)
  obtain ⟨ε,hε,hε',he⟩ := choose_thickness h1
    (lt_min (threshold_pos hd hc hC k L) (div_pos (by norm_num : (0:ℝ) < 1/2) hN))
  refine ⟨c,C,k,L,N,ε,hc,hC,hk,hL,hN,hε,hε',?_⟩
  intro F hf r hr hm
  obtain ⟨hb,hs⟩ := le_min_iff.mp (he F.ε ⟨F.small.1,hf⟩)
  have h := hu F (hb.trans (min_le_left _ _)) r hr
  obtain ⟨τ,ht⟩ := spectrum_of_negative F _ h.bounds hm
  refine ⟨τ,ht,fun v hv => ?_⟩
  have het := h.estimates hb hm ht hv
  have he' : coefficient r.α (d₀ α) c C k L J * error α F.ε ≤ 1/2 := by
    rw [hr,mul_comm]
    exact (le_div_iff₀ hN).mp hs
  have hrep := representatives F v r h hv ht het.sizes hm hJ (hg F r hr) he'
  rw [hr] at hrep
  exact ⟨het,hrep⟩

/-- Transfer the explicit ground-state pointwise error of Lemma 2.4(iii)
to the smooth local quotient, including the positive lower bound at both
endpoints. -/
theorem positive_ground (hb : Bounds F (physical r) d c C δ)
    (hm : m F (physical r) < 2*d*(1+r.B)) (hs : 8*δ ≤ d) :
    ∃ (w : H F) (g : ℝ → ℝ), ‖w‖ = 1 ∧ Nonnegative F w ∧
      D F (physical r) w = (m F (physical r) : ℂ) • w ∧ Represents F w g ∧
      ∀ x ∈ plus F, ContDiffAt ℝ ∞ g x ∧ |g x - 1| ≤ 4 * δ / d ∧ 1/2 ≤ g x := by
  obtain ⟨w,q,hw,hn,_,he,hq,_,ha,hb',_,_⟩ := FrozenQuotient.ground_quotient F r hb hm hs
  have hsep (x : ℝ) (hx : x ∈ plus F) : m F (physical r) < (U F (physical r)).value x := by
    refine hm.trans_le (le_trans ?_ (U_lower F _ hb x hx))
    change 2*d*(1+r.B) ≤ 4*d*(1+r.B)
    exact mul_le_mul_of_nonneg_right (by linarith [hb.hd]) (by linarith [r.hB])
  obtain ⟨g,hg,hd⟩ := ground_smooth F r he (hn.mono fun _ hx => hx.2) hsep
  have hcg : ContinuousOn g (plus F) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hu := unique F hg ha hcg hq.continuousOn
  refine ⟨w,g,hw,hn,he,hg,fun x hx => ⟨hd x hx,?_⟩⟩
  rw [hu hx]
  exact ⟨(hb' x hx).1,by linarith only [(abs_le.mp ((hb' x hx).1.trans (hb' x hx).2)).1]⟩

end Signs
end Gsqg.ModeSmooth

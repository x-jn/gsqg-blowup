module

public import Gsqg.Plane.Statement

/-!
# Compact exterior compensation of planar moments

Take repeated differences along a horizontal line. The average of the two
orientations preserves central symmetry. Averaging operators with disjoint
exterior supports then makes the correction small in the uniform norm,
without increasing its Fourier bound. The operators act on the whole real
Schwartz space and do not depend on the profile in a trial family.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped FourierTransform

namespace Gsqg.Plane.MomentCorrection

abbrev Operator := Data →L[ℝ] Data

/-- The translate at displacement `a` acts by `f (x-a)`. -/
def shift (a : E) : Operator := SchwartzMap.compSubConstCLM ℝ a

/-- Iterating the difference gives a continuous real linear operator. -/
def difference (a : E) : ℕ → Operator
  | 0 => ContinuousLinearMap.id ℝ Data
  | n + 1 => difference a n - (shift a).comp (difference a n)

theorem difference_succ (a : E) (n : ℕ) (f : Data) :
    difference a (n + 1) f = difference a n f - shift a (difference a n f) := rfl

theorem integral_exists (k : ℕ × ℕ) (f : Data) :
    Integrable (fun x => monomial k x * f x) := by
  refine (f.integrable_pow_mul volume (k.1 + k.2)).mono' ?_ (Eventually.of_forall fun x => ?_)
  · have h (i : Fin 2) : Continuous (fun x : E => x i) := PiLp.continuous_apply _ _ i
    exact (((h 0).pow k.1).mul ((h 1).pow k.2) |>.mul f.continuous).aestronglyMeasurable
  · simp only [monomial, norm_mul, norm_pow, pow_add]
    gcongr
    · exact PiLp.norm_apply_le x 0
    · exact PiLp.norm_apply_le x 1

/-- Horizontal translation acts triangularly on the actual moment integrals.
All terms of the binomial expansion are integrable. -/
theorem shift_integral {a : E} (ha : a 1 = 0) (f : Data) (p q : ℕ) :
    (∫ x, monomial (p, q) x * shift a f x) =
      ∑ i ∈ Finset.range (p + 1), (a 0 ^ (p - i) * (p.choose i : ℝ)) *
        ∫ x, monomial (i, q) x * f x := by
  rw [← integral_add_right_eq_self (fun x => monomial (p, q) x * shift a f x) a]
  let F (i : ℕ) (x : E) := (a 0 ^ (p - i) * (p.choose i : ℝ)) * (monomial (i, q) x * f x)
  have hi (i : ℕ) : Integrable (F i) := (integral_exists (i, q) f).const_mul _
  calc
    _ = ∫ x, ∑ i ∈ Finset.range (p + 1), F i x := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [shift, SchwartzMap.compSubConstCLM_apply, add_sub_cancel_right, monomial,
        PiLp.add_apply, ha, add_zero, add_pow (x 0), Finset.sum_mul, F]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => hi i)]
      simp only [F, integral_const_mul]

/-- All horizontal orders strictly below the difference order vanish,
uniformly over every vertical order. -/
theorem difference_integral {a : E} (ha : a 1 = 0) (n : ℕ) (f : Data) (p q : ℕ)
    (hp : p < n) : (∫ x, monomial (p, q) x * difference a n f x) = 0 := by
  induction n generalizing p with
  | zero => exact (Nat.not_lt_zero _ hp).elim
  | succ n ih =>
    simp only [difference_succ, sub_apply, mul_sub]
    rw [integral_sub (integral_exists _ _) (integral_exists _ _), shift_integral ha,
      Finset.sum_range_succ]
    have hz : (∑ i ∈ Finset.range p, (a 0 ^ (p - i) * (p.choose i : ℝ)) *
        ∫ x, monomial (i, q) x * difference a n f x) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [ih i (lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.le_of_lt_succ hp)), mul_zero]
    rw [hz]
    simp

theorem difference_moments {a : E} (ha : a 1 = 0) (m : ℕ) (f : Data) :
    Moments m (difference a (m + 1) f) := by
  rintro ⟨p, q⟩ h
  exact ⟨integral_exists _ _, difference_integral ha _ _ _ _ (by dsimp at h; omega)⟩

def average (f g : Data) : Data := (1 / 2 : ℝ) • (f + g)

def blend (A B : Operator) : Operator := (1 / 2 : ℝ) • (A + B)

theorem blend_apply (A B : Operator) (f : Data) : blend A B f = average (A f) (B f) := rfl

theorem average_apply (f g : Data) (x : E) : average f g x = (1 / 2 : ℝ) * (f x + g x) := rfl

theorem average_moments {m : ℕ} {f g : Data} (hf : Moments m f) (hg : Moments m g) :
    Moments m (average f g) := by
  intro k hk
  refine ⟨integral_exists _ _, ?_⟩
  have he (x : E) : monomial k x * average f g x =
      (1 / 2 : ℝ) * (monomial k x * f x + monomial k x * g x) := by
    rw [average_apply]
    ring
  simp only [he]
  rw [integral_const_mul, integral_add (integral_exists _ _) (integral_exists _ _),
    (hf k hk).2, (hg k hk).2]
  simp

theorem difference_neg {f : Data} (hf : Central f) (a : E) (n : ℕ) (x : E) :
    difference a n f (-x) = difference (-a) n f x := by
  induction n generalizing x with
  | zero => exact hf x
  | succ n ih =>
    simp only [difference_succ, sub_apply, shift, SchwartzMap.compSubConstCLM_apply,
      ih x, sub_neg_eq_add, show -x - a = -(x + a) by abel, ih (x + a)]

/-- Each orientation retains an unshifted copy of the profile. -/
def symmetricDifference (a : E) (m : ℕ) : Operator :=
  blend (difference a (m + 1)) (difference (-a) (m + 1))

theorem symmetricDifference_even {f : Data} (hf : Central f) (a : E) (m : ℕ) :
    Central (symmetricDifference a m f) := by
  intro x
  simp only [symmetricDifference, blend_apply, average_apply, difference_neg hf, neg_neg]
  rw [add_comm]

theorem symmetricDifference_moments {a : E} (ha : a 1 = 0) (m : ℕ) (f : Data) :
    Moments m (symmetricDifference a m f) := by
  exact average_moments (difference_moments ha _ _) (difference_moments (a := -a) (by simp [ha]) _ _)

/-- Translation does not change the pointwise modulus of the Fourier transform. -/
theorem shift_fourier (a : E) (f : Data) (ζ : E) :
    ‖(𝓕 (complexify (shift a f))) ζ‖ = ‖(𝓕 (complexify f)) ζ‖ := by
  let F : E → ℂ := complexify f
  have he : (complexify (shift a f) : E → ℂ) = F ∘ (fun x => x + -a) := by
    funext x
    change ((f (x - a) : ℝ) : ℂ) = ((f (x + -a) : ℝ) : ℂ)
    rw [sub_eq_add_neg]
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, he]
  change ‖VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ E)
    (F ∘ (fun x => x + -a)) ζ‖ = ‖VectorFourier.fourierIntegral Real.fourierChar
      volume (innerₗ E) F ζ‖
  rw [VectorFourier.fourierIntegral_comp_add_right, Circle.norm_smul]

/-- A bound with no dependence on the shift or the Sobolev exponent. -/
theorem difference_fourier (a : E) (n : ℕ) (f : Data) (ζ : E) :
    ‖(𝓕 (complexify (difference a n f))) ζ‖ ≤ 2 ^ n * ‖(𝓕 (complexify f)) ζ‖ := by
  induction n with
  | zero =>
    change ‖(𝓕 (complexify f)) ζ‖ ≤ _
    simp
  | succ n ih =>
    have h (u v : Data) : complexify (u - v) = complexify u - complexify v :=
      map_sub (SchwartzMap.postcompCLM Complex.ofRealCLM) u v
    rw [difference_succ, h, FourierTransform.fourier_sub, sub_apply]
    refine (norm_sub_le _ _).trans ?_
    rw [shift_fourier, pow_succ]
    linarith

theorem average_fourier (g h : Data) (ζ : E) :
    ‖(𝓕 (complexify (average g h))) ζ‖ ≤
      (‖(𝓕 (complexify g)) ζ‖ + ‖(𝓕 (complexify h)) ζ‖) / 2 := by
  have he : complexify (average g h) = (1 / 2 : ℝ) • (complexify g + complexify h) := by
    unfold complexify average
    rw [map_smul, map_add]
  rw [he, FourierTransform.fourier_smul, FourierTransform.fourier_add, smul_apply, add_apply,
    norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith [norm_add_le ((𝓕 (complexify g)) ζ) ((𝓕 (complexify h)) ζ)]

theorem symmetricDifference_fourier (a : E) (m : ℕ) (f : Data) (ζ : E) :
    ‖(𝓕 (complexify (symmetricDifference a m f))) ζ‖ ≤
      2 ^ (m + 1) * ‖(𝓕 (complexify f)) ζ‖ := by
  refine (average_fourier (difference a (m + 1) f) (difference (-a) (m + 1) f) ζ).trans ?_
  linarith [difference_fourier a (m + 1) f ζ, difference_fourier (-a) (m + 1) f ζ]

/-- A pointwise Fourier bound transfers smallness of the actual weighted
L² representative. Neither norm is computed by a possibly undefined integral. -/
theorem small_of_fourier_bound {f g : Data} {s ε C : ℝ} (hC : 0 < C)
    (h : ∀ ζ : E, ‖(𝓕 (complexify g)) ζ‖ ≤ C * ‖(𝓕 (complexify f)) ζ‖)
    (hf : Small s ε f) : Small s (C * ε) g := by
  obtain ⟨F, hF, hnorm⟩ := hf
  have hcont : Continuous (weighted s g) := by
    exact (Continuous.rpow_const (by fun_prop) (fun ζ => Or.inl (by positivity))).smul
      (𝓕 (complexify g)).continuous
  have hbound : ∀ᵐ ζ : E, ‖weighted s g ζ‖ ≤ C * ‖F ζ‖ := by
    filter_upwards [hF] with ζ hζ
    rw [hζ, weighted, weighted, norm_smul, norm_smul, mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (h ζ) (norm_nonneg _)
  have hg : MemLp (weighted s g) 2 := by
    apply (Lp.memLp (C • F)).of_le hcont.aestronglyMeasurable
    filter_upwards [Lp.coeFn_smul C F, hbound] with ζ he hζ
    rw [he, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hC]
    exact hζ
  refine ⟨hg.toLp _, hg.coeFn_toLp, lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left hnorm hC)⟩
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hg.coeFn_toLp, hbound] with ζ he hζ
  rw [he]
  exact hζ

/-- An exact support statement in terms of the norm radius. -/
def Confined (r : ℝ) (f : Data) : Prop := ∀ x : E, r < ‖x‖ → f x = 0

theorem Confined.compact {r : ℝ} {f : Data} (hf : Confined r f) : Compact f := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) r) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact le_of_not_gt (fun h => (Function.mem_support.mp hx) (hf x h))

theorem Confined.mono {r t : ℝ} {f : Data} (hf : Confined r f) (hrt : r ≤ t) :
    Confined t f := fun x hx => hf x (hrt.trans_lt hx)

theorem difference_confined {r : ℝ} {f : Data} (hf : Confined r f) (a : E) (n : ℕ) :
    Confined (r + n * ‖a‖) (difference a n f) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero]
    exact hf
  | succ n ih =>
    intro x hx
    rw [Nat.cast_succ, add_mul, one_mul] at hx
    rw [difference_succ, sub_apply, shift, SchwartzMap.compSubConstCLM_apply,
      ih x (by linarith [norm_nonneg a]), ih (x - a) (by linarith [norm_sub_norm_le x a]),
      sub_zero]

/-- A translated copy disappears when the horizontal ray of sample points
misses the support. The strict one-sided inequality is enough at every order. -/
theorem difference_zero {r : ℝ} {f : Data} (hf : Confined r f) (a : E) (n : ℕ)
    (x : E) (hx : ∀ k : ℕ, r < ‖x - (k : ℝ) • a‖) : difference a n f x = 0 := by
  induction n generalizing x with
  | zero => exact hf x (by simpa using hx 0)
  | succ n ih =>
    rw [difference_succ, sub_apply, shift, SchwartzMap.compSubConstCLM_apply, ih x hx, ih, sub_zero]
    intro k
    simpa only [Nat.cast_succ, add_smul, one_smul, sub_add_eq_sub_sub_swap] using hx (k + 1)

theorem difference_core {r : ℝ} {f : Data} (hf : Confined r f) (a : E) (n : ℕ)
    (x : E) (hx : r + ‖x‖ < ‖a‖) : difference a n f x = f x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [difference_succ, sub_apply, shift, SchwartzMap.compSubConstCLM_apply, ih,
      difference_zero hf, sub_zero]
    intro k
    rw [← sub_add_eq_sub_sub_swap, ← one_smul ℝ a, smul_smul, mul_one, ← add_smul]
    have h := norm_sub_norm_le (((k : ℝ) + 1) • a) x
    rw [norm_sub_rev, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (norm_nonneg a)]

open scoped Topology

/-- All derivative bounds below include order zero. -/
def jetBound (f : Data) (k : ℕ) (C : ℝ) : Prop :=
  ∀ x, ‖iteratedFDeriv ℝ k (f : E → ℝ) x‖ ≤ C

theorem average_jet (f g : Data) (k : ℕ) (x : E) :
    iteratedFDeriv ℝ k (average f g : E → ℝ) x =
      (1 / 2 : ℝ) • (iteratedFDeriv ℝ k (f : E → ℝ) x + iteratedFDeriv ℝ k (g : E → ℝ) x) := by
  change iteratedFDeriv ℝ k ((1 / 2 : ℝ) • ((f : E → ℝ) + (g : E → ℝ))) x = _
  have h : ContDiffAt ℝ k ((f : E → ℝ) + (g : E → ℝ)) x :=
    ((f.smooth k).add (g.smooth k)).contDiffAt
  rw [iteratedFDeriv_const_smul_apply h,
    iteratedFDeriv_add_apply (f.smooth _).contDiffAt (g.smooth _).contDiffAt]

theorem sub_jet (f g : Data) (k : ℕ) (x : E) :
    iteratedFDeriv ℝ k ((f - g : Data) : E → ℝ) x =
      iteratedFDeriv ℝ k (f : E → ℝ) x - iteratedFDeriv ℝ k (g : E → ℝ) x :=
  iteratedFDeriv_sub_apply (f.smooth _).contDiffAt (g.smooth _).contDiffAt

theorem shift_jet (f : Data) (a : E) (k : ℕ) (x : E) :
    iteratedFDeriv ℝ k (shift a f : E → ℝ) x = iteratedFDeriv ℝ k (f : E → ℝ) (x - a) :=
  iteratedFDeriv_comp_sub (f := (f : E → ℝ)) k a x

theorem difference_jet {f : Data} {k : ℕ} {C : ℝ} (hf : jetBound f k C) (a : E) (n : ℕ) :
    jetBound (difference a n f) k (2 ^ n * C) := by
  induction n with
  | zero =>
    rw [pow_zero, one_mul]
    exact hf
  | succ n ih =>
    intro x
    rw [difference_succ, sub_jet, shift_jet, pow_succ]
    exact (norm_sub_le _ _).trans (by linarith [ih x, ih (x - a)])

theorem average_jet_bound {f g : Data} {k : ℕ} {C : ℝ}
    (hf : jetBound f k C) (hg : jetBound g k C) : jetBound (average f g) k C := by
  intro x
  rw [average_jet, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (hf x) (hg x)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans (by linarith)

theorem symmetricDifference_jet {f : Data} {k : ℕ} {C : ℝ} (hf : jetBound f k C)
    (a : E) (m : ℕ) :
    jetBound (symmetricDifference a m f - f) k ((2 ^ (m + 1) + 1) * C) := by
  have hb : jetBound (symmetricDifference a m f) k (2 ^ (m + 1) * C) :=
    average_jet_bound (difference_jet hf a (m + 1)) (difference_jet hf (-a) (m + 1))
  intro x
  rw [sub_jet]
  exact (norm_sub_le _ _).trans (by linarith [hb x, hf x])

/-- If the two corrections have separated supports, at each point the jets
of at least one of them vanish. The average gains a factor of two at all orders. -/
theorem average_disjoint {f g h : Data} {k : ℕ} {C S R : ℝ} (hSR : S < R)
    (hg : Confined S g) (hf : Confined S f)
    (hh : ∀ x : E, ‖x‖ ≤ R → h x = f x)
    (hgf : jetBound (g - f) k C) (hhf : jetBound (h - f) k C) :
    jetBound (average g h - f) k (C / 2) := by
  have hav : average g h - f = average (g - f) (h - f) := by
    ext x
    simp only [sub_apply, average_apply]
    ring
  intro x
  rw [hav, average_jet, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rcases lt_or_ge S ‖x‖ with hx | hx
  · have he : (g : E → ℝ) =ᶠ[𝓝 x] (f : E → ℝ) := by
      filter_upwards [continuousAt_id.norm.eventually (eventually_gt_nhds hx)] with y hy
      exact (hg y hy).trans (hf y hy).symm
    rw [sub_jet g, (he.iteratedFDeriv ℝ k).eq_of_nhds, sub_self, zero_add]
    linarith [hhf x]
  · have he : (h : E → ℝ) =ᶠ[𝓝 x] (f : E → ℝ) := by
      filter_upwards [continuousAt_id.norm.eventually (eventually_lt_nhds (hx.trans_lt hSR))]
        with y hy
      exact hh y (le_of_lt hy)
    rw [sub_jet h, (he.iteratedFDeriv ℝ k).eq_of_nhds, sub_self, add_zero]
    linarith [hgf x]

/-- The input radius is `r`, the unchanged core radius is `R`, and the
output radius is `S`. All four assertions concern a single operator. -/
def Bounds (m : ℕ) (r R S δ : ℝ) (A : Operator) : Prop :=
  (∀ f : Data, Moments m (A f)) ∧
  (∀ f : Data, Central f → Central (A f)) ∧
  (∀ f : Data, ∀ ζ : E, ‖(𝓕 (complexify (A f))) ζ‖ ≤
    2 ^ (m + 1) * ‖(𝓕 (complexify f)) ζ‖) ∧
  ∀ f : Data, Confined r f → Confined S (A f) ∧
    (∀ x : E, ‖x‖ ≤ R → A f x = f x) ∧
    ∀ k : ℕ, ∀ C : ℝ, jetBound f k C → jetBound (A f - f) k (δ * C)

theorem base_bounds (m : ℕ) (r R : ℝ) :
    ∃ S : ℝ, R < S ∧ ∃ A : Operator, Bounds m r R S (2 ^ (m + 1) + 1) A := by
  let a : E := !₂[r + R + 1, 0]
  have ha : a 1 = 0 := rfl
  have hlen : r + R < ‖a‖ := by
    have h : r + R + 1 ≤ ‖a‖ :=
      (le_abs_self (a 0)).trans ((Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le a 0))
    linarith
  let S := max (R + 1) (r + (↑(m + 1) : ℝ) * ‖a‖)
  refine ⟨S, lt_of_lt_of_le (by linarith : R < R + 1) (le_max_left _ _), symmetricDifference a m,
    symmetricDifference_moments ha m, fun _ hf => symmetricDifference_even hf _ _,
    symmetricDifference_fourier a m, ?_⟩
  intro f hf
  refine ⟨?_, ?_, fun _ _ h => symmetricDifference_jet h _ _⟩
  · intro x hx
    have hx' := lt_of_le_of_lt (le_max_right _ _) hx
    rw [symmetricDifference, blend_apply, average_apply, difference_confined hf a (m + 1) x hx',
      difference_confined hf (-a) (m + 1) x (by rwa [norm_neg]), add_zero, mul_zero]
  · intro x hx
    have hx' : r + ‖x‖ < ‖a‖ := by linarith
    rw [symmetricDifference, blend_apply, average_apply, difference_core hf a _ x hx',
      difference_core hf (-a) _ x (by rwa [norm_neg])]
    ring

theorem blend_bounds {m : ℕ} {r R S T U δ : ℝ} {A B : Operator}
    (hr : r ≤ S) (hR : R ≤ T) (hST : S < T) (hSU : S ≤ U)
    (hA : Bounds m r R S δ A) (hB : Bounds m r T U δ B) :
    Bounds m r R U (δ / 2) (blend A B) := by
  obtain ⟨ma, ea, fa, ca⟩ := hA
  obtain ⟨mb, eb, fb, cb⟩ := hB
  refine ⟨fun f => average_moments (ma f) (mb f), ?_, ?_, ?_⟩
  · intro f hf x
    rw [blend_apply, average_apply, ea f hf x, eb f hf x, average_apply]
  · intro f ζ
    rw [blend_apply]
    refine (average_fourier _ _ _).trans ?_
    linarith [fa f ζ, fb f ζ]
  · intro f hf
    obtain ⟨sa, ga, da⟩ := ca f hf
    obtain ⟨sb, gb, db⟩ := cb f hf
    rw [blend_apply]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rw [average_apply, sa x (hSU.trans_lt hx), sb x hx, add_zero, mul_zero]
    · intro x hx
      rw [average_apply, ga x hx, gb x (hx.trans hR)]
      ring
    · intro k C h
      rw [div_mul_eq_mul_div]
      exact average_disjoint hST sa (hf.mono hr) gb (da k C h) (db k C h)

theorem dyadic_bounds (m : ℕ) (r : ℝ) (n : ℕ) (R : ℝ) (hR : r ≤ R) :
    ∃ S : ℝ, R < S ∧ ∃ A : Operator,
      Bounds m r R S ((1 / 2 : ℝ) ^ n * (2 ^ (m + 1) + 1)) A := by
  induction n generalizing R with
  | zero =>
    rw [pow_zero, one_mul]
    exact base_bounds m r R
  | succ n ih =>
    obtain ⟨S, hS, A, ha⟩ := ih R hR
    obtain ⟨T, hT, B, hb⟩ := ih (S + 1) (by linarith)
    refine ⟨T, by linarith, blend A B, ?_⟩
    rw [show (1 / 2 : ℝ) ^ (n + 1) * (2 ^ (m + 1) + 1) =
      ((1 / 2 : ℝ) ^ n * (2 ^ (m + 1) + 1)) / 2 by ring]
    exact blend_bounds (by linarith) (by linarith) (by linarith) (by linarith) ha hb

end Gsqg.Plane.MomentCorrection

namespace Gsqg.Plane

open MomentCorrection

/-- A single continuous real linear operator works for every input
supported in the closed ball of radius `r`. Its output agrees with the
input throughout the larger prescribed ball, has all moments through
order `m` zero, and has a common compact support. The added exterior
correction can be made arbitrarily small in every unweighted derivative
norm simultaneously. The cost in any `H^s` norm is at most `2^(m+1)`.

This is a statement about the data. It makes no assertion that adding
the exterior term to a fixed datum would preserve its lifespan. -/
theorem exterior_moment_operator (m : ℕ) (r R : ℝ) {δ : ℝ} (hr : r ≤ R) (hδ : 0 < δ) :
    ∃ S : ℝ, R < S ∧ ∃ A : Data →L[ℝ] Data,
      (∀ f : Data, Moments m (A f)) ∧
      (∀ f : Data, Central f → Central (A f)) ∧
      (∀ f : Data, ∀ s ε : ℝ, Small s ε f → Small s (2 ^ (m + 1) * ε) (A f)) ∧
      ∀ f : Data, (∀ x : E, r < ‖x‖ → f x = 0) →
        Compact (A f) ∧ (∀ x : E, S < ‖x‖ → A f x = 0) ∧
        (∀ x : E, ‖x‖ ≤ R → A f x = f x) ∧
        ∀ k : ℕ, ∀ x : E, ‖iteratedFDeriv ℝ k ((A f - f : Data) : E → ℝ) x‖ ≤
          δ * (SchwartzMap.seminorm ℝ 0 k) f := by
  have hc : 0 < (2 : ℝ) ^ (m + 1) + 1 := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hδ hc)
    (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨S, hS, A, hm, he, hF, hb⟩ := dyadic_bounds m r n R hr
  refine ⟨S, hS, A, hm, he, fun f _ _ hf =>
    small_of_fourier_bound (by positivity) (hF f) hf, ?_⟩
  intro f hf
  obtain ⟨hs, ha, hbound⟩ := hb f hf
  refine ⟨hs.compact, hs, ha, ?_⟩
  intro k x
  exact (hbound k _ (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ f k) x).trans
    (mul_le_mul_of_nonneg_right ((lt_div_iff₀ hc).mp hn).le (apply_nonneg _ _))

/-- A compact input can be compensated outside any prescribed ball.
Every property here is measured on the same resulting Schwartz function. -/
theorem compact_moment_extension (m : ℕ) (R : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (f : Data) (hf : Compact f) :
    ∃ g : Data, Compact g ∧ Moments m g ∧ (Central f → Central g) ∧
      (∀ x : E, ‖x‖ ≤ R → g x = f x) ∧
      (∀ s ε : ℝ, Small s ε f → Small s (2 ^ (m + 1) * ε) g) ∧
      ∀ k : ℕ, ∀ x : E, ‖iteratedFDeriv ℝ k ((g - f : Data) : E → ℝ) x‖ ≤
        δ * (SchwartzMap.seminorm ℝ 0 k) f := by
  obtain ⟨r, hr⟩ := (HasCompactSupport.isCompact hf).isBounded.subset_closedBall (0 : E)
  have hconf : Confined r f := by
    intro x hx
    by_contra h
    have hx' := hr (subset_tsupport (f : E → ℝ) (Function.mem_support.mpr h))
    rw [Metric.mem_closedBall, dist_zero_right] at hx'
    exact hx.not_ge hx'
  obtain ⟨S, _, A, hm, he, hs, ha⟩ :=
    exterior_moment_operator m r (max r R) (le_max_left _ _) hδ
  obtain ⟨hc, _, hcore, hj⟩ := ha f hconf
  exact ⟨A f, hc, hm f, he f, fun x hx => hcore x (hx.trans (le_max_right _ _)), hs f, hj⟩

end Gsqg.Plane

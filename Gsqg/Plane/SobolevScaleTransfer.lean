module

public import Gsqg.Plane.Amplitude
public import Gsqg.Plane.Sobolev
public import Gsqg.Plane.SobolevScale

/-!
# Dilation of planar solutions with a prescribed background

At speed N and length δ, scaling the entire inner initial value
`background α N hδ f + q` yields `f + perturb α N hδ q`. The inner
lifespan hypothesis below concerns this sum throughout. The reductions to
B and C explicitly retain the unsolved continuation problem for the inner
families. Each admissible inner perturbation obeys the required constraints
before the witness from noncontinuation is selected.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace Gsqg.Plane.Spatial

variable {α P N δ s r τ ε C c K : ℝ} {p : Bool} {f q : Data}

/-- Inner background corresponding to the fixed physical background f. -/
def background (α N : ℝ) (hδ : 0 < δ) : Data →L[ℝ] Data :=
  N⁻¹ • scalar α (inv_pos.mpr hδ)

/-- Return a profile to physical coordinates. -/
def perturb (α N : ℝ) (hδ : 0 < δ) : Data →L[ℝ] Data :=
  N • scalar α hδ

theorem background_apply (α : ℝ) (hN : 0 < N) (hδ : 0 < δ) (f : Data) (x : E) :
    background α N hδ f x = f (δ • x) / (N * δ ^ α) := by
  change N⁻¹ * (δ⁻¹ ^ α * f (δ⁻¹⁻¹ • x)) = _
  rw [inv_inv, Real.inv_rpow hδ.le]
  field_simp

theorem perturb_apply (α N : ℝ) (hδ : 0 < δ) (q : Data) (x : E) :
    perturb α N hδ q x = N * δ ^ α * q (δ⁻¹ • x) := by
  change N * (δ ^ α * q (δ⁻¹ • x)) = _
  rw [mul_assoc]

theorem restore (α : ℝ) (hN : 0 < N) (hδ : 0 < δ) (f q : Data) :
    N • scalar α hδ (background α N hδ f + q) = f + perturb α N hδ q := by
  change N • scalar α hδ (N⁻¹ • scalar α (inv_pos.mpr hδ) f + q) =
    f + N • scalar α hδ q
  rw [map_add, map_smul, scalar_inverse' hδ, smul_add, smul_inv_smul₀ hN.ne']

/-- The actual rescaled velocity of the inner background. -/
def backgroundVelocity (N δ : ℝ) (v : E → E) : E → E := N⁻¹ • vector δ⁻¹ v

theorem background_law (N : ℝ) (hδ : 0 < δ) {v : E → E} (hv : Law α f v) :
    Law α (background α N hδ f) (backgroundVelocity N δ v) := by
  exact Amplitude.law_smul N⁻¹ (law (inv_pos.mpr hδ) hv)

/-- All spatial jets of a dilated field are computed as multilinear maps.
In particular this also controls the operator norm with constant one. -/
theorem normalized_jet {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hN : 0 < N) (hδ : 0 < δ) {g v : E → F} (k : ℕ) (hv : ContDiff ℝ k v)
    (hg : ∀ x, g x = (N * δ ^ α)⁻¹ • v (δ • x)) (x : E) :
    iteratedFDeriv ℝ k g x = (δ ^ ((k : ℝ) - α) / N) • iteratedFDeriv ℝ k v (δ • x) := by
  let L : E →L[ℝ] E := δ • ContinuousLinearMap.id ℝ E
  have hs : ContDiff ℝ k (v ∘ L) := hv.comp L.contDiff
  have he : g = (N * δ ^ α)⁻¹ • (v ∘ L) := funext hg
  rw [he, iteratedFDeriv_const_smul_apply hs.contDiffAt,
    L.iteratedFDeriv_comp_right hv _ le_rfl]
  apply ContinuousMultilinearMap.ext
  intro m
  rw [smul_apply, smul_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hmul := (iteratedFDeriv ℝ k v (δ • x)).map_smul_univ (fun _ => δ) m
  change (N * δ ^ α)⁻¹ • (iteratedFDeriv ℝ k v (δ • x) (fun i => δ • m i)) = _
  rw [hmul, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_smul,
    Real.rpow_sub hδ, Real.rpow_natCast]
  congr 1
  field_simp

theorem background_jet (α : ℝ) (hN : 0 < N) (hδ : 0 < δ) (f : Data) (k : ℕ) (x : E) :
    iteratedFDeriv ℝ k (background α N hδ f : E → ℝ) x =
      (δ ^ ((k : ℝ) - α) / N) • iteratedFDeriv ℝ k (f : E → ℝ) (δ • x) := by
  exact normalized_jet hN hδ k (f.smooth k)
    (fun y => by rw [background_apply α hN, smul_eq_mul, div_eq_inv_mul]) x

/-- All positive-order derivatives through an arbitrary fixed order vanish
uniformly as the length shrinks. The zero-order constant is retained. -/
theorem background_jets_small (hu : α < 1) (hε : 0 < ε) (f : Data) (m : ℕ) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ k ∈ Finset.Icc 1 m, ∀ N : ℝ, 1 ≤ N →
      ∀ hδ : 0 < δ, ∀ x : E, ‖iteratedFDeriv ℝ k (background α N hδ f : E → ℝ) x‖ < ε := by
  apply (eventually_all_finset _).mpr
  intro k hk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  have hp := sub_pos.mpr (hu.trans_le hk')
  obtain ⟨C, _, hC⟩ := f.decay 0 k
  simp only [pow_zero, one_mul] at hC
  have hzero : Tendsto (fun δ : ℝ => δ ^ ((k : ℝ) - α) * C) (𝓝 0) (𝓝 0) := by
    have hpow := (Real.continuousAt_rpow_const 0 _ (Or.inr hp.le)).tendsto
    simpa only [Real.zero_rpow hp.ne', zero_mul] using hpow.mul_const C
  filter_upwards [(hzero.eventually_lt_const hε).filter_mono nhdsWithin_le_nhds] with δ he
  intro N hN hd x
  have hpos := one_pos.trans_le hN
  rw [background_jet α hpos, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul (div_le_self (by positivity) hN) (hC _) (norm_nonneg _)
    (by positivity)).trans_lt he

/-- Small scalar oscillation on every fixed ball, after subtracting the
value at any chosen center. The Lipschitz bound is global. -/
theorem background_increment (hu : α < 1) (hε : 0 < ε) (f : Data) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ N : ℝ, 1 ≤ N → ∀ hδ : 0 < δ, ∀ x y : E,
      ‖background α N hδ f y - background α N hδ f x‖ ≤ ε * ‖y - x‖ := by
  filter_upwards [background_jets_small hu hε f 1] with δ h
  intro N hN hd x y
  have hb := h 1 (by simp) N hN hd
  simp only [norm_iteratedFDeriv_one] at hb
  exact (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (background α N hd f).differentiable z) (fun z _ => (hb z).le)
    (mem_univ _) (mem_univ _)

theorem backgroundVelocity_jet (hN : 0 < N) (hδ : 0 < δ) {v : E → E}
    (k : ℕ) (hv : ContDiff ℝ k v) (x : E) :
    iteratedFDeriv ℝ k (backgroundVelocity N δ v) x =
      (δ ^ ((k : ℝ) - 1) / N) • iteratedFDeriv ℝ k v (δ • x) := by
  apply normalized_jet hN hδ k hv _ x
  intro y
  simp only [backgroundVelocity, vector, Pi.smul_apply, inv_inv, smul_smul,
    Real.rpow_one, mul_inv]

/-- The centered initial velocity is controlled by the speed N. The
possibly large constant velocity is eliminated by taking differences.
The same constant works on every ball whose physical image lies inside
the unit ball, independently of the chosen length. -/
theorem backgroundVelocity_increment {v : E → E} (hv : ContDiff ℝ 1 v) :
    ∃ B : ℝ, 0 < B ∧ ∀ N δ R : ℝ, 0 < N → 0 < δ → δ * R ≤ 1 →
      ∀ x y : E, ‖x‖ ≤ R → ‖y‖ ≤ R →
        ‖backgroundVelocity N δ v y - backgroundVelocity N δ v x‖ ≤ B / N * ‖y - x‖ := by
  obtain ⟨M, hb⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
    (hv.continuous_fderiv one_ne_zero).continuousOn
  let B := max M 1
  have hB : 0 < B := one_pos.trans_le (le_max_right _ _)
  refine ⟨B, hB, ?_⟩
  intro N δ R hN hd hR x y hx hy
  have hdiff : Differentiable ℝ (backgroundVelocity N δ v) := by
    have h := (hv.differentiable one_ne_zero).comp (differentiable_id.const_smul δ⁻¹⁻¹)
    exact (h.const_smul δ⁻¹).const_smul N⁻¹
  have hbd (z : E) (hz : z ∈ Metric.closedBall 0 R) :
      ‖fderiv ℝ (backgroundVelocity N δ v) z‖ ≤ B / N := by
    have hz' : δ • z ∈ Metric.closedBall (0 : E) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right] at hz ⊢
      rw [norm_smul, Real.norm_of_nonneg hd.le]
      exact (mul_le_mul_of_nonneg_left hz hd.le).trans hR
    rw [← norm_iteratedFDeriv_one, backgroundVelocity_jet hN hd 1 hv, norm_smul,
      Nat.cast_one, sub_self, Real.rpow_zero, Real.norm_of_nonneg (by positivity),
      norm_iteratedFDeriv_one, one_div, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right ((hb _ hz').trans (le_max_left _ _)) hN.le
  exact (convex_closedBall 0 R).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hdiff z) hbd (by simpa only [Metric.mem_closedBall, dist_zero_right] using hx)
    (by simpa only [Metric.mem_closedBall, dist_zero_right] using hy)

/-- Addition in the convolution law preserves absolute convergence. -/
theorem law_add {u v : E → E} (hu : Law α f u) (hv : Law α q v) :
    Law α (f + q) (u + v) := by
  intro x
  obtain ⟨hi, he⟩ := hu x
  obtain ⟨hj, hf⟩ := hv x
  simp only [add_apply, add_smul, Pi.add_apply]
  exact ⟨hi.add hj, by rw [integral_add hi hj, he, hf]⟩

/-- The advective term in the frame moving with the velocity at zero. -/
def centeredTransport (f : Data) (u : E → E) (x : E) : ℝ :=
  fderiv ℝ (f : E → ℝ) x (u x - u 0)

/-- Both cross terms and the background's self-transport are retained. -/
theorem interaction_bound {u v : E → E} {x : E} {η : ℝ}
    (hf : ‖fderiv ℝ (f : E → ℝ) x‖ ≤ η) (hu : ‖u x - u 0‖ ≤ η * ‖x‖)
    (hq : ‖fderiv ℝ (q : E → ℝ) x‖ ≤ C) (hv : ‖v x - v 0‖ ≤ C * ‖x‖) :
    ‖centeredTransport (f + q) (u + v) x - centeredTransport q v x‖ ≤
      η * (η + 2 * C) * ‖x‖ := by
  have hadd : fderiv ℝ ((f + q : Data) : E → ℝ) x =
      fderiv ℝ (f : E → ℝ) x + fderiv ℝ (q : E → ℝ) x :=
    fderiv_add (f.differentiable x) (q.differentiable x)
  have hpair (a : E →L[ℝ] ℝ) (b : E) {A B : ℝ}
      (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) : ‖a b‖ ≤ A * B :=
    (a.le_opNorm b).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))
  have h₁ := hpair _ _ hf hu
  have h₂ := hpair _ _ hf hv
  have h₃ := hpair _ _ hq hu
  unfold centeredTransport
  rw [hadd, Pi.add_apply, Pi.add_apply,
    show u x + v x - (u 0 + v 0) = (u x - u 0) + (v x - v 0) by abel,
    add_apply, map_add, map_add, ← add_assoc, add_sub_cancel_right]
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃).trans_eq (by ring))

/-- Uniform interaction estimate at the initial time. The speed is
chosen before the length. For every trial profile the exact velocity of
the sum is used. No control of the subsequent evolution is presumed. -/
theorem trial_interaction {u : E → E} (hu : α < 1) (hlaw : Law α f u)
    (hsmooth : ContDiff ℝ 1 u) (hε : 0 < ε) (hC : 0 ≤ C) (R : ℝ) :
    ∀ᶠ N : ℝ in atTop, ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ hd : 0 < δ,
      ∀ (q : Data) (v : E → E), Law α q v →
        Law α (background α N hd f + q) (backgroundVelocity N δ u + v) ∧
        ∀ x : E, ‖x‖ ≤ R → ‖fderiv ℝ (q : E → ℝ) x‖ ≤ C → ‖v x - v 0‖ ≤ C * ‖x‖ →
          ‖centeredTransport (background α N hd f + q) (backgroundVelocity N δ u + v) x -
            centeredTransport q v x‖ ≤ ε * ‖x‖ := by
  let η := min 1 (ε / (1 + 2 * C))
  have hden : 0 < 1 + 2 * C := by positivity
  have hη : 0 < η := lt_min one_pos (div_pos hε hden)
  have hηε : η * (η + 2 * C) ≤ ε :=
    (mul_le_mul_of_nonneg_left (add_le_add_left (min_le_left 1 _) _) hη.le).trans
      ((le_div_iff₀ hden).mp (min_le_right _ _))
  obtain ⟨B, -, hB⟩ := backgroundVelocity_increment hsmooth
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (B / η)] with N hN hN'
  have hN0 := one_pos.trans_le hN
  have hrate : B / N ≤ η := (div_le_iff₀ hN0).mpr
    (by rw [mul_comm]; exact (div_le_iff₀ hη).mp hN')
  have hlim : Tendsto (fun δ : ℝ => δ * R) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq, zero_mul] using (tendsto_id (α := ℝ) (x := 𝓝 0)).mul_const R
  filter_upwards [background_jets_small hu hη f 1,
    (hlim.eventually_lt_const one_pos).filter_mono nhdsWithin_le_nhds] with δ hgrad hδR
  intro hd q v hv
  refine ⟨law_add (background_law N hd hlaw) hv, ?_⟩
  intro x hx hq hv'
  have hg := hgrad 1 (by simp) N hN hd x
  rw [norm_iteratedFDeriv_one] at hg
  have hz : ‖(0 : E)‖ ≤ R := by rw [norm_zero]; exact (norm_nonneg x).trans hx
  have hb := hB N δ R hN0 hd hδR.le 0 x hz hx
  rw [sub_zero] at hb
  exact (interaction_bound hg.le
    (hb.trans (mul_le_mul_of_nonneg_right hrate (norm_nonneg _))) hq hv').trans
      (mul_le_mul_of_nonneg_right hηε (norm_nonneg _))

/-- Exact lifespan formula for the full initial value. -/
theorem lifetime_restore (α : ℝ) (hN : 0 < N) (hδ : 0 < δ) (f q : Data) :
    lifetime α (f + perturb α N hδ q) =
      lifetime α (background α N hδ f + q) / ENNReal.ofReal N := by
  rw [← restore α hN hδ, Amplitude.lifetime_smul hN, lifetime_scale]

theorem short_restore (hN : 0 < N) (hδ : 0 < δ) :
    Short α τ (f + perturb α N hδ q) ↔ Short α (τ * N) (background α N hδ f + q) := by
  rw [← restore α hN hδ, Amplitude.short_iff hN, short_iff]

theorem existsThrough_restore (hN : 0 < N) (hδ : 0 < δ) :
    ExistsThrough α (f + perturb α N hδ q) τ ↔
      ExistsThrough α (background α N hδ f + q) (τ * N) := by
  rw [← restore α hN hδ, Amplitude.existsThrough_iff hN, existsThrough_iff]

/-- Exact spatial scaling of the whole-plane supremum of the gradient. -/
theorem gradSup_scale (hδ : 0 < δ) (α : ℝ) (f : Data) :
    Amplitude.gradSup (scalar α hδ f) =
      ENNReal.ofReal (δ ^ (α - 1)) * Amplitude.gradSup f := by
  have hsurj : Function.Surjective (fun x : E => δ⁻¹ • x) :=
    fun y => ⟨δ • y, inv_smul_smul₀ hδ.ne' y⟩
  have he (x : E) : ‖fderiv ℝ (scalar α hδ f : E → ℝ) x‖ =
      δ ^ (α - 1) * ‖fderiv ℝ (f : E → ℝ) (δ⁻¹ • x)‖ := by
    change ‖fderiv ℝ (δ ^ α • (fun y : E => f (δ⁻¹ • y))) x‖ = _
    rw [fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul, norm_smul, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg hδ.le _), Real.norm_of_nonneg (inv_pos.mpr hδ).le,
      Real.rpow_sub_one hδ.ne', div_eq_mul_inv, mul_assoc]
  unfold Amplitude.gradSup
  simp only [he, ENNReal.ofReal_mul (Real.rpow_nonneg hδ.le _), ← ENNReal.mul_iSup]
  rw [hsurj.iSup_comp (fun y : E => ENNReal.ofReal ‖fderiv ℝ (f : E → ℝ) y‖)]

/-- The gradient integral retains a spatial factor after time acceleration.
The equality includes divergent integrals. -/
theorem gradIntegral_scale (hδ : 0 < δ) (hN : 0 < N) (α : ℝ) (θ : ScalarPath) (T : ℝ) :
    (∫⁻ t in Ico 0 (T / N), Amplitude.gradSup (perturb α N hδ (θ (N * t)))) =
      ENNReal.ofReal (δ ^ (α - 1)) * ∫⁻ t in Ico 0 T, Amplitude.gradSup (θ t) := by
  have h := Amplitude.gradIntegral_scale hN (fun t => scalar α hδ (θ t)) T
  simp only [gradSup_scale] at h
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h
  exact h

/-- Preservation of divergence is separate from proving divergence for an
actual finite-lifespan path. No continuation criterion is used here. -/
theorem gradIntegral_top_iff (hδ : 0 < δ) (hN : 0 < N) (α : ℝ) (θ : ScalarPath) (T : ℝ) :
    (∫⁻ t in Ico 0 (T / N), Amplitude.gradSup (perturb α N hδ (θ (N * t)))) = ⊤ ↔
      (∫⁻ t in Ico 0 T, Amplitude.gradSup (θ t)) = ⊤ := by
  rw [gradIntegral_scale hδ hN, ENNReal.mul_eq_top]
  simp [ENNReal.ofReal_ne_top, (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hδ (α - 1))).ne']

/-- A uniform bound in one higher order works at every lower order. -/
theorem small_lower_order {s' : ℝ} (hs : s ≤ s') (hq : Small s' C q) : Small s C q := by
  apply small_iff.mpr
  refine lt_of_le_of_lt ?_ (small_iff.mp hq)
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hsMap_represents s q, hsMap_represents s' q] with x h₁ h₂
  rw [h₁, h₂]
  unfold weighted
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg _))
      (div_le_div_of_nonneg_right hs zero_le_two)) (norm_nonneg _)

/-- Compactness in the Schwartz topology supplies the same H² bound for
the whole family, including profiles at exceptional scales. -/
theorem compact_uniform {Q : Set Data} (hQ : IsCompact Q) :
    ∃ C : ℝ, 0 < C ∧ ∀ q ∈ Q, Small 2 C q := by
  obtain ⟨B, hB⟩ := hQ.exists_bound_of_continuousOn (hsMap 2).continuous.continuousOn
  refine ⟨max B 0 + 1, by positivity, fun q hq => small_iff.mpr ?_⟩
  exact (hB q hq).trans_lt ((le_max_left B 0).trans_lt (lt_add_one _))

theorem support_shrink {R : ℝ} (hδ : 0 < δ) (hR : tsupport (q : E → ℝ) ⊆ Metric.ball 0 R)
    (hr : R * δ < r) (A : ℝ) :
    tsupport (concentrate A hδ q : E → ℝ) ⊆ Metric.ball 0 r := by
  have hs : Function.support (concentrate A hδ q : E → ℝ) ⊆ Metric.closedBall 0 (R * δ) := by
    intro x hx
    have hq : q (δ⁻¹ • x) ≠ 0 := by
      intro eq
      exact hx (by rw [concentrate_apply, eq, mul_zero])
    have hxr := hR (subset_tsupport _ hq)
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hδ).le,
      ← div_eq_inv_mul] at hxr
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ((div_lt_iff₀ hδ).mp hxr).le
  exact (closure_minimal hs Metric.isClosed_closedBall).trans (Metric.closedBall_subset_ball hr)

/-- Any prescribed lifetime supplied by A can also be attained with
arbitrarily small support and arbitrarily small subcritical H^s norm. -/
theorem small_peak_of_A (h : AStatement) (hα : 0 < α) (hu : α < 1) (hP : 0 < P)
    (hs : s < 1 + α) (hε : 0 < ε) (hr : 0 < r) :
    ∃ g : Data, Peak g ∧ tsupport (g : E → ℝ) ⊆ Metric.ball 0 r ∧ Small s ε g ∧
      lifetime α g = ENNReal.ofReal P ∧ ∃ θ u, Maximal α g θ u := by
  obtain ⟨q, hq, htime, θ, u, hm⟩ := h α hα hu P hP
  have hcompact : IsCompact (tsupport (q : E → ℝ)) := hq.compact
  obtain ⟨R, hR⟩ := hcompact.isBounded.subset_ball 0
  obtain ⟨C, -, hC⟩ := compact_uniform (isCompact_singleton (x := q))
  have hsmall : Small (max s 0) C q :=
    small_lower_order (max_le (by linarith) (by norm_num)) (hC q (mem_singleton _))
  have ht : Tendsto (fun δ : ℝ => R * δ) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq, mul_zero] using (tendsto_id (α := ℝ) (x := 𝓝 0)).const_mul R
  obtain ⟨δ, ⟨hd, -, hall⟩, hδR⟩ :=
    ((concentration_eventually hα hs one_pos hε one_pos C 1).and
      ((ht.eventually_lt_const hr).filter_mono nhdsWithin_le_nhds)).exists
  have he (x : E) : scalar α hd q x = 1 * δ ^ α * q (δ⁻¹ • x) := by
    rw [one_mul, scalar_apply]
  exact ⟨scalar α hd q, peak hq (Real.rpow_pos_of_pos hd α) hd (scalar_apply α hd q),
    support_shrink hd hR hδR _, (hall q _ he hsmall).1, (lifetime_scale hd α q).trans htime,
    _, _, maximal hd hm⟩

/-- A strict short-lifetime consequence, with no moment or gap constraint. -/
theorem short_peak_of_A (h : AStatement) (hα : 0 < α) (hu : α < 1) (hτ : 0 < τ)
    (hs : s < 1 + α) (hε : 0 < ε) (hr : 0 < r) :
    ∃ g : Data, Peak g ∧ tsupport (g : E → ℝ) ⊆ Metric.ball 0 r ∧
      Small s ε g ∧ Short α τ g := by
  obtain ⟨g, hg, hloc, hsm, ht, hm⟩ :=
    small_peak_of_A h hα hu (half_pos hτ) hs hε hr
  exact ⟨g, hg, hloc, hsm, ht.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hτ).mpr (half_lt_self hτ)), hm⟩

/-- Uniform control before choosing any profile or ruling out continuation.
The same threshold works for all data with the indicated fixed H² bound. -/
theorem uniform_trials (hα : 0 < α) (hu : α < 1) (hs : s < 1 + α)
    (hN : 0 < N) (hε : 0 < ε) (hc : 0 < c) (C K : ℝ) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ hδ : 0 < δ, ∀ q : Data, Small 2 C q →
      Small s ε (perturb α N hδ q) ∧
      (Gap c q → Gap K (perturb α N hδ q)) ∧
      (Compact q → Compact (perturb α N hδ q)) ∧
      (∀ m, Moments m q → Moments m (perturb α N hδ q)) ∧
      (∀ sym, Parity sym q → Parity sym (perturb α N hδ q)) := by
  filter_upwards [concentration_eventually hα hs hN hε hc C K] with δ hδ
  intro hd q hq
  exact hδ.2.2 q _ (perturb_apply α N hd q)
    (small_lower_order (max_le (by linarith) (by norm_num)) hq)

/-- Conditional transfer of the contradiction over an entire class X.
A common inner horizon T is fixed before increasing N. The spectral
radius c and the H² bound C can depend on N, and X can also depend on δ.
The assumption on the PDE is stated for the actual inner data. -/
theorem transfer (hα : 0 < α) (hu : α < 1) (hs : s < 1 + α)
    (hε : 0 < ε) (hτ : 0 < τ) (K : ℝ) (Q : ℝ → Data → Prop)
    (hinner : ∃ T : ℝ, 0 < T ∧ ∃ᶠ N : ℝ in atTop,
      ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ᶠ δ : ℝ in 𝓝[>] 0,
        ∃ hδ : 0 < δ, ∃ X : Set Data,
          (∀ q ∈ X, Parity p q ∧ Q c q ∧ Small 2 C q ∧
            ∃ θ u, Maximal α (background α N hδ f + q) θ u) ∧
          ¬ ∀ q ∈ X, ExistsThrough α (background α N hδ f + q) T) :
    ∃ c : ℝ, 0 < c ∧ ∃ q b : Data, Q c q ∧ Parity p b ∧ Small s ε b ∧ Short α τ (f + b) ∧
      (Gap c q → Gap K b) ∧ (Compact q → Compact b) ∧ (∀ m, Moments m q → Moments m b) := by
  obtain ⟨T, hT, hlarge⟩ := hinner
  obtain ⟨N, ⟨c, hc, C, hsmall⟩, hspeed⟩ :=
    (hlarge.and_eventually (eventually_gt_atTop (T / τ))).exists
  have hN := (div_pos hT hτ).trans hspeed
  have htime : T < τ * N := by
    rw [mul_comm]
    exact (div_lt_iff₀ hτ).mp hspeed
  obtain ⟨δ, ⟨hd, X, hX, hexclude⟩, hall⟩ :=
    (hsmall.and_eventually (uniform_trials hα hu hs hN hε hc C K)).exists
  have hadm (q : Data) (hq : q ∈ X) := hall hd q (hX q hq).2.2.1
  obtain ⟨q, hn⟩ := not_forall.mp hexclude
  obtain ⟨hq, hbad⟩ := not_imp.mp hn
  obtain ⟨hpar, hQ, -, θ, u, hm⟩ := hX q hq
  obtain ⟨hsm, hgap, hcomp, hmom, hsym⟩ := hadm q hq
  have hshort := Amplitude.short_of_no_through hT htime hm hbad
  exact ⟨c, hc, q, perturb α N hd q, hQ, hsym p hpar, hsm,
    (short_restore hN hd).mpr hshort, hgap, hcomp, hmom⟩

/-- B reduces to the indicated inner moment family. Its failure of smooth
continuation is an explicit premise of this theorem. -/
theorem moments_of_inner (p : Bool)
    (hinner : ∀ α : ℝ, 0 < α → α < 1 → ∀ f : Data, Parity p f → ∀ m : ℕ,
      ∃ T : ℝ, 0 < T ∧ ∃ᶠ N : ℝ in atTop, ∃ C : ℝ, ∃ᶠ δ : ℝ in 𝓝[>] 0,
        ∃ hδ : 0 < δ, ∃ X : Set Data,
          (∀ q ∈ X, Parity p q ∧ (Compact q ∧ Moments m q) ∧ Small 2 C q ∧
            ∃ θ u, Maximal α (background α N hδ f + q) θ u) ∧
          ¬ ∀ q ∈ X, ExistsThrough α (background α N hδ f + q) T) :
    BStatement p := by
  intro α hα hu f hf s hs ε τ hε hτ m
  obtain ⟨T, hT, hlarge⟩ := hinner α hα hu f hf m
  obtain ⟨-, -, q, b, ⟨hcomp, hm⟩, hb, hsm, hshort, -, hc, hmom⟩ :=
    transfer (p := p) (f := f) hα hu hs hε hτ 1 (fun _ q => Compact q ∧ Moments m q)
      ⟨T, hT, hlarge.mono fun _ h => ⟨1, one_pos, h⟩⟩
  exact ⟨b, hb, hc hcomp, hmom m hm, hsm, hshort⟩

/-- C reduces to a gap on one positive inner frequency ball. Its radius
can depend on the background and speed. It precedes the length choice. -/
theorem frequency_of_inner (p : Bool)
    (hinner : ∀ α : ℝ, 0 < α → α < 1 → ∀ f : Data, Parity p f →
      ∃ T : ℝ, 0 < T ∧ ∃ᶠ N : ℝ in atTop, ∃ c : ℝ, 0 < c ∧
        ∃ C : ℝ, ∃ᶠ δ : ℝ in 𝓝[>] 0, ∃ hδ : 0 < δ, ∃ X : Set Data,
          (∀ q ∈ X, Parity p q ∧ Gap c q ∧ Small 2 C q ∧
            ∃ θ u, Maximal α (background α N hδ f + q) θ u) ∧
          ¬ ∀ q ∈ X, ExistsThrough α (background α N hδ f + q) T) :
    CStatement p := by
  intro α hα hu f hf s hs ε τ hε hτ K _
  obtain ⟨c, -, q, b, hgap, hb, hsm, hshort, hG, -⟩ :=
    transfer hα hu hs hε hτ K Gap (hinner α hα hu f hf)
  exact ⟨b, hb, hG hgap, hsm, hshort⟩

end Gsqg.Plane.Spatial

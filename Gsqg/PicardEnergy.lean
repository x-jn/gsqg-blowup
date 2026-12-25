module

public import Gsqg.EnergyUnique
public import Gsqg.SobolevEmbedding

@[expose] public section

/-!
# The frozen-velocity iterates in ou:local (i)

We compare any two iterates at once. The derivative of the squared L²
difference involves the previous squared difference. An exponential weight
turns this into a contraction on the whole time interval.
-/

noncomputable section

open Gsqg.FourierDeriv Gsqg.EnergyUnique MeasureTheory Set Filter
open scoped ContDiff Topology

namespace Gsqg.PicardEnergy

/-- One Picard step. The velocity is obtained from the **input** a, while
the scalar transported by it is the **output** θ. -/
structure Step (α S : ℝ) (f : Field) (a θ : Path) (u : Velocity) : Prop where
  positive : 0 < S
  initial : θ 0 = f
  input : ∀ t ∈ Icc 0 S, Continuous (a t)
  smooth : ContDiffOn ℝ ∞ (Function.uncurry θ) (Icc 0 S ×ˢ (univ : Set Point))
  velocitySmooth : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc 0 S ×ˢ (univ : Set Point))
  periodic : ∀ t ∈ Icc 0 S, Periodic (θ t)
  velocityPeriodic : ∀ t ∈ Icc 0 S, Periodic (u t)
  law : ∀ t ∈ Icc 0 S, VelocityLaw α (a t) (u t)
  transport : ∀ t ∈ Icc 0 S, ∀ x,
    HasDerivWithinAt (fun r => θ r x) (-(fderiv ℝ (θ t) x (u t x))) (Icc 0 S) t

variable {α S t L : ℝ} {f g : Field} {a b θ ψ : Path} {u v : Velocity}

theorem Step.slice (h : Step α S f a θ u) (ht : t ∈ Icc 0 S) : SmoothPeriodic (θ t) :=
  ⟨h.smooth.comp_contDiff ((contDiff_const (c := t)).prodMk contDiff_id) (fun _ => ⟨ht, trivial⟩),
    h.periodic t ht⟩

theorem Step.velocity (h : Step α S f a θ u) (ht : t ∈ Icc 0 S) : ContDiff ℝ 1 (u t) :=
  (h.velocitySmooth.comp_contDiff
    ((contDiff_const (c := t)).prodMk contDiff_id) (fun _ => ⟨ht, trivial⟩)).of_le (by simp)

theorem Step.divergence (h : Step α S f a θ u) (ht : t ∈ Icc 0 S) :
    FourierDeriv.divergence (u t) = 0 :=
  divergence_free (h.velocity ht) (h.velocityPeriodic t ht) (h.law t ht)

theorem Step.zero (h : Step α S f a θ u) : Step α S 0 a 0 u where
  positive := h.positive
  initial := rfl
  input := h.input
  smooth := contDiffOn_const
  velocitySmooth := h.velocitySmooth
  periodic _ _ _ _ := rfl
  velocityPeriodic := h.velocityPeriodic
  law := h.law
  transport t _ x := by
    change HasDerivWithinAt (fun _ : ℝ => (0 : ℝ))
      (-(fderiv ℝ (fun _ : Point => (0 : ℝ)) x (u t x))) (Icc 0 S) t
    simpa using (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt (s := Icc 0 S)

theorem energy_continuous (h : Step α S f a θ u) (k : Step α S g b ψ v) :
    ContinuousOn (fun t => energy (θ t) (ψ t)) (Icc 0 S) := by
  refine continuous_integral (F := fun t x => (θ t x - ψ t x)^2) ?_
  exact ((h.smooth.continuousOn.sub k.smooth.continuousOn).pow 2).mono
    (prod_mono_right (subset_univ _))

theorem density_continuous (h : Step α S f a θ u) (k : Step α S g b ψ v) :
    ContinuousOn (Function.uncurry (density θ ψ u v)) (Icc 0 S ×ˢ cell) := by
  have h₁ := (Gradient.continuousOn_spatial _ h.smooth).clm_apply h.velocitySmooth.continuousOn
  have h₂ := (Gradient.continuousOn_spatial _ k.smooth).clm_apply k.velocitySmooth.continuousOn
  exact (((continuousOn_const (c := (2 : ℝ))).mul
    (h.smooth.continuousOn.sub k.smooth.continuousOn)).mul
      (h₁.neg.add h₂)).mono (prod_mono_right (subset_univ _))

theorem energy_derivative (h : Step α S f a θ u) (k : Step α S g b ψ v)
    (ht : t ∈ Ioo 0 S) :
    HasDerivAt (fun r => energy (θ r) (ψ r)) (∫ x in cell, density θ ψ u v t x) t := by
  refine deriv_integral (F := fun t x => (θ t x - ψ t x)^2)
    (((h.smooth.continuousOn.sub k.smooth.continuousOn).pow 2).mono
      (prod_mono_right (subset_univ _))) (density_continuous h k) ?_ ht
  intro s hs x _
  have h1 := (h.transport s (Ioo_subset_Icc_self hs) x).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have h2 := (k.transport s (Ioo_subset_Icc_self hs) x).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  exact ((h1.sub h2).pow 2).congr_deriv (by simp [density, sub_eq_add_neg])

theorem difference_identity (h : Step α S f a θ u) (k : Step α S g b ψ v)
    (ht : t ∈ Icc 0 S) :
    (∫ x in cell, density θ ψ u v t x) =
      ∫ x in cell, 2 * (θ t x - ψ t x) * fderiv ℝ (θ t) x (v t x - u t x) := by
  let d := θ t - ψ t
  have hθ := h.slice ht
  have hψ := k.slice ht
  have hd : ContDiff ℝ 1 d := (hθ.1.sub hψ.1).of_le (by simp)
  have hp : Periodic d := by
    intro x p
    simp only [d, Pi.sub_apply, hθ.2 x p, hψ.2 x p]
  have hv := k.velocity ht
  have hz := transport_cancellation hd hp hv (k.velocityPeriodic t ht) (k.divergence ht)
  have hi : IntegrableOn (fun x => 2 * d x * fderiv ℝ d x (v t x)) cell :=
    ((continuous_const.mul hd.continuous).mul
      ((hd.continuous_fderiv (by simp)).clm_apply hv.continuous)).continuousOn.integrableOn_compact
        Gradient.cell_compact
  have hi' : IntegrableOn (density θ ψ u v t) cell :=
    (ContinuousOn.uncurry_left t ht (density_continuous h k)).integrableOn_compact
      Gradient.cell_compact
  rw [← add_zero (∫ x in cell, density θ ψ u v t x), ← hz, ← integral_add hi' hi]
  apply integral_congr_ae
  filter_upwards with x
  unfold d density
  rw [fderiv_sub (hθ.1.differentiable (by simp) x) (hψ.1.differentiable (by simp) x), map_sub]
  change 2 * (θ t x - ψ t x) * (-(fderiv ℝ (θ t) x (u t x)) + fderiv ℝ (ψ t) x (v t x)) +
    2 * (θ t x - ψ t x) * (fderiv ℝ (θ t) x (v t x) - fderiv ℝ (ψ t) x (v t x)) = _
  ring

/-- The two squared energies on the right refer respectively to the current
and previous pair of iterates. -/
theorem differential_inequality (hα : α ≤ 1)
    (h : Step α S f a θ u) (k : Step α S g b ψ v)
    (ht : t ∈ Icc 0 S) (hL : ∀ x ∈ cell, ‖fderiv ℝ (θ t) x‖ ≤ L) :
    (∫ x in cell, density θ ψ u v t x) ≤ L * (energy (θ t) (ψ t) + energy (a t) (b t)) := by
  have hf := (h.slice ht).1
  have hg := (k.slice ht).1
  have hu := (h.velocity ht).continuous
  have hv := (k.velocity ht).continuous
  obtain ⟨x,hx⟩ := Gradient.cell_nonempty
  have hn := (norm_nonneg _).trans (hL x hx)
  let p := fun z => (θ t z - ψ t z)^2
  let q := fun z => ((u t z).1 - (v t z).1)^2 + ((u t z).2 - (v t z).2)^2
  have hpc : (∫ z in cell, q z) ≤ energy (a t) (b t) :=
    Parseval.velocity_difference hα (h.input t ht) (k.input t ht) hu hv (h.law t ht) (k.law t ht)
  have hp : IntegrableOn p cell :=
    ((hf.continuous.sub hg.continuous).pow 2).continuousOn.integrableOn_compact Gradient.cell_compact
  have hq : IntegrableOn q cell :=
    (((hu.fst.sub hv.fst).pow 2).add
      ((hu.snd.sub hv.snd).pow 2)).continuousOn.integrableOn_compact Gradient.cell_compact
  have hi : IntegrableOn
      (fun z => 2 * (θ t z - ψ t z) * fderiv ℝ (θ t) z (v t z - u t z)) cell :=
    ((continuous_const.mul (hf.continuous.sub hg.continuous)).mul
      ((hf.continuous_fderiv (by simp)).clm_apply
        (hv.sub hu))).continuousOn.integrableOn_compact Gradient.cell_compact
  rw [difference_identity h k ht]
  calc
    _ ≤ ∫ z in cell, L * (p z + q z) := by
      apply integral_mono_ae hi ((hp.integrable.add hq).const_mul L)
      filter_upwards [ae_restrict_mem Gradient.cell_compact.measurableSet] with z hz
      have he := young _ (v t z - u t z) (θ t z - ψ t z) (hL z hz)
      simp only [Prod.fst_sub, Prod.snd_sub] at he
      rw [sub_sq_comm (v t z).1, sub_sq_comm (v t z).2] at he
      exact he
    _ ≤ _ := by
      rw [integral_const_mul, integral_add hp hq]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hpc) hn

/-- Conservation for two fields carried by the same frozen velocity. -/
theorem conserved (h : Step α S f a θ u) (k : Step α S g b ψ u)
    (ht : t ∈ Icc 0 S) : energy (θ t) (ψ t) = energy f g := by
  have he (s : ℝ) (hs : s ∈ Ioo 0 S) :
      HasDerivAt (fun r => energy (θ r) (ψ r)) 0 s := by
    rw [← show (∫ x in cell, density θ ψ u u s x) = 0 by
      rw [difference_identity h k (Ioo_subset_Icc_self hs)]
      simp]
    exact energy_derivative h k hs
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    ((energy_continuous h k).mono (Icc_subset_Icc_right ht.2))
    (f' := fun _ => 0) (fun s hs => he s (Ioo_subset_Ioo_right ht.2 hs))
    intervalIntegrable_const
  simpa [h.initial, k.initial, sub_eq_zero] using hval.symm

/-- Weighted Grönwall comparison. With the weight exp(−3Lt), one
application halves the squared energy. -/
theorem contract {B : ℝ} (hα : α ≤ 1) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (h : Step α S f a θ u) (k : Step α S f b ψ v)
    (hg : ∀ r ∈ Icc 0 S, ∀ x ∈ cell, ‖fderiv ℝ (θ r) x‖ ≤ L)
    (hb : ∀ r ∈ Icc 0 S, energy (a r) (b r) ≤ B * Real.exp (3 * L * r))
    (ht : t ∈ Icc 0 S) : energy (θ t) (ψ t) ≤ B / 2 * Real.exp (3 * L * t) := by
  let H := fun r => B / 2 * Real.exp (3 * L * r)
  let E := fun r => energy (θ r) (ψ r) - H r
  have ch : Continuous H := by unfold H; fun_prop
  have ce : ContinuousOn E (Icc 0 t) :=
    ((energy_continuous h k).mono (Icc_subset_Icc_right ht.2)).sub ch.continuousOn
  have dh (r : ℝ) : HasDerivAt H (3 * L * H r) r := by
    apply ((((hasDerivAt_id' r).const_mul (3 * L)).exp).const_mul (B / 2)).congr_deriv
    unfold H
    ring
  have de (r : ℝ) (hr : r ∈ Ioo 0 t) :
      ∃ d, HasDerivAt E d r ∧ d ≤ L * E r := by
    have hr' := Ioo_subset_Ioo_right ht.2 hr
    have hr'' := Ioo_subset_Icc_self hr'
    refine ⟨_, (energy_derivative h k hr').sub (dh r), ?_⟩
    have hc := differential_inequality hα h k hr'' (hg r hr'')
    unfold E H
    linarith only [hc, mul_le_mul_of_nonneg_left (hb r hr'') hL]
  have he := Lifetime.gronwall ht.1 ce (continuousOn_const (c := L)) de
  have he0 : E 0 ≤ 0 := by
    simp only [E, H, h.initial, k.initial, mul_zero, Real.exp_zero, mul_one]
    have hff : energy f f = 0 := by simp [energy]
    linarith
  exact sub_nonpos.mp (he.trans (mul_nonpos_of_nonpos_of_nonneg he0 (Real.exp_pos _).le))

variable {w : ℕ → Path} {U : ℕ → Velocity}

/-- The initial iterate is time independent, and all others are transported. -/
theorem slice_iterate (h : ∀ n, Step α S f (w n) (w (n+1)) (U n))
    (h0 : ∀ t ∈ Icc 0 S, w 0 t = f) (n : ℕ) (ht : t ∈ Icc 0 S) :
    SmoothPeriodic (w n t) := by
  cases n with
  | zero =>
    rw [h0 _ ht, ← (h 0).initial]
    exact (h 0).slice (left_mem_Icc.mpr (h 0).positive.le)
  | succ n => exact (h n).slice ht

theorem conserved_iterate (h : ∀ n, Step α S f (w n) (w (n+1)) (U n))
    (h0 : ∀ t ∈ Icc 0 S, w 0 t = f) (n : ℕ) (ht : t ∈ Icc 0 S) :
    energy (w n t) 0 = energy f 0 := by
  cases n with
  | zero => rw [h0 _ ht]
  | succ n => simpa only [Pi.zero_apply] using conserved (h n) (h n).zero ht

theorem difference_bound (hf : Continuous f) (hg : Continuous g) :
    energy f g ≤ 2 * (energy f 0 + energy g 0) := by
  have hi (a : Field) (ha : Continuous a) : IntegrableOn (fun x => a x ^ 2) cell :=
    (ha.pow 2).continuousOn.integrableOn_compact Gradient.cell_compact
  have hi' := hi (f - g) (hf.sub hg)
  simp only [energy, Pi.zero_apply, sub_zero]
  rw [← integral_add (hi f hf) (hi g hg), ← integral_const_mul]
  apply integral_mono hi' (((hi f hf).integrable.add (hi g hg)).const_mul 2)
  intro x
  change (f x - g x) ^ 2 ≤ 2 * (f x ^ 2 + g x ^ 2)
  linarith only [sq_nonneg (f x + g x)]

/-- A quantitative Cauchy estimate uniform in both indices on every finite
interval of common smooth existence. The initial L² norm and the gradient
of the iterates are the only norms that enter. -/
theorem geometric (hα : α ≤ 1) (hL : 0 ≤ L)
    (h : ∀ n, Step α S f (w n) (w (n+1)) (U n))
    (h0 : ∀ t ∈ Icc 0 S, w 0 t = f)
    (hg : ∀ n t, t ∈ Icc 0 S → ∀ x ∈ cell, ‖fderiv ℝ (w (n+1) t) x‖ ≤ L)
    (N i j : ℕ) (hi : i ≥ N) (hj : j ≥ N) (ht : t ∈ Icc 0 S) :
    energy (w i t) (w j t) ≤ (4 * energy f 0 * (1/2 : ℝ)^N) * Real.exp (3 * L * t) := by
  have hn := energy_nonneg f 0
  induction N generalizing i j t with
  | zero =>
    have hd := difference_bound (slice_iterate h h0 i ht).1.continuous
      (slice_iterate h h0 j ht).1.continuous
    rw [conserved_iterate h h0 i ht, conserved_iterate h h0 j ht] at hd
    rw [pow_zero, mul_one]
    have hge : 1 ≤ Real.exp (3 * L * t) :=
      Real.one_le_exp_iff.mpr (mul_nonneg (by positivity) ht.1)
    exact (by linarith : energy (w i t) (w j t) ≤ 4 * energy f 0).trans
      (le_mul_of_one_le_right (by positivity) hge)
  | succ N ih =>
    cases i with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hi)
    | succ i =>
      cases j with
      | zero => exact False.elim (Nat.not_succ_le_zero _ hj)
      | succ j =>
        have hb (r : ℝ) (hr : r ∈ Icc 0 S) :=
          ih i j (Nat.le_of_succ_le_succ hi) (Nat.le_of_succ_le_succ hj) hr
        have hc := contract hα hL (by positivity) (h i) (h j) (hg i) hb ht
        exact hc.trans_eq (by rw [pow_succ]; ring)

/-- The Cauchy hypothesis of `SobolevEmbedding.cauchy_zero`. -/
theorem cauchy (hα : α ≤ 1) (hL : 0 ≤ L)
    (h : ∀ n, Step α S f (w n) (w (n+1)) (U n))
    (h0 : ∀ t ∈ Icc 0 S, w 0 t = f)
    (hg : ∀ n t, t ∈ Icc 0 S → ∀ x ∈ cell, ‖fderiv ℝ (w (n+1) t) x‖ ≤ L)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, ∀ t ∈ Icc 0 S,
      (∫ x in cell, (w i t x - w j t x)^2) < ε := by
  have htend : Tendsto (fun n : ℕ => 4 * energy f 0 * (1/2 : ℝ)^n * Real.exp (3 * L * S))
      atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1/2 : ℝ) by norm_num)
        (by norm_num)).const_mul (4 * energy f 0)).mul_const (Real.exp (3 * L * S))
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  refine ⟨N, fun i hi j hj t ht => ?_⟩
  have hn := energy_nonneg f 0
  refine lt_of_le_of_lt (geometric hα hL h h0 hg N i j hi hj ht) ?_
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (Real.exp_monotone (mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ 3 * L)))
    (by positivity)) hN

/-- Uniform Cauchy convergence up to each prescribed Sobolev order m
uses a bound only at the single higher order 2m. -/
theorem cauchy_sobolev (hα : α ≤ 1) (hL : 0 ≤ L)
    (h : ∀ n, Step α S f (w n) (w (n+1)) (U n))
    (h0 : ∀ t ∈ Icc 0 S, w 0 t = f)
    (hg : ∀ n t, t ∈ Icc 0 S → ∀ x ∈ cell, ‖fderiv ℝ (w (n+1) t) x‖ ≤ L)
    (m : ℕ) (hb : ∃ C : ℝ, ∀ i t, t ∈ Icc 0 S →
      SobolevEmbedding.energy (2 * m) (w i t) ≤ C) :
    SobolevEmbedding.CauchyAt (Icc 0 S) w m := by
  have hs (i : ℕ) (t : ℝ) (ht : t ∈ Icc 0 S) := slice_iterate h h0 i ht
  exact SobolevEmbedding.cauchy_of_bounded hs
    (SobolevEmbedding.cauchy_zero hs (cauchy hα hL h h0 hg)) m hb

end Gsqg.PicardEnergy

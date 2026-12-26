module

public import Gsqg.Plane.Local.Characteristic
public import Gsqg.Plane.Local.Differential
public import Gsqg.Plane.Local.Weights
public import Gsqg.Lifetime

/-!
# Weighted first derivatives for a transported scalar

We follow one characteristic at a time. The weight can be turned off,
so the estimate on the gradient alone requires neither a bound on the
scalar nor an estimate of the speed in the Gronwall exponent.
-/

@[expose] public section
noncomputable section

open Set Module Gsqg.MixedDeriv
open scoped ContDiff

namespace Gsqg.Plane.Local

open Gsqg.Transport (Trajectory)

variable {S t D : ℝ} {v : Velocity} {f : Field} {b : Path} {X : ℝ → Point}
  {g r : ℝ → ℝ}

private theorem first_along (hp : Passive S f b v) (hv : SmoothField S v)
    (hX : Trajectory S v X) (ht : t ∈ Icc 0 S) (i : Fin 2) :
    HasDerivWithinAt (fun s => J [i] b s (X s))
      (-(fderiv ℝ (b t) (X t) (jet [i] (v t) (X t)))) (Icc 0 S) t := by
  have hb : ContDiff ℝ ∞ (b t) := hp.smooth.comp_contDiff
    ((contDiff_const (c := t)).prodMk contDiff_id) (fun _ => ⟨ht,trivial⟩)
  refine (hp.jet_along [i] hX ht).congr_deriv ?_
  rw [PicardJets.adv_single hb (hv.slice ht), Pi.add_apply]
  unfold PicardJets.adv
  ring

private theorem first_rate {z : Point → Point} {x : Point} {G : ℝ}
    (hz : ‖fderiv ℝ z x‖ ≤ G) (i : Fin 2) :
    |-(fderiv ℝ f x (jet [i] z x))| ≤ G * (|jet [0] f x| + |jet [1] f x|) := by
  have hi : ‖Basis.finTwoProd ℝ i‖ ≤ 1 := by
    fin_cases i <;> simp [Prod.norm_def]
  have hzi : ‖jet [i] z x‖ ≤ G := (ContinuousLinearMap.unit_le_opNorm _ _ hi).trans hz
  have h₁ : |(jet [i] z x).1| ≤ G := by simpa using (norm_fst_le _).trans hzi
  have h₂ : |(jet [i] z x).2| ≤ G := by simpa using (norm_snd_le _).trans hzi
  rw [abs_neg, EnergyUnique.gradient_components]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, mul_add]
  simp only [jet_cons, jet_nil, Basis.finTwoProd_zero, Basis.finTwoProd_one] at *
  exact add_le_add (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _))
    (mul_le_mul_of_nonneg_right h₂ (abs_nonneg _))

private theorem pair_rate {a b c d G : ℝ} (hG : 0 ≤ G)
    (hc : |c| ≤ G * (|a| + |b|)) (hd : |d| ≤ G * (|a| + |b|)) :
    2 * a * c + 2 * b * d ≤ 4 * G * (a^2 + b^2) := by
  have h₁ : a * c ≤ |a| * (G * (|a| + |b|)) :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hc (abs_nonneg _))
  have h₂ : b * d ≤ |b| * (G * (|a| + |b|)) :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hd (abs_nonneg _))
  have hsq : (|a| + |b|)^2 ≤ 2 * (a^2 + b^2) := by
    nlinarith only [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_left hsq hG]

private def firstSq (f : Field) (x : Point) : ℝ :=
  (jet [0] f x)^2 + (jet [1] f x)^2

private theorem firstSq_nonneg (f : Field) (x : Point) : 0 ≤ firstSq f x := by
  unfold firstSq
  positivity

private theorem firstSq_entry (f : Field) (x : Point) (i : Fin 2) :
    (jet [i] f x)^2 ≤ firstSq f x := by
  fin_cases i
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

private theorem firstSq_deriv (hp : Passive S f b v) (hv : SmoothField S v)
    (hX : Trajectory S v X) (ht : t ∈ Icc 0 S) {G : ℝ} (hG : 0 ≤ G)
    (hl : ‖fderiv ℝ (v t) (X t)‖ ≤ G) :
    ∃ d, HasDerivWithinAt (fun r => firstSq (b r) (X r)) d (Icc 0 S) t ∧
      d ≤ 4 * G * firstSq (b t) (X t) := by
  have h := first_along hp hv hX ht
  refine ⟨_, ((h 0).fun_pow 2).fun_add ((h 1).fun_pow 2), ?_⟩
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, firstSq, J] using
    pair_rate hG (first_rate (f := b t) hl 0) (first_rate hl 1)

/-- The constant `c` can be the initial scalar squared on this trajectory
or zero when only derivatives are being estimated. -/
private def energy (k : ℕ) (c : ℝ) (b : Path) (X : ℝ → Point) (t : ℝ) : ℝ :=
  W (2*k) (X t) * (c + firstSq (b t) (X t))

private theorem energy_deriv (hp : Passive S f b v) (hv : SmoothField S v)
    (hX : Trajectory S v X) (ht : t ∈ Icc 0 S) {k : ℕ} {c G R : ℝ}
    (hc : 0 ≤ c) (hG : 0 ≤ G) (hl : ‖fderiv ℝ (v t) (X t)‖ ≤ G)
    (hR : 2 * (k : ℝ) * ‖v t (X t)‖ + 2 * G ≤ R) :
    ∃ d, HasDerivWithinAt (energy k c b X) d (Icc 0 S) t ∧
      d ≤ 2 * R * energy k c b X t := by
  obtain ⟨dw, hw, hw'⟩ := W_along (2*k) (hX t ht)
  obtain ⟨dy, hy, hy'⟩ := firstSq_deriv hp hv hX ht hG hl
  refine ⟨_, hw.mul (hy.const_add c), ?_⟩
  have h₁ : dw ≤ 4 * (k : ℝ) * ‖v t (X t)‖ * W (2*k) (X t) :=
    ((le_abs_self _).trans hw').trans_eq (by push_cast; ring)
  have h₂ : dy ≤ 4 * G * (c + firstSq (b t) (X t)) :=
    hy'.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hc) (by positivity))
  have hW := W_nonneg (2*k) (X t)
  have hY := add_nonneg hc (firstSq_nonneg (b t) (X t))
  refine (add_le_add (mul_le_mul_of_nonneg_right h₁ hY)
    (mul_le_mul_of_nonneg_left h₂ hW)).trans ?_
  unfold energy
  have h₃ := mul_le_mul_of_nonneg_right hR (mul_nonneg hW hY)
  linarith only [h₃]

private theorem energy_gronwall (hp : Passive S f b v) (hv : SmoothField S v)
    (hX : Trajectory S v X) {k : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h₀ : ∀ t ∈ Icc 0 S, 0 ≤ g t)
    (hl : ∀ t ∈ Icc 0 S, ∀ x, ‖fderiv ℝ (v t) x‖ ≤ g t)
    (hr : ContinuousOn r (Icc 0 S))
    (hR : ∀ t ∈ Icc 0 S, 2 * (k : ℝ) * ‖v t (X t)‖ + 2 * g t ≤ r t) :
    energy k c b X S ≤ energy k c b X 0 * (Real.exp (∫ t in (0:ℝ)..S, r t))^2 := by
  have hd (t : ℝ) (ht : t ∈ Icc 0 S) :=
    energy_deriv hp hv hX ht hc (h₀ t ht) (hl t ht _) (hR t ht)
  have hE : ContinuousOn (energy k c b X) (Icc 0 S) :=
    fun t ht => (hd t ht).choose_spec.1.continuousWithinAt
  have h := Gsqg.Lifetime.gronwall hp.positive.le hE (hr.const_mul 2) (by
    intro t ht
    obtain ⟨d,hd',hd''⟩ := hd t (Ioo_subset_Icc_self ht)
    exact ⟨d, hd'.hasDerivAt (Icc_mem_nhds ht.1 ht.2), hd''⟩)
  rw [intervalIntegral.integral_const_mul, two_mul, Real.exp_add, ← pow_two] at h
  exact h

private theorem weight_double (k : ℕ) (x : Point) : W (2*k) x = (W k x)^2 := by
  rw [Nat.mul_comm, W, W, pow_mul]

private theorem weighted_sq {k : ℕ} {x : Point} {z : ℝ} (h : W k x * |z| ≤ D) :
    W (2*k) x * z^2 ≤ D^2 := by
  have h' := pow_le_pow_left₀ (mul_nonneg (W_nonneg _ _) (abs_nonneg _)) h 2
  rwa [weight_double, ← sq_abs z, ← mul_pow]

private theorem first_bound (hp : Passive S f b v) (hv : SmoothField S v)
    (hX : Trajectory S v X) {k : ℕ} {c z : ℝ} (hc : 0 ≤ c) (hD : 0 ≤ D)
    (hinit : W (2*k) (X 0) * c ≤ D^2)
    (hf : ∀ i : Fin 2, W k (X 0) * |jet [i] f (X 0)| ≤ D)
    (h₀ : ∀ t ∈ Icc 0 S, 0 ≤ g t)
    (hl : ∀ t ∈ Icc 0 S, ∀ x, ‖fderiv ℝ (v t) x‖ ≤ g t)
    (hr : ContinuousOn r (Icc 0 S))
    (hR : ∀ t ∈ Icc 0 S, 2 * (k : ℝ) * ‖v t (X t)‖ + 2 * g t ≤ r t)
    (hz : z^2 ≤ c + firstSq (b S) (X S)) :
    W k (X S) * |z| ≤ 2 * D * Real.exp (∫ t in (0:ℝ)..S, r t) := by
  have hi : energy k c b X 0 ≤ (2*D)^2 := by
    simp only [energy, hp.initial, firstSq, mul_add]
    linarith only [hinit, weighted_sq (hf 0), weighted_sq (hf 1), sq_nonneg D]
  have he := energy_gronwall hp hv hX hc h₀ hl hr hR
  apply (sq_le_sq₀ (mul_nonneg (W_nonneg _ _) (abs_nonneg _)) (by positivity)).mp
  rw [mul_pow (W k (X S)), sq_abs, ← weight_double, mul_pow (2*D)]
  exact ((mul_le_mul_of_nonneg_left hz (W_nonneg _ _)).trans he).trans
    (mul_le_mul_of_nonneg_right hi (sq_nonneg _))

/-- The first weighted seminorm is controlled by the speed and the integral
of a time-dependent spatial Lipschitz bound for the velocity. -/
theorem gradient_energy {U : ℝ} (hp : Passive S f b v) (hv : SmoothField S v)
    (hD : 0 ≤ D) (hf : AtMost 2 1 f D) (hU : 0 ≤ U)
    (hu : ∀ t ∈ Icc 0 S, ∀ x, ‖v t x‖ ≤ U)
    (hg : ContinuousOn g (Icc 0 S)) (h₀ : ∀ t ∈ Icc 0 S, 0 ≤ g t)
    (hl : ∀ t ∈ Icc 0 S, ∀ x, ‖fderiv ℝ (v t) x‖ ≤ g t) :
    AtMost 2 1 (b S) (2 * D * Real.exp (∫ t in (0:ℝ)..S, 8 * U + 8 * g t)) := by
  intro p hlen x
  obtain ⟨X, hX, rfl⟩ := hv.exists_trajectory (right_mem_Icc.mpr hp.positive.le) x
  refine first_bound (k := 2) (c := (f (X 0))^2) (r := fun t => 8 * U + 8 * g t)
    hp hv hX (sq_nonneg _) hD (weighted_sq (hf [] (by simp) (X 0)))
    (fun i => hf [i] (by simp) (X 0)) h₀ hl (continuousOn_const.add (hg.const_mul 8)) ?_ ?_
  · intro t ht
    norm_num
    linarith only [hu t ht (X t), hU, h₀ t ht]
  · cases p with
    | nil =>
      rw [jet_nil, hp.transported hX (right_mem_Icc.mpr hp.positive.le)]
      exact le_add_of_nonneg_right (firstSq_nonneg _ _)
    | cons i p =>
      have he : p = [] := by simpa using hlen
      subst p
      exact (firstSq_entry _ _ i).trans (le_add_of_nonneg_left (sq_nonneg _))

/-- The gradient alone is controlled independently of the scalar amplitude
and of the speed. Only the spatial Lipschitz bound enters the exponent. -/
theorem gradient_pure (hp : Passive S f b v) (hv : SmoothField S v) (hD : 0 ≤ D)
    (hf : ∀ i : Fin 2, ∀ x, |jet [i] f x| ≤ D)
    (hg : ContinuousOn g (Icc 0 S)) (h₀ : ∀ t ∈ Icc 0 S, 0 ≤ g t)
    (hl : ∀ t ∈ Icc 0 S, ∀ x, ‖fderiv ℝ (v t) x‖ ≤ g t) :
    ∀ i : Fin 2, ∀ x, |J [i] b S x| ≤ 2 * D * Real.exp (∫ t in (0:ℝ)..S, 8 * g t) := by
  intro i x
  obtain ⟨X, hX, rfl⟩ := hv.exists_trajectory (right_mem_Icc.mpr hp.positive.le) x
  have hb : ∀ j : Fin 2, W 0 (X 0) * |jet [j] f (X 0)| ≤ D :=
    fun j => by simpa only [W_zero, one_mul] using hf j (X 0)
  have hR (t : ℝ) (ht : t ∈ Icc 0 S) :
      2 * ((0:ℕ) : ℝ) * ‖v t (X t)‖ + 2 * g t ≤ 8 * g t := by
    norm_num
    linarith only [h₀ t ht]
  have he := first_bound (k := 0) (c := 0) (r := fun t => 8 * g t)
    (z := J [i] b S (X S)) hp hv hX le_rfl hD (by rw [mul_zero]; exact sq_nonneg _)
    hb h₀ hl (hg.const_mul 8) hR
    ((firstSq_entry _ _ i).trans (le_add_of_nonneg_left le_rfl))
  simpa only [W_zero, one_mul] using he

end Gsqg.Plane.Local

module

public import Gsqg.Plane.Local.Flow
public import Gsqg.Plane.Local.Differential
public import Gsqg.Plane.Local.Weights
public import Gsqg.PicardJets

/-!
# Propagation of polynomial decay along a single trajectory

A maximum over time and finitely many derivative words suffices on each
characteristic of the given velocity. This gives decay of the transported
field without any assumption on its behavior at spatial infinity.
The signed maximum argument adapts `Gsqg.PicardJets.maximum_rate`.
-/

@[expose] public section
noncomputable section

open Set Gsqg.MixedDeriv
open scoped ContDiff

namespace Gsqg.Plane.Local

variable {S t B D C L H : ℝ} {k m : ℕ} {a b : Path} {v : Velocity} {f : Field}

private theorem rate_on_curve {Y : ℝ → ℝ} {d : ℝ}
    (ht : t ∈ Icc 0 S) (ht0 : 0 < t) (hd : HasDerivWithinAt Y d (Icc 0 S) t)
    (hm : ∀ r ∈ Icc 0 S, |Y r| * Real.exp (-B * r) ≤ |Y t| * Real.exp (-B * t)) :
    B * |Y t| ≤ |d| := by
  obtain ⟨σ, hσ, he⟩ : ∃ σ : ℝ, |σ| = 1 ∧ σ * Y t = |Y t| := by
    rcases le_total 0 (Y t) with hp | hn
    · exact ⟨1, abs_one, by simp [abs_of_nonneg hp]⟩
    · exact ⟨-1, by simp, by simp [abs_of_nonpos hn]⟩
  have hu (w : ℝ) : σ * w ≤ |w| := (le_abs_self _).trans (by rw [abs_mul, hσ, one_mul])
  have hm' : IsMaxOn (fun r => σ * Y r * Real.exp (-B * r)) (Icc 0 S) t := by
    intro r hr
    change σ * Y r * Real.exp (-B * r) ≤ σ * Y t * Real.exp (-B * t)
    rw [he]
    exact (mul_le_mul_of_nonneg_right (hu _) (Real.exp_pos _).le).trans (hm r hr)
  have he' : HasDerivWithinAt (fun r => Real.exp (-B * r))
      (Real.exp (-B * t) * -B) (Icc 0 S) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (-B)).exp.hasDerivWithinAt
  have hrate := Uniqueness.time_deriv_nonneg ht ht0 hm' ((hd.const_mul σ).mul he')
  change 0 ≤ σ * d * Real.exp (-B * t) + σ * Y t * (Real.exp (-B * t) * -B) at hrate
  rw [he] at hrate
  exact (le_of_mul_le_mul_right (by linarith) (Real.exp_pos (-B * t))).trans (hu d)

private theorem curve_bound {Y : List (Fin 2) → ℝ → ℝ} (hS : 0 < S) (hD : 0 ≤ D)
    (hi : ∀ p : List (Fin 2), p.length ≤ m → |Y p 0| ≤ D)
    (hd : ∀ p : List (Fin 2), ∀ t ∈ Icc 0 S, ∃ d,
      HasDerivWithinAt (Y p) d (Icc 0 S) t ∧
      (p.length ≤ m → D ≤ |Y p t| * Real.exp (-B * t) →
        (∀ q : List (Fin 2), q.length ≤ m → |Y q t| ≤ |Y p t|) →
        |d| ≤ (B - 1) * |Y p t|)) :
    ∀ t ∈ Icc 0 S, ∀ p : List (Fin 2), p.length ≤ m →
      |Y p t| * Real.exp (-B * t) ≤ D := by
  let F := fun p t => |Y p t| * Real.exp (-B * t)
  have he (p) : ∃ s ∈ Icc 0 S, ∀ r ∈ Icc 0 S, F p r ≤ F p s := by
    have hY : ContinuousOn (Y p) (Icc 0 S) :=
      fun t ht => (hd p t ht).choose_spec.1.continuousWithinAt
    have hc : ContinuousOn (F p) (Icc 0 S) :=
      hY.abs.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    exact isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hS.le) hc
  choose s hs hmax using he
  obtain ⟨p, hp, hm⟩ := Set.exists_max_image {p : List (Fin 2) | p.length ≤ m}
    (fun p => F p (s p)) (List.finite_length_le (Fin 2) m) ⟨[], Nat.zero_le m⟩
  suffices h : F p (s p) ≤ D from
    fun r hr q hq => (hmax q r hr).trans ((hm q hq).trans h)
  by_contra! hgt
  have ht0 : 0 < s p := by
    rcases (hs p).1.eq_or_lt with hx | hx
    · exact False.elim (hgt.not_ge (by simpa [F, ← hx] using hi p hp))
    · exact hx
  have hpos : 0 < |Y p (s p)| :=
    pos_of_mul_pos_left (hD.trans_lt hgt) (Real.exp_pos _).le
  obtain ⟨d, hd', hr⟩ := hd p _ (hs p)
  have hu (q : List (Fin 2)) (hq : q.length ≤ m) : |Y q (s p)| ≤ |Y p (s p)| :=
    le_of_mul_le_mul_right ((hmax q _ (hs p)).trans (hm q hq)) (Real.exp_pos _)
  have hlow := rate_on_curve (B := B) (hs p) ht0 hd' (hmax p)
  linarith only [hlow, hr hp hgt.le hu, hpos]

/-- A pointwise comparison for a finite collection of transported functions.
The bound on the source is only tested when a weighted maximum would exceed
the initial envelope, and at the point of that maximum on a trajectory. -/
theorem weighted_bound {T F : Word → Path} (hS : 0 < S) (hD : 0 ≤ D)
    (hX : ∀ t ∈ Icc 0 S, ∀ x, ∃ X, Transport.Trajectory S v X ∧ X t = x)
    (hV : ∀ t ∈ Icc 0 S, ∀ x, ‖v t x‖ ≤ L)
    (hB : B = 2 * (k : ℝ) * L + H + 1)
    (hi : ∀ p : Word, p.length ≤ m → ∀ x, W k x * |T p 0 x| ≤ D)
    (hd : ∀ X, Transport.Trajectory S v X → ∀ p : Word, ∀ t ∈ Icc 0 S,
      HasDerivWithinAt (fun s => T p s (X s)) (F p t (X t)) (Icc 0 S) t)
    (hb : ∀ t ∈ Icc 0 S, ∀ x, ∀ p : Word, p.length ≤ m → ∀ R : ℝ,
      0 ≤ R → D ≤ R * Real.exp (-B * t) →
      (∀ q : Word, q.length ≤ m → W k x * |T q t x| ≤ R) →
      W k x * |F p t x| ≤ H * R) :
    ∀ t ∈ Icc 0 S, ∀ p : Word, p.length ≤ m → ∀ x,
      W k x * |T p t x| * Real.exp (-B * t) ≤ D := by
  intro r hr q hq y
  obtain ⟨X, htraj, rfl⟩ := hX r hr y
  let Y := fun (p : Word) (s : ℝ) => W k (X s) * T p s (X s)
  have hy (p : Word) (s : ℝ) : |Y p s| = W k (X s) * |T p s (X s)| :=
    (abs_mul _ _).trans (by rw [abs_of_nonneg (W_nonneg _ _)])
  rw [← hy]
  refine curve_bound (Y := Y) (m := m) hS hD ?_ ?_ _ hr q hq
  · intro p hp
    rw [hy]
    exact hi p hp _
  intro p t ht
  obtain ⟨d, hd', hW⟩ := W_along k (htraj t ht)
  refine ⟨_, hd'.mul (hd X htraj p _ ht), ?_⟩
  intro hp htop hnow
  have hF := hb t ht (X t) p hp _ (abs_nonneg _) htop
    (fun u hu => (hy u t).symm.le.trans (hnow u hu))
  have hw : |d| ≤ 2 * (k : ℝ) * L * W k (X t) :=
    hW.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hV t ht _) (by positivity)) (W_nonneg _ _))
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (W_nonneg _ _)]
  refine (add_le_add (mul_le_mul_of_nonneg_right hw (abs_nonneg _)) hF).trans_eq ?_
  rw [hy, hB]
  ring

private theorem comm_bound {z : Point → Point} {x : Point} {p : Word} {A : ℝ}
    (hf : ContDiff ℝ ∞ f) (hz : ContDiff ℝ ∞ z) (hp : p.length ≤ m) (hA : 0 ≤ A)
    (h : ∀ i j : Word, i.length + j.length = p.length + 1 → 0 < i.length →
      0 < j.length → W k x * |jet i f x| * ‖jet j z x‖ ≤ A) :
    W k x * |-jet p (PicardJets.adv f z) x + PicardJets.adv (jet p f) z x| ≤
      2 ^ (m+1) * A := by
  have hw := W_pos k x
  have he := PicardJets.adv_estimate hf hz p true x (div_nonneg hA hw.le) (by
    intro i j hij hi hj
    apply (le_div_iff₀' hw).2
    rw [← mul_assoc]
    exact h i j hij hi (hj rfl))
  rw [show -jet p (PicardJets.adv f z) x + PicardJets.adv (jet p f) z x =
    -(jet p (PicardJets.adv f z) x - PicardJets.adv (jet p f) z x) by ring, abs_neg]
  apply (le_div_iff₀' hw).1
  rw [mul_div_assoc]
  exact he.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (by omega)) (div_nonneg hA hw.le))


/-- The commutator estimate only tests products in which both derivative
words are nonempty. In particular, a new top order derivative of the
velocity is multiplied by a first derivative of the transported field. -/
theorem Step.weighted_jets (h : Step C S f a b v) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hf : AtMost k m f D) (hv : ∀ t ∈ Icc 0 S, ∀ x, ‖v t x‖ ≤ L)
    (hB : B = 2 * (k : ℝ) * L + 2 ^ (m+1) * L + 1)
    (hprod : ∀ t ∈ Icc 0 S, ∀ x, ∀ R : ℝ, 0 ≤ R → D ≤ R * Real.exp (-B * t) →
      (∀ q : Word, q.length ≤ m → W k x * |J q b t x| ≤ R) →
      ∀ i j : Word, i.length + j.length ≤ m + 1 → 0 < i.length → 0 < j.length →
        W k x * |J i b t x| * ‖jet j (v t) x‖ ≤ L * R) :
    ∀ t ∈ Icc 0 S, ∀ p : Word, p.length ≤ m → ∀ x,
      W k x * |J p b t x| * Real.exp (-B * t) ≤ D := by
  obtain ⟨M, hM⟩ := h.bounded
  refine weighted_bound (m := m) (k := k) (T := fun p => J p b)
    (F := fun p t x => -jet p (PicardJets.adv (b t) (v t)) x +
      PicardJets.adv (jet p (b t)) (v t) x)
    h.positive hD (fun _ ht => trajectory h.positive h.velocitySmooth hM ht) hv hB ?_ ?_ ?_
  · intro p hp x
    change W k x * |jet p (b 0) x| ≤ D
    rw [h.initial]
    exact hf p hp x
  · exact fun _ hX p _ ht => h.toPassive.jet_along p hX ht
  intro t ht x p hp R hR hr hnow
  have hs : ContDiff ℝ ∞ (b t) := h.smooth.comp_contDiff
    ((contDiff_const (c := t)).prodMk contDiff_id) (fun _ => ⟨ht, trivial⟩)
  have hz : ContDiff ℝ ∞ (v t) := h.velocitySmooth.comp_contDiff
    ((contDiff_const (c := t)).prodMk contDiff_id) (fun _ => ⟨ht, trivial⟩)
  rw [mul_assoc _ L R]
  exact comm_bound hs hz hp (mul_nonneg hL hR)
    (fun i j hij => hprod t ht x R hR hr hnow i j (by omega))

theorem Step.frozen_bound (h : Step C S f a b v) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hf : AtMost k m f D)
    (hv : ∀ t ∈ Icc 0 S, ∀ p : Word, p.length ≤ m → ∀ x, ‖jet p (v t) x‖ ≤ L)
    (hB : B = 2 * (k : ℝ) * L + 2 ^ (m+1) * L + 1) :
    ∀ t ∈ Icc 0 S, AtMost k m (b t) (D * Real.exp (B * t)) := by
  have hu := h.weighted_jets hL hD hf (fun t ht => hv t ht [] (Nat.zero_le m)) hB (by
    intro t ht x R hR _ hnow i j hij hi hj
    rw [mul_comm L]
    exact mul_le_mul (hnow i (by omega)) (hv t ht j (by omega) x) (norm_nonneg _) hR)
  intro t ht p hp x
  have hx := hu t ht p hp x
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv] at hx
  exact (div_le_iff₀ (Real.exp_pos _)).mp hx

/-- Every frozen step propagates all polynomially weighted spatial
derivatives for its full interval of definition. -/
theorem Step.frozen_jets (h : Step C S f a b v) (hC : 0 ≤ C)
    (hf : ∀ k m : ℕ, ∃ D : ℝ, 0 ≤ D ∧ AtMost k m f D)
    (ha : ∀ m : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc 0 S, AtMost 2 m (a t) D)
    (k m : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Icc 0 S, AtMost k m (b t) A := by
  obtain ⟨D,hD,hinit⟩ := hf k m
  obtain ⟨A,hA,hprev⟩ := ha m
  let B := 2 * (k : ℝ) * (C*A) + 2 ^ (m+1) * (C*A) + 1
  have hB : 0 ≤ B := by unfold B; positivity
  have hv (t) (ht : t ∈ Icc 0 S) (p : Word) (hp : p.length ≤ m) :=
    h.velocityBound t ht p A hA (hprev t ht p hp)
  have hu := h.frozen_bound (B := B) (mul_nonneg hC hA) hD hinit hv rfl
  refine ⟨D * Real.exp (B * S), by positivity, fun t ht p hp x => ?_⟩
  exact (hu t ht p hp x).trans (mul_le_mul_of_nonneg_left
    (Real.exp_monotone (mul_le_mul_of_nonneg_left ht.2 hB)) hD)

end Gsqg.Plane.Local

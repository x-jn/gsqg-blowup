module

public import Gsqg.Plane.Local.Weighted

/-!
# A common planar Picard interval and weighted contraction

One small interval depending only on the zeroth and first weighted
derivatives of the datum suffices for every order and weight. The
iteration contracts in a time-weighted supremum norm on the plane.
-/

@[expose] public section
noncomputable section

open Set Filter Gsqg.MixedDeriv
open scoped ContDiff Topology

namespace Gsqg.Plane.Local

variable {C S M A B D R : ℝ} {m k : ℕ} {w : ℕ → Path} {v : ℕ → Velocity} {f : Field}

/-- Lifetime used simultaneously for all spatial orders. -/
def duration (C M : ℝ) : ℝ := Real.log 2 / (8 * (C * (2 * M)) + 1)

theorem duration_pos (hC : 0 ≤ C) (hM : 0 ≤ M) : 0 < duration C M :=
  div_pos (Real.log_pos (by norm_num)) (by positivity)

private theorem exp_duration (hC : 0 ≤ C) (hM : 0 ≤ M) (hS : S ≤ duration C M)
    {t : ℝ} (ht : t ∈ Icc 0 S) :
    Real.exp ((8 * (C * (2 * M)) + 1) * t) ≤ 2 := by
  have hpos : 0 < 8 * (C * (2 * M)) + 1 := by positivity
  exact (Real.exp_monotone ((le_div_iff₀' hpos).mp (ht.2.trans hS))).trans_eq
    (Real.exp_log (by norm_num))

theorem uniform_first (hC : 0 ≤ C) (hM : 0 ≤ M) (hS : S ≤ duration C M)
    (hg : AtMost 2 1 f M)
    (h : ∀ n, Step C S f (w n) (w (n+1)) (v n)) (h0 : ∀ t ∈ Icc 0 S, w 0 t = f)
    (n : ℕ) : ∀ t ∈ Icc 0 S, AtMost 2 1 (w n t) (2 * M) := by
  induction n with
  | zero =>
    intro t ht
    rw [h0 t ht]
    exact fun p hp x => (hg p hp x).trans (by linarith)
  | succ n ih =>
    have hv (t) (ht : t ∈ Icc 0 S) (p : Word) (hp : p.length ≤ 1) :=
      (h n).velocityBound t ht p (2*M) (by positivity) (ih t ht p hp)
    have hu := (h n).frozen_bound (B := 8 * (C * (2 * M)) + 1)
      (by positivity : 0 ≤ C * (2 * M)) hM hg hv (by norm_num; ring)
    intro t ht p hp x
    refine (hu t ht p hp x).trans ?_
    exact (mul_le_mul_of_nonneg_left (exp_duration hC hM hS ht) hM).trans_eq (mul_comm M 2)

private theorem uniform_first_weight (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hD : 0 ≤ D) (hf : AtMost k 1 f D)
    (h : ∀ n, Step C S f (w n) (w (n+1)) (v n)) (h0 : ∀ t ∈ Icc 0 S, w 0 t = f)
    (hu : ∀ n t, t ∈ Icc 0 S → AtMost 2 1 (w n t) R) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n t, t ∈ Icc 0 S → AtMost k 1 (w n t) A := by
  let B := 2 * (k : ℝ) * (C*R) + 2 ^ (1+1) * (C*R) + 1
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨D * Real.exp (B * S), by positivity, ?_⟩
  intro n t ht p hp x
  cases n with
  | zero =>
    rw [h0 t ht]
    exact (hf p hp x).trans (le_mul_of_one_le_right hD
      (Real.one_le_exp_iff.mpr (mul_nonneg hB (h 0).positive.le)))
  | succ n =>
    have hv (r) (hr : r ∈ Icc 0 S) (q : Word) (hq : q.length ≤ 1) :=
      (h n).velocityBound r hr q R hR (hu n r hr q hq)
    have hb := (h n).frozen_bound (B := B) (mul_nonneg hC hR) hD hf hv rfl t ht p hp x
    exact hb.trans (mul_le_mul_of_nonneg_left
      (Real.exp_monotone (mul_le_mul_of_nonneg_left ht.2 hB)) hD)

/-- An exponential barrier supplies the next derivative at the fixed horizon.
If the differentiated velocity receives the top order, the scalar receives
just one derivative. Otherwise the velocity is already bounded. -/
private theorem uniform_next (hC : 0 ≤ C) (hm : 1 ≤ m) (hk : 2 ≤ k)
    (hD : 0 ≤ D) (hf : AtMost k (m+1) f D)
    (h : ∀ n, Step C S f (w n) (w (n+1)) (v n)) (h0 : ∀ t ∈ Icc 0 S, w 0 t = f)
    (hA : 0 ≤ A) (hlo : ∀ n t, t ∈ Icc 0 S → AtMost k m (w n t) A) :
    ∃ D' : ℝ, 0 ≤ D' ∧ ∀ n t, t ∈ Icc 0 S → AtMost k (m+1) (w n t) D' := by
  let B := 2 * (k : ℝ) * (C*A) + 2 ^ (m+1+1) * (C*A) + 1
  have hB : 0 ≤ B := by unfold B; positivity
  have hv (n t) (ht : t ∈ Icc 0 S) (p : Word) (hp : p.length ≤ m) :
      ∀ x, ‖jet p (v n t) x‖ ≤ C*A :=
    (h n).velocityBound t ht p A hA fun y =>
      (mul_le_mul_of_nonneg_right (W_mono hk y) (abs_nonneg _)).trans (hlo n t ht p hp y)
  have hw (n : ℕ) : ∀ t ∈ Icc 0 S, ∀ p : Word, p.length ≤ m+1 → ∀ x,
      W k x * |J p (w n) t x| * Real.exp (-B * t) ≤ D := by
    induction n with
    | zero =>
      intro t ht p hp x
      change W k x * |jet p (w 0 t) x| * Real.exp (-B * t) ≤ D
      rw [h0 t ht]
      exact (mul_le_of_le_one_right (mul_nonneg (W_nonneg _ _) (abs_nonneg _))
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr hB) ht.1))).trans (hf p hp x)
    | succ n ih =>
      refine (h n).weighted_jets (mul_nonneg hC hA) hD hf
        (fun t ht => hv n t ht [] (Nat.zero_le m)) rfl ?_
      intro t ht x R hR htop hnow i j hij hi hj
      by_cases hlow : j.length ≤ m
      · rw [mul_comm (C*A) R]
        exact mul_le_mul (hnow i (by omega)) (hv n t ht j hlow x) (norm_nonneg _) hR
      have hhigh : ∀ y, W 2 y * |J j (w n) t y| ≤ R := by
        intro y
        refine (mul_le_mul_of_nonneg_right (W_mono hk y) (abs_nonneg _)).trans ?_
        exact le_of_mul_le_mul_right ((ih t ht j (by omega) y).trans htop) (Real.exp_pos _)
      have hu := (h n).velocityBound t ht j R hR hhigh x
      exact (mul_le_mul (hlo (n+1) t ht i (by omega) x) hu (norm_nonneg _) hA).trans_eq
        (by ring)
  refine ⟨D * Real.exp (B * S), by positivity, fun n t ht p hp x => ?_⟩
  have hx := hw n t ht p hp x
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv] at hx
  exact ((div_le_iff₀ (Real.exp_pos _)).mp hx).trans (mul_le_mul_of_nonneg_left
    (Real.exp_monotone (mul_le_mul_of_nonneg_left ht.2 hB)) hD)

/-- The interval does not shrink with the order of differentiation or
the degree of spatial decay. -/
theorem uniform_jets (hC : 0 ≤ C) (hM : 0 ≤ M) (hS : S ≤ duration C M)
    (hg : AtMost 2 1 f M)
    (hf : ∀ k m : ℕ, ∃ D : ℝ, 0 ≤ D ∧ AtMost k m f D)
    (h : ∀ n, Step C S f (w n) (w (n+1)) (v n)) (h0 : ∀ t ∈ Icc 0 S, w 0 t = f)
    (k m : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n t, t ∈ Icc 0 S → AtMost k m (w n t) A := by
  let l := max k 2
  obtain ⟨D,hD,hinit⟩ := hf l 1
  have hfirst := uniform_first_weight hC (by positivity : 0 ≤ 2*M) hD hinit h h0
    (uniform_first hC hM hS hg h h0)
  have hall (j : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ n t, t ∈ Icc 0 S → AtMost l (j+1) (w n t) A := by
    induction j with
    | zero => exact hfirst
    | succ j ih =>
      obtain ⟨A, hA, ha⟩ := ih
      obtain ⟨R, hR, hr⟩ := hf l (j+1+1)
      exact uniform_next hC (by omega : 1 ≤ j+1) (le_max_right _ _) hR hr h h0 hA ha
  obtain ⟨A, hA, ha⟩ := hall m
  refine ⟨A, hA, fun n t ht p hp x => ?_⟩
  exact (mul_le_mul_of_nonneg_right (W_mono (le_max_left k 2) x) (abs_nonneg _)).trans
    (ha n t ht p (hp.trans (Nat.le_succ _)) x)

private theorem weighted_differential {g : Field} {x z : Point}
    (h : AtMost 2 1 g R) :
    W 2 x * |fderiv ℝ g x z| ≤ 2 * R * ‖z‖ := by
  have hb (i : Fin 2) := h [i] (by simp) x
  have h₁ := hb 0
  have h₂ := hb 1
  simp only [jet_cons, jet_nil, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one]
    at h₁ h₂
  rw [EnergyUnique.gradient_components]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (W_nonneg _ _)).trans ?_
  have h₁' := mul_le_mul h₁ (norm_fst_le z) (norm_nonneg _) ((mul_nonneg
    (W_nonneg _ _) (abs_nonneg _)).trans h₁)
  have h₂' := mul_le_mul h₂ (norm_snd_le z) (norm_nonneg _) ((mul_nonneg
    (W_nonneg _ _) (abs_nonneg _)).trans h₂)
  rw [abs_mul, abs_mul, ← Real.norm_eq_abs z.1, ← Real.norm_eq_abs z.2]
  linarith only [h₁', h₂']

private theorem diff_deriv {a b c d : Path} {u v : Velocity} {t : ℝ} {X : ℝ → Point}
    (h : Step C S f a b u) (g : Step C S f c d v)
    (hX : Transport.Trajectory S u X) (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (fun r => b r (X r) - d r (X r))
      (-(fderiv ℝ (d t) (X t) (u t (X t) - v t (X t)))) (Icc 0 S) t := by
  have hd := (h.toPassive.jet_along [] hX ht).sub (g.toPassive.jet_along [] hX ht)
  refine hd.congr_deriv ?_
  simp only [jet_nil, PicardJets.adv, map_sub]
  ring

/-- One Picard update halves a bound for the difference of any two
previous iterates in the weighted norm. -/
private theorem contract {a b c d : Path} {u v : Velocity}
    (hR : 0 ≤ R) (hD : 0 ≤ D) (hB : B = 8 * (C*R) + 1)
    (h : Step C S f a b u) (g : Step C S f c d v)
    (ha : ∀ t ∈ Icc 0 S, AtMost 2 1 (a t) R)
    (hd : ∀ t ∈ Icc 0 S, AtMost 2 1 (d t) R)
    (hu : ∀ t ∈ Icc 0 S, ∀ A : ℝ, 0 ≤ A →
      (∀ y, W 2 y * |a t y - c t y| ≤ A) → ∀ x, ‖u t x - v t x‖ ≤ C * A)
    (hprev : ∀ t ∈ Icc 0 S, ∀ x, W 2 x * |a t x - c t x| * Real.exp (-B * t) ≤ D) :
    ∀ t ∈ Icc 0 S, ∀ x, W 2 x * |b t x - d t x| * Real.exp (-B * t) ≤ D / 2 := by
  have hv (t) (ht : t ∈ Icc 0 S) : ∀ x, ‖u t x‖ ≤ C*R :=
    h.velocityBound t ht [] R hR (ha t ht [] (by simp))
  obtain ⟨M, hM⟩ := h.bounded
  intro t ht x
  refine weighted_bound (m := 0) (k := 2) (H := 4 * (C*R))
    (T := fun _ r z => b r z - d r z)
    (F := fun _ r z => -(fderiv ℝ (d r) z (u r z - v r z)))
    h.positive (by positivity : 0 ≤ D / 2)
    (fun _ hr => trajectory h.positive h.velocitySmooth hM hr) hv
    (by rw [hB]; norm_num; ring) ?_ ?_ ?_ t ht [] (by simp) x
  · intro p hp y
    rw [h.initial, g.initial, sub_self, abs_zero, mul_zero]
    positivity
  · exact fun _ hX _ _ hr => diff_deriv h g hX hr
  intro r hr y p hp A hA htop _
  have hdiff (z) : W 2 z * |a r z - c r z| ≤ 2 * A := by
    apply le_of_mul_le_mul_right _ (Real.exp_pos (-B * r))
    exact (hprev r hr z).trans (by linarith only [htop])
  have hvel := hu r hr (2 * A) (by positivity) hdiff y
  rw [abs_neg]
  refine (weighted_differential (hd r hr)).trans ?_
  exact (mul_le_mul_of_nonneg_left hvel (by positivity : 0 ≤ 2*R)).trans_eq (by ring)

/-- Decay with the smaller of the two iteration indices. The bound holds at
every point, including both faces of the time interval. -/
theorem geometric (hC : 0 ≤ C) (hM : 0 ≤ M) (hS : S ≤ duration C M)
    (hg : AtMost 2 1 f M)
    (h : ∀ n, Step C S f (w n) (w (n+1)) (v n)) (h0 : ∀ t ∈ Icc 0 S, w 0 t = f)
    (hd : ∀ i j t, t ∈ Icc 0 S → ∀ A : ℝ, 0 ≤ A →
      (∀ y, W 2 y * |w i t y - w j t y| ≤ A) → ∀ x, ‖v i t x - v j t x‖ ≤ C * A)
    (N i j : ℕ) (hi : N ≤ i) (hj : N ≤ j) (t : ℝ) (ht : t ∈ Icc 0 S) (x : Point) :
    W 2 x * |w i t x - w j t x| ≤ 8 * M * (1/2 : ℝ)^N := by
  let B := 8 * (C * (2 * M)) + 1
  have hB : 0 ≤ B := by unfold B; positivity
  have hu := uniform_first hC hM hS hg h h0
  have he (n l r : ℕ) (hl : n ≤ l) (hr : n ≤ r) : ∀ s ∈ Icc 0 S, ∀ y,
      W 2 y * |w l s y - w r s y| * Real.exp (-B * s) ≤ 4 * M * (1/2 : ℝ)^n := by
    induction n generalizing l r with
    | zero =>
      intro s hs y
      rw [pow_zero, mul_one]
      refine (mul_le_of_le_one_right (mul_nonneg (W_nonneg _ _) (abs_nonneg _))
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hB) hs.1))).trans ?_
      refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (W_nonneg _ _)).trans ?_
      rw [mul_add]
      have hw (q : ℕ) : W 2 y * |w q s y| ≤ 2 * M := hu q s hs [] (by simp) y
      linarith only [hw l, hw r]
    | succ n ih =>
      cases l with
      | zero => exact False.elim (Nat.not_succ_le_zero _ hl)
      | succ l =>
        cases r with
        | zero => exact False.elim (Nat.not_succ_le_zero _ hr)
        | succ r =>
          have hprev := ih l r (Nat.le_of_succ_le_succ hl) (Nat.le_of_succ_le_succ hr)
          have hc := contract (B := B) (by positivity : 0 ≤ 2*M)
            (by positivity : 0 ≤ 4 * M * (1/2 : ℝ)^n) rfl (h l) (h r)
            (hu l) (hu (r+1)) (hd l r) hprev
          exact fun s hs y => (hc s hs y).trans_eq (by rw [pow_succ]; ring)
  have hx := he N i j hi hj t ht x
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv] at hx
  exact ((div_le_iff₀ (Real.exp_pos _)).mp hx).trans
    ((mul_le_mul_of_nonneg_left (exp_duration hC hM hS ht) (by positivity)).trans_eq (by ring))

theorem uniformCauchy (hC : 0 ≤ C) (hM : 0 ≤ M) (hS : S ≤ duration C M)
    (hg : AtMost 2 1 f M)
    (h : ∀ n, Step C S f (w n) (w (n+1)) (v n)) (h0 : ∀ t ∈ Icc 0 S, w 0 t = f)
    (hd : ∀ i j t, t ∈ Icc 0 S → ∀ A : ℝ, 0 ≤ A →
      (∀ y, W 2 y * |w i t y - w j t y| ≤ A) → ∀ x, ‖v i t x - v j t x‖ ≤ C * A) :
    UniformCauchySeqOn (fun n => (w n).uncurry) atTop (Slab S) := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  have ht : Tendsto (fun n : ℕ => 8 * M * (1/2 : ℝ)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1/2 : ℝ) by norm_num)
        (by norm_num)).const_mul (8 * M)
  obtain ⟨N,hN⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  refine ⟨N, fun i hi j hj z hz => ?_⟩
  rw [Real.dist_eq]
  exact lt_of_le_of_lt ((le_mul_of_one_le_left (abs_nonneg _) (one_le_W 2 z.2)).trans
    (geometric hC hM hS hg h h0 hd N i j hi hj z.1 hz.1 z.2)) hN

end Gsqg.Plane.Local

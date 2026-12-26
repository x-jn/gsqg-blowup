module

public import Gsqg.Plane.Local.Weights
public import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Bounded and rapidly decreasing coefficients on a closed time slab

The recursive regularity predicates record a first derivative in the three
coordinate directions at every level. This gives a product rule without a
multi-index expansion. An extra weight at infinity upgrades joint continuity
to uniform continuity with each polynomial weight.
-/

@[expose] public section

noncomputable section
open Set Filter Metric Module
open scoped ContDiff Topology

namespace Gsqg.Plane.Local

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {S : ℝ} {r : Bool} {n : ℕ} {f g : Z → F}

omit [NormedSpace ℝ F] in
theorem R0.congr (hf : R0 S r f) (h : EqOn g f (Slab S)) :
    R0 S r g := by
  refine ⟨hf.1.congr h, fun k hk => ?_⟩
  obtain ⟨M, hM, hm⟩ := hf.2 k hk
  exact ⟨M, hM, fun p hp => (h hp).symm ▸ hm p hp⟩

omit [NormedSpace ℝ F] in
theorem R0.add (hf : R0 S r f) (hg : R0 S r g) : R0 S r (f + g) := by
  refine ⟨hf.1.add hg.1, fun k hk => ?_⟩
  obtain ⟨M, hM, hm⟩ := hf.2 k hk
  obtain ⟨N, hN, hn⟩ := hg.2 k hk
  refine ⟨M + N, add_nonneg hM hN, fun p hp => ?_⟩
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (W_nonneg k p.2)).trans
  rw [mul_add]
  exact add_le_add (hm p hp) (hn p hp)

omit [NormedSpace ℝ F] in
theorem R0.neg (hf : R0 S r f) : R0 S r (-f) := by
  refine ⟨hf.1.neg, fun k hk => ?_⟩
  obtain ⟨M, hM, hm⟩ := hf.2 k hk
  exact ⟨M, hM, fun p hp => by simpa only [Pi.neg_apply, norm_neg] using hm p hp⟩

theorem R0.post (hf : R0 S r f) (T : F →L[ℝ] G) :
    R0 S r (fun p => T (f p)) := by
  refine ⟨T.continuous.comp_continuousOn hf.1, fun k hk => ?_⟩
  obtain ⟨M, hM, hm⟩ := hf.2 k hk
  refine ⟨‖T‖ * M, by positivity, fun p hp => ?_⟩
  apply (mul_le_mul_of_nonneg_left (T.le_opNorm _) (W_nonneg k p.2)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hm p hp) (norm_nonneg _)

theorem R0.mul {a b : Z → ℝ} (ha : R0 S r a) (hb : R0 S false b) :
    R0 S r (a * b) := by
  refine ⟨ha.1.mul hb.1, fun k hk => ?_⟩
  obtain ⟨M, hM, hm⟩ := ha.2 k hk
  obtain ⟨N, hN, hn⟩ := hb.2 0 (.inr rfl)
  refine ⟨M * N, by positivity, fun p hp => ?_⟩
  rw [Pi.mul_apply, norm_mul, ← mul_assoc]
  exact mul_le_mul (hm p hp) (by simpa [W] using hn p hp) (norm_nonneg _) hM

theorem Reg.base (hf : Reg S r n f) : R0 S r f := by
  cases n with
  | zero => exact hf
  | succ n => exact hf.1

theorem Reg.down (hf : Reg S r (n+1) f) : Reg S r n f := by
  induction n generalizing f with
  | zero => exact hf.1
  | succ n ih =>
    obtain ⟨h, a, b, c, ha, hb, hc, hd⟩ := hf
    exact ⟨h, a, b, c, ih ha, ih hb, ih hc, hd⟩

theorem Reg.congr (hf : Reg S r n f) (h : EqOn g f (Slab S)) :
    Reg S r n g := by
  cases n with
  | zero => exact hf.base.congr h
  | succ n =>
    obtain ⟨h₀, a, b, c, ha, hb, hc, hd⟩ := hf
    exact ⟨h₀.congr h, a, b, c, ha, hb, hc, fun p hp => (hd p hp).congr h (h hp)⟩

theorem Reg.add (hf : Reg S r n f) (hg : Reg S r n g) : Reg S r n (f + g) := by
  induction n generalizing f g with
  | zero => exact hf.base.add hg.base
  | succ n ih =>
    obtain ⟨h₀, a, b, c, ha, hb, hc, hd⟩ := hf
    obtain ⟨h₁, x, y, z, hx, hy, hz, he⟩ := hg
    refine ⟨h₀.add h₁, a+x, b+y, c+z, ih ha hx, ih hb hy, ih hc hz, fun p hp => ?_⟩
    refine ((hd p hp).add (he p hp)).congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    change assemble (a p) (b p) (c p) w + assemble (x p) (y p) (z p) w = _
    simp only [Pi.add_apply, assemble_apply, smul_add]
    abel

theorem Reg.neg (hf : Reg S r n f) : Reg S r n (-f) := by
  induction n generalizing f with
  | zero => exact hf.base.neg
  | succ n ih =>
    obtain ⟨h₀, a, b, c, ha, hb, hc, hd⟩ := hf
    refine ⟨h₀.neg, -a, -b, -c, ih ha, ih hb, ih hc, fun p hp => ?_⟩
    refine (hd p hp).neg.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    change -(assemble (a p) (b p) (c p) w) = _
    simp only [Pi.neg_apply, assemble_apply, smul_neg]
    abel

theorem Reg.post (hf : Reg S r n f) (T : F →L[ℝ] G) :
    Reg S r n (fun p => T (f p)) := by
  induction n generalizing f with
  | zero => exact hf.base.post T
  | succ n ih =>
    obtain ⟨h₀, a, b, c, ha, hb, hc, hd⟩ := hf
    refine ⟨h₀.post T, _, _, _, ih ha, ih hb, ih hc, fun p hp => ?_⟩
    have ht := T.hasFDerivAt.comp_hasFDerivWithinAt p (hd p hp)
    refine ht.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    simp only [ContinuousLinearMap.comp_apply, assemble_apply, map_add, map_smul]

theorem Reg.fst {v : Z → Point} (hv : Reg S r n v) :
    Reg S r n (fun p => (v p).1) :=
  hv.post (ContinuousLinearMap.fst ℝ ℝ ℝ)

theorem Reg.snd {v : Z → Point} (hv : Reg S r n v) :
    Reg S r n (fun p => (v p).2) :=
  hv.post (ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- Multiplication by a bounded coefficient preserves rapid decay at every order. -/
theorem Reg.mul {u v : Z → ℝ} (hu : Reg S r n u) (hv : Reg S false n v) :
    Reg S r n (u * v) := by
  induction n generalizing u v with
  | zero => exact hu.base.mul hv.base
  | succ n ih =>
    have hu' := hu.down
    have hv' := hv.down
    obtain ⟨h₀, a, b, c, ha, hb, hc, hd⟩ := hu
    obtain ⟨h₁, x, y, z, hx, hy, hz, he⟩ := hv
    refine ⟨h₀.mul h₁, u*x + a*v, u*y + b*v, u*z + c*v,
      (ih hu' hx).add (ih ha hv'), (ih hu' hy).add (ih hb hv'),
      (ih hu' hz).add (ih hc hv'), fun p hp => ?_⟩
    refine ((hd p hp).mul (he p hp)).congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    change u p * assemble (x p) (y p) (z p) w + v p * assemble (a p) (b p) (c p) w = _
    simp only [Pi.add_apply, Pi.mul_apply, assemble_apply, smul_eq_mul]
    ring

private abbrev timeProj := ContinuousLinearMap.fst ℝ ℝ Point
private abbrev firstProj :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Point)
private abbrev secondProj :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Point)

theorem R0.assembled {a b c : Z → F} (ha : R0 S r a) (hb : R0 S r b) (hc : R0 S r c) :
    R0 S r (fun p => assemble (a p) (b p) (c p)) := by
  let T := ContinuousLinearMap.smulRightL ℝ ℝ ℝ Z F
  exact ((ha.post (T timeProj)).add (hb.post (T firstProj))).add (hc.post (T secondProj))

theorem Reg.contDiffOn (hf : Reg S r n f) (hS : 0 < S) :
    ContDiffOn ℝ n f (Slab S) := by
  induction n generalizing f with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact hf.base.1
  | succ n ih =>
    obtain ⟨_, a, b, c, ha, hb, hc, hd⟩ := hf
    have hs : UniqueDiffOn ℝ (Slab S) := (uniqueDiffOn_Icc hS).prod uniqueDiffOn_univ
    rw [Nat.cast_succ, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hs]
    refine ⟨by simp, fun p => assemble (a p) (b p) (c p), ?_, hd⟩
    let T := ContinuousLinearMap.smulRightL ℝ ℝ ℝ Z F
    exact (((T timeProj).contDiff.comp_contDiffOn (ih ha)).add
      ((T firstProj).contDiff.comp_contDiffOn (ih hb))).add
        ((T secondProj).contDiff.comp_contDiffOn (ih hc))

omit [NormedSpace ℝ F] in
/-- Every spatial slice of a continuous coefficient on the slab is continuous. -/
theorem R0.slice (hf : R0 S r f) {t : ℝ} (ht : t ∈ Icc 0 S) :
    Continuous (fun x => f (t,x)) :=
  hf.1.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨ht, trivial⟩)

private theorem weight_compare (k : ℕ) {x y : Point} (hd : dist x y ≤ 1) :
    W k x ≤ 5^k * W k y := by
  have h := norm_le_norm_add_const_of_dist_le hd
  have h' : ‖x‖^2 ≤ (‖y‖ + 1)^2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  have hq : Q x ≤ 5 * Q y := by
    nlinarith only [h', (Q_bounds x).2, (Q_bounds y).1,
      sq_nonneg (‖y‖ - 1), sq_nonneg ‖y‖]
  rw [W, W, ← mul_pow]
  exact pow_le_pow_left₀ (Q_pos _).le hq k

omit [NormedSpace ℝ F] in
private theorem weight_tail (k : ℕ) (p : Z) {M R : ℝ}
    (hp : R ≤ ‖p.2‖) (h : W (k+1) p.2 * ‖f p‖ ≤ M) :
    W k p.2 * ‖f p‖ * R ≤ M := by
  have h' : R ≤ Q p.2 := by nlinarith only [hp, (Q_bounds p.2).1, sq_nonneg (‖p.2‖-1)]
  apply (mul_le_mul_of_nonneg_left h' (mul_nonneg (W_nonneg k p.2) (norm_nonneg (f p)))).trans
  rw [mul_right_comm, ← W_succ]
  exact h

omit [NormedSpace ℝ F] in
/-- Joint translations are small uniformly in space and time, with any fixed
polynomial weight on the original spatial argument. -/
theorem R0.uniform (hf : R0 S true f) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ Slab S, ∀ q ∈ Slab S, dist q p < δ →
      W k p.2 * ‖f q - f p‖ ≤ ε := by
  obtain ⟨M,hM,hm⟩ := hf.2 (k+1) (.inl rfl)
  let R := (5^k * M + M) / ε + 1
  have hR : 0 < R := by unfold R; positivity
  let K₀ := Icc 0 S ×ˢ closedBall (0 : Point) (R+2)
  have hc : IsCompact K₀ := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hs : K₀ ⊆ Slab S := fun _ hp => ⟨hp.1,trivial⟩
  let B := (1 + 2 * (R+2)^2)^k
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous (hf.1.mono hs)) _ (div_pos hε hB)
  refine ⟨min δ 1, lt_min hδ one_pos, fun p hp q hq hqp => ?_⟩
  have hdist : dist q.2 p.2 ≤ 1 := by
    rw [Prod.dist_eq] at hqp
    exact (le_max_right _ _).trans (hqp.le.trans (min_le_right _ _))
  by_cases hnear : ‖p.2‖ ≤ R+1
  · have hpK : p ∈ K₀ := ⟨hp.1, mem_closedBall_zero_iff.mpr (by linarith)⟩
    have hqK : q ∈ K₀ :=
      ⟨hq.1, mem_closedBall_zero_iff.mpr (by linarith [norm_le_norm_add_const_of_dist_le hdist])⟩
    have hsmall := hd q hqK p hpK (hqp.trans_le (min_le_left _ _))
    rw [dist_eq_norm] at hsmall
    have hw : W k p.2 ≤ B := by
      apply pow_le_pow_left₀ (Q_pos _).le
      have hh : ‖p.2‖^2 ≤ (R+2)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) (by linarith) _
      linarith [(Q_bounds p.2).2]
    exact (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans
      ((le_div_iff₀' hB).mp hsmall.le)
  · have hdist' : dist p.2 q.2 ≤ 1 := (dist_comm _ _).le.trans hdist
    have hqr : R ≤ ‖q.2‖ := by linarith [norm_le_norm_add_const_of_dist_le hdist']
    have hpr : R ≤ ‖p.2‖ := by linarith
    have hpt := weight_tail (f := f) k p hpr (hm p hp)
    have hqt := weight_tail (f := f) k q hqr (hm q hq)
    have hqt' : W k p.2 * ‖f q‖ * R ≤ 5^k * M := by
      calc
        _ ≤ 5^k * W k q.2 * ‖f q‖ * R := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (weight_compare k hdist') (norm_nonneg _)) hR.le
        _ = 5^k * (W k q.2 * ‖f q‖ * R) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hqt (by positivity)
    have hsum : 5^k * M + M ≤ ε * R := by
      rw [show ε * R = 5^k * M + M + ε by
        unfold R
        rw [mul_add, mul_div_cancel₀ _ hε.ne', mul_one]]
      exact le_add_of_nonneg_right hε.le
    apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (W_nonneg k p.2)).trans
    apply le_of_mul_le_mul_right _ hR
    rw [mul_add (W k p.2), add_mul]
    exact (add_le_add hqt' hpt).trans hsum

/-- The first-order Taylor estimate is uniform in the closed slab. -/
theorem R0.taylor {D : Z → Z →L[ℝ] F} (hD : R0 S true D)
    (hd : ∀ p ∈ Slab S, HasFDerivWithinAt f (D p) (Slab S) p)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ Slab S, ∀ q ∈ Slab S, dist q p < δ →
      W k p.2 * ‖f q - f p - D p (q-p)‖ ≤ ε * ‖q-p‖ := by
  obtain ⟨δ,hδ,hsmall⟩ := hD.uniform k hε
  refine ⟨δ,hδ,fun p hp q hq hqp => ?_⟩
  let U := Slab S ∩ ball p δ
  have hc : Convex ℝ U :=
    ((convex_Icc _ _).prod convex_univ).inter (convex_ball _ _)
  have hu : ∀ z ∈ U, HasFDerivWithinAt f (D z) U z :=
    fun z hz => (hd z hz.1).mono inter_subset_left
  have hb : ∀ z ∈ U, ‖D z - D p‖ ≤ ε / W k p.2 :=
    fun z hz => (le_div_iff₀' (W_pos k _)).mpr (hsmall p hp z hz.1 hz.2)
  have hr := hc.norm_image_sub_le_of_norm_hasFDerivWithin_le' hu hb
    (show p ∈ U from ⟨hp,mem_ball_self hδ⟩) (show q ∈ U from ⟨hq,hqp⟩)
  rw [div_mul_eq_mul_div] at hr
  exact (le_div_iff₀' (W_pos k _)).mp hr

end Gsqg.Plane.Local

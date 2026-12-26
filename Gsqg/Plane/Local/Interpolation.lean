module

public import Gsqg.Plane.Local.Basic
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Interpolation for a uniformly bounded family of rapidly decreasing spatial jets

A one-dimensional difference quotient in each coordinate gives a uniform
Cauchy estimate for the next derivative. Polynomial weights can then be
restored by an estimate at twice the requested weight.
-/

@[expose] public section

noncomputable section
open Set Filter Module
open scoped ContDiff Topology

namespace Gsqg.Plane.Local

/-- Estimate the derivative at the origin by sampling the function on
`[0,h]`. The loss in the sampling error is linear in the step size. -/
theorem finite_difference_bound {g a b : ℝ → ℝ} {M D h : ℝ}
    (hh : 0 < h) (hM : 0 ≤ M)
    (hg : ∀ r, HasDerivAt g (a r) r) (ha : ∀ r, HasDerivAt a (b r) r)
    (hb : ∀ r, |b r| ≤ M) (hd : ∀ r, |g r| ≤ D) :
    |a 0| ≤ M * h + 2 * D / h := by
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope g a hh
    (fun r _ => (hg r).continuousAt.continuousWithinAt) (fun r _ => hg r)
  have hdiff : |a 0 - a c| ≤ M * h := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := a) (f' := b)
      (fun r _ => (ha r).hasDerivWithinAt)
      (fun r _ => by simpa only [Real.norm_eq_abs] using hb r)
      c (Ioo_subset_Icc_self hc)
    rw [Real.norm_eq_abs, sub_zero, abs_sub_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_left hc.2.le hM)
  have hslope : |a c| ≤ 2 * D / h := by
    rw [he, sub_zero, abs_div, abs_of_pos hh]
    apply div_le_div_of_nonneg_right _ hh.le
    exact (abs_sub _ _).trans ((add_le_add (hd _) (hd _)).trans_eq (two_mul D).symm)
  simpa only [sub_zero] using (abs_sub_le (a 0) (a c) 0).trans
    (add_le_add hdiff (show |a c - 0| ≤ 2 * D / h by simpa using hslope))

private theorem jet_line {f : Field} (hf : ContDiff ℝ ∞ f)
    (a : Fin 2) (p : Word) (x : Point) (s : ℝ) :
    HasDerivAt (fun r : ℝ => MixedDeriv.jet p f (x + r • Basis.finTwoProd ℝ a))
      (MixedDeriv.jet (a :: p) f (x + s • Basis.finTwoProd ℝ a)) s := by
  have h := ((MixedDeriv.jet_smooth hf p).differentiable (by simp)
    (x + s • Basis.finTwoProd ℝ a)).hasFDerivAt
  have hv : HasDerivAt (fun r : ℝ => x + r • Basis.finTwoProd ℝ a)
      (Basis.finTwoProd ℝ a) s := by
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const (Basis.finTwoProd ℝ a)).const_add x
  exact h.comp_hasDerivAt s hv

variable {S : ℝ} {w : ℕ → Path}

/-- Uniform convergence at order zero and bounded higher spatial derivatives
give the Cauchy property of each word on the full closed slab. -/
theorem jet_cauchy
    (h0 : UniformCauchySeqOn (fun i => (w i).uncurry) atTop (Slab S))
    (hs : ∀ i t, t ∈ Icc 0 S → ContDiff ℝ ∞ (w i t))
    (hb : ∀ m, ∃ M : ℝ, 0 ≤ M ∧ ∀ i t, t ∈ Icc 0 S → AtMost 0 m (w i t) M)
    (p : Word) :
    UniformCauchySeqOn (fun i => (J p (w i)).uncurry) atTop (Slab S) := by
  induction p with
  | nil => exact h0
  | cons a p ih =>
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨M, hM, hB⟩ := hb (a :: a :: p).length
    let h := ε / (2 * (2 * M + 1))
    let D := ε * h / 4
    have hh : 0 < h := by unfold h; positivity
    have hD : 0 < D := by unfold D; positivity
    obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp ih D hD
    refine ⟨N, fun i hi j hj z hz => ?_⟩
    let X : ℝ → Point := fun r => z.2 + r • Basis.finTwoProd ℝ a
    let d (q : Word) (r : ℝ) := J q (w i) z.1 (X r) - J q (w j) z.1 (X r)
    have hd (q : Word) (r : ℝ) : HasDerivAt (d q) (d (a :: q) r) r :=
      (jet_line (hs i _ hz.1) a q z.2 r).sub (jet_line (hs j _ hz.1) a q z.2 r)
    have hsmall (r : ℝ) : |d p r| ≤ D := by
      have hx := hN i hi j hj (z.1, X r) ⟨hz.1, trivial⟩
      rw [Real.dist_eq] at hx
      exact hx.le
    have hlarge (r : ℝ) : |d (a :: a :: p) r| ≤ 2 * M := by
      rw [two_mul]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · simpa only [W, pow_zero, one_mul] using hB i _ hz.1 (a :: a :: p) le_rfl (X r)
      · simpa only [W, pow_zero, one_mul] using hB j _ hz.1 (a :: a :: p) le_rfl (X r)
    have hfd := finite_difference_bound hh (by positivity : 0 ≤ 2 * M)
      (hd p) (hd (a :: p)) hlarge hsmall
    have he : 2 * (2 * M + 1) * h = ε := mul_div_cancel₀ _ (by positivity)
    have hq : 2 * D / h = ε / 2 := by
      rw [div_eq_iff hh.ne']
      unfold D
      ring
    have hres : |d (a :: p) 0| < ε := by rw [hq] at hfd; linarith only [hh, he, hfd]
    rw [Real.dist_eq]
    simpa only [d, X, zero_smul, add_zero, Function.uncurry] using hres


/-- A Cauchy estimate at weight zero and a uniform bound at twice the
weight imply the Cauchy estimate for the desired weight. -/
theorem weighted_cauchy {u : ℕ → Z → ℝ} (k : ℕ)
    (hu : UniformCauchySeqOn u atTop (Slab S))
    {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ i z, z ∈ Slab S → W (k + k) z.2 * |u i z| ≤ M) :
    UniformCauchySeqOn (fun i z => W k z.2 * u i z) atTop (Slab S) := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  have hM' : 0 < 2 * M + 1 := by positivity
  obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp hu
    (ε ^ 2 / (2 * M + 1)) (by positivity)
  refine ⟨N, fun i hi j hj z hz => ?_⟩
  have hd := hN i hi j hj z hz
  rw [Real.dist_eq, lt_div_iff₀ hM'] at hd
  have hle : W (k + k) z.2 * |u i z - u j z| ≤ 2 * M + 1 := by
    refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (W_nonneg _ _)).trans ?_
    rw [mul_add, two_mul]
    exact (add_le_add (hb i z hz) (hb j z hz)).trans (le_add_of_nonneg_right zero_le_one)
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (W_nonneg _ _)]
  refine (sq_lt_sq₀ (mul_nonneg (W_nonneg _ _) (abs_nonneg _)) hε.le).mp ?_
  calc
    (W k z.2 * |u i z - u j z|)^2 =
        |u i z - u j z| * (W (k + k) z.2 * |u i z - u j z|) := by
      unfold W
      rw [pow_add]
      ring
    _ ≤ |u i z - u j z| * (2 * M + 1) := mul_le_mul_of_nonneg_left hle (abs_nonneg _)
    _ < ε^2 := hd

/-- The same limiting words work for all polynomial weights. The pointwise
limit is taken before introducing the weights. -/
theorem weighted_jet_limit
    (h0 : UniformCauchySeqOn (fun i => (w i).uncurry) atTop (Slab S))
    (hs : ∀ i t, t ∈ Icc 0 S → ContDiff ℝ ∞ (w i t))
    (hb : ∀ k m, ∃ M : ℝ, 0 ≤ M ∧ ∀ i t, t ∈ Icc 0 S → AtMost k m (w i t) M) :
    ∃ A : Word → Z → ℝ, ∀ (p : Word) (k : ℕ),
      TendstoUniformlyOn (fun i z => W k z.2 * J p (w i) z.1 z.2)
        (fun z => W k z.2 * A p z) atTop (Slab S) := by
  let A : Word → Z → ℝ := fun p z => limUnder atTop (fun i => J p (w i) z.1 z.2)
  refine ⟨A, fun p k => ?_⟩
  have hc := jet_cauchy h0 hs (hb 0) p
  obtain ⟨M, hM, hB⟩ := hb (k + k) p.length
  have hw := weighted_cauchy k hc hM (fun i z hz => hB i z.1 hz.1 p le_rfl z.2)
  exact hw.tendstoUniformlyOn_of_tendsto fun z hz =>
    ((hc.cauchySeq hz).tendsto_limUnder).const_mul (W k z.2)

variable {A : Word → Z → ℝ}

theorem unweighted_jet_limit
    (hA : ∀ (p : Word) (k : ℕ),
      TendstoUniformlyOn (fun i z => W k z.2 * J p (w i) z.1 z.2)
        (fun z => W k z.2 * A p z) atTop (Slab S)) (p : Word) :
    TendstoUniformlyOn (fun i => (J p (w i)).uncurry) (A p) atTop (Slab S) := by
  change TendstoUniformlyOn (fun i (z : Z) => J p (w i) z.1 z.2) (A p) atTop (Slab S)
  simpa only [W_zero, one_mul] using hA p 0

theorem weighted_limit_bound
    (hA : ∀ (p : Word) (k : ℕ),
      TendstoUniformlyOn (fun i z => W k z.2 * J p (w i) z.1 z.2)
        (fun z => W k z.2 * A p z) atTop (Slab S))
    (p : Word) (k : ℕ) {M : ℝ}
    (hb : ∀ i t, t ∈ Icc 0 S → AtMost k p.length (w i t) M) :
    ∀ z ∈ Slab S, W k z.2 * |A p z| ≤ M := by
  intro z hz
  exact le_of_tendsto (((unweighted_jet_limit hA p).tendsto_at hz).abs.const_mul (W k z.2))
    (Eventually.of_forall fun i => hb i _ hz.1 p le_rfl z.2)

/-- Each limit inherits joint continuity and all the uniform decay bounds. -/
theorem weighted_limit_rapid
    (hA : ∀ (p : Word) (k : ℕ),
      TendstoUniformlyOn (fun i z => W k z.2 * J p (w i) z.1 z.2)
        (fun z => W k z.2 * A p z) atTop (Slab S))
    (hc : ∀ i p, ContinuousOn (J p (w i)).uncurry (Slab S))
    (hb : ∀ k m, ∃ M : ℝ, 0 ≤ M ∧ ∀ i t, t ∈ Icc 0 S → AtMost k m (w i t) M)
    (p : Word) : R0 S true (A p) := by
  refine ⟨(unweighted_jet_limit hA p).continuousOn
    (Eventually.of_forall (fun i => hc i p)).frequently, fun k _ => ?_⟩
  obtain ⟨M, hM, hB⟩ := hb k p.length
  exact ⟨M, hM, fun z hz => by
    rw [Real.norm_eq_abs]
    exact weighted_limit_bound hA p k hB z hz⟩

end Gsqg.Plane.Local

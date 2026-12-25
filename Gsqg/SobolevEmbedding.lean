module

public import Gsqg.Parseval
public import Gsqg.Shear
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Topology.Algebra.IsUniformGroup.Order

@[expose] public section

/-!
# Sobolev interpolation on the torus

In ou:local(i), the L² differences of Picard iterates tend uniformly to
zero in time and the energies of the iterates stay bounded at every
fixed order. Here the Cauchy property is propagated to every order.
-/
noncomputable section
open Filter MeasureTheory Set
open scoped Real ContDiff Topology
namespace Gsqg.SobolevEmbedding
open Decay

/-- Squared Sobolev norm with normalized volume. -/
def energy (m : ℕ) (f : Field) : ℝ :=
  ∑' k, sobolevWeight m k * ‖fourier f k‖ ^ 2

variable {f g : Field}

theorem energy_nonneg (m : ℕ) (f : Field) : 0 ≤ energy m f :=
  tsum_nonneg fun _ => mul_nonneg (sobolevWeight_nonneg _ _) (sq_nonneg _)

theorem energy_zero (hf : Continuous f) :
    energy 0 f = ((2 * π)^2)⁻¹ * ∫ x in cell, f x ^ 2 := by
  simpa [energy, sobolevWeight] using (Parseval.parseval hf).tsum_eq

theorem smooth_sub (hf : SmoothPeriodic f) (hg : SmoothPeriodic g) :
    SmoothPeriodic (f - g) :=
  ⟨hf.1.sub hg.1, fun x k => by rw [Pi.sub_apply, hf.2, hg.2, Pi.sub_apply]⟩

theorem energy_sub (hf : SmoothPeriodic f) (hg : SmoothPeriodic g) (m : ℕ) :
    energy m (f - g) ≤ 2 * (energy m f + energy m g) := by
  refine hasSum_le ?_ (summable_sobolev (smooth_sub hf hg) m).hasSum
    (((summable_sobolev hf m).hasSum.add (summable_sobolev hg m).hasSum).mul_left 2)
  intro k
  simp only [Pi.sub_def, Parseval.fourier_sub hf.1.continuous hg.1.continuous]
  have h₀ : ‖fourier f k - fourier g k‖ ^ 2 ≤
      2 * (‖fourier f k‖ ^ 2 + ‖fourier g k‖ ^ 2) :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
      (by nlinarith [sq_nonneg (‖fourier f k‖ - ‖fourier g k‖)])
  exact (mul_le_mul_of_nonneg_left h₀ (sobolevWeight_nonneg m k)).trans_eq (by ring)

theorem interpolate (hf : SmoothPeriodic f) (m : ℕ) :
    energy m f ^ 2 ≤ energy 0 f * energy (2*m) f := by
  refine le_of_tendsto_of_tendsto
    ((summable_sobolev hf m).hasSum.pow 2)
    (Tendsto.mul (summable_sobolev hf 0).hasSum (summable_sobolev hf (2*m)).hasSum)
    (Eventually.of_forall fun s => ?_)
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (fun k _ => mul_nonneg (sobolevWeight_nonneg _ _) (sq_nonneg _))
    (fun k _ => mul_nonneg (sobolevWeight_nonneg _ _) (sq_nonneg _)) ?_
  intro k _
  rw [sobolevWeight, sobolevWeight, sobolevWeight, mul_comm 2 m, pow_mul]
  exact le_of_eq (by ring)

/-- Uniform Cauchy property in squared Sobolev norms over a time set. -/
def CauchyAt (I : Set ℝ) (u : ℕ → Path) (m : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, ∀ t ∈ I, energy m (u i t - u j t) < ε

variable {I : Set ℝ} {u : ℕ → Path}

theorem cauchy_zero (hs : ∀ i t, t ∈ I → SmoothPeriodic (u i t))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, ∀ t ∈ I,
      (∫ x in cell, (u i t x - u j t x) ^ 2) < ε) : CauchyAt I u 0 := by
  intro ε hε
  obtain ⟨N,hN⟩ := hc ((2 * π)^2 * ε) (by positivity)
  refine ⟨N, fun i hi j hj t ht => ?_⟩
  rw [energy_zero (smooth_sub (hs i t ht) (hs j t ht)).1.continuous,
    inv_mul_lt_iff₀ (by positivity : 0 < (2 * π)^2)]
  exact hN i hi j hj t ht

/-- Only a fixed finite order is needed for any given output order. -/
theorem cauchy_of_bounded (hs : ∀ i t, t ∈ I → SmoothPeriodic (u i t))
    (hc : CauchyAt I u 0) (m : ℕ)
    (hb : ∃ C : ℝ, ∀ i t, t ∈ I → energy (2*m) (u i t) ≤ C) : CauchyAt I u m := by
  obtain ⟨C,hC⟩ := hb
  intro ε hε
  have hpos : 0 < 4*|C|+1 := by positivity
  obtain ⟨N,hN⟩ := hc (ε^2 / (4*|C|+1)) (by positivity)
  refine ⟨N, fun i hi j hj t ht => ?_⟩
  have hub := (energy_sub (hs i t ht) (hs j t ht) (2*m)).trans
    (show _ ≤ 4*|C| + 1 by linarith [hC i t ht, hC j t ht, le_abs_self C])
  exact (sq_lt_sq₀ (energy_nonneg _ _) hε.le).mp
    (((interpolate (smooth_sub (hs i t ht) (hs j t ht)) m).trans
      (mul_le_mul_of_nonneg_left hub (energy_nonneg _ _))).trans_lt
        ((lt_div_iff₀ hpos).mp (hN i hi j hj t ht)))

/-- The gradient in the continuation criterion is controlled by H³. -/
theorem gradSup_le (hf : SmoothPeriodic f) :
    gradSup f ≤ ENNReal.ofReal (√2 * Shear.embedding 1 * Shear.H 3 f) :=
  iSup₂_le fun x _ => ENNReal.ofReal_le_ofReal (Shear.grad_bound hf x)

/-- The spatial jet of a trajectory. No extension across a time endpoint
is used to define the derivatives. -/
def jet (m : ℕ) (w : Path) (p : ℝ × Point) :=
  iteratedFDeriv ℝ m (w p.1) p.2

theorem jet_cauchy (hs : ∀ i t, t ∈ I → SmoothPeriodic (u i t))
    (m : ℕ) (hc : CauchyAt I u (m + 2)) :
    UniformCauchySeqOn (fun i => jet m (u i)) atTop (I ×ˢ univ) := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  have hpos := Shear.embedding_nonneg m
  have h₀ : 0 < Shear.embedding m + 1 := by positivity
  let δ := ε / (Shear.embedding m + 1)
  have hδ : 0 < δ := div_pos hε h₀
  obtain ⟨N,hN⟩ := hc (δ^2) (by positivity)
  refine ⟨N, fun i hi j hj p hp => ?_⟩
  have hu := hs i p.1 hp.1
  have hv := hs j p.1 hp.1
  have he : Shear.H (m + 2) (u i p.1 - u j p.1) ≤ δ :=
    (Real.sqrt_le_sqrt (hN i hi j hj p.1 hp.1).le).trans_eq (Real.sqrt_sq hδ.le)
  have hd := Shear.spatial_bound (smooth_sub hu hv) m p.2
  rw [iteratedFDeriv_sub_apply ((hu.1.of_le (by simp)).contDiffAt)
    ((hv.1.of_le (by simp)).contDiffAt)] at hd
  rw [dist_eq_norm]
  refine (hd.trans (mul_le_mul_of_nonneg_left he hpos)).trans_lt ?_
  have hδε : (Shear.embedding m + 1)*δ = ε := mul_div_cancel₀ _ h₀.ne'
  linarith

/-- Uniform Cauchy control identifies the limits as actual derivatives.
The limiting functions for different orders cannot be chosen independently. -/
theorem jet_limit (hs : ∀ i t, t ∈ I → SmoothPeriodic (u i t))
    (hc : ∀ m, UniformCauchySeqOn (fun i => jet m (u i)) atTop (I ×ˢ univ)) :
    ∃ w : Path, (∀ t ∈ I, SmoothPeriodic (w t)) ∧
      ∀ m, TendstoUniformlyOn (fun i => jet m (u i)) (jet m w) atTop (I ×ˢ univ) := by
  let L := fun m p => limUnder atTop (fun i => jet m (u i) p)
  have hL (m) : TendstoUniformlyOn (fun i => jet m (u i)) (L m) atTop (I ×ˢ univ) :=
    (hc m).tendstoUniformlyOn_of_tendsto (fun p hp => ((hc m).cauchySeq hp).tendsto_limUnder)
  let w : Path := fun t x => (continuousMultilinearCurryFin0 ℝ Point ℝ) (L 0 (t,x))
  let curry := fun m : ℕ => continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m+1) => Point) ℝ
  have hd (m : ℕ) (t) (ht : t ∈ I) (x : Point) :
      HasFDerivAt (fun y => L m (t,y)) (curry m (L (m+1) (t,x))) x := by
    have hu : TendstoUniformlyOn
        (fun i y => jet (m+1) (u i) (t,y)) (fun y => L (m+1) (t,y)) atTop univ :=
      ((hL (m+1)).comp (fun y => (t,y))).mono (fun _ _ => ⟨ht, trivial⟩)
    exact hasFDerivAt_of_tendstoUniformlyOn (f := fun i => iteratedFDeriv ℝ m (u i t))
      isOpen_univ ((curry m).isometry.uniformContinuous.comp_tendstoUniformlyOn hu)
      (fun i y _ => ((hs i t ht).1.differentiable_iteratedFDeriv (by simp : (m : WithTop ℕ∞) < ∞)
        y).hasFDerivAt)
      (fun y _ => (hL m).tendsto_at (x := (t,y)) ⟨ht,trivial⟩) (mem_univ _)
  have he (m : ℕ) (t) (ht : t ∈ I) : iteratedFDeriv ℝ m (w t) = fun y => L m (t,y) := by
    induction m with
    | zero =>
      funext y
      rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
      exact LinearIsometryEquiv.symm_apply_apply _ _
    | succ m ih =>
      rw [iteratedFDeriv_succ_eq_comp_left, ih]
      funext y
      rw [Function.comp_apply, (hd m t ht y).fderiv]
      exact LinearIsometryEquiv.symm_apply_apply _ _
  have hlim (t) (ht : t ∈ I) (x : Point) : Tendsto (fun i => u i t x) atTop (𝓝 (w t x)) := by
    have h := ((continuousMultilinearCurryFin0 ℝ Point ℝ).continuous.tendsto
      (L 0 (t,x))).comp ((hL 0).tendsto_at (x := (t,x)) ⟨ht,trivial⟩)
    simpa only [jet, iteratedFDeriv_zero_eq_comp, Function.comp_def,
      LinearIsometryEquiv.apply_symm_apply, w] using h
  refine ⟨w, fun t ht => ⟨?_, ?_⟩, fun m => ?_⟩
  · have hd' (m) : Differentiable ℝ (iteratedFDeriv ℝ m (w t)) := by
      rw [he m t ht]
      exact fun x => (hd m t ht x).differentiableAt
    exact contDiff_iff_continuous_differentiable.mpr
      ⟨fun m _ => (hd' m).continuous, fun m _ => hd' m⟩
  · intro x k
    exact tendsto_nhds_unique (hlim t ht (x + lattice k))
      ((hlim t ht x).congr' (Eventually.of_forall fun i => ((hs i t ht).2 x k).symm))
  · exact (hL m).congr_right (fun p hp => (congrFun (he m p.1 hp.1) p.2).symm)

/-- The finite-mode energies pass to the limit under coefficient convergence. -/
theorem energy_le_limit {v : ℕ → Field} {w : Field} {m : ℕ} {C : ℝ}
    (hs : ∀ i, SmoothPeriodic (v i))
    (hv : ∀ k, Tendsto (fun i => fourier (v i) k) atTop (𝓝 (fourier w k)))
    (he : ∀ᶠ i in atTop, energy m (v i) ≤ C) : energy m w ≤ C := by
  apply Real.tsum_le_of_sum_le (fun _ => mul_nonneg (sobolevWeight_nonneg _ _) (sq_nonneg _))
  intro s
  refine le_of_tendsto (tendsto_finsetSum s
    (fun k _ => ((hv k).norm.pow 2).const_mul (sobolevWeight m k))) ?_
  filter_upwards [he] with i hi
  exact ((summable_sobolev (hs i) m).sum_le_tsum s
    (fun _ _ => mul_nonneg (sobolevWeight_nonneg _ _) (sq_nonneg _))).trans hi

theorem fourier_tendsto {v : ℕ → Field} {w : Field}
    (hs : ∀ i, SmoothPeriodic (v i)) (hw : SmoothPeriodic w)
    (h : TendstoUniformlyOn v w atTop cell) (k : Mode) :
    Tendsto (fun i => fourier (v i) k) atTop (𝓝 (fourier w k)) := by
  have hcell : IsCompact cell := isCompact_Icc
  obtain ⟨C,hC⟩ := hcell.exists_bound_of_continuousOn hw.1.continuous.continuousOn
  have hb := (uniformContinuous_norm.comp_tendstoUniformlyOn h).eventually_forall_le
    (show C < C+1 by simp) hC
  unfold fourier
  apply Tendsto.const_smul
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C+1) ?_ ?_
    (integrableOn_const hcell.measure_ne_top) ?_
  · exact Eventually.of_forall fun i => ((Complex.continuous_ofReal.comp
      (hs i).1.continuous).mul (Shift.continuous_phase k)).aestronglyMeasurable
  · filter_upwards [hb] with i hi
    filter_upwards [ae_restrict_mem (μ := volume) (s := cell) measurableSet_Icc] with x hx
    simpa [Complex.norm_exp] using hi x hx
  · filter_upwards [ae_restrict_mem (μ := volume) (s := cell) measurableSet_Icc] with x hx
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp (h.tendsto_at hx)).mul_const _

/-- Strong convergence in the order m Sobolev norm, uniform in time. -/
def ConvergesAt (I : Set ℝ) (u : ℕ → Path) (w : Path) (m : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, ∀ t ∈ I, energy m (u i t - w t) < ε

theorem jet_zero {w : Path}
    (h : TendstoUniformlyOn (fun i => jet 0 (u i)) (jet 0 w) atTop (I ×ˢ univ))
    {t : ℝ} (ht : t ∈ I) :
    TendstoUniformlyOn (fun i => u i t) (w t) atTop cell := by
  have hu : TendstoUniformlyOn (fun i y => jet 0 (u i) (t,y))
      (fun y => jet 0 w (t,y)) atTop cell :=
    (h.comp (fun y => (t,y))).mono (fun _ _ => ⟨ht, trivial⟩)
  have h0 := (continuousMultilinearCurryFin0 ℝ Point ℝ).isometry.uniformContinuous
    |>.comp_tendstoUniformlyOn hu
  simpa only [jet, iteratedFDeriv_zero_eq_comp, Function.comp_def,
    LinearIsometryEquiv.apply_symm_apply] using h0

theorem strong_limit {w : Path} (hs : ∀ i t, t ∈ I → SmoothPeriodic (u i t))
    (hw : ∀ t ∈ I, SmoothPeriodic (w t))
    (h : TendstoUniformlyOn (fun i => jet 0 (u i)) (jet 0 w) atTop (I ×ˢ univ))
    {m : ℕ} (hc : CauchyAt I u m) : ConvergesAt I u w m := by
  intro ε hε
  obtain ⟨N,hN⟩ := hc (ε / 2) (half_pos hε)
  refine ⟨N, fun i hi t ht => ?_⟩
  have hv (k : Mode) :
      Tendsto (fun j => fourier (u i t - u j t) k) atTop (𝓝 (fourier (u i t - w t) k)) := by
    have hu (j) := (hs j t ht).1.continuous
    simp only [Pi.sub_def, Parseval.fourier_sub (hu i) (hu _),
      Parseval.fourier_sub (hu i) (hw t ht).1.continuous]
    exact tendsto_const_nhds.sub (fourier_tendsto (fun j => hs j t ht) (hw t ht) (jet_zero h ht) k)
  refine lt_of_le_of_lt (energy_le_limit (fun j =>
    smooth_sub (hs i t ht) (hs j t ht)) hv ?_) (half_lt_self hε)
  filter_upwards [eventually_ge_atTop N] with j hj using (hN i hi j hj t ht).le

/-- Completeness for this particular family of norms, without assuming
a pre-existing limit of the smooth functions. -/
theorem exists_limit (hs : ∀ i t, t ∈ I → SmoothPeriodic (u i t))
    (hc : ∀ m, CauchyAt I u m) :
    ∃ w : Path, (∀ t ∈ I, SmoothPeriodic (w t)) ∧
      (∀ m, TendstoUniformlyOn (fun i => jet m (u i)) (jet m w) atTop (I ×ˢ univ)) ∧
      (∀ m, ConvergesAt I u w m) := by
  obtain ⟨w,hw,hl⟩ := jet_limit hs (fun m => jet_cauchy hs m (hc _))
  exact ⟨w,hw,hl,fun m => strong_limit hs hw (hl 0) (hc m)⟩

/-- The interpolation and limit step in ou:local(i). The input difference
bound uses physical, unnormalized volume on the fundamental cell. -/
theorem picard_limit (hs : ∀ i t, t ∈ I → SmoothPeriodic (u i t))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, ∀ t ∈ I,
      (∫ x in cell, (u i t x - u j t x) ^ 2) < ε)
    (hb : ∀ m, ∃ C : ℝ, ∀ i t, t ∈ I → energy m (u i t) ≤ C) :
    ∃ w : Path, (∀ t ∈ I, SmoothPeriodic (w t)) ∧
      (∀ m, TendstoUniformlyOn (fun i => jet m (u i)) (jet m w) atTop (I ×ˢ univ)) ∧
      (∀ m, ConvergesAt I u w m) :=
  exists_limit hs (fun m => cauchy_of_bounded hs (cauchy_zero hs hc) m (hb _))

end Gsqg.SobolevEmbedding

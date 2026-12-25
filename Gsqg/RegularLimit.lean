module

public import Gsqg.JointSmooth
public import Gsqg.PicardVelocity
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

@[expose] public section

/-!
# Joint smoothness at the Picard limit in ou:local(i)

Each time derivative has a limit in all spatial jets, uniformly on the
closed time interval. We identify its Fourier coefficients as derivatives
of the coefficients of the limiting path, including at the two time faces.
Uniform rapid decay then permits joint space-time synthesis.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Real ContDiff Topology
namespace Gsqg.RegularLimit
open UniformDecay PicardVelocity SobolevEmbedding

variable {S : ℝ} {w : ℕ → Path} {θ : Path}

/-- Uniform limits of differentiable paths with uniformly converging,
continuous derivatives preserve the derivative on a closed interval. -/
theorem closed_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : ℕ → ℝ → E} {p q : ℝ → E} {t : ℝ}
    (hp : 0 < S) (hF : TendstoUniformlyOn F p atTop (Icc 0 S))
    (hG : TendstoUniformlyOn G q atTop (Icc 0 S))
    (hc : ∀ i, ContinuousOn (G i) (Icc 0 S))
    (hd : ∀ i, ∀ t ∈ Icc 0 S, HasDerivWithinAt (F i) (G i t) (Icc 0 S) t)
    (ht : t ∈ Icc 0 S) : HasDerivWithinAt p (q t) (Icc 0 S) t := by
  have h1 := hF.continuousOn (Eventually.of_forall
    (fun i y hy => (hd i y hy).continuousWithinAt)).frequently
  have h2 := hG.continuousOn (Eventually.of_forall hc).frequently
  have hi (r : ℝ) (hr : r ∈ Ioo 0 S) : HasDerivAt p (q r) r :=
    hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo (hG.mono Ioo_subset_Icc_self)
      (Eventually.of_forall fun i y hy =>
        (hd i y (Ioo_subset_Icc_self hy)).hasDerivAt (Icc_mem_nhds hy.1 hy.2))
      (fun _ hy => hF.tendsto_at (Ioo_subset_Icc_self hy)) hr
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt, ← closure_Ioo hp.ne]
  refine hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun y hy => (hi y hy).differentiableAt.differentiableWithinAt) (convex_Ioo ..) isOpen_Ioo ?_ ?_
  · rw [closure_Ioo hp.ne]
    exact fun y hy => (h1 y hy).mono Ioo_subset_Icc_self
  · have hC : Continuous (fun r : E => ContinuousLinearMap.toSpanSingleton ℝ r) :=
      (ContinuousLinearMap.toSpanSingletonLIE ℝ E).continuous
    exact ((hC.tendsto (q t)).comp ((h2 t ht).mono Ioo_subset_Icc_self)).congr'
      (eventuallyEq_of_mem self_mem_nhdsWithin fun r hr =>
        (hi r hr).hasFDerivAt.fderiv.symm)

/-- On every mode, convergence is uniform up to the two endpoints. -/
theorem coeff_uniform (hw : ∀ i, Regular S (w i))
    (hθ : ∀ t ∈ Icc 0 S, SmoothPeriodic (θ t)) (h0 : Jets S w θ) (k : Mode) :
    TendstoUniformlyOn (fun i t => fourier (w i t) k)
      (fun t => fourier (θ t) k) atTop (Icc 0 S) := by
  have hz := (jets_iff (slices_of_regular hw) hθ).mp h0
  have hs : Slices S (fun i => w i - θ) :=
    fun i t ht => SobolevEmbedding.smooth_sub ((hw i).slice ht) (hθ t ht)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hh := Metric.tendsto_nhds.mp (hz.integral hs) ε hε
  rw [slabFilter, eventually_prod_principal_iff] at hh
  filter_upwards [hh] with i hi
  intro t ht
  rw [dist_comm, dist_eq_norm, ← Parseval.fourier_sub
    ((hw i).slice ht).1.continuous (hθ t ht).1.continuous]
  refine (Decay.norm_fourier_le _ _).trans_lt ?_
  have he := hi (t,0) ⟨ht,trivial⟩
  rw [Real.dist_eq, sub_zero] at he
  exact (le_abs_self _).trans_lt he

/-- Every order of the spatial decay envelope is uniformly bounded for
the limit, before time differentiability of that limit has been proved. -/
theorem envelope_bound (hw : ∀ i, Regular S (w i))
    (hθ : ∀ t ∈ Icc 0 S, SmoothPeriodic (θ t)) (h0 : Jets S w θ) (m : ℕ) :
    ∃ C : ℝ, ∀ t ∈ Icc 0 S, Decay.envelope m (θ t) ≤ C := by
  induction m generalizing w θ with
  | zero =>
    obtain ⟨C, hC⟩ := h0.bounded_limit hw 0
    refine ⟨((2 * π) ^ 2)⁻¹ * ∫ _ : Point in cell, C, fun t ht => ?_⟩
    rw [Decay.envelope]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply setIntegral_mono_on
      ((hθ t ht).1.continuous.norm.continuousOn.integrableOn_compact isCompact_Icc)
      (continuousOn_const.integrableOn_compact isCompact_Icc) measurableSet_Icc
    intro x _
    simpa only [jet, norm_iteratedFDeriv_zero] using hC (t,x) ⟨ht,trivial⟩
  | succ m ih =>
    obtain ⟨C, hC⟩ := ih hw hθ h0
    have hd (e : Point) := ih (fun i => (hw i).spatial_reg e)
      (fun t ht => Decay.smooth_periodic_deriv (hθ t ht) e) (h0.spatial hw hθ e)
    obtain ⟨X,hX⟩ := hd (1,0)
    obtain ⟨Y,hY⟩ := hd (0,1)
    exact ⟨C + X + Y, fun t ht => by
      rw [Decay.envelope]
      exact add_le_add (add_le_add (hC t ht) (hX t ht)) (hY t ht)⟩

/-- Regularity of the limiting solution, obtained by differentiating first
on each mode and then summing the jointly smooth series. The approximating
sequence need not solve any PDE. -/
theorem regular_limit (hw : ∀ i, Regular S (w i))
    (hθ : ∀ t ∈ Icc 0 S, SmoothPeriodic (θ t))
    (h0 : Jets S w θ)
    (h : ∀ n : ℕ, ∃ v : Path, (∀ t ∈ Icc 0 S, SmoothPeriodic (v t)) ∧
          Jets S (fun i => (time S)^[n] (w i)) v) : Regular S θ := by
  choose v hv hj using h
  have hp := (hw 0).positive
  have hr (n i : ℕ) := (hw i).iterate_time n
  have hc (n : ℕ) (k : Mode) := coeff_uniform (hr n) (hv n) (hj n) k
  have hd (n : ℕ) (k : Mode) (t : ℝ) (ht : t ∈ Icc 0 S) :
      HasDerivWithinAt (fun r => fourier (v n r) k) (fourier (v (n+1) t) k) (Icc 0 S) t := by
    refine closed_derivative hp (hc n k) (hc (n+1) k)
      (fun i => ((hr (n+1) i).coeff_smooth k).continuousOn) ?_ ht
    intro i s hs
    rw [Function.iterate_succ_apply']
    exact (hr n i).coeff_deriv k hs
  have hi (n : ℕ) (k : Mode) (t : ℝ) (ht : t ∈ Icc 0 S) :
      iteratedDerivWithin n (fun r => fourier (θ r) k) (Icc 0 S) t = fourier (v n t) k := by
    induction n generalizing t with
    | zero =>
      rw [iteratedDerivWithin_zero]
      exact tendsto_nhds_unique ((coeff_uniform hw hθ h0 k).tendsto_at ht)
        ((hc 0 k).tendsto_at ht)
    | succ n ih =>
      rw [iteratedDerivWithin_succ]
      exact ((hd n k t ht).congr_of_mem ih ht).derivWithin (uniqueDiffOn_Icc hp t ht)
  have hs (k : Mode) : ContDiffOn ℝ ∞ (fun t => fourier (θ t) k) (Icc 0 S) := by
    have hh (n : ℕ) : DifferentiableOn ℝ
        (iteratedDerivWithin n (fun t => fourier (θ t) k) (Icc 0 S)) (Icc 0 S) :=
      DifferentiableOn.congr (f := fun t => fourier (v n t) k)
        (fun t ht => (hd n k t ht).differentiableWithinAt) (hi n k)
    exact contDiffOn_of_continuousOn_differentiableOn_deriv
      (fun n _ => (hh n).continuousOn) (fun n _ => hh n)
  have hm (m n : ℕ) : ∃ B : Mode → ℝ, Summable B ∧ ∀ k, ∀ t ∈ Icc 0 S,
      Decay.weight k ^ m * ‖iteratedDerivWithin n (fun r => fourier (θ r) k) (Icc 0 S) t‖
        ≤ B k := by
    obtain ⟨C,hC⟩ := envelope_bound (hr n) (hv n) (hj n) (m+4)
    refine ⟨_, Decay.summable_plane.mul_left C, fun k t ht => ?_⟩
    rw [hi n k t ht, ← mul_div_assoc, mul_one, le_div_iff₀ (pow_pos (Decay.weight_pos k) _)]
    calc
      _ = Decay.weight k ^ (m+4) * ‖fourier (v n t) k‖ := by rw [pow_add]; ring
      _ ≤ C := (Decay.rapid (hv n t ht) _ _).trans (hC t ht)
  refine ⟨hp, ?_, fun t ht => (hθ t ht).2⟩
  have hjoint := JointSmooth.smooth_realSeries (a := fun k t => fourier (θ t) k)
    (c := fun _ => 1) hp hs hm (fun _ => by simp)
  refine hjoint.congr ?_
  intro p hp'
  simp only [Function.uncurry, one_mul, Synthesis.inversion (hθ p.1 hp'.1)]

end Gsqg.RegularLimit

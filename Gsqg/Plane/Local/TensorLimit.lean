module

public import Gsqg.Plane.Statement
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Endpoint limits of spatial tensors

Uniform Lipschitz bounds in time yield uniform convergence on an arbitrary
spatial set. The set may be unbounded. On its interior, successive limits
can be identified with derivatives of the limiting function.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace Gsqg.Plane.Local

variable {F : Type*} [NormedAddCommGroup F] {T C : ℝ} {A : Set E}

/-- An endpoint limit with a uniform linear error estimate. Neither
boundedness of the initial slice nor compactness of `A` is required. -/
theorem uniform_limit_of_time_lipschitz [CompleteSpace F] {f : ℝ → E → F}
    (hT : 0 < T) (hC : 0 ≤ C)
    (h : ∀ s ∈ Ico 0 T, ∀ t ∈ Ico 0 T, ∀ x ∈ A, ‖f s x - f t x‖ ≤ C * |s - t|) :
    ∃ g : E → F, TendstoUniformlyOn f g (𝓝[<] T) A ∧
      ∀ t ∈ Ico 0 T, ∀ x ∈ A, ‖f t x - g x‖ ≤ C * (T - t) := by
  have hi : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hT)]
      with t ht ht'
    exact ⟨le_of_lt ht', ht⟩
  have hlim : Tendsto (fun t : ℝ => t) (𝓝[<] T) (𝓝 T) :=
    tendsto_id.mono_right nhdsWithin_le_nhds
  have hdist : Tendsto (fun p : ℝ × ℝ => |C * (p.1 - p.2)|)
      (𝓝[<] T ×ˢ 𝓝[<] T) (𝓝 0) := by
    simpa only [Function.comp_def, sub_self, mul_zero, abs_zero] using
      (((hlim.comp tendsto_fst).sub (hlim.comp tendsto_snd)).const_mul C).abs
  have hc : UniformCauchySeqOn f (𝓝[<] T) A := by
    intro U hU
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_uniformity_dist.mp hU
    filter_upwards [hi.prod_mk hi, hdist.eventually (Iio_mem_nhds hε)] with p hp hε'
    intro x hx
    apply hsub
    rw [dist_eq_norm]
    refine (h _ hp.1 _ hp.2 x hx).trans_lt ?_
    simpa only [mem_Iio, abs_mul, abs_of_nonneg hC] using hε'
  let g := fun x => limUnder (𝓝[<] T) (fun t => f t x)
  have hg : TendstoUniformlyOn f g (𝓝[<] T) A :=
    hc.tendstoUniformlyOn_of_tendsto (fun _ hx => (hc.cauchy_map hx).le_nhds_lim)
  refine ⟨g, hg, fun t ht x hx => ?_⟩
  have hl := ((tendsto_const_nhds (x := t)).sub hlim).abs.const_mul C
  rw [abs_of_nonpos (sub_nonpos.mpr ht.2.le), neg_sub] at hl
  exact le_of_tendsto_of_tendsto
    ((tendsto_const_nhds (x := f t x)).sub (hg.tendsto_at hx)).norm hl
    (hi.mono fun s hs => h t ht s hs x hx)

variable [NormedSpace ℝ F]

/-- At an interior point it is enough that the differential identity holds
at sufficiently late times, since convergence uses the left filter. -/
theorem hasFDerivAt_uniform_time_limit {f : ℝ → E → F} {d : ℝ → E → E →L[ℝ] F}
    {g : E → F} {v : E → E →L[ℝ] F} {x : E}
    (hf : TendstoUniformlyOn f g (𝓝[<] T) A)
    (hd : TendstoUniformlyOn d v (𝓝[<] T) A)
    (h : ∀ᶠ t in 𝓝[<] T, ∀ y ∈ A, HasFDerivAt (f t) (d t y) y)
    (hx : x ∈ interior A) : HasFDerivAt g (v x) x := by
  have hx' := mem_interior_iff_mem_nhds.mp hx
  refine hasFDerivAt_of_tendstoUniformlyOnFilter
    (hd.tendstoUniformlyOnFilter.mono_right (le_principal_iff.mpr hx')) ?_
    (eventually_of_mem hx' fun _ hy => hf.tendsto_at hy)
  have hy : ∀ᶠ y in 𝓝 x, y ∈ A := hx'
  exact (h.prod_mk hy).mono fun p hp => hp.1 p.2 hp.2

/-- If all derivative tensors converge, their limits on the interior are
the genuine iterated Fréchet derivatives of the limiting field. -/
theorem identify_tensor_limits {f : ℝ → E → F} {g : E → F}
    {v : ∀ n : ℕ, E → E [×n]→L[ℝ] F}
    (hs : ∀ᶠ t in 𝓝[<] T, ContDiff ℝ ∞ (f t))
    (hg : TendstoUniformlyOn f g (𝓝[<] T) A)
    (hv : ∀ n, TendstoUniformlyOn (fun t => iteratedFDeriv ℝ n (f t)) (v n) (𝓝[<] T) A) :
    ContDiffOn ℝ ∞ g (interior A) ∧
      ∀ n, EqOn (v n) (iteratedFDeriv ℝ n g) (interior A) := by
  have step (n : ℕ) (he : EqOn (v n) (iteratedFDeriv ℝ n g) (interior A)) :
      ∀ x ∈ interior A, HasFDerivAt (iteratedFDeriv ℝ n g)
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) F (v (n+1) x)) x := by
    let D := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) F
    have hd : TendstoUniformlyOn (fun t => fderiv ℝ (iteratedFDeriv ℝ n (f t)))
        (D ∘ v (n+1)) (𝓝[<] T) A :=
      D.isometry.uniformContinuous.comp_tendstoUniformlyOn (hv (n+1))
    intro x hx
    refine hasFDerivAt_uniform_time_limit (((hv n).mono interior_subset).congr_right he)
      (hd.mono interior_subset) ?_ (by simpa only [interior_interior] using hx)
    filter_upwards [hs] with t ht
    exact fun y _ => (ht.differentiable_iteratedFDeriv (m := n) (by simp) y).hasFDerivAt
  have he : ∀ n, EqOn (v n) (iteratedFDeriv ℝ n g) (interior A) := by
    intro n
    induction n with
    | zero =>
      have h₀ : TendstoUniformlyOn (fun t => iteratedFDeriv ℝ 0 (f t))
          (iteratedFDeriv ℝ 0 g) (𝓝[<] T) A :=
        (continuousMultilinearCurryFin0 ℝ E F).symm.isometry.uniformContinuous.comp_tendstoUniformlyOn hg
      exact fun _ hx => tendsto_nhds_unique ((hv 0).tendsto_at (interior_subset hx))
        (h₀.tendsto_at (interior_subset hx))
    | succ n ih =>
      intro x hx
      apply (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) F).injective
      exact (step n ih x hx).fderiv.symm
  have hd (n : ℕ) : DifferentiableOn ℝ (iteratedFDerivWithin ℝ n g (interior A)) (interior A) := by
    have h₀ : DifferentiableOn ℝ (iteratedFDeriv ℝ n g) (interior A) :=
      fun x hx => (step n (he n) x hx).differentiableAt.differentiableWithinAt
    exact h₀.congr (iteratedFDerivWithin_of_isOpen n isOpen_interior)
  exact ⟨contDiffOn_of_continuousOn_differentiableOn
    (fun n _ => (hd n).continuousOn) (fun n _ => hd n), he⟩

/-- Uniform-in-space time estimates of every order give a single smooth
interior limit, with the original constants in the convergence estimates. -/
theorem uniform_tensor_limit_of_time_lipschitz [CompleteSpace F]
    {f : ℝ → E → F} {C : ℕ → ℝ} (hT : 0 < T)
    (hs : ∀ t ∈ Ico 0 T, ContDiff ℝ ∞ (f t))
    (hC : ∀ n, 0 ≤ C n)
    (h : ∀ n, ∀ s ∈ Ico 0 T, ∀ t ∈ Ico 0 T, ∀ x ∈ A,
      ‖iteratedFDeriv ℝ n (f s) x - iteratedFDeriv ℝ n (f t) x‖ ≤ C n * |s - t|) :
    ∃ g : E → F, TendstoUniformlyOn f g (𝓝[<] T) A ∧
      (∀ t ∈ Ico 0 T, ∀ x ∈ A, ‖f t x - g x‖ ≤ C 0 * (T - t)) ∧
      ContDiffOn ℝ ∞ g (interior A) ∧
      ∀ n, TendstoUniformlyOn (fun t => iteratedFDeriv ℝ n (f t))
        (iteratedFDeriv ℝ n g) (𝓝[<] T) (interior A) ∧
        ∀ t ∈ Ico 0 T, ∀ x ∈ interior A,
          ‖iteratedFDeriv ℝ n (f t) x - iteratedFDeriv ℝ n g x‖ ≤ C n * (T - t) := by
  have h₀ : ∀ s ∈ Ico 0 T, ∀ t ∈ Ico 0 T, ∀ x ∈ A, ‖f s x - f t x‖ ≤ C 0 * |s - t| := by
    intro s hs t ht x hx
    simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_sub,
      LinearIsometryEquiv.norm_map] using h 0 s hs t ht x hx
  obtain ⟨g, hg, hrate⟩ := uniform_limit_of_time_lipschitz hT (hC 0) h₀
  choose v hv hv' using fun n =>
    uniform_limit_of_time_lipschitz (f := fun t => iteratedFDeriv ℝ n (f t)) hT (hC n) (h n)
  have hs' : ∀ᶠ t in 𝓝[<] T, ContDiff ℝ ∞ (f t) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hT)]
      with t ht ht'
    exact hs _ ⟨le_of_lt ht', ht⟩
  obtain ⟨hg', he⟩ := identify_tensor_limits hs' hg hv
  refine ⟨g, hg, hrate, hg', fun n => ⟨((hv n).mono interior_subset).congr_right (he n), ?_⟩⟩
  intro t ht x hx
  rw [← he n hx]
  exact hv' n t ht x (interior_subset hx)

end Gsqg.Plane.Local

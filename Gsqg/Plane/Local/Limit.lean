module

public import Gsqg.Plane.Local.Interpolation
public import Gsqg.Plane.Local.Differential
public import Gsqg.Plane.Local.Regularity
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Limits of derivatives on the closed space-time slab

Passing the three coefficients of the first derivative to the limit
requires no uniform estimate outside the prescribed time interval.
-/

@[expose] public section

noncomputable section
open Set Filter Module
open scoped Topology ContDiff

namespace Gsqg.Plane.Local

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {S : ℝ}

/-- Assemble uniformly convergent time and spatial partials into uniformly
convergent continuous linear maps. -/
theorem assemble_limit {b c d : ℕ → Z → F} {b₀ c₀ d₀ : Z → F}
    (hb : TendstoUniformlyOn b b₀ atTop (Slab S))
    (hc : TendstoUniformlyOn c c₀ atTop (Slab S))
    (hd : TendstoUniformlyOn d d₀ atTop (Slab S)) :
    TendstoUniformlyOn (fun i p => assemble (b i p) (c i p) (d i p))
      (fun p => assemble (b₀ p) (c₀ p) (d₀ p)) atTop (Slab S) := by
  let T := ContinuousLinearMap.smulRightL ℝ ℝ ℝ Z F
  let T₀ := T (ContinuousLinearMap.fst ℝ ℝ Point)
  let T₁ := T ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Point))
  let T₂ := T ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Point))
  exact ((T₀.uniformContinuous.comp_tendstoUniformlyOn hb).add
    (T₁.uniformContinuous.comp_tendstoUniformlyOn hc)).add
    (T₂.uniformContinuous.comp_tendstoUniformlyOn hd)

/-- Uniform convergence of the functions and their derivatives identifies
the derivative of the limit, also at the two time faces. This is the
space-time analogue of `Gsqg.RegularLimit.closed_derivative`. -/
theorem closed_derivative
    {u : ℕ → Z → F} {du : ℕ → Z → Z →L[ℝ] F}
    {f : Z → F} {df : Z → Z →L[ℝ] F} {x : Z}
    (hS : 0 < S)
    (hu : TendstoUniformlyOn u f atTop (Slab S))
    (hdu : TendstoUniformlyOn du df atTop (Slab S))
    (hc : ∀ i, ContinuousOn (du i) (Slab S))
    (hd : ∀ i x, x ∈ Slab S → HasFDerivWithinAt (u i) (du i x) (Slab S) x)
    (hx : x ∈ Slab S) :
    HasFDerivWithinAt f (df x) (Slab S) x := by
  let U : Set Z := Ioo (0 : ℝ) S ×ˢ univ
  have ho : IsOpen U := isOpen_Ioo.prod isOpen_univ
  have hv : Convex ℝ U := (convex_Ioo ..).prod convex_univ
  have he : closure U = Slab S := by
    rw [show U = Ioo (0 : ℝ) S ×ˢ (univ : Set Point) from rfl,
      closure_prod_eq, closure_Ioo hS.ne, closure_univ]
  have sub : U ⊆ Slab S := he ▸ subset_closure
  have hf : ContinuousOn f (Slab S) := hu.continuousOn
    (Eventually.of_forall (fun i y hy => (hd i y hy).continuousWithinAt)).frequently
  have hdf : ContinuousOn df (Slab S) := hdu.continuousOn
    (Eventually.of_forall hc).frequently
  have hi (y : Z) (hy : y ∈ U) : HasFDerivAt f (df y) y :=
    hasFDerivAt_of_tendstoUniformlyOn (f := u) ho (hdu.mono sub)
      (fun i z hz => (hd i z (sub hz)).hasFDerivAt
        (mem_of_superset (ho.mem_nhds hz) sub))
      (fun _ hz => hu.tendsto_at (sub hz)) hy
  rw [← he]
  refine hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun y hy => (hi y hy).differentiableAt.differentiableWithinAt) hv ho ?_ ?_
  · rw [he]
    exact fun y hy => (hf y hy).mono sub
  · exact ((hdf x hx).mono sub).tendsto.congr'
      (eventuallyEq_of_mem self_mem_nhdsWithin fun y hy => (hi y hy).fderiv.symm)

variable {A b : Word → Z → ℝ} {w : ℕ → Path}

/-- The coefficient in the time direction can have an independent limit.
The two spatial coefficients are the next jets in the same family. -/
theorem closed_jets {B : ℕ → Word → Z → ℝ} (hS : 0 < S)
    (hA : ∀ p, TendstoUniformlyOn (fun i => (J p (w i)).uncurry) (A p) atTop (Slab S))
    (hB : ∀ p, TendstoUniformlyOn (fun i => B i p) (b p) atTop (Slab S))
    (hs : ∀ i p, ContDiffOn ℝ ∞ (J p (w i)).uncurry (Slab S))
    (hd : ∀ i p z, z ∈ Slab S → HasFDerivWithinAt (J p (w i)).uncurry
      (assemble (B i p z) (J (0::p) (w i) z.1 z.2) (J (1::p) (w i) z.1 z.2))
      (Slab S) z) :
    ∀ p z, z ∈ Slab S → HasFDerivWithinAt (A p)
      (assemble (b p z) (A (0::p) z) (A (1::p) z)) (Slab S) z := by
  intro p z hz
  have hu : UniqueDiffOn ℝ (Slab S) := (uniqueDiffOn_Icc hS).prod uniqueDiffOn_univ
  refine closed_derivative hS (hA p) (assemble_limit (hB p) (hA (0::p)) (hA (1::p)))
    (fun i => ?_) (fun i y hy => hd i p y hy) hz
  exact ((hs i p).continuousOn_fderivWithin hu (by simp)).congr
    (fun y hy => ((hd i p y hy).fderivWithin (hu y hy)).symm)

omit [NormedSpace ℝ F] in
/-- The one-step shift in the frozen iteration preserves every uniform limit. -/
theorem shift_limit {u : ℕ → Z → F} {g : Z → F}
    (hu : TendstoUniformlyOn u g atTop (Slab S)) :
    TendstoUniformlyOn (fun i => u (i+1)) g atTop (Slab S) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  exact (tendsto_add_atTop_nat 1).eventually (Metric.tendstoUniformlyOn_iff.mp hu ε hε)

/-- Identify the full limiting differential using only convergence of
the spatial words and of the transport terms. -/
theorem passive_jet_limit {f : Field} {v : ℕ → Velocity}
    (h : ∀ i, Passive S f (w (i+1)) (v i))
    (hA : ∀ p, TendstoUniformlyOn (fun i => (J p (w i)).uncurry) (A p) atTop (Slab S))
    (hB : ∀ p, TendstoUniformlyOn (fun i (z : Z) =>
      -(MixedDeriv.jet p (PicardJets.adv (w (i+1) z.1) (v i z.1)) z.2))
      (b p) atTop (Slab S)) :
    ∀ p z, z ∈ Slab S → HasFDerivWithinAt (A p)
      (assemble (b p z) (A (0::p) z) (A (1::p) z)) (Slab S) z :=
  closed_jets (w := fun i => w (i+1))
    (B := fun i p z => -(MixedDeriv.jet p (PicardJets.adv (w (i+1) z.1) (v i z.1)) z.2))
    (h 0).positive (fun p => shift_limit (hA p)) hB
    (fun i p => (h i).jet_smooth p) (fun i p z hz => (h i).jet_deriv p hz.1 z.2)

/-- All the limiting words are derivatives of the zeroth word. No extension
of the limiting functions past either time face is needed. -/
theorem identify_jets
    (hd : ∀ p z, z ∈ Slab S → HasFDerivWithinAt (A p)
      (assemble (b p z) (A (0::p) z) (A (1::p) z)) (Slab S) z)
    (p : Word) {t : ℝ} (ht : t ∈ Icc 0 S) :
    MixedDeriv.jet p (fun x => A [] (t,x)) = fun x => A p (t,x) := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    rw [MixedDeriv.jet_cons, ih]
    funext x
    let D := assemble (b p (t,x)) (A (0::p) (t,x)) (A (1::p) (t,x))
    have h : HasFDerivAt (fun y => A p (t,y))
        (D.comp ((0 : Point →L[ℝ] ℝ).prod (.id ℝ Point))) x :=
      (hd p (t,x) ⟨ht,trivial⟩).comp_hasFDerivAt x
        ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x))
        (Eventually.of_forall fun _ => ⟨ht,trivial⟩)
    rw [h.fderiv]
    change D (0, Basis.finTwoProd ℝ i) = _
    fin_cases i <;> simp [D]

/-- The first coefficient gives the time derivative of each limiting word. -/
theorem identify_time
    (hd : ∀ p z, z ∈ Slab S → HasFDerivWithinAt (A p)
      (assemble (b p z) (A (0::p) z) (A (1::p) z)) (Slab S) z)
    (p : Word) {t : ℝ} (ht : t ∈ Icc 0 S) (x : Point) :
    HasDerivWithinAt (fun s => A p (s,x)) (b p (t,x)) (Icc 0 S) t := by
  have h := (hd p (t,x) ⟨ht,trivial⟩).comp_hasDerivWithinAt (l := A p) (t := Slab S) t
    ((hasDerivWithinAt_id t (Icc 0 S)).prodMk (hasDerivWithinAt_const t (Icc 0 S) x))
    (fun _ hr => ⟨hr,trivial⟩)
  exact h.congr_deriv (by simp)

/-- Uniform convergence of a product on the noncompact slab follows from
boundedness of just the limiting functions. -/
theorem mul_limit {a b : ℕ → Z → ℝ} {f g : Z → ℝ} {r s : Bool}
    (ha : TendstoUniformlyOn a f atTop (Slab S))
    (hb : TendstoUniformlyOn b g atTop (Slab S))
    (hf : R0 S r f) (hg : R0 S s g) :
    TendstoUniformlyOn (fun i z => a i z * b i z) (fun z => f z * g z) atTop (Slab S) := by
  obtain ⟨M, hM, hF⟩ := hf.2 0 (.inr rfl)
  obtain ⟨N, hN, hG⟩ := hg.2 0 (.inr rfl)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  let δ := min 1 (ε / (M + N + 2))
  have hp : 0 < M + N + 2 := by positivity
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε hp)
  have hδε : δ * (M + N + 2) ≤ ε := (le_div_iff₀ hp).mp (min_le_right ..)
  have hδ₁ : δ ≤ 1 := min_le_left ..
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ha δ hδ,
    Metric.tendstoUniformlyOn_iff.mp hb δ hδ] with i hi hj
  intro z hz
  have hu : |f z - a i z| < δ := by simpa only [Real.dist_eq] using hi z hz
  have hv : |g z - b i z| < δ := by simpa only [Real.dist_eq] using hj z hz
  have hFz : |f z| ≤ M := by simpa only [W_zero, one_mul, Real.norm_eq_abs] using hF z hz
  have hGz : |g z| ≤ N := by simpa only [W_zero, one_mul, Real.norm_eq_abs] using hG z hz
  have hBz : |b i z| ≤ N + 1 := by
    have h := abs_sub (g z) (g z - b i z)
    rw [sub_sub_cancel] at h
    exact h.trans (add_le_add hGz (hv.le.trans hδ₁))
  rw [Real.dist_eq, show f z * g z - a i z * b i z =
    f z * (g z - b i z) + (f z - a i z) * b i z by ring]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul, abs_mul]
  refine (add_le_add (mul_le_mul hFz hv.le (abs_nonneg _) hM)
    (mul_le_mul hu.le hBz (abs_nonneg _) hδ.le)).trans_lt ?_
  linarith only [hδ, hδε]

/-- Once regularity of the two limits has been established, the closed
transport law passes through the one-step lag. Only pointwise convergence
of the velocities is required here. -/
theorem passive_limit {f : Field} {v : ℕ → Velocity} {u : Velocity}
    (h : ∀ i, Passive S f (w (i+1)) (v i))
    (hA : ∀ p, TendstoUniformlyOn (fun i => (J p (w i)).uncurry) (A p) atTop (Slab S))
    (hB : ∀ p, TendstoUniformlyOn (fun i (z : Z) =>
      -(MixedDeriv.jet p (PicardJets.adv (w (i+1) z.1) (v i z.1)) z.2))
      (b p) atTop (Slab S))
    (hu : ∀ z ∈ Slab S, Tendsto (fun i => v i z.1 z.2) atTop (𝓝 (u z.1 z.2)))
    (hr : ∀ n, Reg S true n (A [])) (hv : ∀ n, Reg S false n u.uncurry) :
    Passive S f (fun t x => A [] (t,x)) u := by
  have hp := (h 0).positive
  have hd := passive_jet_limit h hA hB
  refine ⟨hp, ?_, contDiffOn_infty.mpr (fun n => (hr n).contDiffOn hp),
    contDiffOn_infty.mpr (fun n => (hv n).contDiffOn hp), ?_⟩
  · funext x
    have hlim := (shift_limit (hA [])).tendsto_at (x := (0,x))
      ⟨left_mem_Icc.mpr hp.le, trivial⟩
    refine tendsto_nhds_unique hlim ?_
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun i =>
      (congrFun (h i).initial x).symm)
  · intro t ht x
    have hz : (t,x) ∈ Slab S := ⟨ht,trivial⟩
    have hx (j : Fin 2) : Tendsto
        (fun i => fderiv ℝ (w (i+1) t) x (Basis.finTwoProd ℝ j)) atTop
        (𝓝 (fderiv ℝ (fun y => A [] (t,y)) x (Basis.finTwoProd ℝ j))) := by
      have he := congrFun (identify_jets hd [j] ht) x
      change fderiv ℝ (fun y => A [] (t,y)) x (Basis.finTwoProd ℝ j) = _ at he
      rw [he]
      exact (shift_limit (hA [j])).tendsto_at hz
    refine (identify_time hd [] ht x).congr_deriv ?_
    refine tendsto_nhds_unique ((hB []).tendsto_at hz) ?_
    have hU := hu (t,x) hz
    have hU₀ : Tendsto (fun i => (v i t x).1) atTop (𝓝 (u t x).1) :=
      (continuous_fst.tendsto (u t x)).comp hU
    have hU₁ : Tendsto (fun i => (v i t x).2) atTop (𝓝 (u t x).2) :=
      (continuous_snd.tendsto (u t x)).comp hU
    have hlim := ((hU₀.mul (hx 0)).add (hU₁.mul (hx 1))).neg
    rw [EnergyUnique.gradient_components _ (u t x)]
    simp only [Basis.finTwoProd_zero, Basis.finTwoProd_one] at hlim
    refine hlim.congr' (Eventually.of_forall fun i => ?_)
    exact congrArg Neg.neg (EnergyUnique.gradient_components
      (fderiv ℝ (w (i+1) t) x) (v i t x)).symm

end Gsqg.Plane.Local

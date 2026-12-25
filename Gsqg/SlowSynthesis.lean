module

public import Gsqg.SlowStrip
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-!
# The physical equation for the continuous Fourier part in st:slow

The inverse transform uses Lebesgue measure (no atom) and the phase exp(i k x).
The target can be an arbitrary complex Banach space, in particular the space of
vertical jets. All endpoint derivatives use the same closed time interval.
-/
noncomputable section

open Set Filter MeasureTheory
open scoped Real Topology FourierTransform SchwartzMap ContDiff

namespace Gsqg.SlowSynthesis

open SlowStrip SlowStrip.Scales

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Testing against smooth compactly supported functions gives uniqueness
of Banach-valued integrable densities without a continuity premise. -/
theorem fourier_injective [CompleteSpace E] {f g : ℝ → E} (hf : Integrable f)
    (hg : Integrable g) (he : 𝓕 f = 𝓕 g) : f =ᵐ[volume] g := by
  apply ae_eq_of_integral_contDiff_smul_eq hf.locallyIntegrable hg.locallyIntegrable
  intro φ hφ hs
  have hs' : HasCompactSupport (fun x => (φ x : ℂ)) :=
    hs.comp_left Complex.ofReal_zero
  have hc : ContDiff ℝ ∞ (fun x => (φ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hφ
  let ψ := hs'.toSchwartzMap hc
  let u := 𝓕⁻ ψ
  have h (v : ℝ → E) (hv : Integrable v) :
      (∫ k, φ k • v k) = ∫ x, u x • 𝓕 v x := by
    have hh : (∫ k, 𝓕 u k • v k) = ∫ x, u x • 𝓕 v x := by
      simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
        Real.continuous_fourierChar continuous_inner u.integrable hv
    rw [show 𝓕 u = ψ from FourierTransform.fourier_fourierInv_eq ψ] at hh
    simpa only [ψ,HasCompactSupport.toSchwartzMap_toFun,Complex.coe_smul] using hh
  rw [h f hf,h g hg,he]

/-- A differentiation lemma that includes endpoints of the time interval. -/
theorem deriv_integral {F D : ℝ → ℝ → E} {S : Set ℝ} {t : ℝ} {b : ℝ → ℝ}
    (hS : Convex ℝ S) (ht : t ∈ S)
    (hF : ∀ u ∈ S, Integrable (F u))
    (hb : Integrable b)
    (hd : ∀ᵐ k, ∀ u ∈ S, HasDerivWithinAt (F · k) (D u k) S u ∧ ‖D u k‖ ≤ b k) :
    HasDerivWithinAt (fun u => ∫ k, F u k) (∫ k, D t k) S t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  let H := fun u k => slope (F · k) t u
  have hu : ∀ᶠ u in 𝓝[S \ {t}] t, u ∈ S ∧ u ≠ t := self_mem_nhdsWithin
  have hH : Tendsto (fun u => ∫ k, H u k) (𝓝[S \ {t}] t) (𝓝 <| ∫ k, D t k) := by
    refine tendsto_integral_filter_of_dominated_convergence b ?_ ?_ hb ?_
    · filter_upwards [hu] with u h
      simp only [H,slope_def_module]
      exact ((hF u h.1).sub (hF t ht)).aestronglyMeasurable.const_smul _
    · filter_upwards [hu] with u h
      filter_upwards [hd] with k hk
      have hm := hS.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun r => F r k)
        (f' := fun r => D r k) (C := b k) (fun r hr => (hk r hr).1) (fun r hr => (hk r hr).2) ht h.1
      dsimp only [H]
      rw [slope_def_module,norm_smul,norm_inv,
        inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr h.2)),mul_comm]
      exact hm
    · filter_upwards [hd] with k hk
      exact hasDerivWithinAt_iff_tendsto_slope.mp (hk t ht).1
  refine hH.congr' ?_
  filter_upwards [hu] with u h
  simp only [H,slope_def_module,integral_smul,integral_sub (hF u h.1) (hF t ht)]

variable {p : Scales}

/-- The phase and the n horizontal derivatives. -/
def factor (n : ℕ) (x k : ℝ) : ℂ :=
  Complex.exp ((k*x : ℝ) * Complex.I) * (Complex.I * (k : ℂ))^n

def wave (n : ℕ) (f : p.Space E) (t x k : ℝ) : E :=
  factor n x k • Symbol.raw f k (p.clamp t)

/-- Unweighted inverse Fourier transform with n horizontal derivatives. -/
def synthesis (n : ℕ) (f : p.Space E) (t x : ℝ) : E := ∫ k, wave n f t x k

theorem factor_norm (n : ℕ) (x k : ℝ) : ‖factor n x k‖ = |k|^n := by
  simp [factor,norm_pow,Complex.norm_exp]

theorem wave_norm (n : ℕ) (f : p.Space E) (t x k : ℝ) :
    ‖wave n f t x k‖ = |k|^n * ‖Symbol.raw f k (p.clamp t)‖ := by
  rw [wave,norm_smul,factor_norm]

theorem factor_deriv (n : ℕ) (x k : ℝ) :
    HasDerivAt (fun y => factor n y k) (factor (n+1) x k) x := by
  have he := (((((hasDerivAt_id' x).const_mul k).ofReal_comp).mul_const Complex.I).cexp).mul_const ((Complex.I * (k : ℂ))^n)
  simpa only [factor,mul_one, pow_succ',mul_assoc, mul_comm (k : ℂ) Complex.I] using he

theorem raw_meas (f : p.Space E) (t : p.I) :
    AEStronglyMeasurable (fun k => Symbol.raw f k t) volume := by
  have hc : Continuous (fun k => p.weight k t) :=
    by unfold Scales.weight Scales.exponent Scales.radius; fun_prop
  exact (hc.inv₀ (fun k => (p.weight_pos k t).ne')).aestronglyMeasurable.smul
    ((continuous_eval_const t).comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))

theorem raw_integrable (f : p.Space E) (t : p.I) :
    Integrable (fun k => Symbol.raw f k t) := by
  refine (L1.integrable_coeFn f).norm.mono' (raw_meas f t) (Eventually.of_forall ?_)
  intro k
  exact (le_mul_of_one_le_left (norm_nonneg _) (p.weight_ge_one k t.property)).trans
    (Symbol.weight_raw f k t)

theorem wave_meas (n : ℕ) (f : p.Space E) (t x : ℝ) :
    AEStronglyMeasurable (wave n f t x) volume := by
  have hc : Continuous (factor n x) := by unfold factor; fun_prop
  exact hc.aestronglyMeasurable.smul (raw_meas f (p.clamp t))

/-- A uniform lower bound on the physical scale, including both endpoints. -/
theorem min_scale (t : p.I) : p.bar p.T ≤ p.scale t :=
  (p.anti t.property (right_mem_Icc.mpr p.time_pos.le) t.property.2).trans (p.lower _ t.property)

theorem physical_bound (h : p.L ≤ p.c) (n : ℕ) (f : p.Space E) (t x k : ℝ) :
    p.scale (p.clamp t)^n * ‖wave n f t x k‖ ≤ n.factorial * ‖f k‖ := by
  rw [wave_norm,← mul_assoc,← mul_pow]
  refine (mul_le_mul_of_nonneg_right (p.physical_moment h _ k n) (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (Symbol.weight_raw _ _ _) (by positivity)

def bound (p : Scales) (n : ℕ) := (p.bar p.T ^ n)⁻¹ * (n.factorial : ℝ)

theorem wave_bound (h : p.L ≤ p.c) (n : ℕ) (f : p.Space E) (t x k : ℝ) :
    ‖wave n f t x k‖ ≤ bound p n * ‖f k‖ := by
  rw [bound,mul_assoc,le_inv_mul_iff₀ (pow_pos (p.bar_pos _) n)]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (p.bar_pos _).le
    (min_scale (p.clamp t)) _) (norm_nonneg _)).trans (physical_bound h n f t x k)

theorem wave_integrable (h : p.L ≤ p.c) (n : ℕ) (f : p.Space E) (t x : ℝ) :
    Integrable (wave n f t x) :=
  ((L1.integrable_coeFn f).norm.const_mul (bound p n)).mono' (wave_meas n f t x)
    (Eventually.of_forall (wave_bound h n f t x))

theorem continuous_synthesis (h : p.L ≤ p.c) (n : ℕ) (f : p.Space E) :
    Continuous (fun z : ℝ × ℝ => synthesis n f z.1 z.2) := by
  rw [continuous_iff_continuousAt]
  intro z
  refine tendsto_integral_filter_of_dominated_convergence (F := fun w : ℝ × ℝ =>
    wave n f w.1 w.2) (f := wave n f z.1 z.2) (fun k => bound p n * ‖f k‖)
    (Eventually.of_forall fun _ => wave_meas ..)
    (Eventually.of_forall fun _ => Eventually.of_forall (wave_bound h n f _ _))
    ((L1.integrable_coeFn f).norm.const_mul _) (Eventually.of_forall ?_)
  intro k
  have hc : Continuous (fun w : ℝ × ℝ => factor n w.2 k) := by unfold factor; fun_prop
  exact (hc.smul ((Symbol.raw_cont f k).comp continuous_fst)).continuousAt

theorem horizontal_deriv (h : p.L ≤ p.c) (n : ℕ) (f : p.Space E) (t x : ℝ) :
    HasDerivAt (synthesis n f t) (synthesis (n+1) f t x) x := by
  rw [← hasDerivWithinAt_univ]
  refine deriv_integral (D := wave (n+1) f t) (F := wave n f t) convex_univ
    (mem_univ _) (fun y _ => wave_integrable h n f t y)
    ((L1.integrable_coeFn f).norm.const_mul (bound p (n+1))) ?_
  exact Eventually.of_forall fun k y _ => ⟨((factor_deriv n y k).smul_const
    (Symbol.raw f k (p.clamp t))).hasDerivWithinAt,wave_bound h _ _ _ _ _⟩

theorem synthesis_fourier (f : p.Space E) (t : p.I) (x : ℝ) :
    synthesis 0 f t (-2 * π * x) = 𝓕 (fun k => Symbol.raw f k t) x := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with k
  simp only [wave,factor,pow_zero,mul_one,p.clamp_eq]
  rw [show k * (-2*π*x) = -2*π*k*x by ring]

/-- A countable dense set of times suffices for a common exceptional set. -/
theorem synthesis_injective [CompleteSpace E] {f g : p.Space E}
    (he : ∀ t : p.I, ∀ x, synthesis 0 f t x = synthesis 0 g t x) : f = g := by
  have hi (t : p.I) : ∀ᵐ k, f k t = g k t := by
    have hh := fourier_injective (raw_integrable f t) (raw_integrable g t)
      (funext fun x => by rw [← synthesis_fourier,← synthesis_fourier,he])
    filter_upwards [hh] with k hk
    exact (smul_right_injective E (inv_ne_zero (p.weight_pos k t).ne')) hk
  let : Nonempty p.I := ⟨⟨0,left_mem_Icc.mpr p.time_pos.le⟩⟩
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr fun n => hi (TopologicalSpace.denseSeq p.I n)] with k hk
  exact ContinuousMap.coe_injective ((TopologicalSpace.denseRange_denseSeq p.I).equalizer
    (f k).continuous (g k).continuous (funext hk))

theorem physical_deriv (h : p.L ≤ p.c) (f : p.Space E) (t : p.I) (n : ℕ) :
    iteratedDeriv n (fun x => synthesis 0 f t (p.scale t * x)) =
      (fun x => p.scale t ^ n • synthesis n f t (p.scale t * x)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    ext x
    have hd := ((horizontal_deriv h n f t (p.scale t * x)).scomp x
      ((hasDerivAt_id' x).const_mul (p.scale t))).const_smul (p.scale t ^ n)
    simpa only [mul_one,smul_smul,pow_succ] using! hd.deriv

theorem physical_estimate [CompleteSpace E] (h : p.L ≤ p.c) (f : p.Space E)
    (t : p.I) (n : ℕ) (X : ℝ) :
    ‖iteratedDeriv n (fun x => synthesis 0 f t (p.scale t * x)) X‖ ≤ n.factorial * ‖f‖ := by
  have hs := (p.bar_pos t).le.trans (p.lower _ t.property)
  rw [physical_deriv h]
  change ‖p.scale t ^ n • synthesis n f t (p.scale t * X)‖ ≤ _
  rw [synthesis,norm_smul,Real.norm_of_nonneg (pow_nonneg hs _),
    L1.norm_eq_integral_norm,← integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (pow_nonneg hs _)).trans ?_
  rw [← integral_const_mul]
  refine integral_mono (((wave_integrable h n f t _).norm.const_mul _))
    ((L1.integrable_coeFn f).norm.const_mul _) ?_
  intro k
  simpa only [p.clamp_eq] using physical_bound h n f t (p.scale t * X) k

variable [CompleteSpace E] (a : p.Flux E)

/-- Each spatial jet of the right hand side. -/
def rhs (n : ℕ) (f : p.Space E) (t x : ℝ) : E :=
  synthesis n (a.low f + a.drive) t x +
    p.scale (p.clamp t) • synthesis (n+1) (a.high f + a.series.sum f) t x

omit [CompleteSpace E] in
theorem continuous_rhs (h : p.L ≤ p.c) (n : ℕ) (f : p.Space E) :
    Continuous (fun z : ℝ × ℝ => rhs a n f z.1 z.2) :=
  (continuous_synthesis h n _).add
    ((p.scale.continuous.comp (continuous_subtypeVal.comp
      (p.clamp_cont.comp continuous_fst))).smul (continuous_synthesis h (n+1) _))

omit [CompleteSpace E] in
theorem time_deriv (h : p.L ≤ p.c) {f g : p.Space E} (he : a.Evolves f g)
    (n : ℕ) (t : p.I) (x : ℝ) :
    HasDerivWithinAt (fun r => synthesis n g r x) (rhs a n f t x) p.I t := by
  let u := a.low f + a.drive
  let v := a.high f + a.series.sum f
  let D := fun r k => wave n u r x k + p.scale (p.clamp r) • wave (n+1) v r x k
  have heq : rhs a n f t x = ∫ k, D t k := by
    have hv : Integrable (fun k => p.scale (p.clamp t) • wave (n+1) v t x k) :=
      (wave_integrable h (n+1) v t x).smul (p.scale (p.clamp t))
    rw [show D t = fun k => wave n u t x k + p.scale (p.clamp t) • wave (n+1) v t x k from rfl,
      integral_add (wave_integrable h n u t x) hv,
      integral_smul]
    rfl
  rw [heq]
  refine deriv_integral (F := fun r k => wave n g r x k) (D := D)
    (convex_Icc _ _) t.property (fun r _ => wave_integrable h n g r x)
    (((L1.integrable_coeFn u).norm.const_mul (bound p n)).add
      ((L1.integrable_coeFn v).norm.const_mul ((n+1).factorial:ℝ) |>.const_mul
      ((p.bar p.T ^ n)⁻¹))) ?_
  filter_upwards [he] with k hk
  intro r hr
  have ht : p.clamp r = ⟨r,hr⟩ := projIcc_of_mem _ hr
  constructor
  · refine ((hk.2 ⟨r,hr⟩).const_smul (factor n x k)).congr_deriv ?_
    simp only [D,wave,ht,smul_add,← Complex.coe_smul,← mul_smul]
    rw [show factor n x k * (Complex.I * (p.scale r : ℂ) * k) =
      (p.scale r : ℂ) * factor (n+1) x k by unfold factor; rw [pow_succ]; ring]
  · have hs : 0 < p.scale (p.clamp r) := (p.bar_pos _).trans_le (min_scale _)
    refine (norm_add_le _ _).trans (add_le_add (wave_bound h n u _ _ _) ?_)
    rw [norm_smul,Real.norm_of_nonneg hs.le]
    refine (le_inv_mul_iff₀ (pow_pos (p.bar_pos _) n)).mpr ?_
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (p.bar_pos _).le (min_scale (p.clamp r)) n) hs.le) (norm_nonneg _)).trans ?_
    rw [← pow_succ]
    exact physical_bound h (n+1) v r x k

omit [CompleteSpace E] in
theorem initial {f g : p.Space E} (he : a.Evolves f g) (n : ℕ) (x : ℝ) :
    synthesis n g 0 x = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [he] with k hk
  simp only [wave,clamp,projIcc_of_mem _ (left_mem_Icc.mpr p.time_pos.le),hk.1,smul_zero,Pi.zero_apply]

omit [CompleteSpace E] in
/-- The right hand side uses the actual derivative of the synthesized flux. -/
theorem rhs_eq (h : p.L ≤ p.c) (f : p.Space E) (t : p.I) (x : ℝ) :
    rhs a 0 f t x = synthesis 0 (a.low f + a.drive) t x +
      p.scale t • deriv (synthesis 0 (a.high f + a.series.sum f) t) x := by
  rw [rhs,p.clamp_eq,(horizontal_deriv h 0 _ _ _).deriv]

/-- No time differentiability of the Fourier coefficients is assumed
in the converse direction. -/
def Pointwise (f g : p.Space E) : Prop :=
  ∀ x, synthesis 0 g 0 x = 0 ∧ ∀ t : p.I,
    HasDerivWithinAt (fun r => synthesis 0 g r x) (rhs a 0 f t x) p.I t

theorem pointwise_iff (h : p.L ≤ p.c) (f g : p.Space E) :
    Pointwise a f g ↔ a.Evolves f g := by
  refine ⟨fun hs => ?_,fun he x => ⟨initial a he 0 x,fun t => time_deriv a h he 0 t x⟩⟩
  have hu := a.update_evolves f
  suffices g = a.update f by rwa [this]
  apply synthesis_injective
  intro t x
  let d := fun r => synthesis 0 g r x - synthesis 0 (a.update f) r x
  have hd (r : ℝ) (hr : r ∈ p.I) : HasDerivWithinAt d 0 p.I r :=
    (((hs x).2 ⟨r,hr⟩).sub (time_deriv a h hu 0 ⟨r,hr⟩ x)).congr_deriv (sub_self _)
  have h0 : d 0 = 0 := sub_eq_zero.mpr ((hs x).1.trans (initial a hu 0 x).symm)
  have ht := (convex_Icc (0 : ℝ) p.T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := d) (f' := fun _ => 0) (C := 0) hd (by simp)
    (left_mem_Icc.mpr p.time_pos.le) t.property
  rw [h0,sub_zero,zero_mul,norm_le_zero_iff] at ht
  exact sub_eq_zero.mp ht

theorem solve (h : p.L ≤ p.c) {R : ℝ} (hs : a.Small R) :
    ∃! f : p.Space E, ‖f‖ ≤ R ∧ Pointwise a f f := by
  simp only [pointwise_iff a h]
  exact a.solve hs

omit [CompleteSpace E] in
/-- Integrate the variation of the time derivative on a short segment,
including the case where the center lies on the time boundary. -/
theorem joint {T : ℝ} (hT : 0 < T) {F A B : ℝ → ℝ → E}
    (hA : Continuous fun z : ℝ × ℝ => A z.1 z.2)
    (hB : Continuous fun z : ℝ × ℝ => B z.1 z.2)
    (ht : ∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun u => F u x) (A t x) (Icc 0 T) t)
    (hx : ∀ t ∈ Icc 0 T, ∀ x, HasDerivAt (F t) (B t x) x) :
    ContDiffOn ℝ 1 (fun z : ℝ × ℝ => F z.1 z.2) (Icc 0 T ×ˢ univ) := by
  let L := StrongDual.smulRightL ℝ (ℝ × ℝ) E (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let M := StrongDual.smulRightL ℝ (ℝ × ℝ) E (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let D := fun z : ℝ × ℝ => L (A z.1 z.2) + M (B z.1 z.2)
  have hD : Continuous D := (L.continuous.comp hA).add (M.continuous.comp hB)
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from (zero_add _).symm,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
      ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ)]
  refine ⟨by simp,D,contDiffOn_zero.mpr hD.continuousOn,?_⟩
  intro z hz
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hh := half_pos hε
  obtain ⟨δ,hδ,hc⟩ := Metric.continuousAt_iff.mp (hA.continuousAt (x := z)) (ε/2) hh
  have h₁ := (hx _ hz.1 z.2).hasFDerivAt.isLittleO.bound hh
  have h₂ : Tendsto Prod.snd (𝓝[Icc 0 T ×ˢ univ] z) (𝓝 z.2) :=
    continuous_snd.continuousWithinAt
  filter_upwards [self_mem_nhdsWithin, h₂.eventually h₁,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hδ)] with y hy hhx hyz
  have hy' : dist y.1 z.1 < δ ∧ dist y.2 z.2 < δ := by
    simpa only [Metric.mem_ball,Prod.dist_eq,max_lt_iff] using hyz
  let S := Icc 0 T ∩ Metric.ball z.1 δ
  let G := fun u => F u y.2 - u • A z.1 z.2
  have hd (u : ℝ) (hu : u ∈ S) :
      HasDerivWithinAt G (A u y.2 - A z.1 z.2) S u := by
    simpa only [G,one_smul] using! ((ht u hu.1 y.2).mono inter_subset_left).sub
      ((hasDerivAt_id' u).smul_const (A z.1 z.2)).hasDerivWithinAt
  have hb (u : ℝ) (hu : u ∈ S) : ‖A u y.2 - A z.1 z.2‖ ≤ ε/2 := by
    rw [← dist_eq_norm]
    exact (hc (x := (u,y.2)) (by rw [Prod.dist_eq]; exact max_lt hu.2 hy'.2)).le
  have hht := ((convex_Icc (0:ℝ) T).inter (convex_ball z.1 δ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hb ⟨hz.1,Metric.mem_ball_self hδ⟩ ⟨hy.1,hy'.1⟩
  change ‖F z.1 y.2 - F z.1 z.2 - (y.2-z.2) • B z.1 z.2‖ ≤ ε/2 * ‖y.2-z.2‖ at hhx
  change ‖F y.1 y.2 - F z.1 z.2 -
    ((y.1-z.1) • A z.1 z.2 + (y.2-z.2) • B z.1 z.2)‖ ≤ ε * ‖y-z‖
  rw [show F y.1 y.2 - F z.1 z.2 -
    ((y.1-z.1) • A z.1 z.2 + (y.2-z.2) • B z.1 z.2) =
    G y.1 - G z.1 + (F z.1 y.2 - F z.1 z.2 - (y.2-z.2) • B z.1 z.2) by
      unfold G; rw [sub_smul]; abel]
  refine (norm_add_le _ _).trans ((add_le_add hht hhx).trans ?_)
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub]
  exact (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hh.le)
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hh.le)).trans_eq (by ring)

omit [CompleteSpace E] in
/-- Joint regularity on the entire closed slab, with values in the vertical
jet space when E is chosen to be that space. -/
theorem contDiffOn (h : p.L ≤ p.c) {f g : p.Space E} (he : a.Evolves f g) (n : ℕ) :
    ContDiffOn ℝ 1 (fun z : ℝ × ℝ => synthesis n g z.1 z.2) (p.I ×ˢ univ) :=
  joint (F := synthesis n g) (A := rhs a n f) (B := synthesis (n+1) g) p.time_pos
    (continuous_rhs a h n f) (continuous_synthesis h _ _) (fun t ht x =>
      time_deriv a h he n ⟨t,ht⟩ x) (fun t _ x => horizontal_deriv h n g t x)

end Gsqg.SlowSynthesis

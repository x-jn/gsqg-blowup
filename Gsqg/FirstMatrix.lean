module

public import Gsqg.StripMatrixLate
public import Gsqg.FirstVelocityError
public import Gsqg.FirstTransport
public import Gsqg.FourierDeriv
public import Gsqg.FirstStage

@[expose] public section

/-!
# Proposition 5.13(iv), entries of the first physical matrix

Use the plane profile with one vertical copy. The smooth difference
of the two kernels can be estimated on the fixed physical cell. In
particular an absolute error of order δ^α is already much smaller
than the smallest value of the growing mode over this interval.
-/

noncomputable section
namespace Gsqg.FirstMatrix

open Set Real MeasureTheory Filter FirstStretch MovingFrame
open LevelVelocity (Kd slice)
open LevelGraph (bands W)
open WaveResolvent (Space)
open GevreyBump (ρ)
open FirstPeriodize (lift)
open FirstScale (waveCount)
open StripVelocityMatrix (matrix)
open scoped ContDiff NNReal Topology GraphFront

set_option maxRecDepth 8192

variable {P : Weighted.Front} {v : Space P 0} {L α f t hi d : ℝ} {Z : LevelGraph.Point → ℝ}

def sheet (P : Weighted.Front) (f : ℝ) (Z : LevelGraph.Point → ℝ) :=
  W (Weighted.p P) (fun _ ↦ f) Z

def scalar (P : Weighted.Front) (f : ℝ) (Z : LevelGraph.Point → ℝ) :=
  slice (sheet P f Z)

def noise (L : ℝ) := (L⁻¹)^75 * freq L

/-- The approximation by the two actual oriented first modes and
its horizontal derivative, on the whole physical time interval. -/
structure Graph (P : Weighted.Front) (v : Space P 0) (L f : ℝ) (Z : LevelGraph.Point → ℝ) :
    Prop where
  levels : LevelGraph.Admissible P.ε (full L) (Weighted.p P) Z
  odd : ∀ t ∈ full L, ∀ x, ∀ y ∈ bands P.ε, Z ((t,-x),-y) = -Z ((t,x),y)
  close : ∀ t ∈ full L, ∀ x, ∀ y ∈ bands P.ε,
    let E := fun u ↦ Z ((t,u),y) - waveAt L f t * WavePhase.first P v u y
    |E x| + |f * deriv E x| ≤ noise L

theorem unique (hL : 0 < L) : UniqueDiffOn ℝ (full L) :=
  uniqueDiffOn_Icc (show 0 < time L by unfold time; positivity)

theorem Graph.smooth (h : Graph P v L f Z) (hL : 0 < L) :
    ContDiffOn ℝ 1 (sheet P f Z) (LevelGraph.cylinder (full L)) := by
  simpa [sheet] using h.levels.W_smooth (lam := fun _ ↦ f) (unique hL) 0
    contDiffOn_const (LevelVelocity.smooth_p P) (by simpa using h.levels.smooth)

theorem Graph.profile (h : Graph P v L f Z) (hL : 0 < L) (ht : t ∈ full L) (z : Point) :
    scalar P f Z t z ∈ Icc (0:ℝ) 1 ∧
    (|z.2| ≤ 17/20 → scalar P f Z t z = 1) ∧ (23/20 ≤ |z.2| → scalar P f Z t z = 0) := by
  have hb := h.levels.W_bounds (lam := fun _ ↦ f) (unique hL) ht z.1 z.2 (h.odd t ht)
    (fun y hy ↦ (LevelVelocity.positive_p P y hy).symm ▸ sq_nonneg _) (LevelVelocity.mass_p P)
  exact ⟨hb.1,fun h ↦ hb.2.1 (by linarith),fun h ↦ hb.2.2 (by linarith)⟩

theorem wave_range (hL : 0 < L) (hf : 0 < f) (hhi : f ≤ hi) (ht : t ∈ full L) :
    waveAt L f t ∈ Icc (exp (-hi) * freq L) (freq L) := by
  have h : -(time L) ≤ t-time L := by linarith [ht.1]
  have hu : t-time L ≤ 0 := sub_nonpos.mpr ht.2
  refine ⟨le_trans ?_ (Stretch.wave_mono (inv_pos.mpr hL) hf h),
    (StripMatrixLate.wave_bound (inv_pos.mpr hL) hf hu).2⟩
  rw [Stretch.wave,time,show f * L⁻¹ ^ 40 * -(L^40) = -f by field_simp]
  rw [mul_comm (exp _)]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hhi)) (by unfold freq; positivity)

theorem wave_positive (hL : 0 < L) (f t : ℝ) : 0 < waveAt L f t := by
  unfold waveAt Stretch.wave
  positivity

/-- Pass from the derivative error to the physical increment at
constant horizontal frequency. -/
theorem Graph.increment (h : Graph P v L f Z) (hn : ‖v‖ = 1)
    (hL : 0 < L) (ht : t ∈ full L) (hl : |f| ≤ 2*hi)
    (X U y : ℝ) (hy : y ∈ bands P.ε) :
    ‖Z ((t,f*X),y) - Z ((t,f*U),y)‖ ≤ (noise L + 4*hi*waveAt L f t)*‖X-U‖ := by
  let r := waveAt L f t
  have hpos := (wave_positive hL f t).le
  let Z₀ := fun x ↦ Z ((t,x),y)
  have hz (x : ℝ) : DifferentiableAt ℝ Z₀ x := by
    let L := fun z : ℝ ↦ ((t,z),y)
    have hs : Differentiable ℝ L :=
      by unfold L; fun_prop
    exact differentiableWithinAt_univ.mp ((h.levels.smooth.differentiableOn one_ne_zero (L x)
      ⟨⟨ht,trivial⟩,hy⟩).comp x (hs.differentiableOn x (mem_univ x))
      (fun _ _ ↦ ⟨⟨ht,trivial⟩,hy⟩))
  have hd' (x : ℝ) : |f * deriv Z₀ x| ≤ noise L + 4*hi*r := by
    have hb := h.close t ht x y hy
    let g := fun u ↦ WavePhase.first P v u y
    have hg : DifferentiableAt ℝ g x ∧ |deriv g x| ≤ 2 := StripMatrixLate.first_derivative hn x y hy
    have he : |f * deriv (fun u ↦ Z₀ u - r*g u) x| ≤ noise L := by
      exact (le_add_of_nonneg_left (abs_nonneg _)).trans hb
    erw [deriv_sub (hz x) (hg.1.const_mul r),deriv_const_mul _ hg.1,mul_sub] at he
    have hh := abs_sub_abs_le_abs_sub (f * deriv Z₀ x) (f * (r * deriv g x))
    rw [abs_mul (f) (r * deriv g x),abs_mul r,abs_of_nonneg hpos] at hh
    have hh' := mul_le_mul hl (mul_le_mul_of_nonneg_left hg.2 hpos)
      (mul_nonneg hpos (abs_nonneg _)) ((abs_nonneg _).trans hl)
    linarith only [hh,he,hh']
  have hu (x : ℝ) : DifferentiableAt ℝ (fun u ↦ Z₀ (f * u)) x :=
    (hz _).comp x ((hasDerivAt_id' x).const_mul (f)).differentiableAt
  refine convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun x _ ↦ hu x) (fun x _ ↦ ?_) (mem_univ U) (mem_univ X)
  have he := (hz (f * x)).hasDerivAt.comp x ((hasDerivAt_id' x).const_mul (f))
  erw [he.deriv,Real.norm_eq_abs,mul_one,mul_comm]
  exact hd' _

theorem Graph.displacement (h : Graph P v L f Z) (hn : ‖v‖ = 1)
    (hL : 0 < L) (ht : t ∈ full L) (x y : ℝ) (hy : y ∈ bands P.ε) :
    |Z ((t,x),y)| ≤ noise L + 2*waveAt L f t ∧
    |Z ((t,x),y) - waveAt L f t * WavePhase.first P v x y| ≤ noise L := by
  have hm := h.close t ht x y hy
  have hh : |Z ((t,x),y) - waveAt L f t * WavePhase.first P v x y| ≤ noise L :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans hm
  have hw := wave_positive hL f t
  have h' := abs_sub_abs_le_abs_sub (Z ((t,x),y)) (waveAt L f t * WavePhase.first P v x y)
  rw [abs_mul,abs_of_pos hw] at h'
  have hmax := mul_le_mul_of_nonneg_left (StripVelocityCore.first_size hn x y hy) hw.le
  exact ⟨by linarith only [hh,h',hmax],hh⟩

/-- The first-strip displacement and physical gradients. -/
theorem Graph.bounds {B : ℝ≥0} (h : Graph P v L f Z) (hn : ‖v‖ = 1)
    (hL : 1 ≤ L) (hf : 0 < f) (hu : f ≤ hi) (ht : t ∈ full L)
    (hR : (2+4*hi) * freq L ≤ 1/32) (hB : ∀ y, ‖Weighted.p P y‖ ≤ B)
    (z : Point) :
    |scalar P f Z t z - StripVelocityCore.background (Weighted.p P) z| ≤ 2*(B:ℝ)*(4*freq L) ∧
    |deriv (fun x ↦ scalar P f Z t (x,z.2)) z.1| ≤ 4*(B:ℝ)*((2+4*hi)*freq L) ∧
    |deriv (fun y ↦ scalar P f Z t (z.1,y)) z.2| ≤ 4*(B:ℝ) := by
  have hl := zero_lt_one.trans_le hL
  have hr := (wave_range hl hf hu ht).2
  have hh := hf.trans_le hu
  have hp : 0 < freq L := by unfold freq; positivity
  have he : noise L ≤ freq L := mul_le_of_le_one_left hp.le
    (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hL))
  have hm : noise L + 4*hi*waveAt L f t ≤ (2+4*hi)*freq L := by
    linarith only [he,hp,mul_le_mul_of_nonneg_left hr hh.le]
  have hz := h.increment hn hl ht (by rw [abs_of_pos hf]; linarith : |f| ≤ 2*hi)
  have hg := StripMatrixLate.gradient h.levels (unique hl)
    (lam := fun _ ↦ f) contDiffOn_const ht (by positivity : 0 ≤ (2+4*hi)*freq L) hR
    (fun x u y hy ↦ (hz x u y hy).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))) hB z.1 z.2
  refine ⟨?_,hg⟩
  have hb (y) : |Weighted.p P y| ≤ (B:ℝ) := by simpa [Real.norm_eq_abs] using hB y
  exact ComparisonLate.profile_bound (lam := fun _ ↦ f) h.levels ht hb (by positivity) z
    (fun y hy ↦ (h.displacement hn hl ht _ _ hy).1.trans (by linarith only [hr,he,hp]))

def correction (J : Point → Mat) (δ : ℝ) (w : Field) :=
  ∫ z in cell, (lift δ w z) • J z

section Correction
variable {J : Point → Mat} {δ C : ℝ} {w : Field}

theorem correction_bound (hJ : ∀ z ∈ cell, ‖J z‖ ≤ C)
    (δ : ℝ) (hw : ∀ z, ‖w z‖ ≤ 1) :
    ‖correction J δ w‖ ≤ C * volume.real cell := by
  refine norm_setIntegral_le_of_norm_le_const (isCompact_Icc.measure_lt_top) ?_
  intro z hz
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hw _)).trans (hJ z hz)

theorem correction_deriv {U U' : Path} {T M : ℝ} (h : t ∈ Icc 0 T)
    (hc : ∀ t ∈ Icc 0 T, Continuous (lift δ (U t)))
    (hJ : ContinuousOn J cell) (hb : ∀ z ∈ cell, ‖J z‖ ≤ C)
    (hd : ∀ t ∈ Icc 0 T, ∀ z, HasDerivWithinAt (fun s ↦ U s z) (U' t z) (Icc 0 T) t)
    (hM : ∀ t ∈ Icc 0 T, ∀ z, |U' t z| ≤ M) :
    HasDerivWithinAt (fun s ↦ correction J δ (U s)) (correction J δ (U' t)) (Icc 0 T) t ∧
      ‖correction J δ (U' t)‖ ≤ M*C*volume.real cell := by
  let F := fun u z ↦ lift δ (U u) z • J z
  let G := fun u z ↦ lift δ (U' u) z • J z
  have hi (u : ℝ) (hu : u ∈ Icc 0 T) : IntegrableOn (F u) cell :=
    ((hc u hu).continuousOn.smul hJ).integrableOn_compact isCompact_Icc
  have hD (z u) (hu : u ∈ Icc 0 T) :
      HasDerivWithinAt (fun s ↦ F s z) (G u z) (Icc 0 T) u :=
    (hd u hu _).smul_const (J z)
  have hB (z : Point) (hz : z ∈ cell) (u) (hu : u ∈ Icc 0 T) : ‖G u z‖ ≤ M*C := by
    unfold G
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (hM u hu _) (hb _ hz) (norm_nonneg _) ((abs_nonneg _).trans (hM u hu z))
  refine ⟨?_,norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top
    (fun z hz ↦ hB z hz t h)⟩
  rw [hasDerivWithinAt_iff_tendsto_slope]
  let S := fun u z ↦ slope (fun v ↦ F v z) t u
  have hu : ∀ᶠ u in 𝓝[Icc 0 T \ {t}] t, u ∈ Icc 0 T ∧ u ≠ t := self_mem_nhdsWithin
  have he : Tendsto (fun u ↦ ∫ z in cell, S u z) (𝓝[Icc 0 T \ {t}] t)
      (𝓝 (∫ z in cell, G t z)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M*C) ?_ ?_ ?_ ?_
    · filter_upwards [hu] with u u'
      exact (((hi u u'.1).sub (hi t h)).smul ((u-t)⁻¹)).aestronglyMeasurable
    · filter_upwards [hu] with u u'
      filter_upwards [ae_restrict_mem (show MeasurableSet cell from measurableSet_Icc)] with z hz
      rw [show S u z = slope (fun v ↦ F v z) t u from rfl,slope_def_module,norm_smul,
        norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr u'.2)),mul_comm]
      exact (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le (hD z) (hB z hz) h u'.1
    · exact (continuousOn_const.integrableOn_compact (μ := volume) isCompact_Icc)
    · exact .of_forall fun z ↦ hasDerivWithinAt_iff_tendsto_slope.mp (hD z t h)
  refine he.congr' ?_
  filter_upwards [hu] with u u'
  simp only [S,slope_def_module,integral_smul,integral_sub (hi u u'.1) (hi t h)]
  rfl

end Correction

section Time
open StripMatrixLate (Control)

def dt (L : ℝ) (W : Path) (t : ℝ) (z : Point) :=
  derivWithin (fun u ↦ W u z) (full L) t

def transport (L α d : ℝ) (U : Path) : Prop :=
  ∀ t ∈ full L, ∀ z : Point, |z.2| ∈ Icc (17/20:ℝ) (23/20) →
    ∃ V : Point, ‖V‖ ≤ 2*freq L ∧
      dt L U t z + (Kd ρ α d (U t) z + V).1 * deriv (fun x ↦ U t (x,z.2)) z.1 +
        (Kd ρ α d (U t) z + V).2 * deriv (fun y ↦ U t (z.1,y)) z.2 = 0

def cost (D B hi : ℝ) := (D+1)*(4*B*(2+4*hi))+(8*D*B+2)*(4*B)

theorem Graph.flat (h : Graph P v L f Z) (hL : 0 < L) (ht : t ∈ full L) (z : Point)
    (hz : |z.2| ≤ 17/20 ∨ 23/20 ≤ |z.2|) :
    dt L (scalar P f Z) t z = 0 := by
  obtain ⟨k,hk⟩ : ∃ k, EqOn (fun u ↦ scalar P f Z u z) (fun _ ↦ k) (full L) := by
    rcases hz with h₁|h₁
    · exact ⟨1,fun _ hu ↦ (h.profile hL hu z).2.1 h₁⟩
    · exact ⟨0,fun _ hu ↦ (h.profile hL hu z).2.2 h₁⟩
  exact (derivWithin_congr hk (hk ht)).trans
    ((hasDerivAt_const t k).hasDerivWithinAt.derivWithin (unique hL t ht))

set_option maxHeartbeats 500000 in
theorem time_bound {D : ℝ} {B : ℝ≥0} (h : Graph P v L f Z) (hn : ‖v‖ = 1)
    (hL : 1 ≤ L) (hf : 0 < f) (hu : f ≤ hi)
    (hR : (2+4*hi)*freq L ≤ 1/32) (hB : ∀ y, ‖Weighted.p P y‖ ≤ B)
    (hD : 0 ≤ D) (hd : Control P α d D) (hs : transport L α d (scalar P f Z))
    (t) (ht : t ∈ full L) (z) :
    |dt L (scalar P f Z) t z| ≤ cost D B hi * freq L := by
  have hl := zero_lt_one.trans_le hL
  have hh := hf.trans_le hu
  have hp : 0 < freq L := by unfold freq; positivity
  by_cases hz : |z.2| ≤ 17/20 ∨ 23/20 ≤ |z.2|
  · rw [h.flat hl ht z hz,abs_zero]
    unfold cost
    positivity
  push Not at hz
  obtain ⟨V,hV,hT⟩ := hs t ht z ⟨hz.1.le,hz.2.le⟩
  have hVel := hd (LevelVelocity.slice_smooth (h.smooth hl) ht).continuous
    (fun p ↦ (h.profile hl ht p).1) (fun p hy ↦ (h.profile hl ht p).2.2 (by linarith))
    (fun p ↦ (h.bounds hn hL hf hu ht hR hB p).1) z
  let A := Kd ρ α d (scalar P f Z t) z
  have hx : |(A+V).1| ≤ D+1 := by
    refine (abs_add_le A.1 V.1).trans (add_le_add ((norm_fst_le A).trans hVel.1)
      ((norm_fst_le V).trans (hV.trans ?_)))
    linarith only [hR,show 0 ≤ hi*freq L by positivity]
  have hy : |(A+V).2| ≤ (8*D*B+2)*freq L := by
    refine (abs_add_le A.2 V.2).trans ((add_le_add hVel.2
      (show |V.2| ≤ 2*freq L from (norm_snd_le V).trans hV)).trans_eq ?_)
    ring
  obtain ⟨hu,hv⟩ := (h.bounds hn hL hf hu ht hR hB z).2
  rw [add_assoc,← eq_neg_iff_add_eq_zero] at hT
  rw [hT,abs_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul hx hu (abs_nonneg _) (by positivity))
    (mul_le_mul hy hv (abs_nonneg _) (by positivity))).trans_eq ?_
  unfold cost
  ring

/-- Closed-slab differentiability, with the actual one-sided endpoint
derivatives. In the outer construction one only needs the weakening
to Regular on the intersection with the terminal time slab. -/
def SmoothTime (L C : ℝ) (A : ℝ → Mat) : Prop :=
  ∀ t ∈ full L, ∃ D, HasDerivWithinAt A D (full L) t ∧ ‖D‖ ≤ C*freq L

theorem SmoothTime.regular {C : ℝ} {A : ℝ → Mat} (h : SmoothTime L C A) (hc : 0 ≤ C) :
    Regular A (full L) (C * freq L) := by
  choose! D hd hb using h
  refine Regular.of_bound (by unfold freq; positivity) ?_
  exact fun x hx y hy ↦ (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb hy hx

def Split (A : ℝ → Mat) (α L d δ : ℝ) (J : Point → Mat) (U : Path) : Prop :=
  ∀ t ∈ full L, A t = matrix ρ α d (U t) + δ^α • correction J δ (U t)

set_option maxHeartbeats 700000 in
theorem differentiate (hα : 0 < α) (h1 : α < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {P : Weighted.Front} {v : Space P 0} {L f d δ C M : ℝ}
      {Z : LevelGraph.Point → ℝ} {J : Point → Mat} {A : ℝ → Mat},
      0 < L → 0 < d → 0 < δ → δ ≤ 1 → ContinuousOn J cell →
      (∀ z ∈ cell, ‖J z‖ ≤ C) → δ^α*(C*volume.real cell) ≤ 1 →
      Graph P v L f Z → Split A α L d δ J (scalar P f Z) →
      0 ≤ M → (∀ t ∈ full L, ∀ z, |dt L (scalar P f Z) t z| ≤ M*freq L) →
      SmoothTime L ((K+1)*M) A := by
  obtain ⟨K,hK,h⟩ := StripVelocityMatrix.matrix_time GevreyBump.cutoff hα h1
  refine ⟨K,hK,?_⟩
  intro P v L f d δ C M Z J A hL hd hδ hδ' hJ hC hsize hG hs hM hB t ht
  let U := scalar P f Z
  have hc (t : ℝ) (ht : t ∈ full L) : Continuous (U t) :=
    (LevelVelocity.slice_smooth (hG.smooth hL) ht).continuous
  have hc' (t : ℝ) (ht : t ∈ full L) : Continuous (lift δ (U t)) :=
    (FirstPeriodize.smooth hδ hδ' (fun z hz ↦ (hG.profile hL ht z).2.2 (by linarith))
      (contDiff_zero.mpr (hc t ht))).continuous
  have hD (t : ℝ) (ht : t ∈ full L) (z : Point) :
      HasDerivWithinAt (fun s ↦ U s z) (dt L U t z) (full L) t :=
    StripMatrixLate.scalar_time (hG.smooth hL) ht z
  have hM' : 0 ≤ M*freq L := by unfold freq; positivity
  have H := (h hd hM' hc (fun t ht z ↦ (hG.profile hL ht z).1)
    (fun t ht z ↦ (hG.profile hL ht z).2.1) hD
    (fun t ht z hz ↦ hG.flat hL ht z (.inr hz.le))
    (fun t ht z ↦ (hB t ht z).trans (le_mul_of_one_le_right hM'
      (le_add_of_nonneg_right (abs_nonneg _))))).2 t ht
  have R := correction_deriv ht hc' hJ hC hD hB
  refine ⟨_,(H.1.add (R.1.const_smul (δ^α))).congr hs (hs t ht),?_⟩
  refine (norm_add_le _ _).trans ((add_le_add H.2 ?_).trans_eq
    (show K*(M*freq L) + M*freq L = (K+1)*M*freq L by ring))
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ δ^α)]
  refine (mul_le_mul_of_nonneg_left R.2 (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hsize hM']

end Time

section Entries
open StripVelocityMatrix (Envelope kernel background entry21)
open StripMatrixLate (coefficient minEntry maxEntry)
open TruncatedDrift (Ud)

variable {K β c A : ℝ} {B : ℝ → ℝ}

/-- Parameter inequalities for both small error sources. The margin
is relative to the smallest wave amplitude, even at initial time. -/
structure Small (L hi β c K : ℝ) : Prop where
  large : 1 ≤ L
  horizontal : (2+4*hi)*freq L ≤ 1/32
  vertical : 3*freq L ≤ 1/32
  relative : (10*K+1) * L⁻¹^75 ≤ c/2 * exp (-hi)
  shear : (2*K+c/2) * freq L ≤ β/4

theorem small_eventually (hβ : 0 < β) (hc : 0 < c) (K hi : ℝ) :
    ∀ᶠ L in atTop, Small L hi β c K := by
  have ht : Tendsto freq atTop (𝓝 0) := by
    change Tendsto (fun x : ℝ ↦ x⁻¹ ^ 78) atTop (𝓝 0)
    simpa only [zero_pow (by norm_num : (78:ℕ) ≠ 0)]
      using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 78
  have hs : Tendsto (fun L : ℝ ↦ L⁻¹^75) atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : (75:ℕ) ≠ 0)]
      using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 75
  filter_upwards [eventually_ge_atTop 1,
    (ht.const_mul (2+4*hi)).eventually (ge_mem_nhds (show (2+4*hi)*0 < 1/32 by simp)),
    (ht.const_mul 3).eventually (ge_mem_nhds (show (3:ℝ)*0 < 1/32 by norm_num)),
    (hs.const_mul (10*K+1)).eventually
      (ge_mem_nhds (show (10*K+1)*0 < c/2 * exp (-hi) by rw [mul_zero]; positivity)),
    (ht.const_mul (2*K+c/2)).eventually
      (ge_mem_nhds (show (2*K+c/2)*0 < β/4 by rw [mul_zero]; positivity))] with L hL h₁ h₂ h₃ h₄
  exact ⟨hL,h₁,h₂,h₃,h₄⟩

theorem relative_error {r : ℝ} (h : Small L hi β c K)
    (hK : 0 ≤ K) (hc : 0 < c) (hr : r ∈ Icc (exp (-hi) * freq L) (freq L)) :
    let η := noise L + 2*r
    0 ≤ η ∧ η ≤ 1/32 ∧ K*(noise L+η^2) + noise L ≤ c/2*r ∧
      K*(η+η^2) + noise L ≤ (2*K+c/2)*r ∧ K*(η+η^2) + noise L ≤ β/4 := by
  intro η
  have hl := h.large
  have hp := zero_lt_one.trans_le hl
  have hF : 0 < freq L := by unfold freq; positivity
  have hr₀ := lt_of_lt_of_le (mul_pos (exp_pos _) hF) hr.1
  have hη : 0 ≤ η := by unfold η noise; positivity
  have hη₁ : η ≤ 3*freq L := by
    have he : noise L ≤ freq L := mul_le_of_le_one_left hF.le
      (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hl))
    unfold η
    linarith only [hr.2,he]
  have hpow : freq L ≤ L⁻¹^75 := pow_le_pow_of_le_one
    (inv_nonneg.mpr hp.le) (inv_le_one_of_one_le₀ hl) (by norm_num : (75:ℕ) ≤ 78)
  have hη₂ : η^2 ≤ 9*noise L := by
    unfold noise
    refine (pow_le_pow_left₀ hη hη₁ 2).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hpow hF.le]
  have hcost : (10*K+1)*noise L ≤ c/2*r := by
    unfold noise
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right h.relative hF.le).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hr.1 (by positivity)
  have h' : K*(noise L+η^2) + noise L ≤ c/2*r := by
    linarith only [mul_le_mul_of_nonneg_left hη₂ hK,hcost]
  have h'' : K*(η+η^2) + noise L ≤ (2*K+c/2)*r := by
    rw [show K*(η+η^2) = K*(noise L+η^2) + 2*K*r by unfold η; ring]
    linarith only [h']
  exact ⟨hη,hη₁.trans h.vertical,h',h'',h''.trans
    ((mul_le_mul_of_nonneg_left hr.2 (by positivity)).trans h.shear)⟩

theorem entry_conditions {M U : Mat} {r b β₁ C : ℝ}
    (hβ : 0 < β) (hb : b ∈ Icc (β/2) (2*β))
    (h₀ : U (1,0) = 0) (hu : (U (0,1)).1 = b)
    (hr : 0 ≤ r) (h₁ : β₁ ∈ Icc c A)
    (h₂ : ‖M-U‖ ≤ β/4) (h₃ : ‖M-U‖ ≤ C*r) (h₄ : |entry21 M-r*β₁| ≤ c/2*r) :
    FirstScale.entryBounds (minEntry β c) (max (4*β) (max C (A+c/2))) r 0
      (Stretch.entries M).b (Stretch.entries M).a (Stretch.entries M).c := by
  have hf : |(M (1,0)).1| ≤ C*r := by
    have h := (norm_fst_le ((M-U) (1,0))).trans ((M-U).le_opNorm _)
    change ‖(M (1,0)-U (1,0)).1‖ ≤ _ at h
    rw [h₀,sub_zero,Real.norm_eq_abs,
      show ‖((1,0):Point)‖ = 1 by simp [Prod.norm_def],mul_one] at h
    exact h.trans h₃
  have hg : |(M (0,1)).1-b| ≤ β/4 := by
    have h := (norm_fst_le ((M-U) (0,1))).trans ((M-U).le_opNorm _)
    change ‖(M (0,1)-U (0,1)).1‖ ≤ _ at h
    rw [Prod.fst_sub,hu,Real.norm_eq_abs,
      show ‖((0,1):Point)‖ = 1 by simp [Prod.norm_def],mul_one] at h
    exact h.trans h₂
  obtain ⟨hl,hl'⟩ := abs_le.mp hg
  rw [StripVelocityMatrix.entry21_apply] at h₄
  obtain ⟨he,he'⟩ := abs_le.mp h₄
  simp only [FirstScale.entryBounds,Stretch.entries,add_zero,sub_zero]
  refine ⟨(min_le_left _ _).trans ?_,le_trans ?_ (le_max_left _ _),
    hf.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hr),
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hr).trans ?_,
    le_trans ?_ (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hr)⟩
  · linarith [hb.1]
  · linarith [hb.2]
  · linarith only [he,mul_le_mul_of_nonneg_right h₁.1 hr]
  · linarith only [he',mul_le_mul_of_nonneg_right h₁.2 hr]

set_option maxHeartbeats 600000 in
theorem entries {M : ℝ → Mat} {δ C : ℝ} {J : Point → Mat}
    (hα : 0 < α) (h1 : α < 1) (he : P.ε ≤ 1/10)
    (hβ : 0 < β) (hc : 0 < c)
    (h : Graph P v L f Z) (hn : ‖v‖ = 1) (hv : WavePhase.Symmetric P v)
    (hf : 0 < f) (hu : f ≤ hi) (hd : 8 ≤ d) (hδ : 0 < δ)
    (hs : Small L hi β c (coefficient P B)) (hB : Envelope (kernel ρ α d) B)
    (hbase : deriv (Ud ρ α P.ε d (Weighted.p P)) 0 ∈ Icc (β/2) (2*β))
    (hbeta : StripVelocityMatrix.beta ρ α d f P v ∈ Icc c A)
    (hsplit : Split M α L d δ J (scalar P f Z))
    (hJ : ∀ z ∈ cell, ‖J z‖ ≤ C) (hj : δ^α*(C*volume.real cell) ≤ noise L)
    (t : ℝ) (ht : t ∈ full L) :
    FirstScale.entryBounds (minEntry β c) (max (4*β) (max (2*coefficient P B+c/2) (A+c/2)))
      (waveAt L f t) 0 (Stretch.entries (M t)).b (Stretch.entries (M t)).a
      (Stretch.entries (M t)).c := by
  let r := waveAt L f t
  let U := matrix ρ α d (background (Weighted.p P))
  let V := matrix ρ α d (scalar P f Z t)
  let E := δ^α • correction J δ (scalar P f Z t)
  have hL := zero_lt_one.trans_le hs.large
  have hr := wave_positive hL f t
  have hE : ‖E‖ ≤ noise L := by
    unfold E
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ δ^α)]
    refine (mul_le_mul_of_nonneg_left (correction_bound hJ δ ?_) (by positivity)).trans hj
    intro z
    rw [Real.norm_of_nonneg (h.profile hL ht z).1.1]
    exact (h.profile hL ht z).1.2
  have hK : 0 ≤ coefficient P B := mul_nonneg (integral_nonneg hB.nonneg)
    (integral_nonneg (fun _ ↦ norm_nonneg _))
  obtain ⟨hη,hη',hrel,habs,hsmall⟩ :=
    relative_error hs hK hc (wave_range hL hf hu ht)
  have hdsp := h.displacement hn hL ht
  obtain ⟨h₂,h₃⟩ := StripVelocityMatrix.st_vel_error GevreyBump.cutoff GevreyBump.even
    hα h1 (by linarith : 0 < d) hn hv hB h.levels (unique hL) ht
    (lam := fun _ ↦ f) contDiffOn_const (h.odd t ht) hη hη' (fun x y hy ↦ (hdsp x y hy).1)
    (by unfold noise freq; positivity : 0 ≤ noise L) (fun x y hy ↦ (hdsp x y hy).2)
  have hshear : (U (0,1)).1 = deriv (Ud ρ α P.ε d (Weighted.p P)) 0 := by
    have hh := StripVelocityCore.background_matrix GevreyBump.cutoff hα h1
      (KernelProfile.Signed.front P he) TruncatedDrift.gevrey_window hd (0,1)
    exact (congrArg Prod.fst hh).trans (mul_one _)
  have hM : M t - U = V - U + E := by rw [hsplit t ht]; change V + E - U = _; abel
  have hadd := (norm_add_le (V-U) E).trans (add_le_add h₂ hE)
  rw [← hM] at hadd
  refine entry_conditions hβ hbase (StripVelocityMatrix.background_column _ _ _ _) hshear
    hr.le hbeta (hadd.trans hsmall) (hadd.trans habs) ?_
  rw [show M t = V+E from hsplit t ht,map_add,add_sub_right_comm]
  exact (abs_add_le _ _).trans ((add_le_add h₃ ((StripVelocityMatrix.entry21_bound E).trans hE)).trans hrel)

end Entries

section Periodic
open FirstVelocityError (Kper Supported)
open MatrixContinuity (rotatedGradient)
open LevelVelocity (Gd)
open FirstTransport (first)
variable {δ C : ℝ}

def delta (α L f : ℝ) := f / (waveCount α L : ℝ)
def width (δ : ℝ) := FirstVelocityError.d δ

def jac (α : ℝ) (z : Point) := fderiv ℝ (FirstVelocityError.error α) (-z)

theorem jac_cont (hα : 0 < α) (h1 : α < 1) : ContinuousOn (jac α) cell := by
  refine ((FirstVelocityError.smooth hα h1).continuousOn_fderiv_of_isOpen
    Metric.isOpen_ball (by simp)).comp continuous_neg.continuousOn ?_
  intro z hz
  rw [← zero_sub z]
  exact FirstVelocityError.zone_sub (FirstVelocityError.in_zone (by simp; positivity) hz)

theorem jac_bound (h : FirstVelocityError.Uniform α C) (z : Point) (hz : z ∈ cell) :
    ‖jac α z‖ ≤ C := by
  unfold jac
  rw [← zero_sub z]
  exact h.slope _ (FirstVelocityError.in_zone (by simp; positivity) hz)

theorem Graph.supported (h : Graph P v L f Z) (hL : 0 < L) (ht : t ∈ full L) :
    Supported (scalar P f Z t) :=
  ⟨fun z hz ↦ (h.profile hL ht z).2.2 (by linarith),
    (LevelVelocity.slice_smooth (h.smooth hL) ht).continuous⟩

theorem Graph.unit (h : Graph P v L f Z) (hL : 0 < L) (ht : t ∈ full L) (z : Point) :
    ‖scalar P f Z t z‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (h.profile hL ht z).1.1]
  exact (h.profile hL ht z).1.2

/-- The potential in the level equation contains both the periodic
correction and the scaled exterior potential. The smallness condition
applies only to the latter, away from its source. -/
structure Evolution (P : Weighted.Front) (α L f δ : ℝ) (Z : LevelGraph.Point → ℝ)
    (Ψ : Path) : Prop where
  periodic : ∀ t ∈ full L, ∀ x, ∀ y ∈ bands P.ε, Z ((t,x+f*(2*π/δ)),y) = Z ((t,x),y)
  diff : ∀ t ∈ full L, ∀ X Y : ℝ, 3/4 < |Y| → |Y| < 5/4 → DifferentiableAt ℝ (Ψ t) (X,Y)
  equation : ∀ t ∈ full L, ∀ x, ∀ y ∈ bands P.ε, HasDerivWithinAt (fun s ↦ Z ((s,x),y))
    (f * deriv (LevelGraph.bracket (Gd ρ α (width δ)) (Weighted.p P)
      (fun _ ↦ f) Z 1 0 (Ψ t) t y) x) (full L) t
  small : ∀ t ∈ full L, ∀ z : Point, |z.2| ∈ Icc (17/20:ℝ) (23/20) →
    ‖Kd ρ α (width δ) (scalar P f Z t) z + rotatedGradient (Ψ t) z -
      Kper α δ (scalar P f Z t) z‖ ≤ freq L

variable {Ψ : Path}

/-- The matching identity used by FirstTransport.level gives the
perturbation bound with the original physical exterior field. Only
its values at the active annulus enter this estimate. -/
theorem exterior_bound {V : Point → Point} (hδ : 0 < δ)
    (hmatch : ∀ z : Point, 3/4 < |z.2| → |z.2| < 5/4 →
      δ⁻¹ • (δ^α • TorusKernel.velocity (HeatVelocity.kernel α) (first P f δ Z t) (δ • z) +
        V (δ • z)) = Kd ρ α (width δ) (scalar P f Z t) z + rotatedGradient (Ψ t) z)
    (hext : ∀ z : Point, |z.2| ∈ Icc (17/20:ℝ) (23/20) → ‖V (δ • z)‖ ≤ δ*freq L)
    (z : Point) (hz : |z.2| ∈ Icc (17/20:ℝ) (23/20)) :
    ‖Kd ρ α (width δ) (scalar P f Z t) z + rotatedGradient (Ψ t) z -
      Kper α δ (scalar P f Z t) z‖ ≤ freq L := by
  rw [← hmatch z (by linarith [hz.1]) (by linarith [hz.2]),smul_add,← mul_smul,
    show δ⁻¹ * δ^α = δ^(α-1) by rw [Real.rpow_sub_one hδ.ne',div_eq_inv_mul]]
  change ‖Kper α δ (scalar P f Z t) z + δ⁻¹ • V (δ • z) -
    Kper α δ (scalar P f Z t) z‖ ≤ _
  rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hδ.le),
    inv_mul_le_iff₀ hδ]
  exact hext z hz

theorem Evolution.transport (h : Evolution P α L f δ Z Ψ) (hG : Graph P v L f Z)
    (hL : 0 < L) (hf : 0 < f) (hα : 0 < α) (h1 : α < 1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hc : FirstVelocityError.Uniform α C)
    (hsmall : 8*π*C*δ^α ≤ freq L) :
    FirstMatrix.transport L α (width δ) (scalar P f Z) := by
  obtain ⟨_,ht⟩ := LevelVelocity.level (ν := fun _ ↦ 1) (χ := fun _ ↦ 0)
    (β := fun _ ↦ 0) (lam := fun _ ↦ f) GevreyBump.cutoff hα h1 (FirstVelocityError.d_pos hδ)
    hG.levels (unique hL) isClosed_Icc contDiffOn_const
    (fun t _ ↦ by simpa using hasDerivWithinAt_const t (full L) f)
    (fun _ _ ↦ hf.ne') h.diff h.equation
  intro t hm z hz
  let V := rotatedGradient (Ψ t) z
  let A := Kd ρ α (width δ) (scalar P f Z t) z
  let B := Kper α δ (scalar P f Z t) z
  refine ⟨V,?_,?_⟩
  · have hh : ‖B-A‖ ≤ freq L := by
      have hper := FirstTransport.plane_period hG.levels h.periodic hm
      refine (hc.velocity hα h1 hδ hδ' (hG.supported hL hm) (hG.unit hL hm)
        hper z (by linarith [hz.2])).trans ?_
      rwa [mul_one]
    have hx : ‖A+V-B‖ ≤ freq L := h.small t hm z hz
    rw [show V = (A+V-B)+(B-A) by abel,two_mul]
    exact (norm_add_le _ _).trans (add_le_add hx hh)
  · have h' := ht t hm z.1 z.2 V (fun _ _ ↦ rfl)
    simp only [LevelVelocity.transport,mul_zero,zero_mul,zero_add,one_smul] at h'
    exact h'

/-- The actual zero-extended matrix, or any agreeing choice off the
endpoints. Only times in the closed physical interval are prescribed. -/
def Actual (P : Weighted.Front) (α L f δ : ℝ) (Z : LevelGraph.Point → ℝ) (A : ℝ → Mat) :=
  ∀ t ∈ full L, A t = δ^α • fderiv ℝ (Synthesis.velocity α (first P f δ Z t)) 0

theorem trace {w : Field} (h1 : α < 1) (hp : SmoothPeriodic w) (a : ℝ) :
    traceless (a • fderiv ℝ (Synthesis.velocity α w) 0) := by
  have h2 : α ≤ 2 := by linarith
  have hv := Synthesis.velocity_smooth h2 hp
  have he := congrFun (FourierDeriv.divergence_free (hv.of_le (by simp))
    (Synthesis.velocity_periodic _ _) (Synthesis.velocity_law h2 hp)) 0
  have hd := (hv.differentiable (by simp) 0).hasFDerivAt
  change fderiv ℝ (fun z ↦ (Synthesis.velocity α w z).1) 0 (1,0) +
    fderiv ℝ (fun z ↦ (Synthesis.velocity α w z).2) 0 (0,1) = 0 at he
  rw [hd.fst.fderiv,hd.snd.fderiv] at he
  change a * (fderiv ℝ (Synthesis.velocity α w) 0 (1,0)).1 +
    a * (fderiv ℝ (Synthesis.velocity α w) 0 (0,1)).2 = 0
  rw [← mul_add]
  exact mul_eq_zero_of_right _ he

theorem from_synthesis {A : ℝ → Mat} (h : Evolution P α L f δ Z Ψ) (hG : Graph P v L f Z)
    (hL : 0 < L) (hα : 0 < α) (h1 : α < 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hw : ∀ t ∈ full L, ContDiff ℝ ∞ (first P f δ Z t)) (hA : Actual P α L f δ Z A) :
    Split A α L (width δ) δ (jac α) (scalar P f Z) ∧
      ∀ t ∈ full L, traceless (A t) := by
  have hp (t) (ht : t ∈ full L) : SmoothPeriodic (first P f δ Z t) :=
    ⟨hw t ht,FirstPeriodize.periodic hδ hδ' (hG.supported hL ht).vanish
      (FirstTransport.plane_period hG.levels h.periodic ht)⟩
  constructor
  · intro t ht
    rw [hA t ht,← HeatVelocity.velocity_eq_synthesis hα h1 (hp t ht)]
    exact FirstVelocityError.matrix_kernel hα h1 hδ hδ' (hG.supported hL ht)
      (fun z ↦ (hG.profile hL ht z).1) (fun z ↦ (hG.profile hL ht z).2.1)
  · intro t ht
    rw [hA t ht]
    exact trace h1 (hp t ht) _

end Periodic

section Cutoff
open TruncatedDrift (Ud)

variable {D C : ℝ}

theorem noise_le (hL : 1 ≤ L) : noise L ≤ freq L ∧ freq L ≤ 1 := by
  have hl := zero_lt_one.trans_le hL
  have hi := inv_le_one_of_one_le₀ hL
  exact ⟨mul_le_of_le_one_left (by unfold freq; positivity) (pow_le_one₀ (by positivity) hi),
    pow_le_one₀ (inv_nonneg.mpr hl.le) hi⟩

theorem finite_cost (ha : 0 < α) (h1 : α < 1) (hi : ℝ) (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ L in atTop, ∀ f : ℝ, 0 < f → f ≤ hi → (delta α L f)^α * A ≤ noise L := by
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop (hi^α*A)] with L hL hK
  intro f hf hu
  have hl : 1 ≤ L := by linarith
  have hp : 0 < L := by linarith
  refine (mul_le_mul_of_nonneg_right (FirstScale.reciprocal_period_bounds ha h1 hL hf hu).1
    hA).trans ?_
  rw [div_mul_eq_mul_div,noise,freq,inv_pow,inv_pow,← mul_inv,← pow_add,← one_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine (mul_le_mul_of_nonneg_right hK (by positivity)).trans ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ hl (by norm_num)

theorem large_width (ha : 0 < α) (h1 : α < 1) (hi : ℝ) (hD : 8 ≤ D) :
    ∀ᶠ L in atTop, ∀ f : ℝ, 0 < f → f ≤ hi →
      let δ := delta α L f
      0 < δ ∧ δ ≤ 1 ∧ D ≤ width δ := by
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop hi,
    eventually_ge_atTop (8*D*hi)] with L hL hhi hK
  intro f hf hu δ
  have hn := (FirstScale.waveCount_bounds ha h1 hL).2.1
  have hn' : 0 < (waveCount α L : ℝ) := lt_of_lt_of_le (by linarith) hn
  have hδ : 0 < δ := div_pos hf hn'
  refine ⟨hδ,(div_le_one hn').mpr ((hu.trans hhi).trans hn),?_⟩
  rw [width,FirstVelocityError.d,le_div_iff₀ (by norm_num),le_div_iff₀ hδ]
  unfold δ delta
  rw [← mul_div_assoc,div_le_iff₀ hn']
  have hh : D*8*f ≤ 8*D*hi := by
    linarith only [mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ D)]
  exact (hh.trans (hK.trans hn)).trans
    (le_mul_of_one_le_left hn'.le (by linarith [pi_gt_three]))

theorem shear_eventually (ha : 0 < α) (h1 : α < 1) (he : P.ε ≤ 1/10) :
    let β := StripVelocityCore.beta α P.ε (Weighted.p P)
    ∀ᶠ d in atTop, deriv (Ud ρ α P.ε d (Weighted.p P)) 0 ∈ Icc (β/2) (2*β) := by
  intro β
  have hp := KernelProfile.Signed.front P he
  have hb : 0 < β := StripVelocityCore.beta_pos ha h1 hp
  let A := TruncatedDrift.errorConst α (Weighted.p P) 1
  have hc : Tendsto (fun d : ℝ ↦ d ^ (-1-α)) atTop (𝓝 0) := by
    rw [show -1-α = -(1+α) by ring]
    exact tendsto_rpow_neg_atTop (by positivity)
  filter_upwards [eventually_ge_atTop 8,
    (hc.const_mul A).eventually (ge_mem_nhds (show A*0 < β/2 by linarith))] with d hd hn
  have h' : |deriv (Ud ρ α P.ε d (Weighted.p P)) 0 - β| ≤ β/2 :=
    (StripVelocityCore.drift_error ha h1 hp TruncatedDrift.gevrey_window hd).2.trans hn
  exact ⟨by linarith [(abs_le.mp h').1],by linarith [(abs_le.mp h').2]⟩

end Cutoff

section Assembly
open StripMatrixLate (coefficient minEntry)
open FirstTransport (first)

variable {c C : ℝ} {A : ℝ → Mat}

/-- Full first-strip estimates before enlarging the constants for
the later strips, with no additive floor. -/
structure Result (c C L f : ℝ) (A : ℝ → Mat) : Prop where
  trace : ∀ t ∈ full L, traceless (A t)
  bounds : ∀ t ∈ full L, FirstScale.entryBounds c C (waveAt L f t) 0
    (Stretch.entries (A t)).b (Stretch.entries (A t)).a (Stretch.entries (A t)).c
  derivative : SmoothTime L C A
  regular : Regular A (full L) (C*freq L)

theorem Result.prediction {c₀ C₀ : ℝ} (h : Result c C L f A) (hL : 0 < L) (τ : ℝ)
    (hC : 0 ≤ C) (hc : c₀ ≤ c) (hc' : C ≤ C₀) :
    Outer.Prediction.FirstEntries c₀ C₀ f τ L A := by
  refine AssignedStretch.first_entries (hC.trans hc') ?_ ?_
  · exact fun t ht ↦ (h.bounds t ht).weaken (wave_positive hL f t).le hc hc' (by positivity)
  · exact (h.regular.restrict (inter_subset_right)).weaken
      (mul_le_mul_of_nonneg_right hc' (by unfold freq; positivity))

theorem actual_outer {a : StripSpace.Parameters} {V : StripSource.Family a (time L)}
    {W : a.space → Path} {x : a.space}
    (hδ : a.δ = delta a.α L f)
    (hw : ∀ t ∈ full L, W x t = first P f (delta a.α L f) Z t) :
    Actual P a.α L f (delta a.α L f) Z (Outer.firstMatrix V W x) := by
  intro t ht
  change t ∈ Icc 0 (time L) at ht
  rw [Outer.firstMatrix,ite_eq_left ht,hw t ht]
  change a.δ ^ a.α • _ = _
  rw [hδ]

set_option maxHeartbeats 1600000 in
/-- Assemble Proposition 5.13(iv) with constants independent of the
large scale, initial graph, exterior data and all derivative orders. -/
theorem uniform (hα : 0 < α) (h1 : α < 1) :
    ∃ εmax : ℝ, 0 < εmax ∧ ∀ P : Weighted.Front, P.ε ≤ 1/10 → P.ε ≤ εmax →
    ∀ lo hi : ℝ, 0 < lo → lo ≤ hi →
    ∃ cA CA : ℝ, 0 < cA ∧ cA ≤ CA ∧ ∀ᶠ L : ℝ in atTop,
    ∀ {f u R G z} (g : WaveCone.Frozen P hα h1 f u R G z),
    f ∈ Icc lo hi → WeightedBlock.m P (Dispersion.input hα h1 le_rfl f) < 0 →
    ∀ {Z : LevelGraph.Point → ℝ} {Ψ : Path} {A : ℝ → Mat},
    let δ := delta α L f
    Graph P (WaveAssembly.seed g 0) L f Z → Evolution P α L f δ Z Ψ →
    (∀ t ∈ full L, ContDiff ℝ ∞ (first P f δ Z t)) →
    Actual P α L f δ Z A → Result cA CA L f A := by
  obtain ⟨εmax,hεmax,hphys⟩ := StripVelocityMatrix.beta_physical
    GevreyBump.cutoff TruncatedDrift.gevrey_window GevreyBump.even hα h1
  refine ⟨εmax,hεmax,?_⟩
  intro P he hε lo hi hlo hhi
  have hhi' := hlo.trans_le hhi
  obtain ⟨d₀,c₁,A₁,hd₀,hc₁,hA₁,hbeta⟩ := hphys P hε lo hi hlo hhi
  obtain ⟨B,hB⟩ := StripVelocityMatrix.uniform_kernel GevreyBump.cutoff hα
  obtain ⟨D,hD,hvel⟩ := StripVelocityCore.measurable_velocity GevreyBump.cutoff hα h1
  obtain ⟨P₀,hP₀⟩ := LevelVelocity.front_bound P
  obtain ⟨K,hK,hTime⟩ := differentiate hα h1
  obtain ⟨C,hC⟩ := FirstVelocityError.uniform hα h1
  let E := coefficient P B
  let β := StripVelocityCore.beta α P.ε (Weighted.p P)
  have hp := KernelProfile.Signed.front P he
  have hβ : 0 < β := StripVelocityCore.beta_pos hα h1 hp
  let cA := minEntry β c₁
  let CA := max (max (4*β) (max (2*E+c₁/2) (A₁+c₁/2))) ((K+1)*cost D P₀ hi)
  have hcA : 0 < cA := by unfold cA minEntry; positivity
  have hCA : cA ≤ CA := le_trans (min_le_left _ _)
    (le_trans (show β/4 ≤ 4*β by linarith) ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨cA,CA,hcA,hCA,?_⟩
  have hc := hC.positive
  obtain ⟨d₁,hshear⟩ := eventually_atTop.1 (shear_eventually hα h1 he)
  filter_upwards [large_width hα h1 hi (hd₀.trans (le_max_left _ d₁)),
    finite_cost hα h1 hi (C*volume.real cell) (by positivity),
    finite_cost hα h1 hi (8*π*C) (by positivity),
    small_eventually hβ hc₁ E hi] with L hs hcor hv hs'
  intro f u R G z g hf hm Z Ψ A δ hG hΨ hw hA
  have hL := zero_lt_one.trans_le hs'.large
  have hf' := hlo.trans_le hf.1
  obtain ⟨hδ,hδ',hd⟩ := hs f hf' hf.2
  have hd' := (le_max_left _ _).trans hd
  let d := width δ
  have hdp : 0 < d := FirstVelocityError.d_pos hδ
  obtain ⟨hsplit,htrace⟩ := from_synthesis hΨ hG hL hα h1 hδ hδ' hw hA
  have hnorm := StripVelocityMatrix.normalized_seed g
  have hE := entries hα h1 he hβ hc₁ hG hnorm.1 hnorm.symm hf' hf.2
    (hd₀.trans hd') hδ hs' (hB d hdp) (hshear d ((le_max_right _ _).trans hd))
    (hbeta f u R G z g hf.1 hm d f hd' hf) hsplit (jac_bound hC) (hcor f hf' hf.2)
  have hv' : 8*π*C*δ^α ≤ freq L := by
    rw [mul_comm]
    exact (hv f hf' hf.2).trans (noise_le hs'.large).1
  have hctrl : StripMatrixLate.Control P α d D := fun hw hr hs hh ↦
    hvel hdp hp hw.aestronglyMeasurable hr hs hh
  have hbound := time_bound hG hnorm.1 hs'.large hf' hf.2 hs'.horizontal hP₀
    hD.le hctrl (hΨ.transport hG hL hf' hα h1 hδ hδ' hC hv')
  have hj := (hcor f hf' hf.2).trans ((noise_le hs'.large).1.trans (noise_le hs'.large).2)
  have hT := hTime hL hdp hδ hδ' (jac_cont hα h1) (jac_bound hC) hj hG hsplit
    (by unfold cost; positivity) hbound
  have hT' : SmoothTime L CA A := by
    intro t ht
    obtain ⟨D,hD,hb⟩ := hT t ht
    exact ⟨D,hD,hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by unfold freq; positivity))⟩
  refine ⟨htrace,?_,hT',hT'.regular (hcA.le.trans hCA)⟩
  exact fun t ht ↦ (hE t ht).weaken (wave_positive hL f t).le le_rfl (le_max_left _ _) le_rfl

end Assembly

end Gsqg.FirstMatrix

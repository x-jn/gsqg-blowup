module

public import Gsqg.EarlyUniform
public import Gsqg.StripWaveAssembly
public import Gsqg.SlowProjection

@[expose] public section

/-!
# The frozen wave tail in the common primed space (§5.11, Step 3a)

The terminal tower is fixed on each strip. Only the starting time of
its constant extension moves. The summable second-jet majorant is taken
before the mixed integral. The synthesized coefficient is then identified
with the assigned physical series, including its vertical endpoints.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Gsqg.GraphFront
namespace Gsqg.EarlyWave

open StripWave (terminal amplitude waveMode amplitude_pos amplitude_le)
open StripWaveTail (Estimate upper)
open StripWaveAssembly (mode mode_norm)
open EarlySpectral (Scale Fourier Primed J ordinate)
open GraphContinuity (Space)
open Weighted (Front both)
open Mixed (mixed)
open SlowProjection (front)
open VerticalJet (coordCLM domain)
open StarProduct (synth)

set_option maxRecDepth 8192
variable {F : Front} {Z : ℕ → ℤ → Space F 2} {L f N Q : ℝ}
    {X : Type*} {a : X → ℝ}

def entry (L f : ℝ) (Z : ℕ → ℤ → Space F 2) (t k : ℝ) :=
  front F 1 (mode L f Z t k)

theorem entry_bound (h : Estimate L f N Z) (hL : 0 < L) (hf : 0 < f)
    {t : ℝ} (ht : t ≤ 0) (k : ℝ) :
    ‖entry L f Z t k‖ ≤ terminal L ^ 2 * upper (f/16) (terminal L) Z k := by
  rw [entry,LinearIsometryEquiv.norm_map]
  apply (mode_norm _ _ _ _ _).trans
  have hp := amplitude_pos hL f t
  have hw : 1 ≤ (1+|k|)^2 * Real.exp (f/16*|k|) :=
    one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))) (Real.one_le_exp (by positivity))
  have h₁ := h.dominates t ht k
  unfold StripWaveTail.weighted at h₁
  have h₂ := (le_mul_of_one_le_left
    (show 0 ≤ (amplitude L f t ^ 2)⁻¹ * ‖waveMode Z (amplitude L f t) k‖ by positivity)
    hw).trans h₁
  exact ((inv_mul_le_iff₀ (pow_pos hp 2)).mp h₂).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le (amplitude_le hL hf ht) _)
      (h.major_nonneg k))

theorem entry_cont (h : Estimate L f N Z) (k : ℝ) :
    ContinuousOn (fun s => entry L f Z s k) (Iic 0) :=
  (front F 1).continuous.comp_continuousOn
    ((GraphFront.lower F (Nat.le_succ 1)).continuous.comp_continuousOn (h.continuous k))

theorem entry_off {k : ℝ} (hk : k ∉ range Mixed.integers) (L f : ℝ)
    (Z : ℕ → ℤ → Space F 2) (t : ℝ) : entry L f Z t k = 0 := by
  simp only [entry,mode,waveMode,Mixed.assemble,dite_eq_right hk,Pi.zero_apply,map_zero]

/-- The same coefficient is used at each atom before and after the
projection onto the first jet. -/
def wave (Q : ℝ) (h : Estimate L f N Z) (ha : ∀ x, a x ≤ 0) (x : X) :
    Fourier Q F.ε := fun k =>
  ⟨fun s => entry L f Z (max s.val (a x)) k,
    (entry_cont h k).comp_continuous (continuous_subtypeVal.max continuous_const)
      (fun t => max_le t.property.2 (ha x))⟩

theorem wave_off {k : ℝ} (hk : k ∉ range Mixed.integers)
    (Q : ℝ) (h : Estimate L f N Z) (ha : ∀ x, a x ≤ 0) (x : X) :
    wave Q h ha x k = 0 := by
  ext s : 1
  exact entry_off hk _ _ _ _

theorem wave_bound (Q : ℝ) (h : Estimate L f N Z) (hL : 0 < L) (hf : 0 < f)
    (ha : ∀ x, a x ≤ 0) (x : X) (k : ℝ) :
    ‖wave Q h ha x k‖ ≤ terminal L ^ 2 * upper (f/16) (terminal L) Z k :=
  (ContinuousMap.norm_le _ (mul_nonneg (sq_nonneg _) (h.major_nonneg k))).mpr
    (fun s => entry_bound h hL hf (max_le s.property.2 (ha x)) k)

theorem integrable (Q : ℝ) (h : Estimate L f N Z) (hL : 0 < L) (hf : 0 < f)
    (ha : ∀ x, a x ≤ 0) (x : X) : Integrable (wave Q h ha x) mixed := by
  rw [Mixed.integrable_mixed_iff]
  constructor
  · apply (integrable_zero _ _ _).congr
    filter_upwards [(countable_range Mixed.integers).ae_notMem volume] with k hk
    exact (wave_off hk Q h ha x).symm
  · have hj := (Mixed.integrable_mixed_iff.mp (h.major_integrable.const_mul (terminal L^2))).2
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hj
    intro j
    exact (wave_bound Q h hL hf ha x j).trans (le_abs_self _)

theorem extension (Q : ℝ) (h : Estimate L f N Z) (ha : ∀ x, a x ≤ 0) (x : X) :
    ∀ᵐ k ∂mixed, ∀ r t : Scale Q, r.val ≤ t.val → t.val = a x →
      wave Q h ha x k r = wave Q h ha x k t := by
  filter_upwards with k r t hr ht
  simp only [wave,ContinuousMap.coe_mk,max_eq_right (hr.trans_eq ht),ht,max_self]

theorem primed [TopologicalSpace X] (Q : ℝ) (h : Estimate L f N Z) (hL : 0 < L)
    (hf : 0 < f) (ha : ∀ x, a x ≤ 0) (hc : Continuous a)
    {u : ℕ → X} {x : X} (hu : Tendsto u atTop (𝓝 x)) :
    Primed (wave Q h ha) x u := by
  let b (k : ℝ) := terminal L ^ 2 * upper (f/16) (terminal L) Z k
  have hi : Integrable b mixed := h.major_integrable.const_mul _
  have hw := integrable Q h hL hf ha
  have he (k : ℝ) : Continuous (fun z : X => wave Q h ha z k) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (entry_cont h k).comp_continuous
      (continuous_snd.subtypeVal.max (hc.comp continuous_fst))
      (fun t => max_le t.2.property.2 (ha t.1))
  have hs := tendsto_integral_of_dominated_convergence
    (μ := mixed) (F := fun n k => ‖wave Q h ha x k - wave Q h ha (u n) k‖)
    (f := fun _ => (0:ℝ)) (fun k => b k + b k)
    (fun n => ((hw x).sub (hw (u n))).norm.1)
    (hi.add hi) (fun n => Eventually.of_forall fun k => by
      rw [norm_norm]
      exact (norm_sub_le _ _).trans (add_le_add (wave_bound Q h hL hf ha x k)
        (wave_bound Q h hL hf ha (u n) k)))
    (Eventually.of_forall fun k => by
      simp_rw [norm_sub_rev (wave Q h ha x k)]
      exact tendsto_iff_norm_sub_tendsto_zero.mp (((he k).tendsto x).comp hu))
  simpa only [integral_zero] using! hs

theorem entry_eval {y : ℝ} (hy : y ∈ domain F.ε) (L f : ℝ) (Z : ℕ → ℤ → Space F 2)
    (t : ℝ) (n : ℤ) :
    coordCLM (domain F.ε) 1 0 ⟨y,hy⟩ (entry L f Z t n) =
      StripWave.evalJet F 2 y (StripWave.tail (amplitude L f t) Z n) := by
  have hy' : y ∈ both F := (SlowProjection.both_eq F).ge hy
  rw [entry,VerticalJet.coordCLM_apply,SlowProjection.front_eq F _ _ hy',mode,
    GraphFront.lower_zero,waveMode,Mixed.assemble_int,StripWave.evalJet_apply,
    GraphEnergy.toFun,Compactness.rep_of_mem _ hy']

theorem synthesis (Q : ℝ) (h : Estimate L f N Z) (hL : 0 < L) (hf : 0 < f)
    (ha : ∀ x, a x ≤ 0) (x : X) (s : Scale Q) (u y : ℝ)
    (hy : y ∈ LevelGraph.bands F.ε) :
    ordinate (wave Q h ha x) s u y =
      (StripWave.synthesize (StripWave.evalJet F 2)
        (StripWave.tail (amplitude L f (max s.val (a x))) Z) u y).re := by
  have hm : y ∈ domain F.ε := by rwa [LevelVelocity.domain_eq]
  let A := coordCLM (domain F.ε) 1 0 ⟨y,hm⟩
  let H := fun k => wave Q h ha x k s
  have hi : Integrable H mixed := EarlySpectral.evaluated (integrable Q h hL hf ha x) s
  unfold ordinate GraphIncrement.profile
  rw [Compactness.rep_of_mem _ hm]
  change (A (synth mixed H u)).re = _
  rw [← StarProduct.synth_map A hi]
  apply congrArg Complex.re
  let b := fun k : ℝ => Complex.exp (↑(k*u) * Complex.I) • A (H k)
  have hb : Integrable b mixed :=
    Push.integrable_phase (S := fun k => k) (A.integrable_comp hi) measurable_id u
  have hz : ∫ k, b k = 0 := by
    have he : b =ᵐ[volume] (fun _ => 0) := by
      filter_upwards [(countable_range Mixed.integers).ae_notMem volume] with k hk
      simp only [b,H,wave_off hk,zero_apply,map_zero,smul_zero]
    rw [integral_congr_ae he,integral_zero]
  change (∫ k, b k ∂mixed) = _
  rw [Mixed.integral_mixed hb,hz,zero_add,StripWave.synthesize]
  apply tsum_congr
  intro n
  change Complex.exp (↑((n:ℝ)*u) * Complex.I) • A (entry L f Z (max s.val (a x)) n) = _
  rw [show A _ = _ from entry_eval hm L f Z (max s.val (a x)) n,smul_eq_mul]

section Assigned
open StripSpace StripSpace.Parameters StripSource StripMap FirstStretch MovingFrame
  Outer EarlyUniform
open StripWaveTail (zeta coeff Result)

variable {d : Parameters} {γ c C τ c₀ lo hi CV Cw : ℝ}
  {v : Family d.enlarge (time (d.L 0))}
  {hα : 0 < d.α} {h₁ : d.α < 1} {hd : StripData.Conclusions d.enlarge}
  {n m : ℕ} {s : Stage (a := d) v hα h₁ hd c C τ n}
  {I : Inputs s γ GevreyBump.ρ CV Cw}
  {k : ComparisonGeneral.Constants}
  (p : Profiles I F k m c₀ lo hi)

def first (x : d.enlarge.space) :=
  TimeChange.clock (time (d.L 0)) (rate s x) (p.clock.joining x)

theorem first_nonpos (x : d.enlarge.space) : first p x ≤ 0 :=
  (p.clock.join x).late.rescale.start_mem.2

def assigned (h : Estimate L p.f N Z) : Spectrum p :=
  wave (Scales.Q (d.L 0) (n+1)) h (first_nonpos p)

theorem part (h : Estimate L p.f N Z) (hL : 0 < L) (hlo : 0 < lo) :
    Part p (assigned p h) := by
  have hf := hlo.trans_le p.clock.frequency.1
  exact ⟨integrable _ h hL hf (first_nonpos p),extension _ h (first_nonpos p),
    fun _ _ hu => primed _ h hL hf (first_nonpos p) p.clock.coefficients.change.initial hu⟩

variable {hε : F.ε ≤ 1/10} {hf : 0 ≤ p.f} {u : Space F 0}
    {W : WaveHigh.Series F hε hα h₁ p.f (StripWave.mu L) hf u}

/-- Synthesis at physical time uses the nonlinear tail of the same
tower as in Lemma 5.6. -/
theorem assigned_value (h : Result L p.f N W) (hL : 0 < L) (hlo : 0 < lo)
    (x : d.enlarge.space) {r : ℝ} (hr : r ∈ Icc (p.clock.joining x) (time (d.L 0)))
    {t : Scale (Scales.Q (d.L 0) (n+1))} (ht : t.val = TimeChange.clock (time (d.L 0)) (rate s x) r)
    (z y : ℝ) (hy : y ∈ LevelGraph.bands F.ε) :
    ordinate (assigned p h.major x) t z y = (zeta W L t z y).re := by
  have hs : first p x ≤ t.val := by
    rw [ht]
    exact (p.clock.join x).late.rescale.strict.monotoneOn
      (left_mem_Icc.mpr (p.clock.join x).stop.le) hr hr.1
  rw [assigned,synthesis _ h.major hL (hlo.trans_le p.clock.frequency.1) _ _ _ z y hy,
    max_eq_left hs]
  rfl

end Assigned

end Gsqg.EarlyWave

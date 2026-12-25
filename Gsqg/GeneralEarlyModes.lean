module

public import Gsqg.GeneralWaves

@[expose] public section

/-!
# Primed convergence on the full input space of Proposition 5.1

We keep the physical joining times and their inverse-clock images distinct.
The two varying atoms and the nonlinear frozen tail are extended constantly
before the same inverse-clock crossing. They can then be added to the
slow graph and the correction in the topology of §5.11, Step 3.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Gsqg.GraphFront

namespace Gsqg.GeneralWaves

open Weighted (Front)
open GeneralInputs (Params)
open GeneralClock (Clock rate)
open EarlySpectral (Scale Fourier Primed Represents ordinate)
open EvolutionContinuity (extend)
open Mixed (mixed)
open TimeChange (clock)
open WaveVarying (ell)
open StripWaveTail (zeta)
open ComparisonLateOn (Λ)

set_option maxRecDepth 16000
set_option maxHeartbeats 900000

variable {s : Params} {lo hi f U D V N e : ℝ} {F : Front} {he : F.ε ≤ 1/10}
  {b : Clock s lo hi f}

theorem start_nonpos (b : Clock s lo hi f) (x : GeneralInputs.Datum s) : start b x ≤ 0 :=
  (b.join x).late.rescale.start_mem.2

theorem start_le (b : Clock s lo hi f) (x : GeneralInputs.Datum s) {r : ℝ}
    (hr : r ∈ Icc (b.joining x) s.T) : start b x ≤ clock s.T (rate x) r :=
  (b.join x).late.rescale.strict.monotoneOn
    (left_mem_Icc.mpr (b.join x).stop.le) hr hr.1

/-- Convergence of the coefficients along *any* convergent sequence of
admissible paths, without compactness of the entire input space. -/
theorem converges (b : Clock s lo hi f) {u : ℕ → GeneralInputs.Datum s} {x : GeneralInputs.Datum s}
    (hu : Tendsto u atTop (𝓝 x)) :
    WaveTrace.Converges (fun i => strip b (u i)) (strip b x) := by
  have h := b.coefficients.limits b.pos
    (fun y => ⟨(b.join y).start.le,(b.join y).stop.le⟩) hu
  have e (y : GeneralInputs.Datum s) :
      extend (strip b y).start (strip b y).κ =
        ClockContinuity.pull s.α s.H (fun x : GeneralInputs.Datum s => x.frame) b.joining
          (ClockContinuity.lam f (fun x : GeneralInputs.Datum s => x.frame)) y := by
    funext t
    rw [EvolutionContinuity.extend,max_comm]
    rfl
  have e' (y : GeneralInputs.Datum s) :
      extend (strip b y).start (strip b y).B =
        ClockContinuity.ratio s.α s.H (fun x : GeneralInputs.Datum s => x.frame) b.joining
          (fun x => x.b₀) y := by
    funext t
    rw [EvolutionContinuity.extend,max_comm]
    rfl
  refine ⟨h.initial,?_,?_⟩
  · simp_rw [e]
    exact h.frequency
  · simp_rw [e']
    exact h.B

/-- A single Fourier part, including the common left extension. -/
structure Part (b : Clock s lo hi f) (A : GeneralInputs.Datum s → Fourier s.Q e) : Prop where
  integrable : ∀ x, Integrable (A x) mixed
  extension : ∀ x, ∀ᵐ k ∂mixed, ∀ r t : Scale s.Q,
    r.val ≤ t.val → t.val = start b x → A x k r = A x k t
  limit : ∀ (u : ℕ → GeneralInputs.Datum s) x, Tendsto u atTop (𝓝 x) → Primed A x u

structure Spectral (b : Clock s lo hi f) (G : GeneralInputs.Datum s → LevelGraph.Point → ℝ)
    (A : GeneralInputs.Datum s → Fourier s.Q e) : Prop extends Part b A where
  original : ∀ x, ∀ r ∈ Icc (b.joining x) s.T,
    ∀ t : Scale s.Q, t.val = clock s.T (rate x) r →
    ∀ a, ∀ y ∈ LevelGraph.bands e, G x ((r,a),y) = ordinate (A x) t a y

section Sum
variable {A B : GeneralInputs.Datum s → Fourier s.Q e} {G : GeneralInputs.Datum s → LevelGraph.Point → ℝ}

theorem Part.add (h : Part b A) (g : Part b B) : Part b (A+B) where
  integrable x := (h.integrable x).add (g.integrable x)
  extension x := by
    filter_upwards [h.extension x,g.extension x] with k hk hk' r t hrt ht
    simp only [Pi.add_apply,add_apply,hk r t hrt ht,hk' r t hrt ht]
  limit u x hu := Primed.add h.integrable g.integrable (h.limit u x hu) (g.limit u x hu)

theorem Part.ordinate_add (h : Part b A) (g : Part b B) (x : GeneralInputs.Datum s)
    (t : Scale s.Q) (z y : ℝ) :
    ordinate ((A+B) x) t z y = ordinate (A x) t z y + ordinate (B x) t z y := by
  have hu := EarlySpectral.evaluated (h.integrable x) t
  have hv := EarlySpectral.evaluated (g.integrable x) t
  have he : StarProduct.synth mixed (fun k => (A+B) x k t) z =
      StarProduct.synth mixed (fun k => A x k t) z +
      StarProduct.synth mixed (fun k => B x k t) z := by
    simp only [StarProduct.synth,Pi.add_apply,add_apply,smul_add]
    exact integral_add (Push.integrable_phase hu measurable_id z)
      (Push.integrable_phase hv measurable_id z)
  unfold ordinate
  rw [he]
  simp only [GraphIncrement.profile,map_add,VerticalJet.rep_add,Pi.add_apply,Complex.add_re]

theorem Spectral.represents (h : Spectral b G A) :
    Represents s.T s.Q e b.joining rate G A :=
  Represents.of_original h.integrable (fun x => (b.join x).late.rescale)
    (fun x => (abs_le.mp (b.join x).late.coefficients.length).1) h.extension h.original

/-- Transport a slow spectrum already represented on the clamped time
interval into the form used by the four-term sum. -/
theorem Spectral.of_represents (h : Represents s.T s.Q e b.joining rate G A)
    (he : ∀ x, ∀ᵐ k ∂mixed, ∀ r t : Scale s.Q,
      r.val ≤ t.val → t.val = start b x → A x k r = A x k t)
    (hp : ∀ x, ∀ u : ℕ → GeneralInputs.Datum s, Tendsto u atTop (𝓝 x) → Primed A x u) :
    Spectral b G A := by
  refine ⟨⟨h.member,he,fun u x => hp x u⟩,?_⟩
  intro x r hr t ht a y hy
  refine h.graph x r hr t ?_ a y hy
  rw [ht]
  exact max_eq_left (start_le b x hr)

end Sum

namespace Waves

variable (w : Waves F he b U D V N)

theorem trace_limit {u : ℕ → GeneralInputs.Datum s} {x : GeneralInputs.Datum s} (hu : Tendsto u atTop (𝓝 x)) :
    WaveTrace.Converges (fun i => w.trace (u i)) (w.trace x) := by
  have h := converges b hu
  exact ⟨h.time,h.stretch,h.shear⟩

theorem mode_continuous (x : GeneralInputs.Datum s) :
    ContinuousOn (w.z x) (Icc (start b x) 0) := (w.mode x).continuous

def leading : GeneralInputs.Datum s → Fourier s.Q F.ε :=
  EarlyModes.wave s.Q (start_nonpos b) (z := w.z) w.mode_continuous

def tail : GeneralInputs.Datum s → Fourier s.Q F.ε :=
  EarlyWave.wave s.Q w.frozen.tail.major (start_nonpos b)

theorem leading_part : Part b w.leading := by
  have hz (x : GeneralInputs.Datum s) : ContinuousOn (w.z x) (Icc (start b x) 0) :=
    (w.mode x).continuous
  refine ⟨fun x => EarlyModes.integrable (EarlyModes.path _ (start_nonpos b) hz x),
    EarlyModes.extension _ (start_nonpos b) hz,?_⟩
  intro u x hu
  exact EarlyModes.primed _ (start_nonpos b) hz (EarlyModes.stable w.mode w.large
    w.frozen.normal_pos w.regular (converges b hu))

theorem tail_part : Part b w.tail := by
  have h := w.frozen.tail.major
  exact ⟨EarlyWave.integrable _ h w.large w.positive (start_nonpos b),
    EarlyWave.extension _ h (start_nonpos b),
    fun _ _ hu => EarlyWave.primed _ h w.large w.positive (start_nonpos b)
      b.coefficients.change.initial hu⟩

theorem leading_value (x : GeneralInputs.Datum s) {r : ℝ} (hr : r ∈ Icc (b.joining x) s.T)
    {t : Scale s.Q} (ht : t.val = clock s.T (rate x) r)
    (a y : ℝ) (hy : y ∈ LevelGraph.bands F.ε) :
    ordinate (w.leading x) t a y = (ell (w.z x) t a y).re := by
  have hs : start b x ≤ t.val := ht.symm ▸ start_le b x hr
  have hv := EarlyModes.synthesis s.Q (start_nonpos b) w.mode_continuous x t a y hy
  rw [max_eq_right hs] at hv
  exact hv

theorem tail_value (x : GeneralInputs.Datum s) {r : ℝ} (hr : r ∈ Icc (b.joining x) s.T)
    {t : Scale s.Q} (ht : t.val = clock s.T (rate x) r)
    (a y : ℝ) (hy : y ∈ LevelGraph.bands F.ε) :
    ordinate (w.tail x) t a y = (zeta w.tower s.L t a y).re := by
  have hs : start b x ≤ t.val := ht.symm ▸ start_le b x hr
  rw [tail,EarlyWave.synthesis _ w.frozen.tail.major w.large w.positive _ _ _ a y hy,
    max_eq_left hs]
  rfl

variable {ha : 0 < s.α} {hu : s.α < 1} {hf : CriticalBand.Thin s.α F}
  {R Z₀ C' A lo' B : ℝ} {n₆ n₇ : ℕ}
  {r : LateParameters.Prepared ha hu hf R s.l f Z₀ C' A lo' s.c₀ (Λ s.α) B n₆ n₇}
  {z : Correction r w}

/-- Constant extension of the selected mixed correction. -/
theorem correction_part (hc : ∀ (u : ℕ → GeneralInputs.Datum s) x,
    Tendsto u atTop (𝓝 x) → Primed (spectrum w z) x u) : Part b (spectrum w z) :=
  ⟨fun x => LateSynthesis.integrable (z x),fun x => LateSynthesis.extension (z x),hc⟩

/-- Assemble the actual graph, with no further identification premise on
the two waves or the correction. Only the slow spectrum and convergence
of the selected corrections are required. -/
theorem spectral {Y : GeneralInputs.Datum s → LevelGraph.Point → ℝ}
    {fb : GeneralInputs.Datum s → Fourier s.Q F.ε} (hY : Spectral b Y fb)
    (hc : ∀ (u : ℕ → GeneralInputs.Datum s) x, Tendsto u atTop (𝓝 x) → Primed (spectrum w z) x u) :
    Spectral b (graph w Y z) (fb + w.leading + w.tail + spectrum w z) := by
  have h₀ := hY.toPart
  have h₁ := w.leading_part
  have h₂ := w.tail_part
  have h₃ := w.correction_part hc
  refine ⟨((h₀.add h₁).add h₂).add h₃,?_⟩
  intro x t ht u hu X y hy
  rw [((h₀.add h₁).add h₂).ordinate_add h₃,(h₀.add h₁).ordinate_add h₂,
    h₀.ordinate_add h₁,← hY.original x t ht u hu X y hy,w.leading_value x ht hu X y hy,
    w.tail_value x ht hu X y hy]
  have he : LateSynthesis.row (z x) (clock s.T (rate x) t) =
      (fun k => spectrum w z x k u) := by
    rw [← hu]
    exact funext (LateSynthesis.row_eq (z x) u)
  rw [graph,decomposition]
  dsimp only
  rw [he]
  simp only [hu]
  rfl

open StripWave (terminal amplitude_le)
open WaveVarying (base)
open StripWaveTail (upper coeff)

/-- A common coefficient bound on the full extended time interval.
The exponent only needs to meet the residual threshold. -/
def cap (s : Params) (f V j : ℝ) :=
  (1+V) * (terminal s.L + base s.Q j s.L f (FirstScale.duration s.c₀ f s.L))

theorem mode_cap {j : ℝ} (hj : D + Λ s.α + 2 ≤ j) (x : GeneralInputs.Datum s) (t : Scale s.Q) :
    ‖extend (start b x) (w.z x) t‖ ≤ cap s f V j := by
  let T := FirstScale.duration s.c₀ f s.L
  let r := max (start b x) t.val
  have hr : r ≤ 0 := max_le (start_nonpos b x) t.property.2
  have hV : 0 ≤ 1+V := add_nonneg zero_le_one ((norm_nonneg _).trans (w.bound x))
  have h := (w.ready x j hj).2.2.2.2.2
  change ‖w.z x r‖ ≤ _
  unfold cap
  rcases le_total r (-T) with he|hl
  · have hh := (h.1 r ⟨le_max_left _ _,he⟩).2.1
    refine hh.trans (mul_le_mul_of_nonneg_left ?_ hV)
    exact le_add_of_nonneg_left (by unfold terminal; positivity)
  · have hh := (h.2 r ⟨hl,hr⟩).2.1
    refine hh.trans (mul_le_mul_of_nonneg_left ?_ hV)
    rw [WaveVarying.late_eq hl]
    exact add_le_add (amplitude_le w.large w.positive hr) le_rfl

theorem leading_bound {j : ℝ} (hj : D + Λ s.α + 2 ≤ j) (x : GeneralInputs.Datum s) (k : ℝ) :
    ‖w.leading x k‖ ≤ if k = 1 ∨ k = -1 then cap s f V j else 0 := by
  by_cases hk : k = 1 ∨ k = -1
  · rw [ite_eq_left hk]
    have hcap : 0 ≤ cap s f V j :=
      (norm_nonneg _).trans (w.mode_cap hj x ⟨0,neg_nonpos.mpr (sq_nonneg _),le_rfl⟩)
    refine (ContinuousMap.norm_le _ hcap).mpr fun t => ?_
    rcases hk with rfl|rfl
    · simp only [leading,EarlyModes.wave,EarlyModes.pair,EarlyModes.path,
        ContinuousMap.coe_mk,WaveVarying.modes,ite_eq_left,LinearIsometryEquiv.norm_map]
      exact w.mode_cap hj x t
    · simp only [leading,EarlyModes.wave,EarlyModes.pair,EarlyModes.path,
        ContinuousMap.coe_mk,WaveVarying.modes,
        ite_eq_right (show (-1:ℝ) ≠ 1 by norm_num),ite_eq_left,
        LinearIsometryEquiv.norm_map,GraphNegative.jet_norm]
      exact w.mode_cap hj x t
  · rw [ite_eq_right hk]
    have h : w.leading x k = 0 :=
      EarlyModes.off (EarlyModes.path s.Q (start_nonpos b) w.mode_continuous x) k
        (not_or.mp hk).1 (not_or.mp hk).2
    rw [h,norm_zero]

theorem tail_bound (x : GeneralInputs.Datum s) (k : ℝ) :
    ‖w.tail x k‖ ≤ terminal s.L ^ 2 * upper (f/16) (terminal s.L) (coeff w.tower) k :=
  EarlyWave.wave_bound _ w.frozen.tail.major w.large w.positive (start_nonpos b) x k

/-- The time supremum in both Fourier norms is paid before the integral
in k. The dominating function is independent of the datum. -/
theorem majorant {j : ℝ} (hj : D + Λ s.α + 2 ≤ j) :
    ∃ H : ℝ → ℝ, Integrable H mixed ∧ ∀ x k, ‖w.leading x k‖ + ‖w.tail x k‖ ≤ H k := by
  let A : ℝ → ℝ := fun k => if k = 1 ∨ k = -1 then cap s f V j else 0
  have hA : Integrable A mixed := by
    have h (a : ℝ) (ha : mixed {a} = 1) :
        Integrable (({a} : Set ℝ).indicator (fun _ => cap s f V j)) mixed := by
      apply IntegrableOn.integrable_indicator _ (measurableSet_singleton a)
      exact integrableOn_singleton (by simp) (by simp [ha])
    have h₁ := h 1 (by simpa using Mixed.mixed_singleton 1)
    have h₂ := h (-1) (by simpa using Mixed.mixed_singleton (-1))
    apply (h₁.add h₂).congr
    filter_upwards with k
    by_cases hp : k = 1
    · norm_num [hp,A]
    by_cases hn : k = -1
    · norm_num [hn,A]
    simp [hp,hn,A]
  refine ⟨_,hA.add (w.frozen.tail.major.major_integrable.const_mul (terminal s.L ^ 2)),?_⟩
  exact fun x k => add_le_add (w.leading_bound hj x k) (w.tail_bound x k)

end Waves

end Gsqg.GeneralWaves

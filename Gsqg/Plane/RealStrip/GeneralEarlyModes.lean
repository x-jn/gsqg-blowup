module

public import Gsqg.GeneralEarlyModes
public import Gsqg.Plane.RealStrip.GeneralWaves

@[expose] public section

/-!
# Primed convergence on the space of real strip data

The varying atoms and the frozen tail are evaluated on the common
zero-exterior datum. Their integrable majorant is unchanged. The two
other terms of the sum retain the full real input, including both paths
in the exterior field.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Gsqg.GraphFront

namespace Gsqg.Plane.RealStrip.GeneralWaves

open Weighted (Front)
open GeneralInputs (Params)
open Gsqg.Plane.RealStrip.GeneralClock (Clock rate)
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

theorem start_nonpos (b : Clock s lo hi f) (x : Datum s) : start b x ≤ 0 :=
  (b.join x).late.rescale.start_mem.2

theorem start_le (b : Clock s lo hi f) (x : Datum s) {r : ℝ}
    (hr : r ∈ Icc (b.joining x) s.T) : start b x ≤ clock s.T (rate x) r :=
  (b.join x).late.rescale.strict.monotoneOn
    (left_mem_Icc.mpr (b.join x).stop.le) hr hr.1

/-- Convergence of the coefficients along *any* convergent sequence of
admissible paths, without compactness of the entire input space. -/
theorem converges (b : Clock s lo hi f) {u : ℕ → Datum s} {x : Datum s}
    (hu : Tendsto u atTop (𝓝 x)) :
    WaveTrace.Converges (fun i => strip b (u i)) (strip b x) :=
  Gsqg.GeneralWaves.converges b.original
    (((continuous_base b.valid).tendsto x).comp hu)

/-- A single Fourier part, including the common left extension. -/
structure Part (b : Clock s lo hi f) (A : Datum s → Fourier s.Q e) : Prop where
  integrable : ∀ x, Integrable (A x) mixed
  extension : ∀ x, ∀ᵐ k ∂mixed, ∀ r t : Scale s.Q,
    r.val ≤ t.val → t.val = start b x → A x k r = A x k t
  limit : ∀ (u : ℕ → Datum s) x, Tendsto u atTop (𝓝 x) → Primed A x u

/-- Transfer every time supremum on the unchanged mixed measure. -/
theorem Part.pullback {A : GeneralInputs.Datum s → Fourier s.Q e}
    (h : Gsqg.GeneralWaves.Part b.original A) :
    Part b (fun x => A (x.base b.valid)) where
  integrable x := h.integrable (x.base b.valid)
  extension x := h.extension (x.base b.valid)
  limit u x hu := h.limit (fun i => (u i).base b.valid) (x.base b.valid)
    (((continuous_base b.valid).tendsto x).comp hu)

structure Spectral (b : Clock s lo hi f) (G : Datum s → LevelGraph.Point → ℝ)
    (A : Datum s → Fourier s.Q e) : Prop extends Part b A where
  original : ∀ x, ∀ r ∈ Icc (b.joining x) s.T,
    ∀ t : Scale s.Q, t.val = clock s.T (rate x) r →
    ∀ a, ∀ y ∈ LevelGraph.bands e, G x ((r,a),y) = ordinate (A x) t a y

section Sum
variable {A B : Datum s → Fourier s.Q e} {G : Datum s → LevelGraph.Point → ℝ}

theorem Part.add (h : Part b A) (g : Part b B) : Part b (A+B) where
  integrable x := (h.integrable x).add (g.integrable x)
  extension x := by
    filter_upwards [h.extension x,g.extension x] with k hk hk' r t hrt ht
    simp only [Pi.add_apply,add_apply,hk r t hrt ht,hk' r t hrt ht]
  limit u x hu := Primed.add h.integrable g.integrable (h.limit u x hu) (g.limit u x hu)

theorem Part.ordinate_add (h : Part b A) (g : Part b B) (x : Datum s)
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
    (hp : ∀ x, ∀ u : ℕ → Datum s, Tendsto u atTop (𝓝 x) → Primed A x u) :
    Spectral b G A := by
  refine ⟨⟨h.member,he,fun u x => hp x u⟩,?_⟩
  intro x r hr t ht a y hy
  refine h.graph x r hr t ?_ a y hy
  rw [ht]
  exact max_eq_left (start_le b x hr)

end Sum

namespace Waves

variable (w : Waves F he b U D V N)

theorem trace_limit {u : ℕ → Datum s} {x : Datum s} (hu : Tendsto u atTop (𝓝 x)) :
    WaveTrace.Converges (fun i => w.trace (u i)) (w.trace x) := by
  have h := converges b hu
  exact ⟨h.time,h.stretch,h.shear⟩

theorem mode_continuous (x : Datum s) :
    ContinuousOn (w.z x) (Icc (start b x) 0) := (w.mode x).continuous

def leading : Datum s → Fourier s.Q F.ε :=
  EarlyModes.wave s.Q (start_nonpos b) (z := w.z) w.mode_continuous

def tail : Datum s → Fourier s.Q F.ε :=
  EarlyWave.wave s.Q w.frozen.tail.major (start_nonpos b)

theorem leading_original (x : Datum s) :
    w.leading x = w.original.leading (x.base b.valid) := rfl

theorem tail_original (x : Datum s) :
    w.tail x = w.original.tail (x.base b.valid) := rfl

@[simp] theorem leading_base (x : Datum s) (hs : GeneralInputs.Valid s) :
    w.leading (ofSymmetric (x.base hs)) = w.leading x := rfl

@[simp] theorem tail_base (x : Datum s) (hs : GeneralInputs.Valid s) :
    w.tail (ofSymmetric (x.base hs)) = w.tail x := rfl

theorem leading_congr {x y : Datum s} (hM : x.val.1 = y.val.1)
    (hb : x.val.2.1 = y.val.2.1) : w.leading x = w.leading y :=
  congrArg w.original.leading (x.base_congr b.valid hM hb)

theorem tail_congr {x y : Datum s} (hM : x.val.1 = y.val.1)
    (hb : x.val.2.1 = y.val.2.1) : w.tail x = w.tail y :=
  congrArg w.original.tail (x.base_congr b.valid hM hb)

theorem leading_part : Part b w.leading :=
  Part.pullback (b := b) w.original.leading_part

theorem tail_part : Part b w.tail :=
  Part.pullback (b := b) w.original.tail_part

theorem leading_value (x : Datum s) {r : ℝ} (hr : r ∈ Icc (b.joining x) s.T)
    {t : Scale s.Q} (ht : t.val = clock s.T (rate x) r)
    (a y : ℝ) (hy : y ∈ LevelGraph.bands F.ε) :
    ordinate (w.leading x) t a y = (ell (w.z x) t a y).re :=
  w.original.leading_value (x.base b.valid) hr ht a y hy

theorem tail_value (x : Datum s) {r : ℝ} (hr : r ∈ Icc (b.joining x) s.T)
    {t : Scale s.Q} (ht : t.val = clock s.T (rate x) r)
    (a y : ℝ) (hy : y ∈ LevelGraph.bands F.ε) :
    ordinate (w.tail x) t a y = (zeta w.tower s.L t a y).re :=
  w.original.tail_value (x.base b.valid) hr ht a y hy

variable {ha : 0 < s.α} {hu : s.α < 1} {hf : CriticalBand.Thin s.α F}
  {R Z₀ C' A lo' B : ℝ} {n₆ n₇ : ℕ}
  {r : LateParameters.Prepared ha hu hf R s.l f Z₀ C' A lo' s.c₀ (Λ s.α) B n₆ n₇}
  {z : Correction r w}

/-- Constant extension of the selected mixed correction. -/
theorem correction_part (hc : ∀ (u : ℕ → Datum s) x,
    Tendsto u atTop (𝓝 x) → Primed (spectrum w z) x u) : Part b (spectrum w z) :=
  ⟨fun x => RealStrip.LateSynthesis.integrable (z x),fun x => RealStrip.LateSynthesis.extension (z x),hc⟩

/-- Assemble the actual graph, with no further identification premise on
the two waves or the correction. Only the slow spectrum and convergence
of the selected corrections are required. -/
theorem spectral {Y : Datum s → LevelGraph.Point → ℝ}
    {fb : Datum s → Fourier s.Q F.ε} (hY : Spectral b Y fb)
    (hc : ∀ (u : ℕ → Datum s) x, Tendsto u atTop (𝓝 x) → Primed (spectrum w z) x u) :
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
  have he : RealStrip.LateSynthesis.row (z x) (clock s.T (rate x) t) =
      (fun k => spectrum w z x k u) := by
    rw [← hu]
    exact funext (RealStrip.LateSynthesis.row_eq (z x) u)
  rw [graph,decomposition]
  dsimp only
  rw [he]
  simp only [hu]
  rfl

open StripWave (terminal)
open WaveVarying (base)
open StripWaveTail (upper coeff)

/-- A common coefficient bound on the full extended time interval.
The exponent only needs to meet the residual threshold. -/
def cap (s : Params) (f V j : ℝ) :=
  (1+V) * (terminal s.L + base s.Q j s.L f (FirstScale.duration s.c₀ f s.L))

theorem mode_cap {j : ℝ} (hj : D + Λ s.α + 2 ≤ j) (x : Datum s) (t : Scale s.Q) :
    ‖extend (start b x) (w.z x) t‖ ≤ cap s f V j :=
  w.original.mode_cap hj (x.base b.valid) t

theorem leading_bound {j : ℝ} (hj : D + Λ s.α + 2 ≤ j) (x : Datum s) (k : ℝ) :
    ‖w.leading x k‖ ≤ if k = 1 ∨ k = -1 then cap s f V j else 0 :=
  w.original.leading_bound hj (x.base b.valid) k

theorem tail_bound (x : Datum s) (k : ℝ) :
    ‖w.tail x k‖ ≤ terminal s.L ^ 2 * upper (f/16) (terminal s.L) (coeff w.tower) k :=
  w.original.tail_bound (x.base b.valid) k

/-- The time supremum in both Fourier norms is paid before the integral
in k. The dominating function is independent of the datum. -/
theorem majorant {j : ℝ} (hj : D + Λ s.α + 2 ≤ j) :
    ∃ H : ℝ → ℝ, Integrable H mixed ∧ ∀ x k, ‖w.leading x k‖ + ‖w.tail x k‖ ≤ H k := by
  obtain ⟨H,hH,h⟩ := w.original.majorant hj
  exact ⟨H,hH,fun x => h (x.base b.valid)⟩

end Waves

end Gsqg.Plane.RealStrip.GeneralWaves

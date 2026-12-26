module

public import Gsqg.Plane.RealStrip.GeneralEarlyModes
public import Gsqg.Plane.RealStrip.Graph

@[expose] public section

/-!
# The late graph and the zero-exterior graph

The embedding of symmetric corrections preserves an equivalence class
of paths. We first pass through the mixed Fourier integral, where changes
of representatives disappear. Oddness is used only for this comparison
solution. In the graph difference, both common waves cancel exactly.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.LateCenter

open Set MeasureTheory
open Weighted (Front)
open Mixed (mixed)
open StarProduct (synth)
open LevelGraph (bands)
open GeneralInputs (Params)
open RealStrip.GeneralClock (Clock rate)
open RealStrip.GeneralWaves (Waves decomposition start)
open TimeChange (clock)
open GraphIncrement (profile)
open scoped GraphFront

set_option maxRecDepth 16000
set_option maxHeartbeats 800000

variable {F : Front} {p : LateSpace.Params}

/-- The same mixed spectrum, including all the integer atoms. -/
theorem synth_embed (u : LateSpace.Space F p) (r x : ℝ) :
    synth mixed (LateSynthesis.row (Correction.embed u) r) x =
      synth mixed (Gsqg.LateSynthesis.row u r) x := by
  unfold synth
  apply integral_congr_ae
  filter_upwards [Correction.rep_embed u] with k hk
  rw [LateSynthesis.row, Gsqg.LateSynthesis.row, Correction.raw, LateSpace.raw, hk]

theorem correction_odd (u : LateSpace.Space F p) (r x : ℝ) {y : ℝ} (hy : y ∈ bands F.ε) :
    profile (synth mixed (LateSynthesis.row (Correction.embed u) r) (-x)) (-y) =
      -profile (synth mixed (LateSynthesis.row (Correction.embed u) r) x) y := by
  rw [synth_embed, synth_embed]
  exact Gsqg.LateSynthesis.odd_graph u r x ((LevelVelocity.domain_eq _).ge hy)

/-- Uniform in rescaled time, including the constant left extension. -/
theorem correction_difference (u v : Correction.Space F p) (r x : ℝ) {y : ℝ}
    (hy : y ∈ bands F.ε) :
    dist (profile (synth mixed (LateSynthesis.row u r) x) y).re
      (profile (synth mixed (LateSynthesis.row v r) x) y).re ≤ LateSpace.bot p * ‖u-v‖ :=
  LateSynthesis.ordinate_le u v (p.clamp r) x hy

variable {s : Params} {lo hi f U D V N : ℝ} {he : F.ε ≤ 1/10} {b : Clock s lo hi f}
  (w : Waves F he b U D V N) (i : Datum s)

theorem decomposition_odd (u : LateSpace.Space F p) {t : ℝ}
    (ht : t ∈ Icc (b.joining i) s.T) (x : ℝ) {y : ℝ} (hy : y ∈ bands F.ε) :
    decomposition w i 0 (Correction.embed u) t (-x) (-y) =
      -decomposition w i 0 (Correction.embed u) t x y := by
  have hc : TimeChange.Change (b.joining i) s.T (rate i) := (b.join i).late.rescale
  have hr : clock s.T (rate i) t ∈ TimeChange.span (b.joining i) s.T (rate i) := by
    rw [← hc.onto]
    exact mem_image_of_mem _ ht
  obtain ⟨_,_,_,_,_,hz⟩ := w.mode i
  have h₁ := (hz.symmetry _ hr x y ((LevelVelocity.both_eq F).ge hy)).2
  have h₂ := (w.frozen.tail.parity _ hr.2 x y).2
  simp only [decomposition,Pi.zero_apply,zero_add,h₁,h₂,correction_odd u _ x hy,Complex.neg_re]
  ring

theorem decomposition_difference (Y : Triple → ℝ) (u v : Correction.Space F p)
    (t x : ℝ) {y δ : ℝ} (hy : y ∈ bands F.ε) (hY : |Y ((t,x),y)| ≤ δ) :
    dist (decomposition w i Y u t x y) (decomposition w i 0 v t x y) ≤
      δ + LateSpace.bot p * ‖u-v‖ := by
  unfold decomposition
  refine (dist_add_add_le _ _ _ _).trans (add_le_add ?_ (correction_difference u v _ x hy))
  rw [dist_add_right,dist_add_right,Pi.zero_apply,dist_zero_right,Real.norm_eq_abs]
  exact hY

/-- The zero-exterior graph can be written using the original physical
clock, tower and varying mode before any estimates are taken. -/
theorem decomposition_base (u : Correction.Space F p) (t x y : ℝ) :
    decomposition w (ofSymmetric (i.base b.valid)) 0 u t x y =
      decomposition w i 0 u t x y := rfl

end Gsqg.Plane.RealStrip.LateCenter

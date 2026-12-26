module

public import Gsqg.Plane.Seed.WaveBounds
public import Gsqg.Plane.Seed.WaveDefs

/-!
# The isolated first strip

The scalar evolves by the full planar velocity. The finite-cutoff
matrix can be chosen as late as the tolerance in the subsequent
weighted comparison requires. All its estimates are uniform in the
cutoff length.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology NNReal Gsqg.GraphFront

namespace Gsqg.Plane.Seed

open FirstStretch (full time freq)
open LevelVelocity (Kd slice)
open GevreyBump (ρ)
open FirstMatrix (Graph sheet scalar)
open MovingFrame (Mat traceless)

set_option maxRecDepth 8192

namespace WaveFlow

variable {P : Weighted.Front} {v : WaveResolvent.Space P 0}
  {Z : LevelGraph.Point → ℝ} {α C L f t d : ℝ}

theorem layer (hG : Graph P v L f Z) (hL : 0 < L) (ht : t ∈ full L) :
    Layer 2 (scalar P f Z t) := by
  refine ⟨(LevelVelocity.slice_smooth (hG.smooth hL) ht).continuous,
    fun z => (hG.profile hL ht z).1,
    fun z hz => (hG.profile hL ht z).2.2 (by linarith),?_⟩
  intro z
  exact hG.levels.W_even (lam := fun _ => f) (FirstMatrix.unique hL) ht z.1 z.2 (hG.odd t ht)

/-- The limiting equation applies pointwise to the full scalar. -/
theorem equation (ha : 0 < α) (hu : α < 1) (hker : KernelControl α C)
    (hL : 0 < L) (hf : 0 < f) (hG : Graph P v L f Z)
    (hT : Tends P α L f Z) (t : ℝ) (ht : t ∈ full L) (z : Point) :
    LevelVelocity.transport (full L) (sheet P f Z) 0 0
      (Local.K α (scalar P f Z t) z) t z.1 z.2 = 0 :=
  transport_limit ha hu hf.ne' hG.levels (FirstMatrix.unique hL) isClosed_Icc
    (hG.smooth hL) ht (hT t ht) (velocity_limit hker (layer hG hL ht) z)

/-- The reference scalar obeys the unforced equation with the actual
planar velocity at every point and both time endpoints. -/
theorem unforced (ha : 0 < α) (hu : α < 1) (hker : KernelControl α C)
    (hL : 0 < L) (hf : 0 < f) (hG : Graph P v L f Z)
    (hT : Tends P α L f Z) (t : ℝ) (ht : t ∈ full L) (z : Point) :
    let W := scalar P f Z
    HasDerivWithinAt (fun s => W s z)
      (-(fderiv ℝ (W t) z (Local.K α (W t) z))) (full L) t :=
  FirstTransport.slice_derivative (hG.smooth hL) (FirstMatrix.unique hL) ht z _
    (equation ha hu hker hL hf hG hT t ht z)

/-- Recover the finite-cutoff hypothesis used to estimate the time
derivative of the matrix. Its small error is the omitted tail of the
velocity integral. -/
theorem finite_transport (ha : 0 < α) (hu : α < 1) (hker : KernelControl α C)
    (hL : 0 < L) (hf : 0 < f) (hG : Graph P v L f Z)
    (hT : Tends P α L f Z) :
    ∀ᶠ d : ℝ in atTop, FirstMatrix.transport L α d (scalar P f Z) := by
  filter_upwards [hker.truncate (2*freq L) (by unfold freq; positivity)] with d hd
  intro t ht z _
  let U := Kd ρ α d (scalar P f Z t) z
  let V := Local.K α (scalar P f Z t) z
  refine ⟨V-U,?_,?_⟩
  · rw [norm_sub_rev]
    exact hd (layer hG hL ht) z
  · have he : Kd ρ α d (scalar P f Z t) z + (V-U) = V := by
      change U + (V-U) = V
      abel
    rw [he]
    have h := equation ha hu hker hL hf hG hT t ht z
    rw [LevelVelocity.transport, mul_zero, zero_mul, zero_mul, zero_add, zero_add] at h
    exact h

theorem graph_motion {A D hi : ℝ} {B : ℝ≥0}
    (ha : 0 < α) (hu : α < 1) (hker : KernelControl α C)
    (hL : 1 ≤ L) (hf : 0 < f) (hhi : f ≤ hi)
    (hG : Graph P v L f Z) (ht : Tends P α L f Z)
    (hzero : ContDiff ℝ ∞ (scalar P f Z 0)) (hn : ‖v‖ = 1)
    (hR : (2+4*hi)*freq L ≤ 1/32) (hB : ∀ y, ‖Weighted.p P y‖ ≤ B)
    (hctrl : ∀ d : ℝ, 0 < d → StripMatrixLate.Control P α d D)
    (hvert : D*(2*(B:ℝ)*(4*freq L)) ≤ (128 * time L)⁻¹)
    (hA : 2*(4*(B : ℝ)) ≤ A) : Motion α A L (scalar P f Z) := by
  have hl := zero_lt_one.trans_le hL
  refine motion (FirstMatrix.unique hl) (hG.smooth hl) hzero hker
    (fun _ h => layer hG hl h) (fun _ h z => (hG.profile hl h z).2.1)
    (equation ha hu hker hl hf hG ht) ?_ ?_ hA
  · intro t ht z d hd
    have h := hctrl d hd (LevelVelocity.slice_smooth (hG.smooth hl) ht).continuous
      (fun z => (hG.profile hl ht z).1)
      (fun z hz => (hG.profile hl ht z).2.2 (by linarith))
      (fun z => (hG.bounds hn hL hf hhi ht hR hB z).1) z
    exact h.2.trans hvert
  · intro t ht z
    obtain ⟨hx,hy⟩ := (hG.bounds hn hL hf hhi ht hR hB z).2
    exact ⟨hx.trans (mul_le_of_le_one_right (by positivity) (hR.trans (by norm_num))),hy⟩

/-- In the absence of vertical copies the periodic correction is zero. -/
theorem split (α L d : ℝ) (U : Path) :
    FirstMatrix.Split (fun t => fderiv ℝ (Kd ρ α d (U t)) 0) α L d 1 0 U := by
  intro t _
  simp [FirstMatrix.correction,StripVelocityMatrix.matrix]

theorem trace (hu : α < 1) (hG : Graph P v L f Z)
    (hL : 0 < L) (hd : 0 < d) (t : ℝ) (ht : t ∈ full L) :
    traceless (fderiv ℝ (Kd ρ α d (scalar P f Z t)) 0) :=
  (LevelVelocity.matrix GevreyBump.cutoff hu hd (hG.smooth hL).continuousOn
    (fun _ h x y => (hG.profile hL h (x,y)).1)
    (fun _ h x y => (hG.profile hL h (x,y)).2.1)).2 ⟨t,ht⟩

end WaveFlow

open StripMatrixLate (coefficient minEntry)

set_option maxHeartbeats 1400000 in
/-- One front and one interval of frequencies give uniform first
matrix bounds and velocity estimates. The scale is chosen first, the
finite cutoff can subsequently tend to infinity at that fixed scale. -/
theorem wave_uniform {α C : ℝ} (ha : 0 < α) (hu : α < 1)
    (hker : KernelControl α C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ P : Weighted.Front, P.ε ≤ 1/10 → P.ε ≤ ε →
      ∀ lo hi : ℝ, 0 < lo → lo ≤ hi →
      ∃ c A : ℝ, 0 < c ∧ c ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ {f u R G z} (g : WaveCone.Frozen P ha hu f u R G z) {Z : LevelGraph.Point → ℝ},
        f ∈ Icc lo hi → WeightedBlock.m P (Dispersion.input ha hu le_rfl f) < 0 →
        Graph P (WaveAssembly.seed g 0) L f Z → ContDiff ℝ ∞ (scalar P f Z 0) →
        Tends P α L f Z → WaveControl α c A L f (scalar P f Z) := by
  obtain ⟨ε,hε,hphys⟩ := StripVelocityMatrix.beta_physical
    GevreyBump.cutoff TruncatedDrift.gevrey_window GevreyBump.even ha hu
  refine ⟨ε,hε,?_⟩
  intro P he hP lo hi hlo hhi
  have hhi' := hlo.trans_le hhi
  obtain ⟨d₀,c₁,A₁,hd₀,hc₁,_,hbeta⟩ := hphys P hP lo hi hlo hhi
  obtain ⟨B,hB⟩ := StripVelocityMatrix.uniform_kernel GevreyBump.cutoff ha
  obtain ⟨D,hD,hvel⟩ := StripVelocityCore.measurable_velocity GevreyBump.cutoff ha hu
  obtain ⟨P₀,hP₀⟩ := LevelVelocity.front_bound P
  obtain ⟨K,_,hTime⟩ := FirstMatrix.differentiate ha hu
  let E := coefficient P B
  let β := StripVelocityCore.beta α P.ε (Weighted.p P)
  have hp := KernelProfile.Signed.front P he
  have hβ : 0 < β := StripVelocityCore.beta_pos ha hu hp
  let c := minEntry β c₁
  let A := max (max (4*β) (max (2*E+c₁/2) (A₁+c₁/2)))
    (max ((K+1)*FirstMatrix.cost D P₀ hi) (2*(4*(P₀:ℝ))))
  have hc : 0 < c := by unfold c minEntry; positivity
  have hA : c ≤ A := le_trans (min_le_left _ _)
    (le_trans (show β/4 ≤ 4*β by linarith) ((le_max_left _ _).trans (le_max_left _ _)))
  have hctrl : ∀ d : ℝ, 0 < d → StripMatrixLate.Control P α d D := fun _ hd _ _ hw hr hs hh =>
    hvel hd hp hw.aestronglyMeasurable hr hs hh
  refine ⟨c,A,hc,hA,?_⟩
  filter_upwards [FirstMatrix.small_eventually hβ hc₁ E hi,
    WaveFlow.vertical_eventually D P₀] with L hs hver
  intro f u R G z g Z hf hm hg hzero ht
  have hL := zero_lt_one.trans_le hs.large
  have hf' := hlo.trans_le hf.1
  have hn := StripVelocityMatrix.normalized_seed g
  let W := scalar P f Z
  refine ⟨WaveFlow.graph_motion ha hu hker hs.large hf' hf.2 hg ht
    hzero hn.1 hs.horizontal hP₀ hctrl hver ((le_max_right _ _).trans (le_max_right _ _)),?_⟩
  filter_upwards [eventually_ge_atTop d₀, FirstMatrix.shear_eventually ha hu he,
    WaveFlow.finite_transport ha hu hker hL hf' hg ht] with d hd hs' htrans
  have hdp : 0 < d := by linarith
  have hsplit := WaveFlow.split α L d W
  have hJ : ∀ z ∈ cell, ‖(0 : Point → Mat) z‖ ≤ (0:ℝ) := by simp
  have hE := FirstMatrix.entries ha hu he hβ hc₁ hg hn.1 hn.symm hf' hf.2
    (hd₀.trans hd) zero_lt_one hs (hB d hdp) hs'
    (hbeta f u R G z g hf.1 hm d f hd hf) hsplit hJ
    (by simp only [zero_mul,mul_zero]; unfold FirstMatrix.noise freq; positivity)
  have hbound := FirstMatrix.time_bound hg hn.1 hs.large hf' hf.2 hs.horizontal hP₀
    hD.le (hctrl d hdp) htrans
  have hT := hTime hL hdp zero_lt_one le_rfl (show ContinuousOn (0 : Point → Mat) cell from
    continuousOn_const) hJ
    (by simp) hg hsplit (by unfold FirstMatrix.cost; positivity) hbound
  have hT' : FirstMatrix.SmoothTime L A (fun t => fderiv ℝ (Kd ρ α d (W t)) 0) := by
    intro t ht
    obtain ⟨D,hD,hb⟩ := hT t ht
    exact ⟨D,hD,hb.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (by unfold freq; positivity))⟩
  refine ⟨WaveFlow.trace hu hg hL hdp,?_,hT',hT'.regular (hc.le.trans hA)⟩
  exact fun t ht => (hE t ht).weaken (FirstMatrix.wave_positive hL f t).le le_rfl
    (le_max_left _ _) le_rfl

/-- A single reference family supplies all motion and matrix bounds. -/
theorem wave {α C : ℝ} (ha : 0 < α) (hu : α < 1)
    (hker : KernelControl α C)
    (hgraph : ∀ {ε : ℝ}, 0 < ε → ReferenceGraph α ha hu ε) :
    HasWave α := by
  obtain ⟨ε,hε,h⟩ := wave_uniform ha hu hker
  obtain ⟨P,he,hP,lo,hi,hlo,hhi,hG⟩ := hgraph hε
  obtain ⟨c,A,hc,hA,hw⟩ := h P he hP lo hi hlo hhi
  refine ⟨c,A,lo,hi,hc,hA,hlo,hhi,?_⟩
  filter_upwards [hG,hw] with L hg hw
  obtain ⟨f,u,R,G,z,g,Z,hf,hm,hg,hzero,ht⟩ := hg
  exact ⟨f,hf,_,hw g hf hm hg hzero ht⟩

end Gsqg.Plane.Seed

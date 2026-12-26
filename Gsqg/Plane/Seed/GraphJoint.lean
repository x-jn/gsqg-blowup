module

public import Gsqg.Plane.Seed.GraphSheet
public import Gsqg.Plane.Seed.GraphRadial
public import Gsqg.FirstWaveInitial

/-!
# Joint regularity of the isolated first wave

The smooth series at each vertical order represents the same function
on the two bands by compatibility of the tower. Relative differentiation
and the level-set regularity theorem then give a smooth physical path
on the entire closed time cylinder.
-/

@[expose] public section
noncomputable section
open Set
open scoped ContDiff Gsqg.GraphFront

namespace Gsqg.Plane.Seed.Reference

open Weighted (both)
open WaveResolvent (Space Bounds)
open WaveBootstrap (shift)
open WaveRadius (Bound)
open WaveSummation (series)
open Multilinear (phase)
open FirstStretch (full time)
open StripWave (terminal amplitude)
open FirstWaveInitial (absolute charge_summable compatibility)

variable {F : Weighted.Front} {he : F.ε ≤ 1/10} {α l L μ C R : ℝ}
    {ha : 0 < α} {h1 : α < 1} {hl : 0 ≤ l} {M J : ℕ → ℝ}
    {e : Space F 0} {Z : LevelGraph.Point → ℝ}

theorem unique (hL : 0 < L) : UniqueDiffOn ℝ (full L) :=
  uniqueDiffOn_Icc (show 0 < time L by unfold time; positivity)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 8192 in
theorem joint
    (V : WaveHigh.Series F he ha h1 l μ hl e)
    (hb : Bounds F ha h1 l μ C M)
    (hJ : ∀ m, Bound (shift (V.A m)) (shift (V.B m)) μ R (J m))
    (hL : 0 < L) (hp : 0 < l) (hR : 2*terminal L ≤ R)
    (hZ : ∀ t ∈ full L, ∀ x : ℝ, ∀ y : VerticalJet.domain F.ε,
      Z ((t,x),y) = (WavePhysical.wave (V.Z 0) (amplitude L l (t-time L)) x y).re) :
    ContDiffOn ℝ ∞ Z (LevelGraph.shape (full L) (LevelGraph.bands F.ε)) := by
  rw [contDiffOn_infty,LevelGraph.shape,← LevelVelocity.both_eq F]
  intro n
  have ht : 0 < terminal L := by unfold terminal; positivity
  have hhigh := absolute hl (by linarith : 0 ≤ R) (V.support hb n) (hJ n)
  let A := fun z : Point => ∑' k : ℤ, phase (k*z.2) •
    series (V.Z n) (amplitude L l (z.1-time L)) k
  have hA : ContDiffOn ℝ n A (full L ×ˢ univ) :=
    Series.joint_smooth hL hp hR (V.support hb n) hhigh n
  refine (smooth_sheet (GraphFront.both_local F) (GraphFront.unique_diff F)
    ((unique hL).prod uniqueDiffOn_univ) (show 0+n ≤ n+1 by omega) hA).congr ?_
  rintro ⟨⟨t,x⟩,y⟩ hz
  have hy : y ∈ VerticalJet.domain F.ε := (WavePhysical.faces (F := F)).le hz.2
  let r := amplitude L l (t-time L)
  have hr : 0 ≤ r := (StripWave.amplitude_pos hL l _).le
  have hr' : 2*r ≤ R := (mul_le_mul_of_nonneg_left
    (StripWave.amplitude_le hL hp (sub_nonpos.mpr hz.1.1.2)) zero_le_two).trans hR
  have hc := charge_summable hl hr hr' (V.support hb n) hhigh 0
  have hs : Summable (fun k : ℤ => phase (k*x) • series (V.Z n) r k) :=
    Summable.of_norm_bounded hc (fun k => by
      rw [FirstWaveInitial.charge,pow_zero,one_mul,norm_smul,Multilinear.norm_phase,one_mul])
  have hlow := compatibility V hb n hhigh hr (by linarith : r ≤ R)
  rw [hZ t hz.1.1 x ⟨y,hy⟩]
  change _ = SlowProfile.get (both F) (n+1) 0 y (A (t,x))
  rw [SlowProfile.get_mem hz.2,VerticalJet.component_eq _ _ (Nat.zero_le _)]
  change _ = (VerticalJet.coordCLM (both F) (n+1) 0 ⟨y,hz.2⟩ (A (t,x))).re
  dsimp only [A]
  rw [(VerticalJet.coordCLM (both F) (n+1) 0 ⟨y,hz.2⟩).map_tsum hs]
  apply congrArg Complex.re
  unfold WavePhysical.wave WavePhysical.synth
  apply tsum_congr
  intro k
  rw [map_smul,smul_eq_mul,← hlow k]
  rfl

theorem smooth_scalar (hL : 0 < L)
    (hG : LevelGraph.Admissible F.ε (full L) (Weighted.p F) Z)
    (hz : ContDiffOn ℝ ∞ Z (LevelGraph.shape (full L) (LevelGraph.bands F.ε))) :
    ContDiffOn ℝ ∞ (Function.uncurry (LevelVelocity.slice
      (LevelGraph.W (Weighted.p F) (fun _ => l) Z))) (full L ×ˢ univ) := by
  rw [contDiffOn_infty]
  intro n
  have hw := hG.W_smooth (lam := fun _ => l) (unique hL) n contDiffOn_const
    (LevelVelocity.smooth_p F) (hz.of_le (by simp))
  exact (hw.of_le (by simp : (n : ℕ∞ω) ≤ n+1)).comp
    ((contDiffOn_fst.prodMk contDiffOn_snd.fst).prodMk contDiffOn_snd.snd)
    (fun _ h => ⟨⟨h.1,trivial⟩,trivial⟩)

end Gsqg.Plane.Seed.Reference

module

public import Gsqg.StripMatrixLate
public import Gsqg.Plane.RealStrip.StripVelocityMatrix
public import Gsqg.Plane.RealStrip.ComparisonGeneral

@[expose] public section

/-!
# Late matrix estimates with room to move the sample

We apply the numerical estimate with all three coefficients doubled.
On dividing by two, the wave coefficients retain their original values
and half the additive error remains available for the sampling path.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.StripMatrixLate

open Set MeasureTheory Filter Real
open StripTimes TimeChange MovingFrame
open LevelVelocity (slice)
open LevelGraph (bands)
open WaveResolvent (Space)
open Gsqg.StripVelocityMatrix (matrix Envelope kernel background)
open Gsqg.StripMatrixLate (Small amplitude slope remainder errors cost Control time
  small_field transport_size Right wave_bound displacement increment gradient
  Clock minEntry maxEntry coefficient path joined_eq)
open Gsqg.ComparisonResidual (joined)
open Gsqg.ComparisonGeneral (scalar)
open TruncatedDrift (Ud)
open GevreyBump (ρ)
open scoped ContDiff NNReal Topology GraphFront

set_option maxRecDepth 8192

section Scale
variable {x ε r β c K hi : ℝ}

theorem errors_half (h : Small x ε (2*β) (2*c) (2*K) hi) (hk : 0 ≤ K) (hhi : 0 ≤ hi)
    (hr : r ∈ Icc 0 (x^78)) :
    let η := amplitude x ε r
    let R := slope x ε r hi
    let δ := remainder x ε r
    η ∈ Icc 0 (4*x^78) ∧ η ≤ 1/32 ∧ R ∈ Icc 0 ((2+4*hi)*x^78) ∧ R ≤ 1/32 ∧
      K*(η+η^2) ≤ β/4 ∧ K*(η+η^2) ≤ 6*K*r + x^400/2 ∧
      K*(δ+η^2) ≤ c/2*r + x^400/2 := by
  intro η R δ
  obtain ⟨hη,hη',hR,hR',h₁,h₂,h₃⟩ := errors h (by positivity) hhi hr
  exact ⟨hη,hη',hR,hR',by linarith only [h₁],by linarith only [h₂],by linarith only [h₃]⟩

end Scale

variable {P : Weighted.Front} {v : Space P 0} {T : ℝ} {M : ℝ → Mat} {F : Frame T M}
  {a α d l f S lo hi Q β c K D : ℝ} {Z : LevelGraph.Point → ℝ} {ν : ℝ → ℝ}
  {V : Velocity} {B : ℝ≥0}

theorem scalar_flat (hw : ComparisonGeneral.Scalar P F a α d f Q ν Z V)
    (ha : a < T) {t : ℝ} (ht : t ∈ Icc a T) (z : Point)
    (hz : |z.2| ≤ 17/20 ∨ 23/20 ≤ |z.2|) :
    time a (scalar P F f Z) t z T = 0 := by
  obtain ⟨k,hk⟩ : ∃ k, EqOn (fun u ↦ slice (scalar P F f Z) u z) (fun _ ↦ k) (Icc a T) := by
    rcases hz with h|h
    · exact ⟨1,fun u hu ↦ hw.profile.plateau u hu z (by linarith)⟩
    · exact ⟨0,fun u hu ↦ hw.profile.support u hu z (by linarith)⟩
  exact (derivWithin_congr hk (hk ht)).trans
    ((hasDerivAt_const t k).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc ha t ht))

set_option maxHeartbeats 700000 in
theorem time_estimate {t : ℝ} (hn : ‖v‖ = 1)
    (hb : Right P v l f S a T ν (freq f T F.g) Z)
    (hZ : ContDiffOn ℝ 1 Z (LevelGraph.shape (Icc a T) (bands P.ε)))
    (hw : ComparisonGeneral.Scalar P F a α d f Q ν Z V)
    (hV : small_field a T l V)
    (ha : a < T) (ht : t ∈ Icc a T) (hs : clock T ν t ∈ Icc (-S) 0)
    (hclock : Clock a T S lo hi ν (freq f T F.g) (longitudinal F) (transverse F))
    (hsmall : Small (nextScale l)⁻¹ (epsilon l) β c K hi) (hK : 0 ≤ K)
    (hB : ∀ y, ‖Weighted.p P y‖ ≤ B) (hD : 0 ≤ D) (hd : Control P α d D)
    (hlo : 0 < lo) (hf : f ∈ Icc lo hi)
    (hl : ContDiffOn ℝ 1 (freq f T F.g) (Icc a T)) (z : Point) :
    |time a (scalar P F f Z) t z T * (ν t)⁻¹| ≤
      cost D B hi * (nextScale l)⁻¹^78 * (1+|z.1|) := by
  have hhi := (hlo.trans_le hf.1).trans_le hf.2
  have hx := hsmall.pos
  by_cases hz : |z.2| ≤ 17/20 ∨ 23/20 ≤ |z.2|
  · rw [scalar_flat hw ha ht z hz,zero_mul,abs_zero]
    unfold cost
    positivity
  push Not at hz
  let r := Stretch.wave (nextScale l)⁻¹ f (clock T ν t)
  have hr := wave_bound hx (hlo.trans_le hf.1) hs.2
  obtain ⟨hη,_,hR,hR',_⟩ := errors hsmall hK hhi.le hr
  obtain ⟨hlam,hν,hχ,hshear⟩ := hclock.range t ht hs
  have hi' := uniqueDiffOn_Icc ha
  have hinc := increment hn ht hs
    ((abs_of_pos (hlo.trans_le hlam.1)).trans_le hlam.2) rfl rfl hZ hb
  have hg := gradient hw.admissible hi' hl ht hR.1 hR' hinc hB z.1 z.2
  have hgrad := hg.1.trans (mul_le_mul_of_nonneg_left hR.2 (by positivity : 0 ≤ 4*(B:ℝ)))
  have hpb (y : ℝ) : |Weighted.p P y| ≤ (B:ℝ) := by simpa [Real.norm_eq_abs] using hB y
  have hclose (z : Point) :
      |slice (scalar P F f Z) t z - StripVelocityCore.background (Weighted.p P) z| ≤
        2*(B:ℝ)*(4*(nextScale l)⁻¹^78) :=
    ComparisonLate.profile_bound (lam := freq f T F.g) hw.admissible ht hpb (by positivity) z
      (fun y hy ↦ (displacement hn hb ht hs rfl _ _ hy).1.trans hη.2)
  have hvel := hd (LevelVelocity.slice_smooth hw.smooth ht).continuous (hw.profile.range t ht)
    (hw.profile.support t ht) hclose z
  have hε := hsmall.noise.2.trans (pow_le_pow_of_le_one hx.le hsmall.unit
    (by norm_num : (78:ℕ) ≤ 400))
  exact transport_size (x := z.1) (y := z.2) hD B.coe_nonneg
    (pow_nonneg hx.le 78) (pow_le_one₀ hx.le hsmall.unit) hz.2.le hν hχ hshear
    hvel.1 hvel.2 ((hV t ht z ⟨hz.1.le,hz.2.le⟩).trans hε) hgrad hg.2 (hw.equation t ht z)

variable {A : ℝ}

/-- Entry bounds at the reference point. -/
def entriesOn (cA CA T S L f : ℝ) (ν : ℝ → ℝ) (U : ℝ → Mat) : Prop :=
  ∀ t ∈ Icc 0 T, clock T ν t ∈ Icc (-S) 0 →
    FirstScale.entryBounds cA CA (Stretch.wave L⁻¹ f (clock T ν t))
      ((L⁻¹)^400/2) (Stretch.entries (U t)).b (Stretch.entries (U t)).a (Stretch.entries (U t)).c

set_option maxHeartbeats 800000 in
theorem entries {B : ℝ → ℝ} (hα : 0 < α) (h1 : α < 1) (he : P.ε ≤ 1/10)
    (hn : ‖v‖ = 1) (hv : WavePhase.Symmetric P v)
    (hb : Right P v l f S a T ν (freq f T F.g) Z)
    (hw : ComparisonGeneral.Scalar P F a α d f Q ν Z V)
    (ha : a < T) (hd : 8 ≤ d)
    (hclock : Clock a T S lo hi ν (freq f T F.g) (longitudinal F) (transverse F))
    (hsmall : Small (nextScale l)⁻¹ (epsilon l) (2*β) (2*c) (2*coefficient P B) hi)
    (hB : Envelope (kernel ρ α d) B)
    (hbase : deriv (Ud ρ α P.ε d (Weighted.p P)) 0 ∈ Icc (β/2) (2*β))
    (hbeta : ∀ z ∈ Icc lo (2*hi), Gsqg.StripVelocityMatrix.beta ρ α d z P v ∈ Icc c A)
    (hlo : 0 < lo) (hf : f ∈ Icc lo hi)
    (hl : ContDiffOn ℝ 1 (freq f T F.g) (Icc a T)) (w : EarlyKernel.Domain a → ℝ) :
    entriesOn (minEntry β c) (maxEntry β c A (coefficient P B)) T S (nextScale l) f ν
      (path α d (joined w (scalar P F f Z))) := by
  intro t ht hs
  unfold path
  have hta := hclock.window t ht hs
  rw [joined_eq w _ hta]
  have ht' : t ∈ Icc a T := ⟨hta.le,ht.2⟩
  have hhi := (hlo.trans_le hf.1).trans_le hf.2
  have hr := wave_bound hsmall.pos (hlo.trans_le hf.1) hs.2
  have hk : 0 ≤ coefficient P B :=
    mul_nonneg (integral_nonneg hB.nonneg) (integral_nonneg (fun _ ↦ norm_nonneg _))
  obtain ⟨hη,hη',_,_,hclose,hdiag,herr⟩ := errors_half hsmall hk hhi.le hr
  have hdisp := displacement hn hb ht' hs rfl
  have hr₀ := hr.1
  have hx := hsmall.pos
  have hδ : 0 ≤ remainder (nextScale l)⁻¹ (epsilon l)
      (Stretch.wave (nextScale l)⁻¹ f (clock T ν t)) := by unfold remainder; positivity
  obtain ⟨h₁,h₂⟩ := StripVelocityMatrix.st_vel_error GevreyBump.cutoff GevreyBump.even
    hα h1 (by linarith : 0 < d) hn hv hB hw.admissible (uniqueDiffOn_Icc ha) ht' hl
    hη.1 hη' (fun x y hy ↦ (hdisp x y hy).1) hδ (fun x y hy ↦ (hdisp x y hy).2)
  let b := deriv (Ud ρ α P.ε d (Weighted.p P)) 0
  have hshear : (matrix ρ α d (background (Weighted.p P)) (0,1)).1 = b := by
    have hh := StripVelocityCore.background_matrix GevreyBump.cutoff hα h1
      (KernelProfile.Signed.front P he) TruncatedDrift.gevrey_window hd (0,1)
    exact (congrArg Prod.fst hh).trans (mul_one _)
  have hh := Gsqg.StripVelocityMatrix.entries
    (Gsqg.StripVelocityMatrix.background_column ρ α d (Weighted.p P)) hshear h₁ h₂
    (hbeta _ (hclock.range t ht' hs).1) hr.1
    (hclose.trans (by unfold b; linarith only [hbase.1])) hdiag herr
  apply hh.weaken hr.1 _ _ le_rfl
  · exact min_le_min (by unfold b; linarith only [hbase.1]) le_rfl
  · exact max_le_max (by unfold b; linarith only [hbase.2]) le_rfl

end Gsqg.Plane.RealStrip.StripMatrixLate

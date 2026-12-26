module

public import Gsqg.GeneralWindowsNorm
public import Gsqg.Plane.RealStrip.GeneralWindowsTraces

@[expose] public section

/-!
# The exact norms in (st:Zbd) and the unreduced rate in (st:Zs0)

The supremum of a value and the supremum of its horizontal
derivative can occur at different points. First reserve a factor of
two in both windows. The terminal comparison below retains the
polynomial loss explicitly at the original exponential rate.
-/

noncomputable section
open Set Filter
open scoped Topology Gsqg.GraphFront
namespace Gsqg.Plane.RealStrip.GeneralWindowsNorm

open Weighted (Front)
open StripTimes (q q_pos nextScale epsilon)
open StripWave (amplitude amplitude_pos amplitude_le amplitude_mono mu)
open ComparisonLateOn (Λ)
open FirstScale (duration)
open Gsqg.ComparisonSourceScale (Data)
open LevelComparison (errorWeight)
open Gsqg.ComparisonWindows (Cost small)
open LevelGraph (bands)
open WaveAssembly (seed)
open TimeChange (clock freq)
open LateContraction (ball)
open Gsqg.GeneralWindows (Trace Alignment Slow)
open Gsqg.Plane.RealStrip.GeneralWindows (sum)
export Gsqg.GeneralWindowsNorm (C₀ total total_le Reserve reserve exponent)

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

variable {α c₀ c C τ f l D U V N R Z₀ C' lo B M K G a T : ℝ}
  {F : Front} {ha : 0 < α} {hu : α < 1} {hf : CriticalBand.Thin α F}
  {he : F.ε ≤ 1/10} {n₆ n₇ m : ℕ}
  {ν lam : ℝ → ℝ} {Y : LevelGraph.Point → ℝ}

section Raw

variable (h : Data ha hu hf he l f c₀ c C τ U D V N R Z₀ C' lo B M n₆ n₇ m)
  {w : Trace α l c₀ f} {hp : 0 ≤ f}
  {g : WaveCone.Frozen F ha hu f (mu (nextScale l)) K G (WaveAssembly.pair F ha hu f)}
  {W : WaveHigh.Series F he ha hu f (mu (nextScale l)) hp (seed g 0)}
  {v : ℝ → GraphContinuity.Space F 1}

variable (hw : Alignment w a T ν lam) (hs : Slow F l a T lam Y)
  (htower : StripWaveAssembly.Frozen W N) (hm : EarlyModes.Positive g D w v)
  {z : RealStrip.Correction.Space F (Gsqg.GeneralWindows.params h w)} (hz : ‖z‖ ≤ ball (q l))

variable (hR : Reserve α c₀ U D N n₆ n₇ l)

include hw hs htower hm hz hR

theorem left (t : ℝ) (ht : t ∈ Icc a T)
    (hr : clock T ν t ∈ Icc (clock T ν a) (-duration c₀ f (nextScale l)))
    (x y : ℝ) (hy : y ∈ bands F.ε) :
    Cost (lam t) (epsilon l ^ 2 / 2) (fun u => sum W v z Y T ν ((t,u),y)) x := by
  have h' := GeneralWindows.left_cost h hw hs htower hm hz t ht hr x y hy
  have hL := h.prepared.ready.scale
  have hd := hR.left.2 f w.data.frequency _ (amplitude_pos hL _ _).le
    (amplitude_mono hL w.data.frequency hr.2) (amplitude_le hL w.data.frequency (hr.2.trans w.data.join.2))
  rw [Real.rpow_add_one (q_pos l).ne',mul_right_comm] at hd
  have hp := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans h'.pay
  have hq : 2 ≤ q l := (by norm_num : (2:ℝ) ≤ 4).trans h.terminal.large
  apply h'.mono
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  exact (mul_le_mul_of_nonneg_left hq hp).trans hd

theorem right (t : ℝ) (ht : t ∈ Icc a T)
    (hr : clock T ν t ∈ Icc (-duration c₀ f (nextScale l)) 0)
    (x y : ℝ) (hy : y ∈ bands F.ε) :
    let r := amplitude (nextScale l) f (clock T ν t)
    let E := fun u => sum W v z Y T ν ((t,u),y) - r * WavePhase.first F (seed g 0) u y
    Cost (lam t) ((small l * r + epsilon l ^ 2)/2) E x := by
  intro r E
  have hx := GeneralWindows.right_cost h hw hs htower hm hz t ht hr x y hy
  have hL := h.prepared.ready.scale
  exact hx.mono (hR.pay w.data.frequency (amplitude_pos hL _ _).le
    (amplitude_le hL w.data.frequency hr.2))

end Raw

section Family

open GeneralInputs (Params)
open Gsqg.Plane.RealStrip.GeneralClock (Clock rate)
open Gsqg.Plane.RealStrip.GeneralWaves (Waves strip Correction graph start)
open Gsqg.Plane.RealStrip.GeneralSlowPath (Family)
open Gsqg.Plane.RealStrip.GeneralWindowsTraces (Selected spectral)
open Gsqg.Plane.RealStrip.GeneralWindowsFamily (alignment)
open Gsqg.ComparisonProfiles (Rates Terminal)

variable {s : Params} {Z : ℝ} {hf : CriticalBand.Thin s.α F} {b : Clock s lo U f}
  {w : Waves F he b U D V N} {Y : Datum s → LevelGraph.Point → ℝ}

variable (A : Data b.valid.alpha b.valid.upper hf he s.l f s.c₀ s.c s.C s.τ U D V N R Z C'
    lo B s.CM n₆ n₇ m)
  (y : Family F m K b Y)
  (z : Correction A.prepared w)

include y in
/-- The sum of two independent suprema on each closed window,
with the actual coefficient of the leading wave. -/
theorem st_Zbd (hR : Reserve s.α s.c₀ U D N n₆ n₇ s.l) (hz : Selected A w z)
    (i : Datum s) (t : ℝ) (ht : t ∈ Icc (b.joining i) s.T) :
    let S := duration s.c₀ f s.L
    let u := clock s.T (rate i) t
    let r := amplitude s.L f u
    let stretch := freq f s.T i.frame.g t
    let Z₀ := fun x j => graph w Y z i ((t,x),j)
    (u ∈ Icc (start b i) (-S) → total F stretch Z₀ ≤ epsilon s.l ^ 2) ∧
    (u ∈ Icc (-S) 0 → total F stretch
      (fun x j => Z₀ x j - r * WavePhase.first F (seed w.g 0) x j) ≤
      (s.L ^ 75)⁻¹ * r + epsilon s.l ^ 2) := by
  intro S u r stretch Z₀
  have hs := (spectral y).on_interval b i
  exact ⟨fun hr => total_le (left A (alignment b i) hs w.frozen (w.mode i)
    (hz i).1 hR t ht hr), fun hr => total_le (right A (alignment b i) hs w.frozen
    (w.mode i) (hz i).1 hR t ht hr)⟩

def full (b : Clock s lo U f) (n₆ m : ℕ) :
    Rates s.c₁ s.C lo U where
  perturbation := s.c₀
  C₆ := n₆
  Dg := exponent s.α n₆ m
  constant := b.valid.hC
  positive := b.positive
  range := b.frequency.1.trans b.frequency.2
  decay := b.valid.hc₀
  small := b.valid.hc₀'

/-- The original c₀ is retained, with C₆ equal to the actual n₆ of
the selected correction. No loss in the exponential rate is needed. -/
theorem terminal (hz : Selected A w z) (i : Datum s) :
    Terminal F (full b n₆ m) m s.l (b.joining i) (graph w Y z i) (Y i) := by
  let j := strip b i
  obtain ⟨hball,source,hr,hrep⟩ := hz i
  have h := A.terminal
  have h₁ := ComparisonLeading.leading (l := s.l) (c₀ := s.c₀) (w.mode i) h.order
    h.control w.large n₆
  have h₂ := h.tail w.tower w.frozen.symmetry w.frozen.tail.major w.coeff_pos.le
    (Nat.cast_nonneg n₆) j.data.join.1
  have h₃ := ComparisonLift.correction (A.prepared.scale (w.trace i)) (l := s.l)
    rfl h.large h.next he h.order h.control hr hball hrep n₆
  have heq : errorWeight s.c₀ n₆ s.l =
      s.Q ^ (0:ℝ) * errorWeight s.c₀ n₆ s.l := by rw [Real.rpow_zero,one_mul]
  rw [heq] at h₂
  refine ComparisonTerminal.combine (D₁ := ComparisonLeading.exponent s.α n₆ m) (D₂ := 0)
    (D₃ := Gsqg.ComparisonLift.exponent s.α (Λ s.α) n₆ m n₆)
    he (by linarith [h.large]) le_rfl h₁ h₂ h₃ ?_
  intro x j _
  rfl

theorem st_Zs0 (hz : Selected A w z) (i : Datum s) :
    let G := fun p : Point => graph w Y z i ((b.joining i,p.1),p.2) -
      Y i ((b.joining i,p.1),p.2)
    ∀ a c : ℕ, a+c ≤ m → ∀ p ∈ interior (LevelComparison.domain F.ε),
      |Partials.mixed a c G p| ≤ s.Q ^ exponent s.α n₆ m * errorWeight s.c₀ n₆ s.l := by
  intro G
  have eq : G = LevelComparison.rescale (graph w Y z i) (b.joining i) 1 -
      LevelComparison.rescale (Y i) (b.joining i) 1 := by
    funext p
    simp only [G,Pi.sub_apply,LevelComparison.rescale,one_mul]
  rw [eq]
  exact (terminal (Y := Y) A z hz i).size

end Family

end Gsqg.Plane.RealStrip.GeneralWindowsNorm

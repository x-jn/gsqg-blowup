module

public import Gsqg.ComparisonWindows
public import Gsqg.Plane.RealStrip.LateTime

@[expose] public section

/-!
# Pointwise horizontal estimates for the real correction

The original time denominators control the value and the horizontal
derivative at the same point. The two wave contributions retain their
phase and their old bounds on both closed windows.
-/

noncomputable section
open Set
open scoped Gsqg.GraphFront
namespace Gsqg.Plane.RealStrip.ComparisonWindows

open Weighted (Front)
open SlowProfile (get)
open VerticalJet (domain)
open LevelGraph (bands)
open StripTimes (q nextScale epsilon)
open StripWave (mu amplitude)
open StripWaveTail (zeta)
open FirstScale (duration)
open Gsqg.EarlySpectral (Scale)
open WaveVarying (ell)
open WaveAssembly (seed)
open GraphContinuity (Space)
open Gsqg.ComparisonWindows (Cost Data Budget cap sumCost selected two_mode mode_bound tail)

set_option maxRecDepth 16000

variable {x y s l f lam K N : ℝ} {F : Front}

section Correction

open LateContraction (ball)
open LateSpace (Params)
open Gsqg.LateSynthesis (radiusOK)
variable {c₀ D : ℝ} {n₆ n₇ : ℕ} {p : Params}

theorem correction (hd : Data l c₀ f n₆ n₇ p)
    (h : Budget l c₀ K D N n₆ n₇) (hf : 0 < f)
    {w : Correction.Space F p} (hw : ‖w‖ ≤ ball (q l)) {r : ℝ}
    (hr : radiusOK p r) (hs : s ∈ Icc p.a 0) (x : ℝ)
    (hy : y ∈ bands F.ε) (hl : |lam| ≤ K) :
    Cost lam ((1+K)*cap l c₀ f n₆ n₇ (amplitude (nextScale l) f s))
      (fun u => LateTime.ordinate w s u y) x := by
  have he : (p.deriv 0).d s * ‖w‖ ≤ cap l c₀ f n₆ n₇ (amplitude (nextScale l) f s) :=
    (mul_le_mul_of_nonneg_left hw (p.w.denom_pos _ _).le).trans (hd.denom_bound h hf s)
  have hd' : DifferentiableAt ℝ (fun u => LateTime.ordinate w s u y) x := by
    simp_rw [LateTime.ordinate_eq]
    exact ((get (domain F.ε) 1 0 y).hasFDerivAt.comp_hasDerivAt x
      (LateSynthesis.horizontal_deriv w hr 0 s x)).differentiableAt
  exact Cost.unscaled hd' ((LateTime.ordinate_bound w hs x hy).trans he)
    ((LateTime.horizontal w hs x hr hy).trans he) hl

end Correction

section Assembly
variable {c₀ D α U V G : ℝ} {n₆ n₇ : ℕ}
  {ha : 0 < α} {h1 : α < 1}
  {g : WaveCone.Frozen F ha h1 f (mu (nextScale l)) K G (WaveAssembly.pair F ha h1 f)}
  {a : WaveTrace.Strip (duration c₀ f (nextScale l)) (q l) (2 * StripTimes.exponent α + 3) f}
  {z : ℝ → Space F 1}

variable {hp : 0 ≤ f} {he : F.ε ≤ 1/10}
    {W : WaveHigh.Series F he ha h1 f (mu (nextScale l)) hp (seed g 0)}
    {p : LateSpace.Params} {w : Correction.Space F p} {Y : ℝ → ℝ}

set_option maxHeartbeats 650000 in
theorem assembled (h : Budget l c₀ U D N n₆ n₇) (hd : Data l c₀ f n₆ n₇ p)
    (ha' : p.a = a.start) (hr : Gsqg.LateSynthesis.radiusOK p (f/16/2))
    (hw : ‖w‖ ≤ LateContraction.ball (q l))
    (hfrozen : StripWaveTail.Result (nextScale l) f N W)
    (hz : EarlyModes.Positive g D a z) (hs : s ∈ Icc a.start 0)
    (hY : Cost lam (2*epsilon l ^ 3) Y x) (hy : y ∈ bands F.ε) (hl : |lam| ≤ U)
    (late : Bool)
    (hI : late = false → s ≤ -duration c₀ f (nextScale l))
    (hJ : late = true → -duration c₀ f (nextScale l) ≤ s) :
    Cost lam (sumCost l c₀ f U D N n₆ n₇ (amplitude (nextScale l) f s))
      (fun u => Y u + (ell (selected l f z (seed g 1) late) s u y).re +
        (zeta W (nextScale l) s u y).re + LateTime.ordinate w s u y) x := by
  have hL := zero_lt_one.trans_le h.large
  have hf := a.data.frequency
  have hU := h.cost
  have hm := (two_mode (selected l f z (seed g 1) late) s x hy hl).mono
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mode_bound hz hs late hI hJ hL) zero_le_two) (by positivity))
  let t : Scale (q l) := ⟨s,(abs_le.mp a.data.duration).1.trans hs.1,hs.2⟩
  have ht := tail hfrozen hL hf t x hy hl
  have hs' : s ∈ Icc p.a 0 := ha'.symm ▸ hs
  exact ((hY.add hm).add ht).add (correction hd h hf hw hr hs' x hy hl)

end Assembly

end Gsqg.Plane.RealStrip.ComparisonWindows

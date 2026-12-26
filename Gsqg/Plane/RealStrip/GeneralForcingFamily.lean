module

public import Gsqg.GeneralForcingFamily
public import Gsqg.Plane.RealStrip.GeneralEarlyModes
public import Gsqg.Plane.RealStrip.GeneralSlowPath
public import Gsqg.Plane.RealStrip.GeneralExteriorIdentity.Basic

@[expose] public section

/-!
# The four forcing paths for the real strip

The frozen pair is the same pair chosen at zero exterior data. The
slow path and both exterior paths use the actual input. Their joint
limit is taken in the mixed frequency space with the common extension
to the left of the moving join.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Gsqg.GraphFront

namespace Gsqg.Plane.RealStrip.GeneralForcingFamily

open Weighted (Front)
open GeneralInputs (Params)
open Gsqg.Plane.RealStrip.GeneralClock (Clock)
open Gsqg.Plane.RealStrip.GeneralWaves (Waves Part start start_nonpos)
open Gsqg.EarlySpectral (Scale Fourier)
open Gsqg.LateSourceLimit (Background Converges AnalyticAt)
open Gsqg.Plane.RealStrip.GeneralExteriorIdentity (model path)
open Gsqg.Plane.RealStrip.GeneralSlowPath (Family)
open StripWave (amplitude terminal)

set_option maxRecDepth 16000
set_option maxHeartbeats 900000

variable {s : Params} {lo hi f U D V N K : ℝ} {F : Front} {he : F.ε ≤ 1/10}
  {b : Clock s lo hi f} {m : ℕ} {Y : Datum s → LevelGraph.Point → ℝ}

def firstPath (w : Waves F he b U D V N) (t : ℝ) :=
  amplitude s.L f t • (-WaveAssembly.seed w.g 1)

theorem firstPath_continuous (w : Waves F he b U D V N) : Continuous (firstPath w) :=
  Gsqg.GeneralForcingFamily.firstPath_continuous w.original

def first (w : Waves F he b U D V N) : Datum s → Fourier s.Q F.ε :=
  EarlyModes.wave _ (start_nonpos b) (z := fun _ => firstPath w)
    (fun _ => (firstPath_continuous w).continuousOn)

theorem first_part (w : Waves F he b U D V N) : Part b (first w) :=
  Part.pullback (b := b) (Gsqg.GeneralForcingFamily.first_part w.original)

public def shear (b : Clock s lo hi f) :
    C(Datum s × Scale s.Q,ℝ) :=
  ⟨_,b.coefficients.Bhat⟩

def bhat (b : Clock s lo hi f) (x : Datum s) :
    C(Scale s.Q,ℝ) := (shear b).curry x

theorem bhat_continuous (b : Clock s lo hi f) :
    Continuous (bhat b) := (shear b).curry.continuous

abbrev Paths (s : Params) :=
  Datum s → LateExteriorLimit.Path (Scale s.Q)

def family (w : Waves F he b U D V N) (y : Family F m K b Y)
    (V₀ V₁ : Paths s) (x : Datum s) : Background s.Q F where
  slow := (y.spectrum.represents.member x).toL1 (y.fb x)
  ell := (w.leading_part.integrable x).toL1 (w.leading x)
  tail := (w.tail_part.integrable x).toL1 (w.tail x)
  first := ((first_part w).integrable x).toL1 (first w x)
  bhat := bhat b x
  P := V₀ x
  R := V₁ x

def assigned (w : Waves F he b U D V N)
    (y : Family F m K b Y) (h : RealStrip.GeneralExterior.Fields s) :=
  family w y (path b (model h).smooth) (path b (model h))

theorem assigned_converges (w : Waves F he b U D V N)
    (y : Family F m K b Y) (h : RealStrip.GeneralExterior.Fields s)
    {r : ℕ → Datum s} {x : Datum s} (hx : Tendsto r atTop (𝓝 x)) :
    Converges (fun i => assigned w y h (r i)) (assigned w y h x) := by
  have hext := RealStrip.GeneralExteriorIdentity.convergence h b hx
  refine ⟨?_,?_,?_,?_,((bhat_continuous b).tendsto x).comp hx,hext.1,hext.2⟩
  · exact (Gsqg.EarlySpectral.primed_iff y.spectrum.represents.member).mp (y.spectrum.primed x r hx)
  · exact (Gsqg.EarlySpectral.primed_iff w.leading_part.integrable).mp (w.leading_part.limit r x hx)
  · exact (Gsqg.EarlySpectral.primed_iff w.tail_part.integrable).mp (w.tail_part.limit r x hx)
  · exact (Gsqg.EarlySpectral.primed_iff (first_part w).integrable).mp ((first_part w).limit r x hx)

section Comparison

variable (w : Waves F he b U D V N) (y : Family F m K b Y)
    (h : RealStrip.GeneralExterior.Fields s) (x : Datum s)

/-- At the same matrix and reference path, erasing both exterior fields
removes the continuous slow spectrum. The two travelling rows, frozen
row and transverse coefficient remain identical on the whole window. -/
theorem assigned_base :
    let H := assigned w y h x
    let H₀ := assigned w y h (ofSymmetric (x.base b.valid))
    H₀.slow = 0 ∧ H₀.ell = H.ell ∧ H₀.tail = H.tail ∧ H₀.first = H.first ∧
      H₀.bhat = H.bhat :=
  ⟨y.fb_base_toL1 x b.valid (y.spectrum.represents.member _), rfl, rfl, rfl, rfl⟩

theorem graph_base (z : Gsqg.LateSourceLimit.InputQ s.Q F) :
    let H := assigned w y h x
    let H₀ := assigned w y h (ofSymmetric (x.base b.valid))
    Gsqg.LateSourceLimit.graph H₀ z = H.ell + H.tail + z := by
  intro H H₀
  obtain ⟨hs,hℓ,ht,_,_⟩ := assigned_base w y h x
  rw [Gsqg.LateSourceLimit.graph, hs, zero_add, hℓ, ht]

end Comparison

private theorem pair_bound {Q A ρ : ℝ} (p : C(Scale Q,GraphContinuity.Space F 1))
    (h : ∀ t, ‖p t‖ ≤ A) :
    Gsqg.LateRadiusLimit.Analytic ρ (Real.exp ρ * (2 * max 0 A))
      ((EarlyModes.integrable p).toL1 (EarlyModes.pair p)) := by
  apply Gsqg.LateRadiusParts.relax (Gsqg.LateRadiusParts.leading p ρ) le_rfl
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((ContinuousMap.norm_le _ (le_max_left _ _)).mpr fun t => (h t).trans (le_max_right _ _))
    (by norm_num)) (Real.exp_pos _).le

private theorem atom (w : Waves F he b U D V N)
    (x : Datum s) (t : Scale s.Q) :
    ‖EvolutionContinuity.extend (start b x) (firstPath w) t‖ ≤ terminal s.L * V := by
  let r := max (start b x) t.val
  have hr : r ≤ 0 := max_le (start_nonpos b x) t.property.2
  change ‖amplitude s.L f r • (-WaveAssembly.seed w.g 1)‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (StripWave.amplitude_pos w.large _ _),norm_neg]
  exact mul_le_mul (StripWave.amplitude_le w.large w.positive hr) (w.bound x)
    (norm_nonneg _) ((StripWave.amplitude_pos w.large f r).le.trans
      (StripWave.amplitude_le w.large w.positive hr))

theorem analytic (w : Waves F he b U D V N) (y : Family F m K b Y) (V₀ V₁ : Paths s) :
    ∃ ρ > (0:ℝ), ρ ≤ f/16/2 ∧ ∃ C : ℝ, ∀ x, AnalyticAt ρ C (family w y V₀ V₁ x) := by
  let ρ := f/16/2
  have hf := w.positive
  have hρ : ρ ≤ f/16 := half_le_self (by positivity)
  let j := D + ComparisonLateOn.Λ s.α + 2
  let A := StripTimes.epsilon s.l ^ 3
  let B := Real.exp ρ * (2 * max 0 (Waves.cap s f V j))
  let H := terminal s.L ^ 2 * (N * s.L^2)
  let E := Real.exp ρ * (2 * max 0 (terminal s.L * V))
  refine ⟨ρ,by unfold ρ; positivity,le_rfl,max (max A B) (max H E),fun x => ?_⟩
  have hB := pair_bound (ρ := ρ)
    (EarlyModes.path s.Q (start_nonpos b) w.mode_continuous x)
    (w.mode_cap (j := j) le_rfl x)
  have hE := pair_bound (ρ := ρ)
    (EarlyModes.path s.Q (start_nonpos b) (z := fun _ => firstPath w)
      (fun _ => (firstPath_continuous w).continuousOn) x) (atom w x)
  have hH := Gsqg.LateRadiusParts.tail s.Q w.frozen.tail.major w.large hf hρ (start_nonpos b) x
  exact ⟨Gsqg.LateRadiusParts.relax (y.analytic hρ x (y.spectrum.represents.member x)) le_rfl
      ((le_max_left _ _).trans (le_max_left _ _)),
    Gsqg.LateRadiusParts.relax hB le_rfl ((le_max_right _ _).trans (le_max_left _ _)),
    Gsqg.LateRadiusParts.relax hH le_rfl ((le_max_left _ _).trans (le_max_right _ _)),
    Gsqg.LateRadiusParts.relax hE le_rfl ((le_max_right _ _).trans (le_max_right _ _))⟩

end Gsqg.Plane.RealStrip.GeneralForcingFamily

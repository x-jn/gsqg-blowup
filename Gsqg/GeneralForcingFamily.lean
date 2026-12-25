module

public import Gsqg.GeneralEarlyModes
public import Gsqg.GeneralSlowPath
public import Gsqg.GeneralExteriorIdentity
public import Gsqg.LateSourceLimit

@[expose] public section

/-!
# Fourier paths of the late forcing on the full space of admissible inputs

The two frozen atoms have the sign of the first coefficient of the
nonlinear tower. All four parts use the same constant extension to the
left of the moving join. Bounds on the atoms are explicit and do not
require compactness of the space of input data.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Gsqg.GraphFront

namespace Gsqg.GeneralForcingFamily

open Weighted (Front)
open GeneralInputs (Params)
open GeneralClock (Clock)
open GeneralWaves (Waves Part start start_nonpos)
open EarlySpectral (Scale Fourier)
open LateSourceLimit (Background Converges AnalyticAt)
open GeneralExteriorIdentity (model path path_continuous)
open GeneralSlowPath (Family)
open StripWave (amplitude terminal)

set_option maxRecDepth 16000
set_option maxHeartbeats 900000

variable {s : Params} {lo hi f U D V N K : ℝ} {F : Front} {he : F.ε ≤ 1/10}
  {b : Clock s lo hi f} {m : ℕ} {Y : GeneralInputs.Datum s → LevelGraph.Point → ℝ}

def firstPath (w : Waves F he b U D V N) (t : ℝ) :=
  amplitude s.L f t • (-WaveAssembly.seed w.g 1)

theorem firstPath_continuous (w : Waves F he b U D V N) : Continuous (firstPath w) := by
  unfold firstPath StripWave.amplitude
  exact (continuous_const.mul (continuous_const.mul continuous_id').rexp).smul continuous_const

def first (w : Waves F he b U D V N) : GeneralInputs.Datum s → Fourier s.Q F.ε :=
  EarlyModes.wave _ (start_nonpos b) (z := fun _ => firstPath w)
    (fun _ => (firstPath_continuous w).continuousOn)

theorem first_part (w : Waves F he b U D V N) : Part b (first w) := by
  have hz (x : GeneralInputs.Datum s) : ContinuousOn (firstPath w) (Icc (start b x) 0) :=
    (firstPath_continuous w).continuousOn
  let T := EarlyModes.path s.Q (start_nonpos b) (z := fun _ => firstPath w) hz
  have hc : Continuous T := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (firstPath_continuous w).comp
      ((b.coefficients.change.initial.comp continuous_fst).max continuous_snd.subtypeVal)
  refine ⟨fun x => EarlyModes.integrable (T x),
    EarlyModes.extension _ (start_nonpos b) (z := fun _ => firstPath w) hz,?_⟩
  intro u x hx
  apply EarlyModes.primed
  exact tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr
    (ContinuousMap.tendsto_iff_tendstoUniformly.mp ((hc.tendsto x).comp hx))

public def shear (b : Clock s lo hi f) :
    C(GeneralInputs.Datum s × Scale s.Q,ℝ) :=
  ⟨_,b.coefficients.Bhat⟩

def bhat (b : Clock s lo hi f) (x : GeneralInputs.Datum s) :
    C(Scale s.Q,ℝ) := (shear b).curry x

theorem bhat_continuous (b : Clock s lo hi f) :
    Continuous (bhat b) := (shear b).curry.continuous

abbrev Paths (s : Params) :=
  GeneralInputs.Datum s → LateExteriorLimit.Path (Scale s.Q)

def family (w : Waves F he b U D V N) (y : Family F m K b Y)
    (V₀ V₁ : Paths s) (x : GeneralInputs.Datum s) : Background s.Q F where
  slow := (y.spectrum.represents.member x).toL1 (y.fb x)
  ell := (w.leading_part.integrable x).toL1 (w.leading x)
  tail := (w.tail_part.integrable x).toL1 (w.tail x)
  first := ((first_part w).integrable x).toL1 (first w x)
  bhat := bhat b x
  P := V₀ x
  R := V₁ x

def assigned (w : Waves F he b U D V N)
    (y : Family F m K b Y) (h : GeneralExterior.Fields s) :=
  family w y (path b (model h).smooth) (path b (model h))

theorem assigned_converges (w : Waves F he b U D V N)
    (y : Family F m K b Y) (h : GeneralExterior.Fields s)
    {r : ℕ → GeneralInputs.Datum s} {x : GeneralInputs.Datum s} (hx : Tendsto r atTop (𝓝 x)) :
    Converges (fun i => assigned w y h (r i)) (assigned w y h x) := by
  have hext := GeneralExteriorIdentity.convergence h b hx
  refine ⟨?_,?_,?_,?_,((bhat_continuous b).tendsto x).comp hx,hext.1,hext.2⟩
  · exact (EarlySpectral.primed_iff y.spectrum.represents.member).mp (y.spectrum.primed x r hx)
  · exact (EarlySpectral.primed_iff w.leading_part.integrable).mp (w.leading_part.limit r x hx)
  · exact (EarlySpectral.primed_iff w.tail_part.integrable).mp (w.tail_part.limit r x hx)
  · exact (EarlySpectral.primed_iff (first_part w).integrable).mp ((first_part w).limit r x hx)

private theorem pair_bound {Q A ρ : ℝ} (p : C(Scale Q,GraphContinuity.Space F 1))
    (h : ∀ t, ‖p t‖ ≤ A) :
    LateRadiusLimit.Analytic ρ (Real.exp ρ * (2 * max 0 A))
      ((EarlyModes.integrable p).toL1 (EarlyModes.pair p)) := by
  apply LateRadiusParts.relax (LateRadiusParts.leading p ρ) le_rfl
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((ContinuousMap.norm_le _ (le_max_left _ _)).mpr fun t => (h t).trans (le_max_right _ _))
    (by norm_num)) (Real.exp_pos _).le

private theorem atom (w : Waves F he b U D V N)
    (x : GeneralInputs.Datum s) (t : Scale s.Q) :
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
  have hH := LateRadiusParts.tail s.Q w.frozen.tail.major w.large hf hρ (start_nonpos b) x
  exact ⟨LateRadiusParts.relax (y.analytic hρ x (y.spectrum.represents.member x)) le_rfl
      ((le_max_left _ _).trans (le_max_left _ _)),
    LateRadiusParts.relax hB le_rfl ((le_max_right _ _).trans (le_max_left _ _)),
    LateRadiusParts.relax hH le_rfl ((le_max_left _ _).trans (le_max_right _ _)),
    LateRadiusParts.relax hE le_rfl ((le_max_right _ _).trans (le_max_right _ _))⟩

end Gsqg.GeneralForcingFamily

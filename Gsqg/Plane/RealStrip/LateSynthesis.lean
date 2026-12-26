module

public import Gsqg.LateSynthesis
public import Gsqg.Plane.RealStrip.Correction

@[expose] public section

/-!
# Fourier reconstruction of real corrections

The same unweighted distance and moving analytic radius are available
on the real space. The reality argument only pairs opposite frequencies.
-/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Gsqg.GraphFront ENNReal ComplexConjugate

namespace Gsqg.Plane.RealStrip.LateSynthesis
open Weighted (Front both)
open Mixed (mixed)
open LateSpace (Params)
open Correction (Space raw rep)
export Gsqg.LateSynthesis (reindex reindex_cont reindex_norm reindex_sub distance_eq joint_one
  neg_invariant radiusOK bound moment physical_radius)
open EarlySpectral (Fourier Scale J)
open SlowProjection (front)
open GraphIncrement (profile RealGraph)
open Multilinear (phase)
open StarProduct (synth)
open AnalyticGraph (mass IsGraph)
open SlowSynthesis (factor factor_deriv factor_norm)

set_option maxRecDepth 4000
set_option maxHeartbeats 300000

variable {F : Front} {p : Params}

/-- Extended unweighted transform in the convention of §5.11 Step 4. -/
def U (z : Space F p) : Fourier p.Q F.ε := fun k => reindex F (rep z k)

theorem integrable (z : Space F p) : Integrable (U z) mixed := by
  refine (Correction.rep_integrable z).mono
    ((reindex_cont F).comp_aestronglyMeasurable (Correction.rep_meas z))
    (Eventually.of_forall fun k => (reindex_norm F (rep z k)).le)

theorem extension (z : Space F p) : ∀ᵐ k ∂mixed,
    ∀ r t : Scale p.Q, r.val ≤ t.val → t.val = p.a → U z k r = U z k t := by
  filter_upwards with k
  intro r t h ht
  have he : p.join r = t := by
    apply Subtype.ext
    change max p.a r.val = t.val
    rw [← ht,max_eq_left h]
  have hu := (Correction.rep_valid z k).ext r
  rw [he] at hu
  exact congrArg (front F 1) hu.symm

theorem distance (x y : Space F p) :
    (∫ k, ‖U x k - U y k‖ ∂mixed) = ∫ k, ‖rep x k - rep y k‖ ∂mixed :=
  distance_eq _ _

theorem distance_le (x y : Space F p) :
    (∫ k, ‖U x k - U y k‖ ∂mixed) ≤ LateSpace.bot p * ‖x-y‖ := by
  rw [distance]
  exact Correction.rep_distance x y

def row (z : Space F p) (s k : ℝ) := front F 1 (raw z k s)

theorem row_eq (z : Space F p) (s : Scale p.Q) (k : ℝ) : row z s k = U z k s := by
  rw [row,Correction.raw,p.clamp_eq,(Correction.rep_valid z k).ext]
  rfl

theorem row_clamp (z : Space F p) (s k : ℝ) : row z s k = U z k (p.clamp s) := rfl

theorem row_integrable (z : Space F p) (s : ℝ) : Integrable (row z s) mixed :=
  EarlySpectral.evaluated (integrable z) (p.clamp s)

theorem row_cont (z : Space F p) (k : ℝ) : Continuous fun t => row z t k :=
  (front F 1).continuous.comp (Correction.raw_continuous z k)

theorem row_zero (z : Space F p) (s : ℝ) : row z s 0 = 0 := by
  rw [row,Correction.raw_zero,map_zero]

/-- The majorant is outside all suprema in time and valid at every atom. -/
def major (z : Space F p) (k : ℝ) := ‖LateSpace.encode k (rep z k)‖

theorem major_ae (z : Space F p) : major z =ᵐ[mixed]
    fun k => ‖LateSpace.Ambient.toModel z.val k‖ := by
  filter_upwards [Correction.rep_ae z] with k hk
  rw [major,hk,LateSpace.coeff,LateSpace.encode_decode]

theorem major_integrable (z : Space F p) : Integrable (major z) mixed :=
  (L1.integrable_coeFn (LateSpace.Ambient.toModel z.val)).norm.congr (major_ae z).symm

theorem major_mass (z : Space F p) : (∫ k, major z k ∂mixed) ≤ LateSpace.bot p * ‖z‖ := by
  rw [integral_congr_ae (major_ae z),← L1.norm_eq_integral_norm]
  exact LateSpace.Ambient.lower z.val

theorem major_le (z : Space F p) (s : Scale p.Q) (k : ℝ) :
    p.factor k s * ‖row z s k‖ ≤ major z k := by
  rw [row_eq]
  change p.factor k s * ‖front F 1 (rep z k s)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map,← Real.norm_of_nonneg (p.factor_pos k s).le,← norm_smul]
  exact (LateSpace.encode k (rep z k)).norm_coe_le_norm s

theorem mass_le (z : Space F p) (s : Scale p.Q) :
    mass mixed 1 (p.ρ s) 1 (row z s) ≤ ENNReal.ofReal (LateSpace.bot p * ‖z‖) := by
  apply le_trans _ (ENNReal.ofReal_le_ofReal (major_mass z))
  rw [mass,ofReal_integral_eq_lintegral_ofReal (major_integrable z)
    (Eventually.of_forall (fun _ => norm_nonneg _))]
  refine lintegral_mono fun k => ?_
  rw [joint_one p s,← ofReal_norm,mul_comm,← ENNReal.ofReal_mul (p.factor_pos k s).le]
  exact ENNReal.ofReal_le_ofReal (major_le z s k)

theorem graph (z : Space F p) (s : Scale p.Q) : IsGraph mixed 1 (p.ρ s) 1 (row z s) :=
  ⟨(row_integrable z s).1,(mass_le z s).trans_lt ENNReal.ofReal_lt_top⟩

theorem profile_row (z : Space F p) (s k y : ℝ) :
    profile (row z s k) y = WaveKernel.value F 1 (raw z k s) y :=
  congrFun (SlowProjection.reindex_rep (SlowProjection.both_eq F) (raw z k s) 0) y

theorem real_row (z : Space F p) (s k y : ℝ) :
    conj (profile (row z s (-k)) y) = profile (row z s k) y := by
  rw [profile_row,profile_row,← WaveSymmetry.jet_apply,Correction.raw_real]

theorem real_graph (z : Space F p) (s : ℝ) : RealGraph mixed (row z s) := by
  intro x y hy
  let := neg_invariant
  rw [← GraphIncrement.inverse_profile (row_integrable z s) hy]
  let a (k : ℝ) := phase (k*x) * profile (row z s k) y
  have he : conj (∫ k, a k ∂mixed) = ∫ k, a k ∂mixed := by
    rw [← integral_conj]
    conv_lhs => rw [← integral_neg_eq_self]
    apply integral_congr_ae
    filter_upwards with k
    simp only [a,map_mul,real_row,phase,← Complex.exp_conj,Complex.conj_I,
      Complex.conj_ofReal,map_neg,neg_mul,Complex.ofReal_neg,mul_neg,neg_neg]
  exact (congrArg Complex.im (Complex.conj_eq_iff_re.mp he)).symm

/-- Injectivity on the physical faces, with a common exceptional set in
frequency obtained from a countable dense set in time. -/
theorem injective {x y : Space F p}
    (h : ∀ t : p.I, ∀ a, synth mixed (row x t) a = synth mixed (row y t) a) :
    x = y := by
  have hh (t : p.I) : ∀ᵐ k ∂mixed, rep x k t = rep y k t := by
    filter_upwards [StarProduct.synth_injective_ae (row_integrable x t) (row_integrable y t)
      (funext (h t))] with k hk
    rw [row_eq,row_eq] at hk
    exact (front F 1).injective hk
  apply Correction.ext
  filter_upwards [ae_all_iff.mpr fun n => hh (TopologicalSpace.denseSeq p.I n)] with k hk
  have he := (TopologicalSpace.denseRange_denseSeq p.I).equalizer
    (rep x k).continuous (rep y k).continuous (funext hk)
  intro s _
  exact congrFun he (p.clamp s)

theorem ordinate_le (x y : Space F p) (s : p.I) (a : ℝ)
    {b : ℝ} (hb : b ∈ LevelGraph.bands F.ε) :
    dist (EarlySpectral.ordinate (U x) s a b) (EarlySpectral.ordinate (U y) s a b) ≤
      LateSpace.bot p * ‖x-y‖ :=
  (EarlySpectral.same_time (integrable x) (integrable y) s a hb).trans (distance_le x y)

section Horizontal

variable {r : ℝ}

def wave (z : Space F p) (n : ℕ) (s x k : ℝ) : J F.ε :=
  factor n x k • row z s k

def synthesis (z : Space F p) (n : ℕ) (s x : ℝ) : J F.ε := ∫ k, wave z n s x k ∂mixed

theorem synthesis_zero (z : Space F p) (s x : ℝ) :
    synthesis z 0 s x = synth mixed (row z s) x := by
  simp only [synthesis,wave,factor,pow_zero,mul_one,synth]

theorem wave_meas (z : Space F p) (n : ℕ) (s x : ℝ) :
    AEStronglyMeasurable (wave z n s x) mixed := by
  have hc : Continuous (factor n x) := by unfold factor; fun_prop
  exact hc.aestronglyMeasurable.smul (row_integrable z s).1

theorem wave_norm (z : Space F p) (n : ℕ) (s x k : ℝ) :
    ‖wave z n s x k‖ = |k|^n * ‖row z s k‖ := by
  rw [wave,norm_smul,factor_norm]

theorem wave_bound (z : Space F p) (h : radiusOK p r) (n : ℕ) (s x k : ℝ) :
    ‖wave z n s x k‖ ≤ bound r n * major z k := by
  rw [wave_norm,bound,mul_assoc,le_inv_mul_iff₀ (pow_pos h.1 n),← mul_assoc,← mul_pow]
  refine (mul_le_mul_of_nonneg_right (moment h (p.clamp s) k n) (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [row_clamp]
  simpa only [row_eq] using (major_le z (p.clamp s) k)

theorem wave_integrable (z : Space F p) (h : radiusOK p r) (n : ℕ) (s x : ℝ) :
    Integrable (wave z n s x) mixed :=
  ((major_integrable z).const_mul (bound r n)).mono' (wave_meas z n s x)
    (Eventually.of_forall (wave_bound z h n s x))

theorem synthesis_bound (z : Space F p) (h : radiusOK p r) (n : ℕ) (s x : ℝ) :
    ‖synthesis z n s x‖ ≤ bound r n * (LateSpace.bot p * ‖z‖) := by
  refine (norm_integral_le_of_norm_le ((major_integrable z).const_mul (bound r n))
    (Eventually.of_forall (wave_bound z h n s x))).trans ?_
  rw [integral_const_mul]
  have hr := h.1
  exact mul_le_mul_of_nonneg_left (major_mass z) (by unfold bound; positivity)

theorem synthesis_continuous (z : Space F p) (h : radiusOK p r) (n : ℕ) :
    Continuous (fun w : ℝ × ℝ => synthesis z n w.1 w.2) := by
  refine continuous_of_dominated (F := fun w : ℝ × ℝ => wave z n w.1 w.2)
    (fun _ => wave_meas ..) (fun _ => Eventually.of_forall (wave_bound z h n _ _))
    ((major_integrable z).const_mul (bound r n)) (Eventually.of_forall ?_)
  intro k
  have hc : Continuous (fun w : ℝ × ℝ => factor n w.2 k) := by unfold factor; fun_prop
  exact hc.smul ((row_cont z k).comp continuous_fst)

theorem horizontal_deriv (z : Space F p) (h : radiusOK p r) (n : ℕ) (s x : ℝ) :
    HasDerivAt (synthesis z n s) (synthesis z (n+1) s x) x := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := wave z n s)
    (F' := wave z (n+1) s) (s := univ) (x₀ := x) univ_mem
    (Eventually.of_forall fun _ => wave_meas ..) (wave_integrable z h n s x)
    (wave_meas ..) ?_ ((major_integrable z).const_mul (bound r (n+1))) ?_).2
  · exact Eventually.of_forall fun k y _ => wave_bound z h _ _ _ _
  exact Eventually.of_forall fun k y _ => (factor_deriv n y k).smul_const (row z s k)

end Horizontal

section Physical

variable {r : ℝ}

/-- Replacing x by λX differentiates every mode with the physical
frequency λk, including on the constant continuation in s. -/
theorem physical_deriv (z : Space F p) (h : radiusOK p r) (s l : ℝ) (n : ℕ) :
    iteratedDeriv n (fun X => synth mixed (row z s) (l * X)) =
      (fun X => l ^ n • synthesis z n s (l * X)) := by
  induction n with
  | zero => simp [synthesis_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext X
    have hd := ((horizontal_deriv z h n s (l * X)).scomp X
      ((hasDerivAt_id' X).const_mul l)).const_smul (l ^ n)
    simpa only [mul_one,smul_smul,pow_succ] using! hd.deriv

theorem physical_bound (z : Space F p) (h : radiusOK p r) (s l X : ℝ) (n : ℕ) :
    ‖iteratedDeriv n (fun x => synth mixed (row z s) (l * x)) X‖ ≤
      |l|^n * (bound r n * (LateSpace.bot p * ‖z‖)) := by
  rw [physical_deriv z h]
  rw [norm_smul,norm_pow,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (synthesis_bound z h n s _) (by positivity)

theorem continuous_physical (z : Space F p) (h : radiusOK p r)
    {l : ℝ → ℝ} (hl : Continuous l) (n : ℕ) :
    Continuous fun u : ℝ × ℝ =>
      iteratedDeriv n (fun x => synth mixed (row z u.1) (l u.1 * x)) u.2 := by
  simp_rw [physical_deriv z h]
  have h₁ : Continuous (fun u : ℝ × ℝ => l u.1 ^ n) := by fun_prop
  have h₂ : Continuous (fun u : ℝ × ℝ => (u.1,l u.1 * u.2)) := by fun_prop
  have h₃ := (synthesis_continuous z h n).comp h₂
  simp only [Function.comp_def] at h₃
  exact h₁.smul h₃

open scoped ContDiff in
theorem physical_smooth (z : Space F p) (h : radiusOK p r) (s l : ℝ) :
    ContDiff ℝ ∞ (fun x => synth mixed (row z s) (l * x)) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro n _
  rw [physical_deriv z h]
  intro x
  exact (((horizontal_deriv z h n s (l * x)).scomp x
    ((hasDerivAt_id' x).const_mul l)).const_smul (l ^ n)).differentiableAt

end Physical

end Gsqg.Plane.RealStrip.LateSynthesis

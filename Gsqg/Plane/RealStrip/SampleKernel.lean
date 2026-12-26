module

public import Gsqg.Plane.RealStrip.SampleDecay
public import Gsqg.StripVelocityCore
public import Gsqg.GevreyBump
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

@[expose] public section

/-!
# Derivatives of the physical velocity on the central plateau

The total integral of the velocity kernel is zero. After subtracting one
from the scalar, a smooth removal of the kernel on the inner strip leaves
the convolution unchanged near each point of the closed central band.
This argument needs only continuity of the scalar.
-/

noncomputable section
set_option maxHeartbeats 600000
namespace Gsqg.Plane.RealStrip.Sample

open MeasureTheory Set Filter MatrixContinuity
open StripVelocityMatrix (J)
open LevelVelocity (Gd Kd)
open ContinuousLinearMap (lsmul)
open scoped ContDiff Convolution Topology

variable {ρ : ℝ → ℝ} {α C d : ℝ} {W : Field} {x z : Point}

theorem kernel_eq (ρ : ℝ → ℝ) (α d : ℝ) :
    J ρ α d⁻¹ = rotatedGradient (Gd ρ α d) := by
  rw [Gd, LevelVelocity.kernel_eq]
  rfl

theorem kernel_compact (hρ : HeatCutoff.Cutoff ρ C) (α : ℝ) (hd : 0 < d) :
    HasCompactSupport (J ρ α d⁻¹) := by
  rw [kernel_eq]
  have hc : HasCompactSupport (Gd ρ α d) := LevelVelocity.compact hρ.support hd
  exact (hc.fderiv ℝ).comp_left (g := turn) (map_zero _)

theorem kernel_integrable (hρ : HeatCutoff.Cutoff ρ C) (ha : α < 1) (hd : 0 < d) :
    Integrable (J ρ α d⁻¹) := by
  rw [kernel_eq]
  exact LevelVelocity.Kd_integrable hρ ha hd

theorem kernel_zero (hρ : HeatCutoff.Cutoff ρ C) (hα : 0 < α) (ha : α < 1) (hd : 0 < d) :
    (∫ z, J ρ α d⁻¹ z) = 0 := by
  rw [kernel_eq]
  refine LevelVelocity.integral_turn_zero (LevelVelocity.Gd_integrable hρ hα ha hd)
    (LevelVelocity.Kd_integrable hρ ha hd) ?_
  intro q hq
  exact ((potential_smooth (hρ.smooth.of_le (by simp))).contDiffAt
    (isOpen_compl_singleton.mem_nhds hq)).differentiableAt (by norm_num)

/-- The auxiliary smooth kernel only changes the integral where the
scalar defect vanishes. The physical cutoff at distance d is retained. -/
def separated (ρ : ℝ → ℝ) (α d : ℝ) (z : Point) :=
  (1 - ρ (4 * z.2)) • J ρ α d⁻¹ z

theorem separated_compact (hρ : HeatCutoff.Cutoff ρ C) (α : ℝ) (hd : 0 < d) :
    HasCompactSupport (separated ρ α d) :=
  (kernel_compact hρ α hd).smul_left (f := fun z : Point => 1 - ρ (4 * z.2))

theorem separated_smooth (hρ : HeatCutoff.Cutoff ρ C) (α d : ℝ) :
    ContDiff ℝ ∞ (separated ρ α d) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y = 0
  · subst y
    have he : separated ρ α d =ᶠ[𝓝 0] (fun _ => (0 : Point)) := by
      have h : Continuous (fun u : Point => |4 * u.2|) := by fun_prop
      filter_upwards [h.continuousAt.eventually (gt_mem_nhds
        (show |4 * (0 : Point).2| < 1/2 by norm_num))] with u hu
      rw [separated,hρ.plateau _ (le_of_lt hu),sub_self,zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact (contDiffAt_const.sub
      (hρ.smooth.contDiffAt.comp y (contDiffAt_const.mul contDiffAt_snd))).smul
        (StripVelocityMatrix.J_smooth hρ α d⁻¹ hy)

theorem separated_eq (hρ : HeatCutoff.Cutoff ρ C) (α d : ℝ) (hz : 1/4 < |z.2|) :
    separated ρ α d =ᶠ[𝓝 z] J ρ α d⁻¹ := by
  filter_upwards [continuous_snd.abs.continuousAt.eventually (lt_mem_nhds hz)] with u hu
  have h : 1 ≤ |4 * u.2| := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
    linarith [show 1/4 < |u.2| from hu]
  rw [separated,hρ.support _ h,sub_zero,one_smul]

theorem gap (hx : |x.2| < 3/5)
    (hW : ∀ u : Point, |u.2| ≤ 17/20 → W u = 1)
    (h : W (x-z) - 1 ≠ 0) : 1/4 < |z.2| := by
  have h' : 17/20 < |x.2 - z.2| :=
    lt_of_not_ge fun hu => h (sub_eq_zero.mpr (hW _ hu))
  linarith [abs_sub x.2 z.2]

theorem local_eq (hρ : HeatCutoff.Cutoff ρ C) (hα : 0 < α) (ha : α < 1) (hd : 0 < d)
    (hc : Continuous W) (hW : ∀ u : Point, |u.2| ≤ 17/20 → W u = 1)
    (hx : |x.2| ≤ 1/2) :
    Kd ρ α d W =ᶠ[𝓝 x] ((fun y => W y - 1) ⋆[lsmul ℝ ℝ, volume] separated ρ α d) := by
  have hi := kernel_integrable hρ ha hd
  filter_upwards [continuous_snd.abs.continuousAt.eventually (gt_mem_nhds
    (show |x.2| < 3/5 by linarith))] with y hy
  rw [convolution_eq_swap]
  change (∫ z, W (y-z) • J ρ α d⁻¹ z) = ∫ z, (W (y-z) - 1) • separated ρ α d z
  rw [← sub_zero (∫ z, W (y-z) • J ρ α d⁻¹ z),← kernel_zero hρ hα ha hd,
    ← integral_sub (LevelVelocity.smul_left hi (kernel_compact hρ α hd) hc y) hi]
  refine integral_congr_ae (.of_forall fun z => ?_)
  change W (y-z) • J ρ α d⁻¹ z - J ρ α d⁻¹ z = (W (y-z) - 1) • separated ρ α d z
  by_cases h : W (y-z) - 1 = 0
  · rw [sub_eq_zero.mp h,one_smul,sub_self,sub_self,zero_smul]
  · rw [(separated_eq hρ α d (gap hy hW h)).eq_of_nhds,sub_smul,one_smul]

theorem smooth (hρ : HeatCutoff.Cutoff ρ C) (hα : 0 < α) (ha : α < 1) (hd : 0 < d)
    (hc : Continuous W) (hW : ∀ u : Point, |u.2| ≤ 17/20 → W u = 1)
    (hx : |x.2| ≤ 1/2) : ContDiffAt ℝ ∞ (Kd ρ α d W) x :=
  ((separated_compact hρ α hd).contDiff_convolution_right (lsmul ℝ ℝ)
    (hc.sub continuous_const).locallyIntegrable (separated_smooth hρ α d)).contDiffAt
      |>.congr_of_eventuallyEq (local_eq hρ hα ha hd hc hW hx)

section Convolution
variable {f : Field} {k : Point → Point}

private theorem integral_map_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F)
    (u : Point → ℝ) (v : Point → E) :
    e (∫ z, u z • v z) = ∫ z, u z • e (v z) := by
  rw [← e.integral_comp_comm]
  exact integral_congr_ae (.of_forall fun z => map_smul e (u z) (v z))

/-- All derivatives of the convolution with a smooth compact kernel. -/
theorem convolution_jet (hf : Continuous f) (hk : HasCompactSupport k)
    (hs : ContDiff ℝ ∞ k) (n : ℕ) (x : Point) :
    iteratedFDeriv ℝ n (f ⋆[lsmul ℝ ℝ, volume] k) x =
      ∫ z, f z • iteratedFDeriv ℝ n k (x-z) := by
  induction n generalizing x with
  | zero =>
    let e := (continuousMultilinearCurryFin0 ℝ Point Point).symm.toContinuousLinearEquiv
    exact (e.integral_comp_comm (fun z => f z • k (x-z))).symm.trans
      (integral_congr_ae (.of_forall fun z => map_smul e (f z) (k (x-z))))
  | succ n ih =>
    let e := (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (n+1) => Point) Point).symm.toContinuousLinearEquiv
    have hd := (hk.iteratedFDeriv n).hasFDerivAt_convolution_right (lsmul ℝ ℝ)
      (hf.locallyIntegrable (μ := volume)) (hs.iteratedFDeriv_right (by simp)) x
    have he : iteratedFDeriv ℝ n (f ⋆[lsmul ℝ ℝ, volume] k) =
        f ⋆[lsmul ℝ ℝ, volume] (iteratedFDeriv ℝ n k) := funext ih
    rw [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply,he,hd.fderiv]
    change e (∫ z, f z • fderiv ℝ (iteratedFDeriv ℝ n k) (x-z)) =
      ∫ z, f z • e (fderiv ℝ (iteratedFDeriv ℝ n k) (x-z))
    exact integral_map_smul (E := Point →L[ℝ] (Point [×n]→L[ℝ] Point))
      (F := Point [×(n+1)]→L[ℝ] Point) e f (fun z => fderiv ℝ (iteratedFDeriv ℝ n k) (x-z))

end Convolution

theorem jet_integral (hρ : HeatCutoff.Cutoff ρ C) (hα : 0 < α) (ha : α < 1) (hd : 0 < d)
    (hc : Continuous W) (hW : ∀ u : Point, |u.2| ≤ 17/20 → W u = 1)
    (hx : |x.2| ≤ 1/2) (n : ℕ) :
    iteratedFDeriv ℝ n (Kd ρ α d W) x =
      ∫ z, (W (x-z) - 1) • iteratedFDeriv ℝ n (separated ρ α d) z := by
  rw [((local_eq hρ hα ha hd hc hW hx).iteratedFDeriv ℝ n).eq_of_nhds,
    convolution_jet (f := fun y => W y - 1) (hc.sub continuous_const) (separated_compact hρ α hd)
      (separated_smooth hρ α d),← integral_sub_left_eq_self _ volume x]
  simp only [sub_sub_self]

theorem matrix_integral (hρ : HeatCutoff.Cutoff ρ C) (hα : 0 < α) (ha : α < 1) (hd : 0 < d)
    (hc : Continuous W) (hW : ∀ u : Point, |u.2| ≤ 17/20 → W u = 1)
    (hx : |x.2| ≤ 1/2) :
    fderiv ℝ (Kd ρ α d W) x = ∫ z, (W (x-z) - 1) • fderiv ℝ (separated ρ α d) z := by
  rw [(local_eq hρ hα ha hd hc hW hx).fderiv_eq,
    ((separated_compact hρ α hd).hasFDerivAt_convolution_right
      (f := fun y => W y - 1) (μ := volume) (lsmul ℝ ℝ)
      (hc.sub continuous_const).locallyIntegrable ((separated_smooth hρ α d).of_le (by simp)) x).fderiv,
    convolution_eq_swap]
  rfl

end Gsqg.Plane.RealStrip.Sample

/-!
# Joint continuity under motion of the evaluation point

Only joint continuity of the scalar is used. A compact set of displacement
variables suffices at each fixed cutoff and each derivative order.
-/

namespace Gsqg.Plane.RealStrip.Sample

open MeasureTheory Set Filter Metric
open LevelVelocity (Kd)
open StripVelocityCore (central)
open scoped ContDiff Topology

variable {X : Type*} [TopologicalSpace X] {W : X → Field} {ρ : ℝ → ℝ} {α C d : ℝ}

/-- Continuity in an arbitrary parameter space for a fixed compactly
supported, integrable kernel, including the velocity kernel itself. -/
theorem integral_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {k : Point → E} (hi : Integrable k) (hs : HasCompactSupport k)
    (hc : Continuous W.uncurry) {x : X → Point} (hx : Continuous x) :
    Continuous (fun p => ∫ z, W p (x p - z) • k z) := by
  let f : X → Field := fun p z => W p (x p - z)
  have hf : Continuous f.uncurry :=
    hc.comp (continuous_fst.prodMk ((hx.comp continuous_fst).sub continuous_snd))
  have hI (p : X) : Integrable (fun z => W p (x p - z) • k z) :=
    LevelVelocity.smul_left hi hs (hc.comp (continuous_const.prodMk continuous_id)) _
  rw [← continuousOn_univ]
  intro q _
  apply Metric.continuousWithinAt_iff'.2
  intro ε hε
  obtain ⟨δ,hδ,hm⟩ := exists_pos_mul_lt hε (∫ z, ‖k z‖)
  obtain ⟨V,hV,hb⟩ := hs.isCompact.mem_uniformity_of_prod (f := f) hf.continuousOn
    (mem_univ q) (dist_mem_uniformity hδ)
  filter_upwards [hV] with p hp
  rw [dist_eq_norm,← integral_sub (hI p) (hI q)]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (hi.norm.mul_const δ) ?_) ?_
  · refine .of_forall fun z => ?_
    by_cases hz : z ∈ tsupport k
    · have h : dist (f p z) (f q z) < δ := hb p hp z hz
      rw [dist_eq_norm] at h
      change ‖f p z • k z - f q z • k z‖ ≤ ‖k z‖ * δ
      rw [← sub_smul,norm_smul,mul_comm]
      exact mul_le_mul_of_nonneg_left h.le (norm_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hz]
  · rw [integral_mul_const]
    exact hm

theorem velocity_continuous (hρ : HeatCutoff.Cutoff ρ C) (ha : α < 1) (hd : 0 < d)
    (hc : Continuous (fun p : X × Point => W p.1 p.2)) :
    Continuous (fun p : X × Point => Kd ρ α d (W p.1) p.2) :=
  integral_continuous (W := fun p : X × Point => W p.1) (kernel_integrable hρ ha hd)
    (kernel_compact hρ α hd) (hc.comp (continuous_fst.fst.prodMk continuous_snd)) continuous_snd

theorem jets_continuous (hρ : HeatCutoff.Cutoff ρ C) (hα : 0 < α) (ha : α < 1) (hd : 0 < d)
    (hc : Continuous (fun p : X × Point => W p.1 p.2))
    (hW : ∀ p, ∀ u : Point, |u.2| ≤ 17/20 → W p u = 1) (n : ℕ) :
    Continuous (fun p : X × central => iteratedFDeriv ℝ n (Kd ρ α d (W p.1)) p.2) := by
  have hK := (separated_compact hρ α hd).iteratedFDeriv (𝕜 := ℝ) n
  have hI := ((separated_smooth hρ α d).continuous_iteratedFDeriv (m := n)
    (by simp)).integrable_of_hasCompactSupport (μ := volume) hK
  refine (integral_continuous (W := fun p : X × central => fun z => W p.1 z - 1)
    hI hK ((hc.comp (continuous_fst.fst.prodMk continuous_snd)).sub continuous_const)
    continuous_snd.subtypeVal).congr ?_
  intro p
  exact (jet_integral hρ hα ha hd (hc.comp (continuous_const.prodMk continuous_id))
    (hW p.1) p.2.property n).symm

/-- Uniform convergence of the offsets enters through joint evaluation. -/
theorem matrix_continuous (hρ : HeatCutoff.Cutoff ρ C) (hα : 0 < α) (ha : α < 1) (hd : 0 < d)
    (hc : Continuous (fun p : X × Point => W p.1 p.2))
    (hW : ∀ p, ∀ u : Point, |u.2| ≤ 17/20 → W p u = 1)
    {x : X → Point} (hx : Continuous x) (hb : ∀ p, |(x p).2| ≤ 1/2) :
    Continuous (fun p => fderiv ℝ (Kd ρ α d (W p)) (x p)) := by
  have hK := (separated_compact hρ α hd).fderiv ℝ
  have hI := ((separated_smooth hρ α d).continuous_fderiv
    (by simp)).integrable_of_hasCompactSupport (μ := volume) hK
  refine (integral_continuous (W := fun p z => W p z - 1)
    hI hK (hc.sub continuous_const) hx).congr ?_
  intro p
  exact (matrix_integral hρ hα ha hd (hc.comp (continuous_const.prodMk continuous_id))
    (hW p) (hb p)).symm

end Gsqg.Plane.RealStrip.Sample

/-!
# Scale-independent estimates at the sampled point

The velocity itself uses the strip integral. At each positive order the
plateau defect can be estimated on the whole plane by the integrable
tail with exponent -2-α-n. The Hessian estimate gives the spatial
Lipschitz bound and the Taylor remainder with the derivative at the
moving endpoint.
-/

namespace Gsqg.Plane.RealStrip.Sample

open MeasureTheory Set Filter Metric MatrixContinuity
open LevelVelocity (Kd Gd)
open MovingFrame (traceless)
open scoped ContDiff Topology

variable {ρ : ℝ → ℝ} {α C d : ℝ} {W : Field} {x : Point}

theorem matrix_integrable (hρ : HeatCutoff.Cutoff ρ C) (α : ℝ) (hd : 0 < d)
    (hc : Continuous W) (x : Point) :
    Integrable (fun z => (W (x-z) - 1) • fderiv ℝ (separated ρ α d) z) :=
  let hK := (separated_compact hρ α hd).fderiv ℝ
  LevelVelocity.smul_left
    (((separated_smooth hρ α d).continuous_fderiv (by simp)).integrable_of_hasCompactSupport hK)
    hK (hc.sub continuous_const) x

theorem trace (hρ : HeatCutoff.Cutoff ρ C) (hα : 0 < α) (ha : α < 1) (hd : 0 < d)
    (hc : Continuous W) (hW : ∀ u : Point, |u.2| ≤ 17/20 → W u = 1)
    (hx : |x.2| ≤ 1/2) : traceless (fderiv ℝ (Kd ρ α d W) x) := by
  change trace2 (fderiv ℝ (Kd ρ α d W) x) = 0
  rw [matrix_integral hρ hα ha hd hc hW hx,
    ← trace2.integral_comp_comm (matrix_integrable hρ α hd hc x)]
  refine integral_eq_zero_of_ae (.of_forall fun z => ?_)
  change trace2 ((W (x-z)-1) • fderiv ℝ (separated ρ α d) z) = 0
  by_cases h : W (x-z) - 1 = 0
  · rw [h,zero_smul,map_zero]
  have hg := gap (by linarith : |x.2| < 3/5) hW h
  have hz : z ≠ 0 := norm_pos_iff.mp
    ((show 0 < |z.2| by linarith).trans_le (norm_snd_le z))
  have hG : ContDiffAt ℝ 2 (Gd ρ α d) z :=
    (potential_smooth (hρ.smooth.of_le (by simp))).contDiffAt
      (isOpen_compl_singleton.mem_nhds hz)
  rw [map_smul,(separated_eq hρ α d hg).fderiv_eq,kernel_eq,
    trace2_rotatedGradient hG,smul_zero]

theorem positive_order (hρ : HeatCutoff.Cutoff ρ C) (hα : 0 < α) (ha : α < 1)
    (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {d : ℝ} {W : Field}, 0 < d → Continuous W →
      (∀ z, |W z| ≤ 1) → (∀ z, |z.2| ≤ 17/20 → W z = 1) →
      ∀ x : Point, |x.2| ≤ 1/2 → ‖iteratedFDeriv ℝ (n+1) (Kd ρ α d W) x‖ ≤ D := by
  obtain ⟨K,hK,hb⟩ := decay hρ α (n+1)
  have hp : 0 < α + (n : ℝ) := by positivity
  obtain ⟨hi,hm⟩ := Kernel.tail_integral hp (show (0:ℝ) < 1/4 by norm_num)
  refine ⟨2*K*(8/(α+n)*(1/4:ℝ)^(-(α+n))),by positivity,?_⟩
  intro d W hd hc hu hW x hx
  rw [jet_integral hρ hα ha hd hc hW hx]
  refine (norm_integral_le_of_norm_le (hi.const_mul (2*K)) ?_).trans_eq ?_
  · refine .of_forall fun z => ?_
    by_cases h : W (x-z) - 1 = 0
    · rw [h,zero_smul,norm_zero]
      exact mul_nonneg (by positivity) (Kernel.tail_nonneg _ _ _)
    have hg := gap (by linarith : |x.2| < 3/5) hW h
    have hz : 1/4 < ‖z‖ := hg.trans_le (norm_snd_le z)
    have hne : z ≠ 0 := norm_pos_iff.mp (by linarith)
    have hU : |W (x-z) - 1| ≤ 2 :=
      (abs_sub _ _).trans (by rw [abs_one]; linarith [hu (x-z)])
    rw [norm_smul,Real.norm_eq_abs,((separated_eq hρ α d hg).iteratedFDeriv ℝ _).eq_of_nhds,
      Kernel.tail,indicator_of_mem (mem_Ioi.mpr hz),mul_assoc]
    have h' := hb d⁻¹ (by positivity) z hne
    rw [show -1-α-((n+1:ℕ):ℝ) = -2-(α+n) by push_cast; ring] at h'
    exact mul_le_mul hU h' (norm_nonneg _) (by norm_num)
  · rw [integral_const_mul,hm]

theorem bounds (hρ : HeatCutoff.Cutoff ρ C) (hα : 0 < α) (ha : α < 1) :
    ∃ D : ℕ → ℝ, (∀ n, 0 < D n) ∧ ∀ {d : ℝ} {W : Field}, 0 < d → Continuous W →
      (∀ z, |W z| ≤ 1) → (∀ z, |z.2| ≤ 17/20 → W z = 1) →
      (∀ z, 23/20 ≤ |z.2| → W z = 0) → ∀ x : Point, |x.2| ≤ 1/2 →
      ∀ n : ℕ, ‖iteratedFDeriv ℝ n (Kd ρ α d W) x‖ ≤ D n := by
  obtain ⟨K,hK,hb⟩ := EarlyVelocity.strip_gsqg hα ha (show (0:ℝ) < 23/20 by norm_num)
    (HeatKernel.coefficient α) (hρ.smooth.of_le (by simp)) (fun t ht => hρ.support t ht.le)
  choose H hH h using positive_order hρ hα ha
  refine ⟨fun n => Nat.casesOn n K H,?_,?_⟩
  · rintro (_|n)
    · exact hK
    · exact hH n
  intro d W hd hc hu hW hs x hx n
  cases n with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact (hb d⁻¹ (by positivity) W 1 zero_le_one hu (fun z hz => hs z hz.le) x).trans_eq
      (mul_one K)
  | succ n => exact h n hd hc hu hW x hx

theorem matrix_lipschitz (hρ : HeatCutoff.Cutoff ρ C) (hα : 0 < α) (ha : α < 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ {d : ℝ} {W : Field}, 0 < d → Continuous W →
      (∀ z, |W z| ≤ 1) → (∀ z, |z.2| ≤ 17/20 → W z = 1) →
      ∀ x : Point, ‖x‖ ≤ 1/2 → ∀ y : Point, ‖y‖ ≤ 1/2 →
      ‖fderiv ℝ (Kd ρ α d W) x - fderiv ℝ (Kd ρ α d W) y‖ ≤ D * ‖x-y‖ := by
  obtain ⟨D,hD,hb⟩ := positive_order hρ hα ha 1
  refine ⟨D,hD,?_⟩
  intro d W hd hc hu hW x hx y hy
  have h (z : Point) (hz : z ∈ closedBall (0 : Point) (1/2)) : |z.2| ≤ 1/2 :=
    (norm_snd_le z).trans (mem_closedBall_zero_iff.mp hz)
  refine (convex_closedBall (0 : Point) (1/2)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) ?_ ?_ (mem_closedBall_zero_iff.mpr hy) (mem_closedBall_zero_iff.mpr hx)
  · intro z hz
    exact ((smooth hρ hα ha hd hc hW (h z hz)).fderiv_right
      (m := 1) (by simp)).differentiableAt one_ne_zero
  · intro z hz
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hb hd hc hu hW z (h z hz)

theorem taylor (hρ : HeatCutoff.Cutoff ρ C) (hα : 0 < α) (ha : α < 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ {d : ℝ} {W : Field}, 0 < d → Continuous W →
      (∀ z, |W z| ≤ 1) → (∀ z, |z.2| ≤ 17/20 → W z = 1) →
      ∀ x : Point, ‖x‖ ≤ 1/2 →
      ‖Kd ρ α d W x - fderiv ℝ (Kd ρ α d W) x x‖ ≤ ‖Kd ρ α d W 0‖ + D * ‖x‖^2 := by
  obtain ⟨D,hD,hb⟩ := matrix_lipschitz hρ hα ha
  refine ⟨D,hD,?_⟩
  intro d W hd hc hu hW x hx
  let V := Kd ρ α d W
  let A := fderiv ℝ V x
  let S := closedBall (0 : Point) ‖x‖ ∩ closedBall x ‖x‖
  have hs : Convex ℝ S := (convex_closedBall _ _).inter (convex_closedBall _ _)
  have h0 : (0 : Point) ∈ S := ⟨mem_closedBall_self (norm_nonneg _),by simp⟩
  have hx' : x ∈ S := ⟨mem_closedBall_zero_iff.mpr le_rfl, mem_closedBall_self (norm_nonneg _)⟩
  have hz (z : Point) (h : z ∈ S) : ‖z‖ ≤ 1/2 := (mem_closedBall_zero_iff.mp h.1).trans hx
  have hV (z : Point) (h : z ∈ S) : DifferentiableAt ℝ V z :=
    (smooth hρ hα ha hd hc hW ((norm_snd_le z).trans (hz z h))).differentiableAt (by simp)
  have hA (z : Point) (h : z ∈ S) : ‖fderiv ℝ V z - A‖ ≤ D * ‖x‖ := by
    refine (hb hd hc hu hW z (hz z h) x hx).trans (mul_le_mul_of_nonneg_left ?_ hD.le)
    rw [← dist_eq_norm]
    exact h.2
  have h := hs.norm_image_sub_le_of_norm_fderiv_le' hV hA h0 hx'
  rw [sub_zero, mul_assoc,← sq] at h
  change ‖V x - A x‖ ≤ ‖V 0‖ + D * ‖x‖^2
  rw [show V x - A x = V 0 + (V x - V 0 - A x) by abel]
  exact (norm_add_le _ _).trans (add_le_add le_rfl h)

end Gsqg.Plane.RealStrip.Sample

/-!
# Sampling the real velocity away from the reference center

The time estimate is first applied at a fixed spatial argument. The
horizontal weight in the scalar time derivative is integrated against
the derivative kernel on a vertical band. The separate displacement
estimate then allows an arbitrary Lipschitz path.
-/

namespace Gsqg.Plane.RealStrip.Sample

open MeasureTheory Set Filter Metric
open LevelVelocity (Kd)
open MovingFrame (traceless)
open GevreyBump (ρ)
open Gsqg.StripVelocityMatrix (slab majorant majorant_integrable)
open scoped ContDiff Topology

variable {α : ℝ}

theorem spatial (hα : 0 < α) (ha : α < 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ {d : ℝ} {U : Point → ℝ}, 0 < d → Continuous U →
      (∀ z, U z ∈ Icc (0:ℝ) 1) → (∀ z, |z.2| ≤ 17/20 → U z = 1) →
      (∀ z, 23/20 ≤ |z.2| → U z = 0) → ∀ x : Point, ‖x‖ ≤ 1/2 →
      traceless (fderiv ℝ (Kd ρ α d U) x) ∧
      ‖fderiv ℝ (Kd ρ α d U) x - fderiv ℝ (Kd ρ α d U) 0‖ ≤ D * ‖x‖ := by
  obtain ⟨D,hD,hb⟩ := matrix_lipschitz GevreyBump.cutoff hα ha
  refine ⟨D,hD,?_⟩
  intro d U hd hc hu hw _ x hx
  refine ⟨trace GevreyBump.cutoff hα ha hd hc hw ((norm_snd_le x).trans hx),?_⟩
  simpa only [sub_zero] using hb hd hc
    (fun z => (abs_of_nonneg (hu z).1).trans_le (hu z).2) hw x hx 0 (by norm_num)

private theorem majorant_nonneg (α : ℝ) (z : Point) : 0 ≤ majorant α z :=
  indicator_nonneg (fun u _ => Multilinear.majorant_nonneg _ u) z

private theorem weighted_kernel (α : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {d : ℝ}, 0 < d → ∀ x : Point, ‖x‖ ≤ 1/2 →
      ∀ z : Point, 17/20 < |(x-z).2| → |(x-z).2| < 23/20 →
      (1+|(x-z).1|) * ‖fderiv ℝ (separated ρ α d) z‖ ≤ D * majorant α z := by
  obtain ⟨K,hK,hb⟩ := decay GevreyBump.cutoff α 1
  refine ⟨7*K,by positivity,?_⟩
  intro d hd x hx z hl hu
  have hx₁ : |x.1| ≤ 1/2 := (norm_fst_le x).trans hx
  have hx₂ : |x.2| ≤ 1/2 := (norm_snd_le x).trans hx
  change 17/20 < |x.2-z.2| at hl
  change |x.2-z.2| < 23/20 at hu
  have hz : 1/4 < |z.2| := by linarith [abs_sub x.2 z.2]
  have hf : |z.2| ≤ 3 := by
    linarith [abs_sub_abs_le_abs_sub z.2 x.2,abs_sub_comm z.2 x.2]
  have hm : z ∈ slab := ⟨trivial,abs_le.mp hf⟩
  have hn : 1/4 < ‖z‖ := hz.trans_le (norm_snd_le z)
  have hp : 0 < ‖z‖ := by linarith
  have hw : 1 + |(x-z).1| ≤ 7 * ‖z‖ := by
    change 1 + |x.1 - z.1| ≤ _
    linarith [abs_sub x.1 z.1,show |z.1| ≤ ‖z‖ from norm_fst_le z]
  have hj := hb d⁻¹ (by positivity) z (norm_pos_iff.mp hp)
  rw [norm_iteratedFDeriv_one,Nat.cast_one] at hj
  rw [(separated_eq GevreyBump.cutoff α d hz).fderiv_eq]
  refine (mul_le_mul hw hj (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [majorant,indicator_of_mem hm,Multilinear.majorant,
    show -(1+α) = -1-α-1+1 by ring,Real.rpow_add_one hp.ne']
  ring

/-- Fixed-space comparison in the weighted norm of the scalar. -/
theorem weighted_difference (hα : 0 < α) (ha : α < 1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {d M : ℝ} {U V : Field}, 0 < d → 0 ≤ M →
      Continuous U → Continuous V →
      (∀ z, |z.2| ≤ 17/20 → U z = 1) → (∀ z, |z.2| ≤ 17/20 → V z = 1) →
      (∀ z, 23/20 ≤ |z.2| → U z = 0) → (∀ z, 23/20 ≤ |z.2| → V z = 0) →
      (∀ z, |U z - V z| ≤ M * (1 + |z.1|)) →
      ∀ x : Point, ‖x‖ ≤ 1/2 →
        ‖fderiv ℝ (Kd ρ α d U) x - fderiv ℝ (Kd ρ α d V) x‖ ≤ D*M := by
  obtain ⟨K,hK,hb⟩ := weighted_kernel α
  have hi := majorant_integrable hα ha
  have hn : 0 ≤ ∫ z, majorant α z := integral_nonneg (majorant_nonneg α)
  refine ⟨K * ∫ z, majorant α z, by positivity,?_⟩
  intro d M U V hd hM hc hc' hg hg' hs hs' hu x hx
  have hy : |x.2| ≤ 1/2 := (norm_snd_le x).trans hx
  rw [matrix_integral GevreyBump.cutoff hα ha hd hc hg hy,
    matrix_integral GevreyBump.cutoff hα ha hd hc' hg' hy,
    ← integral_sub (matrix_integrable GevreyBump.cutoff α hd hc x)
      (matrix_integrable GevreyBump.cutoff α hd hc' x)]
  refine (norm_integral_le_of_norm_le ((hi.const_mul K).const_mul M) ?_).trans_eq ?_
  · refine .of_forall fun z => ?_
    have heq : (U (x-z)-1) • fderiv ℝ (separated ρ α d) z -
        (V (x-z)-1) • fderiv ℝ (separated ρ α d) z =
        (U (x-z)-V (x-z)) • fderiv ℝ (separated ρ α d) z := by
      apply ContinuousLinearMap.ext
      intro w
      change (U (x-z)-1) • (fderiv ℝ (separated ρ α d) z w) -
        (V (x-z)-1) • (fderiv ℝ (separated ρ α d) z w) =
        (U (x-z)-V (x-z)) • (fderiv ℝ (separated ρ α d) z w)
      rw [← sub_smul,sub_sub_sub_cancel_right]
    rw [heq,norm_smul,Real.norm_eq_abs]
    by_cases he : U (x-z) = V (x-z)
    · rw [he,sub_self,abs_zero,zero_mul]
      exact mul_nonneg hM (mul_nonneg hK.le (majorant_nonneg α _))
    have hl : 17/20 < |(x-z).2| :=
      lt_of_not_ge fun hz => he ((hg _ hz).trans (hg' _ hz).symm)
    have hf : |(x-z).2| < 23/20 :=
      lt_of_not_ge fun hz => he ((hs _ hz).trans (hs' _ hz).symm)
    refine (mul_le_mul_of_nonneg_right (hu _) (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb hd x hx z hl hf) hM
  · rw [integral_const_mul,integral_const_mul,mul_comm M]

theorem moving (hα : 0 < α) (ha : α < 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ {d u v M K : ℝ} {U U' : ℝ → Point → ℝ} {x : ℝ → Point},
      0 < d → 0 ≤ M → 0 ≤ K →
      (∀ t ∈ Icc u v, Continuous (U t)) →
      (∀ t ∈ Icc u v, ∀ z, U t z ∈ Icc (0:ℝ) 1) →
      (∀ t ∈ Icc u v, ∀ z, |z.2| ≤ 17/20 → U t z = 1) →
      (∀ t ∈ Icc u v, ∀ z, 23/20 ≤ |z.2| → U t z = 0) →
      (∀ t ∈ Icc u v, ∀ z, HasDerivWithinAt (fun s ↦ U s z) (U' t z) (Icc u v) t) →
      (∀ t ∈ Icc u v, ∀ z, |U' t z| ≤ M*(1+|z.1|)) →
      (∀ t ∈ Icc u v, ‖x t‖ ≤ 1/2) →
      (∀ t ∈ Icc u v, ∀ r ∈ Icc u v, ‖x t - x r‖ ≤ K * |t-r|) →
      FirstStretch.Regular (fun t => fderiv ℝ (Kd ρ α d (U t)) (x t)) (Icc u v) (D*(M+K)) := by
  obtain ⟨A,hA,hs⟩ := matrix_lipschitz GevreyBump.cutoff hα ha
  obtain ⟨B,hB,ht⟩ := weighted_difference hα ha
  refine ⟨A+B,by positivity,?_⟩
  intro d u v M K U U' x hd hM hK hc hu hg hf hD hb hx hl
  refine FirstStretch.Regular.of_bound (by positivity) ?_
  intro t h r h'
  have hw (z : Point) : |U t z - U r z| ≤ M * |t-r| * (1+|z.1|) := by
    have hw' (s : ℝ) (hs : s ∈ Icc u v) : ‖U' s z‖ ≤ M * (1+|z.1|) := hb s hs z
    have hv := (convex_Icc u v).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => hD s hs z) hw' h' h
    rw [Real.norm_eq_abs,Real.norm_eq_abs] at hv
    exact hv.trans_eq (by ring)
  have ht' := ht hd (by positivity : 0 ≤ M * |t-r|) (hc t h) (hc r h') (hg t h) (hg r h')
    (hf t h) (hf r h') hw (x t) (hx t h)
  have hs' := (hs hd (hc r h') (fun z => (abs_of_nonneg (hu r h' z).1).trans_le (hu r h' z).2)
    (hg r h') (x t) (hx t h) (x r) (hx r h')).trans
      (mul_le_mul_of_nonneg_left (hl t h r h') hA.le)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ (Kd ρ α d (U r)) (x t)) _).trans
    ((add_le_add ht' hs').trans ?_)
  calc
    _ = (B*M + A*K) * |t-r| := by ring
    _ ≤ (A+B) * (M+K) * |t-r| := by
      exact mul_le_mul_of_nonneg_right
        (by nlinarith [mul_nonneg hA.le hM,mul_nonneg hB hK]) (abs_nonneg _)

end Gsqg.Plane.RealStrip.Sample

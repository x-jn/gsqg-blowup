module

public import Gsqg.LateSpectralLimit
public import Gsqg.Plane.RealStrip.LateSynthesis

@[expose] public section

/-!
# The primed norm on real corrections

Each correction is viewed in the common mixed L¹ space of continuous
paths. Its start time changes only the interval of constant continuation.
The analytic tail bound is uniform on the original closed balls.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.LateSpectralLimit
open Set MeasureTheory Filter Topology
open scoped Gsqg.GraphFront NNReal
open Weighted (Front)
open LateSpace (Params)
open Correction (Space rep)
open Mixed (mixed)
open LateContraction (ball)
open Gsqg.Plane.RealStrip.LateSynthesis (radiusOK major)
open FixedPointLimit (Ball)

export Gsqg.LateSpectralLimit (cut Local moved Ambient err Regular Scalar tag tag_norm
  tag_sub Split weighted_error extended Output Frame starts ball_nonneg)

namespace Local
export Gsqg.LateSpectralLimit.Local (of_global of_L1 add congr)
end Local

set_option maxRecDepth 12000
set_option maxHeartbeats 400000

variable {F : Front} {p : Params}

abbrev Disc (F : Front) (p : Params) := Ball (Space F p) (ball p.Q)

def embed (z : Space F p) : Ambient F p :=
  (Correction.rep_integrable z).toL1 (rep z)

theorem embed_ae (z : Space F p) : embed z =ᵐ[mixed] rep z :=
  (Correction.rep_integrable z).coeFn_toL1

theorem embed_dist (u v : Space F p) :
    dist (embed u) (embed v) = ∫ k, ‖rep u k - rep v k‖ ∂mixed := by
  rw [dist_eq_norm,L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (embed u) (embed v),embed_ae u,embed_ae v] with k h hu hv
  rw [h,Pi.sub_apply,hu,hv]

theorem embed_zero : embed (0 : Space F p) = 0 := by
  apply Lp.ext
  refine (embed_ae (0 : Space F p)).trans ?_
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero (LateSpace.Path F p) 1 mixed).symm
  have hh := Correction.rep_sub (0 : Space F p) 0
  simp only [sub_self] at hh
  exact hh

theorem embed_lipschitz :
    LipschitzWith (LateSpace.bot p).toNNReal (fun z : Disc F p => embed z.val) := by
  refine LipschitzWith.of_dist_le_mul ?_
  intro x y
  rw [Real.coe_toNNReal _ (LateSpace.bot_pos p).le,embed_dist,Subtype.dist_eq,dist_eq_norm]
  exact Correction.rep_distance _ _

theorem exponential (z : Space F p) {r : ℝ} (hr : radiusOK p r) (k : ℝ) :
    Real.exp (r * |k|) * ‖rep z k‖ ≤ major z k := by
  rw [← le_div_iff₀' (Real.exp_pos _)]
  refine (ContinuousMap.norm_le _ (div_nonneg (norm_nonneg _) (Real.exp_pos _).le)).mpr ?_
  intro t
  rw [le_div_iff₀' (Real.exp_pos _)]
  have ht : Real.exp (r * |k|) ≤ p.factor k t := by
    refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hr.2 t) (abs_nonneg k))).trans ?_
    exact le_mul_of_one_le_left (Real.exp_pos _).le (le_add_of_nonneg_right (abs_nonneg k))
  exact (mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans (by
    rw [← Real.norm_of_nonneg (p.factor_pos k t).le,← norm_smul]
    exact (LateSpace.encode k (rep z k)).norm_coe_le_norm t)

theorem major_bound (z : Disc F p) :
    (∫ k, major z.val k ∂mixed) ≤ LateSpace.bot p * ball p.Q :=
  (LateSynthesis.major_mass _).trans (mul_le_mul_of_nonneg_left
    (mem_closedBall_zero_iff.mp z.property) (LateSpace.bot_pos p).le)

def includePath {a : p.I} (z : Space F (moved p a)) : Ambient F p := embed (p := moved p a) z

theorem distance {a b : p.I} (u : Space F (moved p a)) (v : Space F (moved p b)) :
    dist (includePath u) (includePath v) = ∫ k, ‖rep u k - rep v k‖ ∂mixed := by
  rw [dist_eq_norm,L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (includePath u) (includePath v),embed_ae u,embed_ae v] with k h hu hv
  rw [h,Pi.sub_apply,includePath,hu,includePath,hv]

theorem wiener {a b : p.I} (u : Disc F (moved p a)) (v : Disc F (moved p b))
    {r : ℝ} (hr : radiusOK p r) :
    let D := fun k => ‖rep u.val k - rep v.val k‖
    Integrable (fun k => Real.exp (r * |k|) * D k) mixed ∧
      (∫ k, Real.exp (r * |k|) * D k ∂mixed) ≤
        LateSpace.bot p * ball p.Q + LateSpace.bot p * ball p.Q := by
  intro D
  have hu := LateSynthesis.major_integrable u.val
  have hv := LateSynthesis.major_integrable v.val
  have hbound (k : ℝ) : Real.exp (r * |k|) * D k ≤ (major u.val + major v.val) k := by
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.exp_pos _).le).trans ?_
    rw [mul_add]
    exact add_le_add (exponential u.val hr k) (exponential v.val hr k)
  have hi : Integrable (fun k => Real.exp (r * |k|) * D k) mixed := by
    refine (hu.add hv).mono' ?_ (ae_of_all _ ?_)
    · have hm : Continuous (fun k : ℝ => Real.exp (r * |k|)) := by fun_prop
      exact hm.aestronglyMeasurable.mul
        ((Correction.rep_meas u.val).sub (Correction.rep_meas v.val)).norm
    · intro k
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
      exact hbound k
  refine ⟨hi,(integral_mono hi (hu.add hv) hbound).trans ?_⟩
  simp only [Pi.add_apply,integral_add hu hv]
  exact add_le_add (major_bound u) (major_bound v)

section Limit

variable {E : Type*} [NormedAddCommGroup E]
    {H : Type*} [NormedAddCommGroup H]
    {v : ℝ → E} {w : ℕ → ℝ → E} {z : ℝ → H} {y : ℕ → ℝ → H}
    {a : ℕ → p.I} {b : p.I} {x : Disc F (moved p b)}
    {xn : ∀ n, Disc F (moved p (a n))}

/-- A local majorant for each cutoff, and almost-everywhere continuity
along subsequences at the frequencies where the input error vanishes. -/
theorem selection {r : ℝ} (hr : radiusOK p r) (hv : Local v w) (hz : Local z y)
    {K : ℕ → ℝ} (hK : ∀ j, 0 ≤ K j)
    (hb : ∀ j, ∀ᵐ k ∂mixed.restrict (cut j), ‖rep x.val k‖ ≤ K j * (‖v k‖ + ‖z k‖))
    (hbn : ∀ n j, ∀ᵐ k ∂mixed.restrict (cut j),
      ‖rep (xn n).val k‖ ≤ K j * (‖w n k‖ + ‖y n k‖))
    (hsel : ∀ᵐ k ∂mixed, ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop →
      Tendsto (fun i => err v w z y (σ i) k) atTop (𝓝 0) →
      Tendsto (fun i => rep (p := moved p (a (σ i))) (xn (σ i)).val k) atTop (𝓝 (rep x.val k))) :
    Tendsto (fun n => includePath (xn n).val) atTop (𝓝 (includePath x.val)) := by
  let D := fun n k => ‖rep x.val k - rep (xn n).val k‖
  have he (n : ℕ) : dist (includePath (xn n).val) (includePath x.val) = ∫ k, D n k ∂mixed :=
    (dist_comm _ _).trans (distance _ _)
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [he]
  refine FixedPointLimit.tendsto_selected_frequencies
    (M := fun k => 2 * (‖v k‖ + ‖z k‖)) (R := err v w z y) hr.1
    (fun n => ((Correction.rep_integrable x.val).sub (Correction.rep_integrable (xn n).val)).norm)
    (fun _ => ae_of_all _ fun _ => norm_nonneg _) (fun n => (wiener x (xn n) hr).1)
    (fun n => (wiener x (xn n) hr).2)
    (fun j => (((hv.member j).norm).add (hz.member j).norm).const_mul _)
    (ae_of_all _ fun k => by positivity) ?_ ?_ ?_ hK ?_ ?_
  · exact fun j n => (((hv.member j).sub (hv.members n j)).norm).add
      ((hz.member j).sub (hz.members n j)).norm
  · exact fun _ => ae_of_all _ (fun _ => add_nonneg (norm_nonneg _) (norm_nonneg _))
  · intro j
    have ht := (hv.tendsto j).add (hz.tendsto j)
    rw [add_zero] at ht
    refine ht.congr' (Eventually.of_forall fun n => ?_)
    exact (integral_add ((hv.member j).sub (hv.members n j)).norm
      ((hz.member j).sub (hz.members n j)).norm).symm
  · intro j n
    filter_upwards [hb j,hbn n j] with k hk hl
    refine (norm_sub_le _ _).trans ((add_le_add hk hl).trans ?_)
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hK j)
    unfold err
    have ru := norm_sub_le (v k) (v k - w n k)
    have rz := norm_sub_le (z k) (z k - y n k)
    rw [sub_sub_cancel] at ru rz
    linarith only [ru,rz]
  · filter_upwards [hsel] with k hk σ hσ he'
    simpa [D] using (tendsto_const_nhds (x := rep x.val k) |>.sub (hk σ hσ he')).norm

end Limit

end Gsqg.Plane.RealStrip.LateSpectralLimit

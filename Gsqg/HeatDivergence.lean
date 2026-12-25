module

public import Gsqg.HeatRegularity

@[expose] public section

/-!
# Classical incompressibility of the periodic velocity kernel

Lemma 6.2(a). The Fourier identity gives vanishing divergence in each mode
for the full L¹ kernel. Here we also prove the pointwise differential
identity off the lattice, summing the translated short-time derivatives
locally and using Fourier uniqueness for the smooth tail.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff Real
namespace Gsqg.HeatDivergence
open HeatVelocity HeatSize HeatRegularity HeatGradient HeatBound FourierDeriv

variable {α : ℝ} {z v : Point}

public abbrev W : Point := (0,-1)
public abbrev N : Point := (1,0)
public abbrev E : Point := (0,1)
private theorem west : UnitDirection W := by simp [UnitDirection]
private theorem north : UnitDirection N := by simp [UnitDirection]

theorem shortPlane_zero (hα : 0 < α) (hz : z ≠ 0) :
    fderiv ℝ (shortPlane α W) z N + fderiv ℝ (shortPlane α N) z E = 0 := by
  rw [(shortPlane_derivative hα W hz).fderiv,(shortPlane_derivative hα N hz).fderiv]
  simp [N,W,E,dot_apply]
  ring

private theorem remainder_derivative (hα : 0 < α) (h1 : α < 1)
    (hv : UnitDirection v) (hz : z ∈ box) (w : Point) :
    fderiv ℝ (remainder α v) z w = ∑' j, fderiv ℝ (copy α v j) z w := by
  let A := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ Point) ℝ (fun _ ↦ w)
  have hs : Summable (fun j ↦ iteratedFDeriv ℝ 1 (copy α v j) z) :=
    (imageMajor_summable 1).of_norm_bounded (fun j ↦ copy_bound hα h1 hv 1 j z hz)
  have he := local_series_eq isOpen_ball (convex_ball _ _).isPreconnected
    (copy_smooth hα v) imageMajor_summable (copy_bound hα h1 hv) 1 hz
  have h := (congrArg A he).trans (A.map_tsum hs)
  change iteratedFDeriv ℝ 1 (remainder α v) z (fun _ ↦ w) =
    ∑' j, iteratedFDeriv ℝ 1 (copy α v j) z (fun _ ↦ w) at h
  simpa only [iteratedFDeriv_one_apply] using h

theorem remainder_zero (hα : 0 < α) (h1 : α < 1) (hz : z ∈ box) :
    fderiv ℝ (remainder α W) z N + fderiv ℝ (remainder α N) z E = 0 := by
  rw [remainder_derivative hα h1 west hz,remainder_derivative hα h1 north hz,
    ← eq_neg_iff_add_eq_zero, ← tsum_neg]
  refine tsum_congr fun j ↦ ?_
  by_cases hj : j = 0
  · have he (v : Point) : copy α v j = fun _ ↦ 0 := by funext y; simp [copy,images,hj]
    simp [he]
  have he (v : Point) : copy α v j = fun y ↦ shortPlane α v (y+lattice j) := by
    funext y
    simp [copy,images,hj]
  rw [he,he,fderiv_comp_add_right,fderiv_comp_add_right]
  exact eq_neg_of_add_eq_zero_left (shortPlane_zero hα (image_ne hz hj))

private theorem short_derivative (hα : 0 < α) (h1 : α < 1)
    (hv : UnitDirection v) (hz : z ∈ box) (hne : z ≠ 0) :
    fderiv ℝ (short α v) z = fderiv ℝ (shortPlane α v) z + fderiv ℝ (remainder α v) z := by
  have hs := (shortPlane_derivative hα v hne).differentiableAt.hasFDerivAt
  have hr := (remainder_smooth hα h1 hv).contDiffAt
    (isOpen_ball.mem_nhds hz) |>.differentiableAt (by simp)
  apply HasFDerivAt.fderiv
  refine (hs.add hr.hasFDerivAt).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds hz] with y hy
  exact short_decomposition hα h1 hv hy

theorem long_zero (hα : 0 < α) (h1 : α < 1) :
    (fun z ↦ fderiv ℝ (long α W) z N + fderiv ℝ (long α N) z E) = (0 : Field) := by
  have hs (v : Point) := (long_smooth hα h1 v).1.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)
  have hp (v : Point) := (long_smooth hα h1 v).2
  have hc := derivative_continuous (hs W) N
  have hc' := derivative_continuous (hs N) E
  refine FourierUnique.fourier_injective (hc.add hc') continuous_const ?_ (fun _ _ ↦ rfl) ?_
  · intro x k
    simp only [Gsqg.Quotient.periodic_fderiv (hp W) x k,Gsqg.Quotient.periodic_fderiv (hp N) x k]
  · intro k
    have he (v : Point) : fourier (long α v) k = longCoeff α v k :=
      Synthesis.coefficient (long_symmetric α v) (long_moments hα h1 v).summable k
    rw [fourier_add hc hc',fourier_fst (hs W) (hp W),fourier_snd (hs N) (hp N),he,he]
    simp [longCoeff,W,N,Constant.angle_apply,show fourier (0:Field) k = 0 from by simp [fourier]]
    ring

private theorem component_derivative (hα : 0 < α) (h1 : α < 1) (hv : UnitDirection v)
    (hz : z ∈ box) (hne : z ≠ 0) :
    fderiv ℝ (component α v) z = (Real.Gamma (1-α/2))⁻¹ •
      (fderiv ℝ (shortPlane α v) z + fderiv ℝ (remainder α v) z + fderiv ℝ (long α v) z) := by
  have hs := (short_smooth hα h1 hv hz hne).differentiableAt (by simp)
  have hl := (long_smooth hα h1 v).1.differentiable (by simp) z
  rw [← short_derivative hα h1 hv hz hne]
  exact ((hs.hasFDerivAt.add hl.hasFDerivAt).const_mul _).fderiv

theorem divergence_zero (hα : 0 < α) (h1 : α < 1) (hz : z ∉ range lattice) :
    divergence (kernel α) z = 0 := by
  obtain ⟨x,hx,k,rfl⟩ := Gsqg.Quotient.exists_cell z
  have hne : x ≠ 0 := by
    intro he
    exact hz ⟨k,by simp [he]⟩
  rw [TorusKernel.cell_eq,mem_closedBall_zero_iff] at hx
  have hb := box_mem (show ‖x‖ ≤ 3*π/2 by linarith [Real.pi_pos])
  change fderiv ℝ (component α W) (x+lattice k) N + fderiv ℝ (component α N) (x+lattice k) E = 0
  rw [Gsqg.Quotient.periodic_fderiv (component_periodic α W),
    Gsqg.Quotient.periodic_fderiv (component_periodic α N),
    component_derivative hα h1 west hb hne,component_derivative hα h1 north hb hne]
  have hl : fderiv ℝ (long α W) x N + fderiv ℝ (long α N) x E = 0 := congrFun (long_zero hα h1) x
  simp
  linear_combination (Real.Gamma (1-α/2))⁻¹ *
    (shortPlane_zero hα hne + remainder_zero hα h1 hb + hl)

end Gsqg.HeatDivergence

module

public import Gsqg.FirstCorrection
public import Gsqg.FirstNonlinearCut

@[expose] public section

/-!
# A periodic horizontal representative for (st:Eper)

The central chart of the regular kernel is smooth but need not itself
be globally periodic. We lift its trace via the periodic correction,
establish smoothness even at the cell boundary, then transfer the actual
multiplier and the bounds on the source back to the central chart.
-/

noncomputable section
namespace Gsqg.FirstKernelTrace
open Real Set Filter Metric MeasureTheory
open scoped Topology ContDiff ENNReal
open GevreyBump (ρ)
open HeatRegularity (box box_mem)
open FirstCorrection (kernel kernel_base)
open FirstMultiplier (coeff difference dilate Trace)
open FirstNonlinearCut (IntegerModes Bound graph energy regular rank)
open FirstIntegral (J)
open Weighted (Front)

set_option maxHeartbeats 600000

variable {α P x c : ℝ}

def profile (α x : ℝ) : ℝ := (2*π)^α * kernel α (2*π*x,0)

def slice (α P r : ℝ) : ℝ := FirstKernel.E ρ α P r 0

theorem periodic (α : ℝ) : Function.Periodic (profile α) 1 := by
  intro x
  have he : (2*π*(x+1),0) = (2*π*x,0) + lattice (1,0) := by
    simp [lattice,mul_add]
  rw [profile,profile,he,FirstCorrection.periodic]

private theorem chart (hx : x ∈ Icc (-(1/2:ℝ)) (1/2)) : (2*π*x,0) ∈ box := by
  apply box_mem
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_zero,
    abs_mul, abs_of_pos two_pi_pos, max_le_iff]
  refine ⟨(mul_le_mul_of_nonneg_left (abs_le.mpr hx) two_pi_pos.le).trans ?_,by positivity⟩
  linarith [pi_pos]

private theorem local_smooth (ha : 0 < α) (h1 : α < 1)
    (hx : x ∈ Icc (-(1/2:ℝ)) (1/2)) : ContDiffAt ℝ ∞ (profile α) x := by
  let i : ℝ → Point := fun t => (2*π*t,0)
  have hi : ContDiff ℝ ∞ i := by unfold i; fun_prop
  have hb : box ∈ 𝓝 (i x) := isOpen_ball.mem_nhds (chart hx)
  have hc := ((FirstKernel.base_smooth ha h1 GevreyBump.cutoff).contDiffAt hb).comp
    x (hi.contDiffAt (x := x))
  have he : ContDiffAt ℝ ∞ (kernel α ∘ i) x := by
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [hi.continuous.continuousAt hb] with t ht
    exact kernel_base α ha h1 ht (by
      change |(0:ℝ)| ≤ π/8
      rw [abs_zero]
      positivity)
  exact contDiffAt_const.mul he

theorem smooth (ha : 0 < α) (h1 : α < 1) : ContDiff ℝ ∞ (profile α) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨n, hn, _⟩ := existsUnique_sub_zsmul_mem_Ico (show (0:ℝ) < 1 by norm_num)
    x (-(1/2))
  have hn' : x - n • (1:ℝ) ∈ Icc (-(1/2)) (1/2) :=
    ⟨hn.1,hn.2.le.trans (by norm_num)⟩
  have hs := (local_smooth ha h1 hn').comp x
    (show ContDiffAt ℝ ∞ (fun r : ℝ => r - n • (1:ℝ)) x by fun_prop)
  have he : (profile α ∘ fun r : ℝ => r - n • (1:ℝ)) = profile α :=
    funext fun _ => (periodic α).sub_zsmul_eq n
  rwa [he] at hs

theorem center (ha : 0 < α) (h1 : α < 1) (hP : 0 < P)
    (hx : x ∈ Icc (-(P/2)) (P/2)) :
    dilate (profile α) P α x = slice α P x := by
  have ht : x/P ∈ Icc (-(1/2:ℝ)) (1/2) := by
    rw [mem_Icc, le_div_iff₀ hP, div_le_iff₀ hP]
    constructor <;> linarith [hx.1,hx.2]
  have hy : |((2*π*(x/P),0):Point).2| ≤ π/8 := by
    change |(0:ℝ)| ≤ π/8
    rw [abs_zero]
    positivity
  rw [dilate,inv_mul_eq_div,profile,kernel_base α ha h1 (chart ht) hy,
    slice,FirstKernel.scaling ρ α hP,zero_div,FirstKernel.E,div_one,mul_zero]

theorem representative (ha : 0 < α) (h1 : α < 1) :
    ∃ K : ℕ → ℝ, ∀ P > 0, Trace P α (dilate (profile α) P α) K ∧
      EqOn (dilate (profile α) P α) (slice α P) (Icc (-(P/2)) (P/2)) := by
  obtain ⟨K,hK⟩ := FirstMultiplier.trace_scaled (smooth ha h1) (periodic α) α
  exact ⟨K,fun P hP => ⟨hK P hP,fun _ => center ha h1 hP⟩⟩

theorem same_coeff (ha : 0 < α) (h1 : α < 1) (hP : 0 < P) (κ : ℝ) :
    coeff P κ (dilate (profile α) P α) = coeff P κ (slice α P) := by
  unfold coeff
  refine setIntegral_congr_fun measurableSet_Icc (fun x hx => ?_)
  simp only [center ha h1 hP hx]

theorem same_difference (ha : 0 < α) (h1 : α < 1) (hP : 0 < P) (l k : ℝ) :
    difference ρ α P l k (dilate (profile α) P α) =
      difference ρ α P l k (slice α P) := by
  rw [difference,difference,same_coeff ha h1 hP]

/-- Both the fractional modes below 1 and the high modes on the full
lattice use the **same** central slice of the physical kernel. -/
theorem cutoff (ha : 0 < α) (h1 : α < 1) (hc : 0 < c) (A : ℝ) :
    ∃ B D : ℝ, 0 < B ∧ 0 < D ∧
    ∀ᶠ L : ℝ in atTop, ∀ l ∈ Icc c A, ∀ n : ℤ,
      let N := FirstScale.waveCount α L
      let k := (n:ℝ)/N
      let P := 2*π / (l/(N:ℝ))
      let e := difference ρ α P l k (slice α P)
      min 1 |k| * ‖e‖ ≤ B * P ^ (-α) ∧
      (1 ≤ |k| → ‖e‖ ≤ D * P ^ (-1-α)) := by
  obtain ⟨B,D,hB,hD,h⟩ := FirstMultiplier.physical (smooth ha h1) (periodic α)
    TruncatedDrift.gevrey_window GevreyBump.cutoff.smooth GevreyBump.even ha h1 hc A
  refine ⟨B,D,hB,hD,?_⟩
  filter_upwards [h,eventually_ge_atTop (2:ℝ)] with L hL h2
  intro l hl n N k P e
  have hu := hc.trans_le hl.1
  have hN : 0 < N := (FirstScale.first_amplitude_pos ha h1 h2 hu).1
  have hP : 0 < P := by unfold P; positivity
  unfold e
  rw [← same_difference ha h1 hP]
  exact hL l hl n

/-- Actual source estimates with no abstract horizontal trace data. -/
theorem actual (ha : 0 < α) (h1 : α < 1)
    (F : Front) (hc : 0 < c) (A : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    ∀ᶠ L : ℝ in atTop, ∀ l ∈ Icc c A,
      let N := FirstScale.waveCount α L
      let P := 2*π / (l/(N:ℝ))
      let e := slice α P
      ∃ hP : 64 ≤ P, ∀ {I : Type*} (r : I → ℝ) (u : I → ℝ → J F),
        (IntegerModes u → graph N r u ≤ ENNReal.ofReal (M * (L^78)⁻¹) →
          Bound N r (regular ha h1 hP l u) (rank α P l e u) (ENNReal.ofReal ((L^476)⁻¹))) ∧
        (∀ Z : ℝ≥0∞, graph N r u ≤ ENNReal.ofReal (L^122) * Z →
          energy N r u ≤ ENNReal.ofReal ((L^73)⁻¹) * Z →
          Bound N r (regular ha h1 hP l u) (rank α P l e u) (ENNReal.ofReal ((L^266)⁻¹) * Z)) := by
  filter_upwards [FirstNonlinearCut.actual ha h1 F hc A hM (smooth ha h1) (periodic α)]
    with L hL
  intro l hl N P e
  obtain ⟨hp,hh⟩ := hL l hl
  have hp' : 64 ≤ P := hp
  have hP : 0 < P := by linarith
  refine ⟨hp',fun {I} r u => ?_⟩
  have hr : rank α P l e u = rank α P l (dilate (profile α) P α) u := by
    funext t k
    rw [rank,rank,same_difference ha h1 hP]
  rw [hr]
  exact hh r u

/-- Integration by parts on the entire physical lattice, including its
zero point. The horizontal order is fixed before the period is chosen. -/
theorem coeff_decay (ha : 0 < α) (h1 : α < 1) :
    ∃ K : ℕ → ℝ, ∀ P > 0, ∀ κ : ℝ, Function.Periodic (FirstMultiplier.phase κ) P →
      ∀ i : ℕ, |κ|^i * ‖coeff P κ (slice α P)‖ ≤ K i * P ^ (1-α-(i:ℝ)) := by
  obtain ⟨K,hK⟩ := representative ha h1
  refine ⟨K,fun P hP κ hk i => ?_⟩
  rw [← same_coeff ha h1 hP]
  exact (hK P hP).1.bound hP hk i

/-- For positive periods in the first-strip regime, the central chart
extends to a genuine periodic function in the horizontal variable. -/
def extension (α P r v : ℝ) : ℝ :=
  (2*π/P)^α * kernel α (2*π/P*r,2*π/P*v)

theorem periodic_extension (α : ℝ) (hP : 0 < P) (v : ℝ) :
    Function.Periodic (fun r => extension α P r v) P := by
  intro r
  have he : (2*π/P*(r+P),2*π/P*v) =
      (2*π/P*r,2*π/P*v) + lattice (1,0) := by
    simp [lattice,mul_add,div_mul_cancel₀ _ hP.ne']
  simp only [extension,he]
  rw [FirstCorrection.periodic]

private theorem zone {v : ℝ} (hp : 64 < P)
    (hr : x ∈ FirstIntegral.R P) (hv : |v| ≤ 4) :
    (2*π/P*x,2*π/P*v) ∈ box ∧ |2*π/P*v| < π/8 := by
  have hP : 0 < P := by linarith
  have hb : |2*π/P*x| ≤ π := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*π/P)]
    refine (mul_le_mul_of_nonneg_left (abs_le.mpr hr)
      (by positivity : 0 ≤ 2*π/P)).trans_eq ?_
    field_simp
  have hc : |2*π/P*v| < π/8 := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*π/P)]
    refine (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2*π/P)).trans_lt ?_
    field_simp
    linarith
  refine ⟨box_mem ?_,hc⟩
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (by linarith [pi_pos]) (by linarith [pi_pos])

theorem central {v : ℝ} (ha : 0 < α) (h1 : α < 1) (hp : 64 < P)
    (hr : x ∈ FirstIntegral.R P) (hv : |v| ≤ 4) :
    Function.uncurry (extension α P) =ᶠ[𝓝 (x,v)]
      Function.uncurry (FirstKernel.E ρ α P) := by
  obtain ⟨hz,hb⟩ := zone hp hr hv
  have hc : Continuous (fun z : Point => (2*π/P*z.1,2*π/P*z.2)) := by fun_prop
  have hd : Continuous (fun z : Point => |2*π/P*z.2|) := by fun_prop
  filter_upwards [(hc.continuousAt (x := (x,v))) (isOpen_ball.mem_nhds hz),
    (hd.continuousAt (x := (x,v))).eventually (gt_mem_nhds hb)] with z hz' hb'
  exact congrArg (fun a => (2*π/P)^α * a) (kernel_base α ha h1 hz' hb'.le)

theorem mixed_eq {v : ℝ} (ha : 0 < α) (h1 : α < 1) (hp : 64 < P)
    (hr : x ∈ FirstIntegral.R P) (hv : |v| ≤ 4) (i q : ℕ) :
    iteratedDeriv i (fun r => iteratedDeriv q (extension α P r) v) x =
      iteratedDeriv i (fun r => iteratedDeriv q (FirstKernel.E ρ α P r) v) x := by
  have he := central ha h1 hp hr hv
  rw [nhds_prod_eq] at he
  apply Filter.EventuallyEq.iteratedDeriv_eq
  have he' : ∀ᶠ z : Point in 𝓝 x ×ˢ 𝓝 v, extension α P z.1 z.2 =
      FirstKernel.E ρ α P z.1 z.2 := he
  filter_upwards [he'.curry] with r hr'
  exact Filter.EventuallyEq.iteratedDeriv_eq q (show extension α P r =ᶠ[𝓝 v]
    FirstKernel.E ρ α P r from hr')

theorem representative_point (hP : 0 < P) (x : ℝ) :
    ∃ n : ℤ, x - n • P ∈ FirstIntegral.R P := by
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico hP x (-(P/2))
  exact ⟨n,hn.1,hn.2.le.trans (by linarith)⟩

theorem extension_smooth {z : Point} (ha : 0 < α) (h1 : α < 1) (hp : 64 < P)
    (hv : |z.2| ≤ 4) :
    ContDiffAt ℝ ∞ (Function.uncurry (extension α P)) z := by
  have hP : 0 < P := by linarith
  obtain ⟨n,hn⟩ := representative_point hP z.1
  let τ (w : Point) := (w.1 - n • P,w.2)
  have hb := FirstKernel.joint_smooth ha h1 GevreyBump.cutoff hp.le (z := τ z) hn hv
  have hg : ContDiffAt ℝ ∞ (Function.uncurry (extension α P)) (τ z) :=
    hb.congr_of_eventuallyEq (central ha h1 hp hn hv)
  have hc := hg.comp z (show ContDiffAt ℝ ∞ τ z by unfold τ; fun_prop)
  have he : (Function.uncurry (extension α P)) ∘ τ = Function.uncurry (extension α P) :=
    funext fun w => (periodic_extension α hP w.2).sub_zsmul_eq n
  rwa [he] at hc

theorem extension_even {v : ℝ} (ha : 0 < α) (h1 : α < 1) (hp : 64 < P)
    (x : ℝ) (hv : |v| ≤ 4) :
    extension α P (-x) v = extension α P x v ∧
    extension α P x (-v) = extension α P x v := by
  have hP : 0 < P := by linarith
  obtain ⟨n,hn⟩ := representative_point hP x
  have hn' : -(x - n • P) ∈ FirstIntegral.R P := by
    exact abs_le.mp (by rw [abs_neg]; exact abs_le.mpr hn)
  have hv' : |-v| ≤ 4 := by rwa [abs_neg]
  have hr {r y : ℝ} (hr : r ∈ FirstIntegral.R P) (hy : |y| ≤ 4) :
      extension α P r y = FirstKernel.E ρ α P r y :=
    (central ha h1 hp hr hy).eq_of_nhds
  have hs (y : ℝ) : extension α P (x - n • P) y = extension α P x y :=
    (periodic_extension α hP y).sub_zsmul_eq n
  have ht : extension α P (-(x - n • P)) v = extension α P (-x) v := by
    rw [neg_sub,sub_eq_add_neg,add_comm]
    exact (periodic_extension α hP v).zsmul n (-x)
  rw [← ht,← hs v,← hs (-v),hr hn' hv,hr hn hv,hr hn hv']
  exact ⟨FirstKernel.horizontal_even ha h1 GevreyBump.even hp.le hn hv,
    FirstKernel.even ha h1 ρ hp.le hn hv⟩

theorem mixed_periodic (α : ℝ) (hP : 0 < P) (v : ℝ) (i q : ℕ) :
    Function.Periodic
      (iteratedDeriv i (fun r => iteratedDeriv q (extension α P r) v)) P := by
  let f (r : ℝ) := iteratedDeriv q (extension α P r) v
  have hp : Function.Periodic f P := by
    intro r
    have he : extension α P (r+P) = extension α P r :=
      funext fun y => periodic_extension α hP y r
    unfold f
    rw [he]
  have he := iteratedDeriv_comp_add_const i f P
  rw [show (fun t => f (t+P)) = f from funext hp] at he
  exact fun x => (congrFun he x).symm

/-- A bound on the central chart transfers to all horizontal coordinates,
including points identified with either endpoint of the cell. -/
theorem mixed_transfer {v : ℝ} (ha : 0 < α) (h1 : α < 1) (hp : 64 < P)
    (hv : |v| ≤ 4) (i q : ℕ) {M : ℝ}
    (hb : ∀ t ∈ FirstIntegral.R P,
      |iteratedDeriv i (fun r => iteratedDeriv q (FirstKernel.E ρ α P r) v) t| ≤ M)
    (x : ℝ) :
    |iteratedDeriv i (fun r => iteratedDeriv q (extension α P r) v) x| ≤ M := by
  have hP : 0 < P := by linarith
  obtain ⟨n,hn⟩ := representative_point hP x
  rw [← (mixed_periodic α hP v i q).sub_zsmul_eq n,mixed_eq ha h1 hp hn hv i q]
  exact hb _ hn

end Gsqg.FirstKernelTrace

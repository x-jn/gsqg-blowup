module

public import Gsqg.Plane.Core.General.Input.Velocity
public import Gsqg.Plane.Core.General.Offset.Force
public import Gsqg.Plane.Recovery.OffsetOutput
public import Gsqg.Plane.RealStrip.GeneralEarly

/-!
# From the assigned strip equation to planar comparison data

The gain in S2 concerns the self term. The two external terms are
controlled separately using the zeroth jet and the fixed support of
the younger source. This gives the velocity budget on the whole slab.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Real Metric Filter

namespace Gsqg.Plane.Core.General

open MovingFrame
open GeneralInputs (Params Valid)
open Compactness (box)
open StripSource (region)
open ComparisonField (PlaneBound)
open ComparisonAssembly (supRate)

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {s : Params} {u : RealStrip.Datum s} {M : ℝ → Mat} {b : ℝ → ℝ}
  {F : Frame s.T M} {V : s.I → Point → Point} {θ : s.I → Field} {K Cw : ℝ}
  {W : Path} {q₀ : Field}

def stripAllowance (s : Params) (K : ℝ) : ℝ :=
  s.CV * s.D ^ (-s.α / 2) + exp (-(s.c₁ * s.L)) * ComparisonFlux.stripConst s.α K

theorem stripAllowance_eq (s : Params) {c B : ℝ} {n : ℕ}
    (hc : s.c₁ = c/2) (hl : s.l = Scales.L B n) (K : ℝ) :
    stripAllowance s K = ComparisonField.allowance s.α c s.CV K B n := by
  rw [stripAllowance,ComparisonField.allowance,Params.L,Params.D,hc,hl,neg_mul]
  rfl

theorem stripExternal_bound (u : RealStrip.Datum s) (hs : Valid s)
    (hK : PlaneBound s.α K) (t : s.I) (z : Point) (hz : z ∈ box s.R) :
    ‖stripExternal u t z‖ ≤ stripAllowance s K := by
  have hv := (Kernel.norm_le_radius _).trans (RealStrip.coord_bound (u.p t) [] z hz)
  simp only [Compactness.fieldBounds,List.length_nil,Nat.zero_add,Nat.factorial_zero,
    Nat.cast_one,one_pow,mul_one,pow_zero,div_one,pow_one] at hv
  have hr := rough_velocity_bound hK hs.hg' (u.rough t) z
  rw [stripExternal,stripAllowance,mul_comm s.CV]
  exact (norm_add_le _ _).trans (add_le_add hv hr)

theorem stripVelocity_vertical (u : RealStrip.Datum s) (hs : Valid s)
    (hK : PlaneBound s.α K) (hR : 1 ≤ s.R)
    (hself : Continuous fun p : s.I × Point => stripSelf u W p.1 p.2)
    (t : s.I) (z : Point) (hx : |z.1| ≤ s.R/2) (hy : |z.2| ≤ 1/2) :
    |(stripVelocity u W t z).2| ≤ supRate s.R (stripSelf u W) t + stripAllowance s K := by
  have hz : z ∈ box s.R := by
    rw [mem_closedBall_zero_iff,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le (by linarith only [hR,hx]) (by linarith only [hR,hy])
  have he := stripExternal_bound u hs hK t z hz
  have hw := (ComparisonAssembly.supRate_control (U := stripSelf u W) hs.time.le hself
    s.R).2 _ t.property z hx hy
  rw [stripVelocity_at,Prod.snd_add,add_comm (supRate _ _ _)]
  exact (abs_add_le _ _).trans (add_le_add ((norm_snd_le _).trans he) hw)

namespace InputReads

/-- Recover S1 through S3 on the physical frame. The initial slice
is matched after translation. The transport statement and gradient
estimates remain in the ordinary strip chart. -/
def output {c : ℝ → Point} {V₀ V₁ : Velocity} {q : Field}
    {m j : ℕ} {B C : ℕ → ℝ}
    (h : InputReads u M b F V θ) (hs : Valid s)
    (hK : PlaneBound s.α K)
    (hext : s.T * stripAllowance s K ≤ s.γ/8)
    (hQ : 2 ≤ s.Q) (hC : 2 ≤ Cw)
    (hresult : RealStrip.GeneralEarly.Result u.frame s.α s.CM s.l s.Hp s.γ s.w
      (fun r => RealStrip.coord (u.p r) []) u.θ V₀ V₁ W q₀ m B)
    (hmoved : RealStrip.StripMollify.S3 s.R s.w s.M j C (fun z => W 0 (z + c 0)) q) :
    Recovery.Offset.Output F s.R s.w s.M s.Q Cw s.γ c q W (stripVelocity u W) := by
  have hw := hresult.smooth
  have hb := hresult.profile.range
  have hv := stripSelf_continuous hs u hw.continuousOn hb
  have hself := ComparisonAssembly.supRate_control (U := stripSelf u W) hs.time.le hv s.R
  have hR : 1 ≤ s.R := by
    have hα := hs.alpha
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity))
      (one_le_pow₀ ((by norm_num : (1:ℝ) ≤ 2).trans hQ))
  have hzero : |(0 : Point).1| ≤ s.R/2 := by
    change |(0:ℝ)| ≤ _
    rw [abs_zero]
    exact half_pos s.R_pos |>.le
  refine ⟨hw.continuousOn,hb,
    (fun _ ht z hz => hresult.profile.plateau _ ht z (hz.trans (by norm_num))),
    (fun _ ht z hz => hresult.profile.support _ ht z
      ((by norm_num : (115/100:ℝ) ≤ 5/4).trans hz)),
    hmoved.center_error,?_,?_,?_,supRate s.R (stripSelf u W),stripAllowance s K,?_,?_,
    hself.1,hresult.integral,hext,fun r hr => stripVelocity_vertical u hs hK hR hv ⟨r,hr⟩⟩
  · intro r hr z
    exact (hw.differentiableOn one_ne_zero (r,z) ⟨Ioo_subset_Icc_self hr,trivial⟩).differentiableAt
      (prod_mem_nhds (Icc_mem_nhds hr.1 hr.2) univ_mem)
  · intro r hr z hz
    have ht : r ∈ s.I := Ioo_subset_Icc_self hr
    have h' := hresult.residual ⟨r,ht⟩ z hz
    rw [ComparisonResidual.slab,fderivWithin_of_mem_nhds
      (prod_mem_nhds (Icc_mem_nhds hr.1 hr.2) univ_mem),h.drift ht] at h'
    have he : stripVelocity u W r z = _ := stripVelocity_general u W ⟨r,ht⟩ z
    rw [he]
    exact h'
  · exact fun r hr z => ComparisonAssembly.gradient_bound hQ hC
      (hresult.profile.gradient r (Ioo_subset_Icc_self hr) z)
  · exact fun r hr => (abs_nonneg _).trans (hself.2 r hr 0 hzero (by norm_num))
  · exact (norm_nonneg _).trans
      (stripExternal_bound u hs hK ⟨0,left_mem_Icc.mpr hs.time.le⟩ 0
        (mem_closedBall_zero_iff.mpr (by rw [norm_zero]; exact (mul_pos two_pos s.R_pos).le)))

end InputReads
end Gsqg.Plane.Core.General

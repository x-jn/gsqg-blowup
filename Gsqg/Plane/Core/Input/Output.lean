module

public import Gsqg.Plane.Core.Input.Velocity

/-!
# From the assigned strip equation to planar comparison data

The gain in S2 concerns the self term. The two external terms are
controlled separately using the zeroth jet and the fixed support of
the younger source. This gives the velocity budget on the whole slab.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Real Metric Filter

namespace Gsqg.Plane.Core

open MovingFrame
open GeneralInputs (Params Valid)
open Compactness (box)
open StripSource (region)
open ComparisonField (PlaneBound)
open ComparisonAssembly (supRate)

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {s : Params} {u : GeneralInputs.Datum s} {M : ℝ → Mat} {b : ℝ → ℝ}
  {F : Frame s.T M} {V : s.I → Point → Point} {θ : s.I → Field} {K Cw : ℝ}
  {W : Path} {q₀ : Field}

def stripAllowance (s : Params) (K : ℝ) : ℝ :=
  s.CV * s.D ^ (-s.α / 2) + exp (-(s.c₁ * s.L)) * ComparisonFlux.stripConst s.α K

theorem stripAllowance_eq (s : Params) {c B : ℝ} {n : ℕ}
    (hc : s.c₁ = c/2) (hl : s.l = Scales.L B n) (K : ℝ) :
    stripAllowance s K = ComparisonField.allowance s.α c s.CV K B n := by
  rw [stripAllowance,ComparisonField.allowance,Params.L,Params.D,hc,hl,neg_mul]
  rfl

namespace InputReads

theorem external_bound (h : InputReads u M b F V θ) (hs : Valid s)
    (hK : PlaneBound s.α K) (hθ : Continuous θ.uncurry)
    (hθb : ∀ t z, |θ t z| ≤ exp (-(s.c₁*s.L))) (t : s.I) (z : Point) (hz : z ∈ box s.R) :
    ‖stripExternal u t z‖ ≤ stripAllowance s K := by
  have hv := (Kernel.norm_le_radius _).trans (StripProjection.coord_bound (u.p t) [] z hz)
  simp only [Compactness.fieldBounds,List.length_nil,Nat.zero_add,Nat.factorial_zero,
    Nat.cast_one,one_pow,mul_one,pow_zero,div_one,pow_one] at hv
  have hr := ComparisonField.rough_bound (R := s.R) hK hθ hs.hg' hθb t z
  rw [stripExternal,h.convolve,stripAllowance,mul_comm s.CV]
  exact (norm_add_le _ _).trans (add_le_add hv hr)

theorem external_continuous (h : InputReads u M b F V θ) (hs : Valid s)
    (hK : PlaneBound s.α K) (hθ : Continuous θ.uncurry)
    (hθb : ∀ t z, |θ t z| ≤ exp (-(s.c₁*s.L))) :
    Continuous fun p : s.I × box s.R => stripExternal u p.1 p.2 := by
  have hrough := ComparisonField.rough_cont hK hθ hs.hg' hθb s.R
  have hv := hrough.comp
    (show Continuous fun p : s.I × box s.R => (p.1,p.2.val) from
      continuous_fst.prodMk continuous_snd.subtypeVal)
  exact ((stripField_continuous u).add hv).congr fun p => by
    rw [stripExternal,h.convolve]
    rfl

theorem local_continuous (h : InputReads u M b F V θ) (hs : Valid s)
    (hK : PlaneBound s.α K) (hθ : Continuous θ.uncurry)
    (hθb : ∀ t z, |θ t z| ≤ exp (-(s.c₁*s.L)))
    (hself : Continuous fun p : s.I × Point => stripSelf u W p.1 p.2) :
    ContinuousOn (stripVelocity u W).uncurry (s.I ×ˢ {y : Point | ‖y‖ ≤ s.R/2}) := by
  let Y : Set (ℝ × Point) := s.I ×ˢ {z : Point | ‖z‖ ≤ s.R/2}
  let t : Y → s.I := fun p => ⟨p.val.1,p.property.1⟩
  let z : Y → Point := fun p => p.val.2
  have ht : Continuous t := continuous_subtypeVal.fst.subtype_mk _
  have hz : Continuous z := continuous_subtypeVal.snd
  have hbox (p : Y) : z p ∈ box s.R :=
    mem_closedBall_zero_iff.mpr ((show ‖z p‖ ≤ s.R/2 from p.property.2).trans
      (by linarith only [s.R_pos]))
  have he := (h.external_continuous hs hK hθ hθb).comp (ht.prodMk (hz.subtype_mk hbox))
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact (he.add (hself.comp (ht.prodMk hz))).congr fun p =>
    (stripVelocity_at u W (t p) (z p)).symm

theorem vertical (h : InputReads u M b F V θ) (hs : Valid s)
    (hK : PlaneBound s.α K) (hθ : Continuous θ.uncurry)
    (hθb : ∀ t z, |θ t z| ≤ exp (-(s.c₁*s.L))) (hR : 1 ≤ s.R)
    (hself : Continuous fun p : s.I × Point => stripSelf u W p.1 p.2)
    (t : s.I) (z : Point) (hx : |z.1| ≤ s.R/2) (hy : |z.2| ≤ 1/2) :
    |(stripVelocity u W t z).2| ≤ supRate s.R (stripSelf u W) t + stripAllowance s K := by
  have hz : z ∈ box s.R := by
    rw [mem_closedBall_zero_iff,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le (by linarith only [hR,hx]) (by linarith only [hR,hy])
  have he := h.external_bound hs hK hθ hθb t z hz
  have hw := (ComparisonAssembly.supRate_control (U := stripSelf u W) hs.time.le hself
    s.R).2 _ t.property z hx hy
  rw [stripVelocity_at,Prod.snd_add,add_comm (supRate _ _ _)]
  exact (abs_add_le _ _).trans (add_le_add ((norm_snd_le _).trans he) hw)

/-- The complete S1–S3 comparison input, using only the ordinary-strip
frame on its own domain and the physical frame on the output side. -/
def of_closed (h : InputReads u M b F V θ) (hs : Valid s)
    (hK : PlaneBound s.α K) (hθ : Continuous θ.uncurry)
    (hθb : ∀ t z, |θ t z| ≤ exp (-(s.c₁*s.L)))
    (hext : s.T * stripAllowance s K ≤ s.γ/8)
    (hQ : 2 ≤ s.Q) (hC : 2 ≤ Cw)
    (hw : ContDiffOn ℝ 1 W.uncurry (s.I ×ˢ (univ : Set Point)))
    (hb : ∀ r ∈ s.I, ∀ z, W r z ∈ Icc (0:ℝ) 1)
    (hp : ∀ r ∈ s.I, ∀ z : Point, |z.2| ≤ 3/4 → W r z = 1)
    (hu : ∀ r ∈ s.I, ∀ z : Point, 5/4 ≤ |z.2| → W r z = 0)
    (hg : ∀ r ∈ s.I, ∀ z : Point, gradSize (W r) z ≤ s.Q)
    (he : ∀ t : s.I, ∀ z : Point, |z.1| ≤ s.R / 2 →
      |fderivWithin ℝ W.uncurry (s.I ×ˢ (univ : Set Point)) (t.val,z)
        (1,u.frame.drift t z + stripVelocity u W t z)| ≤ exp (-2*s.M))
    (h₂ : (∫ r in (0:ℝ)..s.T, supRate s.R (stripSelf u W) r) ≤ s.γ/8)
    (h₃ : ∀ y : Point, |y.1| ≤ s.R / 2 * s.w → |q₀ y - W 0 (s.w⁻¹ • y)| ≤ exp (-2*s.M)) :
    ComparisonData.Output F s.R s.w s.M s.Q Cw s.γ q₀ W (stripVelocity u W) := by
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
  refine ⟨0,left_mem_Icc.mpr hs.time.le,hw.continuousOn,h.local_continuous hs hK hθ hθb hv,
    hb,hp,hu,h₃,?_,?_,?_,supRate s.R (stripSelf u W),stripAllowance s K,?_,?_,hself.1,h₂,
    hext,fun r hr => h.vertical hs hK hθ hθb hR hv ⟨r,hr⟩⟩
  · intro r hr _ z
    exact (hw.differentiableOn one_ne_zero (r,z) ⟨Ioo_subset_Icc_self hr,trivial⟩).differentiableAt
      (prod_mem_nhds (Icc_mem_nhds hr.1 hr.2) univ_mem)
  · intro r hr _ z hz
    have h' := he ⟨r,Ioo_subset_Icc_self hr⟩ z hz
    rw [fderivWithin_of_mem_nhds (prod_mem_nhds (Icc_mem_nhds hr.1 hr.2) univ_mem),
      h.drift (Ioo_subset_Icc_self hr)] at h'
    exact h'
  · exact fun r hr _ z => ComparisonAssembly.gradient_bound hQ hC
      (hg r (Ioo_subset_Icc_self hr) z)
  · exact fun r hr => (abs_nonneg _).trans (hself.2 r hr 0 hzero (by norm_num))
  · exact (norm_nonneg _).trans
      (h.external_bound hs hK hθ hθb ⟨0,left_mem_Icc.mpr hs.time.le⟩ 0
        (mem_closedBall_zero_iff.mpr (by rw [norm_zero]; exact (mul_pos two_pos s.R_pos).le)))

end InputReads
end Gsqg.Plane.Core

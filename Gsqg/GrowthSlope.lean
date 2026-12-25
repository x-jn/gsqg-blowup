module

public import Gsqg.GrowthShift
public import Gsqg.FrozenBranch
public import Gsqg.ModeSmooth

@[expose] public section

/-!
# Joint regularity and slope bounds for the growing mode

Lemma 2.7(ii)-(iii). All partial derivatives below refer to an analytic
continuation through the shear boundary B = 0. The continuation agrees
with the physical solution of the spectral equations at every unstable
point. No differentiability is asserted for the clipped rate at threshold.
-/

noncomputable section
open scoped InnerProductSpace Topology ContDiff BoundedContinuousFunction
open Filter Set MeasureTheory
open Gsqg.Coercivity Gsqg.Dispersion Gsqg.CriticalBand Gsqg.CriticalWindow
open Gsqg.Weighted Gsqg.WeightedBlock Gsqg.FrozenParam Gsqg.FrozenKernel

namespace Gsqg.GrowthSlope

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {K D : E →L[ℂ] E} {u : E} {a b : ℝ}

/-- Existence of the selected pencil root from an open family of
inequalities, without requiring symmetry-breaking parameter restrictions. -/
theorem of_negative (hu : ‖u‖ = 1) (hk : IsSelfAdjoint K) (hd : IsSelfAdjoint D)
    (ha : 0 < a) (hl : ∀ v, a * ‖v‖ ^ 2 ≤ form K v)
    (hb : 0 < b) (hg : Gap D (innerSL ℂ u) b)
    (hm : sInf (spectrum ℝ D) < 0) : Root K D u (value K D u) := by
  have hp : 0 ≤ K := by
    rw [StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) K hk]
    intro x hx
    exact ha.le.trans (((le_inf_iff hu hk).mpr hl).trans
      (csInf_le (spectrum.isCompact ℝ K).bddBelow hx))
  have he := mt (le_inf_iff hu hd).mpr hm.not_ge
  push Not at he
  obtain ⟨v,hv⟩ := he
  rw [zero_mul] at hv
  have hs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hd
  obtain ⟨t,_,ht,hts,_⟩ := congruence_unstable hp ha hl hs hg hb hv
  have hr := root_of_spectrum hp ha hl hs hg hb (neg_nonneg.mpr ht.le) (by rwa [neg_neg])
  rw [hr.eq_value]
  exact hr

/-- The gap and strict positivity persist by operator-norm continuity.
This is also used at points with B = 0, before restricting to B ≥ 0. -/
theorem nearby {X : Type*} [NormedAddCommGroup X] {k d : X → E →L[ℂ] E} {x : X}
    (hu : ‖u‖ = 1) (hk : ContinuousAt k x) (hd : ContinuousAt d x)
    (hks : ∀ᶠ y in 𝓝 x, IsSelfAdjoint (k y)) (hds : ∀ᶠ y in 𝓝 x, IsSelfAdjoint (d y))
    (ha : 0 < a) (hl : ∀ v, a * ‖v‖ ^ 2 ≤ form (k x) v)
    (hb : 0 < b) (hg : Gap (d x) (innerSL ℂ u) b)
    (hm : FrozenBranch.bottom (d x) < 0) :
    ∀ᶠ y in 𝓝 x, Root (k y) (d y) u (value (k y) (d y) u) := by
  have ht := FrozenBranch.bottom_continuousAt hu hds hd
  filter_upwards [hks,hds,ht.eventually (gt_mem_nhds hm),
    Metric.tendsto_nhds.mp hk.tendsto a ha, Metric.tendsto_nhds.mp hd.tendsto b hb]
    with y hy hy' hm' ha' hb'
  rw [dist_comm,dist_eq_norm] at ha' hb'
  refine of_negative hu hy hy' (sub_pos.mpr ha') ?_ (sub_pos.mpr hb') ?_ hm'
  · intro v
    linarith only [variation (k x) (k y) v,hl v]
  · intro v hv
    linarith only [variation (d x) (d y) v,hg v hv]

theorem calculated {k d : ℝ → E →L[ℂ] E} {q : ℝ → ℝ} {x : ℝ}
    (hk : AnalyticAt ℝ k x) (hd : AnalyticAt ℝ d x)
    (h : ∀ᶠ y in 𝓝 x, Root (k y) (d y) u (q y))
    (hk' : HasDerivAt k K x) (hd' : HasDerivAt d D x) :
    let p := pair (k x) (d x) u (q x)
    deriv q x = q x * form K p.2 - form D p.1 := by
  have he := root_derivative hk hd h
  rw [hk'.deriv,hd'.deriv] at he
  exact he

end Abstract

variable {F : Front} {α B x R c C : ℝ}

/-- The signed parameter family in a full neighborhood of an unstable
point, extended by the pencil selection elsewhere. -/
def energy (F : Front) (ha : 0 < α) (h1 : α < 1) (p : ℝ × ℝ) :=
  value (family F ha h1 (-1) p) (family F ha h1 1 p) (profile F)

def mode (F : Front) (ha : 0 < α) (h1 : α < 1) (p : ℝ × ℝ) :=
  pair (family F ha h1 (-1) p) (family F ha h1 1 p) (profile F) (energy F ha h1 p)

def shearSlope (F : Front) (ha : 0 < α) (h1 : α < 1) (x B : ℝ) :=
  deriv (fun b => energy F ha h1 (x,b)) B

def freqSlope (F : Front) (ha : 0 < α) (h1 : α < 1) (x B : ℝ) :=
  deriv (fun y => energy F ha h1 (y,B)) x

theorem K_self (F : Front) (ha : 0 < α) (h1 : α < 1) {p : ℝ × ℝ} (hk : 0 < p.1) :
    IsSelfAdjoint (family F ha h1 (-1) p) := by
  rw [family, ← mult_decomposition,
    kernelMap_physical (ha := ha) (h1 := h1) (hb := le_rfl) F (-1) hk]
  exact difference_selfAdjoint F _ _ (real_symmetry F _ (kernel_symmetric F _ _))

section Local
variable (F : Front) (r : Regime)

theorem energy_physical : energy F r.hα r.h1 (r.κ,r.B) = square F (physical r) := by
  rw [energy,family_physical,family_physical]
  rfl

theorem mode_physical : mode F r.hα r.h1 (r.κ,r.B) = modes F (physical r) := by
  rw [mode,energy_physical,family_physical,family_physical]
  rfl

variable (h : Thin r.α F) (hm : m F (physical r) < 0)

include h hm

theorem active :
    ∀ᶠ p in 𝓝 (r.κ,r.B), Root (family F r.hα r.h1 (-1) p)
      (family F r.hα r.h1 1 p) (profile F) (energy F r.hα r.h1 p) := by
  obtain ⟨_,_,_,_,hu⟩ := uniform_bounds r.hα r.h1
  have ht := hu F (h.small r.hα r.h1) r rfl
  have hg : 0 < 3*d₀ r.α*(1+r.B) := by have := ht.hd; have := r.hB; positivity
  apply nearby (unit F) (family_analytic F r.hα r.h1 (-1) (p := (r.κ,r.B)) r.hk).continuousAt
    (family_analytic F r.hα r.h1 1 (p := (r.κ,r.B)) r.hk).continuousAt _
    (FrozenBranch.family_sa_near F r.hα r.h1 r.hk)
    (mul_pos ht.hc (θ_pos (physical r))) _ hg
  · rw [family_physical]
    exact D_gap F _ ht
  · rw [family_physical]
    exact hm
  · filter_upwards [(continuous_fst.tendsto (r.κ,r.B)).eventually (lt_mem_nhds r.hk)] with p hp
    exact K_self F r.hα r.h1 hp
  · rw [family_physical]
    exact WeightedBlock.K_lower F _ ht

/-- Joint real analyticity of τ², ξ and η. -/
theorem joint :
    AnalyticAt ℝ (energy F r.hα r.h1) (r.κ,r.B) ∧
      AnalyticAt ℝ (mode F r.hα r.h1) (r.κ,r.B) := by
  have hk := family_analytic F r.hα r.h1 (-1) (p := (r.κ,r.B)) r.hk
  have hd := family_analytic F r.hα r.h1 1 (p := (r.κ,r.B)) r.hk
  have ht := active F r h hm
  have hq := analytic_root (q := energy F r.hα r.h1) hk hd ht
  exact ⟨hq,analytic_pair hk hd hq ht.self_of_nhds⟩

/-- Both partial derivatives use the same normalized mode as 2.5. -/
theorem derivatives :
    let P := physical r
    let p := modes F P
    shearSlope F r.hα r.h1 r.κ r.B = square F P * form (shear F) p.2 - form (shear F) p.1 ∧
    freqSlope F r.hα r.h1 r.κ r.B =
      square F P * form (kernelMap F (-1) (slope r.α r.κ)) p.2 -
        form (kernelMap F 1 (slope r.α r.κ)) p.1 := by
  have hk := family_analytic F r.hα r.h1 (-1) (p := (r.κ,r.B)) r.hk
  have hd := family_analytic F r.hα r.h1 1 (p := (r.κ,r.B)) r.hk
  have ht := active F r h hm
  have hb : AnalyticAt ℝ (fun b => (r.κ,b)) r.B := analyticAt_const.prod analyticAt_id
  have hx : AnalyticAt ℝ (fun x => (x,r.B)) r.κ := analyticAt_id.prod analyticAt_const
  constructor
  · have he := calculated (q := fun b => energy F r.hα r.h1 (r.κ,b)) (u := profile F)
      (hk.comp (f := fun b => (r.κ,b)) hb) (hd.comp (f := fun b => (r.κ,b)) hb)
      (hb.continuousAt.eventually ht)
      (family_deriv_shear F r.hα r.h1 (-1) r.κ r.B)
      (family_deriv_shear F r.hα r.h1 1 r.κ r.B)
    simp only [Function.comp_def,energy_physical,family_physical] at he
    exact he
  · have he := calculated (q := fun x => energy F r.hα r.h1 (x,r.B)) (u := profile F)
      (hk.comp (f := fun x => (x,r.B)) hx) (hd.comp (f := fun x => (x,r.B)) hx)
      (hx.continuousAt.eventually ht)
      (family_deriv_freq F r.hα r.h1 (-1) r.B r.hk)
      (family_deriv_freq F r.hα r.h1 1 r.B r.hk)
    simp only [Function.comp_def,energy_physical,family_physical] at he
    exact he

/-- The coordinate factors y in the shear identity are integrated
against the weighted Hilbert-space measure. -/
theorem shear_integral :
    let P := physical r
    let p := modes F P
    shearSlope F r.hα r.h1 r.κ r.B = square F P * (∫ y, y * ‖p.2 y‖ ^ 2 ∂μ F) -
      ∫ y, y * ‖p.1 y‖ ^ 2 ∂μ F := by
  dsimp only
  rw [(derivatives F r h hm).1,shear,mult_form,mult_form]
  rfl

end Local

/-- The unscaled ξ term has order ϑ, while the scaled η term has
order |m|. Keeping the same mode in both inequalities fixes the phase. -/
structure Size (F : Front) (P : Data) (c C : ℝ) : Prop where
  positive : Nonnegative F (modes F P).1
  overlap : c/4 * θ P ≤ ModeScale.amp F (modes F P).1 ^ 2
  amp : ModeScale.amp F (modes F P).1 ^ 2 ≤ C * θ P
  width : c/4 * θ P ≤ ‖(modes F P).1‖ ^ 2 ∧ ‖(modes F P).1‖ ^ 2 ≤ 4*C * θ P
  height : c/(4*C) * |m F P| ≤ square F P * ‖(modes F P).2‖ ^ 2 ∧
    square F P * ‖(modes F P).2‖ ^ 2 ≤ 2*C/c * |m F P|

theorem size_of_estimates (F : Front) (P : Data) {z δ N : ℝ}
    (hc : 0 < c) (hC : 0 < C)
    (hs : ModeScale.Sizes F P (modes F P) c C z δ)
    (hr : ModeSmooth.Representatives F P (Real.sqrt (square F P)) (modes F P) N δ)
    (hq : c * |m F P| * θ P ≤ square F P ∧ square F P ≤ 2*C * |m F P| * θ P) :
    Size F P c C := by
  have hθ := θ_pos P
  have hlo := pow_le_pow_left₀ (by positivity) hs.lower 2
  have hhi := pow_le_pow_left₀ hs.pos.le hs.upper 2
  rw [mul_pow,div_pow,Real.sq_sqrt hc.le,Real.sq_sqrt hθ.le] at hlo
  rw [mul_pow,Real.sq_sqrt hC.le,Real.sq_sqrt hθ.le] at hhi
  norm_num at hlo
  refine ⟨?_,hlo,hhi,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · filter_upwards [hr.represents₁,ae_pos F,ae_plus F] with x hx hp hx'
    rw [hx,Complex.ofReal_re,Complex.ofReal_im]
    exact ⟨(mul_pos hp.2 (hr.positive x hx')).le,rfl⟩
  · exact hlo.trans (pow_le_pow_left₀ hs.pos.le hs.width.1 2)
  · have ht := pow_le_pow_left₀ (norm_nonneg _) hs.width.2 2
    rw [mul_pow] at ht
    linarith only [ht,hhi]
  · have hh := hs.reciprocal.trans (mul_le_mul_of_nonneg_right hs.height.1
      (Real.sqrt_nonneg _))
    have ht := pow_le_pow_left₀ (by positivity) hh 2
    rw [div_pow,one_pow,mul_pow,Real.sq_sqrt hC.le,mul_pow,Real.sq_sqrt hθ.le] at ht
    rw [show (2:ℝ)^2 = 4 by norm_num, div_le_iff₀ (by positivity)] at ht
    apply le_trans _ (mul_le_mul_of_nonneg_right hq.1 (sq_nonneg _))
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ c*|m F P| by positivity)]
  · have ht := pow_le_pow_left₀ (by positivity) hs.height.2 2
    rw [mul_pow,Real.sq_sqrt hθ.le,div_pow,one_pow,Real.sq_sqrt hc.le] at ht
    rw [le_div_iff₀ hc] at ht
    apply le_trans (mul_le_mul_of_nonneg_right hq.2 (sq_nonneg _))
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*C*|m F P| by positivity)]

/-- The normalized mode in the smooth estimates and the analytically
selected mode have the same positive growth parameter. -/
theorem align (F : Front) (P : Data) {d a b τ : ℝ}
    (hd : 0 < d) (ha : 0 < a) (hc : 0 < c)
    (hs : Unstable F P d a b (Real.sqrt (square F P))) (ht : Unstable F P d c C τ) :
    τ = Real.sqrt (square F P) := by
  have hg (u : ℝ) (hu : 0 < u) : -τ^2 < 3*d*(1+P.B)*(u*θ P) := by
    have := θ_pos P
    have := P.hB
    exact (neg_nonpos.mpr (sq_nonneg τ)).trans_lt (by positivity)
  have he := (hs.low_spectrum _ (hg a ha)).mp ((ht.low_spectrum _ (hg c hc)).mpr rfl)
  exact (sq_eq_sq₀ ht.positive.le hs.positive.le).mp (neg_injective he)

/-- All constants and a common thickness for all unstable physical data. -/
theorem sizes (ha : 0 < α) (h1 : α < 1) :
    ∃ c C ε : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε ∧ ε ≤ 1/4 ∧
    ∀ F : Front, F.ε ≤ ε → Thin α F ∧ ∀ r : Regime, r.α = α →
      m F (physical r) < 0 → Size F (physical r) c C := by
  obtain ⟨c,C,k,L,N,ε,hc,hC,_,_,_,hε,hε',he⟩ := ModeSmooth.physical_representatives ha h1
  obtain ⟨η,hη,_,hη'⟩ := ModeScale.choose_thickness (α := α) h1
    (div_pos (d₀_pos ha h1) (by norm_num : (0:ℝ)<8))
  obtain ⟨a,b,ha',_,hu⟩ := uniform_bounds ha h1
  refine ⟨c,C,min ε η,hc,hC,lt_min hε hη,(min_le_left ..).trans hε',?_⟩
  intro F hf
  have hh : Thin α F := by
    unfold Thin
    linarith only [hη' F.ε ⟨F.small.1,hf.trans (min_le_right ..)⟩]
  refine ⟨hh,?_⟩
  intro r hr hm
  obtain ⟨τ,ht,hp⟩ := he F (hf.trans (min_le_left ..)) r hr hm
  obtain ⟨_,hpos,hs,hv⟩ := front_root (hu F (hh.small ha h1) r hr) hm
  have hτ := align F (physical r) (d₀_pos ha h1) ha' hc hs ht
  rw [hτ] at ht hp
  obtain ⟨hest,hrep⟩ := hp _ hv
  have hlo := ht.lower
  have hhi := ht.upper
  rw [Real.sq_sqrt hpos.le] at hlo hhi
  exact size_of_estimates F _ hc hC hest.sizes hrep ⟨hlo,hhi⟩

/-- The K derivative is estimated in operator norm. The D derivative
will be tested on the positive ξ component. -/
theorem K_variation (F : Front) (h1 : α < 1) (hx : 0 < x) (v : H F) :
    |form (kernelMap F (-1) (slope α x)) v| ≤
      2 * (frequencyConstant α 0 * x ^ (α-2)) * ‖v‖^2 := by
  have hs : ‖slope α x‖ ≤ frequencyConstant α 0 * x ^ (α-2) := by
    apply (BoundedContinuousFunction.norm_le
      (mul_pos (frequencyConstant_pos h1 _) (Real.rpow_pos_of_pos hx _)).le).mpr
    intro y
    rw [slope_apply h1 hx, Real.norm_of_nonneg (G_frequency_upper h1 hx y).1.le]
    exact (G_frequency_upper h1 hx y).2
  let T := kernelMap F (-1) (slope α x)
  have hn : ‖T‖ ≤ 2 * (frequencyConstant α 0 * x ^ (α-2)) := by
    apply ((kernelMap F (-1)).le_opNorm _).trans
    exact mul_le_mul (by have ht := kernelMap_bound F (-1); norm_num at ht; exact ht) hs (norm_nonneg _) zero_le_two
  apply le_trans _ (mul_le_mul_of_nonneg_right hn (sq_nonneg ‖v‖))
  have hlo := variation 0 T v
  have hhi := variation T 0 v
  rw [zero_sub,norm_neg,show form 0 v = 0 by simp [form],zero_sub] at hlo
  rw [sub_zero,show form 0 v = 0 by simp [form],sub_zero] at hhi
  exact abs_le.mpr ⟨neg_le.mp hlo,hhi⟩

theorem D_variation (F : Front) (h1 : α < 1) (hx : 0 < x) (hr : x ≤ R)
    (v : H F) (hv : Nonnegative F v) :
    2 * (frequencyConstant α (3*R) * x ^ (α-2)) * ModeScale.amp F v ^ 2 ≤
      form (kernelMap F 1 (slope α x)) v ∧
    form (kernelMap F 1 (slope α x)) v ≤
      2 * (frequencyConstant α 0 * x ^ (α-2)) * ModeScale.amp F v ^ 2 := by
  rw [kernelMap_apply]
  exact form_comparison F _ (fun _ hy _ hz => by
    simpa only [liftKernel,Complex.ofReal_re,one_mul] using slope_bounds F h1 hx hr hy hz) v hv

def small (α c C R : ℝ) :=
  min (3/4 * (c/(4*C))) (min (3/4 * (c/4)) (2 * frequencyConstant α (3*R) * (c/4)))

def large (α c C : ℝ) :=
  max (5*C) (max (5/4 * (2*C/c))
    (max (2 * frequencyConstant α 0 * (2*C/c)) (2 * frequencyConstant α 0 * C)))

theorem small_pos (h1 : α < 1) (hc : 0 < c) (hC : 0 < C) (R : ℝ) :
    0 < small α c C R := by
  have := frequencyConstant_pos h1 (3*R)
  unfold small
  positivity

theorem large_pos (α c : ℝ) (hC : 0 < C) : 0 < large α c C :=
  lt_max_of_lt_left (by positivity)

/-- Both partial derivatives are controlled by the same two energies.
The factor κ^(α−2) is useful away from the upper endpoint as well. -/
structure Estimates (F : Front) (r : Regime) (a A : ℝ) : Prop where
  shear :
    a * |m F (physical r)| - A * θ (physical r) ≤ shearSlope F r.hα r.h1 r.κ r.B ∧
    shearSlope F r.hα r.h1 r.κ r.B ≤ A * |m F (physical r)| - a * θ (physical r)
  frequency :
    -(A * (|m F (physical r)| + θ (physical r)) * r.κ ^ (r.α-2)) ≤
      freqSlope F r.hα r.h1 r.κ r.B ∧
    freqSlope F r.hα r.h1 r.κ r.B ≤
      (A * |m F (physical r)| - a * θ (physical r)) * r.κ ^ (r.α-2)

theorem estimates (F : Front) (r : Regime) (h : Thin r.α F) (hm : m F (physical r) < 0)
    (hs : Size F (physical r) c C) (hr : r.κ ≤ R) :
    Estimates F r (small r.α c C R) (large r.α c C) := by
  let P := physical r
  let p := modes F P
  let q := square F P
  let d := r.κ ^ (r.α-2)
  let f := frequencyConstant r.α 0
  let g := frequencyConstant r.α (3*R)
  let a := small r.α c C R
  let A := large r.α c C
  have hθ := θ_pos P
  have hp : 0 ≤ q := by
    obtain ⟨_,_,_,_,hu⟩ := uniform_bounds r.hα r.h1
    exact (front_root (hu F (h.small r.hα r.h1) r rfl) hm).2.1.le
  have hd : 0 < d := Real.rpow_pos_of_pos r.hk _
  have hf : 0 < f := frequencyConstant_pos r.h1 _
  have hg : 0 < g := frequencyConstant_pos r.h1 _
  have ha₁ : a ≤ 3/4 * (c/(4*C)) := min_le_left ..
  have ha₂ : a ≤ 3/4 * (c/4) := (min_le_right ..).trans (min_le_left ..)
  have ha₃ : a ≤ 2*g * (c/4) := (min_le_right ..).trans (min_le_right ..)
  have hA₁ : 5*C ≤ A := le_max_left ..
  have hA₂ : 5/4 * (2*C/c) ≤ A := (le_max_left ..).trans (le_max_right ..)
  have hA₃ : 2*f * (2*C/c) ≤ A := ((le_max_left ..).trans (le_max_right ..)).trans (le_max_right ..)
  have hA₄ : 2*f * C ≤ A := ((le_max_right ..).trans (le_max_right ..)).trans (le_max_right ..)
  have hu := abs_nonneg (m F P)
  obtain ⟨hb,hk⟩ := derivatives F r h hm
  constructor
  · rw [hb]
    have hw := coord_bounds F p.1
    have ht := coord_bounds F p.2
    change a * |m F P| - A * θ P ≤ q * form (shear F) p.2 - form (shear F) p.1 ∧
      q * form (shear F) p.2 - form (shear F) p.1 ≤ A * |m F P| - a * θ P
    constructor
    · linarith only [hw.2,hs.width.2,hs.height.1,mul_le_mul_of_nonneg_left ht.1 hp,
        mul_le_mul_of_nonneg_right ha₁ hu,mul_le_mul_of_nonneg_right hA₁ hθ.le]
    · linarith only [hw.1,hs.width.1,hs.height.2,mul_le_mul_of_nonneg_left ht.2 hp,
        mul_le_mul_of_nonneg_right ha₂ hθ.le,mul_le_mul_of_nonneg_right hA₂ hu]
  · rw [hk]
    have hkv := abs_le.mp (K_variation F r.h1 r.hk p.2)
    have hdv := D_variation F r.h1 r.hk hr p.1 hs.positive
    have ha' := mul_le_mul_of_nonneg_left hs.overlap (show 0 ≤ 2*(g*d) by positivity)
    have hA' := mul_le_mul_of_nonneg_left hs.amp (show 0 ≤ 2*(f*d) by positivity)
    have hB' := mul_le_mul_of_nonneg_left hs.height.2 (show 0 ≤ 2*(f*d) by positivity)
    have hC' := mul_le_mul_of_nonneg_right hA₃ (mul_nonneg hu hd.le)
    constructor
    · linarith only [mul_le_mul_of_nonneg_left hkv.1 hp,hB',hC',hdv.2,hA',
        mul_le_mul_of_nonneg_right hA₄ (mul_nonneg hθ.le hd.le)]
    · linarith only [mul_le_mul_of_nonneg_left hkv.2 hp,hB',hC',hdv.1,ha',
        mul_le_mul_of_nonneg_right ha₃ (mul_nonneg hθ.le hd.le)]

/-- All constants in the derivative inequalities can be fixed before
the choice of the front or the shear. -/
structure Uniform {α : ℝ} (ha : 0 < α) (h1 : α < 1) (a A ε R : ℝ) : Prop where
  lower_pos : 0 < a
  upper_pos : 0 < A
  thickness : ε ∈ Ioc (0:ℝ) (1/4)
  radius : 0 < R
  thin : ∀ F : Front, F.ε ≤ ε → Thin α F
  bound : ∀ F, ∀ h : Thin α F, ∀ B, 0 ≤ B → critical ha h1 h B ≤ R
  est : ∀ F : Front, F.ε ≤ ε → ∀ h : Thin α F, ∀ B, ∀ hb : 0 ≤ B,
    ∀ x, ∀ hx : x ∈ Ioo 0 (critical ha h1 h B),
      Estimates F ⟨α,x,B,ha,h1,hx.1,hb⟩ a A

theorem input_eq (ha : 0 < α) (h1 : α < 1) (hb : 0 ≤ B) (hx : 0 < x) :
    input ha h1 hb x = physical ⟨α,x,B,ha,h1,hx,hb⟩ := by
  simp [input,regime,hx]

theorem uniform (ha : 0 < α) (h1 : α < 1) :
    ∃ a A ε R, Uniform ha h1 a A ε R := by
  obtain ⟨c,C,ε,hc,hC,hε,hε',ht⟩ := sizes ha h1
  obtain ⟨R,hR,hhi⟩ := high_scale ha h1
  refine ⟨small α c C R,large α c C,ε,R,small_pos h1 hc hC R,large_pos α c hC,
    ⟨hε,hε'⟩,hR,fun F hf => (ht F hf).1,fun _ h _ hb =>
      critical_le ha h1 h hb hR (hhi R le_rfl),?_⟩
  intro F hf h B hb x hx
  have hm := (critical_spec ha h1 h hb).left x hx
  rw [input_eq ha h1 hb hx.1] at hm
  exact estimates F ⟨α,x,B,ha,h1,hx.1,hb⟩ h hm ((ht F hf).2 _ rfl hm)
    (hx.2.le.trans (critical_le ha h1 h hb hR (hhi R le_rfl)))

/-- A front-independent lower bound for κc throughout the shear range [0,1]. -/
theorem lower_threshold (ha : 0 < α) (h1 : α < 1) :
    ∃ t > 0, ∀ F, ∀ h : Thin α F, ∀ B ∈ Icc (0:ℝ) 1, t < critical ha h1 h B := by
  obtain ⟨t,hg,hp⟩ := ((low_frequency (B := 1) ha h1).and
    (self_mem_nhdsWithin (s := Ioi 0) (a := 0))).exists
  have ht : 0 < t := hp
  refine ⟨t,ht,?_⟩
  intro F h B hb
  apply lt_of_lt_of_le _ ((critical_decreases ha h1 h).antitoneOn hb.1 (mem_Ici.mpr zero_le_one) hb.2)
  have hm : m F (input ha h1 zero_le_one t) < 0 := by
    apply m_negative
    simpa only [regime, ite_eq_left ht] using hg
  have h₁ := critical_spec ha h1 h zero_le_one
  by_contra! he
  rcases he.eq_or_lt with he | he
  · rw [← he,h₁.zero] at hm
    exact lt_irrefl _ hm
  · exact hm.not_ge (h₁.right t he).le

variable {a A ε t : ℝ} {ha : 0 < α} {h1 : α < 1}

namespace Uniform
variable (U : Uniform ha h1 a A ε R)
include U

theorem shear_bounds (hf : F.ε ≤ ε) (h : Thin α F) (hb : 0 ≤ B)
    (hx : x ∈ Ioo 0 (critical ha h1 h B)) :
    let P := input ha h1 hb x
    a * |m F P| - A * θ P ≤ shearSlope F ha h1 x B ∧
      shearSlope F ha h1 x B ≤ A * |m F P| - a * θ P := by
  rw [input_eq ha h1 hb hx.1]
  exact (U.est F hf h B hb x hx).shear

theorem frequency_bounds (hf : F.ε ≤ ε) (h : Thin α F) (hb : 0 ≤ B)
    (hx : x ∈ Ioo 0 (critical ha h1 h B)) :
    let P := input ha h1 hb x
    (-(A * (|m F P| + θ P) * x ^ (α-2))) ≤ freqSlope F ha h1 x B ∧
    freqSlope F ha h1 x B ≤ (A * |m F P| - a * θ P) * x ^ (α-2) := by
  rw [input_eq ha h1 hb hx.1]
  exact (U.est F hf h B hb x hx).frequency

/-- Uniform low-frequency window. In this part the sign estimate holds
for the entire shear interval [0,1]. -/
theorem low_window (ht : 0 < t)
    (ht' : ∀ F, ∀ h : Thin α F, ∀ B ∈ Icc (0:ℝ) 1, t < critical ha h1 h B) :
    ∃ k ∈ Ioc (0:ℝ) 1, k < t/2 ∧ ∃ c > 0, ∀ F : Front, F.ε ≤ ε →
      ∀ B ∈ Icc (0:ℝ) 1, ∀ x ∈ Ioc (0:ℝ) k, c * x ^ (α-1) ≤ shearSlope F ha h1 x B := by
  let d := lower α R * (1-α) / 3
  let c := a*d/2
  have hd : 0 < d := div_pos (mul_pos (CriticalBand.lower_pos h1 R)
    (sub_pos.mpr h1)) (by norm_num)
  have hc : 0 < c := half_pos (mul_pos U.lower_pos hd)
  obtain ⟨k,hk,hk'⟩ := (((tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr h1)).eventually
    (eventually_ge_atTop (2*A/c))).and (Ioo_mem_nhdsGT (lt_min zero_lt_one (half_pos ht)))).exists
  obtain ⟨hk1,hkt⟩ := lt_min_iff.mp hk'.2
  refine ⟨k,⟨hk'.1,hk1.le⟩,hkt,c,hc,?_⟩
  intro F hf B hb x hx
  have h := U.thin F hf
  have hl := ht' F h B hb
  have hx' : x ∈ Ioo 0 (critical ha h1 h B) := ⟨hx.1,by linarith only [hl,hkt,hx.2,ht]⟩
  have hm := low_negative (critical_spec ha h1 h hb.1) (U.bound F h B hb.1) hx.1
    (by linarith only [hl,hkt,hx.2,ht])
  let P := input ha h1 hb.1 x
  have hm' : d * x ^ (α-1) ≤ |m F P| := by
    rw [abs_of_neg ((critical_spec ha h1 h hb.1).left x hx')]
    change m F P ≤ -d * _ at hm
    linarith only [hm]
  have hθ : θ P ≤ 2 := by
    change B + min 1 _ ≤ 2
    linarith only [hb.2,min_le_left (1:ℝ) (P.κ ^ (1+P.α))]
  have hh : 2*A ≤ x ^ (α-1) * c := (div_le_iff₀ hc).mp
    (hk.trans (Real.rpow_le_rpow_of_nonpos hx.1 hx.2 (sub_nonpos.mpr h1.le)))
  apply le_trans _ (U.shear_bounds hf h hb.1 hx').1
  unfold c at hh ⊢
  linarith only [hh,mul_le_mul_of_nonneg_left hm' U.lower_pos.le,
    mul_le_mul_of_nonneg_left hθ U.upper_pos.le]

/-- Control of both derivatives on a fixed-width interval below κ₀,
clipped at the moving endpoint κc(B). -/
theorem high_window (ht : 0 < t)
    (ht' : ∀ F, ∀ h : Thin α F, ∀ B ∈ Icc (0:ℝ) 1, t < critical ha h1 h B) :
    ∃ r ∈ Ioc (0:ℝ) 1, r ≤ t/4 ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ F : Front, F.ε ≤ ε → ∀ h : Thin α F, ∀ B ∈ Icc (0:ℝ) 1,
      ∀ x ∈ Ico (critical ha h1 h 0 - r) (critical ha h1 h B),
      shearSlope F ha h1 x B ∈ Icc (-C) (-c) ∧ freqSlope F ha h1 x B ∈ Icc (-C) (-c) := by
  let u := t/2
  let d := min 1 (u ^ (1+α))
  let M := upper α * (u ^ (α-1) / u)
  let b := a*d/2
  have hu : 0 < u := half_pos ht
  have hd : 0 < d := lt_min zero_lt_one (Real.rpow_pos_of_pos hu _)
  have hM : 0 < M := mul_pos (CriticalBand.upper_pos h1) (by positivity)
  have hb : 0 < b := half_pos (mul_pos U.lower_pos hd)
  have hA := U.upper_pos
  let r := min 1 (min (t/4) (b/(A*M)))
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ t/4 := (min_le_right ..).trans (min_le_left ..)
  have hr'' : r * (A*M) ≤ b :=
    (le_div_iff₀ (mul_pos hA hM)).mp ((min_le_right ..).trans (min_le_right ..))
  let c := min b (b * R ^ (α-2))
  let C := max (A*2) (A * (M*r + 2) * u ^ (α-2))
  have hc : 0 < c := lt_min hb (mul_pos hb (Real.rpow_pos_of_pos U.radius _))
  have hC : 0 < C := lt_max_of_lt_left (by positivity)
  refine ⟨r,⟨hr,min_le_left ..⟩,hr',c,C,hc,hC,?_⟩
  intro F hf h B hB x hx
  let P := input ha h1 hB.1 x
  have hl := ht' F h B hB
  have hmax := (critical_decreases ha h1 h).antitoneOn (mem_Ici.mpr (le_refl 0)) hB.1 hB.1
  have hux : u ≤ x := by unfold u; linarith only [ht,hl,hmax,hx.1,hr']
  have hx' : x ∈ Ioo 0 (critical ha h1 h B) := ⟨hu.trans_le hux,hx.2⟩
  have hR := U.bound F h B hB.1
  have hxr := hx.2.le.trans hR
  have hm : |m F P| ≤ M*r := by
    have ht₀ := (near_bounds (critical_spec ha h1 h hB.1) hu
      ⟨hux,hxr⟩ ⟨hux.trans hx.2.le,hR⟩).2
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hx.2.le)] at ht₀
    exact ht₀.trans (mul_le_mul_of_nonneg_left (by linarith only [hmax,hx.1]) hM.le)
  have he : θ P = B + min 1 (x ^ (1+α)) := by
    simp [P,input,regime,physical,θ,low,hx'.1]
  have hθ : d ≤ θ P := by
    rw [he]
    exact le_add_of_nonneg_of_le hB.1 (min_le_min le_rfl
      (Real.rpow_le_rpow hu.le hux (by positivity)))
  have hθ' : θ P ≤ 2 := by
    rw [he]
    linarith only [hB.2,min_le_left (1:ℝ) (x ^ (1+α))]
  have hneg : A * |m F P| - a * θ P ≤ -b := by
    unfold b at hr'' ⊢
    linarith only [hr'',mul_le_mul_of_nonneg_left hm hA.le,
      mul_le_mul_of_nonneg_left hθ U.lower_pos.le]
  have hq := U.shear_bounds hf h hB.1 hx'
  have hk := U.frequency_bounds hf h hB.1 hx'
  have hp := Real.rpow_pos_of_pos hx'.1 (α-2)
  have hh : α-2 ≤ 0 := by linarith only [h1]
  refine ⟨⟨?_,hq.2.trans (hneg.trans (neg_le_neg (min_le_left ..)))⟩,⟨?_,?_⟩⟩
  · apply le_trans (neg_le_neg (show A*2 ≤ C from le_max_left ..)) (le_trans _ hq.1)
    linarith only [mul_le_mul_of_nonneg_left hθ' hA.le,
      mul_nonneg U.lower_pos.le (abs_nonneg (m F P))]
  · apply le_trans (neg_le_neg (show A * (M*r+2) * u ^ (α-2) ≤ C from le_max_right ..))
      (le_trans _ hk.1)
    apply neg_le_neg
    exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hm hθ') hA.le)
      (Real.rpow_le_rpow_of_nonpos hu hux hh) hp.le (by positivity)
  · apply hk.2.trans
    apply le_trans (mul_le_mul_of_nonneg_right hneg hp.le)
    rw [neg_mul]
    exact neg_le_neg ((min_le_right ..).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx'.1 hxr hh) hb.le))

end Uniform


variable {r k b : ℝ}

/-- Choice of a shear window after fixing a frequency margin. -/
theorem retained (ha : 0 < α) (h1 : α < 1) (hr : 0 < r) :
    ∃ b ∈ Ioc (0:ℝ) 1, ∀ F, ∀ h : Thin α F,
      critical ha h1 h 0 - r < critical ha h1 h b := by
  obtain ⟨K,hK⟩ := critical_lipschitz ha h1
  let b := min 1 (r/((K:ℝ)+1))
  have hb : 0 < b := by unfold b; positivity
  have hkb : b*((K:ℝ)+1) ≤ r := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  refine ⟨b,⟨hb,min_le_left ..⟩,?_⟩
  intro F h
  have hd := (hK F h).dist_le_mul 0 (mem_Ici.mpr le_rfl) b (mem_Ici.mpr hb.le)
  rw [Real.dist_eq,Real.dist_eq,abs_sub_comm (0:ℝ),sub_zero,abs_of_nonneg hb.le] at hd
  linarith only [hb,hkb,(le_abs_self _).trans hd]

/-- Uniform windows of Lemma 2.7(iii), with κ₁ = k, κ₂ = κ₀ − r
and B₁ = b. The endpoint κ₂ moves with the front, whereas k, r and b
are common to all sufficiently thin fronts. -/
structure Windows {α : ℝ} (ha : 0 < α) (h1 : α < 1) (k r b c C ε : ℝ) : Prop where
  frequency : k ∈ Ioc (0:ℝ) 1
  width : r ∈ Ioc (0:ℝ) 1
  shear : b ∈ Ioc (0:ℝ) 1
  lower_pos : 0 < c
  upper_pos : 0 < C
  thickness : ε ∈ Ioc (0:ℝ) (1/4)
  thin : ∀ F : Front, F.ε ≤ ε → Thin α F
  placement : ∀ F, ∀ h : Thin α F,
    k < critical ha h1 h 0 - r ∧
    3/4 * critical ha h1 h 0 ≤ critical ha h1 h 0 - r ∧
    critical ha h1 h 0 - r < critical ha h1 h b
  left : ∀ F : Front, F.ε ≤ ε → ∀ B ∈ Icc (0:ℝ) b, ∀ x ∈ Ioc (0:ℝ) k,
    c * x ^ (α-1) ≤ shearSlope F ha h1 x B
  right : ∀ F : Front, F.ε ≤ ε → ∀ h : Thin α F, ∀ B ∈ Icc (0:ℝ) b,
    ∀ x ∈ Ico (critical ha h1 h 0 - r) (critical ha h1 h B),
    shearSlope F ha h1 x B ∈ Icc (-C) (-c) ∧ freqSlope F ha h1 x B ∈ Icc (-C) (-c)

theorem windows (ha : 0 < α) (h1 : α < 1) :
    ∃ k r b c C ε, Windows ha h1 k r b c C ε := by
  obtain ⟨a,A,ε,R,U⟩ := uniform ha h1
  obtain ⟨t,ht,ht'⟩ := lower_threshold ha h1
  obtain ⟨k,hk,hkt,d,hd,hlo⟩ := U.low_window ht ht'
  obtain ⟨r,hr,hrt,c,C,hc,hC,hhi⟩ := U.high_window ht ht'
  obtain ⟨b,hb,hkeep⟩ := retained ha h1 hr.1
  refine ⟨k,r,b,min d c,C,ε,hk,hr,hb,lt_min hd hc,hC,U.thickness,U.thin,?_,?_,?_⟩
  · intro F h
    have h₀ := ht' F h 0 ⟨le_rfl,zero_le_one⟩
    exact ⟨by linarith only [h₀,ht,hrt,hkt],by linarith only [h₀,hrt],hkeep F h⟩
  · intro F hf B hB x hx
    exact (mul_le_mul_of_nonneg_right (min_le_left ..) (Real.rpow_nonneg hx.1.le _)).trans
      (hlo F hf B ⟨hB.1,hB.2.trans hb.2⟩ x hx)
  · intro F hf h B hB x hx
    obtain ⟨hh,hk'⟩ := hhi F hf h B ⟨hB.1,hB.2.trans hb.2⟩ x hx
    exact ⟨⟨hh.1,hh.2.trans (neg_le_neg (min_le_right ..))⟩,
      ⟨hk'.1,hk'.2.trans (neg_le_neg (min_le_right ..))⟩⟩


open Gsqg.GrowthShift

/-- Identify the signed analytic branch with the actual clipped τ²
throughout the unstable set. -/
theorem energy_rate (h : Thin α F) (hb : 0 ≤ B)
    (hx : x ∈ Ioo 0 (critical ha h1 h B)) :
    energy F ha h1 (x,B) = q ha h1 h hb x ∧
    0 < energy F ha h1 (x,B) ∧ AnalyticAt ℝ (energy F ha h1) (x,B) := by
  let P := input ha h1 hb x
  obtain ⟨_,_,_,_,hu⟩ := uniform_bounds ha h1
  have hm := (critical_spec ha h1 h hb).left x hx
  have hp := (front_root (P := P) (hu F (h.small ha h1) (regime ha h1 hb x) rfl) hm).2.1
  have he : energy F ha h1 (x,B) = square F P := by
    rw [show P = _ from input_eq ha h1 hb hx.1]
    exact energy_physical F ⟨α,x,B,ha,h1,hx.1,hb⟩
  have hq : q ha h1 h hb x = square F P := Band.rate_sq hx hp.le
  rw [input_eq ha h1 hb hx.1] at hm
  exact ⟨he.trans hq.symm,he.symm ▸ hp,(joint F ⟨α,x,B,ha,h1,hx.1,hb⟩ h hm).1⟩

/-- Extend the physical clipped rate squared by the signed branch
for negative shears. This leaves every B ≥ 0 unchanged. -/
def extended (ha : 0 < α) (h1 : α < 1) (h : Thin α F) (p : ℝ × ℝ) : ℝ :=
  if hb : 0 ≤ p.2 then q ha h1 h hb p.1 else energy F ha h1 p

theorem extended_eq (ha : 0 < α) (h1 : α < 1) (h : Thin α F) (hb : 0 ≤ B) (x : ℝ) :
    extended ha h1 h (x,B) = q ha h1 h hb x := by simp [extended,hb]

theorem local_identity (h : Thin α F) (hb : 0 ≤ B)
    (hx : x ∈ Ioo 0 (critical ha h1 h B)) :
    extended ha h1 h =ᶠ[𝓝 (x,B)] energy F ha h1 := by
  obtain ⟨z,hxz,hz⟩ := exists_between hx.2
  have hlim := critical_continuous ha h1 h B (mem_Ici.mpr hb)
  have hv := hlim.eventually (lt_mem_nhds hz)
  have hw : ∀ᶠ b in 𝓝 B, 0 ≤ b → z < critical ha h1 h b := eventually_nhdsWithin_iff.mp hv
  filter_upwards [(continuous_fst.tendsto (x,B)).eventually (Ioo_mem_nhds hx.1 hxz),
    (continuous_snd.tendsto (x,B)).eventually hw] with p hp hq
  by_cases hB : 0 ≤ p.2
  · rw [extended,dite_eq_left hB]
    exact (energy_rate h hB ⟨hp.1,hp.2.trans (hq hB)⟩).1.symm
  · rw [extended,dite_eq_right hB]

/-- The slopes estimated above are actual partial derivatives of the
extension, including the one-sided physical derivative at B = 0. -/
theorem extension_derivatives (h : Thin α F) (hb : 0 ≤ B)
    (hx : x ∈ Ioo 0 (critical ha h1 h B)) :
    AnalyticAt ℝ (extended ha h1 h) (x,B) ∧
    HasDerivAt (fun b => extended ha h1 h (x,b)) (shearSlope F ha h1 x B) B ∧
    HasDerivAt (fun y => extended ha h1 h (y,B)) (freqSlope F ha h1 x B) x := by
  have he := (energy_rate h hb hx).2.2
  have hl := local_identity h hb hx
  have hB : AnalyticAt ℝ (fun b => (x,b)) B := analyticAt_const.prod analyticAt_id
  have hX : AnalyticAt ℝ (fun y => (y,B)) x := analyticAt_id.prod analyticAt_const
  refine ⟨he.congr hl.symm,?_,?_⟩
  · have hd := (he.comp (f := fun b => (x,b)) hB).differentiableAt.hasDerivAt
    exact hd.congr_of_eventuallyEq (hB.continuousAt.eventually hl)
  · have hd := (he.comp (f := fun y => (y,B)) hX).differentiableAt.hasDerivAt
    exact hd.congr_of_eventuallyEq (hX.continuousAt.eventually hl)

variable {B' : ℝ}

theorem growth_identity (h : Thin α F) (hb : 0 ≤ B)
    (hx : x ∈ Ioo 0 (critical ha h1 h B)) :
    growth ha h1 h hb x = x * Real.sqrt (energy F ha h1 (x,B)) := by
  have he : energy F ha h1 (x,B) = physicalSquare ha h1 hb F x := by
    rw [physicalSquare,input_eq ha h1 hb hx.1]
    exact energy_physical F ⟨α,x,B,ha,h1,hx.1,hb⟩
  rw [he,growth,Band.growth,Band.rate,ite_eq_left hx]

theorem growth_order (h : Thin α F) (hb : 0 ≤ B) (hb' : 0 ≤ B')
    (hx : x ∈ Ioo 0 (critical ha h1 h B)) (hx' : x ∈ Ioo 0 (critical ha h1 h B'))
    (hl : energy F ha h1 (x,B) < energy F ha h1 (x,B')) :
    growth ha h1 h hb x < growth ha h1 h hb' x := by
  rw [growth_identity h hb hx,growth_identity h hb' hx']
  exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (energy_rate h hb hx).2.1.le hl) hx.1

namespace Windows
variable (W : Windows ha h1 k r b c C ε)
include W

/-- Strict monotonicity of σ in the shear on the low-frequency window. -/
theorem rises (hf : F.ε ≤ ε) (h : Thin α F) (hx : x ∈ Ioc (0:ℝ) k)
    (hb : 0 ≤ B) (hbb : B < B') (hb' : B' ≤ b) :
    growth ha h1 h hb x < growth ha h1 h (hb.trans hbb.le) x := by
  obtain ⟨hk,_,hl⟩ := W.placement F h
  have hin (y : ℝ) (hy : y ∈ Icc (0:ℝ) b) : x ∈ Ioo 0 (critical ha h1 h y) :=
    ⟨hx.1,(((hx.2.trans_lt hk).trans hl).trans_le
      ((critical_decreases ha h1 h).antitoneOn hy.1 W.shear.1.le hy.2))⟩
  have hm : StrictMonoOn (fun y => energy F ha h1 (x,y)) (Icc 0 b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..)
    · intro y hy
      have hc := (energy_rate h hy.1 (hin y hy)).2.2.continuousAt
      exact (hc.comp' (f := fun y => (x,y)) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    · intro y hy
      exact (mul_pos W.lower_pos (Real.rpow_pos_of_pos hx.1 _)).trans_le
        (W.left F hf y (interior_subset hy) x hx)
  have hB : B ∈ Icc (0:ℝ) b := ⟨hb,hbb.le.trans hb'⟩
  have hB' : B' ∈ Icc (0:ℝ) b := ⟨hb.trans hbb.le,hb'⟩
  exact growth_order h hb hB'.1 (hin B hB) (hin B' hB') (hm hB hB' hbb)

/-- Strict decrease above κ₂ as long as the starting frequency is
unstable, even if the interval crosses the moving threshold. -/
theorem falls (hf : F.ε ≤ ε) (h : Thin α F) (hb : 0 ≤ B) (hbb : B < B') (hb' : B' ≤ b)
    (hx : x ∈ Ico (critical ha h1 h 0 - r) (critical ha h1 h B)) :
    growth ha h1 h (hb.trans hbb.le) x < growth ha h1 h hb x := by
  have hp := (W.frequency.1.trans (W.placement F h).1).trans_le hx.1
  have hB := hb.trans hbb.le
  rcases le_or_gt (critical ha h1 h B') x with hd | hd
  · rw [growth_identity h hb ⟨hp,hx.2⟩,growth,Band.growth_right hd]
    exact mul_pos hp (Real.sqrt_pos.mpr (energy_rate h hb ⟨hp,hx.2⟩).2.1)
  have hin (y : ℝ) (hy : y ∈ Icc (0:ℝ) B') : x < critical ha h1 h y :=
    hd.trans_le ((critical_decreases ha h1 h).antitoneOn hy.1 hB hy.2)
  have hm : StrictAntiOn (fun y => energy F ha h1 (x,y)) (Icc 0 B') := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..)
    · intro y hy
      have hc := (energy_rate h hy.1 ⟨hp,hin y hy⟩).2.2.continuousAt
      exact (hc.comp' (f := fun y => (x,y)) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    · intro y hy
      have hh : y ∈ Icc (0:ℝ) B' := interior_subset hy
      exact (W.right F hf h y ⟨hh.1,hh.2.trans hb'⟩ x ⟨hx.1,hin y hh⟩).1.2.trans_lt
        (neg_neg_of_pos W.lower_pos)
  exact growth_order h hB hb ⟨hp,hd⟩ ⟨hp,hx.2⟩ (hm ⟨hb,hbb.le⟩ ⟨hB,le_rfl⟩ hbb)

/-- Nonincrease over the whole upper window. It is essential to allow
equality when both growth rates have been clipped to zero. -/
theorem nonincrease (hf : F.ε ≤ ε) (h : Thin α F) (hb : 0 ≤ B) (hbb : B ≤ B') (hb' : B' ≤ b)
    (hx : critical ha h1 h 0 - r ≤ x) :
    growth ha h1 h (hb.trans hbb) x ≤ growth ha h1 h hb x := by
  rcases hbb.eq_or_lt with rfl | hbb'
  · exact le_rfl
  rcases lt_or_ge x (critical ha h1 h B) with hl | hl
  · exact (W.falls hf h hb hbb' hb' ⟨hx,hl⟩).le
  · have hs := (critical_decreases ha h1 h).antitoneOn hb (hb.trans hbb) hbb
    rw [growth,growth,Band.growth_right (hs.trans hl),Band.growth_right hl]

end Windows

end Gsqg.GrowthSlope

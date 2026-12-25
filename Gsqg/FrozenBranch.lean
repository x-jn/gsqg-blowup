module

public import Gsqg.CriticalBand
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

/-!
# Joint real analyticity and derivatives of the spectral bottom

Lemma (fr:D)(iii). Locally shift the operator by a fixed scalar strictly
between the eigenvalue and the hyperplane bound. Applied with K = I, the
analytic pencil construction then returns an analytic eigenvalue and
a unit mode with positive overlap. The derivative can also be computed by
touching the spectral bottom with the Rayleigh form of the fixed mode;
this does not require differentiating an L² representative pointwise.
-/

noncomputable section
open Filter Set InnerProductSpace
open scoped InnerProductSpace Topology
open Gsqg.Coercivity Gsqg.Dispersion Gsqg.CriticalBand

namespace Gsqg.FrozenBranch

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {A : E →L[ℂ] E} {u : E} {g t : ℝ}

def bottom (A : E →L[ℂ] E) : ℝ := sInf (spectrum ℝ A)

def shift (A : E →L[ℂ] E) (t : ℝ) := A - t • (1 : E →L[ℂ] E)

omit [CompleteSpace E] in
theorem shift_apply (A : E →L[ℂ] E) (t : ℝ) (v : E) :
    shift A t v = A v - (t:ℂ) • v := by
  change A v - t • v = _
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

theorem shifted_root (hu : ‖u‖ = 1) (hs : IsSelfAdjoint A) (hg : Gap A (innerSL ℂ u) g)
    (hb : bottom A < t) (ht : t < g) : Root 1 (shift A t) u (t - bottom A) := by
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hs
  have hs' : IsSelfAdjoint (shift A t) := hs.sub (by simp [IsSelfAdjoint])
  have hm : (bottom A : ℂ) ∈ spectrum ℂ A := FrozenGround.inf_mem hu hs
  obtain ⟨v,hv,he⟩ := hg.eigen hsym (hb.trans ht) hm
  refine ⟨zero_le_one, isUnit_one, ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hs',
    ⟨g-t, sub_pos.mpr ht, ?_⟩, sub_nonneg.mpr hb.le, v, hv, ?_⟩
  · intro x hx
    have hf : form (shift A t) x = form A x - t*‖x‖^2 := by
      rw [form, shift_apply, inner_sub_right, inner_smul_right, Complex.sub_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, norm_sq_eq_re_inner (𝕜 := ℂ)]
      rfl
    rw [hf, sub_mul]
    exact sub_le_sub (hg x hx) le_rfl
  · rw [pencil_apply, shift_apply, he, Ring.inverse_one,
      Complex.ofReal_sub, sub_smul]
    change (bottom A : ℂ) • v - (t:ℂ) • v + ((t:ℂ) • v - (bottom A : ℂ) • v) = 0
    abel

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {D : X → E →L[ℂ] E} {a : X}

omit [NormedSpace ℝ X] in
theorem bottom_continuousAt (hu : ‖u‖ = 1)
    (hs : ∀ᶠ x in 𝓝 a, IsSelfAdjoint (D x)) (hd : ContinuousAt D a) :
    ContinuousAt (fun x => bottom (D x)) a := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hs, (Metric.tendsto_nhds.mp hd.tendsto ε hε)] with x hx he
  rw [Real.dist_eq]
  rw [dist_eq_norm] at he
  exact (inf_variation hu hx hs.self_of_nhds).trans_lt he

omit [NormedSpace ℝ X] in
theorem shifted_neighborhood (hu : ‖u‖ = 1) (hs : ∀ᶠ x in 𝓝 a, IsSelfAdjoint (D x))
    (hd : ContinuousAt D a) (hg : Gap (D a) (innerSL ℂ u) g)
    (hb : bottom (D a) < t) (ht : t < g) :
    ∀ᶠ x in 𝓝 a, Root 1 (shift (D x) t) u (t - bottom (D x)) := by
  have hc := bottom_continuousAt hu hs hd
  filter_upwards [hs, hc.eventually (gt_mem_nhds hb),
    Metric.tendsto_nhds.mp hd.tendsto (g - t) (sub_pos.mpr ht)] with x hx hbx he
  rw [dist_comm, dist_eq_norm] at he
  refine shifted_root hu hx (g := g - ‖D a - D x‖) ?_ hbx (by linarith)
  intro v hv
  rw [sub_mul]
  linarith only [variation (D a) (D x) v, hg v hv]

variable [CompleteSpace X]

theorem bottom_analyticAt (hu : ‖u‖ = 1) (hs : ∀ᶠ x in 𝓝 a, IsSelfAdjoint (D x))
    (hd : AnalyticAt ℝ D a) (hg : Gap (D a) (innerSL ℂ u) g) (hb : bottom (D a) < g) :
    AnalyticAt ℝ (fun x => bottom (D x)) a := by
  obtain ⟨t,hb,ht⟩ := exists_between hb
  have hr := shifted_neighborhood hu hs hd.continuousAt hg hb ht
  have h : AnalyticAt ℝ (fun x => t - bottom (D x)) a :=
    analytic_root (k := fun _ => 1) (d := fun x => shift (D x) t) analyticAt_const
      (hd.sub analyticAt_const) hr
  simpa only [Pi.sub_def, sub_sub_cancel] using (analyticAt_const (v := t)).sub h

theorem unit_mode_analytic (hu : ‖u‖ = 1) (hs : ∀ᶠ x in 𝓝 a, IsSelfAdjoint (D x))
    (hd : AnalyticAt ℝ D a) (hg : Gap (D a) (innerSL ℂ u) g) (hb : bottom (D a) < g) :
    ∃ v : X → E, AnalyticAt ℝ v a ∧
      ∀ᶠ x in 𝓝 a, ‖v x‖ = 1 ∧ D x (v x) = (bottom (D x) : ℂ) • v x ∧
        ∃ c : ℝ, 0 < c ∧ ⟪u, v x⟫_ℂ = (c:ℂ) := by
  have hm := bottom_analyticAt hu hs hd hg hb
  obtain ⟨t,hb,ht⟩ := exists_between hb
  have hr := shifted_neighborhood hu hs hd.continuousAt hg hb ht
  let p (x : X) := pair 1 (shift (D x) t) u (t - bottom (D x))
  have hp : AnalyticAt ℝ p a := analytic_pair (k := fun _ => 1) (d := fun x => shift (D x) t)
    (q := fun x => t - bottom (D x)) analyticAt_const
    (hd.sub analyticAt_const) (analyticAt_const.sub hm) hr.self_of_nhds
  refine ⟨fun x => (p x).1, analyticAt_fst.comp hp, ?_⟩
  filter_upwards [hr] with x hx
  have hh : IsMode 1 (shift (D x) t) u (-(t-bottom (D x))) (p x) := hx.mode
  have h₁ : (p x).2 = (p x).1 := hh.1
  have h₂ := hh.2.1
  have hn := hh.2.2.1
  rw [h₁] at h₂ hn
  refine ⟨?_, ?_, hh.2.2.2⟩
  · have hsq : ‖(p x).1‖ ^ 2 = 1 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), hn]
      simp
    nlinarith [norm_nonneg (p x).1]
  · rw [shift_apply, neg_sub, Complex.ofReal_sub, sub_smul] at h₂
    exact sub_left_inj.mp h₂

/-- The Hellmann–Feynman derivative from a fixed normalized test vector. -/
theorem bottom_derivative {D : ℝ → E →L[ℂ] E} {x : ℝ}
    (hd : DifferentiableAt ℝ D x)
    (hs : ∀ᶠ y in 𝓝 x, IsSelfAdjoint (D y))
    (hm : DifferentiableAt ℝ (fun y => bottom (D y)) x)
    (v : E) (hn : ‖v‖ = 1) (he : D x v = (bottom (D x) : ℂ) • v) :
    deriv (fun y => bottom (D y)) x = form (deriv D x) v := by
  have htest : form (D x) v = bottom (D x) := by rw [form_eigen he, hn, one_pow, mul_one]
  have hmax : IsLocalMax (fun y => bottom (D y) - form (D y) v) x := by
    filter_upwards [hs] with y hy
    rw [htest, sub_self]
    exact sub_nonpos.mpr (inf_test_aux hn hy)
  exact sub_eq_zero.mp (hmax.hasDerivAt_eq_zero (hm.hasDerivAt.sub (form_derivative hd v)))

end Abstract

open Weighted WeightedBlock FrozenParam

variable (F : Front) {α : ℝ} (ha : 0 < α) (h1 : α < 1)

def branch (ha : 0 < α) (h1 : α < 1) (p : ℝ × ℝ) : ℝ := bottom (family F ha h1 1 p)

theorem branch_physical (r : Regime) :
    branch F r.hα r.h1 (r.κ,r.B) = m F (physical r) := by
  rw [branch, family_physical]
  rfl

theorem branch_eq_input {B κ : ℝ} (hb : 0 ≤ B) (hk : 0 < κ) :
    branch F ha h1 (κ,B) = m F (input ha h1 hb κ) := by
  unfold m branch bottom
  rw [D_eq_family ha h1 hb F hk]
  rfl

/-- Self-adjointness persists for negative shear. Only the application
of the spectral gap estimate is restricted to the physical half-plane. -/
theorem family_sa {p : ℝ × ℝ} (hk : 0 < p.1) :
    IsSelfAdjoint (family F ha h1 1 p) := by
  rw [family, ← mult_decomposition,
    kernelMap_physical (ha := ha) (h1 := h1) (hb := le_rfl) F 1 hk]
  exact difference_selfAdjoint F _ _ (real_symmetry F _ (kernel_symmetric F _ _))

theorem family_sa_near {p : ℝ × ℝ} (hk : 0 < p.1) :
    ∀ᶠ q in 𝓝 p, IsSelfAdjoint (family F ha h1 1 q) := by
  filter_upwards [(continuous_fst.tendsto p).eventually (lt_mem_nhds hk)] with q hq
  exact family_sa F ha h1 hq

theorem branch_continuousAt {p : ℝ × ℝ} (hk : 0 < p.1) :
    ContinuousAt (branch F ha h1) p :=
  bottom_continuousAt (unit F) (family_sa_near F ha h1 hk)
    (family_analytic F ha h1 1 hk).continuousAt

variable (r : Regime) (h : Thin r.α F)
  (hm : m F (physical r) < 2*d₀ r.α*(1+r.B))

include h hm

theorem gap_data :
    Gap (family F r.hα r.h1 1 (r.κ,r.B)) (innerSL ℂ (profile F)) (3*d₀ r.α*(1+r.B)) ∧
    bottom (family F r.hα r.h1 1 (r.κ,r.B)) < 3*d₀ r.α*(1+r.B) := by
  obtain ⟨_,_,_,_,hU⟩ := uniform_bounds r.hα r.h1
  rw [family_physical]
  exact ⟨D_gap F (physical r) (hU F (h.small r.hα r.h1) r rfl),
    hm.trans (mul_lt_mul_of_pos_right (by linarith [d₀_pos r.hα r.h1])
      (by linarith [r.hB]))⟩

theorem branch_analytic : AnalyticAt ℝ (branch F r.hα r.h1) (r.κ,r.B) := by
  obtain ⟨hg,hb⟩ := gap_data F r h hm
  exact bottom_analyticAt (unit F) (family_sa_near F r.hα r.h1 (p := (r.κ,r.B)) r.hk)
    (family_analytic F r.hα r.h1 1 r.hk) hg hb

theorem branch_mode :
    ∃ v : ℝ × ℝ → H F, AnalyticAt ℝ v (r.κ,r.B) ∧
      ∀ᶠ p in 𝓝 (r.κ,r.B), ‖v p‖ = 1 ∧
        family F r.hα r.h1 1 p (v p) = (branch F r.hα r.h1 p : ℂ) • v p ∧
        ∃ c : ℝ, 0 < c ∧ ⟪profile F, v p⟫_ℂ = (c:ℂ) := by
  obtain ⟨hg,hb⟩ := gap_data F r h hm
  exact unit_mode_analytic (unit F) (family_sa_near F r.hα r.h1 (p := (r.κ,r.B)) r.hk)
    (family_analytic F r.hα r.h1 1 r.hk) hg hb

theorem branch_direction {γ : ℝ → ℝ × ℝ} {x : ℝ}
    (hγ : DifferentiableAt ℝ γ x) (hx : γ x = (r.κ,r.B)) (v : H F)
    (hn : ‖v‖ = 1) (he : D F (physical r) v = (m F (physical r) : ℂ) • v) :
    deriv (fun y => branch F r.hα r.h1 (γ y)) x =
      form (deriv (fun y => family F r.hα r.h1 1 (γ y)) x) v := by
  have hk : 0 < (γ x).1 := by rw [hx]; exact r.hk
  have hm' : AnalyticAt ℝ (branch F r.hα r.h1) (γ x) := hx.symm ▸ branch_analytic F r h hm
  refine bottom_derivative ((family_analytic F r.hα r.h1 1 hk).differentiableAt.comp x hγ)
    (hγ.continuousAt.eventually (family_sa_near F r.hα r.h1 hk))
    (hm'.differentiableAt.comp x hγ) v hn ?_
  simp only [Function.comp_apply, hx, family_physical]
  exact he

theorem branch_derivatives {ρ : ℝ} (hr : r.κ ≤ ρ) :
    3/4 ≤ deriv (fun b => branch F r.hα r.h1 (r.κ,b)) r.B ∧
    deriv (fun b => branch F r.hα r.h1 (r.κ,b)) r.B ≤ 5/4 ∧
    FrozenKernel.frequencyConstant r.α (3*ρ) / 2 * r.κ ^ (r.α-2) ≤
      deriv (fun k => branch F r.hα r.h1 (k,r.B)) r.κ ∧
    deriv (fun k => branch F r.hα r.h1 (k,r.B)) r.κ ≤
      2 * FrozenKernel.frequencyConstant r.α 0 * r.κ ^ (r.α-2) := by
  obtain ⟨_,_,_,_,hU⟩ := uniform_bounds r.hα r.h1
  obtain ⟨v, hn, hv, ho, he⟩ :=
    FrozenGround.ground F r (hU F (h.small r.hα r.h1) r rfl) hm h
  rw [branch_direction F r h hm (γ := fun b => (r.κ,b)) (by fun_prop) rfl v hn he,
    branch_direction F r h hm (γ := fun k => (k,r.B)) (by fun_prop) rfl v hn he]
  have hB := shear_form_deriv F r.hα r.h1 1 r.κ r.B v hn
  exact ⟨hB.1,hB.2,frequency_form_deriv F r.hα r.h1 r.B r.hk hr v hn hv ho⟩


/-- Fixing the phase by positive overlap selects the nonnegative ground
state of the physical operator. -/
theorem phase_nonnegative (v : H F) (hn : ‖v‖ = 1)
    (he : D F (physical r) v = (m F (physical r):ℂ) • v)
    (ho : ∃ a : ℝ, 0 < a ∧ ⟪profile F, v⟫_ℂ = (a:ℂ)) : Nonnegative F v := by
  obtain ⟨_, _, _, _, hU⟩ := uniform_bounds r.hα r.h1
  have hb := hU F (h.small r.hα r.h1) r rfl
  obtain ⟨w,hw,hpos,_,hew⟩ := FrozenGround.ground F r hb hm h
  have hg := D_gap F (physical r) hb
  have hm' : m F (physical r) < 3*d₀ r.α*(1+r.B) :=
    hm.trans (mul_lt_mul_of_pos_right (by linarith [d₀_pos r.hα r.h1]) (by linarith [r.hB]))
  obtain ⟨x,hx,hxe⟩ := hg.eigen (D_symm F (physical r)) hm' (FrozenGround.bottom_mem F r)
  have hne : x ≠ 0 := by
    intro h
    rw [h, map_zero] at hx
    exact zero_ne_one hx
  have h₁ : v = ⟪profile F, v⟫_ℂ • x := hg.simple hm' hxe hx v he
  have h₂ : w = ⟪profile F, w⟫_ℂ • x := hg.simple hm' hxe hx w hew
  have h₃ : ‖⟪profile F,v⟫_ℂ‖ = ‖⟪profile F,w⟫_ℂ‖ := by
    apply mul_right_cancel₀ (norm_ne_zero_iff.mpr hne)
    rw [← norm_smul, ← norm_smul, ← h₁, ← h₂, hn, hw]
  have hv : ⟪profile F,v⟫_ℂ = (‖⟪profile F,v⟫_ℂ‖:ℂ) := by
    obtain ⟨a, ha, hv⟩ := ho
    rw [hv, Complex.norm_real, Real.norm_of_nonneg ha.le]
  have hEq : v = w := h₁.trans (by
    rw [hv, h₃, ← FrozenGround.overlap_real F w hpos, ← h₂])
  rwa [hEq]

/-- An analytic choice of the mode, agreeing with the positive ground
state at every nearby physical parameter, including at B = 0. -/
theorem positive_branch_mode :
    ∃ v : ℝ × ℝ → H F, AnalyticAt ℝ v (r.κ,r.B) ∧
      ∀ᶠ p in 𝓝 (r.κ,r.B), ‖v p‖ = 1 ∧
        family F r.hα r.h1 1 p (v p) = (branch F r.hα r.h1 p : ℂ) • v p ∧
        (0 ≤ p.2 → Nonnegative F (v p)) := by
  obtain ⟨v,hv,hev⟩ := branch_mode F r h hm
  refine ⟨v,hv,?_⟩
  have he : ∀ᶠ p in 𝓝 (r.κ,r.B), branch F r.hα r.h1 p < 2*d₀ r.α*(1+p.2) :=
    (branch_analytic F r h hm).continuousAt.eventually_lt
      (show ContinuousAt (fun p : ℝ × ℝ => 2*d₀ r.α*(1+p.2)) (r.κ,r.B) by fun_prop)
      (by rw [branch_physical]; exact hm)
  filter_upwards [he, hev, (continuous_fst.tendsto (r.κ,r.B)).eventually (lt_mem_nhds r.hk)]
    with p hm' hp hk
  refine ⟨hp.1,hp.2.1,fun hb => ?_⟩
  let q : Regime := ⟨r.α,p.1,p.2,r.hα,r.h1,hk,hb⟩
  have hq : branch F r.hα r.h1 p = m F (physical q) := branch_physical F q
  have hq' : family F r.hα r.h1 1 p = D F (physical q) := family_physical F q 1
  rw [hq] at hm'
  refine phase_nonnegative F q h hm' (v p) hp.1 ?_ hp.2.2
  rw [← hq', ← hq]
  exact hp.2.1

end Gsqg.FrozenBranch

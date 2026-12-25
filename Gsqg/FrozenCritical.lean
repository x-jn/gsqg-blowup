module

public import Gsqg.FrozenBranch
public import Gsqg.CriticalWindow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

/-!
# Analytic critical frequency

Lemma (fr:D)(iv). The derivative at zero shear is the one-sided derivative
of the physical crossing. The implicit equation supplies a real analytic
extension at every nonnegative shear, including the endpoint. Its slope
is the negative ratio of the two spectral derivatives.
-/

noncomputable section
open Filter Set
open scoped Topology ContDiff
open Gsqg.Weighted Gsqg.WeightedBlock Gsqg.CriticalBand Gsqg.CriticalWindow Gsqg.FrozenBranch

namespace Gsqg.FrozenCritical

/-- Implicit function theorem with a crossing specified on [0,∞). -/
theorem implicit_zero {m : ℝ × ℝ → ℝ} {k : ℝ → ℝ} {B : ℝ}
    (hb : 0 ≤ B) (hm : AnalyticAt ℝ m (k B,B)) (hc : ContinuousOn k (Ici 0))
    (hz : ∀ b, 0 ≤ b → m (k b,b) = 0)
    (hp : 0 < deriv (fun x => m (x,B)) (k B)) :
    (∃ e : ℝ → ℝ, AnalyticAt ℝ e B ∧ e =ᶠ[𝓝[Ici 0] B] k) ∧
    HasDerivWithinAt k
      (-deriv (fun b => m (k B,b)) B / deriv (fun x => m (x,B)) (k B)) (Ici 0) B := by
  let L := fderiv ℝ m (k B,B)
  have hd : HasFDerivAt m L (k B,B) := hm.differentiableAt.hasFDerivAt
  have h₁ : HasDerivAt (fun x => m (x,B)) (L (1,0)) (k B) :=
    hd.comp_hasDerivAt (k B) ((hasDerivAt_id' (k B)).prodMk (hasDerivAt_const (k B) B))
  have h₂ : HasDerivAt (fun b => m (k B,b)) (L (0,1)) B :=
    hd.comp_hasDerivAt B ((hasDerivAt_const B (k B)).prodMk (hasDerivAt_id' B))
  rw [h₁.deriv] at hp
  let G := fun p : ℝ × ℝ => m (p.2,p.1)
  have hG : AnalyticAt ℝ G (B,k B) :=
    hm.comp (f := fun p : ℝ × ℝ => (p.2,p.1)) (x := (B,k B)) (analyticAt_snd.prod analyticAt_fst)
  obtain ⟨e, he, heB, heq⟩ := Dispersion.implicit_branch (F := G) hG h₁ hp.ne'
  have ht : Tendsto (fun b => (b,k b)) (𝓝[Ici 0] B) (𝓝 (B,k B)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds (hc B hb)
  have he' : e =ᶠ[𝓝[Ici 0] B] k := by
    filter_upwards [ht.eventually heq, self_mem_nhdsWithin] with b h hb'
    exact h ((hz b hb').trans (hz B hb).symm)
  refine ⟨⟨e,he,he'⟩, ?_⟩
  have hk : HasDerivWithinAt k (deriv e B) (Ici 0) B :=
    he.differentiableAt.hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq he'.symm heB.symm
  have hz' : HasDerivWithinAt (fun _ => (0 : ℝ)) (L (deriv e B,1)) (Ici 0) B := by
    have hp := hd.comp_hasDerivWithinAt (f := fun b => (k b,b)) B (hk.prodMk (hasDerivAt_id' B).hasDerivWithinAt)
    refine hp.congr_of_eventuallyEq ?_ (hz B hb).symm
    filter_upwards [self_mem_nhdsWithin] with b h using (hz b h).symm
  have hzero : L (deriv e B,1) = 0 := by
    have hu := uniqueDiffOn_Ici (0:ℝ) B hb
    exact (hz'.derivWithin hu).symm.trans
      ((hasDerivAt_const B (0:ℝ)).hasDerivWithinAt.derivWithin hu)
  rw [show (deriv e B,1) = deriv e B • ((1,0) : ℝ × ℝ) + (0,1) by simp,
    map_add, map_smul, smul_eq_mul] at hzero
  have heder : -L (0,1) / L (1,0) = deriv e B :=
    (div_eq_iff hp.ne').mpr (by linarith)
  rw [h₁.deriv, h₂.deriv, heder]
  exact hk

variable {F : Front} {α B ρ : ℝ} (ha : 0 < α) (h1 : α < 1) (h : Thin α F)

def slopeB (ha : 0 < α) (h1 : α < 1) (h : Thin α F) (B : ℝ) :=
  deriv (fun b => branch F ha h1 (critical ha h1 h B,b)) B

def slopeK (ha : 0 < α) (h1 : α < 1) (h : Thin α F) (B : ℝ) :=
  deriv (fun k => branch F ha h1 (k,B)) (critical ha h1 h B)

theorem critical_zero (hb : 0 ≤ B) :
    branch F ha h1 (critical ha h1 h B,B) = 0 := by
  have hx := critical_spec ha h1 h hb
  rw [branch_eq_input F ha h1 hb hx.pos, hx.zero]

theorem critical_data (hb : 0 ≤ B) (hr : critical ha h1 h B ≤ ρ) :
    AnalyticAt ℝ (branch F ha h1) (critical ha h1 h B,B) ∧
    3/4 ≤ slopeB ha h1 h B ∧ slopeB ha h1 h B ≤ 5/4 ∧
    FrozenKernel.frequencyConstant α (3*ρ) / 2 * critical ha h1 h B ^ (α-2) ≤ slopeK ha h1 h B ∧
    slopeK ha h1 h B ≤ 2 * FrozenKernel.frequencyConstant α 0 * critical ha h1 h B ^ (α-2) := by
  let r : Regime := ⟨α, critical ha h1 h B, B, ha, h1, (critical_spec ha h1 h hb).pos, hb⟩
  have hm : m F (physical r) < 2*d₀ r.α*(1+r.B) := by
    rw [← branch_physical]
    change branch F ha h1 (critical ha h1 h B,B) < 2*d₀ α*(1+B)
    rw [critical_zero ha h1 h hb]
    have := d₀_pos ha h1
    positivity
  exact ⟨branch_analytic F r h hm, branch_derivatives F r h hm hr⟩

theorem slopes_pos (hb : 0 ≤ B) : 0 < slopeB ha h1 h B ∧ 0 < slopeK ha h1 h B := by
  obtain ⟨_,hl,_,hl',_⟩ := critical_data ha h1 h hb le_rfl
  exact ⟨lt_of_lt_of_le (by norm_num) hl,
    lt_of_lt_of_le (mul_pos (div_pos (FrozenKernel.frequencyConstant_pos h1 _) zero_lt_two)
      (Real.rpow_pos_of_pos (critical_spec ha h1 h hb).pos _)) hl'⟩

/-- At B = 0 this is a genuine two-sided analytic extension of the
physical crossing; no assertion is made about the arbitrary negative-B
values in the definition of critical. -/
theorem critical_implicit (hb : 0 ≤ B) :
    (∃ e : ℝ → ℝ, AnalyticAt ℝ e B ∧ e =ᶠ[𝓝[Ici 0] B] critical ha h1 h) ∧
    HasDerivWithinAt (critical ha h1 h) (-slopeB ha h1 h B / slopeK ha h1 h B) (Ici 0) B :=
  implicit_zero hb (critical_data ha h1 h hb le_rfl).1 (critical_continuous ha h1 h)
    (fun _ hb => critical_zero ha h1 h hb) (slopes_pos ha h1 h hb).2

theorem critical_analytic : AnalyticOn ℝ (critical ha h1 h) (Ici 0) := by
  intro b hb
  obtain ⟨e, he, he'⟩ := (critical_implicit ha h1 h hb).1
  exact he.analyticWithinAt.congr_of_eventuallyEq he'.symm (he'.eq_of_nhdsWithin hb).symm

theorem critical_smooth : ContDiffOn ℝ ∞ (critical ha h1 h) (Ici 0) :=
  (critical_analytic ha h1 h).contDiffOn_of_completeSpace

theorem critical_deriv (hb : 0 ≤ B) :
    derivWithin (critical ha h1 h) (Ici 0) B = -slopeB ha h1 h B / slopeK ha h1 h B ∧
    derivWithin (critical ha h1 h) (Ici 0) B < 0 := by
  have he := (critical_implicit ha h1 h hb).2.derivWithin (uniqueDiffOn_Ici _ _ hb)
  obtain ⟨hp,hq⟩ := slopes_pos ha h1 h hb
  exact ⟨he, he.trans_lt (div_neg_of_neg_of_pos (neg_neg_of_pos hp) hq)⟩

theorem critical_power_derivative (hb : 0 ≤ B) :
    derivWithin (fun b => critical ha h1 h b ^ (α-1)) (Ici 0) B =
      (1-α) * critical ha h1 h B ^ (α-2) * slopeB ha h1 h B / slopeK ha h1 h B := by
  have he := (critical_implicit ha h1 h hb).2.rpow_const (p := α-1)
    (Or.inl (critical_spec ha h1 h hb).pos.ne')
  rw [he.derivWithin (uniqueDiffOn_Ici _ _ hb), show α-1-1 = α-2 by ring]
  ring

private theorem ratio_bounds {a t p q L U : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hl : 0 < L) (hu : 0 < U) (hp : 3/4 ≤ p) (hp' : p ≤ 5/4)
    (hq : L*t ≤ q) (hq' : q ≤ U*t) :
    a*(3/4)/U ≤ a*t*p/q ∧ a*t*p/q ≤ a*(5/4)/L := by
  have hq₀ := (mul_pos hl ht).trans_le hq
  rw [div_le_div_iff₀ hu hq₀, div_le_div_iff₀ hq₀ hl]
  constructor
  · refine (mul_le_mul_of_nonneg_left hq' (show 0 ≤ a*(3/4) by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤ a*t*U by positivity)]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hq (show 0 ≤ a*(5/4) by positivity))
    linarith only [mul_le_mul_of_nonneg_left hp' (show 0 ≤ a*t*L by positivity)]

/-- In the power variable the shear derivative is bounded above and below
by strictly positive constants depending only on α. -/
theorem uniform_power_derivative (ha : 0 < α) (h1 : α < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ F, ∀ h : Thin α F, ∀ B ∈ Ici (0:ℝ),
      c ≤ derivWithin (fun b => critical ha h1 h b ^ (α-1)) (Ici 0) B ∧
      derivWithin (fun b => critical ha h1 h b ^ (α-1)) (Ici 0) B ≤ C := by
  obtain ⟨R,hR,high⟩ := high_scale ha h1
  have hl := div_pos (FrozenKernel.frequencyConstant_pos h1 (3*R)) zero_lt_two
  have hu := mul_pos zero_lt_two (FrozenKernel.frequencyConstant_pos h1 0)
  have hα := sub_pos.mpr h1
  refine ⟨_, _, div_pos (mul_pos hα (by norm_num : (0:ℝ)<3/4)) hu,
    div_pos (mul_pos hα (by norm_num : (0:ℝ)<5/4)) hl, ?_⟩
  intro F h B hb
  have hr := critical_le ha h1 h hb hR (high R le_rfl)
  obtain ⟨-,hp,hp',hq,hq'⟩ := critical_data ha h1 h hb hr
  rw [critical_power_derivative ha h1 h hb]
  exact ratio_bounds hα (Real.rpow_pos_of_pos (critical_spec ha h1 h hb).pos _) hl hu hp hp' hq hq'

end Gsqg.FrozenCritical

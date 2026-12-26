module

public import Gsqg.SourceQuadraticWindows
public import Gsqg.Plane.RealStrip.SourceQuadraticLift
public import Gsqg.Plane.RealStrip.LateOfRaw

@[expose] public section

/-!
# The two time windows for the quadratic source

Lemma 5.8, term T₃. The difference gains a factor equal to the sum of
the radii of the two perturbations. This permits charging the full C¹
norm even in the energy estimate. First form the residual on the whole
closed interval. Then remove the zero output and reuse one frequency
majorant on both sides of the joining time.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Gsqg.GraphFront Topology
namespace Gsqg.Plane.RealStrip.SourceQuadraticWindows
open Weighted (Front both)
open Mixed (mixed)
open VerticalJet (Jet)
open GraphLinear (Data)
open GraphLinearJet (space)
open GraphRemainder (kernelCost polynomial changes envelopeInput)
open SourceMajorant (Profile Scaled moment)
open SourceQuadratic (Inputs charge weightedSup)
open SourceCutoff (Mass massCost Prices)
open Wiener (analytic bracket)
open LateSpace (Params)
open Correction (Space raw)
open StripLinearLow (weight second slot tiny)
open StripLinearSplit (denom val)
open StripTimes (nextScale q)
open EvolutionPhysical (Slab)

set_option maxRecDepth 5000
set_option maxHeartbeats 600000

variable {F : Front} {p : Params} {a b c D : ℝ} {U V M : Profile}

export Gsqg.SourceQuadraticWindows
  (path_meas point price price_eq path width width_pos scale scale_pos cap cap_large expn
   joint_small Physical physical_params Valid valid Budget budget freqs Background lower
   positive profile envelope_eq Coeff restrictTime restrictTime_eq source zero_source
   continuous_source Output output same_price)

section Inputs
open Correction (jet jet_point jet_nonneg jet_mass)

def input (z : Space F p) (k : ℝ) := jet z 0 k + jet z 1 k

theorem input_nonneg (z : Space F p) (k : ℝ) : 0 ≤ input z k :=
  (jet_mass z).pos k

theorem input_meas (z : Space F p) : AEMeasurable (input z) mixed :=
  (Correction.fi_meas z 0).fun_add (Correction.fi_meas z 1)

theorem input_bound (z : Space F p) (k : ℝ) (s : Interval p) :
    Real.exp (p.ρ s * |k|) * ‖raw z k s‖ ≤ width p s * input z k := by
  rw [VerticalJet.norm_eq_sum,Fin.sum_univ_two,input,mul_add,mul_add]
  exact add_le_add ((jet_point z 0 k s.property).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (jet_nonneg z 0 k)))
    ((jet_point z 1 k s.property).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (jet_nonneg z 1 k)))

def majorant (z : Space F p) : Profile :=
  (input_meas z).ennreal_ofReal.mk (fun k => ENNReal.ofReal (input z k))

theorem majorant_eq (z : Space F p) :
    majorant z =ᵐ[mixed] fun k => ENNReal.ofReal (input z k) :=
  (input_meas z).ennreal_ofReal.ae_eq_mk.symm

theorem majorant_mass (z : Space F p) :
    moment mixed (majorant z) ≤ ENNReal.ofReal ‖z‖ :=
  bound_moment (jet_mass z) (majorant_eq z)

theorem majorant_meas (z : Space F p) : Measurable (majorant z) :=
  (input_meas z).ennreal_ofReal.measurable_mk

theorem majorant_pair (u v : Space F p) :
    moment mixed (majorant u + majorant v) ≤ ENNReal.ofReal (‖u‖+‖v‖) := by
  rw [SourceMajorant.moment_add (majorant_meas u),
    ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact add_le_add (majorant_mass u) (majorant_mass v)


theorem changes_scale (u v : Space F p) {P : Data (both F)} (s : Interval p) :
    Scaled mixed (p.ρ s)
      (changes P (toSpace u P.L P.scale s) (toSpace v P.L P.scale s))
      (ENNReal.ofReal (scale p P.L s)) (charge (majorant u+majorant v)) := by
  let f := fun k => ‖(toSpace u P.L P.scale s).val k‖ₑ +
    ‖(toSpace v P.L P.scale s).val k‖ₑ
  have hf : Measurable f :=
    (toSpace u P.L P.scale s).property.1.measurable.eNorm.add
      (toSpace v P.L P.scale s).property.1.measurable.eNorm
  have hp := P.scale
  rw [scale,ENNReal.ofReal_mul (width_pos p s).le]
  have he : changes P (toSpace u P.L P.scale s) (toSpace v P.L P.scale s) =
      fun k => f k * (1+Wiener.horizontal P.L k) := by
    funext k
    simp only [changes,Pi.add_apply,KernelSeries.density,f,add_mul]
  rw [he]
  refine SourceQuadratic.with_horizontal f (le_add_of_nonneg_right hp) hp
    (le_add_of_nonneg_left zero_le_one) hf ((majorant_meas u).add (majorant_meas v)) ?_
  filter_upwards [majorant_eq u,majorant_eq v,toSpace_ae u,toSpace_ae v] with k hu hv hx hy
  simp only [f,hx,hy,Pi.add_apply,hu,hv,analytic,mul_add,← ofReal_norm]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,← ENNReal.ofReal_mul (width_pos p s).le,
    ← ENNReal.ofReal_mul (width_pos p s).le]
  exact add_le_add (ENNReal.ofReal_le_ofReal (input_bound u k s))
    (ENNReal.ofReal_le_ofReal (input_bound v k s))

theorem difference_scale (u v : Space F p) (L : ℝ) (hL : 0 ≤ L) (s : Interval p) :
    Scaled mixed (p.ρ s)
      (KernelSeries.density L (toSpace u L hL s - toSpace v L hL s).val)
      (ENNReal.ofReal (scale p L s)) (charge (majorant (u-v))) := by
  rw [scale,ENNReal.ofReal_mul (width_pos p s).le]
  refine SourceQuadratic.with_horizontal
    (fun k => ‖(toSpace u L hL s - toSpace v L hL s).val k‖ₑ)
    (le_add_of_nonneg_right hL) hL (le_add_of_nonneg_left zero_le_one)
    (toSpace u L hL s - toSpace v L hL s).property.1.measurable.eNorm (majorant_meas _) ?_
  filter_upwards [majorant_eq (u-v),Correction.raw_sub u v,toSpace_ae u,toSpace_ae v]
    with k hm hh hx hy
  rw [Submodule.coe_sub,Pi.sub_apply,hx,hy,← hh,hm,analytic,← ofReal_norm,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,← ENNReal.ofReal_mul (width_pos p s).le]
  exact ENNReal.ofReal_le_ofReal (input_bound (u-v) k s)

end Inputs


section Residual
open SourceCoupling (atScale Family Represents)
open LateContraction (ball)
variable {f Λ B c₀ : ℝ} {lam shear : ℝ → ℝ} {n₆ n₇ : ℕ}

def prepare (w : Slab p.a p.T p.Q Λ f lam shear) (P : Data (both F))
    (x : Background F p lam) (u v : Space F p) : Inputs mixed (profile w P) where
  base := P
  hp _ := rfl
  hα _ := rfl
  hc _ := rfl
  hχ _ := rfl
  hL := continuousOn_iff_continuous_domRestrict.mp w.lip.choose_spec.continuousOn
  x := x.x
  u s := toSpace u (lam s) (positive w s).le s
  v s := toSpace v (lam s) (positive w s).le s
  hx := x.cont
  hu := toSpace_cont u (freqs p lam) (fun s => (positive w s).le)
  hv := toSpace_cont v (freqs p lam) (fun s => (positive w s).le)

def residual (w : Slab p.a p.T p.Q Λ f lam shear) (P : Data (both F))
    (x : Background F p lam) (u v : Space F p) (s : Interval p) (r : ℝ) (y : both F) (j : ℕ) :=
  GraphRemainder.residualTerm (profile w P s) (x.x s)
    (toSpace u (lam s) (positive w s).le s) (toSpace v (lam s) (positive w s).le s) j r y

/-- The frequency envelope is assembled before the power series,
using just the norm of the input ball for its perturbation part. -/
theorem full_envelope (w : Slab p.a p.T p.Q Λ f lam shear)
    (h : Valid p Λ) (hf : f ≤ B) (P : Data (both F))
    (x : Background F p lam) (u v : Space F p)
    (ha : cap B p.L * (‖u‖+‖v‖) ≤ 1/64) :
    ∃ U : Profile, bracket mixed 0 U ≤ 1/32 ∧
      ∀ s : Interval p, Scaled mixed (p.ρ s)
        (envelopeInput (profile w P s) (x.x s)
          (toSpace u (lam s) (positive w s).le s)
          (toSpace v (lam s) (positive w s).le s)) 1 U := by
  obtain ⟨A,hA,hx⟩ := x.small
  have hC : 0 ≤ cap B p.L := by linarith [cap_large B p.hL]
  have hg (s : Interval p) := changes_scale u v (P := profile w P s) s
  have hb : bracket mixed 0 A + ENNReal.ofReal (cap B p.L) *
      moment mixed (majorant u + majorant v) ≤ 1/32 := by
    refine (add_le_add hA (mul_le_mul_right (majorant_pair u v) _)).trans ?_
    rw [← ENNReal.ofReal_mul hC]
    refine (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ha)).trans ?_
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_div]
  obtain ⟨U,hU,hs⟩ := SourceQuadratic.common_envelope (T := Interval p)
    (R := fun s : Interval p => p.ρ s) (W := fun s : Interval p => scale p (lam s) s)
    _ _ hx hg (fun s => ENNReal.ofReal_le_ofReal (h.bounded w hf s))
    (hx (Classical.arbitrary _)).right ((majorant_meas u).add (majorant_meas v)) hb
  refine ⟨U,hU,fun s => ?_⟩
  exact (congrArg (fun F => Scaled mixed (p.ρ s) F 1 U)
    (envelope_eq (profile w P s) (x.x s) (toSpace u (lam s) (positive w s).le s)
      (toSpace v (lam s) (positive w s).le s))).mpr (hs s)

theorem whole_path (w : Slab p.a p.T p.Q Λ f lam shear)
    (h : Valid p Λ) (hf : f ≤ B) (P : Data (both F))
    (x : Background F p lam) (u v : Space F p)
    (hD : 1 ≤ D) (hlo : 1 ≤ D*f)
    (pay : Budget B p.L (price P D) (‖u‖+‖v‖)) :
    ∃ z : Coeff F p, Represents mixed (residual w P x u v) z ∧
      ∃ g : ℝ → ℝ, Mass g (price P D * (‖u‖+‖v‖) * ‖u-v‖) ∧
      ∀ᵐ k ∂mixed, k ≠ 0 → ∀ s : Interval p, Real.exp (p.ρ s * |k|) * ‖z k s‖ ≤
        scale p (lam s) s ^ 2 * g k := by
  obtain ⟨U,hs,hU⟩ := full_envelope w h hf P x u v pay.small
  have hl (s : Interval p) : 1 ≤ D * lam s :=
    hlo.trans (mul_le_mul_of_nonneg_left (lower w s) (zero_le_one.trans hD))
  have hr (s : Interval p) : 0 ≤ p.ρ s :=
    (p.radius _ ⟨p.ha.1.trans s.property.1,s.property.2⟩).1
  let d := prepare w P x u v
  obtain ⟨z,hx,hu,hv,hi,hg⟩ := path (T := Interval p) (Y := fun s : Interval p => scale p (lam s) s)
    (R := fun s : Interval p => p.ρ s) d (fun _ => rfl) hD hl hr
    (fun s => scale_pos s (positive w s).le)
    (add_nonneg (norm_nonneg u) (norm_nonneg v)) (norm_nonneg (u-v)) hs hU
    (fun s => changes_scale u v (P := profile w P s) s)
    (fun s => difference_scale u v (lam s) (positive w s).le s)
    ((majorant_meas u).add (majorant_meas v)) (majorant_meas _)
    (majorant_pair u v) (majorant_mass _)
  refine ⟨z.coeff,⟨hi,z.integrable,?_⟩,hg⟩
  intro s r y
  have e := z.identity s r y
  rw [hx,hu,hv] at e
  exact e


def energy (z : Space F p) :=
  LateContraction.energy p.Q p.a p.T p.h p.r₀ p.ω p.ρ (raw z)

/-- T₃ in Lemma 5.8 and the corresponding input to Proposition 5.9.
The two bounds of the raw linear solver use the same coefficient path.
The factor 1/16 in each component leaves room to sum the other sources. -/
theorem actual (hc : 0 < c₀) (n₆ n₇ : ℕ) (Λ : ℝ) (P₀ : Data (both F))
    {lo : ℝ} (hlo : 0 < lo) (B : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ {p : Params}, p.L = nextScale l →
      ∀ {f : ℝ}, f ∈ Icc lo B → ∀ {lam shear : ℝ → ℝ},
      ∀ (y : Physical p c₀ f Λ n₆ n₇ lam shear),
      ∀ (P : Data (both F)), P.α = P₀.α → P.c = P₀.c → P.p = P₀.p →
      ∀ (x : Background F p lam) (u v : Space F p),
      ‖u‖ ≤ ball p.Q → ‖v‖ ≤ ball p.Q →
      ∃ z : Coeff F p, Represents mixed (residual y.slab P x u v) z ∧
        ∃ v' j e : ℝ → ℝ, Output p lam z ‖u-v‖ v' j e ∧
          LateContraction.Difference p.L 1 ‖u-v‖ (energy (u-v)) v' j j e := by
  let D := 1+lo⁻¹
  have hD : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  have hl : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num)
  filter_upwards [hl.eventually (valid hc n₆ n₇ Λ),
    budget B (K := price P₀ D) ENNReal.toReal_nonneg] with l hg hbudget
  intro p hp f hf lam shear y P hα hc' hP x u v hu hv
  have hy := hg hp y
  have h₁ : 1 ≤ D * f :=
    (inv_mul_cancel₀ hlo.ne').symm.trans_le
      (mul_le_mul (le_add_of_nonneg_left zero_le_one) hf.1 hlo.le (zero_le_one.trans hD))
  have pay : Budget B p.L (price P D) (‖u‖+‖v‖) := by
    rw [same_price P P₀ hα hc' hP,hp]
    apply hbudget (by positivity)
    rw [two_mul,show q l = p.Q by rw [y.scale,hp]; rfl]
    exact add_le_add hu hv
  obtain ⟨z,hz,g,hg',hb⟩ := whole_path y.slab hy hf.2 P x u v hD h₁ pay
  have h := output y.slab hy hf.2 pay (norm_nonneg (u-v)) g hg' hb
  exact ⟨z,hz,_,_,_,h,h.difference (norm_nonneg _) (Correction.energy_nonneg (u-v))⟩

end Residual
end Gsqg.Plane.RealStrip.SourceQuadraticWindows

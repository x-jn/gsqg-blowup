module

public import Gsqg.Plane.RealStrip.SourceShearWindows
public import Gsqg.LateSourceTransport

@[expose] public section

/-!
# Shear comparison at a common correction

In the difference with zero exterior data only the product of the slow
graph with the full wave and correction remains. Keep the cubic factor
until after estimating the product in each of the two original windows.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Gsqg.GraphFront
namespace Gsqg.Plane.RealStrip.SourceShearWindows

open Weighted (Front both)
open LateSpace (Params)
open Correction (Space)
open SourceShear
open StripLinearLow (tiny)
open LateContraction (ball)
open Gsqg.LateSourceTransport (trace)
open Gsqg.LateSourceScale (Realizes)
open Gsqg.LateSourceAggregate (Price)
open Mixed (mixed)
open SourceCutoff (massCost)

set_option maxRecDepth 5500
set_option maxHeartbeats 650000

variable {F : Front} {p : Params} {K C D N ε : ℝ}

/-- Cost before upgrading the late weight from w to w₂. -/
def mixedCost (K C D N ε : ℝ) := K * (C * ((D + N) + K)) * ε^3

section Window

variable {I : Type*} [TopologicalSpace I] [CompactSpace I]
    {r e b w v s o : I → ℝ} {A B R : ℝ}
    {u z Z x : Signal I (both F)}

private theorem product_size (h : Rates r e b (fun _ => ε^3) w v s o A B R)
    (hε₀ : 0 ≤ ε) (hK : 1 ≤ K) (hb : ∀ t, |b t| ≤ K) (hv : ∀ t, v t ≤ w t)
    (hs : ∀ t, s t ≤ K * w t)
    (hu : Size r (fun _ => ε^3) u C) (hz : Size r w z D)
    (hZ : Size r v Z N) (hx : Size r s x 1) :
    Size r w (scale (-b) (times u (z+Z+x))) (mixedCost K C D N ε) := by
  have hk := zero_le_one.trans hK
  have h₁ := hZ.split h.tail h.tail_pos h.main h.main_pos hv
  have h₂ := hx.weaken h.perturb (fun t => (h.perturb_pos t).le) h.main h.main_pos hk hs
  rw [mul_one] at h₂
  have hw := (hz.add h₁ h.rad_pos).add h₂ h.rad_pos
  have hprod := hu.mul hw h.rad h.rad_pos
  have hε := pow_nonneg hε₀ 3
  rw [mixedCost,show K * (C * ((D+N)+K)) * ε^3 = (K*ε^3) * (C * ((D+N)+K)) by ring]
  refine hprod.reweight h.shear.neg (h.back.mul h.main) h.main h.main_pos (mul_nonneg hk hε) ?_
  intro t
  rw [Pi.neg_apply,Pi.mul_apply,abs_mul,abs_neg,abs_of_nonneg (mul_nonneg hε (h.main_pos t).le),
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hb t) hε) (h.main_pos t).le

end Window

variable {e b : ℝ → ℝ} {u z Z : Profile F}

/-- On the late window the large derivative slot costs only a polynomial
in Q relative to the first weight, also at the joining endpoint. -/
theorem late_pert_le (h : Clocks p ε K e b) {t : ℝ} (ht : t ∈ Right p) :
    pert p t ≤ K * w₁ p t := by
  have hq := zero_lt_one.trans_le p.w.large
  have hr := EvolutionFrozen.radius_pos p.w.amp p.h t
  have hm : EvolutionFrozen.radius p.h p.r₀ (-p.T) ≤ EvolutionFrozen.radius p.h p.r₀ t :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.1 p.w.mono))
      p.w.amp.le
  rw [pert,StripLinearSplit.denom,h.param,ite_eq_right (not_lt.mpr ht.1)]
  change w₁ p t * lateFactor p.L p.Q p.T p.h p.r₀ p.n₇ t ≤ _
  rw [lateFactor_eq,mul_comm (w₁ p t)]
  refine mul_le_mul_of_nonneg_right ?_ (p.w.omega.le.trans (p.w.low _))
  refine (add_le_add le_rfl ((div_le_iff₀ hr).mpr
    (mul_le_mul_of_nonneg_left hm (pow_nonneg hq.le (2*p.n₇))))).trans ?_
  exact (le_mul_of_one_le_left (by positivity) one_le_two).trans h.enough

def cross (b : ℝ → ℝ) (u z Z : Profile F) (x : Space F p) : Profile F :=
  scale (-b) (times u (z+Z+graph x))

theorem cross_trace (b : ℝ → ℝ) (u z Z : Profile F) (x : Space F p) :
    trace p (cross b u z Z x) = fun (t : Icc p.a 0) X y =>
      -(b t : ℂ) * trace p u t X y *
        (trace p z t X y + trace p Z t X y + trace p (graph x) t X y) := by
  funext t X y
  simp only [trace,cross,scale,times,VerticalJet.coordCLM_apply,Pi.neg_apply,Pi.add_apply,
    ← Complex.coe_smul,map_smul,map_add,VerticalJet.coord_zero_prod,
    mul_apply,smul_eq_mul,Complex.ofReal_neg,mul_assoc,mul_add]

/-- One polynomial cost suffices on each original window. -/
theorem mixed_estimates (h : Clocks p ε K e b) (i : Inputs p ε C D N u z Z)
    (hb : ∀ t ∈ Icc p.a 0, |b t| ≤ K) (x : Space F p) (hx : ‖x‖ ≤ ball p.Q) :
    First p (fun _ => p.ω) (cross b u z Z x) (mixedCost K C D N ε) ∧
    Last p (w₁ p) (cross b u z Z x) (mixedCost K C D N ε) := by
  have hball : ‖x‖ ≤ 1 := hx.trans
    (Real.rpow_le_one_of_one_le_of_nonpos p.w.large (by norm_num))
  have hε : 0 ≤ ε := h.square ▸ sq_nonneg p.δ
  refine ⟨product_size h.first hε h.Kpos (fun t => hb _
    ⟨t.property.1,t.property.2.trans (neg_nonpos.mpr h.finish)⟩) (fun _ => h.tail₀)
    (fun _ => le_rfl) i.slow₀ i.pair₀ i.tail₀ (Size.mono (Clocks.earlyZ h x) hball),?_⟩
  exact product_size h.last hε h.Kpos (fun t => hb _ ⟨h.start.trans t.property.1,t.property.2⟩)
    (fun t => h.tail₁ _ t.property) (fun t => late_pert_le h t.property)
    i.slow₁ i.pair₁ i.tail₁ (Size.mono (Clocks.lateZ h x) hball)

/-- Passage to the four controls loses just one inverse square root of
ε on the late window. The same mixed Fourier representative supplies
all controls, vanishes at zero and realizes the shear cross term. -/
theorem mixed_channels (h : Clocks p ε K e b) (i : Inputs p ε C D N u z Z)
    (hd : p.δ = tiny p.L) (hb : ∀ t ∈ Icc p.a 0, |b t| ≤ K)
    (x : Space F p) (hx : ‖x‖ ≤ ball p.Q) :
    let r := mixedCost K C D N ε
    ∃ B g j, Channels p (cross b u z Z x) B g j (2*r) (2*(tiny p.L)⁻¹*r) := by
  intro r
  have ht : 0 < tiny p.L := Real.exp_pos _
  obtain ⟨h₀,h₁⟩ := mixed_estimates h i hb x hx
  have h₂ : Last p (w₂ p) (cross b u z Z x) ((tiny p.L)⁻¹*r) := by
    refine Size.weaken h₁ h.last.main (fun t => (h.last.main_pos t).le)
      h.last.output h.last.output_pos (inv_nonneg.mpr ht.le) ?_
    intro t
    rw [le_inv_mul_iff₀ ht,← hd]
    exact le_add_of_nonneg_left (sq_nonneg _)
  obtain ⟨B,g,j,hg,hj,hw⟩ := glue h.start h.finish h.pos h₀ h₂
  have hr : 0 ≤ r := (integral_nonneg (μ := mixed) (f := massCost j)
    (fun k => mul_nonneg (by positivity) (hj.pos k))).trans hj.price
  exact ⟨B,g,j,channels hw hg hj (h.rate.trans (by norm_num)) h.pos
    (le_mul_of_one_le_left hr one_le_two) (mul_assoc _ _ _).symm.le⟩

theorem mixed_price (h : Clocks p ε K e b) (i : Inputs p ε C D N u z Z)
    (hd : p.δ = tiny p.L) (hb : ∀ t ∈ Icc p.a 0, |b t| ≤ K)
    (x : Space F p) (hx : ‖x‖ ≤ ball p.Q) (lam : ℝ → ℝ) :
    let r := mixedCost K C D N ε
    ∃ f, Realizes p f (fun (t : Icc p.a 0) X y => -(b t : ℂ) * trace p u t X y *
      (trace p z t X y + trace p Z t X y + trace p (graph x) t X y)) ∧
      Price p lam f (2*(tiny p.L)⁻¹*r) (2*r) := by
  intro r
  obtain ⟨B,g,j,hc⟩ := mixed_channels h i hd hb x hx
  refine ⟨row B,?_,Gsqg.LateSourceParts.shear hd hc lam⟩
  rw [← cross_trace]
  exact Gsqg.LateSourceTransport.realization ⟨h.start,neg_nonpos.mpr h.finish⟩ hc.2.2.2.1

section Uniform
open StripTimes (q epsilon nextScale)
open StripWave (amplitude)
open FirstScale (duration)

/-- Choose one polynomial for the whole frequency band. This also supplies
the ordinary budget, so the two estimates can use identical clocks. -/
theorem uniform_mixed (F : Front) (α C U : ℝ) {lo c₀ V : ℝ} (hlo : 0 < lo)
    (hc₀ : 0 < c₀) (hV : 0 ≤ V) (hN : 0 ≤ N) (n₆ n₇ : ℕ) :
    ∃ n : ℕ, ∀ᶠ l : ℝ in atTop, ∃ K H : ℝ,
      1 ≤ H ∧ Budget F (nextScale l) (q l) (epsilon l) K H (pairCost U V) N ∧
      mixedCost K H (pairCost U V) N (epsilon l) ≤ q l^n * epsilon l^3 ∧
      ∀ f ∈ Icc lo U, 1 ≤ H*f ∧
        Numbers α C l f (duration c₀ f (nextScale l)) K
          (q l^n₆ * amplitude (nextScale l) f (-duration c₀ f (nextScale l))) n₇ := by
  obtain ⟨n,hn⟩ := exists_nat_ge (3 + StripTimes.exponent α)
  let m := max n (max 2 (2*n₇+1))
  have hα : 3 + StripTimes.exponent α ≤ ((m+1:ℕ):ℝ) :=
    hn.trans (Nat.cast_le.mpr ((le_max_left _ _).trans (Nat.le_succ _)))
  let H := 1 + lo⁻¹
  have hH : 1 ≤ H := le_add_of_nonneg_right (inv_nonneg.mpr hlo.le)
  have hD : 0 ≤ pairCost U V := by unfold pairCost; positivity
  refine ⟨(m+1)+(1+(m+1)),?_⟩
  filter_upwards [numbers hc₀ hα (show max 2 (2*n₇+1) ≤ m from le_max_right _ _) C n₆,
    budgets F (zero_le_one.trans hH) hD hN (m+1), StripTimes.tendsto_q.eventually_ge_atTop 1,
    StripTimes.tendsto_q.eventually_ge_atTop (H*((pairCost U V + N)+1))] with l h h' hq hcost
  let K := q l^(m+1)
  have hK : 1 ≤ K := one_le_pow₀ hq
  have hk := zero_le_one.trans hK
  refine ⟨K,H,hH,h',?_,fun f hf => ⟨?_,h f (hlo.trans_le hf.1)⟩⟩
  · rw [mixedCost,pow_add,pow_add (q l) 1,pow_one]
    have he : 0 < epsilon l := Real.exp_pos _
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hk) (pow_nonneg he.le _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hcost hk)
    rw [mul_assoc H ((pairCost U V + N) + 1) K,add_mul (pairCost U V + N) 1 K,one_mul K]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (le_mul_of_one_le_right (add_nonneg hD hN) hK) le_rfl)
      (zero_le_one.trans hH)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hf.1 (zero_le_one.trans hH))
  unfold H
  rw [add_mul,inv_mul_cancel₀ hlo.ne']
  exact le_add_of_nonneg_left (by positivity)

end Uniform
end Gsqg.Plane.RealStrip.SourceShearWindows

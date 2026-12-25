module

public import Gsqg.FirstAnalyticMajorant
public import Gsqg.GraphFront
public import Gsqg.SourceCouplingUniform

@[expose] public section

/-!
# The first-strip coupling in the source difference of Proposition 5.13

The integer wave is evaluated on the full first lattice. Only its first
pair produces shifts. The error absorbs the loss of five powers in the
energy component and includes the two powers of the wave amplitude.
All coefficients are weighted at their own time.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Gsqg.GraphFront

namespace Gsqg.FirstNonlinearT

set_option maxRecDepth 5000

open Weighted (Front both)
open GraphBounds (weightedNorm)
open GraphFront (phi)
open GraphFrequency (StripMeasure)
open FirstAnalyticMajorant (size size_eq)
open Mixed (first firstGrid ae_atoms_iff)
open SourceMajorant (Profile moment moment_mono moment_scale moment_add Scaled)
open VerticalJet (Jet coord component component_eq)
open Wiener (analytic)

variable {N : ℕ} {I : Type*} {r : I → ℝ} {F : Front}
    {P : GraphLinear.Data (both F)} {L : ℝ} {d a b : ℝ≥0∞}

theorem first_measure (hN : 0 < N) : StripMeasure (first N hN) :=
  Or.inr ⟨N,hN,rfl⟩

/-- The energy in the graph multilinear estimates is the exact norm
in the first-strip linear problem. No comparison constant is lost. -/
theorem tau_eq (hp : P.p = Weighted.p F) (z : ℝ → Jet (both F) 1) (k : ℝ) :
    GraphLinear.tau P z k = ENNReal.ofReal (weightedNorm (phi F) (z k)) := by
  have hw (y : ℝ) (hy : y ∈ both F) : GraphLinear.phi P y = |F.φ y| := by
    rw [GraphLinear.phi,hp,Weighted.p]
    have h : |Real.sign y| = 1 := by
      rcases hy with h|h
      · rw [Real.sign_of_pos ((Weighted.left_pos F).trans_le h.1),abs_one]
      · have hneg : y < 0 := neg_pos.mp ((Weighted.left_pos F).trans_le h.1)
        rw [Real.sign_of_neg hneg,abs_neg,abs_one]
    rw [abs_mul,h,one_mul,abs_of_nonneg (sq_nonneg _),Real.sqrt_sq_eq_abs]
  rw [GraphLinear.tau,ModeContinuity.weighted,weightedNorm,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := both F)
      (f := fun y => ‖phi F y * Compactness.rep (coord (both F) 1 0 (z k)) y‖^2)
      (by intro y hy; simp [phi,GraphFront.phi_out F hy])]
  congr 2
  apply setIntegral_congr_fun (GraphFront.both_compact F).measurableSet
  intro y hy
  dsimp only
  rw [hw y hy,ModeContinuity.ext_apply _ hy,Compactness.rep_of_mem _ hy,
    norm_mul,phi,Complex.norm_real,Real.norm_eq_abs,component_eq _ _ (Nat.zero_le 1)]
  rfl

theorem size_le (hN : 0 < N) {g : I → Profile} {U : Profile}
    (h : ∀ t, ∀ᵐ k ∂first N hN, analytic (r t) k * g t k ≤ U k) :
    size N r g ≤ moment (first N hN) U := by
  rw [size_eq hN]
  apply lintegral_mono_ae
  refine ae_atoms_iff.mpr fun j => ?_
  rw [← Real.norm_eq_abs,ofReal_norm]
  exact mul_le_mul_right (iSup_le fun t => ae_atoms_iff.mp (h t) j) _

def amplitude (L : ℝ) := ENNReal.ofReal ((L⁻¹)^78)
def second (L : ℝ) := ENNReal.ofReal (L^2 * ((L⁻¹)^78)^2)
def attenuation (L : ℝ) := ENNReal.ofReal ((L⁻¹)^76)

theorem error_rate (hL : 0 < L) (ha : a ≤ ENNReal.ofReal L) :
    amplitude L ^ 2 * (a * (ENNReal.ofReal ((L⁻¹)^71) * d)) ≤
      ENNReal.ofReal ((L⁻¹)^226) * d := by
  refine (mul_le_mul_right (mul_le_mul_left ha _) _).trans_eq ?_
  rw [amplitude,← mul_assoc,← mul_assoc,← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  rw [← pow_mul,mul_right_comm,← pow_add,show 78*2+71 = 226+1 by norm_num,
    pow_succ,mul_assoc _ L⁻¹ L,inv_mul_cancel₀ hL.ne',mul_one]

theorem analytic_pos (r k : ℝ) : analytic r k ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'

def unweight (r : I → ℝ) (U : Profile) (t : I) (k : ℝ) := U k / analytic (r t) k

theorem unweight_eq (U : Profile) (t : I) (k : ℝ) :
    analytic (r t) k * unweight r U t k = U k :=
  ENNReal.mul_div_cancel (analytic_pos _ _) ENNReal.ofReal_ne_top


open SourceCoupling
open GraphLinear (tau)

variable {M T V U J : Profile} {m : ℝ≥0∞} {Λ : Fin 2 → ℝ≥0∞}

def cost (P : GraphLinear.Data (both F)) (m : ℝ≥0∞) :=
  H P * m + (K₀ P + K₁ P) * 8 * m

theorem cost_lt (P : GraphLinear.Data (both F)) (hm : m < ⊤) : cost P m < ⊤ := by
  obtain ⟨h₀,h₁,h₂,_⟩ := finite_constants P
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top h₂ hm, ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨h₀,h₁⟩) (by norm_num)) hm⟩

def graphEnvelope (P : GraphLinear.Data (both F)) (μ : Measure ℝ) (L : ℝ)
    (u v : Profile) (a : ℝ≥0∞) : Profile :=
  ((K₀ P + K₁ P) * (4 * amplitude L ^ 2 * a)) • body μ (amplitude L + second L) u v

theorem graph_mass (P : GraphLinear.Data (both F)) (hN : 0 < N)
    (hu : Measurable U) (hj : Measurable J) (hs : (amplitude L + second L) *
      moment (first N hN) U ≤ 1/32)
    (hm : moment (first N hN) U ≤ m) (hd : moment (first N hN) J ≤ d) :
    moment (first N hN) (graphEnvelope P (first N hN) L U J a) ≤
      cost P m * amplitude L ^ 2 * a * d := by
  have h : Measurable (body (first N hN) (amplitude L + second L) U J) :=
    Wiener.measurable_sandwich ..
  rw [graphEnvelope,moment_scale _ h]
  refine (mul_le_mul_right ((body_mass (first_measure hN) hu hj hs).trans
    (mul_le_mul' (mul_le_mul_left hm 2) hd)) _).trans ?_
  apply le_trans _ (mul_le_mul_left (mul_le_mul_left (mul_le_mul_left
    (show (K₀ P + K₁ P) * 8 * m ≤ cost P m from le_add_self) _) _) _)
  exact le_of_eq (by ring)


theorem graph_scalar {w u a₀ a₁ c₀ c₁ y₀ y₁ b : ℝ≥0∞}
    (hw : u*w ≤ 2*w^2) (hΛ : a₀ ≤ a₁)
    (h₀ : y₀ ≤ c₀ * (u * (w*a₀) * b))
    (h₁ : y₁ ≤ c₁ * (u * (w*a₁) * b + u * (w*a₀) * b)) :
    y₀ ≤ (c₀+c₁) * (4*w^2*a₀) * b ∧ y₁ ≤ (c₀+c₁) * (4*w^2*a₁) * b := by
  have h (a : ℝ≥0∞) : u * (w*a) * b ≤ 2*w^2*a*b := by
    rw [← mul_assoc u w a]
    exact mul_le_mul_left (mul_le_mul_left hw _) _
  constructor
  · refine h₀.trans ((mul_le_mul' (show c₀ ≤ c₀+c₁ from le_self_add) (h _)).trans ?_)
    rw [mul_assoc (c₀+c₁)]
    exact mul_le_mul_right (mul_le_mul_left (mul_le_mul_left
      (mul_le_mul_left (by norm_num : (2 : ℝ≥0∞) ≤ 4) _) _) _) _
  · refine h₁.trans ((mul_le_mul' (show c₁ ≤ c₀+c₁ from le_add_self)
      (add_le_add (h _) ((h _).trans (mul_le_mul_left (mul_le_mul_right hΛ _) _)))).trans_eq ?_)
    ring

variable {G : I → ℝ → Jet (both F) 1} {hN : 0 < N}


theorem controls (hL : 2 ≤ L) :
    second L * amplitude L ≤ 2 * attenuation L * amplitude L^2 ∧
    (amplitude L + second L) * (amplitude L + second L) * amplitude L ≤
      15 * attenuation L * amplitude L^2 ∧
    (amplitude L + second L) * amplitude L ≤ 2 * amplitude L^2 := by
  have hl : 0 < L := by linarith
  have hw : 0 ≤ (L⁻¹)^78 := by positivity
  obtain ⟨_,ha,hb,hc⟩ := late_controls (le_refl (0:ℝ)) hw hL
    (by rw [Real.sqrt_zero]; positivity) (by linarith)
  simpa only [w₂,amplitude,second,attenuation,Real.sqrt_zero,zero_mul,add_zero,
    zero_pow (by norm_num : 3 ≠ 0),ENNReal.ofReal_zero,zero_add,
    ENNReal.ofReal_pow hw] using And.intro ha (And.intro hb hc)

theorem energy_mass (P : GraphLinear.Data (both F)) (hN : 0 < N)
    (hu : Measurable U) (hv : Measurable V) (hs : (amplitude L + second L) *
      moment (first N hN) U ≤ 1/32)
    (hl : 0 < L) (hm : moment (first N hN) U ≤ m)
    (hc : energyCost P m ≤ ENNReal.ofReal L)
    (hd : moment (first N hN) V ≤ ENNReal.ofReal (L^5) * d) :
    moment (first N hN) ((amplitude L ^ 2) •
      energyError P (first N hN) (amplitude L + second L) (attenuation L) U V) ≤
      ENNReal.ofReal ((L⁻¹)^226) * d := by
  have hr : Measurable
      (energyError P (first N hN) (amplitude L + second L) (attenuation L) U V) :=
    measurable_const.fun_mul ((measurable_const.fun_mul (Wiener.measurable_star ..)).add
      (measurable_const.fun_mul (Wiener.measurable_sandwich ..)))
  rw [moment_scale _ hr]
  refine (mul_le_mul_right (energyError_rate P (first_measure hN) hu hv hs hl hd) _).trans
    (error_rate hl (le_trans ?_ hc))
  unfold energyCost
  exact add_le_add (mul_le_mul_right hm _) (mul_le_mul_right
    (mul_le_mul_left (mul_le_mul' hm hm) _) _)
abbrev Family (P : GraphLinear.Data (both F)) (hN : 0 < N) (L : ℝ) (r : I → ℝ)
    (M T : Profile) (G : I → ℝ → Jet (both F) 1) :=
  ∀ t : I, Direction (first N hN) P (r t) 0 (amplitude L) (second L) 0 M T (G t)

theorem graph_point (hL : 2 ≤ L) (hr : ∀ t, 0 ≤ r t)
    (Y : Family P hN L r M T G)
    (hΛ : Λ 0 ≤ Λ 1)
    (hz : ∀ (t : I) (i : Fin 2), Scaled (first N hN) (r t) (value (Y t).z.val i.val)
      (amplitude L * Λ i) J)
    (hs : (amplitude L + second L) * moment (first N hN) (M+T) ≤ 1/32)
    (t : I) (i : Fin 2) :
    ∀ᵐ k ∂first N hN, analytic (r t) k * ‖coord (both F) 1 i (G t k)‖ₑ ≤
      graphEnvelope P (first N hN) L (M+T) J (Λ i) k := by
  have ha : 0 + amplitude L + second L ≤ amplitude L + second L := by rw [zero_add]
  obtain ⟨A,hA,hG⟩ := (Y t).resolve (first_measure hN) (hr t) ha (by rwa [zero_add])
  have hg := T₁_graph (first_measure hN) (hr t) (Y t).control (Y t).add
    (hz t 0) (hz t 1) ha hA
  simp only [zero_add] at hg
  filter_upwards [hg,hG] with k hk he
  have hp := graph_scalar (controls hL).2.2 hΛ hk.1 hk.2
  rw [he,← VerticalJet.component_val]
  change analytic (r t) k * value (series A) i.val k ≤ _
  fin_cases i
  · exact hp.1
  · exact hp.2

def remainder (hN : 0 < N) (P : GraphLinear.Data (both F)) (L : ℝ) (U V : Profile) :=
  amplitude L ^ 2 • energyError P (first N hN) (amplitude L + second L) (attenuation L) U V

theorem energy_point (hp : P.p = Weighted.p F) (hL : 2 ≤ L) (hr : ∀ t, 0 ≤ r t)
    (Y : Family P hN L r M T G)
    (hz : ∀ t, Scaled (first N hN) (r t) (tau P (Y t).z.val) (amplitude L) V)
    (hm : moment (first N hN) M ≤ m)
    (hs : (amplitude L + second L) * moment (first N hN) (M+T) ≤ 1/32)
    (t : I) (j : ℤ) :
    let k := (j:ℝ) / N
    ENNReal.ofReal (weightedNorm (phi F) (G t k)) * analytic (r t) k ≤
      cost P m * amplitude L^2 * (V (k-1)+V (k+1)) + remainder hN P L (M+T) V k := by
  have ha : 0 + amplitude L + second L ≤ amplitude L + second L := by rw [zero_add]
  obtain ⟨A,hA,hG⟩ := (Y t).resolve (first_measure hN) (hr t) ha (by rwa [zero_add])
  obtain ⟨ha₁,ha₂,_⟩ := controls hL
  have hg := T₁_normalized (first_measure hN) (hr t) (Y t).control (Y t).add
    (hz t) hm ha hA (b := amplitude L ^ 2) (a := attenuation L)
    (by rw [sq]) (by rwa [zero_add]) (by rwa [zero_add])
  have ht := ae_atoms_iff.mp hg j
  have he : G t ((j:ℝ)/N) = series A ((j:ℝ)/N) := ae_atoms_iff.mp hG j
  simp only [zero_add, Mixed.firstGrid_apply,leading,Pi.add_apply] at ht
  rw [mul_add] at ht
  dsimp only
  rw [he,← tau_eq hp,mul_comm]
  refine ht.trans (add_le_add (le_trans ?_ (mul_le_mul_left (mul_le_mul_left
    (show H P * m ≤ cost P m from le_self_add) _) _)) le_rfl)
  exact le_of_eq (by ring)

/-- Estimates on the actual density of the first variation at the
integer wave. The inverse-transform condition inside Direction suffices
even if different times use different representatives off the grid. -/
theorem shifts [Nonempty I] (hp : P.p = Weighted.p F)
    (hL : 2 ≤ L) (hr : ∀ t, 0 ≤ r t) (Y : Family P hN L r M T G)
    (hΛ : Λ 0 ≤ Λ 1)
    (hz : ∀ (t : I) (i : Fin 2), Scaled (first N hN) (r t) (value (Y t).z.val i.val)
      (amplitude L * Λ i) J)
    (hv : ∀ t, Scaled (first N hN) (r t) (tau P (Y t).z.val) (amplitude L) V)
    (hm : moment (first N hN) (M+T) ≤ m)
    (hs : (amplitude L + second L) * m ≤ 1/32)
    (hc : energyCost P m ≤ ENNReal.ofReal L)
    (hj : moment (first N hN) J ≤ d)
    (hV : moment (first N hN) V ≤ ENNReal.ofReal (L^5) * d) :
    ∃ tail : I → Profile, size N r tail ≤ ENNReal.ofReal ((L⁻¹)^226) * d ∧
      (∀ t (j : ℤ), let k := (j:ℝ) / N
       ENNReal.ofReal (weightedNorm (phi F) (G t k)) * analytic (r t) k ≤
         cost P m * amplitude L^2 * (V (k-1)+V (k+1)) + analytic (r t) k * tail t k) ∧
      ∀ i : Fin 2, size N r (fun t k => ‖coord (both F) 1 i (G t k)‖ₑ) ≤
        cost P m * amplitude L^2 * Λ i * d := by
  obtain ⟨t₀⟩ := ‹Nonempty I›
  have hu := (Y t₀).control.leading_bound.right.add (Y t₀).control.tail_bound.right
  have h₀ := (mul_le_mul_right hm _).trans hs
  have hm' : moment (first N hN) M ≤ m :=
    (moment_mono (Eventually.of_forall fun k => show M k ≤ (M+T) k from le_self_add)).trans hm
  refine ⟨unweight r (remainder hN P L (M+T) V),?_,?_,?_⟩
  · refine (size_le hN ?_).trans
      (energy_mass P hN hu (hv t₀).right h₀ (by linarith) hm hc hV)
    intro t
    exact Eventually.of_forall fun k => le_of_eq (unweight_eq _ _ _)
  · intro t j
    dsimp only
    rw [unweight_eq]
    exact energy_point hp hL hr Y hv hm' h₀ t j
  · intro i
    exact (size_le hN (fun t => graph_point hL hr Y hΛ hz h₀ t i)).trans
      (graph_mass P hN hu (hz t₀ 0).right h₀ hm hj)

end Gsqg.FirstNonlinearT

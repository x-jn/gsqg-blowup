module

public import Gsqg.FirstPolynomial
public import Gsqg.FirstIntegral
public import Gsqg.FirstSeries
public import Gsqg.GraphFrequency

@[expose] public section

/-!
# The nonlinear periodic image in Proposition 5.13

Write q+1 for the positive index in the expansion of the primitive.
The coefficient w q is −∂ᵥ^(2q+2) E(r,0)/(2q+3)!. We construct the
series of differences in C¹ jets, then take the weighted time supremum
separately at each lattice point. The three seminorms use the same
Fourier representative.
-/

noncomputable section
namespace Gsqg.FirstNonlinearImage
open Set Filter MeasureTheory
open scoped ENNReal Gsqg.GraphFront
open Weighted (Front both)
open VerticalJet (coord coordCLM)
open FirstIntegral (R J X B Test pτ p₀ p₁)
open FirstPolynomial (value delta shift major height)
open FirstAnalyticMajorant (size base g)
open FirstSeries (cost)
open StarProduct (synth)
open Wiener (starPow bracket analytic Absolute)
open Mixed (first)

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 70000

variable {F : Front} {P l α C : ℝ} {N : ℕ} {hN : 0 < N}
    {U V W G H : ℝ → J F} {w : ℕ → C(R P,ℂ)}

attribute [local instance] Measure.Subtype.measureSpace
attribute [local instance] FirstIntegral.finiteFaces FirstIntegral.finitePeriod

/-- Taylor coefficients with the sign of the subtracted primitive. -/
def weights (d : ℕ → C(R P,ℂ)) (q : ℕ) : C(R P,ℂ) :=
  (-(↑(Nat.factorial (2*q+3)) : ℂ)⁻¹) • d (2*q+2)

def Bounds (P α C : ℝ) (w : ℕ → C(R P,ℂ)) : Prop :=
  ∀ q : ℕ, ‖w q‖ ≤ C^(2*q+2) * P ^ (-α-((2*q+2:ℕ):ℝ))

theorem weights_bound (d : ℕ → C(R P,ℂ)) (hC : 0 ≤ C) (hP : 0 < P)
    (h : ∀ n : ℕ, ∀ r, ‖d n r‖ ≤ C^n * (n.factorial:ℝ) * P ^ (-α-(n:ℝ))) :
    Bounds P α C (weights d) := by
  intro q
  let n := 2*q+2
  have hb : ‖d n‖ ≤ C^n * (n.factorial:ℝ) * P ^ (-α-(n:ℝ)) :=
    (ContinuousMap.norm_le _ (by positivity)).mpr (h n)
  rw [weights,norm_smul,norm_neg,norm_inv,Complex.norm_natCast]
  change ((n+1).factorial:ℝ)⁻¹ * ‖d n‖ ≤ C^n * P ^ (-α-(n:ℝ))
  rw [inv_mul_eq_div, div_le_iff₀ (by positivity), mul_right_comm]
  refine hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity))
  exact_mod_cast Nat.factorial_le (Nat.le_succ n)

/-- One term of the difference of the height integrals. -/
def term (hN : 0 < N) (l : ℝ) (U V : ℝ → J F) (w : ℕ → C(R P,ℂ))
    (q : ℕ) (x : ℝ) (y : both F) :=
  ∫ r : R P, ∫ t : both F, (GraphFront.signed F t * w q r) *
    (height (first N hN) U l x (r,t) y ^ (2*q+2+1) -
     height (first N hN) V l x (r,t) y ^ (2*q+2+1))

def radius (C P : ℝ) := ENNReal.ofReal (12*C/P)

def mag (p : Seminorm ℝ (J F)) (U : ℝ → J F) (k : ℝ) := ENNReal.ofReal (p (U k))

theorem one_term (hN : 0 < N) (hP : 0 < P) (hC : 0 ≤ C)
    (hu : Integrable U (first N hN)) (hv : Integrable V (first N hN))
    (hw : Bounds P α C w) (l : ℝ) (q : ℕ) :
    ∃ T : ℝ → J F, Integrable T (first N hN) ∧
      (∀ x y, coord (both F) 1 0 (synth (first N hN) T x) y = term hN l U V w q x y) ∧
      ∀ p, Test F p → ∀ᵐ k ∂first N hN,
        mag p T k ≤ ENNReal.ofReal (cost C P α) * radius C P ^ (2*q) *
        Wiener.star (first N hN) (starPow (first N hN) (major U V) (2*q+2)) (mag p (U-V)) k := by
  let n := 2*q+2
  obtain ⟨D,hd,he⟩ := FirstPolynomial.divided_graph hN hu hv P l n
  let Z (k : ℝ) := delta P l k (U k - V k)
  have hz : Integrable Z (first N hN) := FirstPolynomial.delta_integrable hN (hu.sub hv) P l
  obtain ⟨T,hi,ht,hp⟩ := StarProduct.product (Wiener.first_conv_ac N hN)
    (B F P (w q)) hd.integrable hz
  refine ⟨T,hi,?_,?_⟩
  · intro x y
    rw [ht,FirstIntegral.B_value,term]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    exact congrArg (fun a => (GraphFront.signed F t * w q r) * a) (he x (r,t) y)
  intro p h
  let M := ENNReal.ofReal (16*P*‖w q‖) * 12^n
  let a := starPow (first N hN) (major U V) n
  have hb := hp p h.continuous (fun k => M*a k) (fun k => 1*mag p (U-V) k)
    (FirstPolynomial.measurable_grid _ _) (FirstPolynomial.measurable_grid _ _) (by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hd.bound] with z hD
      have hv' := h.bound hP.le (w q) (D z.1) (Z z.2) (U z.2-V z.2)
        (fun t => ⟨shift l z.2 t.1, FirstPolynomial.shift_norm _ _ _,rfl⟩)
      refine (ENNReal.ofReal_le_ofReal hv').trans ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ofReal_norm,one_mul]
      unfold M
      rw [mul_assoc (ENNReal.ofReal (16*P*‖w q‖)) (12^n)]
      exact mul_le_mul_left (mul_le_mul_right hD _) _)
  filter_upwards [hb, FirstPolynomial.scale_star hN M 1 a (mag p (U-V))] with k h₁ h₂
  refine (h₁.trans_eq h₂).trans ?_
  rw [mul_one]
  exact mul_le_mul_left (FirstSeries.weight hC hP q (hw q)) _

private theorem tsum_seminorm {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (L : D →L[ℂ] E)
    {f : ℕ → D} (hf : Summable f) :
    ENNReal.ofReal ‖L (∑' q, f q)‖ ≤ ∑' q, ENNReal.ofReal ‖L (f q)‖ := by
  rw [(L.hasSum hf.hasSum).tsum_eq.symm]
  simp only [ofReal_norm]
  exact eNorm_tsum_le_tsum_eNorm

theorem test_sum {p : Seminorm ℝ (J F)} (h : Test F p) {f : ℕ → J F} (hf : Summable f) :
    ENNReal.ofReal (p (∑' q, f q)) ≤ ∑' q, ENNReal.ofReal (p (f q)) := by
  rcases h with rfl | rfl | rfl
  · exact tsum_seminorm (GraphEnergy.embed F 1) hf
  · exact tsum_seminorm (coord (both F) 1 0) hf
  exact tsum_seminorm (ContinuousLinearMap.id ℂ (J F)) hf

/-- Fourier representation of the whole difference. -/
structure Image (hN : 0 < N) (l : ℝ) (U V : ℝ → J F) (w : ℕ → C(R P,ℂ))
    (G : ℝ → J F) : Prop where
  integrable : Integrable G (first N hN)
  formula : ∀ x y, HasSum (fun q => term hN l U V w q x y)
    (coord (both F) 1 0 (synth (first N hN) G x) y)

theorem synth_sum {T : ℕ → ℝ → J F}
    (h : Absolute (first N hN) (analytic 0) T) (x : ℝ) :
    HasSum (fun q => synth (first N hN) (T q) x)
      (synth (first N hN) (fun k => ∑' q, T q k) x) := by
  have hw := Wiener.analytic_ge_one (le_refl 0)
  rw [h.synthesis hw]
  apply Summable.hasSum
  apply Summable.of_norm
  apply tsum_eNorm_ne_top_iff_summable_norm.mp
  refine (lt_of_le_of_lt (tsum_le_tsum fun q => ?_) (h.unweighted hw)).ne
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun k => ?_)
  apply le_of_eq
  rw [eNorm_eq_iff_norm_eq,norm_smul,Complex.norm_exp_ofReal_mul_I,one_mul]

theorem construct (hN : 0 < N) (hP : 0 < P) (hC : 0 ≤ C)
    (hu : Integrable U (first N hN)) (hv : Integrable V (first N hN))
    (hw : Bounds P α C w) (hd : radius C P ≤ 1/10)
    (hb : bracket (first N hN) 0 (major U V) ≤ 5) (l : ℝ) :
    ∃ G, Image hN l U V w G ∧
      ∀ p, Test F p → ∀ᵐ k ∂first N hN, mag p G k ≤ ENNReal.ofReal (cost C P α) *
        Wiener.star (first N hN) (g hN (radius C P) (major U V)) (mag p (U-V)) k := by
  choose T hi ht he using one_term hN hP hC hu hv hw l
  have h₁ : Test F (p₁ F) := Or.inr (Or.inr rfl)
  have hz : bracket (first N hN) 0 (mag (p₁ F) (U-V)) < ⊤ := by
    rw [show mag (p₁ F) (U-V) = fun k => ‖(U-V) k‖ₑ by
      funext k; rw [mag,FirstIntegral.p₁_eq,ofReal_norm]]
    rw [Wiener.bracket,Wiener.mass,lintegral_withDensity_eq_lintegral_mul₀
      (hu.sub hv).1.eNorm (Wiener.measurable_analytic 0).aemeasurable]
    simpa [analytic] using (hasFiniteIntegral_iff_eNorm.mp (hu.sub hv).2)
  have hab := FirstSeries.absolute hN hb hd hz (A := ENNReal.ofReal (cost C P α))
    ENNReal.ofReal_lt_top hi (by
      intro q
      simpa only [mag, FirstIntegral.p₁_eq, ofReal_norm] using he q _ h₁)
  have ha := Wiener.analytic_ge_one (le_refl 0)
  refine ⟨fun k => ∑' q, T q k,⟨hab.integrable ha,?_⟩,?_⟩
  · intro x y
    have hm := (coordCLM (both F) 1 0 y).hasSum (synth_sum hab x)
    simpa only [VerticalJet.coordCLM_apply, ht] using hm
  intro p hp
  have hs := FirstSeries.sum_le hN (U := fun q => mag p (T q)) (fun q => he q p hp)
  filter_upwards [hab.ae_summable ha,hs] with k hk hc
  exact (test_sum hp hk.of_norm).trans hc

theorem Image.unique (hg : Image hN l U V w G) (hh : Image hN l U V w H) :
    G =ᵐ[first N hN] H := by
  apply GraphFrequency.first_injective hg.integrable hh.integrable
  funext x
  apply VerticalJet.coord_zero_injective _ _ (GraphFront.both_local F) (GraphFront.unique_diff F)
  exact ContinuousMap.ext fun y => (hg.formula x y).unique (hh.formula x y)

section Differences

private theorem continuous_height (P : ℝ) (hu : Integrable U (first N hN))
    (l x : ℝ) (y : both F) :
    Continuous (fun z : FirstPolynomial.Y F P => height (first N hN) U l x z y) := by
  simp_rw [← FirstPolynomial.synth_graph hN hu]
  exact (coordCLM (both F) 1 0 y).continuous.comp
    (synth (first N hN) (FirstPolynomial.graph P l U) x).continuous

private def density (hN : 0 < N) (l : ℝ) (U V : ℝ → J F) (w : ℕ → C(R P,ℂ))
    (q : ℕ) (x : ℝ) (y : both F) (z : FirstPolynomial.Y F P) :=
  (GraphFront.signed F z.2 * w q z.1) *
    (height (first N hN) U l x z y ^ (2*q+2+1) -
     height (first N hN) V l x z y ^ (2*q+2+1))

private theorem density_integrable (hu : Integrable U (first N hN))
    (hv : Integrable V (first N hN)) (l : ℝ) (w : ℕ → C(R P,ℂ))
    (q : ℕ) (x : ℝ) (y : both F) :
    Integrable (density hN l U V w q x y) := by
  have hc : Continuous (density hN l U V w q x y) :=
    (((GraphFront.smooth_signed F).continuous.comp (continuous_subtypeVal.comp continuous_snd)).mul
      ((w q).continuous.comp continuous_fst)).mul
        (((continuous_height P hu l x y).pow _).sub ((continuous_height P hv l x y).pow _))
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem term_eq (hu : Integrable U (first N hN)) (hv : Integrable V (first N hN))
    (l : ℝ) (w : ℕ → C(R P,ℂ)) (q : ℕ) (x : ℝ) (y : both F) :
    term hN l U V w q x y = ∫ z, density hN l U V w q x y z := by
  have hi := density_integrable hu hv l w q x y
  rw [Measure.volume_eq_prod] at hi ⊢
  exact (integral_prod _ hi).symm

theorem term_sub (hu : Integrable U (first N hN)) (hv : Integrable V (first N hN))
    (hw : Integrable W (first N hN)) (l : ℝ) (w : ℕ → C(R P,ℂ))
    (q : ℕ) (x : ℝ) (y : both F) :
    term hN l U W w q x y - term hN l V W w q x y = term hN l U V w q x y := by
  rw [term_eq hu hw,term_eq hv hw,term_eq hu hv,
    ← integral_sub (density_integrable hu hw l w q x y) (density_integrable hv hw l w q x y)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [density, ← mul_sub, sub_sub_sub_cancel_right]

/-- This avoids picking unrelated representatives in a Lipschitz comparison.
The common subtracted profile may in particular be zero. -/
theorem Image.sub (hg : Image hN l U W w G) (hh : Image hN l V W w H)
    (hu : Integrable U (first N hN)) (hv : Integrable V (first N hN))
    (hw : Integrable W (first N hN)) : Image hN l U V w (G-H) := by
  refine ⟨hg.integrable.sub hh.integrable, fun x y => ?_⟩
  rw [FirstPolynomial.synth_sub hg.integrable hh.integrable, map_sub, sub_apply]
  simpa only [term_sub hu hv hw] using (hg.formula x y).sub (hh.formula x y)

end Differences

section Uniform
variable {I : Type*} {r : I → ℝ} {A D R₁ : I → ℝ → J F}

def jointInput (A D : I → ℝ → J F) (t : I) (k : ℝ) := ‖A t k‖ₑ + ‖D t k‖ₑ

theorem input_bound (hN : 0 < N) (hr : ∀ t, 0 ≤ r t)
    (h : size N r (jointInput A D) ≤ 1) (t : I) :
    bracket (first N hN) 0 (major (A t) (D t)) ≤ 5 :=
  (FirstSeries.bracket_le_size hN (base (jointInput A D)) t (hr t)).trans
    (FirstAnalyticMajorant.size_base hN h)

theorem exists_family (hN : 0 < N) (hP : 0 < P) (hC : 0 ≤ C)
    (ha : ∀ t, Integrable (A t) (first N hN))
    (hd : ∀ t, Integrable (D t) (first N hN)) (l : ℝ)
    (hw : Bounds P α C w) (hc : radius C P ≤ 1/10)
    (hr : ∀ t, 0 ≤ r t) (h : size N r (jointInput A D) ≤ 1) :
    ∃ T : I → ℝ → J F, ∀ t, Image hN l (A t) (D t) w (T t) := by
  choose T hT _ using fun t => construct hN hP hC (ha t) (hd t) hw hc
    (input_bound hN hr h t) l
  exact ⟨T,hT⟩

theorem pointwise (hN : 0 < N) (hP : 0 < P) (hC : 0 ≤ C)
    (hu : Integrable U (first N hN)) (hv : Integrable V (first N hN))
    (hw : Bounds P α C w) (hd : radius C P ≤ 1/10)
    (hb : bracket (first N hN) 0 (major U V) ≤ 5)
    (hg : Image hN l U V w G) {p : Seminorm ℝ (J F)} (hp : Test F p) :
    ∀ᵐ k ∂first N hN, mag p G k ≤ ENNReal.ofReal (cost C P α) *
      Wiener.star (first N hN) (g hN (radius C P) (major U V)) (mag p (U-V)) k := by
  obtain ⟨T,hT,ht⟩ := construct hN hP hC hu hv hw hd hb l
  filter_upwards [hg.unique hT, ht p hp] with k hk he
  simpa only [mag,hk] using he

def multiple (C P α : ℝ) : ℝ≥0∞ := ENNReal.ofReal (cost C P α) * 50

def mass (N : ℕ) (r : I → ℝ) (p : Seminorm ℝ (J F)) (A : I → ℝ → J F) :=
  size N r (fun t => mag p (A t))

/-- (st:E1) and (st:E1g) in the same three norms. -/
theorem st_E1 (hN : 0 < N) (hP : 0 < P) (hC : 0 ≤ C)
    (ha : ∀ t, Integrable (A t) (first N hN))
    (hd : ∀ t, Integrable (D t) (first N hN))
    (hw : Bounds P α C w) (hc : radius C P ≤ 1/10)
    (hr : ∀ t, 0 ≤ r t) (h : size N r (jointInput A D) ≤ 1)
    (hR : ∀ t, Image hN l (A t) (D t) w (R₁ t)) {p : Seminorm ℝ (J F)} (hp : Test F p) :
    mass N r p R₁ ≤ multiple C P α * mass N r p (A-D) := by
  rw [multiple,mul_assoc]
  exact FirstSeries.size_bound (w := fun t => mag p (R₁ t))
    (v := fun t => mag p (A t-D t)) hN hr h hc
    (fun t => pointwise hN hP hC (ha t) (hd t) hw hc (input_bound hN hr h t) (hR t) hp)

end Uniform

section Physical
set_option maxRecDepth 3600
open scoped Real
open FirstScale (waveCount)

def constant (α C A : ℝ) :=
  ENNReal.ofReal (16*(12*C)^2 * (A/(2*π))^(1+α)) * 50

theorem multiple_bound {L A : ℝ} (hα : 0 < α) (h₁ : α < 1)
    (hL : 2 ≤ L) (hl : l ∈ Ioc 0 A) (C : ℝ) :
    multiple C (2*π/(l/(waveCount α L:ℝ))) α ≤
      constant α C A * ENNReal.ofReal (L^400)⁻¹ := by
  let P := 2*π/(l/(waveCount α L:ℝ))
  have hm := hl.1
  have hA := hm.trans_le hl.2
  have hn : 0 < (waveCount α L:ℝ) := by
    have := (FirstScale.waveCount_bounds hα h₁ hL).2.1
    linarith
  have hp : 0 < P := by unfold P; positivity
  have he : P^(-1-α) = (l/(2*π)/(waveCount α L:ℝ))^(1+α) := by
    rw [show -1-α = -(1+α) by ring, Real.rpow_neg hp.le, ← Real.inv_rpow hp.le]
    congr 1
    unfold P
    field_simp
  have hu := (FirstScale.reciprocal_period_bounds hα h₁ hL
    (by positivity : 0 < l/(2*π)) (div_le_div_of_nonneg_right hl.2 (by positivity))).2
  rw [← he] at hu
  rw [multiple,constant,mul_right_comm _ 50,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 16*(12*C)^2 * (A/(2*π))^(1+α))]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  unfold cost
  rw [mul_assoc _ ((A/(2*π))^(1+α)), ← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

theorem actual {A : ℝ} (hα : 0 < α) (h₁ : α < 1) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ l ∈ Ioc 0 A,
      let P := 2*π/(l/(waveCount α L:ℝ))
      radius C P ≤ 1/10 ∧ multiple C P α ≤ constant α C A * ENNReal.ofReal (L^400)⁻¹ := by
  filter_upwards [eventually_ge_atTop (2:ℝ),FirstAnalyticMajorant.period_small
    hα h₁ (by positivity : 0 ≤ 12*C) A] with L hL hd
  exact fun l hl => ⟨hd l hl,multiple_bound hα h₁ hL hl C⟩

theorem wave_power {L : ℝ} {M B D x y : ℝ≥0∞} (hL : 0 < L)
    (hz : y ≤ M*x) (hm : M ≤ B*ENNReal.ofReal (L^400)⁻¹)
    (hx : x ≤ D*ENNReal.ofReal (L^78)⁻¹) :
    y ≤ B*D*ENNReal.ofReal (L^478)⁻¹ := by
  refine hz.trans ((mul_le_mul' hm hx).trans_eq ?_)
  rw [show L^478 = L^400*L^78 by rw [← pow_add],mul_inv,ENNReal.ofReal_mul (by positivity)]
  ac_rfl

theorem variation_power {L : ℝ} {M B d x y : ℝ≥0∞} (hL : 0 < L)
    (hz : y ≤ M*x) (hm : M ≤ B*ENNReal.ofReal (L^400)⁻¹)
    (hx : x ≤ ENNReal.ofReal (L^122)*d) :
    y ≤ B*ENNReal.ofReal (L^278)⁻¹*d := by
  refine hz.trans ((mul_le_mul' hm hx).trans_eq ?_)
  have he : ENNReal.ofReal (L^278)⁻¹ = ENNReal.ofReal (L^400)⁻¹*ENNReal.ofReal (L^122) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  rw [he]
  ac_rfl

/-- The fixed constants fit in the slack before the final L⁻⁴⁷⁶
and L⁻²⁶⁶ source bounds. -/
theorem absorb_constant {B : ℝ≥0∞} (hB : B < ⊤) (m j : ℕ) (hj : 0 < j) :
    ∀ᶠ L : ℝ in atTop, B * ENNReal.ofReal (L^(m+j))⁻¹ ≤ ENNReal.ofReal (L^m)⁻¹ := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop B.toReal] with L hL h
  have hp := zero_lt_one.trans_le hL
  have he : B ≤ ENNReal.ofReal (L^j) := by
    rw [← ENNReal.ofReal_toReal hB.ne]
    exact ENNReal.ofReal_le_ofReal (h.trans (le_self_pow₀ hL hj.ne'))
  refine (mul_le_mul_left he _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity),pow_add]
  congr 1
  field_simp

end Physical

end Gsqg.FirstNonlinearImage

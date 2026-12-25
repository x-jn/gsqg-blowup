module

public import Gsqg.GraphDuhamel
public import Gsqg.GraphEnergy
public import Gsqg.VerticalProduct

@[expose] public section

/-!
# The compact-period bilinear integral in the first strip

Integrate the product of two vertical jets against the signed profile and
a horizontal weight. The second slot can be a phased difference. In that
case the estimate holds in each of the three norms used in §5.
-/

noncomputable section
open MeasureTheory Set Filter
open Gsqg.Weighted (Front both)
open Gsqg.VerticalJet
open scoped Gsqg.GraphFront

namespace Gsqg.FirstIntegral

abbrev R (P : ℝ) := Set.Icc (-(P / 2)) (P / 2)
abbrev J (F : Front) := Jet (both F) 1
abbrev X (F : Front) (P : ℝ) := C(↥(R P) × ↥(both F), J F)

def pτ (F : Front) : Seminorm ℝ (J F) :=
  (normSeminorm ℝ _).comp ((GraphEnergy.embed F 1).restrictScalars ℝ).toLinearMap
def p₀ (F : Front) : Seminorm ℝ (J F) :=
  (normSeminorm ℝ _).comp ((coord (both F) 1 0).restrictScalars ℝ).toLinearMap
def p₁ (F : Front) : Seminorm ℝ (J F) := normSeminorm ℝ _

theorem pτ_eq (F : Front) (u : J F) :
    pτ F u = GraphBounds.weightedNorm (GraphFront.phi F) u :=
  (GraphEnergy.norm_embed F 1 u).symm
theorem p₀_eq (F : Front) (u : J F) :
    p₀ F u = ‖coord (both F) 1 0 u‖ := rfl
theorem p₁_eq (F : Front) (u : J F) : p₁ F u = ‖u‖ := rfl

def Test (F : Front) (p : Seminorm ℝ (J F)) : Prop := p = pτ F ∨ p = p₀ F ∨ p = p₁ F

variable {F : Front} {P : ℝ} {p : Seminorm ℝ (J F)}

theorem Test.continuous (hp : Test F p) : Continuous p := by
  rcases hp with rfl | rfl | rfl
  · exact (GraphEnergy.embed F 1).continuous.norm
  · exact (coord (both F) 1 0).continuous.norm
  · exact continuous_norm

theorem Test.small (hp : Test F p) (u : J F) : p u ≤ 3 / 2 * ‖u‖ := by
  rcases hp with rfl | rfl | rfl
  · exact (GraphEnergy.norm_le F 1 u).trans (mul_le_mul_of_nonneg_right
      ((Real.sqrt_le_iff).mpr (by constructor <;> norm_num)) (norm_nonneg _))
  · rw [p₀_eq]
    linarith [norm_coord_le (both F) 1 0 u, norm_nonneg u]
  · rw [p₁_eq]
    linarith [norm_nonneg u]

theorem Test.le (hp : Test F p) (u : J F) : p u ≤ 16 * ‖u‖ := by
  linarith [hp.small u, norm_nonneg u]

attribute [local instance] Measure.Subtype.measureSpace

local instance finiteFaces : IsFiniteMeasure (volume : Measure (both F)) := by
  have h : IsFiniteMeasureOnCompacts (volume : Measure (both F)) :=
    IsFiniteMeasureOnCompacts.comap' (volume : Measure ℝ) continuous_subtypeVal
      (MeasurableEmbedding.subtypeVal (GraphFront.both_compact F).measurableSet)
  infer_instance

local instance finitePeriod : IsFiniteMeasure (volume : Measure (R P)) := by
  have h : IsFiniteMeasureOnCompacts (volume : Measure (R P)) :=
    IsFiniteMeasureOnCompacts.comap' (volume : Measure ℝ) continuous_subtypeVal
      (MeasurableEmbedding.subtypeVal measurableSet_Icc)
  infer_instance

private theorem integrable {α β : Type} [TopologicalSpace α] [MeasurableSpace α]
    [BorelSpace α] [CompactSpace α] [SecondCountableTopology α]
    [NormedAddCommGroup β] {f : α → β} {μ : Measure α} [IsFiniteMeasure μ]
    (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

public def weight (F : Front) (t : both F) := ‖GraphFront.phi F t‖ ^ 2

private theorem cont_weight (F : Front) : Continuous (weight F) :=
  (((GraphFront.smooth_phi F).continuous.comp continuous_subtypeVal).norm).pow 2

private theorem mass (F : Front) : ∫ t, weight F t = 2 := by
  rw [← GraphFront.mass F, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := both F) (f := fun t => ‖GraphFront.phi F t‖^2) (by
      intro t ht
      simp [GraphFront.phi, GraphFront.phi_out F ht]),
    ← integral_subtype (GraphFront.both_compact F).measurableSet]
  rfl

private theorem sq_tau (u : J F) :
    ∫ t : both F, weight F t * ‖coord (both F) 1 0 u t‖^2 = (pτ F u)^2 := by
  change _ = ‖GraphEnergy.embedLinear F 1 u‖^2
  rw [GraphEnergy.norm_sq, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := both F) (f := fun t =>
      ‖GraphFront.phi F t * GraphEnergy.toFun F 1 u t‖^2) (by
      intro t ht
      simp [GraphFront.phi, GraphFront.phi_out F ht]),
    ← integral_subtype (GraphFront.both_compact F).measurableSet]
  exact integral_congr_ae (Eventually.of_forall fun t => by
    simp [GraphEnergy.toFun, mul_pow, weight])

private theorem weighted_value (u : J F) :
    ∫ t : both F, weight F t * ‖coord (both F) 1 0 u t‖ ≤ Real.sqrt 2 * pτ F u := by
  let f : both F → ℂ := fun t => GraphFront.phi F t
  let g : both F → ℂ := fun t => f t * coord (both F) 1 0 u t
  have hf : Continuous f := (GraphFront.smooth_phi F).continuous.comp continuous_subtypeVal
  have hg : Continuous g := hf.mul (coord (both F) 1 0 u).continuous
  have hf' : MemLp f 2 := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
    (integrable (hf.norm.pow 2))
  have hg' : MemLp g 2 := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mpr
    (integrable (hg.norm.pow 2))
  have hu : ∫ t, ‖g t‖^2 = (pτ F u)^2 := by
    simpa only [g, f, norm_mul, mul_pow, weight] using sq_tau u
  have hm : ∫ t, ‖f t‖^2 = 2 := mass F
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := volume) (f := f) (g := g)
    Real.HolderConjugate.two_two (by simpa using hf') (by simpa using hg')
  simp only [Real.rpow_two, hm, hu, ← Real.sqrt_eq_rpow, Real.sqrt_sq (apply_nonneg _ _)] at h
  simp only [g, norm_mul, ← mul_assoc, ← sq] at h
  exact h

theorem Test.value (hp : Test F p) (u : J F) :
    ∫ t : both F, weight F t * ‖coord (both F) 1 0 u t‖ ≤ 2 * p u := by
  rcases hp with rfl | hp
  · exact (weighted_value u).trans (mul_le_mul_of_nonneg_right
      ((Real.sqrt_le_iff).mpr (by constructor <;> norm_num)) (apply_nonneg _ _))
  have h : ‖coord (both F) 1 0 u‖ ≤ p u := by
    rcases hp with rfl | rfl
    · exact le_rfl
    · exact norm_coord_le _ _ _ _
  rw [← mass F, ← integral_mul_const]
  refine integral_mono (integrable ((cont_weight F).mul (coord (both F) 1 0 u).continuous.norm))
    ((integrable (cont_weight F)).mul_const _) fun t => ?_
  exact mul_le_mul_of_nonneg_left (((coord (both F) 1 0 u).norm_coe_le_norm t).trans h)
    (sq_nonneg _)

private theorem tau_product (u v : J F) :
    pτ F (prodCLM (both F) 1 u v) ≤ ‖u‖ * pτ F v := by
  have h := apply_nonneg (pτ F) v
  apply (sq_le_sq₀ (apply_nonneg _ _) (by positivity)).mp
  rw [← sq_tau, mul_pow, ← sq_tau, ← integral_const_mul, coord_zero_prod]
  refine integral_mono (integrable ((cont_weight F).mul
    ((coord (both F) 1 0 u * coord (both F) 1 0 v).continuous.norm.pow 2)))
    ((integrable ((cont_weight F).mul ((coord (both F) 1 0 v).continuous.norm.pow 2))).const_mul _)
    fun t => ?_
  simp only [mul_apply, norm_mul, mul_pow]
  rw [mul_left_comm (‖u‖^2)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (norm_coordCLM_le _ _ 0 t u) 2)
    (sq_nonneg _)) (sq_nonneg _)

theorem Test.product (hp : Test F p) (u v : J F) :
    p (prodCLM (both F) 1 u v) ≤ 3 * ‖u‖ * p v := by
  have h (a : ℝ) (ha : 0 ≤ a) : ‖u‖ * a ≤ 3 * ‖u‖ * a :=
    mul_le_mul_of_nonneg_right (by linarith [norm_nonneg u]) ha
  rcases hp with rfl | rfl | rfl
  · exact (tau_product u v).trans (h _ (apply_nonneg _ _))
  · rw [p₀_eq, p₀_eq, coord_zero_prod]
    exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (norm_coord_le _ _ _ _)
      (norm_nonneg _)).trans (h _ (norm_nonneg _)))
  · simpa only [p₁_eq, show (2:ℝ)^(1+1)-1 = 3 by norm_num] using
      norm_prodCLM_le (both F) 1 u v

theorem Test.scale (hp : Test F p) (a : ℂ) (u : J F) : p (a • u) = ‖a‖ * p u := by
  rcases hp with rfl | rfl | rfl
  · change ‖GraphEnergy.embed F 1 (a • u)‖ = ‖a‖ * ‖GraphEnergy.embed F 1 u‖
    rw [map_smul, norm_smul]
  · rw [p₀_eq, p₀_eq, map_smul, norm_smul]
  · exact norm_smul a u

set_option maxHeartbeats 500000 in
theorem Test.integral {α : Type} [MeasurableSpace α] {μ : Measure α}
    {f : α → J F} (hp : Test F p) (hf : Integrable f μ) :
    p (∫ z, f z ∂μ) ≤ ∫ z, p (f z) ∂μ := by
  rcases hp with rfl | rfl | rfl
  · change ‖GraphEnergy.embed F 1 (∫ z, f z ∂μ)‖ ≤ ∫ z, ‖GraphEnergy.embed F 1 (f z)‖ ∂μ
    rw [← (GraphEnergy.embed F 1).integral_comp_comm hf]
    exact norm_integral_le_integral_norm _
  · simp only [p₀_eq, ← (coord (both F) 1 0).integral_comp_comm hf]
    exact norm_integral_le_integral_norm _
  · exact norm_integral_le_integral_norm f

/-- The integrand is a continuous jet, including its first derivative. -/
def density (F : Front) (P : ℝ) (w : C(R P,ℂ)) (u v : X F P)
    (z : R P × both F) : J F :=
  (GraphFront.signed F z.2 * w z.1) • prodCLM (both F) 1 (u z) (v z)

theorem continuous_density (w : C(R P,ℂ)) (u v : X F P) :
    Continuous (density F P w u v) :=
  (((GraphFront.smooth_signed F).continuous.comp
    (continuous_subtypeVal.comp continuous_snd)).mul (w.continuous.comp continuous_fst)).smul
      (((prodCLM (both F) 1).continuous.comp u.continuous).clm_apply v.continuous)

theorem integrable_density (w : C(R P,ℂ)) (u v : X F P) :
    Integrable (density F P w u v) := integrable (continuous_density w u v)

public def linear (F : Front) (P : ℝ) (w : C(R P,ℂ)) : X F P →ₗ[ℂ] X F P →ₗ[ℂ] J F :=
  LinearMap.mk₂ ℂ (fun u v : X F P => ∫ z, density F P w u v z)
    (by
      intro u u' v
      rw [← integral_add (integrable_density w u v) (integrable_density w u' v)]
      simp only [density, add_apply, map_add, smul_add])
    (by
      intro a u v
      rw [← integral_smul]
      simp only [density, smul_apply, map_smul,
        smul_comm _ a])
    (by
      intro u v v'
      rw [← integral_add (integrable_density w u v) (integrable_density w u v')]
      simp only [density, add_apply, map_add, smul_add])
    (by
      intro a u v
      rw [← integral_smul]
      simp only [density, smul_apply, map_smul, smul_comm _ a])

private theorem signed_bound (t : both F) : ‖GraphFront.signed F t‖ ≤ weight F t := by
  have hs : |Real.sign t| ≤ 1 := by
    rcases Real.sign_apply_eq (t:ℝ) with h|h|h <;> norm_num [h]
  simp only [GraphFront.signed, GraphFront.phi, Weighted.p, weight, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) hs

private theorem period_length (P : ℝ) : (∫ _ : R P, (1 : ℝ)) = max P 0 := by
  rw [integral_subtype (s := R P) measurableSet_Icc (fun _ => (1 : ℝ)),
    setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc]
  congr 1
  ring

private theorem Test.pointwise (hp : Test F p) (w : C(R P,ℂ)) (u v : X F P)
    (z : R P × both F) :
    p (density F P w u v z) ≤ (3 * ‖w‖ * ‖u‖) * (weight F z.2 * p (v z)) := by
  rw [density, hp.scale, norm_mul]
  calc
    _ ≤ (weight F z.2 * ‖w‖) * (3 * ‖u‖ * p (v z)) := by
      have hw : 0 ≤ weight F z.2 := sq_nonneg _
      refine mul_le_mul (mul_le_mul (signed_bound z.2) (w.norm_coe_le_norm z.1)
        (norm_nonneg _) hw) ((hp.product _ _).trans ?_) (apply_nonneg _ _) (by positivity)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (u.norm_coe_le_norm z) (by norm_num)) (apply_nonneg _ _)
    _ = _ := by ring

set_option maxHeartbeats 500000 in
private theorem Test.majorize (hp : Test F p) (w : C(R P,ℂ)) (u v : X F P)
    {g : both F → ℝ} (hg : Continuous g) (hv : ∀ z, p (v z) ≤ g z.2) :
    p (linear F P w u v) ≤ (3 * ‖w‖ * ‖u‖) * (max P 0 * ∫ t, weight F t * g t) := by
  have h := (cont_weight F).mul hg
  let b := 3 * ‖w‖ * ‖u‖
  refine (hp.integral (integrable_density w u v)).trans ?_
  calc
    _ ≤ ∫ z : R P × both F, b * (weight F z.2 * g z.2) := by
      refine integral_mono (integrable (hp.continuous.comp (continuous_density w u v)))
        ((integrable (h.comp continuous_snd)).const_mul b) fun z => ?_
      exact (hp.pointwise w u v z).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hv z) (sq_nonneg _)) (by positivity))
    _ = _ := by
      rw [integral_const_mul, ← period_length, Measure.volume_eq_prod]
      congr 1
      simpa only [one_mul] using integral_prod_mul
        (μ := (volume : Measure (R P))) (ν := (volume : Measure (both F)))
        (fun _ => (1 : ℝ)) (fun t => weight F t * g t)

public theorem linear_bound (w : C(R P,ℂ)) (u v : X F P) :
    ‖linear F P w u v‖ ≤ (6 * max P 0 * ‖w‖) * ‖u‖ * ‖v‖ := by
  have hp : Test F (p₁ F) := Or.inr (Or.inr rfl)
  refine (hp.majorize w u v (g := fun _ => ‖v‖) continuous_const
    (fun z => v.norm_coe_le_norm z)).trans ?_
  rw [integral_mul_const, mass]
  exact le_of_eq (by ring)

/-- The signed profile is included in B. The argument w is the horizontal
weight on the central period. Neither argument is extended beyond the period. -/
def B (F : Front) (P : ℝ) (w : C(R P,ℂ)) : X F P →L[ℂ] X F P →L[ℂ] J F :=
  (linear F P w).mkContinuous₂ (6 * max P 0 * ‖w‖) (linear_bound w)

theorem B_eq (F : Front) (P : ℝ) (w : C(R P,ℂ)) (u v : X F P) :
    B F P w u v = ∫ z, density F P w u v z := rfl

theorem B_norm (F : Front) (P : ℝ) (w : C(R P,ℂ)) (u v : X F P) :
    ‖B F P w u v‖ ≤ 6 * max P 0 * ‖w‖ * ‖u‖ * ‖v‖ := linear_bound w u v

theorem B_value (F : Front) (P : ℝ) (w : C(R P,ℂ)) (u v : X F P) (y : both F) :
    coord (both F) 1 0 (B F P w u v) y =
      ∫ r : R P, ∫ t : both F, (GraphFront.signed F t * w r) *
        (coord (both F) 1 0 (u (r,t)) y * coord (both F) 1 0 (v (r,t)) y) := by
  let L := coordCLM (both F) 1 0 y
  have hi := integrable_density w u v
  change L (∫ z, density F P w u v z) = _
  rw [← L.integral_comp_comm hi]
  have h : Integrable (fun z => L (density F P w u v z)) :=
    integrable (L.continuous.comp (continuous_density w u v))
  rw [Measure.volume_eq_prod] at h ⊢
  rw [integral_prod _ h]
  simp only [density, map_smul, smul_eq_mul, L, coordCLM_apply, coord_zero_prod, mul_apply]

/-- The estimate for the subtracted second input. Its complex phase can
depend on either parameter. In the weighted norm the sampled value of ζ
is controlled only after integration over both faces. -/
theorem Test.bound (hp : Test F p) (hP : 0 ≤ P) (w : C(R P,ℂ)) (u v : X F P) (ζ : J F)
    (hv : ∀ z, ∃ a : ℂ, ‖a‖ = 1 ∧
      v z = ζ - GraphDuhamel.constant F (a * coord (both F) 1 0 ζ z.2)) :
    p (B F P w u v) ≤ 16 * P * ‖w‖ * ‖u‖ * p ζ := by
  let g : both F → ℝ := fun t => p ζ + 3 / 2 * ‖coord (both F) 1 0 ζ t‖
  have hg : Continuous g := continuous_const.add
    (continuous_const.mul (coord (both F) 1 0 ζ).continuous.norm)
  have hv' (z : R P × both F) : p (v z) ≤ g z.2 := by
    obtain ⟨a,ha,he⟩ := hv z
    rw [he]
    dsimp only [g]
    refine (map_sub_le_add p ζ _).trans (add_le_add le_rfl ((hp.small _).trans ?_))
    rw [GraphDuhamel.constant_norm, norm_mul, ha, one_mul]
  have hi : ∫ t, weight F t * g t ≤ 5 * p ζ := by
    simp only [g, mul_add, mul_left_comm (weight F _) (3 / 2 : ℝ)]
    have hs : Integrable (fun t : both F => weight F t * ‖coord (both F) 1 0 ζ t‖) :=
      integrable ((cont_weight F).mul (coord (both F) 1 0 ζ).continuous.norm)
    rw [integral_add ((integrable (cont_weight F)).mul_const (p ζ)) (hs.const_mul (3 / 2 : ℝ)),
      integral_mul_const, mass, integral_const_mul]
    linarith [hp.value ζ]
  refine (hp.majorize w u v hg hv').trans ?_
  rw [max_eq_left hP]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi hP)
    (by positivity : 0 ≤ 3 * ‖w‖ * ‖u‖)).trans ?_
  have h := apply_nonneg p ζ
  linarith [show 0 ≤ P * ‖w‖ * ‖u‖ * p ζ by positivity]

/-- The exact weighted Cauchy–Schwarz estimate used directly before
(st:E1). No pointwise control in the energy norm is needed. -/
theorem signed_value (F : Front) (u : J F) :
    (∫ t : both F, ‖GraphFront.signed F t‖ * ‖coord (both F) 1 0 u t‖)
      ≤ Real.sqrt 2 * pτ F u := by
  have hc : Continuous (fun t : both F => GraphFront.signed F t) :=
    (GraphFront.smooth_signed F).continuous.comp continuous_subtypeVal
  refine le_trans ?_ (weighted_value u)
  refine integral_mono (integrable (hc.norm.mul (coord (both F) 1 0 u).continuous.norm))
    (integrable ((cont_weight F).mul (coord (both F) 1 0 u).continuous.norm)) fun t => ?_
  exact mul_le_mul_of_nonneg_right (signed_bound t) (norm_nonneg _)


end Gsqg.FirstIntegral

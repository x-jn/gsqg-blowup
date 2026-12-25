module

public import Gsqg.StripSourceSix
public import Gsqg.GraphBounds
public import Mathlib.MeasureTheory.Constructions.UnitInterval

@[expose] public section

/-!
# Averaging the rescaled exterior field along the graph segment

Lemma 5.8(ii), term T₆. We take the frequency products with values in
C([0,1], C¹(E)), so the entire segment has a common exceptional set
and integration in the interpolation parameter is a bounded linear map.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Gsqg.CompositionCauchy
namespace Gsqg.StripSourceAverage

set_option maxHeartbeats 1400000
open VerticalJet StarProduct AnalyticGraph Mixed
open Wiener (joint star mixed_conv_ac)
open ModeLeibniz (profile)

abbrev Majorant := ℝ → ℝ≥0∞

def total (g : Majorant) : ℝ≥0∞ := ∫⁻ k, g k ∂mixed

variable {ρ : ℝ} {g h u v : Majorant}

theorem star_total (g h : Majorant) :
    total (star mixed g h) ≤ total g * total h := by
  have he (w : Majorant) : Wiener.bracket mixed 0 w = total w := by
    simp [Wiener.bracket,Wiener.mass,Wiener.analytic,total,withDensity_apply]
  simpa only [he] using Wiener.bracket_star mixed_conv_ac (le_refl (0:ℝ)) g h

/-- Submultiplicativity at a fixed radius, before comparison with
time-independent majorants. The factors need only be a.e. measurable. -/
theorem weighted_star (hρ : 0 ≤ ρ) (hu : AEMeasurable u mixed)
    (hv : AEMeasurable v mixed)
    (hg : joint 1 ρ 1 * u ≤ᵐ[mixed] g) (hh : joint 1 ρ 1 * v ≤ᵐ[mixed] h) :
    joint 1 ρ 1 * star mixed u v ≤ᵐ[mixed] star mixed g h := by
  have hw := Wiener.measurable_joint 1 ρ 1
  refine EventuallyLE.trans ?_ (CompositionSeries.star_mono mixed_conv_ac hg hh)
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (hw.mul (Wiener.measurable_star ..))
  intro s hs _
  rw [← withDensity_apply _ hs, ← withDensity_apply _ hs, mul_comm (joint 1 ρ 1),
    mul_comm (joint 1 ρ 1) u, mul_comm (joint 1 ρ 1) v,
    withDensity_mul _ (Wiener.measurable_star ..) hw, Wiener.star_spec mixed_conv_ac,
    Wiener.star_spec mixed_conv_ac,withDensity_mul₀ hu hw.aemeasurable,
    withDensity_mul₀ hv hw.aemeasurable]
  exact Wiener.weighted_conv_le _ _ hw hw hw (Wiener.joint_add 1 hρ zero_le_one) s

def Bound {X : Type*} [NormedAddCommGroup X] (r : ℝ) (F : ℝ → X) (M : Majorant) : Prop :=
  ∀ᵐ k ∂mixed, joint 1 r 1 k * ‖F k‖ₑ ≤ M k

section Product
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
  {F : ℝ → X} {G : ℝ → Y}

theorem Bound.mass (hf : Bound ρ F g) : AnalyticGraph.mass mixed 1 ρ 1 F ≤ total g :=
  lintegral_mono_ae (by filter_upwards [hf] with k hk; exact (mul_comm _ _).trans_le hk)

theorem Bound.graph (hf : Bound ρ F g) (hF : AEStronglyMeasurable F mixed)
    (hg : total g < ⊤) : IsGraph mixed 1 ρ 1 F := ⟨hF,hf.mass.trans_lt hg⟩

theorem Bound.contract (hf : Bound ρ F g) (h : ∀ k, ‖G k‖ ≤ ‖F k‖) : Bound ρ G g := by
  filter_upwards [hf] with k hk
  exact (mul_le_mul_right (by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal (h k)) _).trans hk

variable [NormedSpace ℂ X] [NormedSpace ℂ Y] [NormedSpace ℂ Z]
    [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Z]

theorem weighted_product (hρ : 0 ≤ ρ) (B : X →L[ℂ] Y →L[ℂ] Z)
    (hb : ∀ x y, ‖B x y‖ ≤ ‖x‖ * ‖y‖)
    (hF : Integrable F mixed) (hG : Integrable G mixed)
    (hf : Bound ρ F g) (hh : Bound ρ G h) :
    ∃ H : ℝ → Z, Integrable H mixed ∧
      (∀ x, synth mixed H x = B (synth mixed F x) (synth mixed G x)) ∧
      Bound ρ H (star mixed g h) := by
  obtain ⟨H,hH,hx,hp⟩ := StarProduct.product mixed_conv_ac B hF hG
  have hk := hp (normSeminorm ℝ Z) continuous_norm _ _ hF.1.eNorm hG.1.eNorm (by
    refine ae_of_all _ fun z => ?_
    rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hb _ _))
  refine ⟨H,hH,hx,?_⟩
  filter_upwards [hk,weighted_star hρ hF.1.eNorm hG.1.eNorm hf hh] with k h₁ h₂
  rw [← ofReal_norm]
  exact (mul_le_mul_right h₁ _).trans h₂

end Product

section Segment

variable {E : Set ℝ} [CompactSpace E]

/-- In the sum norm the first-order jet product has constant one. -/
theorem prod_one (u v : Jet E 1) : ‖prodCLM E 1 u v‖ ≤ ‖u‖ * ‖v‖ := by
  rw [norm_eq_sum,Fin.sum_univ_two,norm_eq_sum E 1 u,Fin.sum_univ_two,
    norm_eq_sum E 1 v,Fin.sum_univ_two,coord_zero_prod,CompositionFirst.coord_one]
  refine (add_le_add (norm_mul_le _ _) ((norm_add_le _ _).trans
    (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)))).trans ?_
  rw [add_mul,mul_add,mul_add]
  linarith only [mul_nonneg (norm_nonneg (coord E 1 1 u)) (norm_nonneg (coord E 1 1 v))]

abbrev Curve (E : Set ℝ) [CompactSpace E] := C(unitInterval, Jet E 1)

def times (u v : Curve E) : Curve E :=
  ⟨fun t => prodCLM E 1 (u t) (v t), by fun_prop⟩

theorem times_bound (u v : Curve E) : ‖times u v‖ ≤ ‖u‖ * ‖v‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
  exact (prod_one (u t) (v t)).trans
    (mul_le_mul (u.norm_coe_le_norm t) (v.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg _))

def timesCLM : Curve E →L[ℂ] Curve E →L[ℂ] Curve E :=
  (LinearMap.mk₂ ℂ times
    (by intros; ext t; simp [times])
    (by intros; ext t; simp [times])
    (by intros; ext t; simp [times])
    (by intros; ext t; simp [times])).mkContinuous₂ 1
    (fun u v => by rw [one_mul]; exact times_bound u v)

def pathWeight (w : C(unitInterval,ℂ)) : Jet E 1 →L[ℂ] Curve E :=
  (LinearMap.mk (R := ℂ) (M := Jet E 1) (M₂ := Curve E)
    ⟨fun f => ⟨fun θ => w θ • f, by fun_prop⟩,
      by intros; ext θ; simp [smul_add]⟩
    (by intro c u; apply ContinuousMap.ext; intro θ; exact smul_comm (w θ) c u)).mkContinuous ‖w‖ (by
      intro u
      refine (ContinuousMap.norm_le _ (by positivity)).mpr fun θ => ?_
      exact (norm_smul (w θ) u).trans_le (mul_le_mul_of_nonneg_right
        (w.norm_coe_le_norm θ) (norm_nonneg _)))

def constant : Jet E 1 →L[ℂ] Curve E := pathWeight 1

theorem constant_apply (u : Jet E 1) (t : unitInterval) : constant u t = u := one_smul ℂ u

theorem constant_norm (u : Jet E 1) : ‖constant u‖ ≤ ‖u‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t => (congrArg norm (constant_apply u t)).le

theorem mean_norm (u : Curve E) : ‖∫ θ, u θ‖ ≤ ‖u‖ := by
  refine (norm_integral_le_of_norm_le (integrable_const ‖u‖) (ae_of_all _ u.norm_coe_le_norm)).trans ?_
  simp

def mean : Curve E →L[ℂ] Jet E 1 :=
  (LinearMap.mk (R := ℂ) (M := Curve E) (M₂ := Jet E 1)
    ⟨fun u => ∫ θ, u θ, fun u v => integral_add (u.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (v.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))⟩
    (fun c u => integral_smul c u)).mkContinuous 1
      (fun u => by rw [one_mul]; exact mean_norm u)

def theta : C(unitInterval,ℂ) := ⟨fun t => ↑(t:ℝ),by fun_prop⟩

def segment (Z₀ z₁ z₂ : Jet E 1) : Curve E :=
  constant Z₀ + pathWeight theta z₁ + pathWeight (1-theta) z₂

theorem segment_apply (Z₀ z₁ z₂ : Jet E 1) (θ : unitInterval) :
    segment Z₀ z₁ z₂ θ = Z₀ + (θ:ℂ) • z₁ + (1-(θ:ℂ)) • z₂ := by
  rw [segment,add_apply,add_apply,constant_apply]; rfl

theorem segment_norm (Z₀ z₁ z₂ : Jet E 1) :
    ‖segment Z₀ z₁ z₂‖ ≤ ‖Z₀‖ + ‖z₁‖ + ‖z₂‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
  rw [segment_apply]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl ?_)) ?_)
  · rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg t.property.1]
    exact mul_le_of_le_one_left (norm_nonneg _) t.property.2
  · rw [norm_smul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr t.property.2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ t.property.1)

variable {Z₀ z₁ z₂ : ℝ → Jet E 1} {H : Majorant}

def path (Z₀ z₁ z₂ : ℝ → Jet E 1) (k : ℝ) := segment (Z₀ k) (z₁ k) (z₂ k)

omit [CompactSpace E] in
private theorem triple {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (a b c : X →L[ℂ] Y) {f g h : ℝ → X}
    (hf : Integrable f mixed) (hg : Integrable g mixed) (hh : Integrable h mixed) :
    Integrable (fun k => a (f k) + b (g k) + c (h k)) mixed ∧
    ∀ x, synth mixed (fun k => a (f k) + b (g k) + c (h k)) x =
      a (synth mixed f x) + b (synth mixed g x) + c (synth mixed h x) := by
  have hfg := (a.integrable_comp hf).fun_add (b.integrable_comp hg)
  refine ⟨hfg.fun_add (c.integrable_comp hh),?_⟩
  intro x
  have add (F G : ℝ → Y) (hF : Integrable F mixed) (hG : Integrable G mixed) :
      synth mixed (fun k => F k + G k) x = synth mixed F x + synth mixed G x := by
    unfold synth
    simp only [smul_add]
    exact integral_add (Push.integrable_phase (S := id) hF measurable_id x)
      (Push.integrable_phase (S := id) hG measurable_id x)
  rw [add _ _ hfg (c.integrable_comp hh),add _ _ (a.integrable_comp hf) (b.integrable_comp hg),
    synth_map a hf,synth_map b hg,synth_map c hh]

theorem path_integrable (h₀ : Integrable Z₀ mixed) (h₁ : Integrable z₁ mixed)
    (h₂ : Integrable z₂ mixed) : Integrable (path Z₀ z₁ z₂) mixed :=
  (triple (X := Jet E 1) (Y := Curve E) (constant (E := E))
    (pathWeight (E := E) theta) (pathWeight (E := E) (1-theta)) h₀ h₁ h₂).1

theorem path_synth (h₀ : Integrable Z₀ mixed) (h₁ : Integrable z₁ mixed)
    (h₂ : Integrable z₂ mixed) (x : ℝ) :
    synth mixed (path Z₀ z₁ z₂) x =
      segment (synth mixed Z₀ x) (synth mixed z₁ x) (synth mixed z₂ x) :=
  (triple (X := Jet E 1) (Y := Curve E) (constant (E := E))
    (pathWeight (E := E) theta) (pathWeight (E := E) (1-theta)) h₀ h₁ h₂).2 x

theorem path_bound (h₀ : Bound ρ Z₀ g) (h₁ : Bound ρ z₁ h) (h₂ : Bound ρ z₂ H) :
    Bound ρ (path Z₀ z₁ z₂) (g+h+H) := by
  filter_upwards [h₀,h₁,h₂] with k hk h' h''
  have hb := ENNReal.ofReal_le_ofReal (segment_norm (Z₀ k) (z₁ k) (z₂ k))
  rw [ENNReal.ofReal_add (by positivity) (norm_nonneg _),
    ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)] at hb
  simp only [ofReal_norm] at hb
  refine (mul_le_mul_right hb _).trans ?_
  rw [mul_add,mul_add]
  exact add_le_add (add_le_add hk h') h''

end Segment

section Geometric

/-- The Taylor coefficient already has a density. The zeroth term
therefore needs no additional unit atom. -/
def grow (M G : Majorant) : ℕ → Majorant
  | 0 => M
  | n+1 => star mixed (grow M G n) G

theorem grow_measurable (hg : AEMeasurable g mixed) (h : Majorant) (n : ℕ) :
    AEMeasurable (grow g h n) mixed := by
  cases n with
  | zero => exact hg
  | succ n => exact (Wiener.measurable_star ..).aemeasurable

theorem grow_mass (g h : Majorant) (n : ℕ) :
    total (grow g h n) ≤ total g * total h ^ n := by
  induction n with
  | zero => simp [grow]
  | succ n ih =>
    rw [grow,pow_succ,← mul_assoc]
    exact (star_total ..).trans (mul_le_mul_left ih _)

def seed (M : Majorant) (q : ℕ) (k : ℝ) := (8 : ℝ≥0∞) * 16^q * M k

def uniform (M G : Majorant) (k : ℝ) := ∑' q, grow (seed M q) G q k

theorem seed_measurable (hg : AEMeasurable g mixed) (q : ℕ) :
    AEMeasurable (seed g q) mixed :=
  aemeasurable_const.fun_mul hg

theorem uniform_measurable (hg : AEMeasurable g mixed) (h : Majorant) :
    AEMeasurable (uniform g h) mixed :=
  AEMeasurable.tsum (f := fun q k => grow (seed g q) h q k)
    (fun q => grow_measurable (seed_measurable hg q) h q)

theorem uniform_total (hg : AEMeasurable g mixed) (hh : total h ≤ 1/32) :
    total (uniform g h) ≤ 16 * total g := by
  have hhalf : (16:ℝ≥0∞) * (1/32) ≤ 2⁻¹ := by
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_inv]
  change (∫⁻ k, ∑' q, grow (seed g q) h q k ∂mixed) ≤ _
  rw [lintegral_tsum (f := fun q k => grow (seed g q) h q k)
    (fun q => grow_measurable (seed_measurable hg q) h q),
    show (16:ℝ≥0∞) = 8 * 2 by norm_num, ← ENNReal.tsum_geometric_two,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  apply tsum_le_tsum
  intro q
  refine (grow_mass (seed g q) h q).trans ?_
  have hs : total (seed g q) = 8 * 16^q * total g :=
    lintegral_const_mul' _ _ (by finiteness)
  rw [hs,mul_right_comm _ (total g),mul_assoc (8:ℝ≥0∞) (16^q) (total h ^ q),← mul_pow]
  exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left₀ zero_le
    ((mul_le_mul_right hh _).trans hhalf) q) _) _

end Geometric

section Averaging

variable {E : Set ℝ} [CompactSpace E] {F : ℝ → Jet E 1} {Z : ℝ → Curve E}

def point (θ : unitInterval) (y : E) : Curve E →L[ℂ] ℂ :=
  (coordCLM E 1 0 y).comp (ContinuousMap.evalCLM ℂ θ)

theorem point_norm (θ : unitInterval) (y : E) (u : Curve E) :
    ‖point θ y u‖ ≤ ‖u‖ :=
  (norm_coordCLM_le E 1 0 y (u θ)).trans (u.norm_coe_le_norm θ)

theorem point_times (θ : unitInterval) (y : E) (u v : Curve E) :
    point θ y (timesCLM u v) = point θ y u * point θ y v :=
  coordCLM_zero_prod E 1 y _ _

omit [CompactSpace E] in
private theorem map_graph {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (a : X →L[ℂ] Y) (ha : ∀ u, ‖a u‖ ≤ ‖u‖)
    {f : ℝ → X} (hf : Integrable f mixed) (hb : Bound ρ f g) :
    Integrable (fun k => a (f k)) mixed ∧ Bound ρ (fun k => a (f k)) g ∧
      ∀ x, synth mixed (fun k => a (f k)) x = a (synth mixed f x) :=
  ⟨a.integrable_comp hf,hb.contract (fun _ => ha _),synth_map a hf⟩

theorem powers (hρ : 0 ≤ ρ) (hF : Integrable F mixed) (hZ : Integrable Z mixed)
    (hf : Bound ρ F g) (hz : Bound ρ Z h) (n : ℕ) :
    ∃ U : ℝ → Curve E, Integrable U mixed ∧ Bound ρ U (grow g h n) ∧
      ∀ x θ y, point θ y (synth mixed U x) =
        coordCLM E 1 0 y (synth mixed F x) * point θ y (synth mixed Z x) ^ n := by
  induction n with
  | zero =>
    obtain ⟨hi,hh,hx⟩ := map_graph (X := Jet E 1) (Y := Curve E)
      (constant (E := E)) (constant_norm (E := E)) hF hf
    refine ⟨_,hi,hh,?_⟩
    intro x θ y
    rw [hx,pow_zero,mul_one]
    change coordCLM E 1 0 y (constant _ θ) = _
    rw [constant_apply]
  | succ n ih =>
    obtain ⟨U,hU,hu,hx⟩ := ih
    obtain ⟨V,hV,hvx,hv⟩ := weighted_product (X := Curve E) (Y := Curve E) (Z := Curve E)
      hρ (timesCLM (E := E)) (times_bound (E := E)) hU hZ hu hz
    refine ⟨V,hV,hv,?_⟩
    intro x θ y
    rw [hvx,point_times,hx,pow_succ,mul_assoc]

omit [CompactSpace E] in
theorem series_absolute {X : Type*} [NormedAddCommGroup X] {T : ℕ → ℝ → X} (hg : AEMeasurable g mixed)
    (hfin : total g < ⊤) (hh : total h ≤ 1/32)
    (hT : ∀ q, Integrable (T q) mixed)
    (ht : ∀ q, Bound ρ (T q) (grow (seed g q) h q)) :
    Wiener.Absolute mixed (joint 1 ρ 1) T ∧
    Bound ρ (fun k => ∑' q, T q k) (uniform g h) := by
  have he : ∀ᵐ k ∂mixed, ∀ q,
      joint 1 ρ 1 k * ‖T q k‖ₑ ≤ grow (seed g q) h q k := ae_all_iff.mpr ht
  constructor
  · refine ⟨fun q => (hT q).1, ?_⟩
    rw [← lintegral_tsum (f := fun q k => ‖T q k‖ₑ * joint 1 ρ 1 k)
      (fun q => (hT q).1.eNorm.fun_mul (Wiener.measurable_joint ..).aemeasurable)]
    refine lt_of_le_of_lt (b := total (uniform g h)) (lintegral_mono_ae ?_)
      ((uniform_total hg hh).trans_lt (ENNReal.mul_lt_top (by finiteness) hfin))
    filter_upwards [he] with k hk
    exact tsum_le_tsum fun q => (mul_comm _ _).trans_le (hk q)
  · filter_upwards [he] with k hk
    have he' : ‖∑' q, T q k‖ₑ ≤ ∑' q, ‖T q k‖ₑ := eNorm_tsum_le_tsum_eNorm
    refine (mul_le_mul_right he' _).trans ?_
    rw [← ENNReal.tsum_mul_left]
    exact tsum_le_tsum hk

theorem mean_apply (y : E) (u : Curve E) :
    coordCLM E 1 0 y (mean u) = ∫ θ, point θ y u :=
  ((coordCLM E 1 0 y).integral_comp_comm
    (u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm

end Averaging

section Exterior

variable {I : Type*} (D : StripSourceSix.Input I) {δ : ℝ}

def M (k : ℝ) := ENNReal.ofReal (D.envelope k)

theorem M_total [Nonempty I] : total (M D) ≤ ENNReal.ofReal ((1+D.f⁻¹)*D.cost) := by
  obtain ⟨t⟩ := (inferInstance : Nonempty I)
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal D.envelope_mass.2)
  exact (ofReal_integral_eq_lintegral_ofReal D.envelope_mass.1
    (ae_of_all _ (D.envelope_nonneg t))).symm.le

theorem coeff_bound (t : I) (he : δ ≤ 1/10) (hr : ρ ≤ D.f/16) (q : ℕ) :
    Bound ρ (CompositionFirst.coeff (D.field t) he q) (seed (M D) q) := by
  refine ae_of_all _ fun k => ?_
  rw [StripSourceSix.Input.joint_eq,← ofReal_norm,← ENNReal.ofReal_mul (by
    unfold TimeWeight.horizontal; positivity)]
  refine (ENNReal.ofReal_le_ofReal (D.coeff_majorant he t hr q k)).trans ?_
  have hi : (40/3:ℝ)^q ≤ 16^q := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 8)) (D.envelope_nonneg t k))).trans_eq ?_
  unfold seed M
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity)]
  norm_num

def average (t : I) (Z : ℝ → Curve (profile δ)) (x : ℝ) (y : profile δ) :=
  ∫ θ : unitInterval,
    (D.field t).value mixed x ((y:ℂ)+point θ y (synth mixed Z x))

/-- The frequency majorant is independent of the time, analytic radius,
graph values and interpolation parameter. The integrand is recovered from
normal convergence of the entire segment in C([0,1], C¹(E)). -/
theorem average_graph (t : I) (he : δ ≤ 1/10) (hρ : 0 ≤ ρ) (hr : ρ ≤ D.f/16)
    {Z : ℝ → Curve (profile δ)} (hZ : Integrable Z mixed)
    (hz : Bound ρ Z g) (hg : total g ≤ 1/32) :
    ∃ F : ℝ → Jet (profile δ) 1, Integrable F mixed ∧
      Bound ρ F (uniform (M D) g) ∧
      ∀ x y, coordCLM (profile δ) 1 0 y (synth mixed F x) = average D t Z x y := by
  have : Nonempty I := ⟨t⟩
  let P := D.field t
  have hp : IsGraph mixed 1 ρ 1 P.ψ :=
    ⟨P.ψ_measurable.aestronglyMeasurable,(D.field_bound t hr).trans_lt ENNReal.ofReal_lt_top⟩
  have hi (q : ℕ) := ((CompositionFirst.coeff_graph P he hp q).1).integrable hρ
  choose T hT ht hx using fun q => powers hρ (hi q) hZ (coeff_bound D t he hr q) hz q
  obtain ⟨ha,hu⟩ := series_absolute D.envelope_mass.1.aemeasurable.ennreal_ofReal
    ((M_total D).trans_lt ENNReal.ofReal_lt_top) hg hT ht
  have hU := ha.integrable (one_le_joint _ hρ _)
  obtain ⟨hM,hM',hMx⟩ := map_graph mean mean_norm hU hu
  refine ⟨_,hM,hM',?_⟩
  intro x y
  rw [hMx,mean_apply]
  apply integral_congr_ae
  refine ae_of_all _ fun θ => ?_
  have hs : ‖point θ y (synth mixed Z x)‖ < 3/20 := by
    have hf := hg.trans_lt (show (1:ℝ≥0∞)/32 < ⊤ by finiteness)
    refine (point_norm θ y _).trans_lt (((hz.graph hZ.1 hf).synth_bound hρ x).trans_lt ?_)
    refine (ENNReal.toReal_mono (by finiteness) (hz.mass.trans hg)).trans_lt ?_
    norm_num [ENNReal.toReal_div]
  refine HasSum.unique ?_ (P.taylor (D.integrable_field t) he x y hs)
  have h := (point θ y).hasSum (KernelSeries.synth_hasSum ha hρ x)
  refine h.congr_fun (fun q => ?_)
  rw [hx]
  congr 1
  rw [← synth_map (coordCLM (profile δ) 1 0 y) (hi q)]
  rfl

end Exterior

section Energy

variable {E : Set ℝ} [CompactSpace E] {φ : ℝ → ℂ}
open GraphBounds (weightedNorm weighted_mem)
open Compactness (rep)

/-- The energy in (st:lin) is the norm of the zeroth jet multiplied by φ. -/
def energyMap (E : Set ℝ) [CompactSpace E] (hf : MemLp φ 2 volume) :
    Jet E 1 →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun u := (weighted_mem hf u).toLp _
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(weighted_mem hf (u+v)).coeFn_toLp,(weighted_mem hf u).coeFn_toLp,
      (weighted_mem hf v).coeFn_toLp,Lp.coeFn_add ((weighted_mem hf u).toLp _)
      ((weighted_mem hf v).toLp _)] with y hu hv hw ha
    rw [hu,ha,Pi.add_apply,hv,hw]
    simp only [map_add,rep_add,Pi.add_apply,Pi.mul_apply,mul_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(weighted_mem hf (c • u)).coeFn_toLp,(weighted_mem hf u).coeFn_toLp,
      Lp.coeFn_smul c ((weighted_mem hf u).toLp _)] with y hu hv hw
    rw [hu,RingHom.id_apply,hw,Pi.smul_apply,hv]
    simp only [map_smul,rep_smul,Pi.mul_apply,Pi.smul_apply,mul_smul_comm]

theorem energy_norm (hf : MemLp φ 2 volume) (u : Jet E 1) :
    ‖energyMap E hf u‖ = weightedNorm φ u := by
  change ‖(weighted_mem hf u).toLp _‖ = _
  rw [← Real.sqrt_sq (norm_nonneg _),Weighted.toLp_norm_sq]
  rfl

theorem energy_le (hf : MemLp φ 2 volume) (u : Jet E 1) :
    ‖energyMap E hf u‖ ≤ ‖hf.toLp _‖ * ‖u‖ := by
  have hm := weighted_mem hf u
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  change ‖(weighted_mem hf u).toLp _‖ ^ 2 ≤ _
  rw [Weighted.toLp_norm_sq,mul_pow,Weighted.toLp_norm_sq,← integral_mul_const]
  refine integral_mono ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm)
    (((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf).mul_const _) fun y => ?_
  rw [Pi.mul_apply,norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (GraphBounds.rep_norm u y) _) (sq_nonneg _)

theorem energy_prod (hf : MemLp φ 2 volume) (u v : Jet E 1) :
    weightedNorm φ (prodCLM E 1 u v) ≤ weightedNorm φ u * ‖v‖ := by
  have hm := weighted_mem hf u
  have hn := weighted_mem hf (prodCLM E 1 u v)
  rw [← energy_norm hf,← energy_norm hf]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  change ‖hn.toLp _‖ ^ 2 ≤ (‖hm.toLp _‖ * ‖v‖) ^ 2
  rw [Weighted.toLp_norm_sq,mul_pow,Weighted.toLp_norm_sq,← integral_mul_const]
  refine integral_mono ((memLp_two_iff_integrable_sq_norm hn.aestronglyMeasurable).mp hn)
    (((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm).mul_const _) fun y => ?_
  rw [coord_zero_prod,rep_mul,Pi.mul_apply,Pi.mul_apply,Pi.mul_apply,
    ← mul_assoc,norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (GraphBounds.rep_norm v y) _) (sq_nonneg _)

theorem energy_seminorm (E : Set ℝ) [CompactSpace E] (hf : MemLp φ 2 volume) :
    ∃ p : Seminorm ℝ (Jet E 1), Continuous p ∧ ∀ u, p u = weightedNorm φ u := by
  let T := (energyMap E hf).mkContinuous ‖hf.toLp _‖ (energy_le hf)
  exact ⟨(normSeminorm ℝ _).comp (T.restrictScalars ℝ).toLinearMap,
    continuous_norm.comp T.continuous,energy_norm hf⟩

end Energy

section Outputs

variable {E : Set ℝ} [CompactSpace E] {φ : ℝ → ℂ}
open GraphBounds (weightedNorm)

def sizeAt (p : Jet E 1 → ℝ) (f : ℝ → Jet E 1) (k : ℝ) :=
  ENNReal.ofReal (p (f k))

def Scaled (r : ℝ) (p : Jet E 1 → ℝ) (f : ℝ → Jet E 1) (a : ℝ≥0∞)
    (G : Majorant) : Prop :=
  ∀ᵐ k ∂mixed, joint 1 r 1 k * sizeAt p f k ≤ a * G k

def valueNorm (u : Jet E 1) := ‖coord E 1 0 u‖
def derivNorm (u : Jet E 1) := ‖coord E 1 1 u‖

theorem valueNorm_cont (E : Set ℝ) [CompactSpace E] :
    ∃ p : Seminorm ℝ (Jet E 1), Continuous p ∧ ∀ u, p u = valueNorm u :=
  ⟨(normSeminorm ℝ _).comp ((coord E 1 0).restrictScalars ℝ).toLinearMap,
    continuous_norm.comp (coord E 1 0).continuous,fun _ => rfl⟩

theorem valueNorm_prod (u v : Jet E 1) :
    valueNorm (prodCLM E 1 u v) ≤ valueNorm u * ‖v‖ := by
  unfold valueNorm
  rw [coord_zero_prod]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
    (norm_coord_le E 1 0 v) (norm_nonneg _))

theorem norm_split (u : Jet E 1) : ‖u‖ = valueNorm u + derivNorm u := by
  rw [norm_eq_sum,Fin.sum_univ_two]
  rfl

variable {F A : ℝ → Jet E 1} {a b : ℝ≥0∞}

theorem Scaled.full (h₀ : Scaled ρ valueNorm F a g) (h₁ : Scaled ρ derivNorm F b h)
    (hab : a ≤ b) : Scaled ρ norm F b (g+h) := by
  filter_upwards [h₀,h₁] with k hk hk'
  unfold sizeAt
  rw [norm_split,ENNReal.ofReal_add (show 0 ≤ valueNorm (F k) from norm_nonneg _)
      (show 0 ≤ derivNorm (F k) from norm_nonneg _),mul_add,
    Pi.add_apply,mul_add]
  exact add_le_add (hk.trans (mul_le_mul_left hab _)) hk'

theorem Scaled.deriv (h₁ : Scaled ρ norm F b h) : Scaled ρ derivNorm F b h := by
  filter_upwards [h₁] with k hk
  exact (mul_le_mul_right (ENNReal.ofReal_le_ofReal (norm_coord_le E 1 1 (F k))) _).trans hk

theorem transfer (hρ : 0 ≤ ρ) (hA : Integrable A mixed) (ha : Bound ρ A h)
    (hF : Integrable F mixed) :
    ∃ H : ℝ → Jet E 1, Integrable H mixed ∧
      (∀ x, synth mixed H x = prodCLM E 1 (synth mixed F x) (synth mixed A x)) ∧
      ∀ (p : Jet E 1 → ℝ),
        (∃ P : Seminorm ℝ (Jet E 1), Continuous P ∧ ∀ u, P u = p u) →
        (∀ u v, p (prodCLM E 1 u v) ≤ p u * ‖v‖) →
        ∀ (c : ℝ≥0∞), c ≠ ⊤ → ∀ w : Majorant,
          Scaled ρ p F c w → Scaled ρ p H c (star mixed w h) := by
  obtain ⟨H,hH,hx,hp⟩ := StarProduct.product mixed_conv_ac (prodCLM E 1) hF hA
  refine ⟨H,hH,hx,?_⟩
  rintro p ⟨P,hc,he⟩ hb c hfin w hw
  have hm : AEMeasurable (sizeAt p F) mixed := by
    have : p = P := (funext he).symm
    rw [this]
    exact (hc.comp_aestronglyMeasurable hF.1).aemeasurable.ennreal_ofReal
  have hs := hp P hc _ _ hm hA.1.eNorm (by
    refine ae_of_all _ fun z => ?_
    rw [he,sizeAt,← ofReal_norm, ← he (F z.1),
      ← ENNReal.ofReal_mul (apply_nonneg P _),he]
    exact ENNReal.ofReal_le_ofReal (hb _ _))
  have hs' := weighted_star (g := fun k => c * w k) hρ hm hA.1.eNorm hw ha
  filter_upwards [hs,hs',CompositionSeries.star_scale mixed_conv_ac hfin w h]
    with k hk hk' he'
  unfold sizeAt
  rw [← he]
  exact ((mul_le_mul_right hk _).trans hk').trans_eq he'

theorem norm_cont (E : Set ℝ) [CompactSpace E] :
    ∃ p : Seminorm ℝ (Jet E 1), Continuous p ∧ ∀ u, p u = ‖u‖ :=
  ⟨normSeminorm ℝ _,continuous_norm,fun _ => rfl⟩

/-- These are precisely the four controls after absorbing the common
horizontal factor (1+|k|) into their defining densities. The early and
late assertions are independent, so both hold at the shared endpoint. -/
structure Windows (φ : ℝ → ℂ) (ρ : ℝ) (f : ℝ → Jet E 1)
    (J I : Prop) (w Λ₀ Λ₁ ω : ℝ≥0∞) (v a b i : Majorant) : Prop where
  late : J → Scaled ρ (weightedNorm φ) f w v ∧
    Scaled ρ valueNorm f (w*Λ₀) a ∧ Scaled ρ derivNorm f (w*Λ₁) b
  early : I → Scaled ρ norm f ω i

def bump (c : ℝ≥0∞) (g : Majorant) (k : ℝ) : ℝ≥0∞ := c * g k

omit [CompactSpace E] in
theorem Scaled.pay {p : Jet E 1 → ℝ} (hf : Scaled ρ p F a g) {c : ℝ≥0∞}
    (h : a ≤ b * c) : Scaled ρ p F b (bump c g) := by
  filter_upwards [hf] with k hk
  rw [bump,← mul_assoc]
  exact hk.trans (mul_le_mul_left h _)

theorem bump_total {c : ℝ≥0∞} (hc : c ≠ ⊤) (g : Majorant) :
    total (bump c g) = c * total g :=
  lintegral_const_mul' _ _ hc

variable {J I : Prop} {w w₂ Λ₀ Λ₁ ω c : ℝ≥0∞} {V A₀ A₁ B : Majorant}

/-- Propagate the L² estimate separately. In particular no factor
Λ₁/Λ₀ or Λ₁ is paid in the energy slot. -/
theorem windows_product (hφ : MemLp φ 2 volume) (hρ : 0 ≤ ρ)
    (hA : Integrable A mixed) (ha : Bound ρ A h)
    (hF : Integrable F mixed) (hw : w ≠ ⊤) (h₀ : Λ₀ ≠ ⊤) (h₁ : Λ₁ ≠ ⊤) (hω : ω ≠ ⊤)
    (hl : Λ₀ ≤ Λ₁) (hc : w ≤ w₂ * c) (hf : Windows φ ρ F J I w Λ₀ Λ₁ ω V A₀ A₁ B) :
    ∃ H : ℝ → Jet E 1, Integrable H mixed ∧
      (∀ x, synth mixed H x = prodCLM E 1 (synth mixed F x) (synth mixed A x)) ∧
      Windows φ ρ H J I w₂ Λ₀ Λ₁ ω (bump c (star mixed V h)) (bump c (star mixed A₀ h))
        (bump c (star mixed (A₀+A₁) h)) (star mixed B h) := by
  obtain ⟨H,hH,hx,hs⟩ := transfer hρ hA ha hF
  have hn := hs norm (norm_cont E) prod_one
  refine ⟨H,hH,hx,?_,?_⟩
  · intro hJ
    obtain ⟨hv,hz,hd⟩ := hf.late hJ
    have hFull := hz.full hd (mul_le_mul_right hl _)
    have comp (u : ℝ≥0∞) : w*u ≤ w₂*u*c := by
      rw [mul_right_comm w₂]
      exact mul_le_mul_left hc _
    exact ⟨(hs (weightedNorm φ) (energy_seminorm E hφ) (energy_prod hφ) w hw V hv).pay hc,
      (hs valueNorm (valueNorm_cont E) valueNorm_prod _ (ENNReal.mul_ne_top hw h₀) _ hz).pay
        (comp Λ₀),
      (hn _ (ENNReal.mul_ne_top hw h₁) _ hFull).deriv.pay (comp Λ₁)⟩
  · exact fun hI => hn ω hω B (hf.early hI)

end Outputs

section Pointwise

variable {E : Set ℝ} [CompactSpace E] {φ : ℝ → ℂ}
    {J I : Prop} {w Λ₀ Λ₁ ω : ℝ≥0∞} {V A₀ A₁ B : Majorant}
    {F : ℝ → Jet E 1}

open GraphBounds (weightedNorm)

/-- Choosing representatives separately at each time is legitimate for
a pointwise common envelope. No uncountable intersection of null sets
is required. Time continuity is a separate question. -/
theorem representative {X : Type*} [Zero X] {f : ℝ → X} (p : ℝ → X → Prop)
    (h₀ : ∀ k, p k 0) (h : ∀ᵐ k ∂mixed, p k (f k)) :
    ∃ f' : ℝ → X, f =ᵐ[mixed] f' ∧ ∀ k, p k (f' k) := by
  classical
  refine ⟨fun k => if p k (f k) then f k else 0,?_,?_⟩
  · filter_upwards [h] with k hk
    exact (ite_eq_left hk).symm
  · intro k
    dsimp only
    split
    · assumption
    · exact h₀ _

def At (φ : ℝ → ℂ) (ρ : ℝ) (J I : Prop) (w Λ₀ Λ₁ ω : ℝ≥0∞)
    (V A₀ A₁ B : Majorant) (k : ℝ) (u : Jet E 1) : Prop :=
  (J → joint 1 ρ 1 k * ENNReal.ofReal (weightedNorm φ u) ≤ w * V k ∧
    joint 1 ρ 1 k * ENNReal.ofReal (valueNorm u) ≤ w*Λ₀*A₀ k ∧
    joint 1 ρ 1 k * ENNReal.ofReal (derivNorm u) ≤ w*Λ₁*A₁ k) ∧
  (I → joint 1 ρ 1 k * ‖u‖ₑ ≤ ω * B k)

theorem at_zero (k : ℝ) :
    At φ ρ J I w Λ₀ Λ₁ ω V A₀ A₁ B k (0 : Jet E 1) := by
  simp [At,weightedNorm,rep_zero,valueNorm,derivNorm,← ofReal_norm]

theorem Windows.pointwise (h : Windows φ ρ F J I w Λ₀ Λ₁ ω V A₀ A₁ B) :
    ∃ U, F =ᵐ[mixed] U ∧ ∀ k, At φ ρ J I w Λ₀ Λ₁ ω V A₀ A₁ B k (U k) := by
  apply representative _ at_zero
  unfold At
  apply Eventually.and
  · by_cases hJ : J
    · obtain ⟨hv,ha,hb⟩ := h.late hJ
      filter_upwards [hv,ha,hb] with k hk hk' hk''
      exact fun _ => ⟨hk,hk',hk''⟩
    · exact ae_of_all _ fun _ hj => (hJ hj).elim
  · by_cases hI : I
    · filter_upwards [h.early hI] with k hk
      rw [← ofReal_norm]
      exact fun _ => hk
    · exact ae_of_all _ fun _ hi => (hI hi).elim

theorem At.project (h : ∀ k, At φ ρ J I w Λ₀ Λ₁ ω V A₀ A₁ B k (F k)) (k : ℝ) :
    At φ ρ J I w Λ₀ Λ₁ ω (nonzero V) (nonzero A₀) (nonzero A₁) (nonzero B)
      k (nonzero F k) := by
  by_cases hk : k = 0
  · rw [hk,nonzero_zero]; exact at_zero _
  · simp only [At,nonzero_apply _ hk]
    exact h k

theorem synth_congr {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {f g : ℝ → X} (h : f =ᵐ[mixed] g) (x : ℝ) :
    synth mixed f x = synth mixed g x := by
  apply integral_congr_ae
  filter_upwards [h] with k hk
  rw [hk]

end Pointwise

section Actual

variable {T : Type*} (D : StripSourceSix.Input T) {δ : ℝ}
    {Z₀ z₁ z₂ : ℝ → Jet (profile δ) 1}

def value (f : ℝ → Jet (profile δ) 1) (x : ℝ) (y : profile δ) :=
  coordCLM (profile δ) 1 0 y (synth mixed f x)

def segmentIntegral (t : T) (Z₀ z₁ z₂ : ℝ → Jet (profile δ) 1)
    (x : ℝ) (y : profile δ) :=
  ∫ θ in Icc (0:ℝ) 1, (D.field t).value mixed x
    ((y:ℂ) + (value Z₀ x y + value z₂ x y + θ * (value z₁ x y - value z₂ x y)))

theorem integral_eq (t : T) (h₀ : Integrable Z₀ mixed) (h₁ : Integrable z₁ mixed)
    (h₂ : Integrable z₂ mixed) (x : ℝ) (y : profile δ) :
    average D t (path Z₀ z₁ z₂) x y = segmentIntegral D t Z₀ z₁ z₂ x y := by
  unfold average segmentIntegral
  rw [← integral_subtype measurableSet_Icc,path_synth h₀ h₁ h₂]
  apply integral_congr_ae
  refine ae_of_all _ fun θ => ?_
  change (D.field t).value mixed x ((y:ℂ) + coordCLM _ 1 0 y
    (segment _ _ _ θ)) = _
  rw [segment_apply,map_add,map_add,map_smul,map_smul]
  simp only [value,smul_eq_mul]
  congr 1
  ring

variable {φ : ℝ → ℂ} {J I : Prop} {w w₂ Λ₀ Λ₁ ω c : ℝ≥0∞}
  {V A₀ A₁ B G₀ G₁ G₂ : Majorant}


/-- The physical θ-integral is a genuine integral of a continuous
function. This also verifies the open-disc hypothesis along the entire
segment, including the two endpoints. -/
theorem segment_integrable (t : T) (he : δ ≤ 1/10) (hρ : 0 ≤ ρ)
    (h₀ : Integrable Z₀ mixed) (h₁ : Integrable z₁ mixed) (h₂ : Integrable z₂ mixed)
    (b₀ : Bound ρ Z₀ G₀) (b₁ : Bound ρ z₁ G₁) (b₂ : Bound ρ z₂ G₂)
    (hs : total (G₀+G₁+G₂) ≤ 1/32) (x : ℝ) (y : profile δ) :
    IntegrableOn (fun θ : ℝ => (D.field t).value mixed x
      ((y:ℂ) + (value Z₀ x y + value z₂ x y + θ * (value z₁ x y - value z₂ x y))))
        (Icc (0:ℝ) 1) := by
  have hf := hs.trans_lt (show (1:ℝ≥0∞)/32 < ⊤ by finiteness)
  have hpath := path_bound b₀ b₁ b₂
  have hm := (hpath.graph (path_integrable h₀ h₁ h₂).1 hf).synth_bound hρ x
  apply ContinuousOn.integrableOn_Icc
  refine ((D.field t).value_holo (D.integrable_field t) x).continuousOn.comp
    (by fun_prop) ?_
  intro θ hθ
  apply CompositionCauchy.ball_inside (CompositionCauchy.disc_inclusion he y.property)
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
  have hx := point_norm (E := profile δ) ⟨θ,hθ⟩ y (synth mixed (path Z₀ z₁ z₂) x)
  have ht := (hx.trans hm).trans (ENNReal.toReal_mono (by finiteness) (hpath.mass.trans hs))
  rw [path_synth h₀ h₁ h₂] at ht
  have hv : value Z₀ x y + value z₂ x y + (θ:ℂ) * (value z₁ x y - value z₂ x y) =
      point ⟨θ,hθ⟩ y (segment (synth mixed Z₀ x) (synth mixed z₁ x) (synth mixed z₂ x)) := by
    change _ = coordCLM _ 1 0 y (segment _ _ _ ⟨θ,hθ⟩)
    rw [segment_apply,map_add,map_add,map_smul,map_smul]
    simp only [value,smul_eq_mul]
    ring
  rw [hv]
  exact ht.trans_lt (by norm_num [ENNReal.toReal_div])

def common (G₀ G₁ G₂ : Majorant) := uniform (M D) (G₀+G₁+G₂)

/-- Term T₆, with ζ equal to the actual difference and with
zero output projection applied only after taking the product. Both
window estimates hold for every frequency of the chosen representative. -/
theorem source_six (t : T) (he : δ ≤ 1/10) (hρ : 0 ≤ ρ) (hr : ρ ≤ D.f/16)
    (h₀ : Integrable Z₀ mixed) (h₁ : Integrable z₁ mixed) (h₂ : Integrable z₂ mixed)
    (b₀ : Bound ρ Z₀ G₀) (b₁ : Bound ρ z₁ G₁) (b₂ : Bound ρ z₂ G₂)
    (hs : total (G₀+G₁+G₂) ≤ 1/32)
    (hφ : MemLp φ 2 volume) (hw : w ≠ ⊤) (hl₀ : Λ₀ ≠ ⊤) (hl₁ : Λ₁ ≠ ⊤) (hω : ω ≠ ⊤)
    (hl : Λ₀ ≤ Λ₁) (hc : w ≤ w₂ * c)
    (hz : Windows φ ρ (z₁-z₂) J I w Λ₀ Λ₁ ω V A₀ A₁ B) :
    let U := common D G₀ G₁ G₂
    ∃ A H : ℝ → Jet (profile δ) 1, Integrable A mixed ∧ Integrable H mixed ∧
      (∀ k, joint 1 ρ 1 k * ‖A k‖ₑ ≤ U k) ∧
      (∀ x y, value A x y = segmentIntegral D t Z₀ z₁ z₂ x y) ∧
      (∀ x y, value H x y = (value z₁ x y - value z₂ x y) * value A x y) ∧
      (∀ k, At φ ρ J I w₂ Λ₀ Λ₁ ω (nonzero (bump c (star mixed V U)))
        (nonzero (bump c (star mixed A₀ U))) (nonzero (bump c (star mixed (A₀+A₁) U)))
        (nonzero (star mixed B U)) k (nonzero H k)) := by
  intro U
  obtain ⟨a,ha,hb,heq⟩ := average_graph D t he hρ hr (path_integrable h₀ h₁ h₂)
    (path_bound b₀ b₁ b₂) hs
  obtain ⟨A,hA,hA'⟩ := representative (f := a) (fun k u => joint 1 ρ 1 k * ‖u‖ₑ ≤ U k)
    (by simp [← ofReal_norm]) hb
  obtain ⟨f,hf,hx,ht⟩ := windows_product hφ hρ ha hb (h₁.sub h₂) hw hl₀ hl₁ hω hl hc hz
  obtain ⟨H,hH,hH'⟩ := ht.pointwise
  refine ⟨A,H,ha.congr hA,hf.congr hH,hA',?_,?_,At.project hH'⟩
  · intro x y
    rw [value,← synth_congr hA,heq,integral_eq D t h₀ h₁ h₂]
  · intro x y
    unfold value
    rw [← synth_congr hH,← synth_congr hA,hx,coordCLM_zero_prod,
      CompositionFirst.synthesis_sub h₁ h₂,map_sub]

end Actual

section Budgets

open Real StripTimes

theorem total_nonzero (g : Majorant) : total (nonzero g) ≤ total g := by
  refine lintegral_mono fun k => ?_
  by_cases hk : k = 0
  · simp [hk]
  rw [nonzero_apply g hk]

theorem control_cost {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hg : total g ≤ ENNReal.ofReal a) (hh : total h ≤ ENNReal.ofReal b) :
    total (nonzero (bump (ENNReal.ofReal c) (star mixed g h))) ≤
      ENNReal.ofReal (c * (a*b)) := by
  refine (total_nonzero _).trans ?_
  rw [bump_total ENNReal.ofReal_ne_top,ENNReal.ofReal_mul hc,ENNReal.ofReal_mul ha]
  exact mul_le_mul_right ((star_total g h).trans (mul_le_mul' hg hh)) _

theorem pay_weight {ε w : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal w ≤ ENNReal.ofReal (w^2 + √ε * w) * ENNReal.ofReal (√ε)⁻¹ := by
  rw [← ENNReal.ofReal_mul' (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem common_total {T : Type*} [Nonempty T] (D : StripSourceSix.Input T)
    {K ε : ℝ} {G₀ G₁ G₂ : Majorant}
    (hs : total (G₀+G₁+G₂) ≤ 1/32)
    (hm : (∫ k, D.envelope k ∂mixed) ≤ K*ε^2) :
    total (common D G₀ G₁ G₂) ≤ ENNReal.ofReal (16*(K*ε^2)) := by
  obtain ⟨t⟩ := (inferInstance : Nonempty T)
  refine (uniform_total D.envelope_mass.1.aemeasurable.ennreal_ofReal hs).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 16)]
  norm_num
  refine mul_le_mul_right (le_trans ?_ (ENNReal.ofReal_le_ofReal hm)) _
  exact (ofReal_integral_eq_lintegral_ofReal D.envelope_mass.1
    (ae_of_all _ (D.envelope_nonneg t))).symm.le

/-- Uniform in all strip data. Fixed powers of Q in the early
window and the L⁵ loss in the late energy are absorbed separately. -/
theorem absorb {K : ℝ} (hK : 0 < K) (C : ℝ) :
    ∀ᶠ l : ℝ in atTop,
      16*K * nextScale l ^ 5 * √(epsilon l) ≤ 1 ∧
      16*K * q l ^ C * epsilon l ≤ 1 := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    power_absorbed 1 (5/4*5) (by norm_num : (0:ℝ)<1),
    log_losses (log (16*K)) 1 0 (by norm_num : (0:ℝ)<1/12)
      (by norm_num : (0:ℝ)<1/12) (by norm_num : (0:ℝ)<1/2),
    log_losses (log (16*K)) C 0 (by norm_num : (0:ℝ)<1/12)
      (by norm_num : (0:ℝ)<1/12) (by norm_num : (0:ℝ)<1)] with l hl hq hj hi
  have hq' := q_pos l
  have hn : nextScale l ^ 5 ≤ q l := by
    rw [nextScale,← Real.rpow_mul_natCast hl.le]
    simpa using hq
  rw [epsilon_eq hl]
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn
      (by positivity : 0 ≤ 16*K)) (by positivity : 0 ≤ √(exp (-(l ^ (1/12:ℝ)))))) ?_
    rw [← Real.log_le_log_iff (by positivity) zero_lt_one,Real.log_one,
      log_mul (by positivity) (by positivity),log_mul (by positivity) hq'.ne',
      Real.log_sqrt (by positivity),log_exp]
    linarith
  · rw [← Real.log_le_log_iff (by positivity) zero_lt_one,Real.log_one,
      log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_rpow hq',log_exp]
    linarith

/-- A single common majorant U from the averaged graph serves both
windows. The norms below already include the factor (1+|k|). -/
theorem both_budgets {K : ℝ} (hK : 0 < K) (C : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ {U : Majorant}, total U ≤ ENNReal.ofReal (16*(K*epsilon l^2)) →
      ∀ {z : ℝ}, 0 ≤ z →
        (∀ {v : Majorant}, total v ≤ ENNReal.ofReal (nextScale l ^ 5 * z) →
          total (nonzero (bump (ENNReal.ofReal (√(epsilon l))⁻¹) (star mixed v U))) ≤
            ENNReal.ofReal (epsilon l*z)) ∧
        (∀ {b : Majorant}, total b ≤ ENNReal.ofReal (q l ^ C * z) →
          total (nonzero (star mixed b U)) ≤ ENNReal.ofReal (epsilon l*z)) := by
  filter_upwards [absorb hK C,eventually_gt_atTop (0:ℝ)] with l h hl
  intro U hU z hz
  have hε : 0 < epsilon l := Real.exp_pos _
  have hL : 0 < nextScale l := Real.rpow_pos_of_pos hl _
  have hQ := q_pos l
  constructor
  · intro v hv
    refine (control_cost (by positivity) (by positivity) hv hU).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [← div_eq_inv_mul,div_le_iff₀ (by positivity)]
    have h' := mul_le_mul_of_nonneg_right h.1
      (by positivity : 0 ≤ epsilon l * z * √(epsilon l))
    rw [one_mul] at h'
    refine Eq.trans_le ?_ h'
    calc
      _ = (16*K*nextScale l^5) * (epsilon l*z) * epsilon l := by ring
      _ = _ := by rw [mul_mul_mul_comm _ (√(epsilon l)) _ (√(epsilon l)),← sq,Real.sq_sqrt hε.le]
  · intro b hb
    refine (total_nonzero _).trans ((star_total ..).trans ((mul_le_mul' hb hU).trans ?_))
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h' := mul_le_mul_of_nonneg_right h.2 (by positivity : 0 ≤ epsilon l * z)
    rw [one_mul] at h'
    exact Eq.trans_le (by ring) h'



open StripSourceSix

/-- Uniform numerical budget for the actual data of Lemma 5.8. The
threshold is chosen before the family of profiles, the choice of t₀ and
T, or the common majorants. The late inequality is used with each of
V, A₀, A₀+A₁. The early inequality uses the C¹ majorant B. -/
theorem late_costs {α C c₁ lo m : ℝ} (hα : 0 < α) (ha : α < 1) (hC : 0 < C)
    (hm : 0 ≤ m) (hlo : 0 < lo) (hc : 0 < c₁) (N : ℝ) :
    ∀ᶠ l : ℝ in atTop,
      ∃ hΞ : 2 * ExteriorSmooth.bandwidth C (count m l) (width α l) ≤ 1,
      ∀ D : LateData α C c₁ lo m l,
      let d := D.input hα ha hC hm hlo hΞ
      ∀ G₀ G₁ G₂ : Majorant, total (G₀+G₁+G₂) ≤ 1/32 →
      let U := common d G₀ G₁ G₂
      total U ≤ ENNReal.ofReal (16*((1+lo⁻¹)*epsilon l^2)) ∧
      ∀ {z : ℝ}, 0 ≤ z →
        (∀ {v : Majorant}, total v ≤ ENNReal.ofReal (nextScale l ^ 5 * z) →
          total (nonzero (bump (ENNReal.ofReal (√(epsilon l))⁻¹) (star mixed v U))) ≤
            ENNReal.ofReal (epsilon l*z)) ∧
        (∀ {b : Majorant}, total b ≤ ENNReal.ofReal (q l ^ N * z) →
          total (nonzero (star mixed b U)) ≤ ENNReal.ofReal (epsilon l*z)) := by
  filter_upwards [source_six_input hα ha hC hm hlo hc,
    both_budgets (by positivity : 0 < 1+lo⁻¹) N] with l hl hb
  obtain ⟨hΞ,hD⟩ := hl
  refine ⟨hΞ,?_⟩
  intro D d G₀ G₁ G₂ hs U
  have : Nonempty (Icc D.t₀ D.T) := ⟨⟨D.t₀,left_mem_Icc.mpr D.late.rescale.start⟩⟩
  have hu : total U ≤ ENNReal.ofReal (16*((1+lo⁻¹)*epsilon l^2)) :=
    common_total d hs (hD D).2.2.2.2.1
  exact ⟨hu,hb hu⟩

end Budgets

section Suprema

variable {S : Type*} {E : Set ℝ} [CompactSpace E] {φ : ℝ → ℂ}
    {I J : Set S} {w Λ₀ Λ₁ ω : S → ℝ≥0∞} {r : S → ℝ}
    {V A₀ A₁ B : Majorant} {F : S → ℝ → Jet E 1}

def registered (W : Set S) (r : S → ℝ) (a : S → ℝ≥0∞)
    (p : Jet E 1 → ℝ) (f : S → ℝ → Jet E 1) (k : ℝ) :=
  ⨆ s : W, (joint 1 (r s) 1 k * sizeAt p (f s) k) / a s

/-- Each supremum is taken inside the frequency integral. This works for
arbitrary sets of times, including both closed windows at the splice. -/
theorem window_suprema (h : ∀ s k, At φ (r s) (s ∈ J) (s ∈ I) (w s) (Λ₀ s) (Λ₁ s)
    (ω s) V A₀ A₁ B k (F s k)) :
    total (registered J r w (GraphBounds.weightedNorm φ) F) ≤ total V ∧
    total (registered J r (w*Λ₀) valueNorm F) ≤ total A₀ ∧
    total (registered J r (w*Λ₁) derivNorm F) ≤ total A₁ ∧
    total (registered I r ω norm F) ≤ total B := by
  refine ⟨lintegral_mono fun k => iSup_le fun s => ?_,
    lintegral_mono fun k => iSup_le fun s => ?_,
    lintegral_mono fun k => iSup_le fun s => ?_,
    lintegral_mono fun k => iSup_le fun s => ?_⟩
  · exact ENNReal.div_le_of_le_mul' (((h s k).1 s.property).1)
  · exact ENNReal.div_le_of_le_mul' (((h s k).1 s.property).2.1)
  · exact ENNReal.div_le_of_le_mul' (((h s k).1 s.property).2.2)
  · apply ENNReal.div_le_of_le_mul'
    rw [sizeAt,ofReal_norm]
    exact (h s k).2 s.property

end Suprema
end Gsqg.StripSourceAverage

module

public import Gsqg.GraphLinearJet
public import Gsqg.KernelSeries

@[expose] public section

/-!
# The first-order graph norm of the linear coupling (nl:N1)(c)

At each order the output in (3.19) has an actual C¹(E) coefficient.
We use the cubic factor in n before the envelope summation. Only
the background is required to be small.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace Gsqg.GraphCouplingNorm
open GraphFrequency GraphCoupling GraphLinearJet StarProduct VerticalJet AnalyticGraph
open GraphLinear (Data)
open KernelSeries (density)
open Wiener (sandwich bracket starPow envelope Absolute analytic joint)

variable {μ : Measure ℝ} {ρ L : ℝ} {E : Set ℝ} [CompactSpace E] {q : ℕ}

def factor (a : ℕ) := (Wiener.coupling_series_le (a:ℝ)).choose

theorem finite (a : ℕ) : factor a < ⊤ := (Wiener.coupling_series_le (a:ℝ)).choose_spec.1

section Sum

variable [SigmaFinite μ] {X : Type*} [NormedAddCommGroup X] {F : ℕ → ℝ → X}
  {g σ z : ℝ → ℝ≥0∞} {K : ℝ≥0∞}

/-- Summation in the ℓ₁ density, with a fixed polynomial exponent.
The resulting constant depends only on K and that exponent. -/
theorem density_sum (hm : StripMeasure μ) (a : ℕ)
    (hb : ∀ q : ℕ, ∀ᵐ k ∂μ, density L (F q) k ≤ K * (((q:ℝ≥0∞)+2)^a * 8^(q+2) *
      sandwich μ σ (starPow μ g q) z k)) :
    ∀ᵐ k ∂μ, ∑' q, density L (F q) k ≤
      K * factor a * sandwich μ σ (envelope μ g) z k := by
  have hs := (Wiener.coupling_series_le (a:ℝ)).choose_spec.2 (conv hm) σ g z
  change (fun k => ∑' q : ℕ, ((q:ℝ≥0∞)+2)^(a:ℝ) * 8^(q+2) *
    sandwich μ σ (starPow μ g q) z k) ≤ᵐ[μ]
      fun k => factor a * sandwich μ σ (envelope μ g) z k at hs
  simp only [ENNReal.rpow_natCast] at hs
  filter_upwards [hs,ae_all_iff.mpr hb] with k hk hF
  refine (tsum_le_tsum hF).trans ?_
  rw [ENNReal.tsum_mul_left,mul_assoc K (factor a)]
  exact mul_le_mul_right hk K

theorem density_absolute (hm : StripMeasure μ) (hρ : 0 ≤ ρ) (hg : bracket μ ρ g ≤ 1/32)
    (hσ : bracket μ ρ σ < ⊤) (hz : bracket μ ρ z < ⊤) (hK : K < ⊤) (a : ℕ)
    (hF : ∀ q, AEStronglyMeasurable (F q) μ)
    (hb : ∀ q : ℕ, ∀ᵐ k ∂μ, density L (F q) k ≤ K * (((q:ℝ≥0∞)+2)^a * 8^(q+2) *
      sandwich μ σ (starPow μ g q) z k)) :
    Absolute μ (joint 1 ρ L) F ∧
      (∀ᵐ k ∂μ, density L (fun k => ∑' q, F q k) k ≤
        K * factor a * sandwich μ σ (envelope μ g) z k) := by
  have hs := density_sum hm a hb
  constructor
  · refine ⟨hF,?_⟩
    have he (q : ℕ) : (∫⁻ k, ‖F q k‖ₑ * joint 1 ρ L k ∂μ) =
        ∫⁻ k, density L (F q) k * analytic ρ k ∂μ := KernelSeries.mass_eq _ _ _ _
    simp_rw [he]
    have hd (q : ℕ) : AEMeasurable (fun k => density L (F q) k * analytic ρ k) μ :=
      ((hF q).eNorm.mul (measurable_const.add (Wiener.measurable_horizontal L)).aemeasurable).mul
        (Wiener.measurable_analytic ρ).aemeasurable
    rw [← lintegral_tsum hd]
    have hi : (∫⁻ k, (K * factor a * sandwich μ σ (envelope μ g) z k) * analytic ρ k ∂μ) < ⊤ := by
      rw [← Wiener.bracket_eq (measurable_const.fun_mul (Wiener.measurable_sandwich _ _ _ _)),
        Wiener.bracket_smul (Wiener.measurable_sandwich _ _ _ _) ρ (K*factor a)]
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hK (finite a))
        ((Wiener.bracket_sandwich (conv hm) (zero hm) hρ hg σ z).trans_lt
          (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) hσ) hz))
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hi
    filter_upwards [hs] with k hk
    rw [ENNReal.tsum_mul_right]
    exact mul_le_mul_left hk _
  · filter_upwards [hs] with k hk
    refine le_trans ?_ hk
    unfold density
    rw [ENNReal.tsum_mul_right]
    exact mul_le_mul_left eNorm_tsum_le_tsum_eNorm _

end Sum

variable (P : Data E)

def base := ModeCount.lowerConstant
  (GraphTame.base P.α P.c (GraphTame.profileSize (fun y => (P.p y : ℂ)))) 1

omit [CompactSpace E] in
theorem base_finite : base P < ⊤ :=
  lt_top_iff_ne_top.mpr (GraphTame.lower_finite _ _ _ _)

variable (Z z : space μ P.L E)

def input (q : ℕ) (i : Fin (q+2)) : space μ P.L E := if i = 0 then z else Z

theorem ell_eq (f : ℝ → Jet E 1) : GraphLinear.ell P f = density P.L f := by
  funext t
  have hp := P.scale
  rw [GraphLinear.ell,ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity)
    (by positivity), ENNReal.ofReal_one,ofReal_norm,mul_comm]
  rfl

variable [SigmaFinite μ]

theorem input_form (q : ℕ) (x : ℝ) (y : E) :
    form P μ q x y (input P Z z q) = GraphLinear.form P Z.val z.val μ q x y := by
  rw [form_eq]
  have h : KernelFubini.scalar (GraphLinear.slots Z.val z.val q) 0 =
      profiles P (input P Z z q) := by
    funext i t
    rw [KernelFubini.scalar, GraphFrequency.ext_eq_rep]
    cases i using Fin.cases with
    | zero => simp only [profiles,input,↓reduceIte]; rfl
    | succ j => simp only [profiles,input,Fin.succ_ne_zero,↓reduceIte]; rfl
  rw [GraphLinear.form,h]
  simp only [ModeIntegral.Family.form, ModeIntegral.Family.term, Pi.zero_apply,iteratedDeriv_zero]
  rfl

theorem single (hm : StripMeasure μ) (q : ℕ) :
    ∃ G : ℝ → Jet E 1, Integrable G μ ∧ Integrable (dX P.L G) μ ∧
      (∀ x (y : E), component E 1 0 (synth μ G x) y =
        GraphLinear.form P Z.val z.val μ q x y) ∧
      ∀ᵐ k ∂μ, density P.L G k ≤
        (↑(3*(q+2)^2 : ℕ) : ℝ≥0∞) * ((base P * 8^(q+2)) *
          sandwich μ (density P.L Z.val) (starPow μ (density P.L Z.val) q)
            (density P.L z.val) k) := by
  let F := family P (input P Z z q)
  obtain ⟨G,hG,hX,he,hb⟩ := GraphTame.exists_tame_a F hm (le_refl 0)
    (fun i => space_graph P.scale (input P Z z q i))
  refine ⟨G,hG,hX,fun x y => (he x y).trans ((form_eq P _ _ _).symm.trans
    (input_form P Z z q x y)),?_⟩
  have hZ := KernelSeries.measurable_density (show StronglyMeasurable Z.val from Z.property.1) P.L
  have hz := KernelSeries.measurable_density (show StronglyMeasurable z.val from z.property.1) P.L
  have hs := sandwich_bound hm hz hZ hZ (i := (1 : Fin (q+2))) (by simp)
    (f := fun i => density P.L (input P Z z q i).val)
    (fun t => by simp [input]) (fun t => by simp [input])
    (fun i hi _ t => by simp [input,hi])
  filter_upwards [hs,hb] with k hk hu
  exact hu.trans (mul_le_mul_right (mul_le_mul_right hk _) _)

def linear (G : ℕ → ℝ → Jet E 1) (q : ℕ) (k : ℝ) := ((q:ℝ)+2) • G q k

omit [SigmaFinite μ] in
theorem multiplicity {x : Jet E 1} {K b : ℝ≥0∞} {t : ℝ}
    (h : ‖x‖ₑ * (1 + Wiener.horizontal L t) ≤
      (↑(3*(q+2)^2 : ℕ) : ℝ≥0∞) * ((K * 8^(q+2)) * b)) :
    ‖((q:ℝ)+2) • x‖ₑ * (1 + Wiener.horizontal L t) ≤
      3*K * (((q:ℝ≥0∞)+2)^3 * 8^(q+2) * b) := by
  rw [eNorm_smul,← ofReal_norm ((q:ℝ)+2),Real.norm_of_nonneg (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_natCast,
    ENNReal.ofReal_ofNat,mul_assoc]
  refine (mul_le_mul_right h _).trans_eq ?_
  push_cast
  ring

/-- Part (c) with the optional stronger output at radius ρ when the
direction has that radius too. Take ρ=0 for an arbitrary ℓ₁ direction. -/
theorem coupling (hm : StripMeasure μ) (hρ : 0 ≤ ρ)
    (hsmall : mass μ 1 ρ P.L Z.val ≤ 1/32) (hi : IsGraph μ 1 ρ P.L z.val) :
    ∃ G : ℕ → ℝ → Jet E 1,
      (∀ q, Integrable (G q) μ) ∧
      (∀ q x (y : E), component E 1 0 (synth μ (G q) x) y =
        GraphLinear.form P Z.val z.val μ q x y) ∧
      Absolute μ (joint 1 ρ P.L) (linear G) ∧
      IsGraph μ 1 ρ P.L (fun k => ∑' q, linear G q k) ∧
      ∀ᵐ k ∂μ, density P.L (fun k => ∑' q, linear G q k) k ≤
        3 * base P * factor 3 *
          sandwich μ (density P.L Z.val) (envelope μ (density P.L Z.val)) (density P.L z.val) k := by
  choose G hG _ he hb using single P Z z hm
  have hZ : StronglyMeasurable Z.val := Z.property.1
  have hs : bracket μ ρ (density P.L Z.val) ≤ 1/32 := by
    rwa [KernelSeries.bracket_density hZ.aestronglyMeasurable]
  have hz : bracket μ ρ (density P.L z.val) < ⊤ := by
    rw [KernelSeries.bracket_density hi.measurable]
    exact hi.finite
  have hF (q : ℕ) : AEStronglyMeasurable (linear G q) μ :=
    ((hG q).smul ((q:ℝ)+2)).aestronglyMeasurable
  have h := density_absolute hm hρ hs (hs.trans_lt (by norm_num)) hz
    (ENNReal.mul_lt_top (by simp : (3:ℝ≥0∞) < ⊤) (base_finite P)) 3 hF
    (L := P.L) (fun q => (hb q).mono fun _ hk => multiplicity hk)
  exact ⟨G,hG,he,h.1,KernelSeries.sum_graph h.1 hρ,h.2⟩

/-- The output agrees with the C⁰ density of (a) for every term. -/
theorem same_density (hm : StripMeasure μ) {G : ℝ → Jet E 1} {H : ℝ → C(E,ℂ)}
    (hG : Integrable G μ) (he : ∀ x (y : E), component E 1 0 (synth μ G x) y =
      GraphLinear.form P Z.val z.val μ q x y)
    (hH : GraphLinear.Bound P Z.val z.val μ q H) :
    (fun k => component E 1 0 (G k)) =ᵐ[μ] H := by
  apply hm.injective ((component E 1 0).integrable_comp hG) hH.integrable
  funext x
  ext y
  rw [synth_map _ hG,he,synth_phase,hH.inverse]
  rfl

/-- The pointwise densities are representatives of the same coupling as
in part (a), including agreement on the integer atoms. -/
theorem same_series (hm : StripMeasure μ) {G : ℕ → ℝ → Jet E 1}
    {H : ℕ → ℝ → C(E,ℂ)} (hρ : 0 ≤ ρ)
    (hG : ∀ q, Integrable (G q) μ) (he : ∀ q x (y : E), component E 1 0 (synth μ (G q) x) y =
      GraphLinear.form P Z.val z.val μ q x y)
    (hs : Absolute μ (joint 1 ρ P.L) (linear G))
    (hH : ∀ q, GraphLinear.Bound P Z.val z.val μ q (H q)) :
    (fun k => component E 1 0 (∑' q, linear G q k)) =ᵐ[μ]
      (fun k => ∑' q, GraphLinear.linear H q k) := by
  filter_upwards [hs.ae_summable (one_le_joint _ hρ _),
    ae_all_iff.mpr (fun q => same_density P Z z hm (hG q) (he q) (hH q))] with k hk he'
  rw [(component E 1 0).map_tsum hk.of_norm]
  refine tsum_congr fun q => ?_
  rw [linear,GraphLinear.linear,RCLike.real_smul_eq_coe_smul (K := ℂ),map_smul,he' q,
    RCLike.real_smul_eq_coe_smul (K := ℂ)]

/-- No analytic weight is required on the direction for the pointwise
estimate, even when the background has positive radius. -/
theorem unweighted (hm : StripMeasure μ) (hρ : 0 ≤ ρ)
    (hsmall : mass μ 1 ρ P.L Z.val ≤ 1/32) :
    ∃ G : ℕ → ℝ → Jet E 1,
      (∀ q, Integrable (G q) μ) ∧
      (∀ q x (y : E), component E 1 0 (synth μ (G q) x) y =
        GraphLinear.form P Z.val z.val μ q x y) ∧
      Absolute μ (joint 1 0 P.L) (linear G) ∧
      IsGraph μ 1 0 P.L (fun k => ∑' q, linear G q k) ∧
      ∀ᵐ k ∂μ, density P.L (fun k => ∑' q, linear G q k) k ≤
        3 * base P * factor 3 *
          sandwich μ (density P.L Z.val) (envelope μ (density P.L Z.val)) (density P.L z.val) k :=
  coupling P Z z hm le_rfl ((mass_mono le_rfl hρ _ _ _).trans hsmall) (space_graph P.scale z)

end Gsqg.GraphCouplingNorm

module

public import Gsqg.PeriodicReal
public import Gsqg.PeriodicBandLimitStable

@[expose] public section

/-!
# Real and complex variables for the resonance example

The real two-component dynamics embed into the actual weighted system
as (P,−iY). The operator exponential is identified by uniqueness of the
Hilbert-space equation. The nonautonomous identity holds pointwise, so
no derivative of the modulation is needed.
-/

noncomputable section
namespace Gsqg.PeriodicBandLimitReal
open Weighted (Front H Pair)
open WeightedBlock (Data D K)
open WeightedConjugacy (coords block scalar)
open PeriodicReal (real E A B exponential)
open PeriodicBandLimitStable (Positive)
open Dispersion (input)
open FrozenParam (shear)

variable (F : Front)

def embed : E F →L[ℝ] Pair F :=
  let L := (real F).subtypeL
  let J := (WithLp.prodContinuousLinearEquiv 2 ℝ (H F) (H F)).symm.toContinuousLinearMap
  J.comp ((L.comp (ContinuousLinearMap.fst ℝ (real F) (real F))).prod
    ((-Complex.I) • L.comp (ContinuousLinearMap.snd ℝ (real F) (real F))))

theorem embed_apply (z : E F) :
    embed F z = WithLp.toLp 2 ((z.1 : H F),(-Complex.I) • (z.2 : H F)) := rfl

theorem norm_sq (z : E F) : ‖embed F z‖^2 = ‖z.1‖^2 + ‖z.2‖^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖(z.1 : H F)‖^2 + ‖(-Complex.I) • (z.2 : H F)‖^2 = _
  rw [norm_smul,norm_neg,Complex.norm_I,one_mul]
  rfl

theorem norm_lower (z : E F) : ‖z‖ ≤ ‖embed F z‖ := by
  rw [Prod.norm_def]
  apply max_le
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq]
    exact le_add_of_nonneg_left (sq_nonneg _)

theorem norm_upper (z : E F) : ‖embed F z‖ ≤ 2*‖z‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_sq]
  have hu : ‖z.1‖ ≤ ‖z‖ := le_max_left ..
  have hv : ‖z.2‖ ≤ ‖z‖ := le_max_right ..
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hu 2,
    pow_le_pow_left₀ (norm_nonneg _) hv 2,sq_nonneg ‖z‖]

theorem injective : Function.Injective (embed F) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  have h := norm_lower F z
  rw [hz,norm_zero] at h
  exact norm_le_zero_iff.mp h

open NormedSpace

theorem intertwine (P : Data) (x : E F) :
    embed F (A F P x) = block F P (embed F x) := by
  apply (coords F).injective
  apply Prod.ext
  · change P.κ • -(K F P x.2) = (-Complex.I * (P.κ:ℂ)) • K F P ((-Complex.I) • (x.2 : H F))
    have hi : -Complex.I * (P.κ:ℂ) * -Complex.I = -(P.κ:ℂ) := by
      ring_nf
      simp [Complex.I_sq]
    rw [map_smul,smul_smul,hi,neg_smul,smul_neg,
      RCLike.real_smul_eq_coe_smul (K := ℂ),RCLike.ofReal_eq_complex_ofReal]
  · change (-Complex.I) • (P.κ • D F P x.1) = (-Complex.I * (P.κ:ℂ)) • D F P x.1
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ),RCLike.ofReal_eq_complex_ofReal,mul_smul]

theorem exponential_embed (P : Data) (t : ℝ) (x : E F) :
    embed F (exponential t (A F P) x) = WeightedGroup.S F P t (embed F x) := by
  let f := fun s => embed F (exponential s (A F P) x)
  have hd (s : ℝ) : HasDerivAt f (block F P (f s)) s := by
    have he := (hasDerivAt_exp_smul_const' (A F P) s).clm_apply (hasDerivAt_const (𝕜 := ℝ) s x)
    rw [map_zero,add_zero] at he
    unfold f
    rw [← intertwine]
    exact (embed F).hasFDerivAt.comp_hasDerivAt s he
  have he := WeightedFlow.evolve_unique (block F P) hd t
  have h0 : f 0 = embed F x := by simp [f,exponential]
  rw [h0] at he
  rw [WeightedGroup.S_apply]
  exact he

theorem stable {F : Front} {P : Data} {m M : ℝ} (h : Positive F P m M) (t : ℝ) :
    ‖exponential t (A F P)‖ ≤ 2 * Real.sqrt (M/m) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  apply (norm_lower F _).trans
  rw [exponential_embed]
  apply ((WeightedGroup.S F P t).le_opNorm _).trans
  rw [mul_comm (2:ℝ),mul_assoc]
  exact mul_le_mul (h.stable t) (norm_upper F x) (norm_nonneg _) (Real.sqrt_nonneg _)

theorem stable_scalar {F : Front} {P : Data} {m M : ℝ} (h : Positive F P m M) (t : ℝ) :
    ‖WeightedFlow.evolve (scalar F P) t‖ ≤ Real.sqrt (M/m) := by
  rw [WeightedFlow.evolve_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  rw [← WeightedGroup.S_apply]
  exact (WeightedGroup.S F P t).le_of_opNorm_le (h.stable t) x

variable {α κ β t : ℝ} (ha : 0 < α) (h1 : α < 1)

theorem affine (hk : 0 < κ) (hb : 0 ≤ β) : A F (input ha h1 hb κ) =
    A F (input ha h1 zero_le_one κ) + (β-1) • B F κ := by
  let P := input ha h1 hb κ
  let P₀ := input ha h1 zero_le_one κ
  have hκ : P.κ = κ := by simp [P,input,WeightedBlock.physical,Dispersion.regime,hk]
  have hκ₀ : P₀.κ = κ := by simp [P₀,input,WeightedBlock.physical,Dispersion.regime,hk]
  obtain ⟨hD,hK⟩ := PeriodicBandLimit.affine F ha h1 hk hb
  have hD' : D F P = D F P₀ + (β-1) • shear F := sub_eq_iff_eq_add'.mp hD
  have hK' : K F P = K F P₀ + (β-1) • shear F := sub_eq_iff_eq_add'.mp hK
  apply ContinuousLinearMap.ext
  intro z
  apply Prod.ext
  · apply Subtype.ext
    change P.κ • -(K F P z.2) = P₀.κ • -(K F P₀ z.2) + (β-1) • κ • -(shear F z.2)
    rw [hκ,hκ₀,hK']
    change κ • -(K F P₀ z.2 + (β-1) • shear F z.2) = _
    simp only [smul_neg,smul_add,smul_comm κ (β-1)]
    abel
  · apply Subtype.ext
    change P.κ • D F P z.1 = P₀.κ • D F P₀ z.1 + (β-1) • κ • shear F z.1
    rw [hκ,hκ₀,hD']
    change κ • (D F P₀ z.1 + (β-1) • shear F z.1) = _
    rw [smul_add,smul_comm κ (β-1)]

theorem equation (hk : 0 < κ) (hb : 0 ≤ β) {X : ℝ → E F →L[ℝ] E F}
    (hd : HasDerivAt X ((A F (input ha h1 zero_le_one κ) + (β-1) • B F κ) * X t) t)
    (x : E F) :
    HasDerivAt (fun s => embed F (X s x)) (block F (input ha h1 hb κ) (embed F (X t x))) t := by
  rw [← affine F ha h1 hk hb] at hd
  have he := hd.clm_apply (hasDerivAt_const (𝕜 := ℝ) t x)
  rw [map_zero,add_zero] at he
  rw [← intertwine]
  exact (embed F).hasFDerivAt.comp_hasDerivAt t he

theorem scalar_equation (hk : 0 < κ) (hb : 0 ≤ β) {X : ℝ → E F →L[ℝ] E F}
    (hd : HasDerivAt X ((A F (input ha h1 zero_le_one κ) + (β-1) • B F κ) * X t) t)
    (x : E F) :
    HasDerivAt (fun s => Weighted.energy F (embed F (X s x)))
      (scalar F (input ha h1 hb κ) (Weighted.energy F (embed F (X t x)))) t :=
  WeightedFlow.intertwine_derivative F _ (equation F ha h1 hk hb hd x)

theorem equation_cos (hk : 0 < κ) {δ ω : ℝ} (hb : 0 ≤ 1+δ*Real.cos (2*ω*t))
    {X : ℝ → E F →L[ℝ] E F}
    (hd : HasDerivAt X
      ((A F (input ha h1 zero_le_one κ) + (δ*Real.cos (2*ω*t)) • B F κ) * X t) t)
    (x : E F) :
    HasDerivAt (fun s => embed F (X s x)) (block F (input ha h1 hb κ) (embed F (X t x))) t :=
  equation F ha h1 hk hb (by simpa only [add_sub_cancel_left] using hd) x

open MeasureTheory Weighted WeightedConjugacy

theorem physical (hk : 0 < κ) (hb : 0 ≤ β) {X : ℝ → E F →L[ℝ] E F}
    (hd : HasDerivAt X ((A F (input ha h1 zero_le_one κ) + (β-1) • B F κ) * X t) t)
    (x : E F) :
    let P := input ha h1 hb κ
    let f := fun s => energy F (embed F (X s x))
    ∃ g : W F, HasDerivAt f g t ∧ ∀ᵐ y ∂weighted F, g y = Complex.I * P.κ *
      (-background F P y * f t y + conv F P.G (fun z => (p F z : ℂ) * f t z) y) := by
  intro P f
  exact ⟨scalar F P (f t),scalar_equation F ha h1 hk hb hd x,scalar_ae F P (f t)⟩

end Gsqg.PeriodicBandLimitReal

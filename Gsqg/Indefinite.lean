module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The indefinite energy mechanism of Section 4

For the block operator `L = diag(D,K)` and the exchange involution `J`, the
generator in (ev:eq) is `-iκ J L`. Here J is the flat operation of Section 4,
unrelated to the rotation in the velocity law. Use the real restriction of L
so the operator norm derivative is taken with respect to a real variable.
All inputs concerning the frozen operators are explicit.
-/

noncomputable section
namespace Gsqg.Indefinite

open Set MeasureTheory Filter
open scoped RealInnerProductSpace ComplexConjugate NNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

/-- The flat map in `ev:mon`. -/
structure Exchange (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  op : H →L[ℂ] H
  inv : Function.Involutive op
  symm : ∀ x y, inner ℂ (op x) y = inner ℂ x (op y)

variable (J : Exchange H)

/-- The indefinite bracket of Section 4, conjugate-linear in its first argument. -/
def bracket (x y : H) : ℂ := inner ℂ (J.op x) y

/-- The homogeneous vector field in (ev:eq). -/
def velocity (κ : ℝ) (L : H →L[ℝ] H) (x : H) : H :=
  (-Complex.I * κ) • J.op (L x)

/-- Real quadratic form, the energy in (ev:mon). -/
def energy (L : H →L[ℝ] H) (x : H) : ℝ := ⟪x, L x⟫

/-- Self-adjointness in the complex inner product. -/
def Symmetric (L : H →L[ℝ] H) : Prop :=
  ∀ x y, inner ℂ (L x) y = inner ℂ x (L y)

theorem bracket_flat (x : H) : bracket J x (J.op x) = (‖x‖ : ℂ) ^ 2 := by
  rw [bracket, J.symm, J.inv, inner_self_eq_norm_sq_to_K]
  rfl

theorem bracket_skew {L : H →L[ℝ] H} (hL : Symmetric L) (κ : ℝ) (x y : H) :
    bracket J x (velocity J κ L y) + bracket J (velocity J κ L x) y = 0 := by
  unfold bracket velocity
  rw [map_smul, J.inv, inner_smul_left, inner_smul_right, J.symm, J.inv, hL]
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  ring

/-- Skew cancellation in the energy derivative, without coercivity of L. -/
theorem energy_skew {L : H →L[ℝ] H} (hL : Symmetric L) (κ : ℝ) (x : H) :
    ⟪x, L (velocity J κ L x)⟫ + ⟪velocity J κ L x, L x⟫ = 0 := by
  rw [real_inner_eq_re_inner ℂ, real_inner_eq_re_inner ℂ, ← map_add, ← hL]
  unfold velocity
  rw [inner_smul_right, inner_smul_left, J.symm]
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  ring_nf
  exact map_zero _

variable {a b : ℝ} {κ : ℝ → ℝ} {L : ℝ → H →L[ℝ] H} {X Y : ℝ → H}

/-- A homogeneous solution on a closed interval, including one-sided derivatives. -/
def Solves (κ : ℝ → ℝ) (L : ℝ → H →L[ℝ] H) (X : ℝ → H) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, HasDerivWithinAt X (velocity J (κ t) (L t) (X t)) (Icc a b) t

/-- Lemma 4.1, conservation of the indefinite pairing on the entire interval. -/
theorem bracket_constant (hL : ∀ t ∈ Icc a b, Symmetric (L t))
    (hX : Solves J κ L X a b) (hY : Solves J κ L Y a b)
    (u : ℝ) (hu : u ∈ Icc a b) :
    bracket J (X u) (Y u) = bracket J (X a) (Y a) := by
  let f := fun t => bracket J (X t) (Y t)
  have hf (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt f 0 (Icc a b) t := by
    rw [← bracket_skew J (hL t ht) (κ t) (X t) (Y t)]
    exact (((J.op.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t
      (hX t ht)).inner ℂ (hY t ht))
  refine eq_of_has_deriv_right_eq (f := f) (f' := fun _ => 0) (g := fun _ => f a)
    (fun t ht => ?_) (fun t _ => hasDerivWithinAt_const _ _ _)
    (fun t ht => (hf t ht).continuousWithinAt) continuousOn_const rfl u hu
  exact (hf t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
    (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))

/-- Lemma 4.1, only the explicit time derivative of L remains. -/
theorem energy_derivative {t : ℝ} {L' : H →L[ℝ] H} (hL : Symmetric (L t))
    (dL : HasDerivAt L L' t) (dX : HasDerivAt X (velocity J (κ t) (L t) (X t)) t) :
    HasDerivAt (fun s => energy (L s) (X s)) (energy L' (X t)) t := by
  have hd := dX.inner ℝ (dL.clm_apply dX)
  rw [inner_add_right, add_assoc, energy_skew J hL, add_zero] at hd
  exact hd

/-- Lemma 4.1 with the real parameter derivatives of the frozen family.
The operator `V` is multiplication by the coordinate on the positive strip.
The hypothesis on `D'` is the block form of Lemma 2.4(i). -/
theorem spectral_dissipation {t c B' κ' : ℝ} {B : ℝ → ℝ}
    {D : ℝ → H →L[ℝ] H} {D' V : H →L[ℝ] H} (hc : 0 ≤ c)
    (dB : HasDerivAt B B' t) (hB : B' ≤ -2 * c)
    (dκ : HasDerivAt κ κ' t) (hκ : κ' ≤ 0)
    (dD : HasDerivAt D D' (κ t)) (hD : ∀ x, 0 ≤ energy D' x)
    (hV : ∀ x, (3/4 : ℝ) * ‖x‖ ^ 2 ≤ energy V x) :
    ∃ L' : H →L[ℝ] H, HasDerivAt (fun u => B u • V + D (κ u)) L' t ∧
      ∀ x : H, energy L' x ≤ -c * ‖x‖ ^ 2 := by
  refine ⟨_, (dB.smul_const V).add (dD.scomp t dκ), fun x => ?_⟩
  change ⟪x, B' • V x + κ' • D' x⟫ ≤ _
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  change B' * energy V x + κ' * energy D' x ≤ _
  have hv := hV x
  have hsq := sq_nonneg ‖x‖
  have h0 : 0 ≤ energy V x := by linarith
  have h1 := mul_le_mul_of_nonneg_right hB h0
  have h2 := mul_le_mul_of_nonneg_left hv hc
  have h3 := mul_nonpos_of_nonpos_of_nonneg hκ (hD x)
  linarith [mul_nonneg hc hsq]

/-- A smooth operation on compact Lipschitz paths remains Lipschitz. -/
private theorem lipschitz_compact_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {g : ℝ → E} {K : ℝ≥0}
    (hf : ContDiff ℝ 1 f) (hg : LipschitzOnWith K g (Icc a b)) :
    ∃ C, LipschitzOnWith C (fun t => f (g t)) (Icc a b) := by
  obtain ⟨C, hC⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc.image_of_continuousOn hg.continuousOn) hf.locallyLipschitz.locallyLipschitzOn
  exact ⟨_, hC.comp hg (mapsTo_image _ _)⟩

/-- Lemma 4.1, time regularity of the quadratic form. -/
theorem energy_lipschitz {K M : ℝ≥0} (hL : LipschitzOnWith K L (Icc a b))
    (hX : LipschitzOnWith M X (Icc a b)) :
    ∃ C, LipschitzOnWith C (fun t => energy (L t) (X t)) (Icc a b) := by
  have h : ContDiff ℝ 1 (fun p : (H →L[ℝ] H) × H => energy p.1 p.2) :=
    contDiff_snd.inner ℝ (contDiff_fst.clm_apply contDiff_snd)
  exact lipschitz_compact_comp h (hL.prodMk hX)

/-- Time regularity from the generator bound. -/
theorem solution_lipschitz (hab : a < b) (hX : Solves J κ L X a b)
    {N : ℝ} (hN : 0 ≤ N)
    (hA : ∀ t ∈ Icc a b, ∀ x, ‖velocity J (κ t) (L t) x‖ ≤ N * ‖x‖) :
    ∃ C, LipschitzOnWith C X (Icc a b) := by
  have hd : DifferentiableOn ℝ X (Icc a b) :=
    fun t ht => (hX t ht).differentiableWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hd.continuousOn
  refine ⟨(N * M).toNNReal, (convex_Icc a b).lipschitzOnWith_of_nnNorm_derivWithin_le hd ?_⟩
  intro t ht
  rw [(hX t ht).derivWithin (uniqueDiffOn_Icc hab t ht)]
  apply NNReal.coe_le_coe.mp
  exact (hA t ht _).trans ((mul_le_mul_of_nonneg_left (hM t ht) hN).trans
    (Real.le_coe_toNNReal _))

/-- An absolutely continuous function with nonpositive derivative almost everywhere
on the interior of the interval decreases on the closed interval. -/
private theorem antitone_ac {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hd : ∀ᵐ t ∂volume.restrict (Ioo a b), deriv f t ≤ 0) :
    AntitoneOn f (Icc a b) := by
  intro s hs t ht hst
  have hsub : uIcc s t ⊆ uIcc a b := by
    rw [uIcc_of_le hst, uIcc_of_le hab]
    exact Icc_subset_Icc hs.1 ht.2
  rw [← sub_nonpos, ← (hf.mono hsub).integral_deriv_eq_sub, intervalIntegral.integral_of_le hst]
  apply integral_nonpos_of_ae
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hs.1 ht.2) hd

/-- The operator derivative hypothesis of Lemma 4.1. The preceding
`spectral_dissipation` supplies it at regular points of the two scalar paths. -/
def Decreasing (L : ℝ → H →L[ℝ] H) (a b c : ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Ioo a b),
    ∃ L' : H →L[ℝ] H, HasDerivAt L L' t ∧ ∀ x, energy L' x ≤ -c * ‖x‖ ^ 2

/-- Lemma 4.1, strict dissipation along the solution. -/
theorem energy_dissipation {c : ℝ} (hL : ∀ t ∈ Icc a b, Symmetric (L t))
    (hd : Decreasing L a b c) (hX : Solves J κ L X a b) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), ∃ e : ℝ,
      HasDerivAt (fun s => energy (L s) (X s)) e t ∧ e ≤ -c * ‖X t‖ ^ 2 := by
  filter_upwards [hd, ae_restrict_mem measurableSet_Ioo] with t ht ht'
  obtain ⟨L', dL, h⟩ := ht
  have hm := Ioo_subset_Icc_self ht'
  have dX := (hX t hm).hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)
  exact ⟨_, energy_derivative J (hL t hm) dL dX, h (X t)⟩

/-- Lemmas 4.1 and 4.2(a). For the second inequality, add a multiple of the
norm square to the energy. This controls growth without subdividing time. -/
theorem energy_antitone {c N : ℝ} {K : ℝ≥0} (hab : a < b)
    (hc : 0 ≤ c) (hN : 0 ≤ N) (hLip : LipschitzOnWith K L (Icc a b))
    (hL : ∀ t ∈ Icc a b, Symmetric (L t)) (hd : Decreasing L a b c)
    (hA : ∀ t ∈ Icc a b, ∀ x, ‖velocity J (κ t) (L t) x‖ ≤ N * ‖x‖)
    (hX : Solves J κ L X a b) :
    AntitoneOn (fun s => energy (L s) (X s)) (Icc a b) ∧
    AntitoneOn (fun s => c * ‖X s‖ ^ 2 + 2 * N * energy (L s) (X s)) (Icc a b) := by
  obtain ⟨M, hM⟩ := solution_lipschitz J hab hX hN hA
  obtain ⟨E, hE⟩ := energy_lipschitz hLip hM
  obtain ⟨F, hF⟩ := lipschitz_compact_comp (contDiff_norm_sq ℝ) hM
  rw [← uIcc_of_le hab.le] at hE hF
  have acE := hE.absolutelyContinuousOnInterval
  have acF := hF.absolutelyContinuousOnInterval
  have hDiss := energy_dissipation J hL hd hX
  constructor
  · apply antitone_ac hab.le acE
    filter_upwards [hDiss] with t ht
    obtain ⟨e, he, h⟩ := ht
    rw [he.deriv]
    exact h.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (sq_nonneg _))
  · apply antitone_ac hab.le ((acF.const_mul c).add (acE.const_mul (2 * N)))
    filter_upwards [hDiss, ae_restrict_mem measurableSet_Ioo] with t ht ht'
    obtain ⟨e, he, h⟩ := ht
    have hm := Ioo_subset_Icc_self ht'
    have dX := (hX t hm).hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)
    have hinner := (real_inner_le_norm (X t) (velocity J (κ t) (L t) (X t))).trans
      (mul_le_mul_of_nonneg_left (hA t hm (X t)) (norm_nonneg _))
    have der := (dX.norm_sq.const_mul c).add (he.const_mul (2 * N))
    refine der.deriv.trans_le ?_
    linarith [mul_le_mul_of_nonneg_left hinner hc, mul_le_mul_of_nonneg_left h hN]

/-- Lemma 4.2(a). The initial single orthogonality constraint is propagated
by conservation. Only the terminal hyperplane is required to be nonnegative. -/
theorem hyperplane_estimate {c N : ℝ} {K : ℝ≥0} (hab : a < b)
    (hc : 0 ≤ c) (hN : 0 ≤ N) (hLip : LipschitzOnWith K L (Icc a b))
    (hL : ∀ t ∈ Icc a b, Symmetric (L t)) (hd : Decreasing L a b c)
    (hA : ∀ t ∈ Icc a b, ∀ x, ‖velocity J (κ t) (L t) x‖ ≤ N * ‖x‖)
    (hE : ∀ t ∈ Icc a b, ∀ x, energy (L t) x ≤ N * ‖x‖ ^ 2)
    (hX : Solves J κ L X a b) (hY : Solves J κ L Y a b)
    (hterm : ∀ x, bracket J (Y b) x = 0 → 0 ≤ energy (L b) x)
    (horth : bracket J (Y a) (X a) = 0) :
    (∀ t ∈ Icc a b, 0 ≤ energy (L t) (X t)) ∧
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      c * ‖X t‖ ^ 2 ≤ (c + 2 * N ^ 2) * ‖X s‖ ^ 2 := by
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab.le
  have hfinal := hterm (X b) ((bracket_constant J hL hY hX b hb).trans horth)
  obtain ⟨hmono, hcombined⟩ := energy_antitone J hab hc hN hLip hL hd hA hX
  have hpos (t : ℝ) (ht : t ∈ Icc a b) : 0 ≤ energy (L t) (X t) :=
    hfinal.trans (hmono ht hb ht.2)
  refine ⟨hpos, ?_⟩
  intro s hs t ht hst
  have hbnd := hcombined hs ht hst
  dsimp only at hbnd
  linarith [mul_le_mul_of_nonneg_left (hE s hs (X s)) hN, mul_nonneg hN (hpos t ht)]

/-- No differentiability of the two scalar paths at a prescribed time is needed.
Monotonicity supplies almost-everywhere differentiability, and the frozen
frequency derivative has the sign in Lemma 2.4(i). -/
theorem decreasing_of_frozen {B : ℝ → ℝ} {D D' : ℝ → H →L[ℝ] H} {V : H →L[ℝ] H}
    {c : ℝ} (hc : 0 ≤ c) (hB : AntitoneOn B (Icc a b))
    (dB : ∀ᵐ t ∂volume.restrict (Ioo a b), deriv B t ≤ -2 * c)
    (hκ : AntitoneOn κ (Icc a b))
    (dD : ∀ t ∈ Icc a b, HasDerivAt D (D' (κ t)) (κ t))
    (hD : ∀ t ∈ Icc a b, ∀ x, 0 ≤ energy (D' (κ t)) x)
    (hV : ∀ x, (3/4 : ℝ) * ‖x‖ ^ 2 ≤ energy V x) :
    Decreasing (fun u => B u • V + D (κ u)) a b c := by
  have haed {f : ℝ → ℝ} (hf : AntitoneOn f (Icc a b)) :
      ∀ᵐ t ∂volume.restrict (Ioo a b), DifferentiableAt ℝ f t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae_restrict_of_subset
      Ioo_subset_Icc_self (hf.neg.ae_differentiableWithinAt measurableSet_Icc)] with t ht hd
    simpa using hd.neg.differentiableAt (Icc_mem_nhds ht.1 ht.2)
  filter_upwards [ae_restrict_mem measurableSet_Ioo, dB, haed hB, haed hκ] with t ht h1 h2 h3
  have hm := Ioo_subset_Icc_self ht
  have hk : deriv κ t ≤ 0 := by
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
    exact hκ.derivWithin_nonpos
  exact spectral_dissipation hc h2.hasDerivAt h1 h3.hasDerivAt hk (dD t hm) (hD t hm) hV

/-- The two-component Hilbert space with the square-sum norm. -/
abbrev Pair (H : Type*) := WithLp 2 (H × H)

/-- Section 4's exchange of P and Q on the Hilbert product. -/
def flat (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] : Exchange (Pair H) where
  op :=
    let i := WithLp.prodContinuousLinearEquiv 2 ℂ H H
    ((i.trans (ContinuousLinearEquiv.prodComm ℂ H H)).trans i.symm).toContinuousLinearMap
  inv := by intro x; rfl
  symm := by
    intro x y
    change inner ℂ x.snd y.fst + inner ℂ x.fst y.snd =
      inner ℂ x.fst y.snd + inner ℂ x.snd y.fst
    exact add_comm _ _

/-- The block diagonal energy operator. -/
def block (D K : H →L[ℝ] H) : Pair H →L[ℝ] Pair H :=
  let i := WithLp.prodContinuousLinearEquiv 2 ℝ H H
  i.symm.toContinuousLinearMap.comp ((D.prodMap K).comp i.toContinuousLinearMap)

/-- Identification with the inner product formula in (ev:mon). -/
theorem bracket_pair (x y : Pair H) :
    bracket (flat H) x y = inner ℂ x.fst y.snd + inner ℂ x.snd y.fst := add_comm _ _

theorem symmetric_block {D K : H →L[ℝ] H} (hD : Symmetric D) (hK : Symmetric K) :
    Symmetric (block D K) := by
  intro x y
  exact congrArg₂ (· + ·) (hD x.fst y.fst) (hK x.snd y.snd)

theorem energy_block (D K : H →L[ℝ] H) (x : Pair H) :
    energy (block D K) x = energy D x.fst + energy K x.snd := by
  unfold energy
  rw [real_inner_eq_re_inner ℂ, real_inner_eq_re_inner ℂ, real_inner_eq_re_inner ℂ]
  rw [WithLp.prod_inner_apply, map_add]
  rfl

/-- The block vector field is exactly the pair of equations from (ev:eq). -/
theorem velocity_block (D K : H →L[ℝ] H) (x : Pair H) (k : ℝ) :
    velocity (flat H) k (block D K) x =
      WithLp.toLp 2 ((-Complex.I * k) • K x.snd, (-Complex.I * k) • D x.fst) := rfl

/-- Convert the quadratic estimate to the polynomial bound in Lemma 4.2(a).
If N = Q^m, the resulting exponent is m+3. The bound requires Q ≥ 2. -/
theorem polynomial_bound {Q N x y : ℝ} (hQ : 2 ≤ Q) (hN : 1 ≤ N)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : 1 / (2 * Q ^ 3) * y ^ 2 ≤ (1 / (2 * Q ^ 3) + 2 * N ^ 2) * x ^ 2) :
    y ≤ N * Q ^ 3 * x := by
  have hQ3 : 8 ≤ Q ^ 3 := by
    have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hQ 3
    norm_num at hpow
    exact hpow
  have hQ0 : 0 < Q := by linarith
  have hN2 : 1 ≤ N ^ 2 := one_le_pow₀ hN
  have hden : 0 < 2 * Q ^ 3 := by positivity
  have hscaled : y ^ 2 ≤ (1 + 4 * Q ^ 3 * N ^ 2) * x ^ 2 := by
    have h' := mul_le_mul_of_nonneg_left h hden.le
    rw [← mul_assoc _ _ (y ^ 2), ← mul_assoc _ _ (x ^ 2), mul_add,
      mul_one_div_cancel hden.ne', one_mul] at h'
    linarith
  have hcoef : 1 + 4 * Q ^ 3 * N ^ 2 ≤ (N * Q ^ 3) ^ 2 := by
    have hprod := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (show 1 ≤ Q ^ 3 - 4 by linarith)
        (show 1 ≤ Q ^ 3 by linarith)) hN2
    linarith
  apply (sq_le_sq₀ hy (by positivity : 0 ≤ N * Q ^ 3 * x)).mp
  rw [mul_pow]
  exact hscaled.trans (mul_le_mul_of_nonneg_right hcoef (sq_nonneg x))

/-- Restriction leaves the homogeneous solution unchanged. -/
theorem restrict_solution {s t : ℝ} (hs : a ≤ s) (ht : t ≤ b)
    (hX : Solves J κ L X a b) : Solves J κ L X s t := by
  intro u hu
  have hsub := Icc_subset_Icc hs ht
  exact (hX u (hsub hu)).mono hsub

/-- The terminal hyperplane remains nonnegative at any earlier time.
The solvability assumption here is exactly the forward homogeneous IVP used
to transport an arbitrary vector from that time to the original endpoint. -/
theorem hyperplane_earlier {c N : ℝ} {K : ℝ≥0}
    (hc : 0 ≤ c) (hN : 0 ≤ N) (hLip : LipschitzOnWith K L (Icc a b))
    (hL : ∀ t ∈ Icc a b, Symmetric (L t)) (hd : Decreasing L a b c)
    (hA : ∀ t ∈ Icc a b, ∀ x, ‖velocity J (κ t) (L t) x‖ ≤ N * ‖x‖)
    (hY : Solves J κ L Y a b)
    (hterm : ∀ x, bracket J (Y b) x = 0 → 0 ≤ energy (L b) x)
    (s : ℝ) (hs : s ∈ Icc a b)
    (ivp : ∀ x, ∃ Z, Solves J κ L Z s b ∧ Z s = x) :
    ∀ x, bracket J (Y s) x = 0 → 0 ≤ energy (L s) x := by
  rcases hs.2.eq_or_lt with h | h
  · rw [h]
    exact hterm
  intro x hx
  obtain ⟨Z, hZ, hz⟩ := ivp x
  have hsub : Icc s b ⊆ Icc a b := Icc_subset_Icc hs.1 le_rfl
  have hd' : Decreasing L s b c :=
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hs.1 le_rfl) hd
  have hmono := (energy_antitone J h hc hN (hLip.mono hsub)
    (fun t ht => hL t (hsub ht)) hd' (fun t ht => hA t (hsub ht)) hZ).1
  have hbr := bracket_constant J (fun t ht => hL t (hsub ht))
    (restrict_solution J hs.1 le_rfl hY) hZ b (right_mem_Icc.mpr hs.2)
  rw [hz, hx] at hbr
  rw [← hz]
  exact (hterm (Z b) hbr).trans
    (hmono (left_mem_Icc.mpr hs.2) (right_mem_Icc.mpr hs.2) hs.2)

section IVP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : ℝ → E → E} {K : ℝ≥0} {s : ℝ}

open Metric

/-- Classical time evolution, with derivatives from inside the closed interval. -/
def Curve (f : ℝ → E → E) (a b : ℝ) (X : ℝ → E) : Prop :=
  ∀ t ∈ Icc a b, HasDerivWithinAt X (f t (X t)) (Icc a b) t

private theorem glue {X Y : ℝ → E} (hs : s ∈ Icc a b)
    (hx : Curve f a s X) (hy : Curve f s b Y) (he : X s = Y s) :
    ∃ Z, Curve f a b Z ∧ EqOn Z X (Icc a s) ∧ EqOn Z Y (Icc s b) := by
  let Z t := if t ≤ s then X t else Y t
  have hleft : EqOn Z X (Icc a s) := fun t ht => ite_eq_left ht.2
  have hright : EqOn Z Y (Icc s b) := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, show Z s = X s from ite_eq_left le_rfl, he]
    · exact ite_eq_right h.not_ge
  have dl : Curve f a s Z := by
    intro t ht
    rw [hleft ht]
    exact (hx _ ht).congr_of_mem (fun _ => @hleft _) ht
  have dr : Curve f s b Z := by
    intro t ht
    rw [hright ht]
    exact (hy _ ht).congr_of_mem (fun _ => @hright _) ht
  refine ⟨Z, ?_, hleft, hright⟩
  intro t ht
  rcases lt_trichotomy t s with h | h | h
  · refine (dl _ ⟨ht.1, h.le⟩).mono_of_mem_nhdsWithin ?_
    exact mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds h))) (fun _ hu => ⟨hu.1.1, le_of_lt hu.2⟩)
  · subst t
    rw [← Icc_union_Icc_eq_Icc hs.1 hs.2]
    exact (dl _ ⟨hs.1, le_rfl⟩).union (dr _ ⟨le_rfl, hs.2⟩)
  · refine (dr _ ⟨h.le, ht.2⟩).mono_of_mem_nhdsWithin ?_
    exact mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds h))) (fun _ hu => ⟨le_of_lt hu.2, hu.1.2⟩)

/-- Equality on the whole interval follows from equality at any one time. -/
theorem curve_unique {X Y : ℝ → E} (hf : ∀ t ∈ Icc a b, LipschitzWith K (f t))
    (hx : Curve f a b X) (hy : Curve f a b Y)
    (hs : s ∈ Icc a b) (he : X s = Y s) : EqOn X Y (Icc a b) := by
  have cx : ContinuousOn X (Icc a b) := fun t ht => (hx t ht).continuousWithinAt
  have cy : ContinuousOn Y (Icc a b) := fun t ht => (hy t ht).continuousWithinAt
  have hl : Icc a s ⊆ Icc a b := Icc_subset_Icc_right hs.2
  have hr : Icc s b ⊆ Icc a b := Icc_subset_Icc_left hs.1
  rw [← Icc_union_Icc_eq_Icc hs.1 hs.2]
  apply EqOn.union
  · have hsub : Ioc a s ⊆ Ioc a b := Ioc_subset_Ioc_right hs.2
    apply ODE_solution_unique_of_mem_Icc_left (s := fun _ => univ)
      (fun t ht => (hf t (Ioc_subset_Icc_self (hsub ht))).lipschitzOnWith)
      (cx.mono hl) _ (fun _ _ => mem_univ _) (cy.mono hl) _ (fun _ _ => mem_univ _) he
    · exact fun t ht => (hx t (Ioc_subset_Icc_self (hsub ht))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem (hsub ht))
    · exact fun t ht => (hy t (Ioc_subset_Icc_self (hsub ht))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem (hsub ht))
  · have hsub : Ico s b ⊆ Ico a b := Ico_subset_Ico_left hs.1
    apply ODE_solution_unique_of_mem_Icc_right (s := fun _ => univ)
      (fun t ht => (hf t (Ico_subset_Icc_self (hsub ht))).lipschitzOnWith)
      (cx.mono hr) _ (fun _ _ => mem_univ _) (cy.mono hr) _ (fun _ _ => mem_univ _) he
    · exact fun t ht => (hx t (Ico_subset_Icc_self (hsub ht))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem (hsub ht))
    · exact fun t ht => (hy t (Ico_subset_Icc_self (hsub ht))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem (hsub ht))

variable [CompleteSpace E]

/-- A local time step independent of the size of the initial state. -/
private theorem local_ivp (hf : ∀ t ∈ Icc a b, LipschitzWith K (f t))
    (hc : ∀ x, ContinuousOn (fun t => f t x) (Icc a b))
    (hshort : (2 * (K : ℝ) + 1) * (b - a) ≤ 1)
    (hs : s ∈ Icc a b) (x : E) : ∃ X, Curve f a b X ∧ X s = x := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc 0)
  let R : ℝ≥0 := max ‖x‖₊ M.toNNReal
  have hMR : M ≤ (R : ℝ) := (Real.le_coe_toNNReal M).trans
    (NNReal.coe_le_coe.mpr (le_max_right _ _))
  have hXR : x ∈ closedBall (0 : E) R := by
    rw [mem_closedBall, dist_zero_right]
    exact NNReal.coe_le_coe.mpr (le_max_left ‖x‖₊ M.toNNReal)
  have hpl : IsPicardLindelof f (⟨s, hs⟩ : Icc a b) 0 (2 * R) R
      ((2 * K + 1) * R) K := by
    refine ⟨fun t ht => (hf t ht).lipschitzOnWith, fun y _ => hc y, ?_, ?_⟩
    · intro t ht y hy
      rw [mem_closedBall, dist_zero_right] at hy
      have hdist := (hf t ht).dist_le_mul_of_le (show dist y 0 ≤ ↑(2 * R) by
        rwa [dist_zero_right])
      have htri := dist_triangle (f t y) (f t 0) 0
      rw [dist_zero_right, dist_zero_right] at htri
      push_cast at hdist ⊢
      linarith [hM t ht]
    · push_cast
      have hlen : max (b - s) (s - a) ≤ b - a := max_le
        (sub_le_sub_left hs.1 b) (sub_le_sub_right hs.2 a)
      have hstep := (mul_le_mul_of_nonneg_left hlen
        (show 0 ≤ 2 * (K : ℝ) + 1 by positivity)).trans hshort
      linarith [mul_le_mul_of_nonneg_right hstep R.coe_nonneg]
  obtain ⟨X, he, hX⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt hXR
  exact ⟨X, hX, he⟩

/-- Global initial or terminal value problem on an arbitrary compact interval.
No smallness condition on the operator, length, or data is imposed. -/
theorem curve_exists (hf : ∀ t ∈ Icc a b, LipschitzWith K (f t))
    (hc : ∀ x, ContinuousOn (fun t => f t x) (Icc a b))
    (hs : s ∈ Icc a b) (x : E) : ∃ X, Curve f a b X ∧ X s = x := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 * (K : ℝ) + 1) * (b - a))
  have h := hn.le
  clear hn
  induction n generalizing a b s x with
  | zero =>
    apply local_ivp hf hc _ hs x
    simpa using h.trans (show ((0 : ℕ) : ℝ) ≤ 1 by norm_num)
  | succ n ih =>
    by_cases hshort : (2 * (K : ℝ) + 1) * (b - a) ≤ 1
    · exact local_ivp hf hc hshort hs x
    let r := 2 * (K : ℝ) + 1
    have hr : 0 < r := by unfold r; positivity
    let m := b - 1 / r
    have hright : r * (b - m) = 1 := by
      unfold m
      rw [sub_sub_cancel, mul_one_div_cancel hr.ne']
    have hm : m ∈ Icc a b := by
      constructor
      · apply (mul_le_mul_iff_right₀ hr).mp
        change ¬ r * (b - a) ≤ 1 at hshort
        linarith
      · exact sub_le_self _ (by positivity)
    have hleft : (2 * (K : ℝ) + 1) * (m - a) ≤ n := by
      rw [Nat.cast_succ] at h
      unfold r at hright
      linarith
    have hl : Icc a m ⊆ Icc a b := Icc_subset_Icc_right hm.2
    have hu : Icc m b ⊆ Icc a b := Icc_subset_Icc_left hm.1
    have left := fun {t : ℝ} (ht : t ∈ Icc a m) (z : E) =>
      ih (fun u h => hf u (hl h)) (fun y => (hc y).mono hl) ht z hleft
    have right := fun {t : ℝ} (ht : t ∈ Icc m b) (z : E) =>
      local_ivp (fun u h => hf u (hu h)) (fun y => (hc y).mono hu) hright.le ht z
    rcases le_total s m with hsm | hms
    · obtain ⟨X, hx, ex⟩ := left ⟨hs.1, hsm⟩ x
      obtain ⟨Y, hy, ey⟩ := right ⟨le_rfl, hm.2⟩ (X m)
      obtain ⟨Z, hz, el, _⟩ := glue hm hx hy ey.symm
      exact ⟨Z, hz, (el ⟨hs.1, hsm⟩).trans ex⟩
    · obtain ⟨Y, hy, ey⟩ := right ⟨hms, hs.2⟩ x
      obtain ⟨X, hx, ex⟩ := left ⟨hm.1, le_rfl⟩ (Y m)
      obtain ⟨Z, hz, _, er⟩ := glue hm hx hy ex
      exact ⟨Z, hz, (er ⟨hms, hs.2⟩).trans ey⟩

/-- Integral form with L¹ source, in either time direction. -/
def Mild (A : ℝ → E →L[ℝ] E) (F : ℝ → E) (a b s : ℝ) (x : E) (X : ℝ → E) : Prop :=
  ContinuousOn X (Icc a b) ∧
    ∀ t ∈ Icc a b, X t = x + ∫ u in s..t, A u (X u) + F u

/-- Existence for (ev:eq), allowing any Banach space and integrable forcing.
Subtracting the primitive of F leaves a continuous vector field, so the
classical result applies even at discontinuities of F. -/
theorem mild_exists_unique {A : ℝ → E →L[ℝ] E} {F : ℝ → E}
    (hA : ContinuousOn A (Icc a b)) (hF : IntervalIntegrable F volume a b)
    (hs : s ∈ Icc a b) (x : E) :
    ∃ X, Mild A F a b s x X ∧ ∀ Y, Mild A F a b s x Y → EqOn X Y (Icc a b) := by
  let G t := ∫ u in s..t, F u
  have hG : ContinuousOn G (Icc a b) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hF (Icc_subset_uIcc hs)
    rwa [uIcc_of_le (hs.1.trans hs.2)] at h
  let v t y := A t (y + G t)
  obtain ⟨M, hm⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  have hv (t : ℝ) (ht : t ∈ Icc a b) : LipschitzWith M.toNNReal (v t) := by
    apply LipschitzWith.of_dist_le_mul
    intro u w
    unfold v
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, add_sub_add_right_eq_sub]
    exact (A t).le_of_opNorm_le ((hm t ht).trans (Real.le_coe_toNNReal _)) _
  have hc (y) : ContinuousOn (fun t => v t y) (Icc a b) :=
    hA.clm_apply (continuousOn_const.add hG)
  obtain ⟨Z, hZ, hZs⟩ := curve_exists hv hc hs x
  have cz : ContinuousOn Z (Icc a b) := fun t ht => (hZ t ht).continuousWithinAt
  have cvel : ContinuousOn (fun t => v t (Z t)) (Icc a b) :=
    hA.clm_apply (cz.add hG)
  have hFi (t : ℝ) (ht : t ∈ Icc a b) : IntervalIntegrable F volume s t :=
    hF.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc hs) (Icc_subset_uIcc ht))
  refine ⟨fun t => Z t + G t, ⟨cz.add hG, ?_⟩, ?_⟩
  · intro t ht
    have hsub := uIcc_subset_Icc hs ht
    have hi := (cvel.mono hsub).intervalIntegrable (μ := volume)
    have hInt : (∫ u in s..t, v u (Z u)) = Z t - Z s := by
      apply intervalIntegral.integral_eq_sub_of_hasDeriv_right (cz.mono hsub) _ hi
      intro u hu
      have hu' : u ∈ uIcc s t := Ioo_subset_Icc_self hu
      exact ((hZ u (hsub hu')).mono hsub).hasDerivAt
        (Icc_mem_nhds hu.1 hu.2) |>.hasDerivWithinAt
    change Z t + G t = x + ∫ u in s..t, v u (Z u) + F u
    rw [intervalIntegral.integral_add hi (hFi t ht), hInt, hZs, ← add_assoc,
      add_sub_cancel]
  · intro Y hY
    have cA := hA.clm_apply hY.1
    have hcurve : Curve v a b (fun t => Y t - G t) := by
      intro t ht
      change HasDerivWithinAt _ (A t (Y t - G t + G t)) _ _
      rw [sub_add_cancel]
      have : Fact (t ∈ Icc a b) := ⟨ht⟩
      have hint := (cA.mono (uIcc_subset_Icc hs ht)).intervalIntegrable (μ := volume)
      have der : HasDerivWithinAt (fun w => x + ∫ u in s..w, A u (Y u))
          (A t (Y t)) (Icc a b) t := by
        apply HasDerivWithinAt.const_add
        exact intervalIntegral.integral_hasDerivWithinAt_right hint
          (cA.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (cA t ht)
      refine der.congr_of_mem (fun w hw => ?_) ht
      rw [hY.2 w hw, intervalIntegral.integral_add
        ((cA.mono (uIcc_subset_Icc hs hw)).intervalIntegrable (μ := volume)) (hFi w hw)]
      simp only [G, ← add_assoc, add_sub_cancel_right]
    have he : Z s = Y s - G s := by simp [G, hZs, hY.2 s hs]
    intro t ht
    exact eq_sub_iff_add_eq.mp (curve_unique hv hZ hcurve hs he ht)

end IVP

private theorem velocity_lipschitz {N : ℝ} (hN : 0 ≤ N)
    (hA : ∀ t ∈ Icc a b, ∀ x, ‖velocity J (κ t) (L t) x‖ ≤ N * ‖x‖) :
    ∀ t ∈ Icc a b, LipschitzWith N.toNNReal (velocity J (κ t) (L t)) := by
  intro t ht
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := hA t ht (x - y)
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal N hN]
  simpa only [velocity, map_sub, smul_sub] using h

private theorem velocity_continuous (hκ : ContinuousOn κ (Icc a b))
    (hL : ContinuousOn L (Icc a b)) (x : H) :
    ContinuousOn (fun t => velocity J (κ t) (L t) x) (Icc a b) :=
  (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hκ)).smul
    (J.op.continuous.comp_continuousOn (hL.clm_apply continuousOn_const))

/-- The homogeneous propagator exists with data prescribed at any one time.
Uniqueness is equality of the restrictions to the given time interval. -/
theorem solution_exists_unique [CompleteSpace H] {N s : ℝ}
    (hN : 0 ≤ N) (hκ : ContinuousOn κ (Icc a b)) (hL : ContinuousOn L (Icc a b))
    (hA : ∀ t ∈ Icc a b, ∀ x, ‖velocity J (κ t) (L t) x‖ ≤ N * ‖x‖)
    (hs : s ∈ Icc a b) (x : H) :
    ∃ X, Solves J κ L X a b ∧ X s = x ∧
      ∀ Y, Solves J κ L Y a b → Y s = x → EqOn X Y (Icc a b) := by
  have hLip := velocity_lipschitz J hN hA
  obtain ⟨X, hX, he⟩ := curve_exists hLip (velocity_continuous J hκ hL) hs x
  exact ⟨X, hX, he, fun Y hY hye => curve_unique hLip hX hY hs (he.trans hye.symm)⟩

/-- A solution with nonzero terminal value is nowhere zero. -/
theorem solution_ne_zero {N : ℝ} (hN : 0 ≤ N)
    (hA : ∀ t ∈ Icc a b, ∀ x, ‖velocity J (κ t) (L t) x‖ ≤ N * ‖x‖)
    (hY : Solves J κ L Y a b) (hne : Y b ≠ 0) :
    ∀ t ∈ Icc a b, Y t ≠ 0 := by
  intro t ht ht0
  have hzero : Solves J κ L (fun _ => 0) a b := by
    intro u _
    simpa [velocity] using hasDerivWithinAt_const u (Icc a b) (0 : H)
  apply hne
  exact curve_unique (velocity_lipschitz J hN hA) hY hzero ht ht0
    (right_mem_Icc.mpr (ht.1.trans ht.2))

/-- Lemma 4.2(a), transport of every terminal hyperplane hypothesis.
The restricted solution is unchanged, and the initial-value step uses
the preceding global construction. -/
theorem transport_hyperplane [CompleteSpace H] {c N : ℝ} {K : ℝ≥0}
    (hc : 0 ≤ c) (hN : 0 ≤ N) (hLip : LipschitzOnWith K L (Icc a b))
    (hκ : ContinuousOn κ (Icc a b))
    (hL : ∀ t ∈ Icc a b, Symmetric (L t)) (hd : Decreasing L a b c)
    (hA : ∀ t ∈ Icc a b, ∀ x, ‖velocity J (κ t) (L t) x‖ ≤ N * ‖x‖)
    (hY : Solves J κ L Y a b) (hne : Y b ≠ 0) (hnull : bracket J (Y b) (Y b) = 0)
    (hterm : ∀ x, bracket J (Y b) x = 0 → 0 ≤ energy (L b) x)
    (s : ℝ) (hs : s ∈ Icc a b) :
    Y s ≠ 0 ∧ bracket J (Y s) (Y s) = 0 ∧
      ∀ x, bracket J (Y s) x = 0 → 0 ≤ energy (L s) x := by
  have hb : b ∈ Icc a b := right_mem_Icc.mpr (hs.1.trans hs.2)
  refine ⟨solution_ne_zero J hN hA hY hne s hs, ?_, ?_⟩
  · rw [bracket_constant J hL hY hY s hs, ← bracket_constant J hL hY hY b hb, hnull]
  · apply hyperplane_earlier J hc hN hLip hL hd hA hY hterm s hs
    intro x
    have hsub : Icc s b ⊆ Icc a b := Icc_subset_Icc_left hs.1
    obtain ⟨Z, hZ, he, _⟩ := solution_exists_unique J hN (hκ.mono hsub)
      (hLip.continuousOn.mono hsub) (fun t ht => hA t (hsub ht))
      (left_mem_Icc.mpr hs.2) x
    exact ⟨Z, hZ, he⟩

end Gsqg.Indefinite

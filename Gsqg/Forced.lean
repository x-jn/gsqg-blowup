module

public import Gsqg.Indefinite
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

@[expose] public section

/-! # Forced evolution in Section 4 -/

noncomputable section
namespace Gsqg.Indefinite

open Set MeasureTheory Filter
open scoped RealInnerProductSpace ComplexConjugate NNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

variable (J : Exchange H)
variable {a b : ℝ} {κ : ℝ → ℝ} {L : ℝ → H →L[ℝ] H} {X Y : ℝ → H}

section Regularity

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Absolute continuity of a Banach-valued primitive by domination by the
primitive of the norm. -/
theorem primitive_ac {g : ℝ → E} {s : ℝ} (hg : IntervalIntegrable g volume a b)
    (hs : s ∈ uIcc a b) (x : E) :
    AbsolutelyContinuousOnInterval (fun t => x + ∫ u in s..t, g u) a b := by
  have h := hg.norm.absolutelyContinuousOnInterval_intervalIntegral hs
  refine squeeze_zero' ?_ ?_ h
  · exact .of_forall fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg
  rw [eventually_inf_principal]
  filter_upwards with A hA
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨hu, hv⟩ := hA.1 i hi
  have hiu := hg.mono_set (uIcc_subset_uIcc hs hu)
  have hiv := hg.mono_set (uIcc_subset_uIcc hs hv)
  rw [dist_add_left, dist_eq_norm, intervalIntegral.integral_interval_sub_left hiu hiv,
    Real.dist_eq, intervalIntegral.integral_interval_sub_left hiu.norm hiv.norm]
  exact intervalIntegral.norm_integral_le_abs_integral_norm

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private theorem pair_ac {f : ℝ → E} {g : ℝ → F}
    (hf : AbsolutelyContinuousOnInterval f a b) (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun t => (f t, g t)) a b := by
  apply squeeze_zero (fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg) (fun u => ?_)
    (by simpa using Tendsto.add hf hg)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => max_le
    (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg)

private theorem smooth_ac {f : E → F} {g : ℝ → E}
    (hf : ContDiff ℝ 1 f) (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun t => f (g t)) a b := by
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc.image_of_continuousOn hg.continuousOn)
    hf.locallyLipschitz.locallyLipschitzOn
  exact hK.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hg

/-- Recover the a.e. differential equation and absolute continuity from
the L¹ integral equation, including moving initial points. -/
theorem mild_regularity [CompleteSpace E] {A : ℝ → E →L[ℝ] E} {g Z : ℝ → E}
    {s : ℝ} {x : E} (hA : ContinuousOn A (Icc a b)) (hg : IntervalIntegrable g volume a b)
    (hs : s ∈ Icc a b) (hZ : Mild A g a b s x Z) :
    AbsolutelyContinuousOnInterval Z a b ∧
      ∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt Z (A t (Z t) + g t) t := by
  let v := fun t => A t (Z t) + g t
  have hab := hs.1.trans hs.2
  have hv : IntervalIntegrable v volume a b :=
    ((hA.clm_apply hZ.1).intervalIntegrable_of_Icc hab).add hg
  have he : EqOn (fun t => x + ∫ u in s..t, v u) Z (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact hZ.2 |> fun h t ht => (h t ht).symm
  refine ⟨(primitive_ac hv (Icc_subset_uIcc hs) x).congr he, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae
    hv.ae_hasDerivAt_integral] with t ht h
  have hm := Icc_subset_uIcc (Ioo_subset_Icc_self ht)
  have d := (h hm s (Icc_subset_uIcc hs)).const_add x
  exact d.congr_of_eventuallyEq (he.symm.eventuallyEq_of_mem
    (mem_of_superset (Icc_mem_nhds ht.1 ht.2) Icc_subset_uIcc))

end Regularity

/-- Operator version of (ev:eq) for the mild solution construction. -/
def generator (κ : ℝ) (L : H →L[ℝ] H) : H →L[ℝ] H :=
  (-Complex.I * κ) • ((J.op.restrictScalars ℝ).comp L)

theorem generator_continuous (hκ : ContinuousOn κ (Icc a b))
    (hL : ContinuousOn L (Icc a b)) :
    ContinuousOn (fun t => generator J (κ t) (L t)) (Icc a b) :=
  (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hκ)).smul
    (continuousOn_const.clm_comp hL)

/-- Forced evolution along one spatial frequency. -/
def Forced (κ : ℝ → ℝ) (L : ℝ → H →L[ℝ] H) (X F : ℝ → H) (a b : ℝ) : Prop :=
  AbsolutelyContinuousOnInterval X a b ∧ ∀ᵐ t ∂volume.restrict (Ioo a b),
    HasDerivAt X (velocity J (κ t) (L t) (X t) + F t) t

theorem forced_exists [CompleteSpace H] {F : ℝ → H}
    (hab : a ≤ b) (hκ : ContinuousOn κ (Icc a b)) (hL : ContinuousOn L (Icc a b))
    (hF : IntervalIntegrable F volume a b) (x : H) :
    ∃ X, Forced J κ L X F a b ∧ X a = x := by
  have hA := generator_continuous J hκ hL
  have ha := left_mem_Icc.mpr hab
  obtain ⟨X, hX, _⟩ := mild_exists_unique hA hF ha x
  exact ⟨X, mild_regularity hA hF ha hX, by simpa using hX.2 a ha⟩

private theorem ac_compare {f g : ℝ → ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : IntervalIntegrable g volume a b)
    (hd : ∀ᵐ t ∂volume.restrict (Ioo a b), deriv f t ≤ g t) :
    f b - f a ≤ ∫ t in a..b, g t := by
  rw [← hf.integral_deriv_eq_sub]
  apply intervalIntegral.integral_mono_ae_restrict hab hf.intervalIntegrable_deriv hg
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  exact hd

/-- In a Hilbert space, an absolutely continuous function whose derivative
vanishes almost everywhere is constant. -/
theorem ac_constant {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Z : ℝ → E} (hZ : AbsolutelyContinuousOnInterval Z a b)
    (hd : ∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt Z 0 t) :
    ∀ t ∈ Icc a b, Z t = Z a := by
  intro t ht
  let f u := ‖Z u - Z a‖ ^ 2
  have hac : AbsolutelyContinuousOnInterval f a b :=
    smooth_ac (f := fun z : E => ‖z - Z a‖ ^ 2)
      ((contDiff_id.sub contDiff_const).norm_sq ℝ) hZ
  have hsub : uIcc a t ⊆ uIcc a b := uIcc_subset_uIcc_left (Icc_subset_uIcc ht)
  have hd' : ∀ᵐ u ∂volume.restrict (Ioo a t), deriv f u ≤ (0 : ℝ) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hd]
      with u hu
    have de := (hu.sub_const (Z a)).norm_sq
    unfold f
    rw [de.deriv, inner_zero_right, mul_zero]
  have h := ac_compare ht.1 (hac.mono hsub) (intervalIntegrable_const (c := 0)) hd'
  simp only [f, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero, intervalIntegral.integral_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (eq_zero_of_pow_eq_zero (le_antisymm h (sq_nonneg _))))

variable {F : ℝ → H}

/-- The exchange involution is an isometry. -/
theorem norm_flat (x : H) : ‖J.op x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), J.symm, J.inv]

theorem norm_bracket_le (x y : H) : ‖bracket J x y‖ ≤ ‖x‖ * ‖y‖ := by
  simpa only [bracket, norm_flat] using norm_inner_le_norm (𝕜 := ℂ) (J.op x) y

theorem bracket_derivative {t : ℝ} (hL : Symmetric (L t))
    (hx : HasDerivAt X (velocity J (κ t) (L t) (X t) + F t) t)
    (dy : HasDerivAt Y (velocity J (κ t) (L t) (Y t)) t) :
    HasDerivAt (fun u => bracket J (Y u) (X u)) (bracket J (Y t) (F t)) t := by
  have dm := ((J.op.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t dy).inner ℂ hx
  have he : bracket J (Y t) (velocity J (κ t) (L t) (X t) + F t) +
      bracket J (velocity J (κ t) (L t) (Y t)) (X t) = bracket J (Y t) (F t) := by
    have hc := bracket_skew J hL (κ t) (Y t) (X t)
    unfold bracket at hc ⊢
    rw [inner_add_right, add_right_comm, hc, zero_add]
  rw [← he]
  exact dm

private theorem complex_ftc {m g : ℝ → ℂ} (hm : AbsolutelyContinuousOnInterval m a b)
    (hg : IntervalIntegrable g volume a b)
    (hdm : ∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt m (g t) t) :
    ∀ t ∈ Icc a b, m t = m a + ∫ u in a..t, g u := by
  let d t := m t - (m a + ∫ u in a..t, g u)
  have hd : AbsolutelyContinuousOnInterval d a b :=
    hm.sub (primitive_ac hg left_mem_uIcc (m a))
  have dz : ∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt d 0 t := by
    filter_upwards [hdm, ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae hg.ae_hasDerivAt_integral] with t dm ht h
    have hp := h (Icc_subset_uIcc (Ioo_subset_Icc_self ht)) a left_mem_uIcc
    have ds := dm.sub (hp.const_add (m a))
    rw [sub_self] at ds
    exact ds
  intro t ht
  have h := ac_constant (E := ℂ) hd dz t ht
  apply sub_eq_zero.mp
  exact h.trans (by simp [d])

/-- Lemma 4.2(b), the inhomogeneous bracket identity. -/
theorem forced_bracket {N : ℝ} (hab : a < b) (hN : 0 ≤ N)
    (hL : ∀ t ∈ Icc a b, Symmetric (L t))
    (hA : ∀ t ∈ Icc a b, ∀ x, ‖velocity J (κ t) (L t) x‖ ≤ N * ‖x‖)
    (hX : Forced J κ L X F a b) (hY : Solves J κ L Y a b)
    (hF : IntervalIntegrable (fun t => bracket J (Y t) (F t)) volume a b) :
    ∀ t ∈ Icc a b, bracket J (Y t) (X t) =
      bracket J (Y a) (X a) + ∫ u in a..t, bracket J (Y u) (F u) := by
  obtain ⟨K, hy⟩ := solution_lipschitz J hab hY hN hA
  rw [← uIcc_of_le hab.le] at hy
  apply complex_ftc (m := fun u => bracket J (Y u) (X u)) _ hF
  · filter_upwards [hX.2, ae_restrict_mem measurableSet_Ioo] with t hx ht
    have htm := Ioo_subset_Icc_self ht
    exact bracket_derivative J (hL t htm) hx ((hY t htm).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  · have hc : ContDiff ℝ 1 (fun p : H × H => bracket J p.1 p.2) :=
      ((J.op.restrictScalars ℝ).contDiff.comp contDiff_fst).inner ℂ contDiff_snd
    have hh := pair_ac (f := Y) (g := X) hy.absolutelyContinuousOnInterval hX.1
    exact smooth_ac (f := fun p : H × H => bracket J p.1 p.2)
      (g := fun u => (Y u, X u)) hc hh

/-- The source in the bracket equation is integrable. -/
theorem bracket_integrable (hY : ContinuousOn Y (uIcc a b))
    (hF : IntervalIntegrable F volume a b) :
    IntervalIntegrable (fun t => bracket J (Y t) (F t)) volume a b := by
  obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn hY
  rw [intervalIntegrable_iff]
  have hmeas := (J.op.continuous.comp_continuousOn hY).mono uIoc_subset_uIcc
  refine Integrable.mono' (intervalIntegrable_iff.mp (hF.norm.const_mul M))
    (Continuous.comp_aestronglyMeasurable₂ (g := inner ℂ) continuous_inner
      (hmeas.aestronglyMeasurable measurableSet_uIoc) hF.aestronglyMeasurable_restrict_uIoc) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  exact (norm_bracket_le J _ _).trans
    (mul_le_mul_of_nonneg_right (hM t (uIoc_subset_uIcc ht)) (norm_nonneg _))

/-- The correction used to meet the terminal constraint, with an arbitrary
target bracket value. -/
def correction (y : H) (z : ℂ) : H := (z / (‖y‖ : ℂ) ^ 2) • J.op y

theorem bracket_correction {y : H} (hy : y ≠ 0) (z : ℂ) :
    bracket J y (correction J y z) = z := by
  have h : (‖y‖ : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr
    (norm_ne_zero_iff.mpr hy))
  unfold correction bracket
  rw [inner_smul_right, show inner ℂ (J.op y) (J.op y) = _ from bracket_flat J y,
    div_mul_cancel₀ z h]

theorem norm_correction (y : H) (z : ℂ) : ‖correction J y z‖ = ‖z‖ / ‖y‖ := by
  unfold correction
  rw [norm_smul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _), norm_flat]
  by_cases hy : y = 0
  · simp [hy]
  have h : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  rw [sq, div_mul_eq_div_div, div_mul_cancel₀ _ h]

/-- The quadratic form is bounded below by only the size of the transverse
component and its product with the ambient norm. -/
theorem energy_lower {D : H →L[ℝ] H} {N p : ℝ} (hD : ‖D‖ ≤ N)
    {y : H} (hy : y ≠ 0)
    (hpos : ∀ u, bracket J y u = 0 → 0 ≤ energy D u)
    (x : H) (hp : ‖bracket J y x‖ / ‖y‖ ≤ p) :
    -(2 * N * ‖x‖ * p + N * p ^ 2) ≤ energy D x := by
  let z := correction J y (bracket J y x)
  have hz : ‖z‖ ≤ p := (norm_correction J y _).trans_le hp
  have hn : 0 ≤ N := (norm_nonneg D).trans hD
  have ht : 0 ≤ p := (norm_nonneg z).trans hz
  have he : bracket J y (x - z) = 0 := by
    have hb := bracket_correction J hy (bracket J y x)
    change bracket J y z = _ at hb
    unfold bracket at hb ⊢
    rw [inner_sub_right, hb, sub_self]
  have hl := hpos _ he
  unfold energy at hl ⊢
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right] at hl
  have hz' := (D.le_of_opNorm_le hD z).trans (mul_le_mul_of_nonneg_left hz hn)
  have hx := D.le_of_opNorm_le hD x
  have hz1 := (abs_real_inner_le_norm x (D z)).trans (mul_le_mul_of_nonneg_left hz'
    (norm_nonneg _))
  have hz2 := (abs_real_inner_le_norm z (D x)).trans (mul_le_mul hz hx (norm_nonneg _) ht)
  have hz3 := (real_inner_le_norm z (D z)).trans (mul_le_mul hz hz' (norm_nonneg _) ht)
  linarith [(abs_le.mp hz1).1, (abs_le.mp hz2).1]

theorem energy_upper {D : H →L[ℝ] H} {N : ℝ} (hD : ‖D‖ ≤ N) (x : H) :
    energy D x ≤ N * ‖x‖ ^ 2 := by
  calc
    _ ≤ ‖x‖ * ‖D x‖ := real_inner_le_norm _ _
    _ ≤ ‖x‖ * (N * ‖x‖) := mul_le_mul_of_nonneg_left (D.le_of_opNorm_le hD _) (norm_nonneg _)
    _ = _ := by ring

private theorem forced_energy_derivative {t : ℝ} {L' : H →L[ℝ] H}
    (hL : Symmetric (L t)) (dL : HasDerivAt L L' t)
    (dx : HasDerivAt X (velocity J (κ t) (L t) (X t) + F t) t) :
    HasDerivAt (fun s => energy (L s) (X s))
      (energy L' (X t) + 2 * ⟪F t, L t (X t)⟫) t := by
  have dm := dx.inner ℝ (dL.clm_apply dx)
  have he : ⟪X t, L t (F t)⟫ = ⟪F t, L t (X t)⟫ := by
    rw [real_inner_eq_re_inner ℂ, real_inner_eq_re_inner ℂ, ← hL, inner_re_symm]
  rw [map_add, inner_add_right, inner_add_right, inner_add_left, he] at dm
  have h := energy_skew J hL (κ t) (X t)
  unfold energy
  convert dm using 1
  linarith

/-- Modified energy from the homogeneous argument with the source terms retained. -/
def compensated (N c : ℝ) (D : H →L[ℝ] H) (x : H) : ℝ :=
  c * ‖x‖ ^ 2 + 2 * N * energy D x

private theorem compensated_rate {c N : ℝ} {t : ℝ} {L' : H →L[ℝ] H}
    (hc : 0 ≤ c) (hN : 0 ≤ N) (hL : Symmetric (L t))
    (hB : ‖L t‖ ≤ N)
    (hA : ‖velocity J (κ t) (L t) (X t)‖ ≤ N * ‖X t‖)
    (dL : HasDerivAt L L' t) (hd : energy L' (X t) ≤ -c * ‖X t‖ ^ 2)
    (dx : HasDerivAt X (velocity J (κ t) (L t) (X t) + F t) t) :
    deriv (fun s => compensated N c (L s) (X s)) t ≤
      2 * (c + 2 * N ^ 2) * ‖X t‖ * ‖F t‖ := by
  have dm := forced_energy_derivative J hL dL dx
  have dh := (dx.norm_sq.const_mul c).add (dm.const_mul (2 * N))
  unfold compensated
  refine dh.deriv.trans_le ?_
  rw [inner_add_right]
  have h1 := (real_inner_le_norm (X t) _).trans (mul_le_mul_of_nonneg_left hA
    (norm_nonneg (X t)))
  have h2 := (real_inner_le_norm (F t) _).trans (mul_le_mul_of_nonneg_left
    ((L t).le_of_opNorm_le hB (X t)) (norm_nonneg (F t)))
  linarith only [mul_le_mul_of_nonneg_left h1 hc, mul_le_mul_of_nonneg_left h2 hN,
    mul_le_mul_of_nonneg_left hd hN, mul_le_mul_of_nonneg_left (real_inner_le_norm (X t) (F t)) hc]

/-- A bound on the change in compensated energy on a compact time interval. -/
theorem compensated_gain {c N M : ℝ} {K : ℝ≥0}
    (hab : a ≤ b) (hc : 0 ≤ c) (hN : 0 ≤ N)
    (hLip : LipschitzOnWith K L (Icc a b)) (hL : ∀ t ∈ Icc a b, Symmetric (L t))
    (hB : ∀ t ∈ Icc a b, ‖L t‖ ≤ N)
    (hA : ∀ t ∈ Icc a b, ∀ x, ‖velocity J (κ t) (L t) x‖ ≤ N * ‖x‖)
    (hd : Decreasing L a b c) (hX : Forced J κ L X F a b)
    (hF : IntervalIntegrable F volume a b) (hM : ∀ t ∈ Icc a b, ‖X t‖ ≤ M)
    (t : ℝ) (ht : t ∈ Icc a b) :
    compensated N c (L t) (X t) - compensated N c (L a) (X a) ≤
      2 * (c + 2 * N ^ 2) * M * ∫ u in a..t, ‖F u‖ := by
  have hL' := hLip
  rw [← uIcc_of_le hab] at hL'
  have hcont : ContDiff ℝ 1 (fun p : (H →L[ℝ] H) × H => energy p.1 p.2) :=
    contDiff_snd.inner ℝ (contDiff_fst.clm_apply contDiff_snd)
  have hac : AbsolutelyContinuousOnInterval (fun u => compensated N c (L u) (X u)) a b :=
    ((smooth_ac (contDiff_norm_sq ℝ) hX.1).const_mul c).add
      ((smooth_ac hcont (pair_ac hL'.absolutelyContinuousOnInterval hX.1)).const_mul (2 * N))
  have hsub := uIcc_subset_uIcc_left (Icc_subset_uIcc ht)
  rw [← intervalIntegral.integral_const_mul]
  apply ac_compare ht.1 (hac.mono hsub) ((hF.norm.mono_set hsub).const_mul _)
  apply ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2)
  filter_upwards [hd, hX.2, ae_restrict_mem measurableSet_Ioo] with u h1 h2 h3
  obtain ⟨D, dL, hD⟩ := h1
  have hm := Ioo_subset_Icc_self h3
  refine (compensated_rate J hc hN (hL u hm) (hB u hm) (hA u hm _) dL (hD _) h2).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM u hm) (by positivity))
    (norm_nonneg _)

/-- The scalar absorption at a time of maximum norm. -/
private theorem absorb {c N M p G H₀ H₁ : ℝ} (hc : 0 < c)
    (hp : 0 ≤ p) (hM : 0 ≤ M) (hg : G ≤ p)
    (h₀ : H₀ ≤ (c + 2 * N ^ 2) * p ^ 2)
    (h₁ : c * M ^ 2 - 2 * N * (2 * N * M * p + N * p ^ 2) ≤ H₁)
    (hd : H₁ - H₀ ≤ 2 * (c + 2 * N ^ 2) * M * G) :
    c * M ≤ 3 * (c + 4 * N ^ 2) * p := by
  rcases le_or_gt M p with h | h
  · have h' : c ≤ 3 * (c + 4 * N ^ 2) := by linarith [sq_nonneg N]
    exact mul_le_mul h' h hM (by positivity)
  · have hm := hp.trans_lt h
    apply (mul_le_mul_iff_left₀ hm).mp
    have hp2 := mul_le_mul_of_nonneg_right h.le hp
    have h1 := mul_le_mul_of_nonneg_left hg (show 0 ≤ 2 * (c + 2 * N ^ 2) * M by positivity)
    have h2 := mul_le_mul_of_nonneg_left hp2 (show 0 ≤ c + 4 * N ^ 2 by positivity)
    linarith only [h₀, h₁, hd, h1, h2]

/-- Control of the inhomogeneous solution from one transverse component.
The proof uses the energy estimate directly, with no derivative of a
time-dependent basis or projection. -/
theorem forced_bound {c N p : ℝ} {K : ℝ≥0}
    (hab : a ≤ b) (hc : 0 < c) (hN : 0 ≤ N)
    (hLip : LipschitzOnWith K L (Icc a b)) (hL : ∀ t ∈ Icc a b, Symmetric (L t))
    (hB : ∀ t ∈ Icc a b, ‖L t‖ ≤ N)
    (hA : ∀ t ∈ Icc a b, ∀ x, ‖velocity J (κ t) (L t) x‖ ≤ N * ‖x‖)
    (hd : Decreasing L a b c) (hX : Forced J κ L X F a b)
    (hF : IntervalIntegrable F volume a b)
    (hpi : ‖X a‖ ≤ p) (hpf : (∫ u in a..b, ‖F u‖) ≤ p)
    (hp : ∀ t ∈ Icc a b, -(2 * N * ‖X t‖ * p + N * p ^ 2) ≤ energy (L t) (X t)) :
    ∀ t ∈ Icc a b, c * ‖X t‖ ≤ 3 * (c + 4 * N ^ 2) * p := by
  have hp0 := (norm_nonneg _).trans hpi
  have hcont := hX.1.continuousOn.norm
  rw [uIcc_of_le hab] at hcont
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hcont
  have hδ := compensated_gain J hab hc.le hN hLip hL hB hA hd hX hF
    (M := ‖X s‖) (fun _ hu => hmax hu) s hs
  have hg := (intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
    (.of_forall (fun _ => norm_nonneg _)) hF.norm).trans hpf
  intro t ht
  refine (mul_le_mul_of_nonneg_left (hmax ht) hc.le).trans ?_
  apply absorb hc hp0 (norm_nonneg _) hg _ _ hδ
  · have ha := energy_upper (hB a (left_mem_Icc.mpr hab)) (X a)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hpi 2
    unfold compensated
    linarith only [mul_le_mul_of_nonneg_left hsq (show 0 ≤ c + 2 * N ^ 2 by positivity),
      mul_le_mul_of_nonneg_left ha hN]
  · unfold compensated
    linarith only [mul_le_mul_of_nonneg_left (hp s hs) hN]

/-- Subtract the future source contribution from the terminal bracket. -/
def target (Y F : ℝ → H) (b : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  z - ∫ u in t..b, bracket J (Y u) (F u)

/-- Bound the transverse component by the ratio estimate in Lemma 4.2(a). -/
theorem target_bound {P : ℝ} (hP : 0 ≤ P) (hY : ContinuousOn Y (uIcc a b))
    (hne : ∀ t ∈ Icc a b, Y t ≠ 0)
    (hprop : ∀ t ∈ Icc a b, ∀ u ∈ Icc a b, t ≤ u → ‖Y u‖ ≤ P * ‖Y t‖)
    (hF : IntervalIntegrable F volume a b) (z : ℂ) (t : ℝ) (ht : t ∈ Icc a b) :
    ‖target J Y F b z t‖ / ‖Y t‖ ≤ P * (‖z‖ / ‖Y b‖ + ∫ u in a..b, ‖F u‖) := by
  have hb := right_mem_Icc.mpr (ht.1.trans ht.2)
  have hn := norm_pos_iff.mpr (hne _ ht)
  have hnb := norm_pos_iff.mpr (hne _ hb)
  have hsub := uIcc_subset_uIcc_right (Icc_subset_uIcc ht)
  have hi := (bracket_integrable J hY hF).mono_set hsub
  have hf := (hF.norm.mono_set hsub).const_mul (P * ‖Y t‖)
  have hInt : ‖∫ u in t..b, bracket J (Y u) (F u)‖ ≤
      P * ‖Y t‖ * ∫ u in a..b, ‖F u‖ := by
    have hcomp := intervalIntegral.integral_mono_on ht.2 hi.norm hf
      (fun u hu => (norm_bracket_le J _ _).trans
        (mul_le_mul_of_nonneg_right (hprop t ht u ⟨ht.1.trans hu.1, hu.2⟩ hu.1)
          (norm_nonneg _)))
    rw [intervalIntegral.integral_const_mul] at hcomp
    exact (intervalIntegral.norm_integral_le_integral_norm ht.2).trans
      (hcomp.trans (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval
        ht.1 ht.2 le_rfl (.of_forall fun _ => norm_nonneg _) hF.norm) (by positivity)))
  have hz := mul_le_mul_of_nonneg_left (hprop t ht b hb ht.2)
    (show 0 ≤ ‖z‖ / ‖Y b‖ by positivity)
  rw [div_mul_cancel₀ _ hnb.ne'] at hz
  unfold target
  apply (div_le_iff₀ hn).mpr
  refine (norm_sub_le _ _).trans ?_
  linarith only [hz, hInt]

/-- Convert the quantitative inhomogeneous bound to a polynomial in N and Q. -/
theorem forced_polynomial {Q N m d : ℝ} (hQ : 2 ≤ Q) (hN : 1 ≤ N)
    (hd : 0 ≤ d)
    (h : 1 / (2 * Q ^ 3) * m ≤ 3 * (1 / (2 * Q ^ 3) + 4 * N ^ 2) *
      (N * Q ^ 3 * d)) :
    m ≤ 27 * N ^ 3 * Q ^ 6 * d := by
  have hQ1 : 1 ≤ Q := by linarith
  have hQ0 : 0 < Q := by linarith
  have hn := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hN (n := 2)) (one_le_pow₀ hQ1 (n := 3))
  have hu : 0 < 2 * Q ^ 3 := by positivity
  have hscaled := mul_le_mul_of_nonneg_left h hu.le
  rw [← mul_assoc _ _ m, mul_one_div_cancel hu.ne', one_mul, ← mul_assoc,
    mul_left_comm (2 * Q ^ 3) 3, mul_add, mul_one_div_cancel hu.ne'] at hscaled
  have hpos : 0 ≤ N * Q ^ 3 * d := by positivity
  linarith only [hscaled, mul_le_mul_of_nonneg_right hn hpos]

/-- Lemma 4.2(b), including the rule (ev:rule) prescribing the initial datum.
For N = Q^m the explicit coefficient is bounded by a fixed power of Q. -/
theorem selected_estimate [CompleteSpace H] {N Q : ℝ} {K : ℝ≥0}
    (hab : a ≤ b) (hQ : 2 ≤ Q) (hN : 1 ≤ N)
    (hLip : LipschitzOnWith K L (Icc a b)) (hκ : ContinuousOn κ (Icc a b))
    (hL : ∀ t ∈ Icc a b, Symmetric (L t))
    (hB : ∀ t ∈ Icc a b, ‖L t‖ ≤ N)
    (hA : ∀ t ∈ Icc a b, ∀ x, ‖velocity J (κ t) (L t) x‖ ≤ N * ‖x‖)
    (hd : Decreasing L a b (1 / (2 * Q ^ 3)))
    (hY : Solves J κ L Y a b) (hne : Y b ≠ 0) (hnull : bracket J (Y b) (Y b) = 0)
    (hterm : ∀ x, bracket J (Y b) x = 0 → 0 ≤ energy (L b) x)
    (hF : IntervalIntegrable F volume a b) (z : ℂ)
    (hX : Forced J κ L X F a b)
    (hinit : X a = correction J (Y a) (target J Y F b z a)) :
    (∀ t ∈ Icc a b, bracket J (Y t) (X t) = target J Y F b z t) ∧
    ∀ t ∈ Icc a b, ‖X t‖ ≤ 27 * N ^ 3 * Q ^ 6 *
      (‖z‖ / ‖Y b‖ + ∫ u in a..b, ‖F u‖) := by
  rcases hab.eq_or_lt with heq | hab
  · subst b
    have hP : 1 ≤ 27 * N ^ 3 * Q ^ 6 :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hN))
        (one_le_pow₀ (by linarith))
    constructor
    · intro t ht
      have ht' : t = a := le_antisymm ht.2 ht.1
      rw [ht', hinit, bracket_correction J hne]
    · intro t ht
      have ht' : t = a := le_antisymm ht.2 ht.1
      rw [ht', hinit, norm_correction, target, intervalIntegral.integral_same,
        sub_zero, intervalIntegral.integral_same, add_zero]
      exact le_mul_of_one_le_left (by positivity) hP
  have hN0 := zero_le_one.trans hN
  have hQ0 : 0 < Q := by linarith
  have hc : 0 < 1 / (2 * Q ^ 3) := by positivity
  have ha := left_mem_Icc.mpr hab.le
  have hb := right_mem_Icc.mpr hab.le
  have hny := solution_ne_zero J hN0 hA hY hne
  have hyc : ContinuousOn Y (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    exact fun t ht => (hY t ht).continuousWithinAt
  have hyf := bracket_integrable J hyc hF
  have hid (t : ℝ) (ht : t ∈ Icc a b) :
      bracket J (Y t) (X t) = target J Y F b z t := by
    rw [forced_bracket J hab hN0 hL hA hX hY hyf t ht, hinit, bracket_correction J (hny a ha)]
    unfold target
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hyf.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ht)))
      (hyf.mono_set (uIcc_subset_uIcc_right (Icc_subset_uIcc ht)))]
    abel
  refine ⟨hid, ?_⟩
  have hya := (bracket_constant J hL hY hY b hb).symm.trans hnull
  have hprop := (hyperplane_estimate J hab hc.le hN0 hLip hL hd hA
    (fun t ht x => energy_upper (hB t ht) x) hY hY hterm hya).2
  have hp1 : 1 ≤ N * Q ^ 3 :=
    one_le_mul_of_one_le_of_one_le hN (one_le_pow₀ (by linarith))
  have hp := target_bound J (zero_le_one.trans hp1) hyc hny
    (fun t ht u hu htu => polynomial_bound hQ hN (norm_nonneg _) (norm_nonneg _)
      (hprop t ht u hu htu)) hF z
  have hi : 0 ≤ ∫ u in a..b, ‖F u‖ :=
    intervalIntegral.integral_nonneg hab.le fun _ _ => norm_nonneg _
  have hz : 0 ≤ ‖z‖ / ‖Y b‖ := by positivity
  have hd0 := add_nonneg hz hi
  intro t ht
  apply forced_polynomial hQ hN hd0
  apply forced_bound J hab.le hc hN0 hLip hL hB hA hd hX hF _ _ _ t ht
  · rw [hinit, norm_correction]
    exact hp a ha
  · exact (le_add_of_nonneg_left hz).trans (le_mul_of_one_le_left hd0 hp1)
  · intro u hu
    have htr := transport_hyperplane J hc.le hN0 hLip hκ hL hd hA hY hne hnull hterm u hu
    apply energy_lower J (hB u hu) htr.1 htr.2.2
    rw [hid u hu]
    exact hp u hu

/-- Lemma 4.2, terminal nonnegativity on the whole Hilbert space.
In this case the zero initial value works for every source. -/
theorem full_space_estimate [CompleteSpace H] {N Q : ℝ} {K : ℝ≥0}
    (hab : a ≤ b) (hQ : 2 ≤ Q) (hN : 1 ≤ N)
    (hLip : LipschitzOnWith K L (Icc a b)) (hκ : ContinuousOn κ (Icc a b))
    (hL : ∀ t ∈ Icc a b, Symmetric (L t))
    (hB : ∀ t ∈ Icc a b, ‖L t‖ ≤ N)
    (hA : ∀ t ∈ Icc a b, ∀ x, ‖velocity J (κ t) (L t) x‖ ≤ N * ‖x‖)
    (hd : Decreasing L a b (1 / (2 * Q ^ 3)))
    (hterm : ∀ x, 0 ≤ energy (L b) x)
    (hF : IntervalIntegrable F volume a b)
    (hX : Forced J κ L X F a b) (hinit : X a = 0) :
    ∀ t ∈ Icc a b, ‖X t‖ ≤ 27 * N ^ 3 * Q ^ 6 * ∫ u in a..b, ‖F u‖ := by
  rcases hab.eq_or_lt with heq | hab
  · subst b
    intro t ht
    have ht' : t = a := le_antisymm ht.2 ht.1
    simp [ht', hinit]
  have hN0 := zero_le_one.trans hN
  have hQ0 : 0 < Q := by linarith
  have hc : 0 < 1 / (2 * Q ^ 3) := by positivity
  have h0 : Solves J κ L (fun _ => 0) a b := by
    intro t _
    simpa [velocity] using hasDerivWithinAt_const t (Icc a b) (0 : H)
  have hi : 0 ≤ ∫ u in a..b, ‖F u‖ :=
    intervalIntegral.integral_nonneg hab.le fun _ _ => norm_nonneg _
  have hp := le_mul_of_one_le_left hi
    (show 1 ≤ N * Q ^ 3 from one_le_mul_of_one_le_of_one_le hN (one_le_pow₀ (by linarith)))
  intro t ht
  apply forced_polynomial hQ hN hi
  apply forced_bound J hab.le hc hN0 hLip hL hB hA hd hX hF _ hp _ t ht
  · rw [hinit, norm_zero]
    exact hi.trans hp
  · intro u hu
    apply le_trans (b := 0) (by have hh := hi.trans hp; exact neg_nonpos.mpr (by positivity))
    have hsub : Icc u b ⊆ Icc a b := Icc_subset_Icc_left hu.1
    apply hyperplane_earlier J hc.le hN0 hLip hL hd hA h0
      (fun x _ => hterm x) u hu _ _ (by simp [bracket])
    intro x
    obtain ⟨Z, hZ, he, _⟩ := solution_exists_unique J hN0 (hκ.mono hsub)
      (hLip.continuousOn.mono hsub) (fun v hv => hA v (hsub hv))
      (left_mem_Icc.mpr hu.2) x
    exact ⟨Z, hZ, he⟩


/-- Definition 4.3 in the nontrivial hyperplane case. The initial rule is
imposed on the full interval, while the orthogonality and polynomial estimate
apply up to the selected time s, which may precede b. -/
theorem selected_solution [CompleteSpace H] {N Q s : ℝ} {K : ℝ≥0}
    (has : a < s) (hsb : s ≤ b) (hQ : 2 ≤ Q) (hN : 1 ≤ N)
    (hLip : LipschitzOnWith K L (Icc a b)) (hκ : ContinuousOn κ (Icc a b))
    (hL : ∀ t ∈ Icc a s, Symmetric (L t))
    (hB : ∀ t ∈ Icc a s, ‖L t‖ ≤ N)
    (hA : ∀ t ∈ Icc a s, ∀ x, ‖velocity J (κ t) (L t) x‖ ≤ N * ‖x‖)
    (hd : Decreasing L a s (1 / (2 * Q ^ 3)))
    (hY : Solves J κ L Y a s) (hne : Y s ≠ 0) (hnull : bracket J (Y s) (Y s) = 0)
    (hterm : ∀ x, bracket J (Y s) x = 0 → 0 ≤ energy (L s) x)
    (hF : IntervalIntegrable F volume a b) :
    ∃ X, Forced J κ L X F a b ∧ X a = correction J (Y a) (target J Y F s 0 a) ∧
      bracket J (Y s) (X s) = 0 ∧
      ∀ t ∈ Icc a s, ‖X t‖ ≤ 27 * N ^ 3 * Q ^ 6 * ∫ u in a..s, ‖F u‖ := by
  have hab := has.le.trans hsb
  obtain ⟨X, hX, hx⟩ := forced_exists J hab hκ hLip.continuousOn hF
    (correction J (Y a) (target J Y F s 0 a))
  have hs : Icc a s ⊆ Icc a b := Icc_subset_Icc_right hsb
  have hu : uIcc a s ⊆ uIcc a b := uIcc_subset_uIcc_left (Icc_subset_uIcc ⟨has.le, hsb⟩)
  have hf : Forced J κ L X F a s :=
    ⟨hX.1.mono hu, ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hsb) hX.2⟩
  obtain ⟨hb, hbound⟩ := selected_estimate J has.le hQ hN (hLip.mono hs) (hκ.mono hs)
    hL hB hA hd hY hne hnull hterm (hF.mono_set hu) 0 hf hx
  refine ⟨X, hX, hx, ?_, ?_⟩
  · simpa [target] using hb s (right_mem_Icc.mpr has.le)
  · simpa using hbound


/-- Lemma 4.2(a) with the time exponent made explicit, including singleton
intervals. When terminal nonnegativity holds everywhere one may take Y = 0. -/
theorem homogeneous_bound {N Q : ℝ} {K : ℝ≥0}
    (hab : a ≤ b) (hQ : 2 ≤ Q) (hN : 1 ≤ N)
    (hLip : LipschitzOnWith K L (Icc a b)) (hL : ∀ t ∈ Icc a b, Symmetric (L t))
    (hB : ∀ t ∈ Icc a b, ‖L t‖ ≤ N)
    (hA : ∀ t ∈ Icc a b, ∀ x, ‖velocity J (κ t) (L t) x‖ ≤ N * ‖x‖)
    (hd : Decreasing L a b (1 / (2 * Q ^ 3)))
    (hX : Solves J κ L X a b) (hY : Solves J κ L Y a b)
    (hterm : ∀ x, bracket J (Y b) x = 0 → 0 ≤ energy (L b) x)
    (horth : bracket J (Y a) (X a) = 0) :
    (∀ t ∈ Icc a b, 0 ≤ energy (L t) (X t)) ∧
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ‖X t‖ ≤ N * Q ^ 3 * ‖X s‖ := by
  rcases hab.eq_or_lt with heq | hab
  · subst b
    constructor
    · intro t ht
      rw [le_antisymm ht.2 ht.1]
      exact hterm _ horth
    · intro s hs t ht _
      rw [le_antisymm ht.2 ht.1, le_antisymm hs.2 hs.1]
      exact le_mul_of_one_le_left (norm_nonneg _)
        (one_le_mul_of_one_le_of_one_le hN (one_le_pow₀ (by linarith)))
  have hq : 0 < Q := by linarith
  obtain ⟨hpos, hest⟩ := hyperplane_estimate J hab (by positivity : 0 ≤ 1 / (2 * Q ^ 3))
    (zero_le_one.trans hN) hLip hL hd hA (fun t ht x => energy_upper (hB t ht) x)
    hX hY hterm horth
  exact ⟨hpos, fun s hs t ht hst => polynomial_bound hQ hN (norm_nonneg _)
    (norm_nonneg _) (hest s hs t ht hst)⟩

end Gsqg.Indefinite

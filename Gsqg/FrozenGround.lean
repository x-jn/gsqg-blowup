module

public import Gsqg.FrozenParam

@[expose] public section

/-!
# The positive bottom mode of the frozen operator

Lemma (fr:D)(iii). The minimizer may be replaced by its modulus:
on the complement of the low mode the spectral gap is strict, so the
modulus is again an eigenvector. Positivity, normalization and quantitative
overlap are obtained from the equation and the residual estimate.
-/

noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped InnerProductSpace ComplexConjugate Topology
open Gsqg.Weighted Gsqg.WeightedBlock Gsqg.Coercivity

namespace Gsqg.FrozenGround

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {L : E →L[ℂ] E} {u : E} {g t : ℝ}

/-- A vector attaining the low-mode Rayleigh value is proportional to
the eigenvector. No compactness of the ambient operator is needed. -/
theorem minimizing_vector (hg : Gap L (innerSL ℂ u) g) (hs : L.toLinearMap.IsSymmetric)
    (ht : t < g) {x : E} (he : L x = (t:ℂ) • x) (hx : ⟪u,x⟫_ℂ = 1)
    {v : E} (hv : form L v ≤ t * ‖v‖ ^ 2) : v = ⟪u,v⟫_ℂ • x := by
  let a := ⟪u,v⟫_ℂ
  let z := v - a • x
  have hp : ⟪u,z⟫_ℂ = 0 := by simp [z, a, inner_sub_right, inner_smul_right, hx]
  have hz : L z - (t:ℂ) • z = L v - (t:ℂ) • v := by
    rw [show z = v - a • x from rfl, map_sub, map_smul, he, smul_sub, smul_comm a]
    abel
  have hor : ⟪x, L v - (t:ℂ) • v⟫_ℂ = 0 := by
    rw [inner_sub_right, ← hs.apply_clm, he, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, sub_self]
  have hid (y : E) : form L y - t * ‖y‖ ^ 2 = (⟪y, L y - (t:ℂ) • y⟫_ℂ).re := by
    rw [form, inner_sub_right, inner_smul_right, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_eq_complex_re]
  have hq : form L z - t * ‖z‖ ^ 2 = form L v - t * ‖v‖ ^ 2 := by
    rw [hid, hid, hz, show z = v - a • x from rfl, inner_sub_left, inner_smul_left, hor,
      mul_zero, sub_zero]
  by_contra hn
  have hpos := mul_pos (sub_pos.mpr ht)
    (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (show z ≠ 0 from sub_ne_zero.mpr hn)))
  have hgap := hg z hp
  linarith

theorem inf_mem [CompleteSpace E] (hu : ‖u‖ = 1) (hs : IsSelfAdjoint L) :
    ((sInf (spectrum ℝ L) : ℝ) : ℂ) ∈ spectrum ℂ L := by
  have : Nontrivial E := ⟨u, 0, fun he => by simp [he] at hu⟩
  have hn : (spectrum ℝ L).Nonempty := ContinuousFunctionalCalculus.spectrum_nonempty L hs
  exact spectrum.algebraMap_mem ℂ ((spectrum.isCompact ℝ _).sInf_mem hn)

end Abstract

variable (F : Front) (r : Regime) {d c C δ : ℝ}

theorem bottom_mem : (m F (physical r) : ℂ) ∈ spectrum ℂ (D F (physical r)) :=
  inf_mem (unit F) (D_sa F (physical r))

theorem modulus_norm (f : H F) : ‖modulus F f‖ = ‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_integral, norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [modulus_ae F f] with x hx
  simp [hx]

theorem plus_nonnegative (x : ℝ) (_ : x ∈ plus F) (y : ℝ) (_ : y ∈ plus F) :
    0 ≤ ((kernel F (physical r).G 1).M (x,y)).re := by
  change 0 ≤ FrozenKernel.G r.α r.κ (x-y) + 1 * FrozenKernel.G r.α r.κ (x+y)
  rw [one_mul]
  exact add_nonneg (FrozenKernel.G_pos r.h1 r.hk _).le (FrozenKernel.G_pos r.h1 r.hk _).le

theorem nonnegative_eigen (hb : Bounds F (physical r) d c C δ)
    (hm : m F (physical r) < 3*d*(1+r.B)) :
    ∃ v : H F, ‖v‖ = 1 ∧ Nonnegative F v ∧
      D F (physical r) v = (m F (physical r) : ℂ) • v := by
  have hg := D_gap F (physical r) hb
  have hs := D_symm F (physical r)
  obtain ⟨x,hx,he⟩ := hg.eigen hs hm (bottom_mem F r)
  change ⟪profile F, x⟫_ℂ = 1 at hx
  have hn : x ≠ 0 := by
    intro h
    rw [h, inner_zero_right] at hx
    exact zero_ne_one hx
  let y := ((‖x‖⁻¹ : ℝ) : ℂ) • x
  have hy : ‖y‖ = 1 := by
    rw [show y = ((‖x‖⁻¹ : ℝ) : ℂ) • x from rfl, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  have hye : D F (physical r) y = (m F (physical r):ℂ) • y := by
    dsimp only [y]
    rw [map_smul, he, smul_comm]
  have hv : form (D F (physical r)) (modulus F y) ≤
      m F (physical r) * ‖modulus F y‖ ^ 2 := by
    rw [modulus_norm, ← form_eigen hye]
    exact dirichlet_modulus F _ _ (kernel_symmetric F _ _) (plus_nonnegative F r) y
  have hz := minimizing_vector hg hs hm he hx hv
  refine ⟨modulus F y, by rw [modulus_norm, hy], ?_, ?_⟩
  · filter_upwards [modulus_ae F y] with z h
    simp [h]
  · rw [hz, map_smul, he, smul_comm]

theorem profile_overlap (v : H F) (hv : Nonnegative F v) :
    (⟪profile F,v⟫_ℂ).re = ‖⟪profile F,v⟫_ℂ‖ := by
  have he : ⟪profile F,v⟫_ℂ = ∫ x, ((mulProfile F v x).re : ℂ) ∂μ F := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv, profile_ae F] with x h hp
    rw [hp, RCLike.inner_apply, Complex.conj_ofReal, mul_comm, ← mulProfile]
    apply Complex.ext <;> simp [mulProfile, h.2]
  have hp : 0 ≤ ∫ x, (mulProfile F v x).re ∂μ F := by
    apply integral_nonneg_of_ae
    filter_upwards [hv, ae_pos F] with x h hp
    simpa [mulProfile] using mul_nonneg hp.2.le h.1
  rw [he, integral_complex_ofReal, Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg hp]

theorem overlap_error (hb : Bounds F (physical r) d c C δ)
    (hm : m F (physical r) < 2*d*(1+r.B))
    (v : H F) (hn : ‖v‖ = 1) (hv : Nonnegative F v)
    (he : D F (physical r) v = (m F (physical r):ℂ) • v) :
    |(⟪profile F,v⟫_ℂ).re - 1| ≤ 2*δ/d := by
  have hδ := F.small.1.trans_le hb.thin
  have hd := hb.hd
  have hB : 0 < 1+r.B := by linarith [r.hB]
  have hu : ‖⟪profile F,v⟫_ℂ‖ ≤ 1 := by
    simpa [unit, hn] using norm_inner_le_norm (𝕜 := ℂ) (profile F) v
  have hr : ‖cut (profile F) (D F (physical r) (profile F))‖ ≤ 2 * δ * (1+r.B) :=
    (difference_gap F (U F (physical r)) _ r.hB hd.le hδ.le hb.small
      (U_lower F (physical r) hb) (U_oscillation F (physical r) hb)
      (by
        intro x hx y hy
        simp only [kernel, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact hb.oscillation x hx y hy)).2
  have ht := (D_gap F (physical r) hb).transverse (unit F) (x := v)
    (z := 0) (t := m F (physical r)) (by simp [he])
  have hcut : ‖cut (profile F) v‖ ≤ 2*δ/d := by
    rw [le_div_iff₀ hd]
    apply (mul_le_mul_iff_left₀ hB).mp
    have hg : d * (1+r.B) ≤ 3*d*(1+r.B) - m F (physical r) := by linarith
    have hb1 := (mul_le_mul_of_nonneg_right hg (norm_nonneg (cut (profile F) v))).trans ht
    have hb2 := (mul_le_of_le_one_left (norm_nonneg _) hu).trans hr
    linarith only [hb1.trans hb2]
  have ht' := norm_add_le (⟪profile F,v⟫_ℂ • profile F) (cut (profile F) v)
  rw [cut_apply, add_sub_cancel, norm_smul, unit, mul_one, hn] at ht'
  rw [profile_overlap F v hv, abs_of_nonpos (sub_nonpos.mpr hu)]
  rw [cut_apply] at hcut
  linarith

theorem ground (hb : Bounds F (physical r) d c C δ)
    (hm : m F (physical r) < 2*d*(1+r.B)) (hs : 8*δ ≤ d) :
    ∃ v : H F, ‖v‖ = 1 ∧ Nonnegative F v ∧ 1/2 ≤ (⟪profile F, v⟫_ℂ).re ∧
      D F (physical r) v = (m F (physical r) : ℂ) • v := by
  have hm' : m F (physical r) < 3*d*(1+r.B) :=
    hm.trans (mul_lt_mul_of_pos_right (by linarith [hb.hd]) (by linarith [r.hB]))
  obtain ⟨v, hn, hv, he⟩ := nonnegative_eigen F r hb hm'
  refine ⟨v, hn, hv, ?_, he⟩
  have h := overlap_error F r hb hm v hn hv he
  have he' : 2*δ/d ≤ 1/2 := (div_le_iff₀ hb.hd).mpr (by linarith [hb.hd])
  linarith [(abs_le.mp (h.trans he')).1]

theorem overlap_real (v : H F) (hv : Nonnegative F v) :
    ⟪profile F, v⟫_ℂ = (‖⟪profile F, v⟫_ℂ‖ : ℂ) := by
  have he : ⟪profile F, v⟫_ℂ = ∫ x, ((mulProfile F v x).re : ℂ) ∂μ F := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv, profile_ae F] with x h hp
    rw [hp, RCLike.inner_apply, Complex.conj_ofReal, mul_comm, ← mulProfile]
    apply Complex.ext <;> simp [mulProfile, h.2]
  rw [← profile_overlap F v hv, he, integral_complex_ofReal, Complex.ofReal_re]

/-- Fixing the positive sign removes the phase ambiguity of a unit mode. -/
theorem nonnegative_unique (hb : Bounds F (physical r) d c C δ)
    (hm : m F (physical r) < 3*d*(1+r.B))
    (v w : H F) (hn : ‖v‖ = 1) (hn' : ‖w‖ = 1)
    (hv : Nonnegative F v) (hw : Nonnegative F w)
    (he : D F (physical r) v = (m F (physical r):ℂ) • v)
    (he' : D F (physical r) w = (m F (physical r):ℂ) • w) : v = w := by
  have hg := D_gap F (physical r) hb
  obtain ⟨x, hx, hxe⟩ := hg.eigen (D_symm F (physical r)) hm (bottom_mem F r)
  have hne : x ≠ 0 := by
    intro h
    rw [h, map_zero] at hx
    exact zero_ne_one hx
  have h₁ : v = ⟪profile F, v⟫_ℂ • x := hg.simple hm hxe hx v he
  have h₂ : w = ⟪profile F, w⟫_ℂ • x := hg.simple hm hxe hx w he'
  have h₃ : ‖⟪profile F,v⟫_ℂ‖ = ‖⟪profile F,w⟫_ℂ‖ := by
    apply mul_right_cancel₀ (norm_ne_zero_iff.mpr hne)
    rw [← norm_smul, ← norm_smul, ← h₁, ← h₂, hn, hn']
  exact h₁.trans (by rw [overlap_real F v hv, h₃, ← overlap_real F w hw, ← h₂])

/-- The same quantitative gap holds on the orthogonal complement of
the true eigenvector, with no loss in the constant. -/
theorem ground_gap (hb : Bounds F (physical r) d c C δ)
    (hm : m F (physical r) < 3*d*(1+r.B))
    (v : H F) (hn : ‖v‖ = 1) (he : D F (physical r) v = (m F (physical r):ℂ) • v) :
    Gap (D F (physical r)) (innerSL ℂ v) (3*d*(1+r.B)) := by
  have hg := D_gap F (physical r) hb
  have hs := D_symm F (physical r)
  obtain ⟨x, hx, hxe⟩ := hg.eigen hs hm (bottom_mem F r)
  have hn' : v ≠ 0 := by intro h; simp [h] at hn
  have ha : ⟪profile F,v⟫_ℂ ≠ 0 := hg.coeff_ne hm he hn'
  have h₁ : v = ⟪profile F, v⟫_ℂ • x := hg.simple hm hxe hx v he
  intro z hz
  apply hg.orthogonal hs hm hxe hx
  change ⟪v,z⟫_ℂ = 0 at hz
  rw [h₁, inner_smul_left] at hz
  apply (mul_eq_zero.mp hz).resolve_left
  rw [inner_conj_symm]
  exact fun h => ha (inner_eq_zero_symm.mp h)

/-- Continuity up to the endpoints follows from domination on the
closed square; the values of the kernel outside the square are immaterial. -/
theorem row_continuous (A : BoundedKernel F) (hc : Continuous A.M) (v : H F) :
    ContinuousOn (row F A v) (plus F) := by
  refine continuousOn_of_dominated (F := fun x y => A.M (x,y) * mulProfile F v y)
    (bound := fun y => A.C * ‖mulProfile F v y‖) ?_ ?_ ((weighted_L1 F v).norm.const_mul _) ?_
  · exact fun x hx => (row_integrable F A v hx).aestronglyMeasurable
  · intro x hx
    filter_upwards [ae_plus F] with y hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (A.bound _ hx _ hy) (norm_nonneg _)
  · filter_upwards with y
    exact ((hc.comp (continuous_id.prodMk continuous_const)).mul continuous_const).continuousOn

/-- On a compact neighborhood of a given point the signed kernel is
bounded on its product with E₊. Thus row continuity is local on the line
even for the renormalized zero-frequency kernel. -/
theorem integral_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (G : Kernel) (s : ℝ) (u : ℝ → E) (hu : Integrable u (μ F)) :
    Continuous (fun x => ∫ y, M G s x y • u y ∂μ F) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hK : IsCompact (Icc (x-1) (x+1) ×ˢ plus F) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (M_cont G s).continuousOn
  refine continuousAt_of_dominated (F := fun t y => M G s t y • u y)
    (bound := fun y => C * ‖u y‖) ?_ ?_ (hu.norm.const_mul _) ?_
  · filter_upwards with t
    exact (M_right G s t).aestronglyMeasurable.smul hu.aestronglyMeasurable
  · filter_upwards [Icc_mem_nhds (by linarith : x-1 < x) (by linarith : x < x+1)] with t ht
    filter_upwards [ae_plus F] with y hy
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hC (t,y) ⟨ht,hy⟩) (norm_nonneg _)
  · filter_upwards with y
    exact (((M_cont G s).comp
      (continuous_id.prodMk continuous_const)).smul continuous_const).continuousAt

theorem row_continuous_global (G : Kernel) (s : ℝ) (v : H F) :
    Continuous (row F (kernel F G s) v) := by
  have h := integral_continuous F G s _ (weighted_L1 F v)
  simp_rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul] at h
  exact h

theorem U_continuous_global (P : Data) : Continuous (U F P).value :=
  (continuous_const.mul continuous_id).add
    (integral_continuous F P.G₀ (-1) _ (phi_sq_integrable F))

theorem U_continuous (P : Data) : ContinuousOn (U F P).value (plus F) :=
  (U_continuous_global F P).continuousOn

end Gsqg.FrozenGround

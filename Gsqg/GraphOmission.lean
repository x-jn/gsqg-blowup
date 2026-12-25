module

public import Gsqg.GraphEnergy

@[expose] public section

/-!
# The low-frequency obstruction in Lemma 4.7

For the datum (j+i)/√2 the change in modulus on both faces is
entirely due to the opposite face. The source is zero. We recover the
classical derivative directly from the integral equation, so the
prescribed time need not avoid an exceptional set.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate RealInnerProductSpace
open Gsqg.Weighted Gsqg.VerticalJet Gsqg.GraphFront
open Gsqg.Compactness (rep rep_of_mem)
open Gsqg.Graph (testValue test_norm crossFace)

namespace Gsqg.GraphOmission

variable (F : Front)

/-- The value at zero plays no role since the faces are separated. -/
def initial (z : ℝ) : ℂ := if 0 < z then testValue else -conj testValue

theorem initial_deriv {z : ℝ} (hz : z ∈ both F) :
    HasDerivAt initial 0 z := by
  rcases hz with hz|hz
  · have h := (left_pos F).trans_le hz.1
    refine (hasDerivAt_const z testValue).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with x hx using ite_eq_left hx
  · have h : z < 0 := neg_pos.mp ((left_pos F).trans_le hz.1)
    refine (hasDerivAt_const z (-conj testValue)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with x hx using ite_eq_right (not_lt.mpr (le_of_lt hx))

def values : C(both F,ℂ) :=
  ⟨fun z => initial z, continuousOn_iff_continuous_domRestrict.mp
    (fun _ hz => (initial_deriv F hz).continuousAt.continuousWithinAt)⟩

def datum : Jet (both F) 1 :=
  VerticalJet.mk (both F) 1 ![values F,0] (by
    intro i y hy
    fin_cases i
    change HasDerivWithinAt (rep (values F)) (rep (0 : C(both F,ℂ)) y) (both F) y
    rw [rep_zero, Pi.zero_apply]
    exact (initial_deriv F hy).hasDerivWithinAt.congr_of_mem
      (fun _ h => rep_of_mem (values F) h) hy)

theorem datum_value {z : ℝ} (hz : z ∈ both F) :
    GraphEnergy.toFun F 1 (datum F) z = initial z := rep_of_mem (values F) hz

def point : both F := ⟨1, Or.inl (WeightedBlock.one_mem F)⟩

theorem datum_at_point : coord (both F) 1 0 (datum F) (point F) = testValue :=
  ite_eq_left one_pos

theorem datum_size : ‖coord (both F) 1 0 (datum F)‖ = 1 := by
  refine le_antisymm ((ContinuousMap.norm_le _ zero_le_one).mpr ?_) ?_
  · intro z
    change ‖initial z‖ ≤ 1
    unfold initial
    split <;> simp [test_norm]
  · have h := (coord (both F) 1 0 (datum F)).norm_coe_le_norm (point F)
    rwa [datum_at_point, test_norm] at h

theorem datum_norm : ‖datum F‖ = 1 := by
  rw [norm_eq_sum, Fin.sum_univ_two, datum_size]
  change 1 + ‖(0 : C(both F,ℂ))‖ = 1
  simp

open WeightedBlock (Regime physical)
open GraphEnergy (embed)

def same (r : Regime) (y : ℝ) : ℝ :=
  ∫ z, F.φ z ^ 2 * FrozenKernel.G r.α r.κ (y-z) ∂μ F

def opposite (α k y : ℝ) : ℝ :=
  crossFace F.ε y F.φ (FrozenKernel.G α k)

/-- Split the actual convolution, retaining the negative sign of p on
the negative face. -/
theorem split (r : Regime) (y : ℝ) :
    WeightedConjugacy.conv F (physical r).G
      (fun z => (p F z : ℂ) * embed F 1 (datum F) z) y =
    (same F r y : ℂ) * testValue + (opposite F r.α r.κ y : ℂ) * conj testValue := by
  let L (z : ℝ) := F.φ z ^ 2 * FrozenKernel.G r.α r.κ (y-z)
  let R (z : ℝ) := F.φ z ^ 2 * FrozenKernel.G r.α r.κ (y+z)
  have hg := FrozenKernel.G_continuous r.hα r.h1 r.hk.le
  have hl : Integrable (fun z => (L z : ℂ) * testValue) (μ F) :=
    ((Complex.continuous_ofReal.comp ((F.smooth.continuous.pow 2).mul
      (hg.comp (continuous_const.sub continuous_id)))).mul continuous_const).integrableOn_Icc
  have hr : Integrable (fun z => (R z : ℂ) * conj testValue) (μ F) :=
    ((Complex.continuous_ofReal.comp ((F.smooth.continuous.pow 2).mul
      (hg.comp (continuous_const.add continuous_id)))).mul continuous_const).integrableOn_Icc
  rw [WeightedConjugacy.conv_split F _ _ (source_mem F _) y]
  change _ = ((∫ z, L z ∂μ F : ℝ) : ℂ) * testValue + ((∫ z, R z ∂μ F : ℝ) : ℂ) * conj testValue
  rw [← integral_complex_ofReal, ← integral_complex_ofReal,
    ← integral_mul_const, ← integral_mul_const, ← integral_add hl hr]
  obtain ⟨h₁,h₂⟩ := (ae_split F).mp (GraphEnergy.embed_ae F 1 (datum F))
  apply integral_congr_ae
  filter_upwards [h₁,h₂,ae_plus F,ae_pos F,WeightedConjugacy.p_ae F] with z h₁ h₂ hz hp he
  have hn : -z ∈ both F := Or.inr (by simpa using hz)
  rw [h₁,h₂, datum_value F (Or.inl hz), datum_value F hn,
    p_odd, Complex.ofReal_neg, he]
  simp only [initial, ite_eq_left hp.1, ite_eq_right (not_lt.mpr (neg_nonpos.mpr hp.1.le)), L, R,
    Complex.ofReal_mul]
  change (FrozenKernel.G r.α r.κ (y-z) : ℂ) * _ +
    (FrozenKernel.G r.α r.κ (y+z) : ℂ) * _ = _
  ring

/-- The same-face coefficient, including the drift, is real. -/
def diagonal (r : Regime) (y : ℝ) : ℝ :=
  same F r y - ((∫ v, FrozenKernel.G r.α 0 v * p F (y-v)) + r.B * y)

def posPoint (y : plus F) : both F := ⟨y,Or.inl y.property⟩

theorem initial_pos (y : plus F) :
    coord (both F) 1 0 (datum F) (posPoint F y) = testValue :=
  ite_eq_left ((left_pos F).trans_le y.property.1)

theorem generator_datum (r : Regime) (y : plus F) :
    coord (both F) 1 0 (graphOperator F r.hα r.h1 1 r.κ r.B (datum F)) (posPoint F y) =
    Complex.I * (r.κ : ℂ) * ((diagonal F r y : ℂ) * testValue +
      (opposite F r.α r.κ y : ℂ) * conj testValue) := by
  have hc := GraphEnergy.convolution_eq F 1 r (datum F) (posPoint F y).property
  unfold GraphEnergy.toFun at hc
  rw [graphOperator_zero, initial_pos, hc, split, diagonal, Complex.ofReal_sub]
  simp only [posPoint]
  ring

theorem initial_norm (z : both F) : ‖coord (both F) 1 0 (datum F) z‖ = 1 := by
  change ‖initial z‖ = 1
  unfold initial
  split <;> simp [test_norm]

theorem opposite_neg (r : Regime) (z : ℝ) :
    opposite F r.α r.κ (-z) = same F r z := by
  unfold opposite crossFace same
  apply integral_congr_ae
  filter_upwards with t
  rw [show -z + t = -(z-t) by ring, FrozenKernel.G_even]

theorem generator_inner (r : Regime) (z : both F) :
    ⟪coord (both F) 1 0 (datum F) z,
      coord (both F) 1 0 (graphOperator F r.hα r.h1 1 r.κ r.B (datum F)) z⟫ =
      r.κ * opposite F r.α r.κ |(z:ℝ)| := by
  rcases z.property with hz|hz
  · let y : plus F := ⟨z,hz⟩
    rw [abs_of_pos ((left_pos F).trans_le hz.1)]
    change ⟪coord (both F) 1 0 (datum F) (posPoint F y),
      coord (both F) 1 0 (graphOperator F r.hα r.h1 1 r.κ r.B (datum F)) (posPoint F y)⟫ =
      r.κ * opposite F r.α r.κ y
    rw [generator_datum, initial_pos]
    simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_im, Graph.testValue]
    linear_combination 2 * r.κ * opposite F r.α r.κ y * Graph.test_sq
  · have hn : (z:ℝ) < 0 := neg_pos.mp ((left_pos F).trans_le hz.1)
    have h0 : coord (both F) 1 0 (datum F) z = -conj testValue :=
      ite_eq_right (not_lt.mpr hn.le)
    have hc := GraphEnergy.convolution_eq F 1 r (datum F) z.property
    unfold GraphEnergy.toFun at hc
    rw [abs_of_neg hn, opposite_neg F r, graphOperator_zero, hc, split, h0]
    simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im,
      Complex.neg_re, Complex.neg_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_im, Graph.testValue]
    linear_combination 2 * r.κ * same F r z * Graph.test_sq

section Evolution
variable {F} {α a b s : ℝ} {hα : 0 < α} {h1 : α < 1}
  {κ B : ℝ → ℝ} {f : ℝ → Jet (both F) 1}
  (hk : ∀ t ∈ Icc a b, 0 < κ t) (hc : ContinuousOn κ (Icc a b))
  (hB : ∀ t ∈ Icc a b, 0 ≤ B t) (hBc : ContinuousOn B (Icc a b))
  (hs : s ∈ Icc a b)
  (hf : Solution F 1 hα h1 κ B (fun _ => 0) a b s (datum F) f)

include hk hc hBc hs hf in
/-- Recover the derivative at the prescribed time from the integral
equation. At a time endpoint this is the one-sided derivative. -/
theorem initial_derivative :
    HasDerivWithinAt f (graphOperator F hα h1 1 (κ s) (B s) (datum F)) (Icc a b) s := by
  let A t := graphOperator F hα h1 1 (κ t) (B t)
  have ha : ContinuousOn A (Icc a b) :=
    GraphExistence.generator_continuousOn (both_local F)
      (prodCLM (both F) 1 (profile F 1)) (GraphExistence.flat_prod (profile_flat F 1)) hc
      (kernel_continuousOn hα h1 hk hc)
      ((prodCLM (both F) 1).continuous.comp_continuousOn
        ((field_continuous F 1 hα h1).comp_continuousOn hBc))
  have hu : GraphExistence.Solves A (fun _ => 0) a b s (datum F) f := by
    change GraphExistence.Solves A (fun t => (Complex.I * (κ t : ℂ)) •
      (0 : Jet (both F) 1)) a b s (datum F) f at hf
    simpa only [smul_zero] using hf
  have hi := (GraphExistence.solves_iff_mild ha (intervalIntegrable_const (c := 0)) hs).mp hu
  have h := ha.clm_apply hi.1
  have hInt := (h.mono (uIcc_subset_Icc hs hs)).intervalIntegrable (μ := volume)
  have : Fact (s ∈ Icc a b) := ⟨hs⟩
  let : SecondCountableTopologyEither ℝ (Jet (both F) 1) := ⟨Or.inl inferInstance⟩
  have hd : HasDerivWithinAt (fun t => datum F + ∫ u in s..t, A u (f u))
      (A s (f s)) (Icc a b) s :=
    (intervalIntegral.integral_hasDerivWithinAt_right hInt
      (h.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s) (h s hs)).const_add _
  rw [hu.2.1] at hd
  exact hd.congr_of_mem (fun t ht => by simpa using hi.2 t ht) hs

include hk hc hB hBc hs hf in
/-- Only the opposite face contributes to the derivative of the modulus,
including at the four spatial endpoints. -/
theorem modulus_derivative (z : both F) :
    HasDerivWithinAt (fun t => ‖coord (both F) 1 0 (f t) z‖)
      (κ s * opposite F α (κ s) |(z:ℝ)|) (Icc a b) s := by
  let r : Regime := ⟨α,κ s,B s,hα,h1,hk s hs,hB s hs⟩
  have h := ((coordCLM (both F) 1 0 z).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt
    s (initial_derivative hk hc hBc hs hf)
  change HasDerivWithinAt (fun t => coord (both F) 1 0 (f t) z)
    (coord (both F) 1 0 (graphOperator F r.hα r.h1 1 r.κ r.B (datum F)) z) (Icc a b) s at h
  have hd := h.norm_sq.sqrt (by simp [hf.2.1, initial_norm])
  simp only [hf.2.1, generator_inner, initial_norm, Real.sqrt_sq (norm_nonneg _),
    one_pow, Real.sqrt_one] at hd
  change HasDerivWithinAt _ (r.κ * opposite F r.α r.κ |(z:ℝ)|) _ _
  convert hd using 1
  ring

include hk hc hB hBc hf in
theorem interior_derivative (hint : s ∈ Ioo a b) (z : both F) :
    HasDerivAt (fun t => ‖coord (both F) 1 0 (f t) z‖)
      (κ s * opposite F α (κ s) |(z:ℝ)|) s :=
  (modulus_derivative hk hc hB hBc (Ioo_subset_Icc_self hint) hf z).hasDerivAt
    (Icc_mem_nhds hint.1 hint.2)

end Evolution

theorem opposite_diverges {α : ℝ} (ha : 0 < α) (h1 : α < 1) (y : plus F) :
    Tendsto (fun k => opposite F α k y) (𝓝[>] (0:ℝ)) atTop := by
  apply Graph.crossFace_diverges (G := FrozenKernel.G α) F.small.2 y.property F.smooth.continuous
    F.mass h1 (FrozenKernel.g_pos h1) (FrozenKernel.C_pos ha h1).le
  · exact fun _ hk => FrozenKernel.G_continuous ha h1 hk.le
  · exact fun _ hk => FrozenKernel.G_zero h1 hk
  · exact fun _ hk v => by
      simpa only [zero_sub,abs_neg] using FrozenKernel.G_holder ha h1 hk.le 0 v

/-- Comparison at the initial time, including a left endpoint. -/
theorem right_excess {a b s d : ℝ} (hs : s ∈ Ico a b)
    {u M : ℝ → ℝ} (hd : HasDerivWithinAt u d (Icc a b) s)
    (hM : ContinuousOn M (Icc a b)) (hlt : M s < d) :
    ∀ᶠ t in 𝓝[>] s, t ∈ Icc a b ∧ u s + (∫ v in s..t, M v) < u t := by
  have hs' := Ico_subset_Icc_self hs
  have : Fact (s ∈ Icc a b) := ⟨hs'⟩
  have hInt := (hM.mono (uIcc_subset_Icc hs' hs')).intervalIntegrable (μ := volume)
  have hi : HasDerivWithinAt (fun t => ∫ v in s..t, M v) (M s) (Icc a b) s :=
    intervalIntegral.integral_hasDerivWithinAt_right hInt
      (hM.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s) (hM s hs')
  have hset : Icc a b ∈ 𝓝[>] s := mem_of_superset (Ioo_mem_nhdsGT hs.2)
    (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left hs.1))
  have h := (hd.sub hi).mono_of_mem_nhdsWithin hset
  have ht := ((hasDerivWithinAt_iff_tendsto_slope' (show s ∉ Ioi s from lt_irrefl s)).mp
    h).eventually (Ioi_mem_nhds (sub_pos.mpr hlt))
  filter_upwards [ht,hset,self_mem_nhdsWithin] with t hp hmem (hgt : s < t)
  simp only [slope_def_field, Pi.sub_apply, intervalIntegral.integral_same, sub_zero] at hp
  exact ⟨hmem, by linarith [(div_pos_iff_of_pos_right (sub_pos.mpr hgt)).mp hp]⟩

section Counterexample
variable {F} {α a b s : ℝ} {ha : 0 < α} {h1 : α < 1}
  {κ B : ℝ → ℝ} {f : ℝ → Jet (both F) 1}
  (hk : ∀ t ∈ Icc a b, 0 < κ t) (hc : ContinuousOn κ (Icc a b))
  (hB : ∀ t ∈ Icc a b, 0 ≤ B t) (hBc : ContinuousOn B (Icc a b))
  (hs : s ∈ Ico a b)
  (hf : Solution F 1 ha h1 κ B (fun _ => 0) a b s (datum F) f)

include hk hc hB hBc hs hf in
theorem violation {C : ℝ} (hcross : C * (1+B s) < opposite F α (κ s) 1) :
    ∀ᶠ t in 𝓝[>] s, t ∈ Icc a b ∧
      ‖f s‖ + (∫ u in s..t, C * κ u * (1+B u) * ‖coord (both F) 1 0 (f u)‖) < ‖f t‖ := by
  let y : plus F := ⟨1,WeightedBlock.one_mem F⟩
  let M u := C * κ u * (1+B u) * ‖coord (both F) 1 0 (f u)‖
  have hs' := Ico_subset_Icc_self hs
  have hm : ContinuousOn M (Icc a b) :=
    ((continuousOn_const.mul hc).mul (continuousOn_const.add hBc)).mul
      ((coord (both F) 1 0).continuous.comp_continuousOn
        (GraphExistence.GraphSolution.continuousOn hf)).norm
  have hlt : M s < κ s * opposite F α (κ s) y := by
    unfold M
    rw [hf.2.1, datum_size]
    change _ < κ s * opposite F α (κ s) 1
    linarith [mul_lt_mul_of_pos_left hcross (hk s hs')]
  have hd := modulus_derivative hk hc hB hBc hs' hf (posPoint F y)
  rw [show |((posPoint F y):ℝ)| = (y:ℝ) from abs_of_pos one_pos] at hd
  have h := right_excess hs hd hm hlt
  filter_upwards [h] with t ht
  refine ⟨ht.1, ?_⟩
  have h' := ht.2
  rw [hf.2.1, initial_pos, test_norm] at h'
  rw [hf.2.1, datum_norm]
  exact lt_of_lt_of_le h' (norm_coordCLM_le (both F) 1 0 (posPoint F y) (f t))

end Counterexample

/-- Deleting the zeroth-order term from (4.16) fails for the actual
time-dependent equation. Given any proposed constant, every small enough
frequency admits a solution violating the bound on all short right intervals. -/
theorem omission {α a b s : ℝ} (ha : 0 < α) (h1 : α < 1)
    {l B : ℝ → ℝ} (hl : ∀ t ∈ Icc a b, 0 < l t) (hc : ContinuousOn l (Icc a b))
    (hB : ∀ t ∈ Icc a b, 0 ≤ B t) (hBc : ContinuousOn B (Icc a b))
    (hs : s ∈ Ico a b) (C : ℝ) :
    ∀ᶠ k : ℝ in 𝓝[>] 0, 0 < k ∧ ∃ f, Solution F 1 ha h1 (fun t => l t * k)
        B (fun _ => 0) a b s (datum F) f ∧
      ∀ᶠ t in 𝓝[>] s, t ∈ Icc a b ∧
        ‖f s‖ + (∫ u in s..t, C * (l u * k) * (1+B u) * ‖coord (both F) 1 0 (f u)‖) < ‖f t‖ := by
  have hs' := Ico_subset_Icc_self hs
  have hsmall : Tendsto (fun k : ℝ => l s * k) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have ht : Tendsto (fun k : ℝ => l s * k) (𝓝 0) (𝓝 (l s * 0)) :=
        (continuous_const.mul continuous_id).tendsto _
      rw [mul_zero] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with k hk using mul_pos (hl s hs') hk
  have hdiv := (opposite_diverges F ha h1 ⟨1,WeightedBlock.one_mem F⟩).comp hsmall
  filter_upwards [hdiv.eventually (eventually_gt_atTop (C * (1 + B s))), self_mem_nhdsWithin]
    with k hcross (hk : 0 < k)
  have hp : ∀ t ∈ Icc a b, 0 < l t * k := fun t ht => mul_pos (hl t ht) hk
  obtain ⟨f,hf,_,_⟩ := GraphFront.exists_unique F 1 ha h1 hp (hc.mul continuousOn_const) hBc
    (intervalIntegrable_const (c := 0)) hs' (datum F)
  exact ⟨hk,f,hf,violation hp (hc.mul continuousOn_const) hB hBc hs hf hcross⟩

/-- Uniform error in the initial growth rate, with explicit O(κ) constant. -/
theorem growth_error {α k : ℝ} (ha : 0 < α) (h1 : α < 1) (hk : 0 < k) (z : both F) :
    |k * opposite F α k |(z:ℝ)| - FrozenKernel.g α * k ^ α| ≤
      k * (FrozenKernel.C α * (3:ℝ) ^ (1-α)) := by
  let y : plus F := ⟨|(z:ℝ)|, by
    rcases z.property with hz|hz
    · rwa [abs_of_pos ((left_pos F).trans_le hz.1)]
    · rw [abs_of_neg (neg_pos.mp ((left_pos F).trans_le hz.1))]
      exact hz⟩
  change |k * opposite F α k y - FrozenKernel.g α * k ^ α| ≤ _
  have hg := FrozenKernel.G_continuous ha h1 hk.le
  have h := WeightedBlock.average_osc F
    (f := fun t => FrozenKernel.G α k (y+t)) (g := fun _ => FrozenKernel.G α k 0)
    (C := FrozenKernel.C α * (3:ℝ) ^ (1-α))
    (hg.comp (continuous_const.add continuous_id)) continuous_const (by
      intro t ht
      have hy := WeightedBlock.slab F y.property
      have ht' := WeightedBlock.slab F ht
      have hv : |(y:ℝ)+t| ≤ 3 := abs_le.mpr ⟨by linarith,by linarith⟩
      have hm := FrozenKernel.G_holder ha h1 hk.le (y+t) 0
      rw [sub_zero] at hm
      exact hm.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) hv (sub_nonneg.mpr h1.le))
          (FrozenKernel.C_pos ha h1).le))
  rw [WeightedBlock.average_const, FrozenKernel.G_zero h1 hk] at h
  have he : opposite F α k y = WeightedBlock.average F (fun t => FrozenKernel.G α k (y+t)) := by
    unfold opposite crossFace WeightedBlock.average
    exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)
  rw [← he] at h
  calc
    _ = k * |opposite F α k y - FrozenKernel.g α * k ^ (α-1)| := by
      rw [← abs_of_pos hk, ← abs_mul, abs_of_pos hk, mul_sub, Real.rpow_sub_one hk.ne']
      congr 2
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h hk.le

end Gsqg.GraphOmission

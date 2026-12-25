module

public import Gsqg.Coercivity
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

/-!
# Weighted classes and the two branches of a strip

Section 2.1, setting and conventions. The complex-valued functions in this
file are equivalence classes modulo equality almost everywhere. No trace is
part of the data. The profile is normalized on the positive branch alone.

The kernel and field sections construct T and U_B, prove (fr:sup), and
derive the projected operator bound and the D estimates in 2.2(ii) and
2.4(ii). The Dirichlet section proves the K estimates in 2.3 from the
pointwise hypotheses on G⁻, U_B and γ in 2.2. These pointwise hypotheses
must still be verified for the particular gSQG kernels.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace

namespace Gsqg.Weighted

/-- A fixed smooth front as in §2.1. -/
structure Front where
  ε : ℝ
  small : 0 < ε ∧ ε ≤ 1 / 4
  φ : ℝ → ℝ
  smooth : ContDiff ℝ ∞ φ
  even : ∀ y, φ (-y) = φ y
  pos : ∀ y ∈ Ioo (1 - ε) (1 + ε), 0 < φ y
  vanishes : ∀ y, |y| ∉ Icc (1 - ε) (1 + ε) → φ y = 0
  mass : (∫ y in Icc (1 - ε) (1 + ε), φ y ^ 2) = 1

variable (F : Front)

def plus := Icc (1 - F.ε) (1 + F.ε)
def both := plus F ∪ (Neg.neg ⁻¹' plus F)
def μ : Measure ℝ := volume.restrict (plus F)
def ν : Measure ℝ := volume.restrict (both F)
def ρ (y : ℝ) : ENNReal := ENNReal.ofReal (F.φ y ^ 2)
def weighted : Measure ℝ := (ν F).withDensity (ρ F)

/-- The positive branch with ordinary Lebesgue measure. -/
abbrev H := Lp ℂ 2 (μ F)

/-- The whole front with the density φ². -/
abbrev W := Lp ℂ 2 (weighted F)

/-- The norm used for the energy pair in §2 is the Hilbert product norm. -/
abbrev Pair := WithLp 2 (H F × H F)

lemma left_pos : 0 < 1 - F.ε := by linarith [F.small.2]
lemma left_lt_right : 1 - F.ε < 1 + F.ε := by linarith [F.small.1]

lemma ae_interior : ∀ᵐ y ∂μ F, y ∈ Ioo (1 - F.ε) (1 + F.ε) := by
  rw [μ, plus, ← restrict_Ioo_eq_restrict_Icc]
  exact ae_restrict_mem measurableSet_Ioo

lemma ae_pos : ∀ᵐ y ∂μ F, 0 < y ∧ 0 < F.φ y := by
  filter_upwards [ae_interior F] with y hy
  exact ⟨(left_pos F).trans hy.1, F.pos y hy⟩

lemma measure_split : ν F = μ F + (μ F).map Neg.neg := by
  have hmd : MeasurableSet (Neg.neg ⁻¹' plus F) := measurableSet_Icc.preimage measurable_neg
  have hdis : Disjoint (plus F) (Neg.neg ⁻¹' plus F) := by
    apply disjoint_left.mpr
    intro x hx hx'
    have a : 1 - F.ε ≤ x := hx.1
    have b : 1 - F.ε ≤ -x := hx'.1
    linarith [left_pos F]
  rw [ν, both, Measure.restrict_union hdis hmd, μ]
  congr 1
  conv => lhs; rw [← Measure.map_neg_eq_self (volume : Measure ℝ), measurableEmbedding_neg.restrict_map]
  have hd : Neg.neg ⁻¹' (Neg.neg ⁻¹' plus F) = plus F := by
    ext y
    simp only [mem_preimage, neg_neg]
  rw [hd]

lemma ae_split {p : ℝ → Prop} :
    (∀ᵐ y ∂ν F, p y) ↔ (∀ᵐ y ∂μ F, p y) ∧ ∀ᵐ y ∂μ F, p (-y) := by
  rw [measure_split, ae_add_measure_iff, measurableEmbedding_neg.ae_map_iff]

lemma measurable_ρ : Measurable (ρ F) :=
  (F.smooth.continuous.measurable.pow_const 2).ennreal_ofReal

lemma ρ_finite : ∀ᵐ y ∂ν F, ρ F y < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top

lemma ρ_real (y : ℝ) : (ρ F y).toReal = F.φ y ^ 2 :=
  ENNReal.toReal_ofReal (sq_nonneg _)

lemma ae_φ : ∀ᵐ y ∂ν F, 0 < F.φ y := by
  rw [ae_split]
  exact ⟨(ae_pos F).mono fun _ h => h.2, (ae_pos F).mono fun y h => by rw [F.even]; exact h.2⟩

/-- The density vanishes at the four endpoints, but these are already null
for Lebesgue measure on the two closed intervals. -/
lemma ae_weighted {p : ℝ → Prop} :
    (∀ᵐ y ∂weighted F, p y) ↔ ∀ᵐ y ∂ν F, p y := by
  rw [weighted, ae_withDensity_iff (measurable_ρ F)]
  refine ⟨fun h => ?_, fun h => h.mono fun y hy _ => hy⟩
  filter_upwards [h, ae_φ F] with y hy hy'
  exact hy (ENNReal.ofReal_pos.mpr (pow_pos hy' 2)).ne'

lemma norm_sq_integral {m : Measure ℝ} (x : Lp ℂ 2 m) :
    ‖x‖ ^ 2 = ∫ y, ‖x y‖ ^ 2 ∂m := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) x x)]
  simp_rw [← norm_sq_eq_re_inner]

lemma toLp_norm_sq {m : Measure ℝ} {f : ℝ → ℂ} (hf : MemLp f 2 m) :
    ‖hf.toLp f‖ ^ 2 = ∫ y, ‖f y‖ ^ 2 ∂m := by
  rw [norm_sq_integral]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun _ h => congrArg (fun z : ℂ => ‖z‖ ^ 2) h)

lemma profile_mem : MemLp (fun y => (F.φ y : ℂ)) 2 (μ F) := by
  have hc := Complex.continuous_ofReal.comp F.smooth.continuous
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  exact (hc.norm.pow 2).integrableOn_Icc

/-- The vector u in the notation of the paper. -/
def profile : H F := (profile_mem F).toLp _

lemma profile_ae : ⇑(profile F) =ᵐ[μ F] fun y => (F.φ y : ℂ) :=
  (profile_mem F).coeFn_toLp

theorem unit : ‖profile F‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [profile, toLp_norm_sq]
  simpa only [μ, plus, Complex.norm_real, Real.norm_eq_abs, sq_abs, one_pow] using F.mass

/-- The coordinate map entering the unweighted Hilbert norms. -/
def mulProfile (f : ℝ → ℂ) (y : ℝ) := (F.φ y : ℂ) * f y

lemma mulProfile_sq (f : ℝ → ℂ) (y : ℝ) :
    ‖mulProfile F f y‖ ^ 2 = (ρ F y).toReal • ‖f y‖ ^ 2 := by
  rw [mulProfile, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, ρ_real, smul_eq_mul]

lemma weighted_mem_iff {f : ℝ → ℂ} (hf : Measurable f) :
    MemLp f 2 (weighted F) ↔ MemLp (mulProfile F f) 2 (ν F) := by
  have hm : Measurable (mulProfile F f) :=
    (Complex.continuous_ofReal.measurable.comp F.smooth.continuous.measurable).mul hf
  rw [memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable,
    memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable,
    weighted, integrable_withDensity_iff_integrable_smul' (measurable_ρ F) (ρ_finite F)]
  simp_rw [mulProfile_sq]

theorem weighted_norm (f : W F) :
    ‖f‖ ^ 2 = ∫ y, ‖mulProfile F f y‖ ^ 2 ∂ν F := by
  rw [norm_sq_integral]
  simp_rw [mulProfile_sq]
  exact integral_withDensity_eq_integral_toReal_smul (measurable_ρ F) (ρ_finite F) _

lemma branch_condition {f : ℝ → ℂ} (hf : Measurable f) :
    MemLp f 2 (weighted F) ↔
      MemLp (mulProfile F f) 2 (μ F) ∧
      MemLp (fun y => mulProfile F f (-y)) 2 (μ F) := by
  rw [weighted_mem_iff F hf, measure_split, memLp_add_measure,
    measurableEmbedding_neg.memLp_map_measure_iff]
  rfl

lemma branch_mem (f : W F) :
    MemLp (mulProfile F f) 2 (μ F) ∧ MemLp (fun y => mulProfile F f (-y)) 2 (μ F) :=
  (branch_condition F (Lp.stronglyMeasurable f).measurable).mp (Lp.memLp f)

def right (f : W F) : H F := (branch_mem F f).1.toLp _
def left (f : W F) : H F := (branch_mem F f).2.toLp _

lemma right_ae (f : W F) : ⇑(right F f) =ᵐ[μ F] mulProfile F f :=
  (branch_mem F f).1.coeFn_toLp

lemma left_ae (f : W F) : ⇑(left F f) =ᵐ[μ F] fun y => mulProfile F f (-y) :=
  (branch_mem F f).2.coeFn_toLp

lemma branch_energy (f : W F) : ‖f‖ ^ 2 = ‖right F f‖ ^ 2 + ‖left F f‖ ^ 2 := by
  have hm := (weighted_mem_iff F (Lp.stronglyMeasurable f).measurable).mp (Lp.memLp f)
  have h := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  rw [measure_split] at h
  rw [weighted_norm, measure_split, integral_add_measure h.left_of_add_measure
    h.right_of_add_measure, measurableEmbedding_neg.integral_map, right, left,
    toLp_norm_sq, toLp_norm_sq]

lemma branches_ext {f : W F} {p q : H F}
    (hp : ∀ᵐ y ∂μ F, mulProfile F f y = p y)
    (hq : ∀ᵐ y ∂μ F, mulProfile F f (-y) = q y) :
    right F f = p ∧ left F f = q :=
  ⟨Lp.ext ((right_ae F f).trans hp), Lp.ext ((left_ae F f).trans hq)⟩

/-- Restricting φ f to the right and reflected left interval gives an
isometry to the Hilbert product. -/
def branches : W F →ₗᵢ[ℂ] Pair F where
  toFun f := WithLp.toLp 2 (right F f, left F f)
  map_add' f g := by
    obtain ⟨hp, hq⟩ := (ae_split F).mp ((ae_weighted F).mp (Lp.coeFn_add f g))
    have h := branches_ext F (f := f + g) (p := right F f + right F g)
      (q := left F f + left F g) (by
        filter_upwards [hp, Lp.coeFn_add (right F f) (right F g), right_ae F f, right_ae F g]
          with y hy ha hf hg
        simp only [mulProfile, hy, ha, Pi.add_apply, hf, hg, mul_add]) (by
        filter_upwards [hq, Lp.coeFn_add (left F f) (left F g), left_ae F f, left_ae F g]
          with y hy ha hf hg
        simp only [mulProfile, hy, ha, Pi.add_apply, hf, hg, mul_add])
    exact congrArg (WithLp.toLp 2) (Prod.ext h.1 h.2)
  map_smul' c f := by
    obtain ⟨hp, hq⟩ := (ae_split F).mp ((ae_weighted F).mp (Lp.coeFn_smul c f))
    have h := branches_ext F (f := c • f) (p := c • right F f) (q := c • left F f) (by
        filter_upwards [hp, Lp.coeFn_smul c (right F f), right_ae F f] with y hy ha hf
        simp [mulProfile, hy, ha, hf, mul_left_comm]) (by
        filter_upwards [hq, Lp.coeFn_smul c (left F f), left_ae F f] with y hy ha hf
        simp [mulProfile, hy, ha, hf, mul_left_comm])
    exact congrArg (WithLp.toLp 2) (Prod.ext h.1 h.2)
  norm_map' f := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    exact (branch_energy F f).symm

/-- One measurable representative of the inverse. Values where φ vanishes
are immaterial to the weighted class. -/
def glue (p q : H F) (y : ℝ) : ℂ :=
  (if 0 < y then p y else q (-y)) / (F.φ y : ℂ)

lemma glue_measurable (p q : H F) : Measurable (glue F p q) :=
  (Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (Lp.stronglyMeasurable p).measurable
    ((Lp.stronglyMeasurable q).measurable.comp measurable_neg)).div
      (Complex.continuous_ofReal.measurable.comp F.smooth.continuous.measurable)

lemma glue_right (p q : H F) : mulProfile F (glue F p q) =ᵐ[μ F] ⇑p := by
  filter_upwards [ae_pos F] with y hy
  simp [mulProfile, glue, hy.1, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hy.2.ne')]

lemma glue_left (p q : H F) :
    (fun y => mulProfile F (glue F p q) (-y)) =ᵐ[μ F] ⇑q := by
  filter_upwards [ae_pos F] with y hy
  simp [mulProfile, glue, not_lt_of_ge (neg_nonpos.mpr hy.1.le), F.even,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hy.2.ne')]

lemma glue_mem (p q : H F) : MemLp (glue F p q) 2 (weighted F) :=
  (branch_condition F (glue_measurable F p q)).mpr
    ⟨(Lp.memLp p).ae_eq (glue_right F p q).symm, (Lp.memLp q).ae_eq (glue_left F p q).symm⟩

def joined (p q : H F) : W F := (glue_mem F p q).toLp _

lemma joined_ae (p q : H F) : ⇑(joined F p q) =ᵐ[ν F] glue F p q :=
  (ae_weighted F).mp (glue_mem F p q).coeFn_toLp

theorem branches_joined (p q : H F) :
    branches F (joined F p q) = WithLp.toLp 2 (p, q) := by
  obtain ⟨hp, hq⟩ := (ae_split F).mp (joined_ae F p q)
  have h := branches_ext F (f := joined F p q) (p := p) (q := q)
    (by
      filter_upwards [hp, glue_right F p q] with y hy h
      exact (congrArg (fun c : ℂ => (F.φ y : ℂ) * c) hy).trans h)
    (by
      filter_upwards [hq, glue_left F p q] with y hy h
      exact (congrArg (fun c : ℂ => (F.φ (-y) : ℂ) * c) hy).trans h)
  exact congrArg (WithLp.toLp 2) (Prod.ext h.1 h.2)

/-- The full isometry, in the two coordinates φ(y)f(y), φ(-y)f(-y). -/
def splitIso : W F ≃ₗᵢ[ℂ] Pair F :=
  LinearIsometryEquiv.ofSurjective (branches F)
    (fun v => ⟨joined F v.fst v.snd, branches_joined F _ _⟩)

/-- Change from the odd and even components of φ f to its branch values. -/
def combination : Pair F →ₗ[ℂ] Pair F where
  toFun v := WithLp.toLp 2 (v.fst + v.snd, v.snd - v.fst)
  map_add' v w := by
    apply congrArg (WithLp.toLp 2)
    apply Prod.ext
    · change v.fst + w.fst + (v.snd + w.snd) = v.fst + v.snd + (w.fst + w.snd)
      abel
    · change v.snd + w.snd - (v.fst + w.fst) = v.snd - v.fst + (w.snd - w.fst)
      abel
  map_smul' c v := by
    apply congrArg (WithLp.toLp 2)
    apply Prod.ext
    · exact (smul_add c v.fst v.snd).symm
    · exact (smul_sub c v.snd v.fst).symm

lemma combination_onto : Function.Surjective (combination F) := by
  intro v
  let x := v.fst
  let y := v.snd
  let a : ℂ := 2⁻¹
  have ha (z : H F) : a • (z + z) = z := by
    rw [← two_smul ℂ, smul_smul, show a * 2 = 1 by simp [a], one_smul]
  refine ⟨WithLp.toLp 2 (a • (x - y), a • (x + y)), ?_⟩
  change WithLp.toLp 2 (a • (x - y) + a • (x + y), a • (x + y) - a • (x - y)) =
    WithLp.toLp 2 (x, y)
  rw [← smul_add, ← smul_sub, show x - y + (x + y) = x + x by abel,
    show x + y - (x - y) = y + y by abel, ha, ha]

theorem combination_norm (v : Pair F) : ‖combination F v‖ ^ 2 = 2 * ‖v‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  change ‖v.fst + v.snd‖ ^ 2 + ‖v.snd - v.fst‖ ^ 2 = _
  rw [norm_sub_rev]
  exact parallelogram_law_with_norm ℂ v.fst v.snd

/-- The paper's unscaled inverse f = (jP + Q)/φ, interpreted almost everywhere. -/
def energy : Pair F →ₗ[ℂ] W F :=
  (splitIso F).symm.toLinearEquiv.toLinearMap.comp (combination F)

lemma split_energy (v : Pair F) : splitIso F (energy F v) = combination F v :=
  (splitIso F).apply_symm_apply _

lemma energy_joined (v : Pair F) :
    energy F v = joined F (v.fst + v.snd) (v.snd - v.fst) := by
  apply (splitIso F).injective
  rw [split_energy]
  exact (branches_joined F _ _).symm

theorem energy_formula (v : Pair F) :
    (∀ᵐ y ∂μ F, energy F v y = (v.fst y + v.snd y) / F.φ y) ∧
    (∀ᵐ y ∂μ F, energy F v (-y) = (v.snd y - v.fst y) / F.φ y) := by
  rw [energy_joined]
  obtain ⟨hp,hq⟩ := (ae_split F).mp (joined_ae F (v.fst + v.snd) (v.snd - v.fst))
  constructor
  · filter_upwards [hp, ae_pos F, Lp.coeFn_add v.fst v.snd] with y hy hpos ha
    rw [hy, glue, ite_eq_left hpos.1, ha]
    rfl
  · filter_upwards [hq, ae_pos F, Lp.coeFn_sub v.snd v.fst] with y hy hpos ha
    rw [hy, glue, ite_eq_right (not_lt_of_ge (neg_nonpos.mpr hpos.1.le)), neg_neg, F.even, ha]
    rfl

/-- Exact factor two for the squared norm, with no pointwise trace assertion. -/
theorem energy_norm_sq (v : Pair F) : ‖energy F v‖ ^ 2 = 2 * ‖v‖ ^ 2 := by
  rw [← (splitIso F).norm_map (energy F v), split_energy, combination_norm]

theorem energy_norm (v : Pair F) : ‖energy F v‖ = Real.sqrt 2 * ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), energy_norm_sq,
    mul_pow, Real.sq_sqrt (by norm_num)]

lemma energy_onto : Function.Surjective (energy F) := by
  intro f
  obtain ⟨v, hv⟩ := combination_onto F (splitIso F f)
  exact ⟨v, (splitIso F).injective ((split_energy F v).trans hv)⟩

/-- Normalization by 1/√2 makes the change of variables an isometric isomorphism. -/
def energyIso : Pair F ≃ₗᵢ[ℂ] W F := by
  let s : ℂ := ↑(Real.sqrt 2)
  have hs : s ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by norm_num)).ne'
  let L : Pair F →ₗᵢ[ℂ] W F :=
    { s⁻¹ • energy F with
      norm_map' := fun v => by
        change ‖s⁻¹ • energy F v‖ = ‖v‖
        rw [norm_smul, norm_inv, energy_norm, show ‖s‖ = Real.sqrt 2 from
          (Complex.norm_real _).trans (Real.norm_of_nonneg (Real.sqrt_nonneg _)),
          inv_mul_cancel_left₀ (Real.sqrt_pos.2 (by norm_num)).ne'] }
  apply LinearIsometryEquiv.ofSurjective L
  intro f
  obtain ⟨v, hv⟩ := energy_onto F (s • f)
  refine ⟨v, ?_⟩
  change s⁻¹ • energy F v = f
  rw [hv, inv_smul_smul₀ hs]

section Endpoints

lemma endpoint_left : F.φ (1 - F.ε) = 0 := by
  have h : EqOn F.φ (fun _ => 0) (Ioo 0 (1 - F.ε)) := by
    intro x hx
    apply F.vanishes
    rw [abs_of_pos hx.1]
    exact fun h' => hx.2.not_ge h'.1
  have h' := h.closure F.smooth.continuous continuous_const
  rw [closure_Ioo (left_pos F).ne] at h'
  exact h' (right_mem_Icc.mpr (left_pos F).le)

lemma endpoint_right : F.φ (1 + F.ε) = 0 := by
  have h : EqOn F.φ (fun _ => 0) (Ioi (1 + F.ε)) := by
    intro x hx
    apply F.vanishes
    exact fun h' => (show 1 + F.ε < x from hx).not_ge ((le_abs_self x).trans h'.2)
  have h' := h.closure F.smooth.continuous continuous_const
  rw [closure_Ioi] at h'
  exact h' self_mem_Ici

/-- Once a continuous representative is known, its endpoint values are unique. -/
theorem continuous_unique {f g : ℝ → ℂ} (hf : ContinuousOn f (plus F))
    (hg : ContinuousOn g (plus F)) (he : f =ᵐ[μ F] g) : EqOn f g (plus F) :=
  Measure.eqOn_Icc_of_ae_eq volume (left_lt_right F).ne he hf hg

/-- A weighted class having representative 1/φ on the positive branch cannot
have any continuous representative there, even after changes on a null set. -/
theorem no_trace {f : ℝ → ℂ} (hf : ∀ᵐ y ∂μ F, f y = 1 / (F.φ y : ℂ)) :
    ¬ ContinuousOn f (plus F) := by
  intro hc
  have h : (fun y => f y * (F.φ y : ℂ)) =ᵐ[μ F] (fun _ => (1 : ℂ)) := by
    filter_upwards [hf, ae_pos F] with y hy hp
    exact (congrArg (· * (F.φ y : ℂ)) hy).trans
      (div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hp.2.ne'))
  have he := continuous_unique F
    (hc.mul (Complex.continuous_ofReal.comp F.smooth.continuous).continuousOn)
    continuousOn_const h (left_mem_Icc.mpr (left_lt_right F).le)
  simp [endpoint_left] at he

/-- The endpoint counterexample P = 1, Q = 0 belongs to the energy space of §2.1. -/
theorem endpoint_counterexample :
    ∃ (P : H F) (f : W F), (⇑P =ᵐ[μ F] fun _ => (1 : ℂ)) ∧
      f = energy F (WithLp.toLp 2 (P, 0)) ∧
      (∀ᵐ y ∂μ F, f y = 1 / (F.φ y : ℂ)) ∧
      ∀ g : ℝ → ℂ, g =ᵐ[weighted F] f → ¬ ContinuousOn g (plus F) := by
  have : IsFiniteMeasure (μ F) := by unfold μ plus; infer_instance
  have hm : MemLp (fun _ => (1 : ℂ)) 2 (μ F) := memLp_const 1
  let P := hm.toLp _
  let v : Pair F := WithLp.toLp 2 (P, 0)
  have he : ∀ᵐ y ∂μ F, energy F v y = 1 / (F.φ y : ℂ) := by
    filter_upwards [(energy_formula F v).1, hm.coeFn_toLp, (Lp.coeFn_zero (μ := μ F)
      (E := ℂ) (p := 2))] with y hy hp h0
    change energy F v y = (P y + (0 : H F) y) / F.φ y at hy
    change P y = (1 : ℂ) at hp
    change (0 : H F) y = 0 at h0
    rwa [hp, h0, add_zero] at hy
  refine ⟨P, energy F v, hm.coeFn_toLp, rfl, he, ?_⟩
  intro g hgf
  have hg := ((ae_split F).mp ((ae_weighted F).mp hgf)).1
  apply no_trace F
  filter_upwards [hg, he] with y h1 h2 using h1.trans h2

end Endpoints

/-- Such a profile exists for every requested thickness, including arbitrarily
small ones. The normalizing factor is independent of the spectral variables. -/
theorem front_exists (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1 / 4) :
    ∃ F : Front, F.ε = ε := by
  let B : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, by positivity, by linarith⟩
  let ψ := fun x : ℝ => B (x - 1) + B (-x - 1)
  have hs : ContDiff ℝ ∞ ψ :=
    (B.contDiff.comp (contDiff_id.sub contDiff_const)).add
      (B.contDiff.comp (contDiff_id.neg.sub contDiff_const))
  have hp : ∀ x ∈ Ioo (1 - ε) (1 + ε), 0 < ψ x := by
    intro x hx
    refine add_pos_of_pos_of_nonneg (B.pos_of_mem_ball ?_) B.nonneg
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
    change -ε < x - 1 ∧ x - 1 < ε
    constructor <;> linarith [hx.1, hx.2]
  have hz (x : ℝ) (hx : |x| ∉ Icc (1 - ε) (1 + ε)) : B (x - 1) = 0 := by
    apply B.zero_of_le_dist
    rw [dist_zero_right, Real.norm_eq_abs]
    change ε ≤ |x - 1|
    by_contra! h
    obtain ⟨h1,h2⟩ := abs_lt.mp h
    apply hx
    rw [abs_of_pos (by linarith : 0 < x)]
    exact ⟨by linarith, by linarith⟩
  let m := ∫ x in Icc (1 - ε) (1 + ε), ψ x ^ 2
  have hm : 0 < m := by
    have hnn : 0 ≤ fun x => ψ x ^ 2 := fun _ => sq_nonneg _
    have hc : Continuous (fun x => ψ x ^ 2) := hs.continuous.pow 2
    refine lt_of_le_of_ne (integral_nonneg hnn) ?_
    intro h0
    have hzero := (integral_eq_zero_iff_of_nonneg hnn hc.integrableOn_Icc).mp h0.symm
    have he := Measure.eqOn_Icc_of_ae_eq volume (by linarith : 1 - ε ≠ 1 + ε)
      hzero hc.continuousOn continuousOn_const
    have h1 : (1 : ℝ) ∈ Ioo (1 - ε) (1 + ε) := ⟨by linarith, by linarith⟩
    exact (pow_pos (hp 1 h1) 2).ne' (he (Ioo_subset_Icc_self h1))
  refine ⟨⟨ε, ⟨hε, hsmall⟩, fun y => ψ y / Real.sqrt m,
    hs.div_const _, ?_, ?_, ?_, ?_⟩, rfl⟩
  · intro y
    simp only [ψ, neg_neg, add_comm]
  · intro y hy
    exact div_pos (hp y hy) (Real.sqrt_pos.mpr hm)
  · intro y hy
    simp only [ψ, hz y hy, hz (-y) (by simpa using hy), add_zero, zero_div]
  · simp_rw [div_pow, Real.sq_sqrt hm.le]
    rw [integral_div]
    exact div_self hm.ne'

/-- The signed derivative of the front in the paper, p = −b'. -/
def p (y : ℝ) : ℝ := Real.sign y * F.φ y ^ 2

theorem p_odd (y : ℝ) : p F (-y) = -p F y := by
  simp [p, F.even, Real.sign_neg]

theorem source_mem (f : W F) :
    Integrable (fun y => (p F y : ℂ) * f y) (ν F) := by
  rw [measure_split, integrable_add_measure, measurableEmbedding_neg.integrable_map_iff]
  constructor
  · refine ((profile_mem F).integrable_mul (branch_mem F f).1).congr ?_
    filter_upwards [ae_pos F] with y hy
    simp [mulProfile, p, Real.sign_of_pos hy.1, sq, mul_assoc]
  · refine ((profile_mem F).integrable_mul (branch_mem F f).2).neg.congr ?_
    filter_upwards [ae_pos F] with y hy
    simp [mulProfile, p, Real.sign_of_neg (neg_lt_zero.mpr hy.1), F.even, sq, mul_assoc]

/-- The expression pf in the convolution on the full line is integrable. -/
theorem source_integrable (f : W F) :
    Integrable ((both F).indicator fun y => (p F y : ℂ) * f y) volume :=
  (integrable_indicator_iff (measurableSet_Icc.union
    (measurableSet_Icc.preimage measurable_neg))).mpr (source_mem F f)

/-- The two pieces of pf after the change of variables. -/
theorem energy_source (v : Pair F) :
    (∀ᵐ y ∂μ F, (p F y : ℂ) * energy F v y =
      (F.φ y : ℂ) * (v.ofLp.1 y + v.ofLp.2 y)) ∧
    (∀ᵐ y ∂μ F, (p F (-y) : ℂ) * energy F v (-y) =
      (F.φ y : ℂ) * (v.ofLp.1 y - v.ofLp.2 y)) := by
  constructor
  · filter_upwards [(energy_formula F v).1, ae_pos F] with y h hy
    rw [h]
    simp [p, Real.sign_of_pos hy.1]
    field_simp [Complex.ofReal_ne_zero.mpr hy.2.ne']
  · filter_upwards [(energy_formula F v).2, ae_pos F] with y h hy
    rw [h, p_odd]
    simp [p, Real.sign_of_pos hy.1]
    field_simp [Complex.ofReal_ne_zero.mpr hy.2.ne']
    ring

section Kernel

open scoped ComplexConjugate

lemma weighted_L1 (f : H F) : Integrable (mulProfile F f) (μ F) :=
  (profile_mem F).integrable_mul (Lp.memLp f)

lemma weighted_L1_le (f : H F) :
    (∫ y, ‖mulProfile F f y‖ ∂μ F) ≤ ‖f‖ := by
  have hg : MemLp (fun y => (‖f y‖ : ℂ)) 2 (μ F) := (Lp.memLp f).norm.ofReal
  let g : H F := hg.toLp _
  have he : ‖g‖ = ‖f‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [show g = hg.toLp _ from rfl, toLp_norm_sq, norm_sq_integral]
    simp
  have h := re_inner_le_norm (𝕜 := ℂ) (profile F) g
  rw [unit, he, one_mul, L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) (profile F) g)] at h
  refine le_of_eq_of_le (integral_congr_ae ?_) h
  filter_upwards [profile_ae F, hg.coeFn_toLp, ae_pos F] with y hy hfy hp
  change g y = (‖f y‖ : ℂ) at hfy
  simp [mulProfile, hy, hfy, RCLike.inner_apply, Real.norm_of_nonneg hp.2.le, mul_comm]

instance finite : IsFiniteMeasure (μ F) := by unfold μ plus; infer_instance

lemma ae_plus : ∀ᵐ y ∂μ F, y ∈ plus F := ae_restrict_mem measurableSet_Icc

lemma ae_square : ∀ᵐ z ∂(μ F).prod (μ F), z ∈ plus F ×ˢ plus F := by
  unfold plus
  rw [Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod measurableSet_Icc)]
  filter_upwards [ae_plus F] with x hx
  filter_upwards [ae_plus F] with y hy using ⟨hx, hy⟩

lemma measurable_mulProfile (f : H F) : Measurable (mulProfile F f) :=
  (Complex.continuous_ofReal.measurable.comp F.smooth.continuous.measurable).mul
    (Lp.stronglyMeasurable f).measurable

/-- Boundedness is needed only on the square of the positive branch. -/
structure BoundedKernel where
  M : ℝ × ℝ → ℂ
  measurable : Measurable M
  C : ℝ
  nonneg : 0 ≤ C
  bound : ∀ x ∈ plus F, ∀ y ∈ plus F, ‖M (x,y)‖ ≤ C

variable (A : BoundedKernel F)

def row (f : H F) (x : ℝ) : ℂ := ∫ y, A.M (x,y) * mulProfile F f y ∂μ F

lemma row_measurable (f : H F) : StronglyMeasurable (row F A f) :=
  (A.measurable.mul ((measurable_mulProfile F f).comp
    (measurable_snd (α := ℝ)))).stronglyMeasurable.integral_prod_right'

lemma row_integrable (f : H F) {x : ℝ} (hx : x ∈ plus F) :
    Integrable (fun y => A.M (x,y) * mulProfile F f y) (μ F) := by
  refine ((weighted_L1 F f).norm.const_mul A.C).mono'
    (((A.measurable.comp (measurable_const.prodMk measurable_id)).mul
      (measurable_mulProfile F f)).aestronglyMeasurable) ?_
  filter_upwards [ae_plus F] with y hy
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (A.bound x hx y hy) (norm_nonneg _)

lemma row_le (f : H F) {x : ℝ} (hx : x ∈ plus F) :
    ‖row F A f x‖ ≤ A.C * ‖f‖ := by
  refine (norm_integral_le_of_norm_le ((weighted_L1 F f).norm.const_mul A.C) ?_).trans ?_
  · filter_upwards [ae_plus F] with y hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (A.bound x hx y hy) (norm_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (weighted_L1_le F f) A.nonneg

lemma row_mem (f : H F) : MemLp (mulProfile F (row F A f)) 2 (μ F) := by
  refine ((profile_mem F).norm.const_mul (A.C * ‖f‖)).mono'
    ((Complex.continuous_ofReal.measurable.comp F.smooth.continuous.measurable).mul
      (row_measurable F A f).measurable).aestronglyMeasurable ?_
  filter_upwards [ae_plus F] with x hx
  rw [mulProfile, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (row_le F A f hx) (norm_nonneg _)

def image (f : H F) : H F := (row_mem F A f).toLp _

lemma image_ae (f : H F) : ⇑(image F A f) =ᵐ[μ F] mulProfile F (row F A f) :=
  (row_mem F A f).coeFn_toLp

lemma image_le (f : H F) : ‖image F A f‖ ≤ A.C * ‖f‖ := by
  calc
    _ ≤ A.C * ‖f‖ * ‖profile F‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [image_ae F A f, profile_ae F, ae_plus F] with x h hx hm
      rw [h, hx, mulProfile, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (row_le F A f hm) (norm_nonneg _)
    _ = _ := by rw [unit, mul_one]

/-- The bounded operator T with kernel φ(x)M(x,y)φ(y). -/
def operator : H F →L[ℂ] H F := by
  let T : H F →ₗ[ℂ] H F :=
    { toFun := image F A
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [image_ae F A (f+g), image_ae F A f, image_ae F A g, ae_plus F,
          Lp.coeFn_add (image F A f) (image F A g)] with x hs hf hg hx ha
        simp only [hs, ha, Pi.add_apply, hf, hg, mulProfile]
        rw [← mul_add, row, row, row, ← integral_add (row_integrable F A f hx) (row_integrable F A g hx)]
        congr 1
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add f g] with y hy
        simp only [hy, Pi.add_apply, mulProfile, mul_add]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [image_ae F A (c • f), image_ae F A f, Lp.coeFn_smul c
          (image F A f)] with x hc hf h
        simp only [hc, RingHom.id_apply, h, Pi.smul_apply, hf, mulProfile, row,
          smul_eq_mul]
        rw [mul_left_comm c, ← integral_const_mul c]
        congr 1
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c f] with y hy
        simp only [hy, Pi.smul_apply, smul_eq_mul]
        ring }
  exact T.mkContinuous A.C (image_le F A)

lemma operator_ae (f : H F) : ⇑(operator F A f) =ᵐ[μ F] mulProfile F (row F A f) :=
  image_ae F A f

theorem operator_le : ‖operator F A‖ ≤ A.C :=
  (operator F A).opNorm_le_bound A.nonneg (image_le F A)

/-- The integrand on the product measure in (fr:sup). -/
def pairing (f g : H F) (z : ℝ × ℝ) : ℂ :=
  conj (mulProfile F f z.1) * (A.M z * mulProfile F g z.2)

lemma pairing_integrable (f g : H F) :
    Integrable (pairing F A f g) ((μ F).prod (μ F)) := by
  have hm : Measurable (pairing F A f g) :=
    (Complex.continuous_conj.measurable.comp
      ((measurable_mulProfile F f).comp measurable_fst)).mul
      (A.measurable.mul ((measurable_mulProfile F g).comp measurable_snd))
  refine ((weighted_L1 F f).norm.mul_prod
    ((weighted_L1 F g).norm.const_mul A.C)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_square F] with z hz
  simp only [pairing, norm_mul, RCLike.norm_conj]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (A.bound _ hz.1 _ hz.2) (norm_nonneg _)) (norm_nonneg _)

theorem operator_pairing (f g : H F) :
    ⟪f, operator F A g⟫_ℂ = ∫ z, pairing F A f g z ∂(μ F).prod (μ F) := by
  rw [L2.inner_def, integral_prod _ (pairing_integrable F A f g)]
  apply integral_congr_ae
  filter_upwards [operator_ae F A g] with x hx
  simp only [hx, RCLike.inner_apply, pairing, integral_const_mul, mulProfile,
    map_mul, Complex.conj_ofReal, row]
  ring

/-- (fr:sup) with a full integrability proof for the double integral. -/
theorem kernel_sup (f g : H F) :
    ‖∫ z, pairing F A f g z ∂(μ F).prod (μ F)‖ ≤ A.C * ‖f‖ * ‖g‖ := by
  rw [← operator_pairing]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [mul_comm A.C, mul_assoc]
  exact mul_le_mul_of_nonneg_left (image_le F A g) (norm_nonneg _)

lemma row_oscillation {δ x t : ℝ} (hx : x ∈ plus F) (ht : t ∈ plus F)
    (hδ : 0 ≤ δ) (h : ∀ y ∈ plus F, ‖A.M (x,y) - A.M (t,y)‖ ≤ δ) (f : H F) :
    ‖row F A f x - row F A f t‖ ≤ δ * ‖f‖ := by
  rw [row, row, ← integral_sub (row_integrable F A f hx) (row_integrable F A f ht)]
  refine (norm_integral_le_of_norm_le ((weighted_L1 F f).norm.const_mul δ) ?_).trans ?_
  · filter_upwards [ae_plus F] with y hy
    rw [← sub_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (h y hy) (norm_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (weighted_L1_le F f) hδ

/-- Lemma 2.2(ii). The row oscillation, rather than the size of the kernel,
controls the projected norm. Thus the estimate also works for the singular
family where the bounds on M itself may diverge as κ goes to zero. -/
theorem cut_operator_le {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ x ∈ plus F, ∀ y ∈ plus F, ‖A.M (x,y) - A.M (1,y)‖ ≤ δ) :
    ‖Coercivity.cut (profile F) ∘L operator F A‖ ≤ δ := by
  have h1 : 1 ∈ plus F := ⟨by linarith [F.small.1], by linarith [F.small.1]⟩
  apply ContinuousLinearMap.opNorm_le_bound _ hδ
  intro f
  refine (Coercivity.cut_approx (unit F) (operator F A f) (row F A f 1)).trans ?_
  calc
    _ ≤ δ * ‖f‖ * ‖profile F‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [Lp.coeFn_sub (operator F A f) (row F A f 1 • profile F),
        Lp.coeFn_smul (row F A f 1) (profile F), operator_ae F A f, profile_ae F,
        ae_plus F] with x hsub hmul him hu hx
      rw [hsub, Pi.sub_apply, hmul, Pi.smul_apply, smul_eq_mul, him, hu,
        mulProfile, mul_comm (row F A f 1), ← mul_sub, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (row_oscillation F A hx h1 hδ (h x hx) f)
        (norm_nonneg _)
    _ = _ := by rw [unit, mul_one]

/-- Real symmetric and, more generally, Hermitian kernels give self-adjoint T. -/
theorem operator_selfAdjoint (h : ∀ x ∈ plus F, ∀ y ∈ plus F, conj (A.M (x,y)) = A.M (y,x)) :
    IsSelfAdjoint (operator F A) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  change ⟪operator F A f, g⟫_ℂ = ⟪f, operator F A g⟫_ℂ
  rw [← inner_conj_symm, operator_pairing, operator_pairing,
    ← integral_prod_swap (pairing F A g f), ← integral_conj]
  apply integral_congr_ae
  filter_upwards [ae_square F] with z hz
  simp only [pairing, map_mul, starRingEnd_self_apply, Prod.swap]
  rw [h _ hz.2 _ hz.1]
  ring

end Kernel

section Field

/-- Bounded multiplication coefficient U_B on the positive branch. -/
structure Field where
  value : ℝ → ℝ
  measurable : Measurable value
  C : ℝ
  nonneg : 0 ≤ C
  bound : ∀ x ∈ plus F, |value x| ≤ C

variable (U : Field F)

lemma field_mem (f : H F) :
    MemLp (fun y => (U.value y : ℂ) * f y) 2 (μ F) := by
  refine ((Lp.memLp f).norm.const_mul U.C).mono'
    ((Complex.continuous_ofReal.measurable.comp U.measurable).mul
      (Lp.stronglyMeasurable f).measurable).aestronglyMeasurable ?_
  filter_upwards [ae_plus F] with x hx
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (U.bound x hx) (norm_nonneg _)

def mult : H F →L[ℂ] H F := by
  let T : H F →ₗ[ℂ] H F :=
    { toFun := fun f => (field_mem F U f).toLp _
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [(field_mem F U (f+g)).coeFn_toLp, (field_mem F U f).coeFn_toLp,
          (field_mem F U g).coeFn_toLp, Lp.coeFn_add f g,
          Lp.coeFn_add ((field_mem F U f).toLp _) ((field_mem F U g).toLp _)]
          with x ht hf hg hs ha
        simp only [ht, ha, hs, Pi.add_apply, hf, hg, mul_add]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [(field_mem F U (c • f)).coeFn_toLp, (field_mem F U f).coeFn_toLp,
          Lp.coeFn_smul c f, Lp.coeFn_smul c ((field_mem F U f).toLp _)] with x ht hf hs ha
        simp only [ht, RingHom.id_apply, ha, hs, Pi.smul_apply, hf, smul_eq_mul, mul_left_comm] }
  apply T.mkContinuous U.C
  intro f
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(field_mem F U f).coeFn_toLp, ae_plus F] with x h hx
  change ‖(field_mem F U f).toLp _ x‖ ≤ _
  rw [h, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (U.bound x hx) (norm_nonneg _)

lemma mult_ae (f : H F) : ⇑(mult F U f) =ᵐ[μ F] fun x => (U.value x : ℂ) * f x :=
  (field_mem F U f).coeFn_toLp

theorem mult_selfAdjoint : IsSelfAdjoint (mult F U) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  change ⟪mult F U f, g⟫_ℂ = ⟪f, mult F U g⟫_ℂ
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mult_ae F U f, mult_ae F U g] with x hf hg
  simp only [hf, hg, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

lemma mult_oscillation {δ a : ℝ} (h : ∀ x ∈ plus F, |U.value x - a| ≤ δ) (f : H F) :
    ‖mult F U f - (a : ℂ) • f‖ ≤ δ * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (mult F U f) ((a : ℂ) • f), Lp.coeFn_smul (a : ℂ) f,
    mult_ae F U f, ae_plus F] with x hsub hs hm hx
  rw [hsub, Pi.sub_apply, hs, Pi.smul_apply, smul_eq_mul, hm, ← sub_mul,
    ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (h x hx) (norm_nonneg _)

lemma mult_integrand (f : H F) :
    (fun x => (⟪f x, mult F U f x⟫_ℂ).re) =ᵐ[μ F] fun x => U.value x * ‖f x‖ ^ 2 := by
  filter_upwards [mult_ae F U f] with x hx
  rw [hx, ← smul_eq_mul, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  exact congrArg (U.value x * ·) (norm_sq_eq_re_inner (𝕜 := ℂ) (f x)).symm

theorem mult_integrable (f : H F) :
    Integrable (fun x => U.value x * ‖f x‖ ^ 2) (μ F) :=
  (L2.integrable_inner (𝕜 := ℂ) f (mult F U f)).re.congr (mult_integrand F U f)

theorem mult_form (f : H F) :
    Coercivity.form (mult F U) f = ∫ x, U.value x * ‖f x‖ ^ 2 ∂μ F := by
  change RCLike.re ⟪f, mult F U f⟫_ℂ = _
  rw [L2.inner_def, ← integral_re
    (L2.integrable_inner (𝕜 := ℂ) f (mult F U f))]
  exact integral_congr_ae (mult_integrand F U f)

theorem mult_lower {c : ℝ} (h : ∀ x ∈ plus F, c ≤ U.value x) (f : H F) :
    c * ‖f‖ ^ 2 ≤ Coercivity.form (mult F U) f := by
  rw [norm_sq_integral, ← integral_const_mul, mult_form]
  apply integral_mono_ae (((memLp_two_iff_integrable_sq_norm
    (Lp.memLp f).aestronglyMeasurable).mp (Lp.memLp f)).const_mul c) (mult_integrable F U f)
  filter_upwards [ae_plus F] with x hx
  exact mul_le_mul_of_nonneg_right (h x hx) (sq_nonneg _)

variable (A : BoundedKernel F)

/-- D or K, according to which of the two signed kernels has been plugged in. -/
def difference := mult F U - operator F A

open scoped ComplexConjugate
open InnerProductSpace

theorem difference_selfAdjoint
    (hs : ∀ x ∈ plus F, ∀ y ∈ plus F, conj (A.M (x,y)) = A.M (y,x)) :
    IsSelfAdjoint (difference F U A) := by
  unfold difference
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  have hm := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (mult_selfAdjoint F U)
  have ht := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (operator_selfAdjoint F A hs)
  exact hm.sub ht

/-- The two estimates of Lemma 2.4(ii) for the actual integral operators. -/
theorem difference_gap {B c δ : ℝ} (hB : 0 ≤ B) (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hsmall : δ ≤ c) (hU : ∀ x ∈ plus F, 4 * c * (1 + B) ≤ U.value x)
    (hU' : ∀ x ∈ plus F, |U.value x - U.value 1| ≤ δ * (1 + B))
    (hA : ∀ x ∈ plus F, ∀ y ∈ plus F, ‖A.M (x,y) - A.M (1,y)‖ ≤ δ) :
    Coercivity.Gap (difference F U A) (innerSL ℂ (profile F)) (3 * c * (1 + B)) ∧
    ‖Coercivity.cut (profile F) (difference F U A (profile F))‖ ≤ 2 * δ * (1 + B) := by
  have ht := cut_operator_le F A hδ hA
  refine ⟨Coercivity.rankOne_gap _ hB hsmall hc (mult_lower F U hU) ht,
    Coercivity.rankOne_residual (unit F) (a := U.value 1) hB ?_ ht⟩
  simpa only [unit, mul_one] using mult_oscillation F U hU' (profile F)

end Field

section Dirichlet

variable (U : Field F) (A : BoundedKernel F)

/-- For M = G⁻ this row mass is U_B − γ. -/
def massRow (x : ℝ) : ℝ := ∫ y, (A.M (x,y)).re * F.φ y ^ 2 ∂μ F

def gamma (x : ℝ) : ℝ := U.value x - massRow F A x

def diagonal (f : H F) (z : ℝ × ℝ) : ℝ :=
  (A.M z).re * F.φ z.2 ^ 2 * ‖f z.1‖ ^ 2

/-- This is p(x)p(y)M(x,y)|g(x)−g(y)|² with f = φg. The formula
avoids any division at an endpoint of the front. -/
def edge (f : H F) (z : ℝ × ℝ) : ℝ :=
  (A.M z).re * ‖(F.φ z.2 : ℂ) * f z.1 - (F.φ z.1 : ℂ) * f z.2‖ ^ 2

def SymmetricReal : Prop :=
  ∀ x ∈ plus F, ∀ y ∈ plus F, A.M (y,x) = A.M (x,y) ∧ (A.M (x,y)).im = 0

lemma sq_integrable (f : H F) : Integrable (fun x => ‖f x‖ ^ 2) (μ F) :=
  (memLp_two_iff_integrable_sq_norm (Lp.memLp f).aestronglyMeasurable).mp (Lp.memLp f)

lemma phi_sq_integrable : Integrable (fun x => F.φ x ^ 2) (μ F) :=
  (F.smooth.continuous.pow 2).integrableOn_Icc

lemma diagonal_integrable (f : H F) :
    Integrable (diagonal F A f) ((μ F).prod (μ F)) := by
  have hm : Measurable (diagonal F A f) :=
    ((Complex.continuous_re.measurable.comp A.measurable).mul
      ((F.smooth.continuous.measurable.comp measurable_snd).pow_const 2)).mul
      (((Lp.stronglyMeasurable f).measurable.comp measurable_fst).norm.pow_const 2)
  refine (((sq_integrable F f).mul_prod (phi_sq_integrable F)).const_mul A.C).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards [ae_square F] with z hz
  rw [diagonal, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (sq_nonneg _), mul_assoc, mul_comm (F.φ z.2 ^ 2)]
  exact mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans (A.bound _ hz.1 _ hz.2))
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))

lemma diagonal_row (f : H F) (x : ℝ) :
    (∫ y, diagonal F A f (x,y) ∂μ F) = massRow F A x * ‖f x‖ ^ 2 := by
  simp only [diagonal, integral_mul_const, massRow]

lemma massRow_integrable (f : H F) :
    Integrable (fun x => massRow F A x * ‖f x‖ ^ 2) (μ F) := by
  simp_rw [← diagonal_row]
  exact (diagonal_integrable F A f).integral_prod_left

lemma gamma_integrable (f : H F) :
    Integrable (fun x => gamma F U A x * ‖f x‖ ^ 2) (μ F) := by
  simp only [gamma, sub_mul]
  exact (mult_integrable F U f).sub (massRow_integrable F A f)

lemma edge_expansion (hs : SymmetricReal F A) (f : H F) :
    edge F A f =ᵐ[(μ F).prod (μ F)] fun z =>
      diagonal F A f z + diagonal F A f z.swap - 2 * (pairing F A f f z).re := by
  filter_upwards [ae_square F] with z hz
  obtain ⟨x,y⟩ := z
  obtain ⟨hsym,hre⟩ := hs x hz.1 y hz.2
  simp only [edge, diagonal, pairing, Prod.swap, hsym, mulProfile,
    norm_sub_sq (𝕜 := ℂ), norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    RCLike.inner_apply, RCLike.re_eq_complex_re, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, hre]
  ring

theorem edge_integrable (hs : SymmetricReal F A) (f : H F) :
    Integrable (edge F A f) ((μ F).prod (μ F)) := by
  have hd := diagonal_integrable F A f
  exact ((hd.add hd.swap).sub ((pairing_integrable F A f f).re.const_mul 2)).congr
    (edge_expansion F A hs f).symm

lemma edge_integral (hs : SymmetricReal F A) (f : H F) :
    (∫ z, edge F A f z ∂(μ F).prod (μ F)) =
      (∫ x, massRow F A x * ‖f x‖ ^ 2 ∂μ F) * 2 - 2 * Coercivity.form (operator F A) f := by
  have hd := diagonal_integrable F A f
  have hp := pairing_integrable F A f f
  have hh : Integrable (fun z => diagonal F A f z.swap) ((μ F).prod (μ F)) := hd.swap
  have hsum : Integrable (fun z => diagonal F A f z + diagonal F A f z.swap)
      ((μ F).prod (μ F)) := hd.add hh
  have hr : Integrable (fun z => (pairing F A f f z).re) ((μ F).prod (μ F)) := hp.re
  have hre : (∫ z, (pairing F A f f z).re ∂(μ F).prod (μ F)) =
      (∫ z, pairing F A f f z ∂(μ F).prod (μ F)).re := integral_re hp
  rw [integral_congr_ae (edge_expansion F A hs f), integral_sub hsum (hr.const_mul 2),
    integral_add hd hh, integral_const_mul, integral_prod_swap, integral_prod _ hd,
    Coercivity.form, operator_pairing, hre]
  simp_rw [diagonal_row]
  ring

/-- Lemma 2.3(i). -/
theorem dirichlet (hs : SymmetricReal F A) (f : H F) :
    Coercivity.form (difference F U A) f =
      (∫ z, edge F A f z ∂(μ F).prod (μ F)) / 2 +
        ∫ x, gamma F U A x * ‖f x‖ ^ 2 ∂μ F := by
  rw [show Coercivity.form (difference F U A) f =
      Coercivity.form (mult F U) f - Coercivity.form (operator F A) f by
    simp [difference, Coercivity.form, inner_sub_right], mult_form, edge_integral F A hs f]
  simp only [gamma, sub_mul]
  rw [integral_sub (mult_integrable F U f) (massRow_integrable F A f)]
  ring

/-- Auxiliary constant kernel giving the projection Π. -/
def oneKernel : BoundedKernel F where
  M := fun _ => 1
  measurable := measurable_const
  C := 1
  nonneg := zero_le_one
  bound := fun _ _ _ _ => (norm_one).le

lemma symmetric_one : SymmetricReal F (oneKernel F) := fun _ _ _ _ => ⟨rfl, rfl⟩

lemma one_mass (x : ℝ) : massRow F (oneKernel F) x = 1 := by
  simpa only [massRow, oneKernel, Complex.one_re, one_mul, μ, plus] using F.mass

lemma one_row (f : H F) (x : ℝ) :
    row F (oneKernel F) f x = ⟪profile F, f⟫_ℂ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [profile_ae F] with y hy
  simp [oneKernel, mulProfile, hy, RCLike.inner_apply, mul_comm]

theorem one_projection (f : H F) : operator F (oneKernel F) f =
    ⟪profile F, f⟫_ℂ • profile F := by
  apply Lp.ext
  filter_upwards [operator_ae F (oneKernel F) f,
    Lp.coeFn_smul ⟪profile F, f⟫_ℂ (profile F), profile_ae F] with x hx h hy
  simp [hx, mulProfile, one_row, h, hy, mul_comm]

theorem variance (f : H F) :
    (∫ z, edge F (oneKernel F) f z ∂(μ F).prod (μ F)) / 2 =
      Coercivity.form (Coercivity.cut (profile F)) f := by
  rw [edge_integral F (oneKernel F) (symmetric_one F)]
  simp_rw [one_mass, one_mul]
  rw [← norm_sq_integral, Coercivity.form, Coercivity.form, one_projection,
    Coercivity.cut_apply, inner_sub_right, Complex.sub_re]
  have h : (⟪f, f⟫_ℂ).re = ‖f‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) f).symm
  rw [h]
  ring

theorem dirichlet_lower (hs : SymmetricReal F A) {a b : ℝ}
    (ha : ∀ x ∈ plus F, ∀ y ∈ plus F, a ≤ (A.M (x,y)).re)
    (hb : ∀ x ∈ plus F, b ≤ gamma F U A x) (f : H F) :
    a * Coercivity.form (Coercivity.cut (profile F)) f + b * ‖f‖ ^ 2 ≤
      Coercivity.form (difference F U A) f := by
  rw [dirichlet F U A hs, ← variance, ← mul_div_assoc, ← integral_const_mul,
    norm_sq_integral, ← integral_const_mul]
  apply add_le_add
  · apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
    apply integral_mono_ae ((edge_integrable F (oneKernel F) (symmetric_one F) f).const_mul a)
      (edge_integrable F A hs f)
    filter_upwards [ae_square F] with z hz
    simp only [edge, oneKernel, Complex.one_re, one_mul]
    exact mul_le_mul_of_nonneg_right (ha _ hz.1 _ hz.2) (sq_nonneg _)
  · apply integral_mono_ae ((sq_integrable F f).const_mul b) (gamma_integrable F U A f)
    filter_upwards [ae_plus F] with x hx
    exact mul_le_mul_of_nonneg_right (hb x hx) (sq_nonneg _)

theorem difference_upper (f : H F) :
    Coercivity.form (difference F U A) f ≤ (U.C + A.C) * ‖f‖ ^ 2 := by
  have hmul : ‖mult F U f‖ ≤ U.C * ‖f‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [mult_ae F U f, ae_plus F] with x hx hm
    rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (U.bound _ hm) (norm_nonneg _)
  refine (re_inner_le_norm (𝕜 := ℂ) f (difference F U A f)).trans ?_
  rw [show (U.C + A.C) * ‖f‖ ^ 2 = ‖f‖ * (U.C * ‖f‖ + A.C * ‖f‖) by ring]
  exact mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add hmul (image_le F A f))) (norm_nonneg _)

theorem cut_upper (f : H F) :
    Coercivity.form (Coercivity.cut (profile F)) f ≤ ‖f‖ ^ 2 := by
  rw [sq]
  exact (re_inner_le_norm (𝕜 := ℂ) f _).trans
    (mul_le_mul_of_nonneg_left (Coercivity.cut_contracts (unit F) f) (norm_nonneg _))

lemma cut_nonneg (f : H F) : 0 ≤ Coercivity.form (Coercivity.cut (profile F)) f := by
  rw [← variance]
  apply div_nonneg _ (by norm_num)
  apply integral_nonneg
  intro z
  exact mul_nonneg (by simp [oneKernel]) (sq_nonneg _)

/-- Lemma 2.3(ii) with θ = B + min(1,κ^(1+α)). The first branch applies
when κ ≤ 1. In the second branch the row lower bound alone suffices. -/
theorem K_lower (hs : SymmetricReal F A) {B c θ : ℝ} (hc : 0 ≤ c) (hB : 0 ≤ B)
    (hθ : B ≤ θ) (hg : ∀ x ∈ plus F, c * θ ≤ gamma F U A x)
    (h : (∀ x ∈ plus F, ∀ y ∈ plus F, c ≤ (A.M (x,y)).re) ∨
      (θ = 1+B ∧ ∀ x ∈ plus F, ∀ y ∈ plus F, 0 ≤ (A.M (x,y)).re)) (f : H F) :
    c / 2 * ((1 + B) * Coercivity.form (Coercivity.cut (profile F)) f + θ * ‖f‖ ^ 2) ≤
      Coercivity.form (difference F U A) f := by
  have he := cut_upper F f
  rcases h with h | ⟨h,h'⟩
  · refine le_trans ?_ (dirichlet_lower F U A hs h hg f)
    have hn := cut_nonneg F f
    have hθ' := (mul_le_mul_of_nonneg_left he hB).trans
      (mul_le_mul_of_nonneg_right hθ (sq_nonneg _))
    nlinarith [mul_nonneg hc hn, mul_le_mul_of_nonneg_left hθ' hc]
  · refine le_trans ?_ (dirichlet_lower F U A hs h' hg f)
    rw [h]
    nlinarith [mul_le_mul_of_nonneg_left he (mul_nonneg hc (show 0 ≤ 1+B by linarith))]

lemma real_symmetry (hs : SymmetricReal F A) :
    ∀ x ∈ plus F, ∀ y ∈ plus F, starRingEnd ℂ (A.M (x,y)) = A.M (y,x) := by
  intro x hx y hy
  obtain ⟨h1,h2⟩ := hs x hx y hy
  rw [h1]
  apply Complex.ext <;> simp [h2]

lemma row_profile (hs : SymmetricReal F A) {x : ℝ} (hx : x ∈ plus F) :
    row F A (profile F) x = (massRow F A x : ℂ) := by
  rw [massRow, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [profile_ae F, ae_plus F] with y hy hm
  have he : A.M (x,y) = ((A.M (x,y)).re : ℂ) := by
    apply Complex.ext <;> simp [(hs x hx y hm).2]
  simp only [hy, mulProfile, Complex.ofReal_mul, sq]
  exact congrArg (· * ((F.φ y : ℂ) * F.φ y)) he

/-- Lemma 2.2(iii), Ku = γu. -/
theorem K_profile (hs : SymmetricReal F A) :
    ∀ᵐ x ∂μ F, difference F U A (profile F) x =
      (gamma F U A x : ℂ) * profile F x := by
  filter_upwards [Lp.coeFn_sub (mult F U (profile F)) (operator F A (profile F)),
    mult_ae F U (profile F), operator_ae F A (profile F), profile_ae F, ae_plus F]
    with x hsub hm ht hu hx
  change (mult F U (profile F) - operator F A (profile F)) x = _
  rw [hsub, Pi.sub_apply, hm, ht, mulProfile, row_profile F A hs hx, hu, gamma,
    Complex.ofReal_sub, sub_mul, mul_comm (massRow F A x : ℂ)]

theorem K_profile_bounds (hs : SymmetricReal F A) {b C : ℝ}
    (h : ∀ x ∈ plus F, b ≤ gamma F U A x ∧ gamma F U A x ≤ C) :
    b ≤ Coercivity.form (difference F U A) (profile F) ∧
    Coercivity.form (difference F U A) (profile F) ≤ C := by
  have he : Coercivity.form (difference F U A) (profile F) =
      ∫ x, gamma F U A x * ‖profile F x‖ ^ 2 ∂μ F := by
    change RCLike.re ⟪profile F, difference F U A (profile F)⟫_ℂ = _
    rw [L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) _ _)]
    apply integral_congr_ae
    filter_upwards [K_profile F U A hs] with x hx
    rw [hx, ← smul_eq_mul, inner_smul_right, RCLike.re_eq_complex_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact congrArg (gamma F U A x * ·) (norm_sq_eq_re_inner (𝕜 := ℂ) (profile F x)).symm
  have hc (a : ℝ) : (∫ x, a * ‖profile F x‖ ^ 2 ∂μ F) = a := by
    rw [integral_const_mul, ← norm_sq_integral, unit]
    ring
  rw [he]
  constructor
  · rw [← hc b]
    apply integral_mono_ae ((sq_integrable F _).const_mul b) (gamma_integrable F U A _)
    filter_upwards [ae_plus F] with x hx using
      mul_le_mul_of_nonneg_right (h x hx).1 (sq_nonneg _)
  · rw [← hc C]
    apply integral_mono_ae (gamma_integrable F U A _) ((sq_integrable F _).const_mul C)
    filter_upwards [ae_plus F] with x hx using
      mul_le_mul_of_nonneg_right (h x hx).2 (sq_nonneg _)

theorem K_profile_projection (hs : SymmetricReal F A) {r : ℝ}
    (h : ∀ x ∈ plus F, |gamma F U A x - gamma F U A 1| ≤ r) :
    ‖Coercivity.cut (profile F) (difference F U A (profile F))‖ ≤ r := by
  refine (Coercivity.cut_approx (unit F) _ (gamma F U A 1 : ℂ)).trans ?_
  refine le_trans ?_ (show r * ‖profile F‖ ≤ r by rw [unit, mul_one])
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (difference F U A (profile F)) ((gamma F U A 1 : ℂ) • profile F),
    Lp.coeFn_smul (gamma F U A 1 : ℂ) (profile F), K_profile F U A hs, ae_plus F]
    with x hsub hs' hm hx
  rw [hsub, Pi.sub_apply, hs', Pi.smul_apply, smul_eq_mul, hm, ← sub_mul,
    ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (h x hx) (norm_nonneg _)

/-- Lemma 2.3(iii). The small weight θ cancels when the projection is taken. -/
theorem K_inverse_profile {B c θ δ : ℝ} (hc : 0 < c) (hB : 0 ≤ B) (hθ : 0 < θ)
    (hK : ∀ f, c * ((1 + B) * Coercivity.form (Coercivity.cut (profile F)) f +
      θ * ‖f‖ ^ 2) ≤ Coercivity.form (difference F U A) f)
    (hr : ‖Coercivity.cut (profile F) (difference F U A (profile F))‖ ≤ δ * θ) :
    ∃ f, difference F U A f = profile F ∧ ‖f‖ ≤ 1 / (c * θ) ∧
      ‖Coercivity.cut (profile F) f‖ ≤ (1 / c ^ 2) * δ / (1 + B) := by
  have hb : 0 < c * θ := mul_pos hc hθ
  have hg : 0 < c * (1+B) := by positivity
  have hl (f : H F) : c * θ * ‖f‖ ^ 2 ≤ Coercivity.form (difference F U A) f := by
    refine le_trans ?_ (hK f)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (mul_nonneg (by linarith) (cut_nonneg F f))) hc.le
  have hgap : Coercivity.Gap (difference F U A) (innerSL ℂ (profile F)) (c * (1+B)) := by
    intro f hf
    change ⟪profile F, f⟫_ℂ = 0 at hf
    refine le_trans ?_ (hK f)
    have he : Coercivity.form (Coercivity.cut (profile F)) f = ‖f‖ ^ 2 := by
      rw [Coercivity.form, Coercivity.cut_apply, hf, zero_smul, sub_zero]
      exact (norm_sq_eq_re_inner (𝕜 := ℂ) f).symm
    rw [he, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg hθ.le (sq_nonneg _))) hc.le
  obtain ⟨f,hf,hn,hp⟩ := Coercivity.inverse_residual (unit F) hb hg hl hgap hr
  refine ⟨f,hf,hn,?_⟩
  apply hp.trans_eq
  have h1 : 0 < 1+B := by linarith
  field_simp

/-- The nonnegative representative of the pointwise absolute value. -/
def modulus (f : H F) : H F :=
  (show MemLp (fun x => (‖f x‖ : ℂ)) 2 (μ F) from (Lp.memLp f).norm.ofReal).toLp _

lemma modulus_ae (f : H F) : ⇑(modulus F f) =ᵐ[μ F] fun x => (‖f x‖ : ℂ) :=
  (show MemLp (fun x => (‖f x‖ : ℂ)) 2 (μ F) from (Lp.memLp f).norm.ofReal).coeFn_toLp

lemma edge_modulus (h : ∀ x ∈ plus F, ∀ y ∈ plus F, 0 ≤ (A.M (x,y)).re) (f : H F) :
    edge F A (modulus F f) ≤ᵐ[(μ F).prod (μ F)] edge F A f := by
  have ha : ∀ᵐ x ∂μ F, modulus F f x = (‖f x‖ : ℂ) ∧ 0 < F.φ x :=
    (modulus_ae F f).and ((ae_pos F).mono fun _ hx => hx.2)
  filter_upwards [ae_square F, Measure.quasiMeasurePreserving_fst.ae ha,
    Measure.quasiMeasurePreserving_snd.ae ha] with z hz hx hy
  apply mul_le_mul_of_nonneg_left _ (h _ hz.1 _ hz.2)
  apply pow_le_pow_left₀ (norm_nonneg _)
  have he := abs_norm_sub_norm_le ((F.φ z.2 : ℂ) * f z.1) ((F.φ z.1 : ℂ) * f z.2)
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hy.2.le,
    Real.norm_of_nonneg hx.2.le] at he
  rw [hx.1, hy.1, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  exact he

theorem dirichlet_modulus (hs : SymmetricReal F A)
    (h : ∀ x ∈ plus F, ∀ y ∈ plus F, 0 ≤ (A.M (x,y)).re) (f : H F) :
    Coercivity.form (difference F U A) (modulus F f) ≤
      Coercivity.form (difference F U A) f := by
  rw [dirichlet F U A hs, dirichlet F U A hs]
  apply add_le_add
  · exact div_le_div_of_nonneg_right
      (integral_mono_ae (edge_integrable F A hs _) (edge_integrable F A hs _)
        (edge_modulus F A h f)) (by norm_num)
  · apply le_of_eq
    apply integral_congr_ae
    filter_upwards [modulus_ae F f] with x hx
    simp [hx]

/-- Nonnegativity as a real-valued function, on a complex L² space. -/
def Nonnegative (f : H F) : Prop := ∀ᵐ x ∂μ F, 0 ≤ (f x).re ∧ (f x).im = 0

lemma modulus_inner {g : H F} (hg : Nonnegative F g) (f : H F) :
    (⟪f, g⟫_ℂ).re ≤ (⟪modulus F f, g⟫_ℂ).re := by
  change RCLike.re ⟪f, g⟫_ℂ ≤ RCLike.re ⟪modulus F f, g⟫_ℂ
  rw [L2.inner_def, L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) _ _),
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) _ _)]
  apply integral_mono_ae (L2.integrable_inner (𝕜 := ℂ) _ _).re
    (L2.integrable_inner (𝕜 := ℂ) _ _).re
  filter_upwards [modulus_ae F f, hg] with x hx hx'
  simp only [hx, RCLike.inner_apply, RCLike.re_eq_complex_re, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, hx'.2,
    zero_mul, sub_zero]
  exact mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hx'.1

lemma K_inverse_nonneg (hs : SymmetricReal F A)
    (h : ∀ x ∈ plus F, ∀ y ∈ plus F, 0 ≤ (A.M (x,y)).re)
    {b : ℝ} (hb : 0 < b) (hl : ∀ f, b * ‖f‖ ^ 2 ≤ Coercivity.form (difference F U A) f)
    {f : H F} (hf : Nonnegative F (difference F U A f)) : Nonnegative F f := by
  let K := difference F U A
  let m := modulus F f
  have hm : Coercivity.form K m ≤ Coercivity.form K f :=
    dirichlet_modulus F U A hs h f
  have he : Coercivity.form K f ≤ (⟪m, K f⟫_ℂ).re := modulus_inner F hf f
  have hs' := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (difference_selfAdjoint F U A (real_symmetry F A hs))
  have hfm : (⟪f, K m⟫_ℂ).re = (⟪m, K f⟫_ℂ).re := by
    rw [← show ⟪K f, m⟫_ℂ = ⟪f, K m⟫_ℂ from hs' _ _, ← inner_conj_symm, Complex.conj_re]
  have hx := hl (m-f)
  change b * ‖m-f‖ ^ 2 ≤ Coercivity.form K (m-f) at hx
  unfold Coercivity.form at hx hm he
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, Complex.sub_re,
    Complex.sub_re, Complex.sub_re, hfm] at hx
  have hzero : m = f := by
    by_contra hn
    linarith [mul_pos hb (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn)) 2)]
  rw [← hzero]
  filter_upwards [modulus_ae F f] with x hx'
  simp [m, hx']

lemma operator_real_nonneg (h : ∀ x ∈ plus F, ∀ y ∈ plus F, 0 ≤ (A.M (x,y)).re)
    {f : H F} (hf : Nonnegative F f) : ∀ᵐ x ∂μ F, 0 ≤ (operator F A f x).re := by
  filter_upwards [operator_ae F A f, ae_plus F, ae_pos F] with x ho hx hp
  rw [ho, mulProfile, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  apply mul_nonneg hp.2.le
  change 0 ≤ RCLike.re (row F A f x)
  rw [row, ← integral_re (row_integrable F A f hx)]
  apply integral_nonneg_of_ae
  filter_upwards [ae_plus F, ae_pos F, hf] with y hy hy' hf'
  simp only [mulProfile, RCLike.re_eq_complex_re, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, hf'.2, zero_mul, mul_zero, add_zero, sub_zero]
  exact mul_nonneg (h x hx y hy) (mul_nonneg hy'.2.le hf'.1)

/-- Lemma 2.3(iv). The modulus is a competitor with smaller Dirichlet form.
Strict positivity then forces the inverse image to equal its modulus. -/
theorem K_inverse_domination (hs : SymmetricReal F A)
    (h : ∀ x ∈ plus F, ∀ y ∈ plus F, 0 ≤ (A.M (x,y)).re)
    (hU : ∀ x ∈ plus F, 0 < U.value x)
    {b : ℝ} (hb : 0 < b) (hl : ∀ f, b * ‖f‖ ^ 2 ≤ Coercivity.form (difference F U A) f)
    {g : H F} (hg : Nonnegative F g) :
    ∃! f : H F, difference F U A f = g ∧ Nonnegative F f ∧
      ∀ᵐ x ∂μ F, 0 ≤ (g x).re / U.value x ∧ (g x).re / U.value x ≤ (f x).re := by
  obtain ⟨hinj,hsurj⟩ := ContinuousLinearMap.isUnit_iff_bijective.mp
    (Coercivity.unit_of_lower hb hl)
  obtain ⟨f,hf⟩ := hsurj g
  have hf' := K_inverse_nonneg F U A hs h hb hl (f := f) (by rwa [hf])
  refine ⟨f, ⟨hf, hf', ?_⟩, fun f' hf'' => hinj (hf''.1.trans hf.symm)⟩
  have he : ∀ᵐ x ∂μ F, g x = mult F U f x - operator F A f x := by
    rw [← hf]
    exact Lp.coeFn_sub _ _
  filter_upwards [he, mult_ae F U f, ae_plus F, hg, operator_real_nonneg F A h hf']
    with x hx hm hs' hg' ht
  have hu := hU x hs'
  refine ⟨div_nonneg hg'.1 hu.le, (div_le_iff₀ hu).mpr ?_⟩
  rw [hx, hm, Complex.sub_re, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re,
    zero_mul, sub_zero, mul_comm (U.value x)]
  exact sub_le_self _ ht

end Dirichlet

end Gsqg.Weighted

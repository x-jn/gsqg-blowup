module

public import Gsqg.KernelCutoff
public import Gsqg.GraphRemainder
public import Gsqg.GraphCouplingNorm

@[expose] public section

/-!
# Jet estimates for the cutoff difference in Proposition 3.16(c)

Only one derivative is needed in the vertical Leibniz formula. Horizontal
differentiation is charged by the joint weight before summing each block.
-/

open MeasureTheory Set Filter Finset
open scoped ENNReal
noncomputable section

namespace Gsqg.KernelJetCutoff

open KernelCutoff GraphLinear GraphFrequency GraphCoupling AnalyticGraph
  GraphLinearJet ModeIntegral GraphDerivative GraphSlots VerticalJet ModeCount
open KernelSeries (density)
open Wiener (joint horizontal sandwich starPow envelope)

variable {E : Set ℝ} [CompactSpace E] {μ : Measure ℝ} [SigmaFinite μ]
    {ρ : ℝ → ℝ} {d : ℝ} {j : ℕ}
    (P : GraphLinear.Data E) (v : Fin (j+2) → space μ P.L E)
    {D D' : Index (Fin (j+2)) → ℝ → C(E,ℂ)}
    {U U' : Fin (j+2) → Index (Fin (j+2)) → ℝ → C(E,ℂ)}
    {F G : ℝ → Jet E 1}

def cost (P : GraphLinear.Data E) (d : ℝ) (m : ℕ) :=
  ENNReal.ofReal (P.c * P.signed.supNorm E m * tail P.α d)

def fullCost (P : GraphLinear.Data E) (d : ℝ) :=
  3 * (cost P d 0 + cost P d 1)

def delta (D D' : Index (Fin (j+2)) → ℝ → C(E,ℂ)) (a : Index (Fin (j+2))) (k : ℝ) :=
  D a k - D' a k

theorem delta_bounds (hm : StripMeasure μ)
    (hd : 8 ≤ d) (hr : Measurable ρ) (hrb : ∀ t, ρ t ∈ Icc (0:ℝ) 1)
    (hrc : ∀ t, |t| ≤ 1/2 → ρ t = 1) (hP : P.χ = fun t => ρ (t/d))
    (h : Densities (family P v) μ D U)
    (h' : Densities (family (fullData P) v) μ D' U')
    (a : Index (Fin (j+2))) (ha : a ∈ through (Fin (j+2)) 1) :
    KernelCutoff.Bounds (m := fun _ => 1) (fun i => (v i).val) (fun i => a (some i))
      μ P.α P.c (P.signed.supNorm E (a none)) d
      (KernelProfile.Signed.multiplier P.p (a none)) (delta D D' a) := by
  obtain ⟨s,hs,_⟩ := GraphRemainder.select_zero ha
  have hr' := mem_through.mp ha
  have hfit := GraphTame.plain_fits (family P v) le_rfl
    (fun j => GraphSlots.of_full (space_graph P.scale (v j))) hs
  have hfit' : Fits (family (fullData P) v) μ a s :=
    ⟨hfit.card,hfit.order,hfit.free,hfit.weighted⟩
  have hB := all_bounds (family P v) hm hr' (h.plain a hr') hfit
    (P.signed.sup_le P.shape (a none))
  have hB' := all_bounds (family (fullData P) v) hm hr' (h'.plain a hr') hfit'
    (P.signed.sup_le P.shape (a none))
  let geom : KernelFubini.Geometry E (ModeLeibniz.plus P.ε) (ModeLeibniz.minus P.ε) :=
    KernelFubini.geometry_intervals P.signed.small.1 P.signed.small.2 rfl rfl P.shape
  have : Nonempty E := by
    refine ⟨⟨1,?_⟩⟩
    rw [P.shape]
    exact Or.inl ⟨by linarith [P.signed.small.1],by linarith [P.signed.small.1]⟩
  simp only [GraphFrequency.Bounds,family,hP] at hB
  exact difference (m := fun _ => 1) (fun i => (v i).val) (fun i => a (some i)) geom
    hfit.order P.scale hm hfit.card (fun i => (v i).property.1) hfit.free hfit.weighted
    P.small P.upper P.positive hd hr hrb hrc (P.signed.regular_multiplier _)
    (P.signed.sup_le P.shape _) (fun t ht => P.signed.supported_multiplier _ t (P.shape ▸ ht))
    hB hB'

theorem horizontal_product (hm : StripMeasure μ) (a : Index (Fin (j+2))) :
    Push.star μ (fun i t => ENNReal.ofReal ‖component E 1 (a (some i)) ((v i).val t)‖) *
        joint 1 0 P.L ≤ᵐ[μ]
      Push.star μ (fun i => density P.L (v i).val) := by
  have hx (i) := (component E 1 (a (some i))).continuous.comp_stronglyMeasurable
    (v i).property.1
  refine hm.frequency.weighted_star (fun i => (hx i).norm.measurable.ennreal_ofReal)
    (Wiener.measurable_joint ..) (ae_of_all _ fun k => ?_)
  refine (mul_le_mul_right (joint_sum P.scale k) _).trans ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun i _ => ?_
  simp only [KernelSeries.density,Wiener.joint,Wiener.analytic,zero_mul,Real.exp_zero,ENNReal.ofReal_one,
    one_mul,pow_one,ofReal_norm]
  exact mul_le_mul_left (eNorm_le_iff_norm_le.mpr (norm_component_le _ _ _ _)) _

theorem vertical_entry (hm : StripMeasure μ)
    (hd : 8 ≤ d) (hr : Measurable ρ) (hrb : ∀ t, ρ t ∈ Icc (0:ℝ) 1)
    (hrc : ∀ t, |t| ≤ 1/2 → ρ t = 1) (hP : P.χ = fun t => ρ (t/d))
    (h : Densities (family P v) μ D U)
    (h' : Densities (family (fullData P) v) μ D' U')
    (a : Index (Fin (j+2))) (ha : a ∈ through (Fin (j+2)) 1) :
    ∀ᵐ k ∂μ, ‖delta D D' a k‖ₑ * (1 + horizontal P.L k) ≤
      (cost P d 0 + cost P d 1) * 8^(j+2) *
        Push.star μ (fun i => density P.L (v i).val) k := by
  have hb := (delta_bounds P v hm hd hr hrb hrc hP h h' a ha).sup
  filter_upwards [hb,horizontal_product P v hm a] with k hk hw
  rw [← ofReal_norm]
  refine (mul_le_mul_left hk _).trans ?_
  rw [mul_assoc]
  apply mul_le_mul'
  · have hC : cost P d (a none) ≤ cost P d 0 + cost P d 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp
        ((ModeLeibniz.degree_le a none).trans (mem_through.mp ha)) with h|h
      · rw [h]; exact le_self_add
      · rw [h]; exact le_add_self
    refine le_trans ?_ (mul_le_mul_left hC _)
    rw [cost,← cost_factor]
    exact le_of_eq (congrArg ENNReal.ofReal (by ring))
  · simpa only [Pi.mul_apply,Wiener.joint,Wiener.analytic,zero_mul,Real.exp_zero,ENNReal.ofReal_one,
      one_mul,pow_one,KernelFubini.amplitude] using hw

theorem horizontal_bound (hm : StripMeasure μ)
    (hd : 8 ≤ d) (hr : Measurable ρ) (hrb : ∀ t, ρ t ∈ Icc (0:ℝ) 1)
    (hrc : ∀ t, |t| ≤ 1/2 → ρ t = 1) (hP : P.χ = fun t => ρ (t/d))
    (h : Densities (family P v) μ D U)
    (h' : Densities (family (fullData P) v) μ D' U')
    (hF : Realizes (family P v) μ D U F)
    (hG : Realizes (family (fullData P) v) μ D' U' G) :
    ∀ᵐ k ∂μ, density P.L (F-G) k ≤
      fullCost P d * ((j:ℝ≥0∞)+2)^2 * 8^(j+2) *
        Push.star μ (fun i => density P.L (v i).val) k := by
  let R := fun k => (cost P d 0 + cost P d 1) * 8^(j+2) *
    Push.star μ (fun i => density P.L (v i).val) k
  have hb : ∀ᵐ k ∂μ, ∀ a ∈ through (Fin (j+2)) 1, ‖delta D D' a k‖ₑ *
      (1+horizontal P.L k) ≤ R k :=
    (eventually_all_finset _).mpr (vertical_entry P v hm hd hr hrb hrc hP h h')
  have ht : ∀ᵐ k ∂μ, ∀ r ∈ Finset.range (1+1),
      component E 1 r ((F-G) k) = vertical r (delta D D') k := by
    refine (eventually_all_finset _).mpr fun r hr' => ?_
    have hl := Nat.le_of_lt_succ (mem_range.mp hr')
    filter_upwards [hF.plain r hl,hG.plain r hl] with k hk hk'
    rw [Pi.sub_apply,map_sub,hk,hk']
    simp only [vertical,linearCombination,delta,smul_sub,Finset.sum_sub_distrib]
  filter_upwards [hb,ht] with k hb ht
  rw [KernelSeries.density,GraphTame.eNorm_range]
  calc
    _ ≤ (∑ a ∈ through (Fin (j+2)) 1, (multiplicity a : ℝ≥0∞) * ‖delta D D' a k‖ₑ) *
        (1+horizontal P.L k) := by
      apply mul_le_mul_left
      rw [sum_through]
      apply Finset.sum_le_sum
      intro r hr'
      rw [ht r hr']
      exact GraphTame.term_vertical _ r k
    _ ≤ ∑ a ∈ through (Fin (j+2)) 1, (multiplicity a : ℝ≥0∞) * R k := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro a ha
      rw [mul_assoc]
      exact mul_le_mul_right (hb a ha) _
    _ = (↑(j+4 : ℕ) : ℝ≥0∞) * R k := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, sum_through]
      simp only [degree_mass, Fintype.card_fin, sum_range_succ, sum_range_zero, pow_zero, pow_one]
      congr 2
      omega
    _ ≤ (↑(3*(j+2)^2 : ℕ) : ℝ≥0∞) * R k :=
      mul_le_mul_left (Nat.cast_le.mpr (by nlinarith)) _
    _ = _ := by
      unfold R fullCost
      push_cast
      ring

/-- A single degree represented by a jet-valued coefficient, with the
inverse equality independent of the choice of free slots. -/
structure Represents (F : ℝ → Jet E 1) : Prop where
  integrable : Integrable F μ
  inverse : ∀ x (y : E), component E 1 0 (StarProduct.synth μ F x) y =
    GraphLinearJet.form P μ j x y v

theorem jet_unique (hm : StripMeasure μ) (h : Represents P v F)
    (h' : Realizes (family P v) μ D U G) : F =ᵐ[μ] G := by
  apply hm.injective h.integrable h'.integrable
  funext x
  have hE : E = domain P.ε := P.shape.trans (union_comm _ _)
  have hgeom : LocalPieces E ∧ UniqueDiffOn ℝ E := by
    rw [hE]
    exact domain_geometry P.signed.small.1 P.signed.small.2
  apply coord_zero_injective E 1 hgeom.1 hgeom.2
  apply ContinuousMap.ext
  intro y
  exact (h.inverse x y).trans ((form_eq P v x y).trans (h'.inverse x y).symm)

theorem jet_bound (hm : StripMeasure μ)
    (hd : 8 ≤ d) (hr : Measurable ρ) (hrb : ∀ t, ρ t ∈ Icc (0:ℝ) 1)
    (hrc : ∀ t, |t| ≤ 1/2 → ρ t = 1) (hP : P.χ = fun t => ρ (t/d))
    (hF : Represents P v F) (hG : Represents (fullData P) v G) :
    ∀ᵐ k ∂μ, density P.L (F-G) k ≤
      fullCost P d * ((j:ℝ≥0∞)+2)^2 * 8^(j+2) *
        Push.star μ (fun i => density P.L (v i).val) k := by
  obtain ⟨D,U,F',h,hF'⟩ := jet_exists (family P v) hm le_rfl
    (fun i => space_graph P.scale (v i))
  obtain ⟨D',U',G',h',hG'⟩ := jet_exists (family (fullData P) v) hm le_rfl
    (fun i => space_graph P.scale (v i))
  filter_upwards [jet_unique P v hm hF hF',jet_unique (fullData P) v hm hG hG',
      horizontal_bound P v hm hd hr hrb hrc hP h h' hF' hG'] with k hf hg hb
  simpa only [KernelSeries.density,Pi.sub_apply,hf,hg] using hb

theorem pair_bound (hm : StripMeasure μ)
    (hd : 8 ≤ d) (hr : Measurable ρ) (hrb : ∀ t, ρ t ∈ Icc (0:ℝ) 1)
    (hrc : ∀ t, |t| ≤ 1/2 → ρ t = 1) (hP : P.χ = fun t => ρ (t/d))
    (hF : Represents P v F) (hG : Represents (fullData P) v G)
    {σ g : ℝ → ℝ≥0∞} {i : Fin (j+2)} (hi : i ≠ 0)
    (hs : Measurable σ) (hg : Measurable g)
    (h₁ : ∀ t, sigma (v i).val t ≤ σ t)
    (hr' : ∀ l, l ≠ 0 → l ≠ i → ∀ t, sigma (v l).val t ≤ g t) :
    ∀ᵐ k ∂μ,
      sigma (F-G) k ≤ supCost P d * 8^(j+2) *
        sandwich μ σ (starPow μ g j) (sigma (v 0).val) k ∧
      tau P (F-G) k ≤ energyCost P d * 8^(j+2) *
        sandwich μ σ (starPow μ g j) (tau P (v 0).val) k := by
  obtain ⟨D,U,F',h,hF'⟩ := jet_exists (family P v) hm le_rfl
    (fun i => space_graph P.scale (v i))
  obtain ⟨D',U',G',h',hG'⟩ := jet_exists (family (fullData P) v) hm le_rfl
    (fun i => space_graph P.scale (v i))
  have hA := delta_bounds P v hm hd hr hrb hrc hP h h' 0 (mem_through.mpr (by simp))
  have hB := hA.energy (P.signed.profile_weight P.shape (Nat.zero_le 1)) 0
  have hf := hF'.plain 0 (by omega)
  have hh := hG'.plain 0 (by omega)
  rw [GraphRemainder.vertical_zero] at hf hh
  let A : Fin (j+2) → ℝ → Jet E 1 := fun i => (v i).val
  have hs' := sandwich_bound hm (measurable_sigma _ (v 0).property.1) hs hg hi
    (f := fun l t => ENNReal.ofReal ‖component E 1 0 (A l t)‖)
    (fun t => by rw [ofReal_norm]; exact le_rfl)
    (fun t => by rw [ofReal_norm]; exact h₁ t)
    (fun l hl hli t => by rw [ofReal_norm]; exact hr' l hl hli t)
  have he' := sandwich_bound hm (measurable_tau P _ (v 0).property.1) hs hg hi
    (f := fun l t => ENNReal.ofReal
      (KernelCutoff.cost (m := fun _ => 1) A (fun _ => 0) (phi P) 0 l t))
    (fun t => by rw [KernelCutoff.cost,ite_eq_left rfl]; exact le_rfl)
    (fun t => by rw [KernelCutoff.cost,ite_eq_right hi,ofReal_norm]; exact h₁ t)
    (fun l hl hli t => by rw [KernelCutoff.cost,ite_eq_right hl,ofReal_norm]; exact hr' l hl hli t)
  filter_upwards [jet_unique P v hm hF hF',jet_unique (fullData P) v hm hG hG',hf,hh,
    hA.sup,hB,hs',he'] with k ha hb h₁ h₂ hu hw h₃ h₄
  unfold sigma tau
  rw [Pi.sub_apply,ha,hb,map_sub,h₁,h₂,← ofReal_norm]
  refine ⟨hu.trans (mul_le_mul' ?_ h₃),hw.trans (mul_le_mul' ?_ h₄)⟩
  · rw [supCost,← cost_factor,Pi.zero_apply]
    exact le_of_eq (congrArg ENNReal.ofReal (by ring))
  · rw [energyCost,← cost_factor]
    exact le_of_eq (congrArg ENNReal.ofReal (by ring))

section Coupling

open GraphCouplingNorm (input)

variable (Z z : space μ P.L E)
  {F G : ℕ → ℝ → Jet E 1}

theorem coupling_term (hm : StripMeasure μ)
    (hd : 8 ≤ d) (hr : Measurable ρ) (hrb : ∀ t, ρ t ∈ Icc (0:ℝ) 1)
    (hrc : ∀ t, |t| ≤ 1/2 → ρ t = 1) (hP : P.χ = fun t => ρ (t/d))
    (hF : Represents P (input P Z z j) (F j))
    (hG : Represents (fullData P) (input P Z z j) (G j)) :
    ∀ᵐ k ∂μ, density P.L (GraphCouplingNorm.linear F j-GraphCouplingNorm.linear G j) k ≤
      fullCost P d * (((j:ℝ≥0∞)+2)^3 * 8^(j+2) *
        sandwich μ (density P.L Z.val) (starPow μ (density P.L Z.val) j)
          (density P.L z.val) k) := by
  have hZ := KernelSeries.measurable_density (show StronglyMeasurable Z.val from Z.property.1) P.L
  have hz := KernelSeries.measurable_density (show StronglyMeasurable z.val from z.property.1) P.L
  have hs := sandwich_bound hm hz hZ hZ (i := (1 : Fin (j+2))) (by simp)
    (f := fun i => density P.L (input P Z z j i).val)
    (fun t => by simp [GraphCouplingNorm.input]) (fun t => by simp [GraphCouplingNorm.input])
    (fun i hi _ t => by simp [GraphCouplingNorm.input,hi])
  filter_upwards [jet_bound P (input P Z z j) hm hd hr hrb hrc hP hF hG,hs] with k hk hs
  have h := hk.trans (mul_le_mul_right hs _)
  simp only [GraphCouplingNorm.linear,KernelSeries.density,Pi.sub_apply,← smul_sub]
  rw [eNorm_smul,← ofReal_norm ((j:ℝ)+2),Real.norm_of_nonneg (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_natCast,
    ENNReal.ofReal_ofNat,mul_assoc]
  refine (mul_le_mul_right h _).trans_eq ?_
  ring

/-- The first inequality in 3.16(c), with every norm replaced by ℓ₁. -/
theorem nl_N5_c_coupling_jet (hm : StripMeasure μ)
    (hd : 8 ≤ d) (hr : Measurable ρ) (hrb : ∀ t, ρ t ∈ Icc (0:ℝ) 1)
    (hrc : ∀ t, |t| ≤ 1/2 → ρ t = 1) (hP : P.χ = fun t => ρ (t/d))
    (hF : ∀ q, Represents P (input P Z z q) (F q))
    (hG : ∀ q, Represents (fullData P) (input P Z z q) (G q))
    (hF' : Wiener.Absolute μ (joint 1 0 P.L) (GraphCouplingNorm.linear F))
    (hG' : Wiener.Absolute μ (joint 1 0 P.L) (GraphCouplingNorm.linear G)) :
    ∀ᵐ k ∂μ, density P.L (fun t => (∑' q, GraphCouplingNorm.linear F q t) - ∑' q, GraphCouplingNorm.linear G q t) k ≤
      fullCost P d * GraphCouplingNorm.factor 3 *
        sandwich μ (density P.L Z.val) (envelope μ (density P.L Z.val))
          (density P.L z.val) k := by
  have h := GraphCouplingNorm.density_sum (F := fun j => GraphCouplingNorm.linear F j-GraphCouplingNorm.linear G j)
    hm 3 (fun j => coupling_term (F := F) (G := G) P Z z hm hd hr hrb hrc hP (hF j) (hG j))
  filter_upwards [h,hF'.ae_summable (one_le_joint 1 le_rfl P.L),
    hG'.ae_summable (one_le_joint 1 le_rfl P.L)] with k hk hf hg
  unfold KernelSeries.density at hk ⊢
  simp only [Pi.sub_apply] at hk
  rw [ENNReal.tsum_mul_right] at hk
  dsimp only
  rw [← hf.of_norm.tsum_sub hg.of_norm]
  exact (mul_le_mul_left eNorm_tsum_le_tsum_eNorm _).trans hk

/-- No input frequency condition is required on either real or complex
perturbations. Both cutoffs are represented and all three estimates
hold for the same coefficients. -/
theorem represented_coupling (hm : StripMeasure μ)
    (hd : 8 ≤ d) (hr : Measurable ρ) (hrb : ∀ t, ρ t ∈ Icc (0:ℝ) 1)
    (hrc : ∀ t, |t| ≤ 1/2 → ρ t = 1) (hP : P.χ = fun t => ρ (t/d))
    (hsmall : mass μ 1 0 P.L Z.val ≤ 1/32) :
    ∃ X Y : ℝ → Jet E 1, IsGraph μ 1 0 P.L X ∧ IsGraph μ 1 0 P.L Y ∧
      (∀ t (y : E), component E 1 0 (StarProduct.synth μ X t) y =
        ∑' j : ℕ, ((j:ℝ)+2) • GraphLinear.form P Z.val z.val μ j t y) ∧
      (∀ t (y : E), component E 1 0 (StarProduct.synth μ Y t) y =
        ∑' j : ℕ, ((j:ℝ)+2) • GraphLinear.form (fullData P) Z.val z.val μ j t y) ∧
      ∀ᵐ k ∂μ,
        sigma (X-Y) k ≤ supCost P d * GraphLinear.factor *
          sandwich μ (sigma Z.val) (envelope μ (sigma Z.val)) (sigma z.val) k ∧
        tau P (X-Y) k ≤ energyCost P d * GraphLinear.factor *
          sandwich μ (sigma Z.val) (envelope μ (sigma Z.val)) (tau P z.val) k ∧
        density P.L (X-Y) k ≤ fullCost P d * GraphCouplingNorm.factor 3 *
          sandwich μ (density P.L Z.val) (envelope μ (density P.L Z.val))
            (density P.L z.val) k := by
  obtain ⟨F,hFi,hF,hFa,hFX,_⟩ := GraphCouplingNorm.unweighted P Z z hm le_rfl hsmall
  obtain ⟨G,hGi,hG,hGa,hGY,_⟩ :=
    GraphCouplingNorm.unweighted (fullData P) Z z hm le_rfl hsmall
  obtain ⟨B,hB,_,hBe,_⟩ := GraphLinear.coupling P Z.val z.val hm le_rfl
    Z.property.1 z.property.1 hsmall z.property.2.1
  obtain ⟨C,hC,_,hCe,_⟩ := GraphLinear.coupling (fullData P) Z.val z.val hm le_rfl
    Z.property.1 z.property.1 hsmall z.property.2.1
  have hfb := GraphCouplingNorm.same_series P Z z hm le_rfl hFi hF hFa hB
  have hgc := GraphCouplingNorm.same_series (fullData P) Z z hm le_rfl hGi hG hGa hC
  have ht := nl_N5_c_coupling P Z.val z.val hm hd hr hrb hrc hP
    Z.property.1 z.property.1 hsmall z.property.2.1 hB hC
  have hu := nl_N5_c_coupling_jet P Z z hm hd hr hrb hrc hP (F := F) (G := G)
    (fun q => ⟨hFi q,fun t y => (hF q t y).trans
      (GraphCouplingNorm.input_form P Z z q t y).symm⟩)
    (fun q => ⟨hGi q,fun t y => (hG q t y).trans
      (GraphCouplingNorm.input_form (fullData P) Z z q t y).symm⟩) hFa hGa
  refine ⟨_,_,hFX,hGY,?_,?_,?_⟩
  · intro t y
    rw [← StarProduct.synth_map _ (hFX.integrable le_rfl),GraphInputs.synth_congr hfb,hBe]
  · intro t y
    rw [← StarProduct.synth_map _ (hGY.integrable le_rfl),GraphInputs.synth_congr hgc,hCe]
  · filter_upwards [ht,hu,hfb,hgc] with k hk hl h₁ h₂
    unfold sigma tau
    rw [Pi.sub_apply,map_sub,h₁,h₂]
    exact ⟨hk.1,hk.2,hl⟩

end Coupling

section Remainder

open GraphRemainder
open TameNorm (remainderInputs)

variable (x u w : space μ P.L E)
    {F G : ∀ j, terms j (Jet E 1)}

def compressed := sigma x.val + sigma u.val + sigma w.val

omit [SigmaFinite μ] in
theorem compressed_measurable : Measurable (compressed P x u w) :=
  ((measurable_sigma _ x.property.1).add
    (measurable_sigma _ u.property.1)).add (measurable_sigma _ w.property.1)

omit [SigmaFinite μ] in
theorem compressed_rest (i : Fin (j+2)) (b : Fin (j+1))
    (l : Fin (j+2)) (hl : l ≠ 0) (hl' : l ≠ b.succ) (t : ℝ) :
    sigma (remainderInputs x u w i b l).val t ≤ compressed P x u w t := by
  have hs (u : space μ P.L E) : sigma (x+u).val t ≤ sigma x.val t + sigma u.val t := by
    change ‖component E 1 0 (x.val t + u.val t)‖ₑ ≤ _
    rw [map_add]
    exact eNorm_add_le _ _
  simp only [compressed,Pi.add_apply]
  rcases TameNorm.remainder_other x u w i b hl hl' with h|h|h
  · rw [h]
    exact (hs u).trans le_self_add
  · rw [h,add_right_comm]
    exact (hs w).trans le_self_add
  · rw [h]
    exact le_self_add.trans le_self_add

theorem residual_entry (hm : StripMeasure μ)
    (hd : 8 ≤ d) (hr : Measurable ρ) (hrb : ∀ t, ρ t ∈ Icc (0:ℝ) 1)
    (hrc : ∀ t, |t| ≤ 1/2 → ρ t = 1) (hP : P.χ = fun t => ρ (t/d))
    (i : Fin (j+2)) (b : Fin (j+1))
    (hF : Child P x u w i b (F j i b)) (hG : Child (fullData P) x u w i b (G j i b)) :
    ∀ᵐ k ∂μ,
      sigma (F j i b - G j i b) k ≤ supCost P d * 8^(j+2) *
        sandwich μ (unweighted P u w) (starPow μ (compressed P x u w) j) (sigma (u-w).val) k ∧
      tau P (F j i b - G j i b) k ≤ energyCost P d * 8^(j+2) *
        sandwich μ (unweighted P u w) (starPow μ (compressed P x u w) j) (tau P (u-w).val) k ∧
      density P.L (F j i b - G j i b) k ≤ fullCost P d * ((j:ℝ≥0∞)+2)^2 * 8^(j+2) *
        sandwich μ (changes P u w) (starPow μ (envelopeInput P x u w) j)
          (density P.L (u-w).val) k := by
  let V := remainderInputs x u w i b
  have hf : Represents P V (F j i b) := ⟨hF.integ,hF.inverse⟩
  have hg : Represents (fullData P) V (G j i b) := ⟨hG.integ,hG.inverse⟩
  have h0 : (V 0).val = (u-w).val := congrArg Subtype.val (TameNorm.remainder_zero x u w i b)
  have ht := jet_bound P V hm hd hr hrb hrc hP hf hg
  obtain ⟨hσ,hδ⟩ := marked P x u w i b
  have hs := pair_bound P V hm hd hr hrb hrc hP hf hg b.succ_ne_zero
    (measurable_unweighted P u w) (compressed_measurable P x u w) hσ
    (compressed_rest P x u w i b)
  rw [h0] at hs
  have hp := sandwich_bound hm (KernelSeries.measurable_density (u-w).property.1 P.L)
    (measurable_changes P u w) (measurable_input P x u w) b.succ_ne_zero
    (f := fun l => density P.L (V l).val) (fun t => by rw [h0]) hδ (rest P x u w i b)
  filter_upwards [ht,hs,hp] with k h₁ h₂ h₃
  exact ⟨h₂.1,h₂.2,h₁.trans (mul_le_mul_right h₃ _)⟩

def subtract (F G : ∀ j, terms j (Jet E 1)) (j : ℕ) : terms j (Jet E 1) :=
  fun i b => F j i b - G j i b

theorem block_subtract (j : ℕ) (k : ℝ) :
    block (subtract F G j) k = block (F j) k - block (G j) k := by
  simp only [GraphRemainder.block,subtract,Pi.sub_apply,Finset.sum_sub_distrib]

/-- Compare the two remainders, with the actual perturbation in each
marked slot and no loss of derivatives. At w=0 the formula is the
second estimate of Proposition 3.16(c). -/
theorem nl_N5_c_remainder (hm : StripMeasure μ)
    (hd : 8 ≤ d) (hr : Measurable ρ) (hrb : ∀ t, ρ t ∈ Icc (0:ℝ) 1)
    (hrc : ∀ t, |t| ≤ 1/2 → ρ t = 1) (hP : P.χ = fun t => ρ (t/d))
    (hsmall : mass μ 1 0 P.L x.val + mass μ 1 0 P.L u.val + mass μ 1 0 P.L w.val ≤ 1/32)
    (hF : ∀ j i b, Child P x u w i b (F j i b))
    (hG : ∀ j i b, Child (fullData P) x u w i b (G j i b)) :
    ∀ᵐ k ∂μ,
      sigma (series F-series G) k ≤ supCost P d * polynomial 2 *
        sandwich μ (unweighted P u w) (envelope μ (compressed P x u w)) (sigma (u-w).val) k ∧
      tau P (series F-series G) k ≤ energyCost P d * polynomial 2 *
        sandwich μ (unweighted P u w) (envelope μ (compressed P x u w)) (tau P (u-w).val) k ∧
      density P.L (series F-series G) k ≤ fullCost P d * polynomial 4 *
        sandwich μ (changes P u w) (envelope μ (envelopeInput P x u w))
          (density P.L (u-w).val) k := by
  have hg := TameNorm.small_sum x.property.1.aestronglyMeasurable
    u.property.1.aestronglyMeasurable w.property.1.aestronglyMeasurable hsmall
  have h₁ := (total_absolute P x u w hm le_rfl hF hg).ae_summable (one_le_joint _ le_rfl _)
  have h₂ := (total_absolute (fullData P) x u w hm le_rfl hG hg).ae_summable
    (one_le_joint _ le_rfl _)
  have hs : ∀ᵐ k ∂μ, Summable (fun j => block (subtract F G j) k) := by
    filter_upwards [h₁,h₂] with k hF' hG'
    simp_rw [block_subtract]
    exact hF'.of_norm.sub hG'.of_norm
  have h (j : ℕ) i b := residual_entry P x u w (F := F) (G := G)
    hm hd hr hrb hrc hP i b (hF j i b) (hG j i b)
  let B := (component E 1 0).restrictScalars ℝ
  let V := (GraphLinear.energy P).comp B
  have hv (a : Jet E 1) : ‖V a‖ₑ = ENNReal.ofReal
      (ModeContinuity.weighted (phi P) (component E 1 0 a)) := energy_eNorm P _
  have hb := collected hm B (fun _ => 1) (F := subtract F G) (K := supCost P d) (d := 0)
    (σ := unweighted P u w) (g := compressed P x u w) (z := sigma (u-w).val)
    (fun j i b => by
      simp only [pow_zero,mul_one]
      exact (h j i b).mono (fun _ hk => hk.1))
  have he := collected hm V (fun _ => 1) (F := subtract F G) (K := energyCost P d) (d := 0)
    (σ := unweighted P u w) (g := compressed P x u w) (z := tau P (u-w).val)
    (fun j i b => by
      simp only [hv,pow_zero,mul_one]
      exact (h j i b).mono (fun _ hk => hk.2.1))
  let J := ContinuousLinearMap.id ℝ (Jet E 1)
  have ht := collected hm J (fun k => 1+horizontal P.L k) (F := subtract F G) (K := fullCost P d)
    (d := 2) (σ := changes P u w) (g := envelopeInput P x u w) (z := density P.L (u-w).val)
    (fun j i b => (h j i b).mono (fun _ hk => hk.2.2))
  filter_upwards [h₁,h₂,evaluated B _ hs hb,evaluated V _ hs he,evaluated J _ hs ht]
    with k hF' hG' hB hV hJ
  have heq : series (subtract F G) k = (series F-series G) k := by
    simp only [GraphRemainder.series,block_subtract,Pi.sub_apply]
    exact hF'.of_norm.tsum_sub hG'.of_norm
  rw [heq,mul_one] at hB
  rw [heq,mul_one,hv] at hV
  rw [heq] at hJ
  exact ⟨hB,hV,hJ⟩

/-- Apply the difference estimate to actual remainders from 3.11,
without any estimates as hypotheses. -/
theorem represented_remainder (hm : StripMeasure μ)
    (hd : 8 ≤ d) (hr : Measurable ρ) (hrb : ∀ t, ρ t ∈ Icc (0:ℝ) 1)
    (hrc : ∀ t, |t| ≤ 1/2 → ρ t = 1) (hP : P.χ = fun t => ρ (t/d))
    (hsmall : mass μ 1 0 P.L x.val + mass μ 1 0 P.L u.val ≤ 1/32) :
    ∃ X Y : ℝ → Jet E 1, IsGraph μ 1 0 P.L X ∧ IsGraph μ 1 0 P.L Y ∧
      (∀ t (y : E), HasSum (fun q => residualTerm P x u 0 q t y)
        (component E 1 0 (StarProduct.synth μ X t) y)) ∧
      (∀ t (y : E), HasSum (fun q => residualTerm (fullData P) x u 0 q t y)
        (component E 1 0 (StarProduct.synth μ Y t) y)) ∧
      ∀ᵐ k ∂μ,
        sigma (X-Y) k ≤ supCost P d * polynomial 2 *
          sandwich μ (sigma u.val) (envelope μ (sigma x.val + sigma u.val)) (sigma u.val) k ∧
        tau P (X-Y) k ≤ energyCost P d * polynomial 2 *
          sandwich μ (sigma u.val) (envelope μ (sigma x.val + sigma u.val)) (tau P u.val) k ∧
        density P.L (X-Y) k ≤ fullCost P d * polynomial 4 *
          sandwich μ (density P.L u.val)
            (envelope μ (density P.L x.val + density P.L u.val)) (density P.L u.val) k := by
  let w : space μ P.L E := 0
  choose F hF using fun (q : ℕ) (i : Fin (q+2)) (j : Fin (q+1)) => child P x u w i j hm
  choose G hG using fun (q : ℕ) (i : Fin (q+2)) (j : Fin (q+1)) =>
    child (fullData P) x u w i j hm
  have hz : w.val = 0 := rfl
  have h0 : ‖(0 : Jet E 1)‖ₑ = 0 := by rw [← ofReal_norm,norm_zero,ENNReal.ofReal_zero]
  have hs : mass μ 1 0 P.L x.val + mass μ 1 0 P.L u.val + mass μ 1 0 P.L w.val ≤ 1/32 := by
    simpa [hz,h0,AnalyticGraph.mass] using hsmall
  have hg := TameNorm.small_sum x.property.1.aestronglyMeasurable
    u.property.1.aestronglyMeasurable w.property.1.aestronglyMeasurable hs
  have ha := total_absolute P x u w hm le_rfl hF hg
  have hb := total_absolute (fullData P) x u w hm le_rfl hG hg
  refine ⟨series F,series G,KernelSeries.sum_graph ha le_rfl,KernelSeries.sum_graph hb le_rfl,
    inverse_series P x u w le_rfl hF ha,inverse_series (fullData P) x u w le_rfl hG hb,?_⟩
  have hσ : sigma w.val = 0 := by funext t; simp [hz,GraphLinear.sigma]
  have hδ : density P.L w.val = 0 := by funext t; simp [hz,h0,KernelSeries.density]
  have hu : u-w = u := sub_zero _
  simpa only [unweighted,compressed,changes,envelopeInput,hσ,hδ,hu,add_zero] using
    nl_N5_c_remainder P x u w hm hd hr hrb hrc hP hs hF hG

end Remainder

/-- At order zero the direction needs only an integrable, strongly
measurable C⁰ profile. There is no horizontal moment hypothesis. -/
theorem represented_coupling_zero (Z : space μ P.L E) (z : ℝ → Jet E 0)
    (hm : StripMeasure μ) (hd : 8 ≤ d)
    (hr : Measurable ρ) (hrb : ∀ t, ρ t ∈ Icc (0:ℝ) 1)
    (hrc : ∀ t, |t| ≤ 1/2 → ρ t = 1) (hP : P.χ = fun t => ρ (t/d))
    (hsmall : mass μ 1 0 P.L Z.val ≤ 1/32)
    (hz : StronglyMeasurable z) (hi : Integrable z μ) :
    ∃ X Y : ℝ → C(E,ℂ), Integrable X μ ∧ Integrable Y μ ∧
      (∀ t (y : E), StarProduct.synth μ X t y =
        ∑' j : ℕ, ((j:ℝ)+2) • GraphLinear.form P Z.val z μ j t y) ∧
      (∀ t (y : E), StarProduct.synth μ Y t y =
        ∑' j : ℕ, ((j:ℝ)+2) • GraphLinear.form (fullData P) Z.val z μ j t y) ∧
      ∀ᵐ k ∂μ,
        ‖X k-Y k‖ₑ ≤ supCost P d * GraphLinear.factor *
          sandwich μ (sigma Z.val) (envelope μ (sigma Z.val)) (sigma z) k ∧
        ENNReal.ofReal (ModeContinuity.weighted (phi P) (X k-Y k)) ≤
          energyCost P d * GraphLinear.factor *
            sandwich μ (sigma Z.val) (envelope μ (sigma Z.val)) (tau P z) k := by
  obtain ⟨B,hB,hb,hBe,_⟩ := GraphLinear.coupling P Z.val z hm le_rfl
    Z.property.1 hz hsmall hi
  obtain ⟨C,hC,hc,hCe,_⟩ := GraphLinear.coupling (fullData P) Z.val z hm le_rfl
    Z.property.1 hz hsmall hi
  exact ⟨_,_,hb.integrable (Wiener.analytic_ge_one le_rfl),
    hc.integrable (Wiener.analytic_ge_one le_rfl),hBe,hCe,
    nl_N5_c_coupling P Z.val z hm hd hr hrb hrc hP Z.property.1 hz hsmall hi hB hC⟩

end Gsqg.KernelJetCutoff

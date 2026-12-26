module

public import Gsqg.SourceCouplingRealizes

@[expose] public section

/-!
# Mixed internal source for the real strip

Keep both distinguished inputs of the mixed series. The slow graph is
measured without a time weight and the wave with a single factor of the
linear weight. The remaining copies of the wave, including its correction,
need only a small unweighted majorant. The output frequency moment is
paid from the horizontal derivative already present in the kernel bound.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Gsqg.GraphFront
namespace Gsqg.Plane.RealStrip.SourceQuadraticMixed

open Weighted (Front both)
open GraphLinear (Data)
open GraphLinearJet (space)
open SourceMajorant (Profile Scaled moment)
open SourceCoupling (Q TimeData atScale mixedCost residualCost normPath)
open Wiener (analytic bracket envelope star sandwich)
open KernelSeries (density)
open VerticalJet (Jet component)
open StarProduct (synth)
open Mixed (mixed)
open LateSpace (Params)
open Gsqg.SourceQuadraticWindows (Interval Coeff source real_control)
open Gsqg.SourceCouplingWindows (W B weight_pos second_pos)
open Gsqg.SourceCouplingWindows.Background.Both (extract extract_eq Bounds)
open Gsqg.LateSourceAggregate (Price)
open Gsqg.LateSourceScale (Realizes)
open SourceCutoff (Mass)
open StripLinearLow (tiny)

set_option maxHeartbeats 680000
set_option maxRecDepth 5600

variable {F : Front} {p : Params} {P P₀ : Data (both F)}
  {L : Interval p → ℝ} {X Z U : Profile} {D a b r : ℝ}

def cost (P : Data (both F)) (D : ℝ) : ℝ :=
  (ENNReal.ofReal D * (mixedCost P + residualCost P) * 2).toReal

theorem cost_nonneg (P : Data (both F)) (D : ℝ) : 0 ≤ cost P D :=
  ENNReal.toReal_nonneg

theorem cost_eq (P : Data (both F)) (D : ℝ) :
    ENNReal.ofReal (cost P D) = ENNReal.ofReal D * (mixedCost P + residualCost P) * 2 := by
  obtain ⟨h,h'⟩ := SourceCoupling.mixedCost_finite P
  exact ENNReal.ofReal_toReal (by finiteness)

def direct (X Z U : Profile) := sandwich mixed X (envelope mixed U) Z

def higher (X Z U : Profile) :=
  sandwich mixed (star mixed X Z) U (envelope mixed U)

def major (P : Data (both F)) (X Z U : Profile) : Profile := fun k =>
  mixedCost P * direct X Z U k + residualCost P * higher X Z U k

theorem measurable_major (P : Data (both F)) (X Z U : Profile) :
    Measurable (major P X Z U) :=
  (measurable_const.fun_mul (Wiener.measurable_sandwich ..)).add
    (measurable_const.fun_mul (Wiener.measurable_sandwich ..))

theorem major_bound (P : Data (both F))
    (hs : bracket mixed 0 U ≤ 1/32) :
    bracket mixed 0 (major P X Z U) ≤
      (mixedCost P + residualCost P) * (2 * bracket mixed 0 X * bracket mixed 0 Z) := by
  have hμ : GraphFrequency.StripMeasure mixed := Or.inl rfl
  have hc := GraphCoupling.conv hμ
  have hz := GraphCoupling.zero hμ
  have hd : Measurable (direct X Z U) := Wiener.measurable_sandwich ..
  have hh : Measurable (higher X Z U) := Wiener.measurable_sandwich ..
  have hu : bracket mixed 0 U ≤ 1 := hs.trans (by norm_num)
  change bracket mixed 0 ((fun k => mixedCost P * direct X Z U k) +
    (fun k => residualCost P * higher X Z U k)) ≤ _
  rw [TameNorm.bracket_add (measurable_const.fun_mul hd).aemeasurable
    (measurable_const.fun_mul hh).aemeasurable, Wiener.bracket_smul hd,
    Wiener.bracket_smul hh, add_mul]
  refine add_le_add (mul_le_mul_right (Wiener.bracket_sandwich hc hz le_rfl hs X Z) _)
    (mul_le_mul_right ?_ _)
  refine (Wiener.bracket_star hc le_rfl _ _).trans ?_
  refine (mul_le_mul' ((Wiener.bracket_star hc le_rfl _ _).trans
    ((mul_le_of_le_one_right' hu).trans (Wiener.bracket_star hc le_rfl _ _)))
    (Wiener.bracket_envelope hc hz le_rfl hs)).trans_eq ?_
  ac_rfl

/-- The extra wave in the higher terms uses the unweighted envelope.
The two free slots cost exactly the product of the two separate bounds. -/
theorem slice_bound {x z : space mixed P.L (both F)} {N : ℝ → Jet (both F) 1}
    {ρ w : ℝ} (hr : 0 ≤ ρ) (hs : bracket mixed 0 U ≤ 1/32)
    (hu : Scaled mixed ρ (density P.L x.val + density P.L z.val) 1 U)
    (hx : Scaled mixed ρ (density P.L x.val) 1 X)
    (hz : Scaled mixed ρ (density P.L z.val) (ENNReal.ofReal w) Z)
    (hi : Integrable N mixed)
    (he : ∀ l y, component (both F) 1 0 (synth mixed N l) y =
      Q P (x+z) l y - Q P x l y - Q P z l y) :
    ∀ᵐ k ∂mixed, analytic ρ k * density P.L N k ≤ ENNReal.ofReal w * major P X Z U k := by
  have hμ : GraphFrequency.StripMeasure mixed := Or.inl rfl
  have hsmall : GraphDirectional.size P x + GraphDirectional.size P z ≤ 1/32 := by
    refine (add_le_add (AnalyticGraph.mass_mono le_rfl hr mixed P.L x.val)
      (AnalyticGraph.mass_mono le_rfl hr mixed P.L z.val)).trans ?_
    rw [← KernelSeries.bracket_density x.property.1.aestronglyMeasurable,
      ← KernelSeries.bracket_density z.property.1.aestronglyMeasurable,
      ← TameNorm.bracket_add hx.left.aemeasurable hz.left.aemeasurable]
    exact (SourceQuadratic.same_time hu).trans hs
  obtain ⟨Y,hY⟩ := SourceCoupling.interaction hμ hsmall
  let φ := GraphLinearJet.family P (fun _ : Fin (0+2) => (0 : space mixed P.L (both F)))
  have eq := BackgroundRemainder.jet_unique hμ φ.pieces φ.unique hi hY.integrable
    (fun l y => (he l y).trans (hY.evaluates l y).symm)
  have h₁ : Scaled mixed ρ (density P.L x.val) 1 U :=
    hu.mono hx.left hu.right (Eventually.of_forall fun _ => by rw [Pi.add_apply]; exact le_self_add)
      (Eventually.of_forall fun _ => le_rfl)
  have h₂ : Scaled mixed ρ (density P.L z.val) 1 U :=
    hu.mono hz.left hu.right (Eventually.of_forall fun _ => by rw [Pi.add_apply]; exact le_add_self)
      (Eventually.of_forall fun _ => le_rfl)
  have hd := (hx.three (h₁.series hμ hr) hz hμ hr).bound
  have hh := ((hx.conv hz hμ hr).three h₂ (hu.series hμ hr) hμ hr).bound
  filter_upwards [eq,hY.estimate,hd,hh] with k hk hy hd hh
  have heq : density P.L N k = density P.L Y k := by rw [density,density,hk]
  rw [heq]
  refine (mul_le_mul_right hy _).trans ?_
  simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,one_mul,mul_one] at hd hh
  unfold major direct higher
  rw [mul_add,mul_add (ENNReal.ofReal w),mul_left_comm (analytic ρ k),
    mul_left_comm (analytic ρ k),mul_left_comm (ENNReal.ofReal w),
    mul_left_comm (ENNReal.ofReal w)]
  exact add_le_add (mul_le_mul_right hd _) (mul_le_mul_right hh _)

/-!
# The four linear estimates for the mixed source

Estimate the integral of the supremum at each mixed frequency before
discarding the zero output atom. The same measurable control works on
both closed windows. Only the late normalization loses the square root
of the exterior scale.
-/

theorem same_cost (hα : P.α = P₀.α) (hc : P.c = P₀.c)
    (hε : P.ε = P₀.ε) (hp : P.p = P₀.p) (D : ℝ) :
    cost P D = cost P₀ D := by
  cases P
  cases P₀
  simp only at hα hc hε hp
  subst_vars
  rfl

def cross (d : TimeData mixed P L) : Gsqg.LateSourceScale.Field F p := fun s x y =>
  let K := atScale P (L s) (d.nonneg s)
  Q K (d.x s + d.z s) x y - Q K (d.x s) x y - Q K (d.z s) x y

def control (N : Coeff F p) : Profile :=
  SourceQuadratic.weightedSup (fun s : Interval p => W p s) (fun s : Interval p => p.ρ s) (normPath N)

theorem measurable_control {N : Coeff F p}
    (hi : ∀ s : Interval p, Integrable (fun k => N k s) mixed) :
    AEMeasurable (control N) mixed := by
  obtain ⟨d,hd⟩ := Push.countable_weights (fun s : Interval p => (W p s)⁻¹)
    (fun s : Interval p => p.ρ s)
  unfold control SourceQuadratic.weightedSup
  simp_rw [hd]
  refine AEMeasurable.iSup fun i => ?_
  exact (hi (d i)).norm.aemeasurable.ennreal_ofReal.fun_mul
    (show Continuous (Push.radiusWeight (W p (d i))⁻¹ (p.ρ (d i))) by
      unfold Push.radiusWeight; exact ENNReal.continuous_ofReal.comp (by fun_prop)).aemeasurable

theorem control_point {N : Coeff F p} {k : ℝ} {g : ℝ}
    (s : Interval p) (hg : 0 ≤ g) (he : control N k = ENNReal.ofReal g) :
    Real.exp (p.ρ s * |k|) * ‖N k s‖ ≤ W p s * g := by
  have hw := weight_pos p s
  have hh := le_iSup (fun t : Interval p => ENNReal.ofReal (normPath N k t) *
    Push.radiusWeight (W p t)⁻¹ (p.ρ t) k) s
  change ENNReal.ofReal ‖N k s‖ * _ ≤ control N k at hh
  rw [he,Push.radiusWeight,← ENNReal.ofReal_mul (norm_nonneg _)] at hh
  have h := (ENNReal.ofReal_le_ofReal_iff hg).mp hh
  rw [show ‖N k s‖ * ((W p s)⁻¹ * Real.exp (p.ρ s * |k|)) =
      (Real.exp (p.ρ s * |k|) * ‖N k s‖) / W p s by rw [div_eq_mul_inv]; ring,
    div_le_iff₀ hw] at h
  exact h.trans_eq (mul_comm ..)

theorem control_bound (d : TimeData mixed P L) {N : Coeff F p}
    (hD : 1 ≤ D) (hl : ∀ s, 1 ≤ D * L s)
    (ha : 0 ≤ a)
    (hX : bracket mixed 0 X ≤ ENNReal.ofReal a)
    (hZ : bracket mixed 0 Z ≤ ENNReal.ofReal b)
    (hs : bracket mixed 0 U ≤ 1/32)
    (hu : ∀ s : Interval p, Scaled mixed (p.ρ s) (d.envelope s) 1 U)
    (hx : ∀ s : Interval p, Scaled mixed (p.ρ s) (density (L s) (d.x s).val) 1 X)
    (hz : ∀ s : Interval p, Scaled mixed (p.ρ s) (density (L s) (d.z s).val) (ENNReal.ofReal (W p s)) Z)
    (hi : ∀ s : Interval p, Integrable (fun k => N k s) mixed)
    (he : ∀ s x y, component (both F) 1 0 (synth mixed (fun k => N k s) x) y =
      cross d s x y) :
    moment mixed (control N) ≤ ENNReal.ofReal (cost P D * a * b) := by
  have hM := measurable_major P X Z U
  refine (SourceQuadratic.sup_bound (μ := mixed) (fun s : Interval p => W p s)
    (fun s : Interval p => p.ρ s) (normPath N) (fun k => ENNReal.ofReal D * major P X Z U k)
    (measurable_const.fun_mul hM) ?_).trans ?_
  · intro s
    have hr : 0 ≤ p.ρ s := (p.radius s ⟨p.ha.1.trans s.property.1,s.property.2⟩).1
    have h := slice_bound (P := atScale P (L s) (d.nonneg s)) (x := d.x s) (z := d.z s)
      (N := fun k => N k s)
      hr hs (hu s) (hx s) (hz s) (hi s) (he s)
    filter_upwards [h] with k hk
    have h' : analytic (p.ρ s) k * density (L s) (fun k => N k s) k ≤
        ENNReal.ofReal (W p s) * major P X Z U k := hk
    rw [← mul_one (ENNReal.ofReal D)]
    refine SourceQuadratic.normalize (d.nonneg s) hD (hl s) (weight_pos p s) ?_
    change analytic (p.ρ s) k * (ENNReal.ofReal ‖N k s‖ * _) ≤ _
    rw [ofReal_norm,mul_one]
    exact h'
  have hc := cost_nonneg P D
  rw [Wiener.bracket_smul hM, ENNReal.ofReal_mul (mul_nonneg hc ha),
    ENNReal.ofReal_mul hc, cost_eq]
  refine (mul_le_mul_right ((major_bound P hs).trans
    (mul_le_mul_right (mul_le_mul' (mul_le_mul_right hX _) hZ) _)) _).trans_eq ?_
  ac_rfl

/-- The first time window includes the join. At the join the late weight
can be as large as twice the early weight. -/
theorem price_weight {N : Coeff F p} {g : ℝ → ℝ}
    (hg : Mass g r)
    (he : ∀ᵐ k ∂mixed, k ≠ 0 → ∀ s : Interval p,
      Real.exp (p.ρ s * |k|) * ‖N k s‖ ≤ W p s * g k)
    (hj : -p.T ∈ Icc p.a 0) (hμ : p.μ ≤ 1) (lam : ℝ → ℝ) :
    Price p lam (source N) (2*(tiny p.L)⁻¹*r) (2*r) := by
  have hδ : 0 < tiny p.L := Real.exp_pos _
  have h₀ := hg.scale (by norm_num : (0:ℝ) ≤ 2)
  have h₁ := hg.scale (by positivity : 0 ≤ (tiny p.L)⁻¹)
  have h₂ := hg.scale (by positivity : 0 ≤ 2*(tiny p.L)⁻¹)
  have hs (s : ℝ) (i : ℕ) :
      1 ≤ StripLinearLow.slot p.Q p.μ p.T p.h p.r₀ p.n₇ i s := by
    have hp := p.w.pos
    have hq := zero_lt_one.trans_le p.w.large
    have hs := EvolutionFrozen.radius_pos p.w.amp p.h s
    have ht := EvolutionFrozen.radius_pos p.w.amp p.h (-p.T)
    unfold StripLinearLow.slot
    rw [← inv_pow]
    exact (one_le_pow₀ ((one_le_inv₀ hp).mpr hμ)).trans (le_add_of_nonneg_right (by positivity))
  have hl : ∀ᵐ k ∂mixed, k ≠ 0 → ∀ s ∈ Icc (-p.T) 0,
      Real.exp (p.ρ s * |k|) * ‖extract N k s‖ ≤ B p s * ((tiny p.L)⁻¹ * g k) := by
    filter_upwards [he] with k hk
    intro hn s ht
    have ht' : s ∈ Icc p.a 0 := ⟨hj.1.trans ht.1,ht.2⟩
    rw [extract_eq N k ht',← mul_assoc]
    refine (hk hn ⟨s,ht'⟩).trans (mul_le_mul_of_nonneg_right ?_ (hg.pos k))
    rw [← div_eq_mul_inv,le_div_iff₀ hδ,mul_comm]
    exact le_add_of_nonneg_left (sq_nonneg (W p s))
  have h : Bounds p N (fun k => (2*(tiny p.L)⁻¹)*g k) (fun k => (tiny p.L)⁻¹*g k)
      (fun k => 2*g k) := by
    refine ⟨⟨h₂.zero,h₁.zero,h₀.zero⟩,fun k => ⟨h₂.pos k,h₁.pos k,h₀.pos k⟩,?_,?_,?_⟩
    · filter_upwards [he] with k hk
      intro hn s ht
      have ht' : s ∈ Icc p.a 0 := ⟨ht.1,ht.2.trans hj.2⟩
      rw [extract_eq N k ht']
      refine (hk hn ⟨s,ht'⟩).trans ?_
      exact (mul_le_mul_of_nonneg_right (p.w.high ht.2) (hg.pos k)).trans_eq (by ring)
    · filter_upwards [hl] with k hk
      intro hn s ht
      refine (mul_le_mul_of_nonneg_left (SourceCutoff.weighted_le _) (Real.exp_pos _).le).trans ?_
      rw [mul_left_comm]
      exact (mul_le_mul_of_nonneg_left (hk hn s ht) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
    · intro i
      filter_upwards [hl] with k hk
      intro hn s ht
      refine (mul_le_mul_of_nonneg_left (VerticalJet.norm_coord_le _ _ i _) (Real.exp_pos _).le).trans
        ((hk hn s ht).trans ?_)
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (second_pos p s).le (hs s i)) (h₁.pos k)
  have hr : 0 ≤ r := by
    refine le_trans ?_ hg.price
    exact integral_nonneg fun k => mul_nonneg (by positivity : 0 ≤ 1+|k|) (hg.pos k)
  have hj' := Gsqg.LateSourceAggregate.raise h₁
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity : 0 ≤ (tiny p.L)⁻¹)
      (by norm_num : (1:ℝ) ≤ 2)) hr)
  exact Gsqg.LateSourceAggregate.price_regular (h.aggregate lam) h₂ hj' hj' h₀

/-- Quantitative comparison with zero exterior fields. No second
horizontal moment of the correction is used. -/
theorem mixed_path (d : TimeData mixed P L)
    (hD : 1 ≤ D) (hl : ∀ s, 1 ≤ D * L s)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hX : bracket mixed 0 X ≤ ENNReal.ofReal a)
    (hZ : bracket mixed 0 Z ≤ ENNReal.ofReal b)
    (hs : bracket mixed 0 U ≤ 1/32)
    (hu : ∀ s : Interval p, Scaled mixed (p.ρ s) (d.envelope s) 1 U)
    (hx : ∀ s : Interval p, Scaled mixed (p.ρ s) (density (L s) (d.x s).val) 1 X)
    (hz : ∀ s : Interval p, Scaled mixed (p.ρ s) (density (L s) (d.z s).val) (ENNReal.ofReal (W p s)) Z)
    (hj : -p.T ∈ Icc p.a 0) (hμ : p.μ ≤ 1) (lam : ℝ → ℝ) :
    ∃ N : Gsqg.LateSourceAggregate.Source F, Realizes p N (cross d) ∧
      Price p lam N (2*(tiny p.L)⁻¹*(cost P D*a*b)) (2*(cost P D*a*b)) := by
  have hr (s : Interval p) : 0 ≤ p.ρ s :=
    (p.radius s ⟨p.ha.1.trans s.property.1,s.property.2⟩).1
  obtain ⟨N,_,hi,he⟩ := d.exists_cross (R := fun s : Interval p => p.ρ s) (Or.inl rfl) hr hs hu
  have h := control_bound d (N := N) hD hl ha hX hZ hs hu hx hz hi he
  have hc := cost_nonneg P D
  obtain ⟨g,hg,hg'⟩ := real_control (by positivity) (measurable_control (N := N) hi) h
  refine ⟨source N,Gsqg.SourceCouplingRealizes.project (b := N) hi he,
    price_weight (N := N) hg ?_ hj hμ lam⟩
  filter_upwards [hg'] with k hk
  exact fun hn s => control_point s (hg.pos k) (hk hn)

end Gsqg.Plane.RealStrip.SourceQuadraticMixed

module

public import Gsqg.GraphDirectional
public import Gsqg.SourceMajorant
public import Gsqg.GraphCouplingVertical
public import Gsqg.BackgroundRemainder

@[expose] public section

/-!
# The first coupling and the slow–wave interaction in Lemma 5.8

The leading contribution consists of two translations, on the entire
mixed spectrum or on the first lattice. The remaining terms have
time-independent majorants with a first horizontal moment.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Gsqg.SourceCoupling
open GraphFrequency Mixed SourceMajorant VerticalJet
open Wiener (analytic star sandwich envelope measurable_analytic measurable_star
  measurable_envelope measurable_sandwich)

variable {μ : Measure ℝ} {ρ : ℝ} {f g u v : Profile} {a b c : ℝ≥0∞}

def point (x : ℝ) : Profile := ({x} : Set ℝ).indicator 1

def fundamental := point 1 + point (-1)

theorem point_measurable (x : ℝ) : Measurable (point x) :=
  measurable_const.indicator (measurableSet_singleton _)

theorem fundamental_measurable : Measurable fundamental :=
  (point_measurable _).add (point_measurable _)

theorem translate (hm : StripMeasure μ) (i : ℤ) (h : Profile) :
    (∫⁻ x, h (x - i) ∂μ) = ∫⁻ x, h x ∂μ := by
  rcases hm with rfl|⟨N,hN,rfl⟩
  · rw [mixed,lintegral_add_measure,lintegral_add_measure]
    have h₁ : (∫⁻ x : ℝ, h (x-i)) = ∫⁻ x, h x := by
      simp_rw [sub_eq_add_neg]
      exact lintegral_add_right_eq_self _ _
    rw [h₁]
    exact congrArg (_ + ·) (ae_atoms_iff.mp
      (ComplexStar.atomic_shift integers (by simp)) i h)
  · have hi : firstGrid N hN (i*N) = i := by
      simp [firstGrid_apply,div_eq_mul_inv,hN.ne']
    conv_lhs => arg 2; ext x; rw [← hi]
    exact ae_atoms_iff.mp (ComplexStar.atomic_shift (firstGrid N hN)
      (by simp [add_div])) (i*N) h

theorem unit_mass (hm : StripMeasure μ) (i : ℤ) : μ {(i:ℝ)} = 1 := by
  rcases hm with rfl|⟨N,hN,rfl⟩
  · exact mixed_singleton i
  · have hi : firstGrid N hN (i*N) = i := by
      simp [firstGrid_apply,div_eq_mul_inv,hN.ne']
    rw [← hi]
    exact atoms_singleton _ _

variable [SigmaFinite μ]

theorem unit_shift (hm : StripMeasure μ) (i : ℤ) (hf : Measurable f) :
    star μ (point i) f =ᵐ[μ] fun x => f (x-i) := by
  have hf' : Measurable fun x : ℝ => f (x-i) := hf.comp (measurable_id.sub measurable_const)
  apply (withDensity_eq_iff_of_sigmaFinite (measurable_star _ _ _).aemeasurable
    hf'.aemeasurable).mp
  rw [Wiener.star_spec (GraphCoupling.conv hm),point,withDensity_indicator_one
    (measurableSet_singleton _),Measure.restrict_singleton,unit_mass hm,one_smul]
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have hg' : Measurable fun y : ℝ => g ((i:ℝ) + y) := hg.comp (measurable_const.add measurable_id)
  rw [Measure.lintegral_conv hg,lintegral_dirac,
    lintegral_withDensity_eq_lintegral_mul _ hf hg',
    lintegral_withDensity_eq_lintegral_mul _ hf' hg]
  conv_lhs => rw [← translate hm i]
  simp only [Pi.mul_apply,add_comm (i:ℝ),sub_add_cancel]

theorem both_shifts (hm : StripMeasure μ) (hf : Measurable f) :
    star μ fundamental f =ᵐ[μ] fun k => f (k-1) + f (k+1) := by
  refine (SourceMajorant.star_add hm (point_measurable _) _ _).trans ?_
  have ha := unit_shift hm 1 hf
  have hb := unit_shift hm (-1) hf
  norm_num only [Int.cast_one,Int.cast_neg,sub_neg_eq_add] at ha hb
  exact ha.add hb

theorem separated (hm : StripMeasure μ) (hρ : 0 ≤ ρ)
    (h : Scaled μ ρ f 1 (a • fundamental + b • u))
    (hu : Measurable u) (hz : Scaled μ ρ g c v) :
    ∀ᵐ k ∂μ, analytic ρ k * star μ f g k ≤
      a*c * (v (k-1)+v (k+1)) + b*c * star μ u v k := by
  have hs := (h.conv hz hm hρ).bound
  have h₁ := star_both hm fundamental_measurable hz.right a 1
  have h₂ := star_both hm hu hz.right b 1
  rw [one_smul,mul_one] at h₁ h₂
  rw [one_mul] at hs
  filter_upwards [hs,SourceMajorant.star_add (f := a • fundamental) hm
    (measurable_const.fun_mul fundamental_measurable :
      Measurable (a • fundamental)) (b • u) v,h₁,h₂,both_shifts hm hz.right] with k hk he hi hj hh
  apply hk.trans_eq
  simp only [Pi.smul_apply,smul_eq_mul,he,Pi.add_apply,hi,hj,hh]
  ring

omit [SigmaFinite μ] in
theorem fundamental_atom (hm : StripMeasure μ) (i : ℤ)
    (he : moment μ f ≤ a) : f i ≤ a := by
  have hi := setLIntegral_le_lintegral (s := {(i:ℝ)}) (μ := μ)
    (f := fun k : ℝ => (1+‖k‖ₑ) * f k)
  rw [lintegral_singleton,unit_mass hm,mul_one,add_mul,one_mul] at hi
  exact le_self_add.trans (hi.trans he)

omit [SigmaFinite μ] in
theorem fundamental_bound (hm : StripMeasure μ)
    (he : moment μ f ≤ a) (hr : ∀ k, k ≠ 1 → k ≠ -1 → f k = 0) :
    f ≤ a • fundamental := by
  intro k
  by_cases h : k = 1
  · simpa [h,fundamental,point,Pi.single_apply,show (1:ℝ) ≠ -1 by norm_num,
      show (-1:ℝ) ≠ 1 by norm_num] using fundamental_atom hm 1 he
  by_cases j : k = -1
  · simpa [j,fundamental,point,Pi.single_apply,show (1:ℝ) ≠ -1 by norm_num,
      show (-1:ℝ) ≠ 1 by norm_num] using fundamental_atom hm (-1) he
  rw [hr k h j]
  exact zero_le

variable {E : Set ℝ} [CompactSpace E]
open GraphLinear (sigma tau ell Data)
open KernelSeries (density)

def value (z : ℝ → Jet E 1) (i : ℕ) (k : ℝ) := ‖component E 1 i (z k)‖ₑ

omit [SigmaFinite μ] in
theorem jet_value (z : ℝ → Jet E 1) (k : ℝ) :
    ‖z k‖ₑ = value z 0 k + value z 1 k := by
  rw [← ofReal_norm,← GraphCoupling.ell_one,ENNReal.ofReal_add (by positivity)
    (by positivity),ofReal_norm,ofReal_norm]
  rfl

omit [SigmaFinite μ] in
theorem jet_bound (z : ℝ → Jet E 1) (L : ℝ) (k : ℝ) :
    sigma z k ≤ ‖z k‖ₑ ∧ ‖z k‖ₑ ≤ density L z k := by
  constructor
  · rw [jet_value]
    exact le_self_add
  · rw [density,mul_add,mul_one]
    exact le_self_add

omit [SigmaFinite μ] in
theorem scaled_add {x y : ℝ → Jet E 1} {L : ℝ}
    (hx : StronglyMeasurable x) (hy : StronglyMeasurable y)
    (ha : Scaled μ ρ (density L x) a f) (hb : Scaled μ ρ (density L y) b g) :
    Scaled μ ρ (density L (x+y)) 1 (a • f + b • g) := by
  refine (ha.add hb).mono (KernelSeries.measurable_density (hx.add hy) _) (ha.add hb).right
    (Eventually.of_forall fun k => ?_) (Eventually.of_forall fun _ => le_rfl)
  simp only [Pi.add_apply,density,← add_mul]
  exact mul_le_mul_left (eNorm_add_le _ _) _

variable (P : Data E)
open GraphCouplingVertical (OutputJet)
open GraphCouplingNorm (linear)
open AnalyticGraph (mass)

def K₀ := GraphLinear.supConstant P * GraphLinear.factor
def K₁ := 2 * GraphCouplingVertical.constant P * GraphCouplingNorm.factor 2
def H := GraphLinear.energyConstant P * (2 * 8^2)
def D := GraphLinear.energyConstant P * GraphLinear.factor * 16

theorem finite_constants : K₀ P < ⊤ ∧ K₁ P < ⊤ ∧ H P < ⊤ ∧ D P < ⊤ :=
  ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top GraphLinear.factor_lt,
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) (GraphCouplingVertical.constant_lt P))
      (GraphCouplingNorm.finite 2),
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by norm_num),
    (GraphLinear.finite_constants P).2⟩

def series (G : ℕ → ℝ → Jet E 1) (k : ℝ) := ∑' q, linear G q k

variable (x z : GraphLinearJet.space μ P.L E)

structure Coefficients (G : ℕ → ℝ → Jet E 1) : Prop where
  terms : ∀ q, OutputJet P μ x.val z.val q (G q)
  summable : Wiener.Absolute μ (analytic 0) (linear G)
  energy : ∀ᵐ k ∂μ, tau P (series G) k ≤
    H P * star μ (sigma x.val) (tau P z.val) k + D P *
      sandwich μ (star μ (sigma x.val) (ell P x.val))
        (envelope μ (ell P x.val)) (tau P z.val) k
  zero : ∀ᵐ k ∂μ, value (series G) 0 k ≤ K₀ P *
    sandwich μ (sigma x.val) (envelope μ (ell P x.val)) (value z.val 0) k
  one : ∀ᵐ k ∂μ, value (series G) 1 k ≤ K₁ P *
    (sandwich μ (sigma x.val) (envelope μ (ell P x.val)) (value z.val 1) k +
     sandwich μ (fun t => ‖x.val t‖ₑ) (envelope μ (ell P x.val)) (value z.val 0) k)

theorem coefficients (hm : StripMeasure μ) (hs : mass μ 1 0 P.L x.val ≤ 1/32) :
    ∃ G, Coefficients P x z G := by
  have hx : StronglyMeasurable x.val := x.property.1
  have hz : StronglyMeasurable z.val := z.property.1
  have hi : Integrable z.val μ := z.property.2.1
  obtain ⟨G,hG,hS⟩ := GraphVerticalSum.resolve P hx hz hm hs hi
  obtain ⟨F,hF,hA,_,h₀,he⟩ := GraphLinear.coupling P x.val z.val hm le_rfl hx hz hs hi
  have hid : (fun k => component E 1 0 (series G k)) =ᵐ[μ]
      fun k => ∑' q, GraphLinear.linear F q k := by
    filter_upwards [hS.ae_summable (Wiener.analytic_ge_one (le_refl 0)),
      ae_all_iff.mpr fun q => GraphCouplingNorm.same_density P x z hm
        (hG q).integrable (hG q).inverse (hF q)] with k hk hq
    rw [series,(component E 1 0).map_tsum hk.of_norm]
    refine tsum_congr fun q => ?_
    rw [linear,GraphLinear.linear,GraphVerticalSum.component_smul,hq q]
  refine ⟨G,hG,hS,?_,?_,?_⟩
  · filter_upwards [hid,GraphLinear.energy_bounds P x.val z.val hA he] with k hk hE
    unfold tau
    rw [hk,← GraphLinear.energy_eNorm]
    let y := ∑' q, GraphLinear.linear F q k
    let e := GraphLinear.linear F 0 k
    have hle : ‖GraphLinear.energy P y‖ₑ ≤
        ‖GraphLinear.energy P e‖ₑ + ‖GraphLinear.energy P (y-e)‖ₑ := by
      refine le_trans (le_of_eq ?_) (eNorm_add_le (GraphLinear.energy P e)
        (GraphLinear.energy P (y-e)))
      rw [map_sub,add_sub_cancel]
    exact hle.trans (add_le_add ((GraphLinear.energy_eNorm P e).trans_le hE.2.1)
      ((GraphLinear.energy_eNorm P (y-e)).trans_le hE.2.2))
  · filter_upwards [hid,h₀.all] with k hk h
    unfold value
    rw [hk]
    exact h
  · exact GraphVerticalSum.conclude P (ContinuousLinearMap.id ℝ C(E,ℂ))
      hm (GraphCouplingVertical.sup_test P) hG hS

variable {x z}
variable {F M T V U V₀ V₁ : Profile} {e w t A r : ℝ≥0∞}

/-- Common frequency bounds after division by the three amplitude
scales. The values in applications are ε_*³ for e, w for the leading
pair, and L²w² for t on J. On I use ε_*ω_e for t. -/
structure Inputs (μ : Measure ℝ) (P : Data E) (ρ : ℝ)
    (f l y : ℝ → Jet E 1) (e w t : ℝ≥0∞) (F M T : Profile) : Prop where
  slow : StronglyMeasurable f
  leading : StronglyMeasurable l
  tail : StronglyMeasurable y
  slow_bound : Scaled μ ρ (density P.L f) e F
  leading_bound : Scaled μ ρ (density P.L l) w M
  tail_bound : Scaled μ ρ (density P.L y) t T
  pair : ∀ k, k ≠ 1 → k ≠ -1 → l k = 0

variable {P} {B L Y : ℝ → Jet E 1}

omit [SigmaFinite μ] in
theorem Inputs.joint (h : Inputs μ P ρ B L Y e w t F M T) :
    Scaled μ ρ (density P.L (B+L+Y)) (e+w+t) (F+M+T) := by
  have hj := scaled_add (h.slow.add h.leading) h.tail
    (scaled_add h.slow h.leading h.slow_bound h.leading_bound) h.tail_bound
  refine hj.mono hj.left ((h.slow_bound.right.add h.leading_bound.right).add h.tail_bound.right)
    (Eventually.of_forall fun _ => le_rfl) ?_
  refine Eventually.of_forall fun k => ?_
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,one_mul]
  rw [add_mul (e+w) t,add_mul e w]
  exact add_le_add
    (add_le_add (mul_le_mul_right (show F k ≤ F k + M k + T k from le_self_add.trans le_self_add) e)
      (mul_le_mul_right (show M k ≤ F k + M k + T k from le_add_self.trans le_self_add) w))
    (mul_le_mul_right le_add_self _)

omit [SigmaFinite μ] in
theorem Inputs.split (h : Inputs μ P ρ B L Y e w t F M T)
    (hm : StripMeasure μ) (hmass : moment μ M ≤ A) :
    Scaled μ ρ (sigma (B+L+Y)) 1 ((A*w) • fundamental + (e+t) • (F+M+T)) := by
  let N := ({1,-1} : Set ℝ).indicator M
  have hN : N ≤ A • fundamental := by
    apply fundamental_bound hm
    · exact (moment_mono (ae_of_all μ fun k => show N k ≤ M k by
        simp [N,indicator_apply]; split <;> simp)).trans hmass
    · intro k hk hl
      simp [N,hk,hl]
  have hL : Scaled μ ρ (density P.L L) w N := by
    refine ⟨h.leading_bound.left,h.leading_bound.right.indicator (by measurability),?_⟩
    filter_upwards [h.leading_bound.bound] with k hk
    by_cases he : k ∈ ({1,-1} : Set ℝ)
    · simpa only [N,Pi.smul_apply,indicator_of_mem he] using hk
    · simp only [mem_insert_iff,mem_singleton_iff,not_or] at he
      simp [density,h.pair k he.1 he.2,← ofReal_norm]
  have hj := scaled_add (h.slow.add h.leading) h.tail
    (scaled_add h.slow h.leading h.slow_bound hL) h.tail_bound
  have hu := h.joint.right
  refine hj.mono (GraphLinear.measurable_sigma _ ((h.slow.add h.leading).add h.tail))
    ((measurable_const.fun_mul fundamental_measurable :
      Measurable ((A*w) • fundamental)).add (measurable_const.fun_mul hu))
    (Eventually.of_forall fun k => (jet_bound _ P.L k).1.trans (jet_bound _ P.L k).2) ?_
  refine Eventually.of_forall fun k => ?_
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,one_mul]
  rw [add_comm (e * F k),add_assoc,add_mul e t]
  apply add_le_add
  · exact (mul_le_mul_right (hN k) w).trans_eq (by simp only [Pi.smul_apply,smul_eq_mul]; ac_rfl)
  · exact add_le_add (mul_le_mul_right (show F k ≤ F k + M k + T k from le_self_add.trans le_self_add) e)
      (mul_le_mul_right le_add_self _)

omit [SigmaFinite μ] in
theorem Inputs.free (h : Inputs μ P ρ B L Y e w t F M T) :
    Scaled μ ρ (sigma (B+L+Y)) (e+w+t) (F+M+T) ∧
    Scaled μ ρ (fun k => ‖(B+L+Y) k‖ₑ) (e+w+t) (F+M+T) := by
  have hx := (h.slow.add h.leading).add h.tail
  exact ⟨h.joint.mono (GraphLinear.measurable_sigma _ hx) h.joint.right
    (Eventually.of_forall fun k => (jet_bound _ P.L k).1.trans (jet_bound _ P.L k).2)
    (Eventually.of_forall fun _ => le_rfl),h.joint.mono hx.eNorm h.joint.right
      (Eventually.of_forall fun k => (jet_bound _ P.L k).2) (Eventually.of_forall fun _ => le_rfl)⟩

theorem Inputs.expansion (h : Inputs μ P ρ B L Y e w t F M T) (hm : StripMeasure μ)
    (hρ : 0 ≤ ρ) (hr : e+w+t ≤ r) :
    Scaled μ ρ (envelope μ (ell P (B+L+Y))) 1 (envelope μ (r • (F+M+T))) := by
  rw [GraphCouplingNorm.ell_eq]
  exact (h.joint.relax hr h.joint.right (Eventually.of_forall fun _ => le_rfl)).unit.series hm hρ

omit [SigmaFinite μ] in
theorem Inputs.small (h : Inputs μ P ρ B L Y e w t F M T) (hρ : 0 ≤ ρ)
    (hr : e+w+t ≤ r) (hs : r * moment μ (F+M+T) ≤ 1/32) :
    mass μ 1 0 P.L (B+L+Y) ≤ 1/32 := by
  have hm := h.joint.mass
  rw [KernelSeries.bracket_density ((h.slow.add h.leading).add h.tail).aestronglyMeasurable] at hm
  exact (AnalyticGraph.mass_mono le_rfl hρ _ _ _).trans
    (hm.trans ((mul_le_mul_left hr _).trans hs))

def tailCore (μ : Measure ℝ) (r : ℝ≥0∞) (U V : Profile) :=
  sandwich μ (star μ U U) (envelope μ (r • U)) V

def body (μ : Measure ℝ) (r : ℝ≥0∞) (U Z : Profile) :=
  sandwich μ U (envelope μ (r • U)) Z

theorem tail_mass (hm : StripMeasure μ) (hu : Measurable U) (hv : Measurable V)
    (hs : r * moment μ U ≤ 1/32) :
    moment μ (tailCore μ r U V) ≤ (moment μ U * moment μ U * 2) * moment μ V := by
  have hur : Measurable (r • U) := measurable_const.fun_mul hu
  have he := moment_series hm hur (by rwa [moment_scale _ hu])
  exact (moment_star hm (measurable_star ..) hv).trans (mul_le_mul_left
    ((moment_star hm (measurable_star ..) (measurable_envelope ..)).trans
      (mul_le_mul' (moment_star hm hu hu) he)) _)

theorem body_mass (hm : StripMeasure μ) (hu : Measurable U) (hv : Measurable V)
    (hs : r * moment μ U ≤ 1/32) :
    moment μ (body μ r U V) ≤ (moment μ U * 2) * moment μ V := by
  have hur : Measurable (r • U) := measurable_const.fun_mul hu
  have he := moment_series hm hur (by rwa [moment_scale _ hu])
  exact (moment_star hm (measurable_star ..) hv).trans (mul_le_mul_left
    ((moment_star hm hu (measurable_envelope ..)).trans (mul_le_mul_right he _)) _)

variable {G : ℕ → ℝ → Jet E 1}

/-- The two shifted coefficients have no L⁵ loss. The two remaining
kernels have respectively one and two independently normalized
background factors. -/
theorem T₁_energy (hm : StripMeasure μ) (hρ : 0 ≤ ρ)
    (h : Inputs μ P ρ B L Y e w t F M T) (hx : x.val = B+L+Y)
    (hz : Scaled μ ρ (tau P z.val) w V) (hmass : moment μ M ≤ A)
    (hr : e+w+t ≤ r) (hG : Coefficients P x z G) :
    ∀ᵐ k ∂μ, analytic ρ k * tau P (series G) k ≤
      H P * (A*w*w * (V (k-1)+V (k+1)) + (e+t)*w * star μ (F+M+T) V k) +
      D P * ((e+w+t)*(e+w+t)*w * tailCore μ r (F+M+T) V k) := by
  have hs := separated hm hρ (h.split hm hmass) h.joint.right hz
  have hd := h.joint
  rw [← GraphCouplingNorm.ell_eq P] at hd
  have hc := ((h.free.1.conv hd hm hρ).three (h.expansion hm hρ hr) hz hm hρ).bound
  simp only [mul_one] at hc
  filter_upwards [hG.energy,hs,hc] with k hk h₁ h₂
  rw [hx] at hk
  refine (mul_le_mul_right hk _).trans ?_
  rw [mul_add,mul_left_comm _ (H P),mul_left_comm _ (D P)]
  exact add_le_add (mul_le_mul_right h₁ _) (mul_le_mul_right h₂ _)

theorem T₁_graph {d₀ d₁ : ℝ≥0∞} (hm : StripMeasure μ) (hρ : 0 ≤ ρ)
    (h : Inputs μ P ρ B L Y e w t F M T) (hx : x.val = B+L+Y)
    (h₀ : Scaled μ ρ (value z.val 0) d₀ V₀) (h₁ : Scaled μ ρ (value z.val 1) d₁ V₁)
    (hr : e+w+t ≤ r) (hG : Coefficients P x z G) :
    ∀ᵐ k ∂μ, analytic ρ k * value (series G) 0 k ≤
      K₀ P * ((e+w+t) * d₀ * body μ r (F+M+T) V₀ k) ∧
      analytic ρ k * value (series G) 1 k ≤ K₁ P *
        ((e+w+t) * d₁ * body μ r (F+M+T) V₁ k + (e+w+t) * d₀ * body μ r (F+M+T) V₀ k) := by
  have hb := h.expansion hm hρ hr
  have ha := (h.free.1.three hb h₀ hm hρ).bound
  have hc := (h.free.1.three hb h₁ hm hρ).bound
  have hd := (h.free.2.three hb h₀ hm hρ).bound
  simp only [mul_one] at ha hc hd
  filter_upwards [hG.zero,hG.one,ha,hc,hd] with k hk hl ha hc hd
  rw [hx] at hk hl
  constructor
  · refine (mul_le_mul_right hk _).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_right ha _
  · refine (mul_le_mul_right hl _).trans ?_
    rw [mul_left_comm,mul_add]
    exact mul_le_mul_right (add_le_add hc hd) _

section Interaction

open GraphDirectional (diagonal size first_zero)
open GraphRemainder (residualTerm envelopeInput)
open StarProduct (synth)
open AnalyticGraph (IsGraph)

def Q (P : Data E) (x : GraphLinearJet.space μ P.L E) (a : ℝ) (y : E) :=
  ∑' q, diagonal P x a y q

def mixedCost (P : Data E) :=
  3 * GraphCouplingNorm.base P * GraphCouplingNorm.factor 3

def residualCost (P : Data E) :=
  GraphRemainder.kernelCost P * BackgroundRemainder.cost 2

omit [CompactSpace E] in
theorem mixedCost_finite (P : Data E) : mixedCost P < ⊤ ∧ residualCost P < ⊤ :=
  ⟨ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (by norm_num) (GraphCouplingNorm.base_finite _))
    (GraphCouplingNorm.finite 3),
    ENNReal.mul_lt_top (KernelSeries.factor_finite _ _ _) (BackgroundRemainder.cost_lt 2)⟩

theorem diagonal_sum (hm : StripMeasure μ)
    (hs : size P x + size P z ≤ 1/32)
    (a : ℝ) (y : E) :
    HasSum (fun q => residualTerm P x z 0 q a y - residualTerm P 0 z 0 q a y +
      GraphDirectional.first P x z a y q) (Q P (x+z) a y - Q P x a y - Q P z a y) := by
  have h₁ := GraphDirectional.summable_diag P x hm (le_self_add.trans hs) a y
  have h₂ := GraphDirectional.summable_diag P z hm (le_add_self.trans hs) a y
  have hh : size P (x+z) ≤ 1/32 := by
    apply le_trans _ hs
    unfold size
    rw [KernelSeries.mass_eq,KernelSeries.mass_eq,KernelSeries.mass_eq]
    rw [← lintegral_add_left ((KernelSeries.measurable_density x.property.1 _).fun_mul
      (measurable_analytic _))]
    apply lintegral_mono
    intro k
    dsimp only
    rw [← add_mul]
    exact mul_le_mul_left (GraphRemainder.density_add P.L x.val z.val k) _
  have h₃ := GraphDirectional.summable_diag P (x+z) hm hh a y
  have eq : (fun q => residualTerm P x z 0 q a y - residualTerm P 0 z 0 q a y +
      GraphDirectional.first P x z a y q) = fun q =>
      diagonal P (x+z) a y q - diagonal P x a y q - diagonal P z a y q := by
    funext q
    have hx := GraphDirectional.residual_eq P x z 1 a y q
    have hz := GraphDirectional.residual_eq P 0 z 1 a y q
    have he : diagonal P (0 : GraphLinearJet.space μ P.L E) a y q = 0 :=
      (GraphLinearJet.form P μ q a y).map_coord_zero 0 rfl
    simp only [one_smul,zero_add,he,GraphDirectional.first_zero,sub_zero] at hx hz
    rw [hx,hz]
    abel
  rw [eq]
  exact (h₃.hasSum.sub h₁.hasSum).sub h₂.hasSum

/-- One C¹ Fourier coefficient represents the interaction of the
two genuine nonlinear graph Hamiltonians. The two orders correspond
to one wave slot and to at least two wave slots. -/
structure Interaction (P : Data E) (x z : GraphLinearJet.space μ P.L E)
    (W : ℝ → Jet E 1) : Prop where
  integrable : Integrable W μ
  evaluates : ∀ a (y : E), component E 1 0 (synth μ W a) y =
    Q P (x+z) a y - Q P x a y - Q P z a y
  estimate : ∀ᵐ k ∂μ, density P.L W k ≤
    mixedCost P * sandwich μ (density P.L x.val)
      (envelope μ (density P.L x.val)) (density P.L z.val) k +
    residualCost P * sandwich μ (star μ (density P.L x.val) (density P.L z.val))
      (density P.L z.val) (envelope μ (density P.L x.val + density P.L z.val)) k

theorem interaction (hm : StripMeasure μ) (hs : size P x + size P z ≤ 1/32) :
    ∃ W, Interaction P x z W := by
  obtain ⟨F,_,hF,habs,hI,hf⟩ := GraphCouplingNorm.unweighted P x z hm le_rfl (le_self_add.trans hs)
  have hs' : size P x + size P (0 : GraphLinearJet.space μ P.L E) + size P z ≤ 1/32 := by
    rwa [GraphDirectional.size_zero,add_zero]
  obtain ⟨J,hJ,hr,hb⟩ := BackgroundRemainder.nl_N2d P x 0 z hm le_rfl hs'
  have hi : Integrable (series F) μ := hI.integrable le_rfl
  have hj := hJ.integrable le_rfl
  refine ⟨J+series F,hj.add hi,?_,?_⟩
  · intro a y
    have hsynth : synth μ (J+series F) a = synth μ J a + synth μ (series F) a := by
      unfold synth
      simp only [Pi.add_apply,smul_add]
      rw [integral_add (Push.integrable_phase (S := fun t => t) hj measurable_id a)
        (Push.integrable_phase (S := fun t => t) hi measurable_id a)]
    rw [hsynth,map_add,add_apply]
    exact ((hr a y).add (GraphDirectional.series P x z hF habs a y)).unique
      (diagonal_sum hm hs a y)
  · have ht := hb.graph
    have hzero : density P.L (0 : GraphLinearJet.space μ P.L E).val = 0 := by
      funext k
      change ‖(0 : Jet E 1)‖ₑ * _ = 0
      simp [← ofReal_norm]
    simp only [BackgroundRemainder.graphInput,sub_zero,envelopeInput,hzero,add_zero] at ht
    filter_upwards [ht,hf] with k hk hl
    rw [add_comm (mixedCost P * _)]
    exact (GraphRemainder.density_add P.L J (series F) k).trans (add_le_add hk hl)

def higher (μ : Measure ℝ) (r : ℝ≥0∞) (U : Profile) :=
  sandwich μ (star μ U U) U (envelope μ (r • U))

def r₄Major (P : Data E) (μ : Measure ℝ) (r : ℝ≥0∞) (U : Profile) :=
  mixedCost P • body μ r U U + residualCost P • higher μ r U

omit [CompactSpace E] in
theorem r₄_mass (P : Data E) (hm : StripMeasure μ) (hu : Measurable U)
    (hs : r * moment μ U ≤ 1/32) :
    moment μ (r₄Major P μ r U) ≤
      mixedCost P * (moment μ U * 2 * moment μ U) +
      residualCost P * (moment μ U * moment μ U * moment μ U * 2) := by
  have h₁ : Measurable (body μ r U U) := measurable_sandwich ..
  have h₂ : Measurable (higher μ r U) := measurable_sandwich ..
  have he := moment_series hm (show Measurable (r • U) from measurable_const.fun_mul hu)
    (by rwa [moment_scale _ hu])
  rw [r₄Major,moment_add (f := mixedCost P • body μ r U U) (measurable_const.fun_mul h₁),moment_scale _ h₁,moment_scale _ h₂]
  refine add_le_add (mul_le_mul_right (body_mass hm hu hu hs) _) (mul_le_mul_right ?_ _)
  exact (moment_star hm (measurable_star ..) (measurable_envelope ..)).trans
    (mul_le_mul' ((moment_star hm (measurable_star ..) hu).trans
      (mul_le_mul_left (moment_star hm hu hu) _)) he)

omit [SigmaFinite μ] in
theorem two_inputs (h : Inputs μ P ρ B L Y e w t F M T) :
    Scaled μ ρ (density P.L B) e (F+M+T) ∧
    Scaled μ ρ (density P.L (L+Y)) (w+t) (F+M+T) := by
  refine ⟨h.slow_bound.relax le_rfl h.joint.right
    (Eventually.of_forall fun _ => le_self_add.trans le_self_add),?_⟩
  have hc := scaled_add h.leading h.tail h.leading_bound h.tail_bound
  refine hc.mono hc.left h.joint.right (Eventually.of_forall fun _ => le_rfl) ?_
  refine Eventually.of_forall fun k => ?_
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,one_mul]
  rw [add_mul]
  exact add_le_add (mul_le_mul_right (show M k ≤ F k + M k + T k from le_add_self.trans le_self_add) w)
    (mul_le_mul_right le_add_self _)

theorem r₄ (hm : StripMeasure μ) (hρ : 0 ≤ ρ)
    (h : Inputs μ P ρ B L Y e w t F M T)
    (hx : x.val = B) (hz : z.val = L+Y) (hr : e+w+t ≤ r)
    (hs : r * moment μ (F+M+T) ≤ 1/32) (hw : w+t ≤ 1) :
    ∃ W, Interaction P x z W ∧ ∀ᵐ k ∂μ,
      analytic ρ k * density P.L W k ≤ e*(w+t) * r₄Major P μ r (F+M+T) k := by
  obtain ⟨hB,hW⟩ := two_inputs h
  have hX := hB.mass
  have hZ := hW.mass
  rw [KernelSeries.bracket_density h.slow.aestronglyMeasurable] at hX
  rw [KernelSeries.bracket_density (h.leading.add h.tail).aestronglyMeasurable] at hZ
  have hj : size P x + size P z ≤ 1/32 := by
    unfold size
    rw [hx,hz]
    refine (add_le_add ((AnalyticGraph.mass_mono le_rfl hρ _ _ _).trans hX)
      ((AnalyticGraph.mass_mono le_rfl hρ _ _ _).trans hZ)).trans ?_
    rw [← add_mul,← add_assoc]
    exact (mul_le_mul_left hr _).trans hs
  obtain ⟨W,hj⟩ := interaction hm hj
  refine ⟨W,hj,?_⟩
  have hsmall := (hB.relax (le_self_add.trans (le_self_add.trans hr))
    h.joint.right (Eventually.of_forall fun _ => le_rfl)).unit.series hm hρ
  have hsum : Scaled μ ρ (density P.L B + density P.L (L+Y)) r (F+M+T) := by
    have ha := hB.add hW
    refine ha.mono ha.left h.joint.right (Eventually.of_forall fun _ => le_rfl) ?_
    refine Eventually.of_forall fun k => ?_
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,one_mul]
    rw [← add_mul,← add_assoc e]
    exact mul_le_mul_left hr _
  have ht := (hB.three hsmall hW hm hρ).bound
  have ht' := ((hB.conv hW hm hρ).three hW (hsum.unit.series hm hρ) hm hρ).bound
  filter_upwards [hj.estimate,ht,ht'] with k h₀ h₁ h₂
  rw [hx,hz] at h₀
  simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,mul_one] at h₁ h₂
  refine (mul_le_mul_right h₀ _).trans ?_
  simp only [r₄Major,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [mul_add (analytic ρ k),mul_add (e*(w+t))]
  apply add_le_add
  · rw [mul_left_comm,mul_left_comm (e*(w+t))]
    exact mul_le_mul_right h₁ _
  · rw [mul_left_comm,mul_left_comm (e*(w+t))]
    exact mul_le_mul_right (h₂.trans (mul_le_mul_left (mul_le_of_le_one_right' hw) _)) _

end Interaction

open StarProduct (synth)

/-- Physical identification independent of the choice of representatives. -/
theorem Coefficients.inverse (h : Coefficients P x z G) (a : ℝ) (y : E) :
    HasSum (GraphDirectional.first P x z a y)
      (component E 1 0 (synth μ (series G) a) y) := by
  have h₀ : Wiener.joint 1 0 0 = analytic 0 := by
    ext k
    simp [Wiener.joint,Wiener.horizontal]
  have hs : Wiener.Absolute μ (Wiener.joint 1 0 0) (linear G) := h₀.symm ▸ h.summable
  have he : GraphDirectional.first P x z a y =
      fun q => component E 1 0 (synth μ (linear G q) a) y :=
    funext fun q => (GraphDirectional.inverse_linear P x z
      (G := G) (fun j => (h.terms j).inverse) q a y).symm
  rw [he]
  exact ((KernelSeries.synth_hasSum hs le_rfl a).map (component E 1 0)
    (component E 1 0).continuous).map (ContinuousMap.evalCLM ℂ y)
      (ContinuousMap.evalCLM ℂ y).continuous

theorem Coefficients.identify (h : Coefficients P x z G) (hm : StripMeasure μ)
    {W : ℝ → Jet E 1} (hw : Integrable W μ)
    (he : ∀ a (y : E), HasSum (GraphDirectional.first P x z a y)
      (component E 1 0 (synth μ W a) y)) : W =ᵐ[μ] series G := by
  let Q := GraphLinearJet.family P (fun _ : Fin (0+2) => (0 : GraphLinearJet.space μ P.L E))
  exact BackgroundRemainder.jet_unique hm Q.pieces Q.unique hw
    (h.summable.integrable (Wiener.analytic_ge_one le_rfl))
    (fun a y => (he a y).unique (h.inverse a y))

section Normalize

/-- This bound is uniform even at the joining endpoint with the right
values of the weights. -/
theorem late_scalar {e w t δ a : ℝ}
    (he : 0 ≤ e) (hw : 0 ≤ w) (ht : 0 ≤ t) (hδ : 0 ≤ δ)
    (he' : e ≤ δ^2) (ht' : t ≤ 2*a*w) (hw' : w ≤ 2*a) (hδ' : δ ≤ a) (ha : 2*a ≤ 1) :
    (e+t)*w ≤ 2*a * (w^2+δ*w) ∧
    (e+w+t)^2*w ≤ 15*a * (w^2+δ*w) ∧
    (e+w+t)*w ≤ 2 * (w^2+δ*w) := by
  have hp : 0 ≤ a := hδ.trans hδ'
  have hc : e ≤ a*δ := he'.trans (by rw [sq]; gcongr)
  have h₁ : e+t ≤ 2*a*(w+δ) := by nlinarith
  have h₂ : e+w+t ≤ 2*(w+δ) := by nlinarith
  have h₃ : e+w+t ≤ 6*a := by linarith
  have h₄ : w^2+δ*w = (w+δ)*w := by ring
  rw [h₄,← mul_assoc (2*a),← mul_assoc (15*a),← mul_assoc (2:ℝ)]
  refine ⟨by gcongr,?_,by gcongr⟩
  apply mul_le_mul_of_nonneg_right _ hw
  rw [sq]
  exact (mul_le_mul h₃ h₂ (by positivity) (by positivity)).trans
    (by nlinarith [mul_nonneg hp (add_nonneg hw hδ)])

theorem late_regime {ε w L : ℝ} (hε : 0 ≤ ε) (hw : 0 ≤ w)
    (hL : 2 ≤ L) (hδ : Real.sqrt ε ≤ (L⁻¹)^76) (hr : w ≤ 2*(L⁻¹)^78) :
    let a := (L⁻¹)^76
    let δ := Real.sqrt ε
    let b := w^2 + δ*w
    let t := L^2*w^2
    (ε^3+t)*w ≤ 2*a*b ∧ (ε^3+w+t)^2*w ≤ 15*a*b ∧ (ε^3+w+t)*w ≤ 2*b := by
  have hp : 0 < L := by linarith
  have hi : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have he : (L⁻¹)^76 ≤ L⁻¹ := pow_le_of_le_one (by positivity) hi (by norm_num)
  have hq : 2*L⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_iff₀ hp]; linarith
  have ht : L^2*w ≤ 2*(L⁻¹)^76 := by
    refine (mul_le_mul_of_nonneg_left hr (sq_nonneg L)).trans_eq ?_
    field_simp
  have he' : ε ≤ 1 := by
    rw [← Real.sq_sqrt hε]
    exact pow_le_one₀ (Real.sqrt_nonneg _) (hδ.trans (he.trans hi))
  refine late_scalar (by positivity) hw (by positivity) (by positivity) ?_ ?_ ?_ hδ (by linarith)
  · rw [Real.sq_sqrt hε]
    exact pow_le_of_le_one hε he' (by norm_num)
  · rw [sq w,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ht hw
  · exact hr.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by positivity) hi (by norm_num)) (by norm_num))

variable {I : Type*} [TopologicalSpace I] [SecondCountableTopology I]

def supWeight (A R : I → ℝ) (N : ℝ → C(I,ℝ)) : Profile :=
  fun k => ⨆ s, ENNReal.ofReal (N k s) * Push.radiusWeight (A s)⁻¹ (R s) k

omit [SigmaFinite μ] in
theorem sup_control {A R : I → ℝ} {N : ℝ → C(I,ℝ)} {H : Profile} (hA : ∀ s, 0 < A s)
    (h : ∀ s, ∀ᵐ k ∂μ,
      analytic (R s) k * ENNReal.ofReal (N k s) ≤ ENNReal.ofReal (A s) * H k) :
    supWeight A R N ≤ᵐ[μ] H := by
  have h₀ (s : I) : ∀ᵐ k ∂μ,
      ENNReal.ofReal (N k s) * Push.radiusWeight (A s)⁻¹ (R s) k ≤ H k := by
    filter_upwards [h s] with k hk
    have he : Push.radiusWeight (A s)⁻¹ (R s) k =
        ENNReal.ofReal (A s)⁻¹ * analytic (R s) k :=
      ENNReal.ofReal_mul (inv_nonneg.mpr (hA s).le)
    rw [he,mul_comm, mul_assoc]
    refine (mul_le_mul_right hk _).trans_eq ?_
    rw [← mul_assoc,← ENNReal.ofReal_mul (inv_nonneg.mpr (hA s).le),
      inv_mul_cancel₀ (hA s).ne',ENNReal.ofReal_one,one_mul]
  exact (Push.simultaneous_weights (fun s => (A s)⁻¹) R h₀).mono fun _ h' => iSup_le h'

omit [SigmaFinite μ] in
theorem sup_moment {A R : I → ℝ} {N : ℝ → C(I,ℝ)} {H : Profile} (hA : ∀ s, 0 < A s)
    (h : ∀ s, ∀ᵐ k ∂μ,
      analytic (R s) k * ENNReal.ofReal (N k s) ≤ ENNReal.ofReal (A s) * H k) :
    moment μ (supWeight A R N) ≤ moment μ H :=
  moment_mono (sup_control hA h)

end Normalize

end Gsqg.SourceCoupling

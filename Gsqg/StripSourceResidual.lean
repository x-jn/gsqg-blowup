module

public import Gsqg.StripSourceAverage
public import Gsqg.SourceWindows
public import Gsqg.SourceTail
public import Gsqg.SourceMeasurable

@[expose] public section

/-!
# Exterior residuals of the general strip

Lemma 5.8(i), r₆ and r₇. The first residual is a finite difference of the
smooth cutoff potential. The second composes the undifferentiated rough
potential with the entire background graph. Both estimates use one common
frequency envelope at all times, with the atom at zero removed last.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Gsqg.CompositionCauchy
namespace Gsqg.StripSourceResidual
open StripSourceSix (Input LateData)
open StripSourceAverage
open ExteriorJets (discs)
open ExteriorGaussian (Source normalization region)
open VerticalJet StarProduct AnalyticGraph Mixed
open Wiener (joint star)
open ModeLeibniz (profile)

set_option maxHeartbeats 1000000

variable {T : Type*} (D : Input T) {δ ρ : ℝ}

section Polynomial

/-- The input of r₆ contains only the differentiated cutoff potential. -/
def smooth : Input T :=
  { D with M := 0
           rough := fun _ => 0
           mass_nonneg := le_rfl
           mass := fun _ => (norm_zero : ‖(0:Source)‖ = 0).le }

theorem clean_cost :
    (smooth D).cost = 4 * Real.exp (1/16) * D.A * (4 * D.Ξ / D.f * (D.A * D.U)) := by
  simp [Input.cost,Input.V,ExteriorGaussian.jetCost,smooth,Input.U]

def potential (t : T) (x : ℝ) (y : ℂ) :=
  D.b t • ExteriorSmooth.sharp D.N D.χ (D.smooth t) (x/D.a t) y

theorem smooth_raw (t : T) {k : ℝ} (hk : k ≠ 0) {z : ℂ} (hz : z ∈ discs) :
    (smooth D).raw t k z = (D.b t * D.a t) •
      deriv (ExteriorSmooth.sharpHat D.N D.χ (D.smooth t) (D.a t*k)) z := by
  have h := ExteriorJets.mode_bounds D.positive D.subcritical D.lower D.dilation D.reciprocal
    (le_refl (0:ℝ)) (φ := fun _ => (0:Source)) (fun _ => (norm_zero : ‖(0:Source)‖ = 0).le) 1
  have he := h.second t ⟨z,hz⟩ (D.a t*k) (mul_ne_zero (D.dil_pos t).ne' hk)
  simp only [ExteriorGaussian.jetCost,mul_zero,zero_mul,norm_le_zero_iff] at he
  unfold ExteriorJets.mode at he
  simp only [Input.raw,smooth,he,add_zero]

/-- The derivative of the actual exterior polynomial at each complex
point of the two discs, not just on the real graph. -/
theorem smooth_deriv (t : T) (x : ℝ) {z : ℂ} (hz : z ∈ discs) :
    HasDerivAt (potential D t x) (((smooth D).field t).value mixed x z) z := by
  have ha := D.dil_pos t
  let X := x / D.a t
  have hd : HasDerivAt (ExteriorSmooth.sharp D.N D.χ (D.smooth t) X)
      (∫ ξ, D.projectedTerm t X z ξ) z := by
    rw [(D.smooth_integral t X z).2,ExteriorSmooth.sharp_deriv]
    exact ExteriorSmooth.series_deriv _ _ _
  have hs : HasDerivAt (potential D t x)
      (D.b t • (∫ ξ, D.projectedTerm t X z ξ)) z := by
    unfold potential
    simp only [Complex.real_smul]
    exact hd.const_mul _
  refine hs.congr_deriv ?_
  rw [(smooth D).value_eq t x hz]
  calc
    _ = ∫ k, (D.b t * D.a t) • (D.projectedTerm t X z (D.a t*k)) := by
      rw [integral_smul,Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr ha),
        mul_smul,smul_inv_smul₀ ha.ne']
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [Measure.ae_ne volume (0:ℝ)] with k hk
      have he : ExteriorSmooth.wave X (D.a t*k) = Complex.exp (↑(k*x)*Complex.I) := by
        unfold ExteriorSmooth.wave X
        congr 1
        push_cast
        have h : (D.a t:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
        field_simp
      rw [Input.projectedTerm,he,smooth_raw D t hk hz,mul_smul_comm]

end Polynomial

section Gaussian

def roughRaw (t : T) (k : ℝ) (z : ℂ) :=
  (D.b t * D.a t) •
    (normalization D.α • ExteriorGaussian.density D.α (D.a t*k) (D.rough t) z)

def roughData (t : T) (k : ℝ) : ℂ → ℂ := by
  classical
  exact if k ∈ range Mixed.integers then 0 else roughRaw D t k

theorem rough_holo (t : T) (k : ℝ) :
    DifferentiableOn ℂ (roughData D t k) region := by
  rw [roughData]
  split
  · exact differentiableOn_const _
  · rename_i h
    have hk : k ≠ 0 := by rintro rfl; exact h ⟨0,by simp⟩
    unfold roughRaw
    simp only [Complex.real_smul]
    exact ((ExteriorGaussian.holomorphic D.subcritical
      (mul_ne_zero (D.dil_pos t).ne' hk) (D.rough t)).const_mul _).const_mul _

theorem rough_measurable (t : T) (z : discs) : Measurable (fun k => roughData D t k z) := by
  have hi : MapsTo (fun k => D.a t * k) {k | k ≠ 0} {ξ | ξ ≠ 0} :=
    fun k hk => mul_ne_zero (D.dil_pos t).ne' hk
  have h := ExteriorJets.mode_bounds D.positive D.subcritical D.lower D.dilation
    D.reciprocal D.mass_nonneg D.mass 0
  have hc : ContinuousOn (fun k => roughRaw D t k z) {k | k ≠ 0} := by
    have := (continuousOn_const (c := D.b t * D.a t)).smul
      ((h.regular₁ t z).comp ((continuousOn_const (c := D.a t)).mul continuousOn_id) hi)
    simpa only [roughRaw,ExteriorJets.mode,iteratedDeriv_zero,Function.comp_def] using! this
  apply (hc.stronglyMeasurable_of_countable_compl (by simp)).measurable.measurable_of_countable_ne
  apply (countable_range Mixed.integers).mono
  intro k hk
  by_contra h
  exact hk (by rw [roughData,ite_eq_right h])

def field (t : T) : CompositionCauchy.Field :=
  CompositionCauchy.Field.ofFunction (roughData D t) (fun z hz => rough_measurable D t ⟨z,hz⟩)
    (fun k => (rough_holo D t k).continuousOn.mono Input.disc_mem)
    (fun k => (rough_holo D t k).mono (interior_subset.trans Input.disc_mem))

theorem hat (t : T) (k : ℝ) {z : ℂ} (hz : z ∈ discs) :
    (field D t).hat k z = roughData D t k z :=
  CompositionCauchy.Field.ofFunction_hat _ _ _ _ k hz

theorem data_int (t : T) (n : ℤ) : roughData D t n = 0 := by
  rw [roughData,ite_eq_left (show (n:ℝ) ∈ range Mixed.integers from ⟨n,rfl⟩)]

theorem field_int (t : T) (n : ℤ) : (field D t).ψ n = 0 := by
  simp only [CompositionCauchy.Field.ψ_eq,hat D t _ (Subtype.property _),data_int,
    Pi.zero_apply,norm_zero,ciSup_const]

def density := ExteriorJets.psi D.α D.f D.a D.b D.rough
def control := Mixed.ofDensity (density D)
def envelope (k : ℝ) := (1+D.f⁻¹) * control D k
def R (k : ℝ) := ENNReal.ofReal (envelope D k)

theorem density_mass [Nonempty T] :
    Integrable (density D) ∧
    (∫ k, density D k) ≤ ExteriorJets.massCost D.α D.f * D.A^2 * D.M :=
  ExteriorJets.psi_mass D.positive D.subcritical D.lower D.dilation D.reciprocal
    D.mass_nonneg D.mass

/-- The same-time weight of the undifferentiated potential is paid
by the actual H4 bound. Both vertical orders are included in ψ₁. -/
theorem matched (t : T) (k : ℝ) :
    TimeWeight.weight (D.f/16) (D.a t) k * (field D t).ψ k ≤ control D k := by
  by_cases h : k ∈ range Mixed.integers
  · obtain ⟨n,rfl⟩ := h
    rw [Mixed.integers_apply,control,Mixed.ofDensity_int,field_int,mul_zero]
  have hk : k ≠ 0 := by rintro rfl; exact h ⟨0,by simp⟩
  have hm := ExteriorJets.mode_bounds D.positive D.subcritical D.lower D.dilation D.reciprocal
    D.mass_nonneg D.mass
  let G (n : ℕ) := TimeWeight.secondModel D.α D.f D.A D.A
    (ExteriorGaussian.jetCost n D.α (normalization D.α) D.M) k
  have hb : BddAbove (range fun p : T × discs =>
      ExteriorJets.value D.α D.f D.a D.b D.rough p k) := by
    refine ⟨G 0 + G 1,?_⟩
    rintro _ ⟨p,rfl⟩
    dsimp only [ExteriorJets.value]
    rw [mul_add,mul_add]
    exact add_le_add ((hm 0).second_le _ _ hk) ((hm 1).second_le _ _ hk)
  rw [control,Mixed.ofDensity,Mixed.assemble,dite_eq_right h,CompositionCauchy.Field.ψ_eq,
    Real.mul_iSup_of_nonneg (by unfold TimeWeight.weight; positivity)]
  apply ciSup_le
  intro z
  rw [hat D t _ z.property,roughData,ite_eq_right h,roughRaw,norm_smul,
    Real.norm_of_nonneg (mul_nonneg (D.reciprocal t).1 (D.dil_pos t).le)]
  refine le_trans ?_ (le_ciSup hb (t,z))
  unfold ExteriorJets.value
  apply mul_le_mul_of_nonneg_left _ (by unfold TimeWeight.weight; positivity)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (D.reciprocal t).1 (D.dil_pos t).le)
  simp only [ExteriorJets.mode,iteratedDeriv_zero]
  exact le_add_of_nonneg_right (norm_nonneg _)

theorem envelope_mass [Nonempty T] :
    Integrable (envelope D) mixed ∧
    (∫ k, envelope D k ∂mixed) = (1+D.f⁻¹) * ∫ k, density D k := by
  refine ⟨(Mixed.integrable_ofDensity_iff.mpr (density_mass D).1).const_mul _,?_⟩
  unfold envelope control
  rw [integral_const_mul,Mixed.integral_ofDensity (density_mass D).1]

theorem horizontal (t : T) (hr : ρ ≤ D.f/16) (k : ℝ) :
    TimeWeight.horizontal ρ k * (field D t).ψ k ≤ envelope D k := by
  have h : TimeWeight.horizontal ρ k ≤ TimeWeight.horizontal (D.f/16) k :=
    mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr (abs_nonneg k))) (by positivity)
  refine (mul_le_mul_of_nonneg_right (h.trans
    (TimeWeight.horizontal_le_weight D.lower (D.dilation t).1)) ((field D t).ψ_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (matched D t k)
    (add_nonneg zero_le_one (inv_nonneg.mpr D.lower.le))

theorem positive (t : T) (k : ℝ) : 0 ≤ envelope D k :=
  (mul_nonneg (by unfold TimeWeight.horizontal; positivity) ((field D t).ψ_nonneg k)).trans
    (horizontal D t (le_refl _) k)

theorem total_R [Nonempty T] :
    total (R D) = ENNReal.ofReal ((1+D.f⁻¹) * ∫ k, density D k) := by
  obtain ⟨t⟩ := (inferInstance : Nonempty T)
  rw [← (envelope_mass D).2,ofReal_integral_eq_lintegral_ofReal
    (envelope_mass D).1 (ae_of_all _ (positive D t))]
  rfl

theorem bound (t : T) (hr : ρ ≤ D.f/16) :
    Bound ρ (field D t).ψ (R D) := by
  refine ae_of_all _ fun k => ?_
  rw [Input.joint_eq,← ofReal_norm,Real.norm_of_nonneg ((field D t).ψ_nonneg _),
    ← ENNReal.ofReal_mul (by unfold TimeWeight.horizontal; positivity)]
  exact ENNReal.ofReal_le_ofReal (horizontal D t hr k)

theorem graph (t : T) (hr : ρ ≤ D.f/16) : IsGraph mixed 1 ρ 1 (field D t).ψ := by
  have : Nonempty T := ⟨t⟩
  exact (bound D t hr).graph (field D t).ψ_measurable.aestronglyMeasurable
    ((total_R D).trans_lt ENNReal.ofReal_lt_top)

theorem field_int_finite (t : T) : Integrable (field D t).ψ mixed :=
  (graph D t (by have := D.lower; positivity : 0 ≤ D.f/16)).integrable le_rfl

theorem value_eq (t : T) (x : ℝ) {z : ℂ} (hz : z ∈ discs) :
    (field D t).value mixed x z =
      ∫ k, Complex.exp (↑(k*x) * Complex.I) * roughRaw D t k z := by
  have hi := (field D t).value_integrable (field_int_finite D t) x hz
  rw [CompositionCauchy.Field.value,Mixed.integral_mixed hi]
  simp only [hat D t _ hz,data_int, Pi.zero_apply,mul_zero,tsum_zero,add_zero]
  apply integral_congr_ae
  filter_upwards [(countable_range Mixed.integers).ae_notMem volume] with k hk
  rw [roughData,ite_eq_right hk]

/-- Restore the physical normalization and the argument X=x/λ. -/
theorem physical (t : T) (x : ℝ) {y : ℝ} (hy : (y:ℂ) ∈ discs)
    (hs : ∀ᵐ p ∂volume, D.rough t p ≠ 0 → p ∈ ExteriorGaussian.slab) :
    (field D t).value mixed x y =
      D.b t • (ExteriorJets.potential D.α (D.rough t) (x/D.a t,y) : ℂ) := by
  have ha := D.dil_pos t
  let X := x / D.a t
  let G := ExteriorJets.raw D.α (D.rough t) 0 0 X y
  have he : (∫ ξ, G ξ) = (ExteriorJets.potential D.α (D.rough t) (X,y):ℂ) := by
    simpa only [G,ExteriorJets.raw,ExteriorJets.potential,pow_zero,one_mul,iteratedDeriv_zero,
      StarProduct.synth,smul_eq_mul,Complex.ofReal_mul] using
      ExteriorGaussian.synthesis D.positive D.subcritical (D.rough t) hs X (Input.disc_mem hy)
  rw [value_eq D t x hy,← he]
  calc
    _ = ∫ k, (D.b t * D.a t) • G (D.a t*k) := by
      apply integral_congr_ae
      filter_upwards with k
      have hf : Complex.exp (((D.a t*k : ℝ):ℂ) * (X:ℂ) * Complex.I) =
          Complex.exp (↑(k*x)*Complex.I) := by
        rw [← Complex.ofReal_mul,show D.a t*k*X = k*x by unfold X; field_simp]
      simp only [G,ExteriorJets.raw,roughRaw,pow_zero,one_mul,iteratedDeriv_zero,hf,mul_smul_comm]
    _ = _ := by
      rw [integral_smul,Measure.integral_comp_mul_left G,abs_of_pos (inv_pos.mpr ha),
        mul_smul,smul_inv_smul₀ ha.ne']

end Gaussian

section Composition

abbrev Space (δ : ℝ) := ℝ → Jet (profile δ) 1

theorem coeff7 (t : T) (he : δ ≤ 1/10) (hr : ρ ≤ D.f/16) (q : ℕ) :
    Bound ρ (CompositionFirst.coeff (field D t) he q) (seed (R D) q) := by
  refine ae_of_all _ fun k => ?_
  rw [Input.joint_eq,← ofReal_norm,← ENNReal.ofReal_mul (by
    unfold TimeWeight.horizontal; positivity)]
  have hp := (field D t).ψ_nonneg k
  have hc : 8 * (40/3:ℝ)^q ≤ 8 * 16^q := by gcongr; norm_num
  have h := (CompositionFirst.norm_coeff (field D t) he q k).trans
    (mul_le_mul_of_nonneg_right hc hp)
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h
    (by unfold TimeWeight.horizontal; positivity : 0 ≤ TimeWeight.horizontal ρ k))).trans ?_
  rw [mul_left_comm]
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (horizontal D t hr k)
    (by positivity : 0 ≤ 8 * (16:ℝ)^q))).trans_eq ?_
  unfold seed R
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity)]
  norm_num

variable {Z B W : Space δ} {G H J : Majorant}

theorem small_shift (hρ : 0 ≤ ρ) (hZ : Integrable Z mixed)
    (hz : Bound ρ Z G) (hg : total G ≤ 1/32) (x : ℝ) (y : profile δ) :
    ‖value Z x y‖ < 3/20 := by
  have hf := hg.trans_lt (show (1:ℝ≥0∞)/32 < ⊤ by finiteness)
  refine (norm_coordCLM_le _ _ _ _ _).trans_lt (((hz.graph hZ.1 hf).synth_bound hρ x).trans_lt ?_)
  refine (ENNReal.toReal_mono (by finiteness) (hz.mass.trans hg)).trans_lt ?_
  norm_num [ENNReal.toReal_div]

theorem compose7 (t : T) (he : δ ≤ 1/10) (hρ : 0 ≤ ρ) (hr : ρ ≤ D.f/16)
    (hZ : Integrable Z mixed) (hz : Bound ρ Z G) (hg : total G ≤ 1/32) :
    ∃ F : Space δ, Integrable F mixed ∧ Bound ρ F (uniform (R D) G) ∧
      ∀ x y, value F x y = (field D t).value mixed x ((y:ℂ)+value Z x y) := by
  have : Nonempty T := ⟨t⟩
  let P := field D t
  let L := constant (E := profile δ)
  let V := fun k => L (Z k)
  have hV : Integrable V mixed := L.integrable_comp hZ
  have hv : Bound ρ V G := hz.contract fun k => constant_norm (Z k)
  have hi (q : ℕ) := ((CompositionFirst.coeff_graph P he (graph D t hr) q).1).integrable hρ
  choose U hU hu hx using fun q => powers hρ (hi q) hV (coeff7 D t he hr q) hv q
  obtain ⟨ha,hb⟩ := series_absolute (envelope_mass D).1.aemeasurable.ennreal_ofReal
    ((total_R D).trans_lt ENNReal.ofReal_lt_top) hg hU hu
  have hF := ha.integrable (one_le_joint _ hρ _)
  let ev : Curve (profile δ) →L[ℂ] Jet (profile δ) 1 := ContinuousMap.evalCLM ℂ 0
  refine ⟨fun k => ev (∑' q, U q k),ev.integrable_comp hF,
    hb.contract (fun k => ContinuousMap.norm_coe_le_norm _ _),?_⟩
  intro x y
  rw [value,synth_map ev hF]
  refine HasSum.unique ?_ (P.taylor (field_int_finite D t) he x y (small_shift hρ hZ hz hg x y))
  have h := (point 0 y).hasSum (KernelSeries.synth_hasSum ha hρ x)
  refine h.congr_fun (fun q => ?_)
  have hs : point 0 y (synth mixed V x) = value Z x y := by
    unfold V
    rw [synth_map L hZ]
    change coordCLM _ _ _ y (constant (synth mixed Z x) 0) = _
    rw [constant_apply]; rfl
  rw [hx,hs]
  congr 1
  rw [← synth_map (coordCLM (profile δ) 1 0 y) (hi q)]
  rfl

/-- For real graphs the reconstructed r₇ is exactly the physical rough
potential. No input Fourier mode has been removed from an atomic graph. -/
theorem physical7 (t : T) (he : δ ≤ 1/10) (hρ : 0 ≤ ρ)
    (hZ : Integrable Z mixed) (hz : Bound ρ Z G) (hg : total G ≤ 1/32)
    (hs : ∀ᵐ p ∂volume, D.rough t p ≠ 0 → p ∈ ExteriorGaussian.slab)
    (x : ℝ) (y : profile δ) {u : ℝ} (hu : value Z x y = u) :
    (field D t).value mixed x ((y:ℂ)+value Z x y) =
      D.b t • (ExteriorJets.potential D.α (D.rough t) (x/D.a t,(y:ℝ)+u) : ℂ) := by
  rw [hu,← Complex.ofReal_add]
  apply physical D t x _ hs
  apply CompositionCauchy.disc_inclusion he y.property
  rw [Metric.mem_closedBall,dist_eq_norm,Complex.ofReal_add,add_sub_cancel_left,← hu]
  exact (small_shift hρ hZ hz hg x y).le

/-- Fundamental theorem of calculus along the whole complex segment.
This identifies the integral definition of r₆ with the original
smooth-field difference from (st:N) at z=0. -/
theorem physical6 (t : T) (he : δ ≤ 1/10) (hρ : 0 ≤ ρ)
    (hB : Integrable B mixed) (hW : Integrable W mixed)
    (hb : Bound ρ B G) (hw : Bound ρ W H) (hg : total (G+H) ≤ 1/32)
    (x : ℝ) (y : profile δ) :
    value W x y * segmentIntegral (smooth D) t B W 0 x y =
      potential D t x ((y:ℂ) + (value B x y + value W x y)) -
      potential D t x ((y:ℂ) + value B x y) := by
  let P := (smooth D).field t
  let L (s : ℝ) := (y:ℂ) + (value B x y + (s:ℂ) * value W x y)
  have h₀ : Bound ρ (0 : Space δ) 0 := ae_of_all _ fun _ => by simp [← ofReal_norm]
  have h₀' : Integrable (0 : Space δ) mixed := integrable_zero _ _ _
  have hv : value (0 : Space δ) x y = 0 := by simp [value,synth]
  have hm : ∀ s ∈ Icc (0:ℝ) 1, L s ∈ discs := by
    intro s hs
    apply CompositionCauchy.disc_inclusion he y.property
    rw [Metric.mem_closedBall,dist_eq_norm]
    have hu := path_bound hb hw h₀
    have hh : total (G+H+0) ≤ 1/32 := by simpa using hg
    have hf := hh.trans_lt (show (1:ℝ≥0∞)/32 < ⊤ by finiteness)
    have hn := ((hu.graph (path_integrable hB hW h₀').1 hf).synth_bound hρ x).trans
      (ENNReal.toReal_mono (by finiteness) (hu.mass.trans hh))
    have hp := (point_norm ⟨s,hs⟩ y _).trans hn
    rw [path_synth hB hW h₀'] at hp
    have hx : L s - (y:ℂ) = point ⟨s,hs⟩ y
        (segment (synth mixed B x) (synth mixed W x) (synth mixed (0 : Space δ) x)) := by
      change _ = coordCLM _ _ _ y (segment _ _ _ ⟨s,hs⟩)
      rw [segment_apply,map_add,map_add,map_smul,map_smul]
      simp [L,value,synth,smul_eq_mul]
    rw [hx]
    exact hp.trans (by norm_num [ENNReal.toReal_div])
  have hi : IntegrableOn (fun s => P.value mixed x (L s)) (Icc (0:ℝ) 1) := by
    simpa only [hv,sub_zero,add_zero,P,L] using
      segment_integrable (smooth D) t he hρ hB hW h₀' hb hw h₀ (by simpa using hg) x y
  have hdiff : ∀ s ∈ uIcc (0:ℝ) 1, HasDerivAt (fun r => potential D t x (L r))
      (value W x y * P.value mixed x (L s)) s := by
    rw [uIcc_of_le zero_le_one]
    intro s hs
    have hs' : HasDerivAt L (value W x y) s := by
      have hx := ((hasDerivAt_id' (s:ℂ)).mul_const (value W x y)).comp_ofReal
      simpa only [L,one_mul] using (hx.const_add (value B x y)).const_add (y:ℂ)
    exact (smooth_deriv D t x (hm s hs)).scomp s hs'
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff
    ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr (hi.const_mul _))
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,
    integral_const_mul] at heq
  simpa only [segmentIntegral,L,hv,sub_zero,add_zero,P,Complex.ofReal_zero,
    Complex.ofReal_one,one_mul,zero_mul] using heq

def sixth (J K : Majorant) := star mixed J (uniform (M (smooth D)) K)
def seventh (ω : ℝ) (K : Majorant) := bump (ENNReal.ofReal ω⁻¹) (uniform (R D) K)

theorem sixth_bound (t : T) (he : δ ≤ 1/10) (hρ : 0 ≤ ρ) (hr : ρ ≤ D.f/16)
    (hB : Integrable B mixed) (hW : Integrable W mixed)
    (hb : Bound ρ B G) (hw : Bound ρ W H) (hg : total (G+H) ≤ 1/32)
    {w : ℝ} (hJ : Scaled ρ norm W (ENNReal.ofReal w) J) :
    ∃ F : Space δ, Integrable F mixed ∧ Scaled ρ norm F (ENNReal.ofReal w) (sixth D J (G+H)) ∧
      ∀ x y, value F x y =
        potential D t x ((y:ℂ) + (value B x y + value W x y)) -
        potential D t x ((y:ℂ) + value B x y) := by
  have h₀ : Bound ρ (0 : Space δ) 0 := ae_of_all _ fun _ => by simp [← ofReal_norm]
  have h₀' : Integrable (0 : Space δ) mixed := integrable_zero _ _ _
  obtain ⟨A,hA,ha,hx⟩ := average_graph (smooth D) t he hρ hr
    (path_integrable hB hW h₀') (path_bound hb hw h₀) (by simpa using hg)
  rw [add_zero] at ha
  obtain ⟨F,hF,hy,hs⟩ := transfer hρ hA ha hW
  refine ⟨F,hF,hs norm (norm_cont _) prod_one _ ENNReal.ofReal_ne_top _ hJ,?_⟩
  intro x y
  rw [value,hy,coordCLM_zero_prod,hx,integral_eq (smooth D) t hB hW h₀']
  exact physical6 D t he hρ hB hW hb hw hg x y

theorem sum_bound (hb : Bound ρ B G) (hw : Bound ρ W H) : Bound ρ (B+W) (G+H) := by
  filter_upwards [hb,hw] with k hk hk'
  rw [Pi.add_apply,Pi.add_apply]
  refine (mul_le_mul_right (eNorm_add_le _ _) _).trans ?_
  rw [mul_add]
  exact add_le_add hk hk'

theorem seventh_bound (t : T) (he : δ ≤ 1/10) (hρ : 0 ≤ ρ) (hr : ρ ≤ D.f/16)
    (hB : Integrable B mixed) (hW : Integrable W mixed)
    (hb : Bound ρ B G) (hw : Bound ρ W H) (hg : total (G+H) ≤ 1/32)
    {ω w : ℝ} (hω : 0 < ω) (hm : ω ≤ w) :
    ∃ F : Space δ, Integrable F mixed ∧ Scaled ρ norm F (ENNReal.ofReal w) (seventh D ω (G+H)) ∧
      ∀ x y, value F x y = (field D t).value mixed x ((y:ℂ) + value (B+W) x y) := by
  obtain ⟨F,hF,ha,hx⟩ := compose7 D t he hρ hr (hB.add hW) (sum_bound hb hw) hg
  refine ⟨F,hF,?_,hx⟩
  have hs : Scaled ρ norm F 1 (uniform (R D) (G+H)) := by
    simpa only [Bound,Scaled,sizeAt,ofReal_norm,one_mul] using ha
  apply hs.pay
  rw [← ENNReal.ofReal_mul (hω.le.trans hm),ENNReal.one_le_ofReal,← div_eq_mul_inv]
  exact (le_div_iff₀ hω).mpr (by simpa using hm)

end Composition

section Charge

open StripTimes StripLinearLow SourceCutoff
open scoped Gsqg.GraphFront

/-- The same density pays for both closed windows. The horizontal factor
is removed here, so it is counted once in the integrated cost. -/
def charge (l : ℝ) (G : Majorant) (k : ℝ) :=
  4 / tiny (nextScale l) * ((nonzero G k).toReal / (1+|k|))

theorem charge_nonneg (l : ℝ) (G : Majorant) (k : ℝ) : 0 ≤ charge l G k := by
  have hp := tiny_pos l
  unfold charge
  positivity

theorem charge_mass {l U A : ℝ} {G : Majorant} (hU : 0 ≤ U)
    (hm : AEMeasurable G mixed) (hg : total G ≤ ENNReal.ofReal U)
    (h : 4 / tiny (nextScale l) * U ≤ A) : Mass (charge l G) A := by
  have hM : AEMeasurable (nonzero G) mixed :=
    hm.indicator (measurableSet_singleton _).compl
  have hG := (total_nonzero G).trans hg
  have hfin : total (nonzero G) ≠ ⊤ := (hG.trans_lt ENNReal.ofReal_lt_top).ne
  have heq : massCost (charge l G) =
      fun k => (4 / tiny (nextScale l)) * (nonzero G k).toReal := by
    funext k
    rw [massCost,charge,mul_left_comm,mul_div_cancel₀ _ (by positivity)]
  refine ⟨charge_nonneg _ _,by simp [charge],?_,?_⟩
  · rw [heq]
    exact (integrable_toReal_of_lintegral_ne_top hM hfin).const_mul _
  · rw [heq,integral_const_mul,integral_toReal hM (ae_lt_top' hM hfin)]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg (by norm_num) (tiny_pos l).le)) h
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hG).trans_eq (ENNReal.toReal_ofReal hU)

variable {E : Set ℝ} [CompactSpace E] {w : ℝ} {G : Majorant}

/-- Replacing exceptional coefficients by zero preserves synthesis at each
time. This fixed truncation rule also preserves time measurability. -/
def clip (ρ w : ℝ) (G : Majorant) (k : ℝ) (u : Jet E 1) : Jet E 1 :=
  if TimeWeight.horizontal ρ k * ‖u‖ ≤ w * (G k).toReal then u else 0

theorem clip_ae {F : ℝ → Jet E 1} (hw : 0 ≤ w)
    (hm : AEMeasurable G mixed) (hg : total G < ⊤)
    (hs : Scaled ρ norm F (ENNReal.ofReal w) G) :
    F =ᵐ[mixed] fun k => clip ρ w G k (F k) := by
  filter_upwards [hs,ae_lt_top' hm hg.ne] with k hk hfin
  have hp : 0 ≤ TimeWeight.horizontal ρ k := by unfold TimeWeight.horizontal; positivity
  rw [Input.joint_eq,sizeAt,← ENNReal.ofReal_mul hp] at hk
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne) hk
  rw [ENNReal.toReal_ofReal (mul_nonneg hp (norm_nonneg _)),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal hw] at h
  exact (ite_eq_left h).symm

private theorem reweight (e u b : ℝ) (hb : 0 < b) : e * (2 * u) = e * b * u * (2/b) := by
  field_simp

private theorem reprice (w a b d : ℝ) (hd : 0 < d) :
    w*a*(2/b) = d*w/2 * (4/d*(a/b)) := by
  rw [div_eq_mul_inv (2:ℝ) b,div_eq_mul_inv a b]
  field_simp
  ring

theorem clip_bound (hw : 0 ≤ w) (G : Majorant) (l k : ℝ) (F : ℝ → Jet E 1) :
    Real.exp (ρ * |k|) * (2 * ‖nonzero (fun k => clip ρ w G k (F k)) k‖) ≤
      tiny (nextScale l) * w / 2 * charge l G k := by
  by_cases hk : k = 0
  · simp [hk,charge]
  rw [nonzero_apply _ hk,charge,nonzero_apply _ hk]
  have h : TimeWeight.horizontal ρ k * ‖clip ρ w G k (F k)‖ ≤ w * (G k).toReal := by
    unfold clip
    split
    · assumption
    · simpa using mul_nonneg hw (G k).toReal_nonneg
  have ht := tiny_pos l
  calc
    _ = TimeWeight.horizontal ρ k * ‖clip ρ w G k (F k)‖ * (2/(1+|k|)) := by
      unfold TimeWeight.horizontal
      exact reweight _ _ _ (by positivity)
    _ ≤ w * (G k).toReal * (2/(1+|k|)) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := reprice _ _ _ _ ht

theorem measurable_clip {ρ w : ℝ → ℝ} {F : ℝ → Jet E 1}
    (hρ : Measurable ρ) (hw : Measurable w) (hF : StronglyMeasurable F)
    (G : Majorant) (k : ℝ) :
    StronglyMeasurable fun s => clip (ρ s) (w s) G k (F s) := by
  have hm : Measurable (fun s => TimeWeight.horizontal (ρ s) k) :=
    ((hρ.mul_const _).exp).mul_const _
  exact StronglyMeasurable.ite (measurableSet_le (hm.mul hF.norm.measurable)
    (hw.mul_const _)) hF stronglyMeasurable_const

theorem measurable_weight (T h r₀ ω : ℝ) : Measurable (weight T h r₀ ω) := by
  unfold weight EvolutionFrozen.radius
  exact Measurable.ite measurableSet_Iio measurable_const (by fun_prop)

def reindex {E' : Set ℝ} [CompactSpace E'] (e : E = E') :
    Jet E 1 ≃ₗᵢ[ℂ] Jet E' 1 := by
  subst E'
  exact LinearIsometryEquiv.refl _ _

def output (F : Weighted.Front) (ρ w : ℝ → ℝ) (G : Majorant)
    (U : ℝ → Space F.ε) (k s : ℝ) : J F :=
  reindex (KernelProfile.both_eq F).symm
    (nonzero (fun j => clip (ρ s) (w s) G j (U s j)) k)

variable {l μ T₀ h r₀ ω a : ℝ} {n₆ n₇ : ℕ} {lam r : ℝ → ℝ}
    {F : Weighted.Front} {U : ℝ → Space F.ε}

theorem measurable_output (hr : Measurable r)
    (k : ℝ) (hu : StronglyMeasurable (fun s => U s k)) :
    StronglyMeasurable (output F r (weight T₀ h r₀ ω) G U k) := by
  unfold output
  by_cases hk : k = 0
  · simpa [hk] using (stronglyMeasurable_const :
      StronglyMeasurable (fun _ : ℝ => (0 : J F)))
  simp only [nonzero_apply _ hk]
  exact (reindex (KernelProfile.both_eq F).symm).continuous.comp_stronglyMeasurable
    (measurable_clip hr (measurable_weight ..) hu G k)

theorem windows (p : Prices l μ T₀ h r₀ ω n₆ n₇)
    (ht : a ≤ -T₀) (hlam : ∀ s ∈ Icc a 0, 0 ≤ lam s) (k : ℝ) :
    Output l μ T₀ h r₀ ω a k n₇ lam r
      (output F r (weight T₀ h r₀ ω) G U k) (fun _ => 0) (charge l G k) := by
  refine criteria p (charge_nonneg _ _ _) ht hlam ?_
  intro s _
  simpa only [output,LinearIsometryEquiv.norm_map,norm_zero,mul_zero,add_zero] using
    clip_bound (ρ := r s) (p.weights.omega.le.trans (p.weights.low s)) G l k (U s)

theorem source (p : Prices l μ T₀ h r₀ ω n₆ n₇)
    (ht : a ≤ -T₀) (hlam : ∀ s ∈ Icc a 0, 0 ≤ lam s) (hr : Measurable r) (k : ℝ)
    (hu : StronglyMeasurable (fun s => U s k)) :
    let g := charge l G k
    let N := output F r (weight T₀ h r₀ ω) G U k
    Raw (q l) μ a T₀ h r₀ ω (tiny (nextScale l)) |k| g g lam r N (fun _ => 0) ∧
      StripLinearSplit.SourceJets (q l) μ T₀ h r₀ ω (tiny (nextScale l)) |k| g g n₇ r N
        (fun _ => 0) := by
  let hw := windows (G := G) (U := U) (r := r) p ht hlam k
  exact ⟨hw.raw (measurable_output hr k hu).aestronglyMeasurable aestronglyMeasurable_const,hw.jets⟩

end Charge

section Scale

open Real StripTimes StripLinearLow StripSourceSix
open ExteriorSmooth (bandwidth)
open SourceCutoff (Mass tiny_pos)

variable {α lo C c₀ c₁ m l : ℝ}

def base (l c₀ f : ℝ) (n : ℕ) :=
  q l ^ n * StripWave.amplitude (nextScale l) f (-FirstScale.duration c₀ f (nextScale l))

theorem base_pos (hl : 0 < l) (c₀ f : ℝ) (n : ℕ) : 0 < base l c₀ f n := by
  have hx : 0 < nextScale l := Real.rpow_pos_of_pos hl _
  have hq := q_pos l
  unfold base StripWave.amplitude StripWave.terminal
  positivity

/-- The exponentially small rough exterior absorbs the full inverse
early weight, including the L^78 loss, with two epsilon factors left. -/
theorem rough_ratio (hc : 0 < c₁) (h₀ : c₀ ≤ c₁/16) :
    ∀ᶠ l : ℝ in atTop, ∀ {f : ℝ}, 0 < f → ∀ n : ℕ,
      exp (-(c₁ * nextScale l)/2) ≤ base l c₀ f n * epsilon l ^ 2 := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    power_absorbed 1 (5/4 * (78:ℕ)) zero_lt_one,
    log_losses 0 1 2 (by norm_num : (0:ℝ) < 5/4) (by norm_num : (1:ℝ)/12 < 5/4)
      (by positivity : 0 < c₁/4)] with l hl hp hlog
  intro f hf n
  have hL : 0 < nextScale l := Real.rpow_pos_of_pos hl _
  have hq := q_pos l
  have hq' : nextScale l ^ 78 ≤ q l := by
    rw [one_mul,Real.rpow_one,Real.rpow_mul hl.le,Real.rpow_natCast] at hp
    exact hp
  rw [base,StripWave.amplitude_at_join hL hf]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (by unfold StripWave.terminal; positivity)
      (one_le_pow₀ (q_ge_one l))) (sq_nonneg _))
  rw [StripWave.terminal,mul_assoc,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left hq' (exp_pos _).le).trans ?_
  rw [epsilon_eq hl,← log_le_log_iff (by positivity) (by positivity),
    log_mul (exp_pos _).ne' hq.ne',log_exp,log_mul (exp_pos _).ne'
      (by positivity),log_pow,log_exp,log_exp]
  have hC := mul_le_mul_of_nonneg_right h₀ hL.le
  have hp' := mul_pos hc hL
  unfold nextScale at *
  norm_num
  linarith only [hC,hp',hlog]

theorem payoff (ha : 0 < α) {K : ℝ} (hK : 0 ≤ K) :
    ∀ᶠ l : ℝ in atTop, 4 / tiny (nextScale l) * (K * epsilon l ^ 2) ≤ epsilon l / 64 ∧
      epsilon l / 64 ≤ q l ^ (-(1/6):ℝ) / 32 := by
  filter_upwards [SourceCutoff.absorb ha (C := 256*K) (by positivity) 0 0,
    strip_comparisons ha zero_lt_one (1/6) 0] with l h he
  have hp := tiny_pos l
  have hm := SourceCutoff.length_pos α 0 l
  rw [pow_zero,mul_one] at h
  constructor
  · have h' := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (Real.rpow_nonneg hm.le (-α)) : epsilon l^2 ≤ _) (show 0 ≤ 256*K by positivity)
    rw [div_mul_eq_mul_div,div_le_div_iff₀ hp (by norm_num : (0:ℝ) < 64)]
    linarith only [h'.trans h]
  · have := he.2.2.1
    linarith [show 0 < epsilon l from exp_pos _]

theorem sixth_total [Nonempty T] {J K : Majorant} {A U : ℝ} (hA : 0 ≤ A)
    (hj : total J ≤ ENNReal.ofReal A) (hk : total K ≤ 1/32)
    (hm : total (M (smooth D)) ≤ ENNReal.ofReal U) :
    total (sixth D J K) ≤ ENNReal.ofReal (A*(16*U)) := by
  rw [ENNReal.ofReal_mul hA,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 16)]
  norm_num
  refine (star_total ..).trans (mul_le_mul' hj ?_)
  exact (uniform_total (smooth D).envelope_mass.1.aemeasurable.ennreal_ofReal hk).trans
    (mul_le_mul_right hm _)

theorem seventh_measurable [Nonempty T] (ω : ℝ) (K : Majorant) :
    AEMeasurable (seventh D ω K) mixed := aemeasurable_const.fun_mul
  (uniform_measurable (envelope_mass D).1.aemeasurable.ennreal_ofReal K)

theorem seventh_total [Nonempty T] {K : Majorant} {ω U : ℝ} (hω : 0 < ω)
    (hk : total K ≤ 1/32) (hm : total (R D) ≤ ENNReal.ofReal (ω*U)) :
    total (seventh D ω K) ≤ ENNReal.ofReal (16*U) := by
  rw [seventh,bump_total ENNReal.ofReal_ne_top]
  refine le_trans (mul_le_mul_right ((uniform_total
    (envelope_mass D).1.aemeasurable.ennreal_ofReal hk).trans (mul_le_mul_right hm _)) _) ?_
  rw [mul_left_comm,← ENNReal.ofReal_mul (inv_pos.mpr hω).le,
    inv_mul_cancel_left₀ hω.ne',
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 16)]
  norm_num

theorem clean_late (D : LateData α C c₁ lo m l)
    (hα : 0 < α) (ha : α < 1) (hC : 0 < C) (hm : 0 ≤ m) (hlo : 0 < lo)
    (hΞ : 2 * bandwidth C (count m l) (width α l) ≤ 1) :
    (smooth (D.input hα ha hC hm hlo hΞ)).cost = smoothPart C α m l D.f := by
  rw [clean_cost]
  simp only [Input.U,LateData.input,smoothPart,polynomialCost]
  ring

set_option maxRecDepth 4096 in
/-- Both terms have a single density on the two windows, including
the common endpoint. The estimates are uniform in the physical data
and the exponent of Q in the early weight. -/
theorem budgets (hα : 0 < α) (ha : α < 1) (hC : 0 < C) (hm : 0 ≤ m)
    (hlo : 0 < lo) (hc : 0 < c₁) (h₀ : c₀ ≤ c₁/16) {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ l : ℝ in atTop, ∃ hΞ : 2 * bandwidth C (count m l) (width α l) ≤ 1,
      ∀ (D : LateData α C c₁ lo m l) (n : ℕ) (J K : Majorant),
        total J ≤ ENNReal.ofReal A → total K ≤ 1/32 →
        let d := D.input hα ha hC hm hlo hΞ
        let ω := base l c₀ D.f n
        Mass (charge l (sixth d J K)) (epsilon l / 64) ∧
          Mass (charge l (seventh d ω K)) (epsilon l / 64) ∧
          epsilon l / 64 ≤ q l ^ (-(1/6):ℝ) / 32 := by
  filter_upwards [eventually_gt_atTop (0:ℝ),bandwidth_small hα C m,
    smooth_small hC hα hm hlo,ExteriorJets.psi_small hα ha hlo hc,rough_ratio hc h₀,
    payoff hα (K := A * (16 * (1+lo⁻¹))) (by positivity),
    payoff hα (K := 16 * (1+lo⁻¹)) (by positivity)] with l hl hΞ hs hr hg h₆ h₇
  refine ⟨hΞ,?_⟩
  intro D n J K hj hk d ω
  have : Nonempty (Icc D.t₀ D.T) := ⟨⟨D.t₀,left_mem_Icc.mpr D.late.rescale.start⟩⟩
  have hω : 0 < ω := base_pos hl c₀ D.f n
  have hf : lo ≤ d.f := D.floor
  have hp := hlo.trans_le hf
  have hi : 1 + d.f⁻¹ ≤ 1 + lo⁻¹ := by
    simpa only [one_div] using add_le_add (le_refl (1:ℝ)) (one_div_le_one_div_of_le hlo hf)
  have hM : total (M (smooth d)) ≤ ENNReal.ofReal ((1+lo⁻¹)*epsilon l^2) := by
    refine (M_total _).trans (ENNReal.ofReal_le_ofReal ?_)
    have hc' : (smooth d).cost ≤ epsilon l^2 := by
      rw [show (smooth d).cost = _ from clean_late D hα ha hC hm hlo hΞ]
      exact (hs D.floor).trans (half_le_self (sq_nonneg _))
    exact (mul_le_mul_of_nonneg_left hc' (show 0 ≤ 1+d.f⁻¹ by positivity)).trans
      (mul_le_mul_of_nonneg_right hi (sq_nonneg _))
  have hR : total (R d) ≤ ENNReal.ofReal (ω*((1+lo⁻¹)*epsilon l^2)) := by
    rw [total_R]
    apply ENNReal.ofReal_le_ofReal
    have hr' : (∫ k, density d k) ≤ ω*epsilon l^2 :=
      (hr D.floor D.thin D.late D.join D.θ D.rough).2.trans (hg hp n)
    rw [mul_left_comm ω]
    exact (mul_le_mul_of_nonneg_left hr' (by positivity)).trans
      (mul_le_mul_of_nonneg_right hi (by positivity))
  have h6 := sixth_total d hA hj hk hM
  have h7 := seventh_total d hω hk hR
  rw [← mul_assoc (16:ℝ),← mul_assoc A] at h6
  rw [← mul_assoc (16:ℝ)] at h7
  exact ⟨charge_mass (by positivity) (Wiener.measurable_star ..).aemeasurable h6 h₆.1,
    charge_mass (by positivity) (seventh_measurable d ω K) h7 h₇.1,h₇.2⟩

end Scale

section Wave

open scoped Gsqg.GraphFront

variable {F : Weighted.Front} {I : Set ℝ} {r b : ℝ → ℝ} {A : ℝ}
    {x : ℝ → ℤ → SourceTail.J F 1} {g : ℤ → ℝ}

def atoms (g : ℤ → ℝ) (k : ℝ) := ENNReal.ofReal (Mixed.assemble 0 g k)

theorem atoms_control (h : SourceTail.Bound I 2 r b x A g) :
    AEMeasurable (atoms g) mixed ∧ total (atoms g) ≤ ENNReal.ofReal A := by
  have hz : Integrable (0 : ℝ → ℝ) volume := integrable_zero _ _ _
  have hi := integrable_assemble_iff.mpr ⟨hz,h.sum.norm⟩
  have hp : ∀ᵐ k ∂mixed, 0 ≤ Mixed.assemble 0 g k := by
    refine ae_of_all _ fun k => ?_
    by_cases hk : k ∈ range Mixed.integers
    · obtain ⟨j,rfl⟩ := hk
      rw [Mixed.integers_apply,assemble_int]
      exact h.pos _
    simp [Mixed.assemble,hk]
  refine ⟨hi.1.aemeasurable.ennreal_ofReal,?_⟩
  unfold total atoms
  rw [← ofReal_integral_eq_lintegral_ofReal hi hp, integral_assemble hz h.sum.norm]
  simpa using ENNReal.ofReal_le_ofReal h.cost

def wave (F : Weighted.Front) (x : ℤ → SourceTail.J F 1) : Space F.ε :=
  assemble 0 (fun k => reindex (KernelProfile.both_eq F) (x k))

theorem wave_control (h : SourceTail.Bound I 2 r b x A g)
    {s : ℝ} (hs : s ∈ I) (hb : 0 ≤ b s) (hr : 0 ≤ r s) :
    Integrable (wave F (x s)) mixed ∧
      Scaled (r s) norm (wave F (x s)) (ENNReal.ofReal (b s)) (atoms g) := by
  have hh (k : ℤ) :
      TimeWeight.horizontal (r s) k * ‖x s k‖ ≤ b s * g k := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (h.le s hs k)
    rw [TimeWeight.horizontal,SourceTail.W,mul_comm]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by simp) (by norm_num)) (by positivity)
  have hs' : Summable (fun k => ‖x s k‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k =>
      (le_mul_of_one_le_left (norm_nonneg _) (show 1 ≤ TimeWeight.horizontal (r s) k from
        one_le_mul_of_one_le_of_one_le (Real.one_le_exp_iff.mpr (by positivity))
          (by simp))).trans (hh k)) (h.sum.mul_left _)
  constructor
  · rw [wave,integrable_assemble_iff]
    refine ⟨integrable_zero _ _ _,?_⟩
    simpa only [LinearIsometryEquiv.norm_map] using hs'
  refine ae_of_all _ fun k => ?_
  rw [Input.joint_eq,sizeAt,wave,atoms]
  by_cases hk : k ∈ range Mixed.integers
  · obtain ⟨j,rfl⟩ := hk
    rw [Mixed.integers_apply,assemble_int,assemble_int,LinearIsometryEquiv.norm_map,
      ← ENNReal.ofReal_mul hb,← ENNReal.ofReal_mul (by unfold TimeWeight.horizontal; positivity)]
    exact ENNReal.ofReal_le_ofReal (hh j)
  simp [Mixed.assemble,hk]

def waveCap (B : ℝ) (g : ℤ → ℝ) := bump (ENNReal.ofReal B) (atoms g)

theorem wave_bound {B : ℝ} (h : SourceTail.Bound I 2 r b x A g)
    {s : ℝ} (hs : s ∈ I) (hb : 0 ≤ b s) (hr : 0 ≤ r s) (hu : b s ≤ B) :
    Bound (r s) (wave F (x s)) (waveCap B g) := by
  filter_upwards [(wave_control h hs hb hr).2] with k hk
  rw [sizeAt,ofReal_norm] at hk
  exact hk.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hu) _)

theorem wave_add {B : ℝ} (hB : 0 ≤ B) (h : SourceTail.Bound I 2 r b x A g)
    {G : Majorant} {U : ℝ} (hU : 0 ≤ U) (hg : total G ≤ ENNReal.ofReal U)
    (hc : U + B*A ≤ 1/32) : total (G+waveCap B g) ≤ 1/32 := by
  have hm := atoms_control h
  have hm' : AEMeasurable (waveCap B g) mixed := aemeasurable_const.fun_mul hm.1
  simp only [total,Pi.add_apply]
  rw [lintegral_add_right' _ hm']
  change total G + total (bump (ENNReal.ofReal B) (atoms g)) ≤ _
  rw [bump_total ENNReal.ofReal_ne_top]
  refine (add_le_add hg (mul_le_mul_right hm.2 _)).trans ?_
  have ha := (tsum_nonneg h.pos).trans h.cost
  rw [← ENNReal.ofReal_mul hB,← ENNReal.ofReal_add hU (by positivity)]
  exact (ENNReal.ofReal_le_ofReal hc).trans_eq (by norm_num [ENNReal.ofReal_div_of_pos])

end Wave

section Selection

open TopologicalSpace

open StripTimes StripLinearLow SourceCutoff
open scoped Gsqg.GraphFront

variable {l μ T₀ h r₀ ω a : ℝ} {n₆ n₇ : ℕ} {lam r : ℝ → ℝ}
    {F : Weighted.Front} {G : Majorant}

/-- Measurability needs only the physical values, not continuity of
the vertical derivative in time or measurable Fourier choices. -/
theorem measurable_jet {I : Type*} [MeasurableSpace I]
    {U : I → Jet (profile F.ε) 1}
    (hu : ∀ y, Measurable (fun t => coordCLM _ _ 0 y (U t))) : StronglyMeasurable U := by
  have hE : LocalPieces (profile F.ε) := by
    rw [← KernelProfile.both_eq]
    exact GraphFront.both_local F
  have : Nonempty (profile F.ε) := ⟨⟨1,Or.inl
    ⟨sub_le_self _ F.small.1.le,le_add_of_nonneg_right F.small.1.le⟩⟩⟩
  let read (u : Jet (profile F.ε) 1) (n : ℕ) : ℂ :=
    coordCLM _ _ 0 (denseSeq (profile F.ε) n) u
  have hi : Function.Injective read := by
    intro u v heq
    apply coord_zero_injective _ _ hE (ModeLeibniz.unique F.small.1)
    exact ContinuousMap.ext fun y => congrFun ((denseRange_denseSeq _).equalizer
      (coord _ _ 0 u).continuous (coord _ _ 0 v).continuous heq) y
  have hc : Continuous read := continuous_pi fun _ => (coordCLM _ _ _ _).continuous
  borelize (Jet (profile F.ε) 1)
  exact Measurable.stronglyMeasurable ((hc.measurableEmbedding hi).measurable_comp_iff.mp
    (Measurable.of_eval fun n => hu (denseSeq _ n)))

def chosen (r w : ℝ → ℝ) (G : Majorant)
    (U : ℝ → Space F.ε) (s : ℝ) : Space F.ε :=
  fun k => clip (r s) (w s) G k (U s k)

theorem output_joint {U : ℝ → Space F.ε} {w : ℝ → ℝ}
    (hr : Measurable r) (hw : Measurable w) (hG : AEMeasurable G mixed)
    (hu : StronglyMeasurable (Function.uncurry U)) (a : ℝ) :
    AEStronglyMeasurable (Function.uncurry (output F r w G U))
      (mixed.prod (volume.restrict (Ioc a 0))) := by
  have hv : StronglyMeasurable (fun p : ℝ × ℝ => U p.2 p.1) :=
    hu.comp_measurable measurable_swap
  have hl : Measurable (fun p : ℝ × ℝ => TimeWeight.horizontal (r p.2) p.1 * ‖U p.2 p.1‖) := by
    apply Measurable.mul _ hv.norm.measurable
    unfold TimeWeight.horizontal
    fun_prop
  have hr' : Measurable (fun p : ℝ × ℝ => w p.2 * (hG.mk G p.1).toReal) :=
    (hw.comp measurable_snd).mul (hG.measurable_mk.ennreal_toReal.comp measurable_fst)
  have hclip : StronglyMeasurable
      (fun p : ℝ × ℝ => clip (r p.2) (w p.2) (hG.mk G) p.1 (U p.2 p.1)) :=
    StronglyMeasurable.ite (measurableSet_le hl hr') hv stronglyMeasurable_const
  have hh := (reindex (KernelProfile.both_eq F).symm).continuous.comp_stronglyMeasurable
    (hclip.indicator (((measurableSet_singleton (0:ℝ)).compl).preimage measurable_fst))
  refine hh.aestronglyMeasurable.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp hG.ae_eq_mk] with p hp
  change G p.1 = hG.mk G p.1 at hp
  simp only [output,Function.uncurry,nonzero,Set.indicator,Set.mem_preimage,clip,hp]
  split_ifs <;> rfl

structure Solution (F : Weighted.Front) (l μ T₀ h r₀ ω a : ℝ) (n₇ : ℕ)
    (lam r : ℝ → ℝ) (G : Majorant)
    (P : Icc a 0 → ℝ → profile F.ε → ℂ) (U : ℝ → Space F.ε) : Prop where
  integrable : ∀ s : Icc a 0, Integrable (chosen (F := F) r (weight T₀ h r₀ ω) G U s) mixed
  inverse : ∀ (s : Icc a 0) x y,
    value (chosen (F := F) r (weight T₀ h r₀ ω) G U s) x y = P s x y
  raw : ∀ k,
    let g := charge l G k
    let N := output F r (weight T₀ h r₀ ω) G U k
    Raw (q l) μ a T₀ h r₀ ω (tiny (nextScale l)) |k| g g lam r N (fun _ => 0) ∧
      StripLinearSplit.SourceJets (q l) μ T₀ h r₀ ω (tiny (nextScale l)) |k| g g n₇ r N
        (fun _ => 0)
  zero : ∀ s, output F r (weight T₀ h r₀ ω) G U 0 s = 0
  representative : StronglyMeasurable (Function.uncurry U)
  joint : AEStronglyMeasurable (Function.uncurry (output F r (weight T₀ h r₀ ω) G U))
    (mixed.prod (volume.restrict (Ioc a 0)))

/-- Obtain the raw and jet estimates without assuming measurability of
the output frequencies, given measurable physical values. The projection
is applied to the representative only after the full inverse identity. -/
theorem select (p : Prices l μ T₀ h r₀ ω n₆ n₇)
    (ht : a ≤ -T₀) (hlam : ∀ s ∈ Icc a 0, 0 ≤ lam s) (hr : Measurable r)
    (hG : AEMeasurable G mixed) (hg : total G < ⊤)
    {P : Icc a 0 → ℝ → profile F.ε → ℂ}
    (hm : ∀ x y, Measurable (fun t => P t x y))
    (hp : ∀ s : Icc a 0, ∃ V : Space F.ε, Integrable V mixed ∧
      Scaled (r s) norm V (ENNReal.ofReal (weight T₀ h r₀ ω s)) G ∧
      ∀ x y, value V x y = P s x y) :
    ∃ U : ℝ → Space F.ε, Solution F l μ T₀ h r₀ ω a n₇ lam r G P U := by
  choose V hv hs hx using hp
  have hu (x : ℝ) : StronglyMeasurable fun s => synth mixed (V s) x := by
    apply measurable_jet (F := F)
    intro y
    change Measurable (fun s => value (V s) x y)
    simpa only [hx] using (show Measurable (fun s => P s x y) from hm x y)
  obtain ⟨W,hw,he⟩ := SourceMeasurable.representative V hv hu
  have ha := ht.trans (neg_nonpos.mpr p.ht)
  let U := W ∘ projIcc a 0 ha
  have he' (s : Icc a 0) : V s =ᵐ[mixed] chosen (F := F) r (weight T₀ h r₀ ω) G U s := by
    have hc := clip_ae (p.weights.omega.le.trans (p.weights.low s)) hG hg (hs s)
    refine hc.trans ?_
    filter_upwards [he s] with k hk
    unfold chosen U
    rw [Function.comp_apply,projIcc_of_mem ha s.property,hk]
  have hU : StronglyMeasurable (Function.uncurry U) := hw.comp_measurable
    (((continuous_projIcc (h := ha)).measurable.comp measurable_fst).prodMk measurable_snd)
  refine ⟨U,fun s => (hv s).congr (he' s),?_,?_,by simp [output],hU,
    output_joint hr (measurable_weight ..) hG hU a⟩
  · intro s x y
    rw [value,← synth_congr (he' s)]
    exact hx s x y
  · intro k
    apply source p ht hlam hr k
    exact hw.comp_measurable ((continuous_projIcc (h := ha)).measurable.prodMk measurable_const)

end Selection

section PhysicalTime

variable {I : Type*} [MeasurableSpace I]
open ExteriorSmooth (low cutHat hat_eq)

/-- Only joint measurability of the physical Taylor data is used for
the polynomial part of the exterior field. -/
theorem smooth_time {τ : I → T} (ha : Measurable fun t => D.a (τ t))
    (hb : Measurable fun t => D.b (τ t))
    (hs : ∀ q ≤ D.N, Measurable (fun p : I × ℝ => D.smooth (τ p.1) q p.2))
    {z : I → ℂ} (hz : Measurable z) (x : ℝ) :
    Measurable (fun t => potential D (τ t) x (z t)) := by
  have mh (q : ℕ) (hq : q ≤ D.N) :
      Measurable (fun p : I × ℝ => ExteriorSmooth.hat (D.smooth (τ p.1) q) p.2) := by
    simp_rw [ExteriorSmooth.hat_eq,Complex.real_smul]
    apply Measurable.const_mul
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    apply Measurable.stronglyMeasurable
    exact Measurable.mul (by fun_prop)
      ((hs q hq).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have ml (q : ℕ) (hq : q ≤ D.N) :
      Measurable fun t => low D.χ (D.smooth (τ t) q) (x / D.a (τ t)) := by
    unfold low ExteriorSmooth.synth ExteriorSmooth.wave cutHat
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    apply Measurable.stronglyMeasurable
    refine Measurable.mul ?_ (Measurable.mul ?_ (mh q hq))
    · exact (Measurable.mul (Measurable.const_mul
        measurable_snd.complex_ofReal Complex.I)
        ((measurable_const.div (ha.comp measurable_fst)).complex_ofReal)).cexp
    · exact (D.cutoff.continuous.measurable.comp measurable_snd).complex_ofReal
  unfold potential ExteriorSmooth.sharp ExteriorSmooth.series
  apply hb.smul
  apply Finset.measurable_fun_sum
  intro q hq
  exact Measurable.mul (by fun_prop) (ml q (Nat.le_of_lt_succ (Finset.mem_range.mp hq)))

end PhysicalTime

section Application

open StripTimes StripLinearLow SourceCutoff
open scoped Gsqg.GraphFront

variable {F : Weighted.Front} {l μ T₀ h r₀ ω a : ℝ} {n₆ n₇ : ℕ}
    {lam r : ℝ → ℝ} {G J H : Majorant}

theorem band {y : profile δ} {z : ℝ}
    (he : δ ≤ 1/10) (hz : |z| < 3/20) : |(y:ℝ)+z| ∈ Icc (1/2:ℝ) (3/2) := by
  obtain ⟨hz₁,hz₂⟩ := abs_lt.mp hz
  rcases y.property with h|h
  · have ⟨h₁,h₂⟩ : (1:ℝ)-δ ≤ y ∧ (y:ℝ) ≤ 1+δ := h
    rw [abs_of_nonneg (by linarith)]
    constructor <;> linarith
  · have ⟨h₁,h₂⟩ : (-1:ℝ)-δ ≤ y ∧ (y:ℝ) ≤ -1+δ := h
    rw [abs_of_nonpos (by linarith)]
    constructor <;> linarith

theorem value_add {B W : Space δ} (hB : Integrable B mixed) (hW : Integrable W mixed)
    (x : ℝ) (y : profile δ) : value (B+W) x y = value B x y + value W x y := by
  unfold value synth
  rw [← map_add,← integral_add (Push.integrable_phase (S := fun k => k) hB measurable_id x)
    (Push.integrable_phase (S := fun k => k) hW measurable_id x)]
  simp only [Pi.add_apply, smul_add]

/-- Physical inputs to the exterior residual calculation. The two graphs
are the slow background and the travelling wave with its tail. -/
structure Graphs (D : Input T) (τ : Icc a 0 → T) (F : Weighted.Front)
    (r w : ℝ → ℝ) (B W : Icc a 0 → Space F.ε) (G H J : Majorant) : Prop where
  small : F.ε ≤ 1/10
  radii : ∀ s : Icc a 0, r s ∈ Icc 0 (D.f/16)
  background : ∀ s : Icc a 0, Integrable (B s) mixed ∧ Bound (r s) (B s) G
  travel : ∀ s : Icc a 0, Integrable (W s) mixed ∧ Bound (r s) (W s) H ∧
    Scaled (r s) norm (W s) (ENNReal.ofReal (w s)) J
  room : total (G+H) ≤ 1/32
  finite : total J < ⊤
  slow : ∀ x y, Measurable (fun s => value (B s) x y)
  real : ∀ s x y, value (B s + W s) x y = ((value (B s + W s) x y).re : ℂ)
  graph : ∀ x y, Continuous (fun s => (value (B s + W s) x y).re)
  dilation : Continuous (D.a ∘ τ)
  reciprocal : Measurable (D.b ∘ τ)
  polynomial : ∀ q ≤ D.N, Measurable (fun p : Icc a 0 × ℝ => D.smooth (τ p.1) q p.2)
  rough : Continuous (D.rough ∘ τ)
  slab : ∀ t : Icc a 0, ∀ᵐ p ∂volume, D.rough (τ t) p ≠ 0 → p ∈ ExteriorGaussian.slab

variable {τ : Icc a 0 → T} {B W : Icc a 0 → Space F.ε} {w : ℝ → ℝ}

def r6 (τ : Icc a 0 → T) (B W : Icc a 0 → Space δ) (s : Icc a 0)
    (x : ℝ) (y : profile δ) : ℂ :=
  potential D (τ s) x ((y:ℂ)+value (B s + W s) x y) -
    potential D (τ s) x ((y:ℂ)+value (B s) x y)

def r7 (τ : Icc a 0 → T) (B W : Icc a 0 → Space δ) (s : Icc a 0)
    (x : ℝ) (y : profile δ) : ℂ :=
  D.b (τ s) • (ExteriorJets.potential D.α (D.rough (τ s))
    (x/D.a (τ s),(y:ℝ)+(value (B s + W s) x y).re) : ℂ)

variable {D}

theorem r6_time (d : Graphs D τ F r w B W G H J) (x : ℝ) (y : profile F.ε) :
    Measurable fun s => r6 D τ B W s x y := by
  have h (z : Icc a 0 → ℂ) (hz : Measurable z) :=
    smooth_time D (τ := τ) d.dilation.measurable d.reciprocal d.polynomial
      (z := fun t => (y:ℂ) + z t) (measurable_const.add hz) x
  have hm : Measurable (fun s => value (B s + W s) x y) := by
    have he : (fun s => value (B s + W s) x y) =
        (fun s => ((value (B s+W s) x y).re : ℂ)) := funext fun s => d.real s x y
    rw [he]
    exact (Complex.continuous_ofReal.comp (d.graph x y)).measurable
  exact (h _ hm).sub (h _ (d.slow x y))

theorem r7_time (d : Graphs D τ F r w B W G H J) (x : ℝ) (y : profile F.ε) :
    Measurable fun s => r7 D τ B W s x y := by
  let X s := x / D.a (τ s)
  let Y s := (y:ℝ) + (value (B s + W s) x y).re
  have hx : Continuous X :=
    continuous_const.div d.dilation (fun s => (D.dil_pos _).ne')
  have hy : Continuous Y := continuous_const.add (d.graph x y)
  have hy' (s) : |Y s| ∈ Icc (1/2 : ℝ) (3/2) := by
    apply band (y := y) d.small
    have hs := small_shift (d.radii s).1 ((d.background s).1.add (d.travel s).1)
      (sum_bound (d.background s).2 (d.travel s).2.1) d.room x y
    exact (Complex.abs_re_le_norm _).trans_lt hs
  have hc : Continuous (fun s => ExteriorJets.potential D.α (D.rough (τ s)) (X s,Y s)) :=
    ExteriorJets.continuous_partials D.positive D.subcritical hx hy d.rough
      (fun s => D.mass (τ s)) d.slab hy' 0 0
  exact d.reciprocal.smul (Complex.continuous_ofReal.comp hc).measurable

/-- Identify both physical residuals on the entire closed time interval,
then project the outputs. Measurability is proved from H3/H4 and the
physical background and wave, before the linear solver is applied. -/
theorem residuals (p : Prices l μ T₀ h r₀ ω n₆ n₇)
    (ht : a ≤ -T₀) (hlam : ∀ s ∈ Icc a 0, 0 ≤ lam s) (hr : Measurable r)
    (d : Graphs D τ F r (weight T₀ h r₀ ω) B W G H J) :
    (∃ U, Solution F l μ T₀ h r₀ ω a n₇ lam r (sixth D J (G+H)) (r6 D τ B W) U) ∧
    (∃ U, Solution F l μ T₀ h r₀ ω a n₇ lam r (seventh D ω (G+H)) (r7 D τ B W) U) := by
  have : Nonempty T := ⟨τ ⟨0,ht.trans (neg_nonpos.mpr p.ht),le_rfl⟩⟩
  constructor
  · refine select p ht hlam hr (Wiener.measurable_star ..).aemeasurable ?_ (r6_time d) ?_
    · have hm := uniform_total (smooth D).envelope_mass.1.aemeasurable.ennreal_ofReal d.room
      exact (star_total ..).trans_lt (ENNReal.mul_lt_top d.finite
        ((hm.trans (mul_le_mul_right (M_total (smooth D)) _)).trans_lt (by finiteness)))
    intro s
    obtain ⟨hB,hb⟩ := d.background s
    obtain ⟨hW,hw,hj⟩ := d.travel s
    obtain ⟨V,hV,hv,hx⟩ := sixth_bound D (τ s) d.small (d.radii s).1 (d.radii s).2
      hB hW hb hw d.room hj
    refine ⟨V,hV,hv,?_⟩
    intro x y
    rw [hx,r6,value_add hB hW]
  · refine select p ht hlam hr (seventh_measurable D ω _) ?_ (r7_time d) ?_
    · rw [seventh,bump_total ENNReal.ofReal_ne_top]
      have hm := uniform_total (envelope_mass D).1.aemeasurable.ennreal_ofReal d.room
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hm.trans_lt (by
        change 16 * total (R D) < ⊤
        rw [total_R]
        finiteness))
    intro s
    obtain ⟨hB,hb⟩ := d.background s
    obtain ⟨hW,hw,_⟩ := d.travel s
    obtain ⟨V,hV,hv,hx⟩ := seventh_bound D (τ s) d.small (d.radii s).1 (d.radii s).2
      hB hW hb hw d.room p.weights.omega (p.weights.low s)
    refine ⟨V,hV,hv,?_⟩
    intro x y
    rw [hx]
    exact physical7 D (τ s) d.small (d.radii s).1 (hB.add hW) (sum_bound hb hw)
      d.room (d.slab s) x y (d.real s x y)

theorem weight_bound (p : Prices l μ T₀ h r₀ ω n₆ n₇) {s : ℝ} (hs : s ≤ 0) :
    weight T₀ h r₀ ω s ≤ 2 * r₀ := by
  have hw := p.weights
  have h0 := neg_nonpos.mpr p.ht
  have hsq := hw.square 0 ⟨h0,le_rfl⟩
  rw [second,show EvolutionFrozen.radius h r₀ 0 = r₀ by simp [EvolutionFrozen.radius]] at hsq
  have hpos := hw.omega.trans_le (hw.low 0)
  have hδ := tiny_pos l
  have hu : weight T₀ h r₀ ω 0 ≤ 2*r₀ := by
    apply (sq_le_sq₀ hpos.le (by have := hw.amp; positivity)).mp
    nlinarith only [hsq,mul_pos hδ hpos]
  refine le_trans ?_ hu
  rcases lt_or_ge s (-T₀) with hx|hx
  · rw [weight,ite_eq_left hx]
    exact hw.low 0
  exact hw.inc hx hs

theorem room_eventually (A C : ℝ) :
    ∀ᶠ l : ℝ in atTop,
      C * epsilon l ^ 3 + 2*StripWave.terminal (nextScale l)*A ≤ 1/32 := by
  have hL : Tendsto nextScale atTop atTop := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 5/4)
  have ht : Tendsto (fun l => StripWave.terminal (nextScale l)) atTop (𝓝 0) :=
    (tendsto_pow_atTop (by norm_num : (78:ℕ) ≠ 0) |>.comp hL).inv_tendsto_atTop
  have hc : Tendsto (fun l => C * epsilon l ^ 3 + 2*StripWave.terminal (nextScale l)*A)
      atTop (𝓝 0) := by
    simpa using ((SourceCutoff.epsilon_tends.pow 3).const_mul C).add
      ((ht.const_mul 2).mul_const A)
  exact hc.eventually_le_const (by norm_num)

end Application

section Actual

open StripSourceSix StripTimes StripLinearLow SourceCutoff
open TimeChange (speed freq clock)
open scoped Gsqg.GraphFront

variable {α lo C c₀ c₁ m l A Cb : ℝ} {n₆ n₇ : ℕ} {F : Weighted.Front}
    {G : Majorant} {g : ℤ → ℝ} {r : ℝ → ℝ}

def start (D : LateData α C c₁ lo m l) :=
  clock D.T (speed α D.H D.T D.g) D.t₀

def back (D : LateData α C c₁ lo m l) (s : Icc (start D) 0) : Icc D.t₀ D.T :=
  ⟨TimeChange.physical D.t₀ D.T (speed α D.H D.T D.g) s,
    D.late.rescale.back s.property⟩

def dilation (D : LateData α C c₁ lo m l) :=
  freq D.f D.T D.g ∘ TimeChange.physical D.t₀ D.T (speed α D.H D.T D.g)

theorem continuous_back (D : LateData α C c₁ lo m l) : Continuous (back D) := by
  obtain ⟨K,hK⟩ := D.late.rescale.lipschitz
  exact Continuous.subtype_mk (hK.continuousOn.domRestrict) _

theorem continuous_freq (D : LateData α C c₁ lo m l) :
    Continuous (fun s : Icc (start D) 0 => dilation D s) := by
  obtain ⟨K,J,hK,_⟩ := D.late.coefficients.lip
  exact hK.continuousOn.domRestrict

def travel (F : Weighted.Front) (D : LateData α C c₁ lo m l)
    (x : ℝ → ℤ → SourceTail.J F 1) (s : Icc (start D) 0) : Space F.ε := wave F (x s)

/-- Inputs independent of the large-scale threshold. The atomic hypothesis
is the first conclusion of SourceTail.inputs, with x the full travelling
wave, and the background has the common majorant from (st:masses). -/
structure Data (D : LateData α C c₁ lo m l) (F : Weighted.Front)
    (c₀ Cb A : ℝ) (n₆ n₇ : ℕ) (r : ℝ → ℝ)
    (B : Icc (start D) 0 → Space F.ε) (x : ℝ → ℤ → SourceTail.J F 1)
    (G : Majorant) (g : ℤ → ℝ) : Prop where
  small : F.ε ≤ 1/10
  prices : Prices l ((nextScale l)^40)⁻¹ (FirstScale.duration c₀ D.f (nextScale l))
    (FirstScale.growth D.f (nextScale l)) (StripWave.terminal (nextScale l))
    (base l c₀ D.f n₆) n₆ n₇
  before : start D ≤ -FirstScale.duration c₀ D.f (nextScale l)
  radii : ∀ s : Icc (start D) 0, r s ∈ Icc 0 (D.f/16)
  measurable : Measurable r
  background : ∀ s : Icc (start D) 0, Integrable (B s) mixed ∧ Bound (r s) (B s) G
  budget : total G ≤ ENNReal.ofReal (Cb * epsilon l ^ 3)
  wave : SourceTail.Bound (Icc (start D) 0) 2 r
    (weight (FirstScale.duration c₀ D.f (nextScale l)) (FirstScale.growth D.f (nextScale l))
      (StripWave.terminal (nextScale l)) (base l c₀ D.f n₆)) x A g
  slow : ∀ X y, Measurable (fun s => value (B s) X y)
  real : ∀ s X y, value (B s + travel F D x s) X y =
    ((value (B s + travel F D x s) X y).re : ℂ)
  graph : ∀ X y, Continuous (fun s => (value (B s + travel F D x s) X y).re)
  rate : ContinuousOn (speed α D.H D.T D.g) (Icc D.t₀ D.T)
  smooth : ∀ q ≤ ExteriorSmooth.order (count m l),
    Measurable (fun p : Icc D.t₀ D.T × ℝ => ExteriorSmooth.evalJets (D.φ p.1) q p.2)
  rough : Continuous D.θ

variable {D : LateData α C c₁ lo m l} {B : Icc (start D) 0 → Space F.ε}
    {x : ℝ → ℤ → SourceTail.J F 1}

set_option maxRecDepth 4096 in
theorem Data.graphs (d : Data D F c₀ Cb A n₆ n₇ r B x G g)
    (hα : 0 < α) (ha : α < 1) (hC : 0 < C) (hm : 0 ≤ m) (hlo : 0 < lo)
    (hΞ : 2 * ExteriorSmooth.bandwidth C (count m l) (width α l) ≤ 1)
    (hB : 0 ≤ Cb) (hl : 0 < l)
    (hu : Cb * epsilon l ^ 3 + 2*StripWave.terminal (nextScale l)*A ≤ 1/32) :
    let L := nextScale l
    let b := weight (FirstScale.duration c₀ D.f L) (FirstScale.growth D.f L)
      (StripWave.terminal L) (base l c₀ D.f n₆)
    Graphs (D.input hα ha hC hm hlo hΞ) (back D) F r b B (travel F D x)
      G (waveCap (2*StripWave.terminal L) g) (atoms g) := by
  intro L b
  have hL : 0 < L := Real.rpow_pos_of_pos hl _
  have ht : 0 ≤ 2 * StripWave.terminal L := by unfold StripWave.terminal; positivity
  refine ⟨d.small,d.radii,d.background,?_,
    wave_add ht d.wave (by have : 0 < epsilon l := Real.exp_pos _; positivity) d.budget hu,
    (atoms_control d.wave).2.trans_lt ENNReal.ofReal_lt_top,
    d.slow,d.real,d.graph,continuous_freq D,?_,?_,d.rough.comp (continuous_back D),
    fun s => (D.rough (back D s)).in_slab D.thin⟩
  · intro s
    have hb : 0 ≤ b s := d.prices.weights.omega.le.trans (d.prices.weights.low _)
    have hf := wave_control d.wave s.property hb (d.radii s).1
    exact ⟨hf.1,wave_bound d.wave s.property hb (d.radii s).1
      (weight_bound d.prices s.property.2),hf.2⟩
  · exact (d.rate.domRestrict.comp (continuous_back D)).measurable.inv
  · exact fun q hq => (d.smooth q hq).comp
      (((continuous_back D).measurable.comp measurable_fst).prodMk measurable_snd)

set_option maxRecDepth 4096 in
/-- Lemma 5.8(i), r₆ and r₇, in the physical strip clock. Both densities
vanish at zero. The estimates hold on both closed windows, and the
epsilon/64 price of each term is already below the late allocation. -/
theorem exterior_residuals
    (hα : 0 < α) (ha : α < 1) (hC : 0 < C) (hm : 0 ≤ m)
    (hlo : 0 < lo) (hc : 0 < c₁) (h₀ : c₀ ≤ c₁/16) (hA : 0 ≤ A) (hB : 0 ≤ Cb) :
    ∀ᶠ l : ℝ in atTop,
    ∃ hΞ : 2 * ExteriorSmooth.bandwidth C (count m l) (width α l) ≤ 1,
    ∀ {D : LateData α C c₁ lo m l} {F : Weighted.Front} {n₆ n₇ : ℕ} {r : ℝ → ℝ}
      {B : Icc (start D) 0 → Space F.ε} {x : ℝ → ℤ → SourceTail.J F 1}
      {G : Majorant} {g : ℤ → ℝ},
      Data D F c₀ Cb A n₆ n₇ r B x G g →
      let L := nextScale l
      let d := D.input hα ha hC hm hlo hΞ
      let ω := base l c₀ D.f n₆
      let K := G + waveCap (2*StripWave.terminal L) g
      let G₆ := sixth d (atoms g) K
      let G₇ := seventh d ω K
      let W := travel F D x
      let S := Solution F l (L^40)⁻¹ (FirstScale.duration c₀ D.f L)
        (FirstScale.growth D.f L) (StripWave.terminal L) ω (start D) n₇ (dilation D) r
      Mass (charge l G₆) (epsilon l / 64) ∧
      Mass (charge l G₇) (epsilon l / 64) ∧
      epsilon l / 64 ≤ q l ^ (-(1/6):ℝ) / 32 ∧
      (∃ U, S G₆ (r6 d (back D) B W) U) ∧
      (∃ U, S G₇ (r7 d (back D) B W) U) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),room_eventually A Cb,
    budgets hα ha hC hm hlo hc h₀ hA] with l hl hu hs
  obtain ⟨hΞ,hp⟩ := hs
  refine ⟨hΞ,?_⟩
  intro D F n₆ n₇ r B x G g hd L d ω K G₆ G₇ W S
  have hgraph := hd.graphs hα ha hC hm hlo hΞ hB hl hu
  have hcost := hp D n₆ (atoms g) K (atoms_control hd.wave).2 hgraph.room
  have hlam : ∀ s ∈ Icc (start D) 0, 0 ≤ dilation D s :=
    fun s hs => (D.late.coefficients.pos s hs).1.le
  exact ⟨hcost.1,hcost.2.1,hcost.2.2,
    residuals hd.prices hd.before hlam hd.measurable hgraph⟩

set_option maxRecDepth 4096 in
/-- The wave input of Data is provided by the travelling line and
the entire atomic tail, with the same weight on the moving join. -/
theorem travel_input {V U ε K f c : ℝ} {Z : ℕ → ℤ → SourceTail.J F 2}
    {z : ℝ → SourceTail.J F 1} {v : SourceTail.J F 2}
    (est : StripWaveTail.Estimate (nextScale l) f K Z)
    (hL : 1 ≤ nextScale l) (hf : 0 < f) (hf' : f / 16 ≤ U)
    (hr : ∀ s ∈ Icc c 0, r s ≤ f / 16) (hε : 0 ≤ ε) (hv : ‖v‖ ≤ V) :
    let L := nextScale l
    let b := weight (FirstScale.duration c₀ f L) (FirstScale.growth f L)
      (StripWave.terminal L) (base l c₀ f n₆)
    (∀ s ∈ Icc c 0, ‖z s‖ ≤ V * b s) →
    (∀ s ∈ Icc c 0, ‖z s + StripWave.amplitude L f s • SourceTail.low F v‖ ≤ V * (ε * b s)) →
    SourceTail.Bound (Icc c 0) 2 r b (SourceTail.travel z L f Z)
      (8 * Real.exp U * V + K) (SourceTail.majorant U V L f Z) := by
  intro L b hz hd
  have hw (s : ℝ) (_ : s ∈ Icc c 0) : StripWave.amplitude L f s ≤ b s := by
    have hp := zero_lt_one.trans_le hL
    unfold b weight
    change StripWave.amplitude L f s ≤ if s < -FirstScale.duration c₀ f L then
      q l ^ n₆ * StripWave.amplitude L f (-FirstScale.duration c₀ f L)
      else StripWave.amplitude L f s + q l ^ n₆ * StripWave.amplitude L f (-FirstScale.duration c₀ f L)
    split
    next hs =>
      exact ((StripWave.amplitude_mono hp hf) hs.le).trans
        (le_mul_of_one_le_left (StripWave.amplitude_pos hp f (-FirstScale.duration c₀ f L)).le (one_le_pow₀ (q_ge_one l)))
    exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg (q_pos l).le _)
      (StripWave.amplitude_pos hp f (-FirstScale.duration c₀ f L)).le)
  exact (SourceTail.inputs (I := Icc c 0) (ρ := r) (b := b) est hL hf (fun s hs => hs.2) hr hf' hε hv hw hz hd).1

end Actual
end Gsqg.StripSourceResidual

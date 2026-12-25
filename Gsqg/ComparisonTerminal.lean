module

public import Gsqg.ComparisonProfiles
public import Gsqg.LateSynthesis
public import Gsqg.SlowProjection

@[expose] public section

/-!
# Terminal mixed derivatives of the physical late graph

In (st:Zs0) the first order graph at the initial instant of the selected
evolution may have a higher vertical jet even though nothing comparable
is assumed at later times. The lift is measurable because its zeroth
component determines it. Integrate the lift, take all horizontal derivatives
under explicit moment bounds, and only then recover the real mixed
derivatives on the two closed vertical bands.
-/

noncomputable section
namespace Gsqg.ComparisonTerminal

open Set Filter MeasureTheory Real
open Weighted (Front)
open VerticalJet (Jet domain component)
open LevelGraph (bands)
open LevelComparison (rescale)
open ComparisonProfiles (Terminal Rates)
open StripTimes (q)
open SlowSynthesis (factor factor_norm factor_deriv)
open SlowProfile (sheet Chain)
open SlowProjection (lower)
open StarProduct (synth)
open GraphIncrement (profile)
open scoped ContDiff Topology GraphFront

set_option maxRecDepth 10000

abbrev Space (P : Front) (m : ℕ) := Jet (domain P.ε) m

variable {P : Front} {m : ℕ} {K K' B a l c₁ C lo hi : ℝ}
  {r : Rates c₁ C lo hi} {g h : Field} {μ : Measure ℝ}
  {u : ℝ → Space P m}

structure Trace (P : Front) (m : ℕ) (K : ℝ) (g : Field) : Prop where
  data : ∃ G : ℕ → ℝ → Space P m, Chain G ∧
    EqOn g (sheet 0 (G 0)) (LevelComparison.domain P.ε) ∧
    ∀ i ≤ m, ∀ x, ‖G i x‖ ≤ K

theorem Trace.add (hg : Trace P m K g) (hh : Trace P m K' h) :
    Trace P m (K + K') (g + h) := by
  obtain ⟨G,hG,he,hb⟩ := hg.data
  obtain ⟨H,hH,he',hb'⟩ := hh.data
  refine ⟨fun i x => G i x + H i x,fun i x => (hG i x).add (hH i x),?_,?_⟩
  · intro z hz
    rw [Pi.add_apply,he hz,he' hz]
    simp only [sheet,map_add]
  · intro i hi x
    exact (norm_add_le _ _).trans (add_le_add (hb i hi x) (hb' i hi x))

theorem Trace.transfer (hg : Trace P m K g) (he : EqOn h g (LevelComparison.domain P.ε))
    (hb : K ≤ K') : Trace P m K' h := by
  obtain ⟨G,hG,h₁,h₂⟩ := hg.data
  exact ⟨G,hG,he.trans h₁,fun i hi x => (h₂ i hi x).trans hb⟩

theorem iterate {f g : Field} {U : Set Point} (hU : IsOpen U)
    (h : EqOn f g U) (i : Fin 2) (n : ℕ) :
    EqOn ((Partials.coord i)^[n] f) ((Partials.coord i)^[n] g) U := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact LevelComparison.coord_congr hU ih i

theorem Trace.terminal (he : P.ε ≤ 1/10) {Z Y : LevelGraph.Point → ℝ}
    (hg : Trace P m K (rescale Z a 1 - rescale Y a 1))
    (hb : K ≤ q l ^ r.Dg * LevelComparison.errorWeight r.perturbation r.C₆ l) :
    Terminal P r m l a Z Y := by
  obtain ⟨G,hG,hz,hK⟩ := hg.data
  obtain ⟨hp,hu⟩ := VerticalJet.domain_geometry P.small.1 he
  rw [LevelComparison.domain,← LevelVelocity.domain_eq] at hz
  constructor
  · rw [LevelComparison.domain,← LevelVelocity.domain_eq]
    exact (hG.smooth hp hu 0 0 (n := m) (by omega)).congr hz
  · intro i j hij z hz'
    rw [LevelComparison.domain,← LevelVelocity.domain_eq] at hz'
    rw [Partials.mixed,iterate isOpen_interior (iterate isOpen_interior
      (hz.mono interior_subset) 1 j) 0 i hz']
    change |Partials.mixed i j (sheet 0 (G 0)) z| ≤ _
    rw [hG.identity hp hij hz']
    exact (SlowProfile.get_bound _ j (interior_subset hz').2).trans
      ((hK i (by omega) z.1).trans hb)

def mass (u : ℝ → Space P m) (i : ℕ) (k : ℝ) := |k|^i * ‖u k‖

structure Moments (μ : Measure ℝ) (K : ℝ) (u : ℝ → Space P m) : Prop where
  measurable : AEStronglyMeasurable u μ
  all : ∀ i, Integrable (mass u i) μ
  finite : ∀ i ≤ m, (∫ k, mass u i k ∂μ) ≤ K

def wave (u : ℝ → Space P m) (i : ℕ) (x k : ℝ) := factor i x k • u k

def jets (μ : Measure ℝ) (u : ℝ → Space P m) (i : ℕ) (x : ℝ) :=
  ∫ k, wave u i x k ∂μ

theorem wave_norm (u : ℝ → Space P m) (i : ℕ) (x k : ℝ) :
    ‖wave u i x k‖ = mass u i k := by rw [wave,norm_smul,factor_norm,mass]

theorem Moments.wave_meas (h : Moments μ K u) (i : ℕ) (x : ℝ) :
    AEStronglyMeasurable (wave u i x) μ := by
  have hc : Continuous (factor i x) := by unfold factor; fun_prop
  exact hc.aestronglyMeasurable.smul h.measurable

theorem Moments.chain (h : Moments μ K u) : Chain (jets μ u) := by
  intro i x
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := wave u i)
    (F' := wave u (i+1)) (s := univ) (x₀ := x) univ_mem
    (Eventually.of_forall (h.wave_meas i))
    ((h.all i).mono' (h.wave_meas i x) (Eventually.of_forall fun k => (wave_norm ..).le))
    (h.wave_meas (i+1) x) ?_ (h.all (i+1)) ?_).2
  · exact Eventually.of_forall fun k y _ => (wave_norm u _ y k).le
  exact Eventually.of_forall fun k y _ => (factor_deriv i y k).smul_const (u k)

theorem jets_zero (μ : Measure ℝ) (u : ℝ → Space P m) (x : ℝ) :
    jets μ u 0 x = synth μ u x := by
  simp only [jets,wave,factor,pow_zero,mul_one,synth]

def field (μ : Measure ℝ) (u : ℝ → Space P m) (z : Point) :=
  (profile (synth μ u z.1) z.2).re

theorem Moments.trace (h : Moments μ K u) : Trace P m K (field μ u) := by
  refine ⟨jets μ u,h.chain,?_,?_⟩
  · intro z _
    simp only [field,sheet,jets_zero,SlowProfile.get_eq,VerticalJet.component_eq _ _ (Nat.zero_le m),
      profile]
    rfl
  · intro i hi x
    exact (norm_integral_le_of_norm_le (h.all i)
      (Eventually.of_forall fun k => (wave_norm u i x k).le)).trans (h.finite i hi)

theorem Moments.integrable (h : Moments μ K u) : Integrable u μ := by
  refine (h.all 0).mono' h.measurable (Eventually.of_forall fun k => ?_)
  rw [mass,pow_zero,one_mul]

theorem Moments.first (hm : 1 ≤ m) (h : Moments μ K u)
    {v : ℝ → Space P 1} (hv : ∀ᵐ k ∂μ, lower hm (u k) = v k) :
    Trace P m K (field μ v) := by
  refine h.trace.transfer ?_ le_rfl
  intro z _
  have he : synth μ v z.1 = lower hm (synth μ u z.1) := by
    rw [← StarProduct.synth_map (lower hm) h.integrable]
    exact integral_congr_ae (hv.mono fun k hk => by dsimp; rw [hk])
  rw [field,he]
  rfl

theorem measurable_lift (he : P.ε ≤ 1/10) (hm : 1 ≤ m)
    {v : ℝ → Space P 1} (hv : AEStronglyMeasurable v μ)
    (h : ∀ᵐ k ∂μ, lower hm (u k) = v k) :
    AEStronglyMeasurable u μ := by
  let : MeasurableSpace (Space P m) := borel _
  let : BorelSpace (Space P m) := ⟨rfl⟩
  obtain ⟨hp,hu⟩ := VerticalJet.domain_geometry P.small.1 he
  have hinj : Function.Injective (component (domain P.ε) m 0) := by
    rw [VerticalJet.component_eq _ _ (Nat.zero_le m)]
    exact VerticalJet.coord_zero_injective _ _ hp hu
  have ha := (component (domain P.ε) 1 0).continuous.comp_aestronglyMeasurable hv
  have hm' : AEStronglyMeasurable (component (domain P.ε) m 0 ∘ u) μ := by
    refine ha.congr (h.mono fun k hk => ?_)
    simp only [Function.comp_apply,← hk,VerticalJet.component_eq _ _ (Nat.zero_le _)]
    rfl
  exact (((component (domain P.ε) m 0).continuous.measurableEmbedding hinj
    ).aemeasurable_comp_iff.mp hm'.aemeasurable).aestronglyMeasurable

variable {v : ℝ → Space P 1} {A : ℝ → ℝ}

theorem of_lifts (he : P.ε ≤ 1/10) (hm : 1 ≤ m) (hv : AEStronglyMeasurable v μ)
    (hA : ∀ i : ℕ, Integrable (fun k => |k|^i * A k) μ)
    (hb : ∀ i ≤ m, (∫ k, |k|^i * A k ∂μ) ≤ K)
    (h : ∀ᵐ k ∂μ, ∃ z : Space P m, lower hm z = v k ∧ ‖z‖ ≤ A k) :
    Trace P m K (field μ v) := by
  classical
  let u := fun k => if hz : ∃ z : Space P m, lower hm z = v k ∧ ‖z‖ ≤ A k
    then hz.choose else 0
  have hu : ∀ᵐ k ∂μ, lower hm (u k) = v k ∧ ‖u k‖ ≤ A k := by
    filter_upwards [h] with k hk
    simp only [u,dite_eq_left hk]
    exact hk.choose_spec
  have heq := hu.mono fun _ hk => hk.1
  have hc := measurable_lift he hm hv heq
  have hd (i : ℕ) : ∀ᵐ k ∂μ, ‖mass u i k‖ ≤ |k|^i * A k := by
    filter_upwards [hu] with k hk
    rw [mass,Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hk.2 (by positivity)
  have hi (i : ℕ) : Integrable (mass u i) μ :=
    (hA i).mono' ((continuous_id.abs.pow i).aestronglyMeasurable.mul hc.norm) (hd i)
  refine Moments.first hm (u := u) ⟨hc,hi,?_⟩ heq
  intro i hfi
  exact (integral_mono_ae (hi i) (hA i)
    ((hd i).mono fun _ hk => (le_abs_self _).trans hk)).trans (hb i hfi)

/-- Compact frequency support of the nonzero endpoint selector avoids
any analytic-radius loss in horizontal derivatives. -/
theorem compact (he : P.ε ≤ 1/10) (hm : 1 ≤ m)
    (hv : AEStronglyMeasurable v μ) (hB : 1 ≤ B)
    (hA : Integrable A μ) (ha : ∀ᵐ k ∂μ, 0 ≤ A k)
    (h : ∀ᵐ k ∂μ, ∃ z : Space P m, lower hm z = v k ∧ ‖z‖ ≤ A k ∧
      (B < |k| → z = 0)) :
    Trace P m (B^m * ∫ k, A k ∂μ) (field μ v) := by
  let U : Set ℝ := {k | |k| ≤ B}
  have hmU : MeasurableSet U := measurableSet_le continuous_id.abs.measurable measurable_const
  have hd (i : ℕ) : ∀ᵐ k ∂μ, ‖|k|^i * U.indicator A k‖ ≤ B^i * A k := by
    filter_upwards [ha] with k hk
    by_cases h' : k ∈ U
    · rw [indicator_of_mem h',Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg k) h' _) hk
    rw [indicator_of_notMem h',mul_zero,norm_zero]
    have := zero_le_one.trans hB
    positivity
  have hi (i : ℕ) : Integrable (fun k => |k|^i * U.indicator A k) μ :=
    (hA.const_mul (B^i)).mono'
      ((continuous_id.abs.pow i).aestronglyMeasurable.mul (hA.indicator hmU).1) (hd i)
  refine of_lifts he hm hv hi ?_ ?_
  · intro i him
    have hI := integral_mono_ae (hi i) (hA.const_mul (B^i))
      ((hd i).mono fun _ hk => (le_abs_self _).trans hk)
    rw [integral_const_mul] at hI
    exact hI.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB him)
      (integral_nonneg_of_ae ha))
  filter_upwards [h] with k hk
  obtain ⟨z,hz,hz',ho⟩ := hk
  refine ⟨z,hz,?_⟩
  by_cases h' : k ∈ U
  · rwa [indicator_of_mem h']
  rw [indicator_of_notMem h',ho (lt_of_not_ge h'),norm_zero]

theorem combine (he : P.ε ≤ 1/10) {Z Y : LevelGraph.Point → ℝ}
    {g₁ g₂ g₃ : Field} {D₁ D₂ D₃ : ℝ}
    (hq : 3 ≤ q l) (hD : max (max D₁ D₂) D₃ + 1 ≤ r.Dg)
    (h₁ : Trace P m (q l ^ D₁ * LevelComparison.errorWeight r.perturbation r.C₆ l) g₁)
    (h₂ : Trace P m (q l ^ D₂ * LevelComparison.errorWeight r.perturbation r.C₆ l) g₂)
    (h₃ : Trace P m (q l ^ D₃ * LevelComparison.errorWeight r.perturbation r.C₆ l) g₃)
    (hs : ∀ x, ∀ y ∈ bands P.ε,
      Z ((a,x),y) = Y ((a,x),y) + g₁ (x,y) + g₂ (x,y) + g₃ (x,y)) :
    Terminal P r m l a Z Y := by
  have hsum := (h₁.add h₂).add h₃
  refine Trace.terminal he (hsum.transfer ?_ le_rfl) ?_
  · rintro ⟨x,y⟩ hz
    simp only [rescale,Pi.sub_apply,Pi.add_apply,one_mul,hs x y hz.2]
    ring
  · rw [← add_mul,← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by unfold LevelComparison.errorWeight; positivity)
    let D := max (max D₁ D₂) D₃
    have hq' : 1 ≤ q l := by linarith
    have hq₁ : q l ^ D₁ ≤ q l ^ D :=
      rpow_le_rpow_of_exponent_le hq' ((le_max_left _ _).trans (le_max_left _ _))
    have hq₂ : q l ^ D₂ ≤ q l ^ D :=
      rpow_le_rpow_of_exponent_le hq' ((le_max_right _ _).trans (le_max_left _ _))
    have hq₃ : q l ^ D₃ ≤ q l ^ D := rpow_le_rpow_of_exponent_le hq' (le_max_right _ _)
    refine (add_le_add (add_le_add hq₁ hq₂) hq₃).trans ?_
    refine le_trans ?_ (rpow_le_rpow_of_exponent_le hq' hD)
    rw [rpow_add_one (StripTimes.q_pos _).ne']
    change q l ^ D + q l ^ D + q l ^ D ≤ q l ^ D * q l
    nlinarith only [mul_le_mul_of_nonneg_left hq
      (rpow_nonneg (StripTimes.q_pos l).le D)]

end Gsqg.ComparisonTerminal

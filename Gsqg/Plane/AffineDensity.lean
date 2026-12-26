module

public import Gsqg.Plane.Frequency
public import Gsqg.Plane.Sobolev

/-!
# Density with exact spectral or compact support constraints

The prescribed affine slice of H^s is defined by almost everywhere
agreement on a closed ball. The Fourier transform of each Schwartz
approximant agrees there pointwise. We begin with parity-preserving
Schwartz approximants in the definition of H^s and replace their low
frequencies by those of the fixed datum. Shrinking the transition region
controls the norm of this replacement by the initial approximation error.

The two approximation theorems are unconditional. Short lifetimes are
obtained separately from the corresponding insertion statements.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped FourierTransform RealInnerProductSpace Topology

namespace Gsqg.Plane

/-- The closed angular ball of radius K expressed in cycles per unit length. -/
def cycleBall (K : ℝ) : Set E := Metric.closedBall 0 ((2 * Real.pi)⁻¹ * K)

/-- The representatives of both data include the same positive Sobolev weight. -/
def AgreesOnBand (s K : ℝ) (F : Spectrum) (f₀ : Data) : Prop :=
  (F : E → ℂ) =ᵐ[volume.restrict (cycleBall K)] (hsMap s f₀ : E → ℂ)

/-- Short-lifetime approximation within a prescribed affine frequency slice. -/
def AffineDensityStatement (p : Bool) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∀ s : ℝ, s < 1 + α → ∀ τ : ℝ, 0 < τ →
    ∀ K : ℝ, 0 < K → ∀ f₀ : Data, Parity p f₀ →
      ∀ F ∈ Hs p s, AgreesOnBand s K F f₀ → ∀ ε : ℝ, 0 < ε →
        ∃ g : Data, Parity p g ∧ Short α τ g ∧
          EqOn (fourier g) (fourier f₀) (Metric.closedBall 0 K) ∧ dist (hsMap s g) F < ε

/-- Short-lifetime approximation by compactly supported data. -/
def CompactDensityStatement (p : Bool) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∀ s : ℝ, s < 1 + α → ∀ τ : ℝ, 0 < τ →
    ∀ F ∈ Hs p s, ∀ ε : ℝ, 0 < ε →
      ∃ g : Data, Parity p g ∧ Compact g ∧ Short α τ g ∧ dist (hsMap s g) F < ε

variable {s ε τ α K : ℝ} {p : Bool} {F : Spectrum} {f₀ f g : Data}

theorem mem_cycleBall {ζ : E} : ζ ∈ cycleBall K ↔ ‖(2 * Real.pi) • ζ‖ ≤ K := by
  rw [cycleBall, Metric.mem_closedBall, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (by positivity), le_inv_mul_iff₀ (by positivity)]

theorem agreesOnBand_iff : AgreesOnBand s K F f₀ ↔
    ∀ᵐ ζ : E ∂volume, ‖(2 * Real.pi) • ζ‖ ≤ K → F ζ = hsMap s f₀ ζ := by
  unfold AgreesOnBand EventuallyEq
  rw [ae_restrict_iff' (show MeasurableSet (cycleBall K) from measurableSet_closedBall)]
  simp only [mem_cycleBall]

theorem agreesOnBand_of_eqOn
    (h : EqOn (fourier g) (fourier f₀) (Metric.closedBall 0 K)) :
    AgreesOnBand s K (hsMap s g) f₀ := by
  apply agreesOnBand_iff.mpr
  filter_upwards [hsMap_represents s g, hsMap_represents s f₀] with ζ hg hf
  intro hζ
  have he := h (show (2 * Real.pi) • ζ ∈ Metric.closedBall (0 : E) K by
    rwa [Metric.mem_closedBall, dist_zero_right])
  rw [fourier, fourier, inv_smul_smul₀ (by positivity)] at he
  rw [hg, hf, weighted, weighted, he]

/-- Removing the common positive weight gives the original Fourier convention.
Only the prescribed Schwartz datum on the right is evaluated pointwise. -/
theorem agreesOnBand_unweighted : AgreesOnBand s K F f₀ ↔
    ∀ᵐ ζ : E ∂volume, ‖(2 * Real.pi) • ζ‖ ≤ K →
      (weight s ζ)⁻¹ • F ζ = fourier f₀ ((2 * Real.pi) • ζ) := by
  have he : ∀ᵐ ζ : E ∂volume, hsMap s f₀ ζ =
      weight s ζ • fourier f₀ ((2 * Real.pi) • ζ) := by
    filter_upwards [hsMap_represents s f₀] with ζ hζ
    rw [hζ, fourier, inv_smul_smul₀ (by positivity)]
    rfl
  rw [agreesOnBand_iff]
  constructor
  · intro h
    filter_upwards [he,h] with ζ hζ hζ'
    intro hz
    rw [hζ' hz, hζ, inv_smul_smul₀ (weight_pos s ζ).ne']
  · intro h
    filter_upwards [he,h] with ζ hζ hζ'
    intro hz
    rw [hζ, ← hζ' hz, smul_inv_smul₀ (weight_pos s ζ).ne']

private theorem ae_dilate {P : E → Prop} {r : ℝ} (hr : r ≠ 0) (h : ∀ᵐ ζ ∂volume, P ζ) :
    ∀ᵐ ξ : E ∂volume, P (r • ξ) := by
  have hm : AEMeasurable (fun ξ : E => r • ξ) volume :=
    (show Continuous (fun ξ : E => r • ξ) by fun_prop).aemeasurable
  refine ae_of_ae_map (p := P) hm ?_
  rw [Measure.map_addHaar_smul volume hr]
  exact Measure.ae_smul_measure h _

/-- The defining condition is exactly unweighted agreement for almost
every angular frequency on the prescribed closed ball. -/
theorem agreesOnBand_angular : AgreesOnBand s K F f₀ ↔
    angularRepresentative s F =ᵐ[volume.restrict (Metric.closedBall (0 : E) K)] fourier f₀ := by
  rw [agreesOnBand_unweighted, EventuallyEq, ae_restrict_iff' measurableSet_closedBall]
  simp only [Metric.mem_closedBall, dist_zero_right, angularRepresentative]
  have hn : 2 * Real.pi ≠ 0 := by positivity
  constructor
  · intro h
    simpa only [smul_inv_smul₀ hn] using ae_dilate (inv_ne_zero hn) h
  · intro h
    simpa only [inv_smul_smul₀ hn] using ae_dilate hn h

/-- For two Schwartz data the a.e. condition even forces pointwise
equality on the boundary, by continuity from the interior. -/
theorem agreesOnBand_schwartz (hK : 0 < K) : AgreesOnBand s K (hsMap s g) f₀ ↔
    EqOn (fourier g) (fourier f₀) (Metric.closedBall 0 K) := by
  refine ⟨fun h => ?_, agreesOnBand_of_eqOn⟩
  have he : (weightedTransform s g : E → ℂ) =ᵐ[volume.restrict (cycleBall K)]
      (weightedTransform s f₀ : E → ℂ) := by
    unfold AgreesOnBand at h
    filter_upwards [h, (show (hsMap s g : E → ℂ) =ᵐ[volume] weighted s g from
      hsMap_represents s g).restrict, (show (hsMap s f₀ : E → ℂ) =ᵐ[volume] weighted s f₀ from
      hsMap_represents s f₀).restrict] with ζ hζ hg hf
    rw [weightedTransform_apply, weightedTransform_apply, ← hg, ← hf, hζ]
  have hcl : cycleBall K ⊆ closure (interior (cycleBall K)) := by
    have hr : (2 * Real.pi)⁻¹ * K ≠ 0 := by positivity
    rw [cycleBall, interior_closedBall _ hr, closure_ball _ hr]
  have hu := Measure.eqOn_of_ae_eq he (weightedTransform s g).continuous.continuousOn
    (weightedTransform s f₀).continuous.continuousOn hcl
  intro ξ hξ
  have hζ : (2 * Real.pi)⁻¹ • ξ ∈ cycleBall K := by
    rw [mem_cycleBall, smul_inv_smul₀ (by positivity)]
    simpa using hξ
  have hwt := hu hζ
  rw [weightedTransform_apply, weightedTransform_apply] at hwt
  apply smul_right_injective ℂ (weight_pos s ((2 * Real.pi)⁻¹ • ξ)).ne'
  exact hwt

namespace Affine

theorem sub_parity (hf : Parity p f) (hg : Parity p g) : Parity p (f - g) := by
  intro h x
  change f (-x) - g (-x) = f x - g x
  rw [hf h, hg h]

theorem sub_transform (f g : Data) (ξ : E) :
    fourier (f - g) ξ = fourier f ξ - fourier g ξ := by
  unfold fourier complexify
  rw [map_sub, FourierTransform.fourier_sub]
  rfl

/-- The plateau is the entire closed ball for every index, including its boundary. -/
def window (hK : 0 < K) (n : ℕ) : ContDiffBump (0 : E) where
  rIn := (2 * Real.pi)⁻¹ * K
  rOut := (2 * Real.pi)⁻¹ * K + 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := lt_add_of_pos_right _ (by positivity)

theorem window_growth (hK : 0 < K) (n : ℕ) :
    Function.HasTemperateGrowth (window hK n : E → ℝ) :=
  (window hK n).hasCompactSupport.hasTemperateGrowth (window hK n).contDiff

theorem window_one (hK : 0 < K) (n : ℕ) {ζ : E} (hζ : ζ ∈ cycleBall K) :
    window hK n ζ = 1 :=
  (window hK n).one_of_mem_closedBall hζ

theorem window_eventually_zero (hK : 0 < K) {ζ : E} (hζ : ζ ∉ cycleBall K) :
    ∀ᶠ n : ℕ in atTop, window hK n ζ = 0 := by
  have hz : (2 * Real.pi)⁻¹ * K < dist ζ 0 := not_le.mp (mt Metric.mem_closedBall.mpr hζ)
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const
    (sub_pos.mpr hz)] with n hn
  exact (window hK n).zero_of_le_dist (le_of_lt (add_lt_of_lt_sub_left hn))

/-- A real Schwartz low-pass map with a shrinking transition region. -/
def low (hK : 0 < K) (n : ℕ) : Data →L[ℝ] Data :=
  Frequency.filter (window hK n : E → ℝ)

def replaceLow (hK : 0 < K) (n : ℕ) (g f₀ : Data) : Data := g - low hK n (g - f₀)

theorem replaceLow_parity (hK : 0 < K) (n : ℕ) (hg : Parity p g) (hf : Parity p f₀) :
    Parity p (replaceLow hK n g f₀) :=
  sub_parity hg (fun h =>
    Frequency.filter_central (window_growth hK n) (window hK n).neg (sub_parity hg hf h))

theorem replaceLow_agrees (hK : 0 < K) (n : ℕ) (g f₀ : Data) :
    EqOn (fourier (replaceLow hK n g f₀)) (fourier f₀) (Metric.closedBall 0 K) := by
  intro ξ hξ
  have hζ : (2 * Real.pi)⁻¹ • ξ ∈ cycleBall K := by
    rw [mem_cycleBall, smul_inv_smul₀ (by positivity)]
    simpa using hξ
  have hlow : fourier (low hK n (g - f₀)) ξ = fourier (g - f₀) ξ := by
    rw [low, fourier, Frequency.filter_transform (window_growth hK n) (window hK n).neg,
      window_one hK n hζ, one_smul]
    rfl
  rw [replaceLow, sub_transform, hlow, sub_transform, sub_sub_cancel]


theorem spectrum_sq (G : Spectrum) : ‖G‖ ^ 2 = ∫ ζ, ‖G ζ‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

theorem spectrum_integrable (G : Spectrum) : Integrable (fun ζ => ‖G ζ‖ ^ 2) :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable G)).mp (Lp.memLp G)

/-- The norm of the smooth low-pass part tends to the norm of the
restriction to the closed ball. No boundary values of L² data are used. -/
theorem low_energy_limit (hK : 0 < K) (s : ℝ) (f : Data) :
    Tendsto (fun n => ‖hsMap s (low hK n f)‖ ^ 2) atTop
      (𝓝 (∫ ζ in cycleBall K, ‖hsMap s f ζ‖ ^ 2)) := by
  let G := hsMap s f
  let v := fun n (ζ : E) => ‖window hK n ζ • G ζ‖ ^ 2
  have hv (n : ℕ) : ‖hsMap s (low hK n f)‖ ^ 2 = ∫ ζ, v n ζ := by
    rw [spectrum_sq]
    apply integral_congr_ae
    filter_upwards [hsMap_represents s (low hK n f), hsMap_represents s f] with ζ hζ hg
    unfold v G
    rw [hζ, hg, low, Frequency.weighted_filter (window_growth hK n) (window hK n).neg]
  simp_rw [hv]
  rw [← integral_indicator (show MeasurableSet (cycleBall K) from measurableSet_closedBall)]
  refine tendsto_integral_of_dominated_convergence (fun ζ => ‖G ζ‖ ^ 2) ?_
    (spectrum_integrable G) ?_ ?_
  · intro n
    have h := ((window hK n).continuous.aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable G)).norm
    unfold v
    simp only [sq]
    exact h.mul h
  · intro n
    refine Eventually.of_forall fun ζ => ?_
    unfold v
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [norm_smul, Real.norm_of_nonneg (window hK n).nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) (window hK n).le_one
  · refine Eventually.of_forall fun ζ => tendsto_nhds_of_eventually_eq ?_
    by_cases hζ : ζ ∈ cycleBall K
    · exact Eventually.of_forall fun n => by
        simp only [v, window_one hK n hζ, one_smul, indicator_of_mem hζ, G]
    · filter_upwards [window_eventually_zero hK hζ] with n hn
      simp [v, hn, indicator_of_notMem hζ]

theorem band_energy_le (hF : AgreesOnBand s K F f₀) (G : Spectrum) :
    (∫ ζ in cycleBall K, ‖(G - hsMap s f₀ : Spectrum) ζ‖ ^ 2) ≤ dist G F ^ 2 := by
  rw [dist_eq_norm, spectrum_sq]
  refine le_trans ?_ (setIntegral_le_integral (s := cycleBall K)
    (spectrum_integrable (G - F)) (Eventually.of_forall fun _ => sq_nonneg _))
  refine le_of_eq (integral_congr_ae ?_)
  unfold AgreesOnBand at hF
  filter_upwards [hF, (Lp.coeFn_sub G F).restrict,
    (Lp.coeFn_sub G (hsMap s f₀)).restrict] with ζ hζ h₁ h₂
  rw [h₁, h₂, Pi.sub_apply, Pi.sub_apply, hζ]

end Affine

/-- Exact closed-ball agreement is dense in the affine H^s slice for
all real s, without any assumption on time evolution. -/
theorem approximate_affine (hK : 0 < K) (h₀ : Parity p f₀) (hF : F ∈ Hs p s)
    (ha : AgreesOnBand s K F f₀) (hε : 0 < ε) :
    ∃ g : Data, Parity p g ∧ EqOn (fourier g) (fourier f₀) (Metric.closedBall 0 K) ∧
      dist (hsMap s g) F < ε := by
  obtain ⟨G, ⟨g,hg,hG⟩, hdist⟩ := Metric.mem_closure_iff.mp hF (ε / 2) (half_pos hε)
  rw [represents_iff] at hG
  subst G
  rw [dist_comm] at hdist
  have hle : (∫ ζ in cycleBall K, ‖hsMap s (g - f₀) ζ‖ ^ 2) ≤ dist (hsMap s g) F ^ 2 := by
    rw [map_sub]
    exact Affine.band_energy_le ha (hsMap s g)
  have hlt := hle.trans_lt
    ((sq_lt_sq₀ dist_nonneg (half_pos hε).le).mpr hdist)
  obtain ⟨n,hn⟩ := ((Affine.low_energy_limit hK s (g - f₀)).eventually_lt_const hlt).exists
  have hsmall := (sq_lt_sq₀ (norm_nonneg _) (half_pos hε).le).mp hn
  refine ⟨Affine.replaceLow hK n g f₀, Affine.replaceLow_parity hK n hg h₀,
    Affine.replaceLow_agrees hK n g f₀, ?_⟩
  refine (dist_triangle _ (hsMap s g) F).trans_lt ?_
  rw [dist_comm _ (hsMap s g), Affine.replaceLow, map_sub, dist_eq_norm, sub_sub_cancel]
  exact (add_lt_add hsmall hdist).trans_eq (add_halves ε)

/-- C is applied to an approximant agreeing with the prescribed background,
using the original radius and the remaining half of the error tolerance. -/
theorem affine_density_of_frequency (p : Bool) (h : CStatement p) : AffineDensityStatement p := by
  intro α hα hu s hs τ hτ K hK f₀ h₀ F hF ha ε hε
  obtain ⟨g,hg,he,hdist⟩ := approximate_affine hK h₀ hF ha (half_pos hε)
  obtain ⟨b,hb,hgap,hsm,hshort⟩ := h α hα hu g hg s hs (ε / 2) τ (half_pos hε) hτ K hK
  refine ⟨g + b, hg.add hb, hshort, (hgap.preserves g).trans he, ?_⟩
  rw [map_add]
  refine (dist_triangle _ (hsMap s g) F).trans_lt ?_
  rw [add_comm (hsMap s g), dist_add_self_left]
  exact (add_lt_add (small_iff.mp hsm) hdist).trans_eq (add_halves ε)

/-- A real even physical cutoff converging to one preserves the parity
constraint and converges in Schwartz space, hence in every H^s. -/
theorem compact_approximation (hg : Parity p g) (s : ℝ) (hε : 0 < ε) :
    ∃ u : Data, Parity p u ∧ Compact u ∧ dist (hsMap s u) (hsMap s g) < ε := by
  let b := Frequency.core (R := 1) one_pos
  let ρ := Frequency.bumpData b
  have hρ : ρ 0 = 1 := b.eventuallyEq_one.eq_of_nhds
  let u : ℝ → Data := fun r => SchwartzMap.smulLeftCLM ℝ (fun x => ρ (r • x)) g
  have ht : Tendsto (fun r => hsMap s (u r)) (𝓝[>] (0 : ℝ)) (𝓝 (hsMap s g)) :=
    ((hsMap s).continuous.tendsto g).comp
      ((SchwartzMap.tendsto_smulLeftCLM_comp_smul g hρ).mono_left nhdsWithin_le_nhds)
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hd⟩ := (hpos.and (Metric.tendsto_nhds.mp ht ε hε)).exists
  have hr' : r ≠ (0 : ℝ) := ne_of_gt hr
  have hc : HasCompactSupport (fun x : E => ρ (r • x)) := b.hasCompactSupport.comp_smul hr'
  have he : (u r : E → ℝ) = fun x => ρ (r • x) • g x :=
    SchwartzMap.smulLeftCLM_apply (hc.hasTemperateGrowth (by fun_prop)) g
  refine ⟨u r, ?_, ?_, hd⟩
  · intro h x
    simp only [he, smul_neg, ρ, Frequency.bump_central b (r • x), hg h x]
  · unfold Compact
    rw [he]
    exact hc.smul_right

theorem approximate_compact (hF : F ∈ Hs p s) (hε : 0 < ε) :
    ∃ g : Data, Parity p g ∧ Compact g ∧ dist (hsMap s g) F < ε := by
  obtain ⟨G, ⟨g,hg,hG⟩, hdist⟩ := Metric.mem_closure_iff.mp hF (ε / 2) (half_pos hε)
  rw [represents_iff] at hG
  subst G
  rw [dist_comm] at hdist
  obtain ⟨u,hu,hc,hd⟩ := compact_approximation hg s (half_pos hε)
  exact ⟨u,hu,hc,(dist_triangle _ (hsMap s g) _).trans_lt
    ((add_lt_add hd hdist).trans_eq (add_halves ε))⟩

/-- The compact-support version uses the compact insertion theorem B. -/
theorem compact_density_of_moments (p : Bool) (h : BStatement p) :
    CompactDensityStatement p := by
  intro α hα hu s hs τ hτ F hF ε hε
  obtain ⟨g,hg,hc,hdist⟩ := approximate_compact hF (half_pos hε)
  obtain ⟨b,hb,hbc,_,hsm,hshort⟩ := h α hα hu g hg s hs (ε / 2) τ (half_pos hε) hτ 0
  refine ⟨g + b, hg.add hb, HasCompactSupport.add hc hbc, hshort, ?_⟩
  rw [map_add]
  refine (dist_triangle _ (hsMap s g) F).trans_lt ?_
  rw [add_comm (hsMap s g), dist_add_self_left]
  exact (add_lt_add (small_iff.mp hsm) hdist).trans_eq (add_halves ε)

/-- Agreement on the band is closed in the ambient L² realization. -/
theorem isClosed_agreesOnBand (s K : ℝ) (f₀ : Data) :
    IsClosed {F : Spectrum | AgreesOnBand s K F f₀} := by
  apply isClosed_of_closure_subset
  intro F hF
  let d := fun ζ : E => ‖(F - hsMap s f₀ : Spectrum) ζ‖ ^ 2
  have hd : Integrable d (volume.restrict (cycleBall K)) :=
    (Affine.spectrum_integrable (F - hsMap s f₀)).restrict
  have hpos : 0 ≤ d := fun _ => sq_nonneg _
  have hz : (∫ ζ in cycleBall K, d ζ) = 0 := by
    by_contra hn
    have hlt := lt_of_le_of_ne (integral_nonneg hpos) (Ne.symm hn)
    obtain ⟨G,hG,hFG⟩ := Metric.mem_closure_iff.mp hF _ (Real.sqrt_pos.mpr hlt)
    have hs := (sq_lt_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mpr hFG
    rw [Real.sq_sqrt hlt.le] at hs
    change AgreesOnBand s K G f₀ at hG
    exact (Affine.band_energy_le hG F).not_gt hs
  have he := (integral_eq_zero_iff_of_nonneg hpos hd).mp hz
  change AgreesOnBand s K F f₀
  unfold AgreesOnBand
  filter_upwards [he, (Lp.coeFn_sub F (hsMap s f₀)).restrict] with ζ hζ hζ'
  change ‖(F - hsMap s f₀ : Spectrum) ζ‖ ^ 2 = 0 at hζ
  rw [hζ', Pi.sub_apply] at hζ
  simpa [sub_eq_zero] using hζ

/-- Characterization by closure, including the necessity of the a.e. constraint. -/
theorem affine_closure (hK : 0 < K) (h₀ : Parity p f₀) (s : ℝ) :
    closure {G : Spectrum | ∃ g : Data, Parity p g ∧
      EqOn (fourier g) (fourier f₀) (Metric.closedBall 0 K) ∧ G = hsMap s g} =
      Hs p s ∩ {F : Spectrum | AgreesOnBand s K F f₀} := by
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ (isClosed_closure.inter (isClosed_agreesOnBand s K f₀))
    rintro _ ⟨g,hg,ha,rfl⟩
    exact ⟨hsMap_mem s hg,agreesOnBand_of_eqOn ha⟩
  · rintro F ⟨hF,ha⟩
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨g,hg,he,hd⟩ := approximate_affine hK h₀ hF ha hε
    exact ⟨hsMap s g, ⟨g,hg,he,rfl⟩, (dist_comm _ _).trans_lt hd⟩

/-- Compactly supported Schwartz data give the same real H^s completion. -/
theorem compact_closure (p : Bool) (s : ℝ) :
    closure {G : Spectrum | ∃ g : Data, Parity p g ∧ Compact g ∧ G = hsMap s g} = Hs p s := by
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨g,hg,_,rfl⟩
    exact hsMap_mem s hg
  · intro F hF
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨g,hg,hc,hd⟩ := approximate_compact hF hε
    exact ⟨hsMap s g, ⟨g,hg,hc,rfl⟩, (dist_comm _ _).trans_lt hd⟩

/-- With C, imposing a strict lifetime bound leaves the affine closure unchanged. -/
theorem short_affine_closure (h : CStatement p) (hα : 0 < α) (hu : α < 1)
    (hs : s < 1 + α) (hτ : 0 < τ) (hK : 0 < K) (h₀ : Parity p f₀) :
    closure {G : Spectrum | ∃ g : Data, Parity p g ∧ Short α τ g ∧
      EqOn (fourier g) (fourier f₀) (Metric.closedBall 0 K) ∧ G = hsMap s g} =
      Hs p s ∩ {F : Spectrum | AgreesOnBand s K F f₀} := by
  apply Set.Subset.antisymm
  · rw [← affine_closure hK h₀ s]
    apply closure_mono
    rintro _ ⟨g,hg,_,he,rfl⟩
    exact ⟨g,hg,he,rfl⟩
  · rintro F ⟨hF,ha⟩
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨g,hg,ht,he,hd⟩ :=
      affine_density_of_frequency p h α hα hu s hs τ hτ K hK f₀ h₀ F hF ha ε hε
    exact ⟨hsMap s g, ⟨g,hg,ht,he,rfl⟩, (dist_comm _ _).trans_lt hd⟩

/-- With B, compact data of arbitrarily short lifetime give the same completion. -/
theorem short_compact_closure (h : BStatement p) (hα : 0 < α) (hu : α < 1)
    (hs : s < 1 + α) (hτ : 0 < τ) :
    closure {G : Spectrum | ∃ g : Data, Parity p g ∧ Compact g ∧ Short α τ g ∧
      G = hsMap s g} = Hs p s := by
  apply Set.Subset.antisymm
  · rw [← compact_closure p s]
    apply closure_mono
    rintro _ ⟨g,hg,hc,_,rfl⟩
    exact ⟨g,hg,hc,rfl⟩
  · intro F hF
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨g,hg,hc,ht,hd⟩ := compact_density_of_moments p h α hα hu s hs τ hτ F hF ε hε
    exact ⟨hsMap s g, ⟨g,hg,hc,ht,rfl⟩, (dist_comm _ _).trans_lt hd⟩

end Gsqg.Plane

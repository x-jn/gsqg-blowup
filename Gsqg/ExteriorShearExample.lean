module

public import Gsqg.CompositionFirst
public import Gsqg.CompositionDifference

@[expose] public section

/-!
# Quadratic shear as an exterior potential (nl:N4rem)(ii)

The input occupies exactly the unit atom at zero. This computation is made
before composition, so the synthesized output may have nonzero frequencies.
The norm is attained at the boundary of the positive disc.
-/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Gsqg.CompositionCauchy

namespace Gsqg.ExteriorShearExample

open ExteriorJets (discs)
open CompositionCauchy (disc_inclusion)
open ModeLeibniz (profile)
open Mixed
open StarProduct (synth)
open GraphFrequency (StripMeasure)

set_option maxHeartbeats 800000

variable {μ : Measure ℝ} {δ ρ L : ℝ}

def shear (B : ℝ) (z : ℂ) : ℂ := -(B : ℂ) / 2 * z^2

def height (B : ℝ) : ℝ := 25/32 * |B|

theorem height_nonneg (B : ℝ) : 0 ≤ height B := by unfold height; positivity

theorem height_le (B : ℝ) : height B ≤ |B| := by unfold height; linarith [abs_nonneg B]

/-- The complex polynomial at the zero horizontal Fourier mode. -/
def potential (B : ℝ) : CompositionCauchy.Field :=
  CompositionCauchy.Field.ofFunction (fun k z => spike (shear B z) k)
    (fun z _ => (measurable_const (a := shear B z)).indicator (measurableSet_singleton 0))
    (fun k => by
      by_cases hk : k = 0
      · simp only [hk, spike_zero, shear]
        fun_prop
      · simp only [spike_ne _ hk]
        exact continuousOn_const)
    (fun k => by
      by_cases hk : k = 0
      · simp only [hk, spike_zero, shear]
        fun_prop
      · simp only [spike_ne _ hk]
        exact differentiableOn_const _)

theorem hat (B k : ℝ) {z : ℂ} (hz : z ∈ discs) :
    (potential B).hat k z = spike (shear B z) k :=
  Compactness.rep_of_mem ((potential B).data k) hz

theorem norm_shear (B : ℝ) (z : ℂ) :
    ‖shear B z‖ = |B|/2 * ‖z‖^2 := by
  rw [shear, norm_mul, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_pow]
  norm_num

theorem abs_disc {z : ℂ} (hz : z ∈ discs) : ‖z‖ ≤ 5/4 := by
  rcases hz with hz|hz
  · have h := dist_triangle z (1 : ℂ) 0
    rw [dist_zero_right, dist_zero_right, norm_one] at h
    linarith [mem_closedBall.mp hz]
  · have h := dist_triangle z (-1 : ℂ) 0
    rw [dist_zero_right, dist_zero_right, norm_neg, norm_one] at h
    linarith [mem_closedBall.mp hz]

theorem norm_le (B : ℝ) {z : ℂ} (hz : z ∈ discs) : ‖shear B z‖ ≤ height B := by
  rw [norm_shear]
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg z) (abs_disc hz) 2) (by positivity : 0 ≤ |B|/2)).trans_eq
    (by unfold height; ring)

theorem psi (B : ℝ) : (potential B).ψ = spike (height B) := by
  funext k
  by_cases hk : k = 0
  · subst k
    rw [spike_zero]
    apply le_antisymm
    · apply (ContinuousMap.norm_le ((potential B).data 0) (height_nonneg B)).mpr
      intro z
      change ‖spike (shear B z) 0‖ ≤ _
      rw [spike_zero]
      exact norm_le B z.property
    · have hz : ((5/4 : ℝ) : ℂ) ∈ discs := by
        left
        apply mem_closedBall.mpr
        rw [← Complex.ofReal_one, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs]
        norm_num
      have h := (potential B).hat_bound 0 hz
      rw [hat B 0 hz, spike_zero, norm_shear, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 5/4)] at h
      exact (show height B = |B| / 2 * (5/4)^2 by unfold height; ring).le.trans h
  · rw [spike_ne _ hk]
    refine le_antisymm ?_ ((potential B).ψ_nonneg k)
    apply (ContinuousMap.norm_le ((potential B).data k) (le_refl 0)).mpr
    intro z
    change ‖spike (shear B z) k‖ ≤ _
    rw [spike_ne _ hk, norm_zero]

private theorem atom (hm : StripMeasure μ) : μ {0} = 1 := by
  rcases hm with rfl|⟨N,hN,rfl⟩ <;> simp

theorem value (B : ℝ) (hm : StripMeasure μ) (x : ℝ) {z : ℂ} (hz : z ∈ discs) :
    (potential B).value μ x z = shear B z := by
  refine Eq.trans ?_ (integral_spike (atom hm) (shear B z))
  apply integral_congr_ae
  refine ae_of_all μ fun k => ?_
  dsimp only
  rw [hat B k hz]
  by_cases hk : k = 0
  · simp [hk]
  · simp [spike_ne _ hk]

theorem real_value (B : ℝ) (hm : StripMeasure μ) (x y : ℝ) (hy : (y : ℂ) ∈ discs) :
    (potential B).value μ x y = ((-B / 2 * y^2 : ℝ) : ℂ) := by
  rw [value B hm x hy]
  simp [shear]

theorem epsilon (B : ℝ) (hm : StripMeasure μ) (ρ : ℝ) :
    Wiener.bracket μ ρ (fun k => ENNReal.ofReal ((potential B).ψ k)) =
      ENNReal.ofReal (height B) := by
  rw [Wiener.bracket_eq (potential B).ψ_measurable.measurable.ennreal_ofReal]
  have h : (fun k => ENNReal.ofReal ((potential B).ψ k) * Wiener.analytic ρ k) =
      spike (ENNReal.ofReal (height B)) := by
    funext k
    rw [psi]
    by_cases hk : k = 0
    · simp [hk, Wiener.analytic]
    · simp [spike_ne _ hk]
  rw [h, spike, lintegral_indicator_const (measurableSet_singleton 0), atom hm, mul_one]

theorem epsilon_one_eq (B : ℝ) (μ : Measure ℝ) (ρ L : ℝ) :
    AnalyticGraph.mass μ 1 ρ L (potential B).ψ =
      Wiener.bracket μ ρ (fun k => ENNReal.ofReal ((potential B).ψ k)) := by
  rw [CompositionFirst.epsilon_eq]
  congr 1
  funext k
  by_cases hk : k = 0
  · simp [hk, Wiener.horizontal]
  · simp [psi, spike_ne _ hk]

theorem epsilon_one (B : ℝ) (hm : StripMeasure μ) (ρ L : ℝ) :
    AnalyticGraph.mass μ 1 ρ L (potential B).ψ = ENNReal.ofReal (height B) :=
  (epsilon_one_eq B μ ρ L).trans (epsilon B hm ρ)

theorem price (B : ℝ) (hm : StripMeasure μ) (ρ L : ℝ) :
    CompositionFirst.size μ ρ L (potential B).ψ ≤ |B| := by
  rw [CompositionFirst.size, epsilon_one B hm, ENNReal.toReal_ofReal (height_nonneg B)]
  exact height_le B


/-- Pointwise composition on the exact domain used for exterior fields.
There is no restriction on the Fourier support of the graph. -/
theorem evaluate (B : ℝ) (hm : StripMeasure μ) (x y : ℝ) (Z : ℂ)
    (hy : (y : ℂ) + Z ∈ discs) :
    (potential B).value μ x ((y : ℂ) + Z) = -(B : ℂ)/2 * ((y : ℂ) + Z)^2 :=
  value B hm x hy

theorem on_graph (B : ℝ) (hm : StripMeasure μ) (he : δ ≤ 1/10)
    (hρ : 0 ≤ ρ) {Z : ℝ → C(profile δ,ℂ)} (hz : CompositionDifference.size μ ρ Z ≤ 1/32)
    (x : ℝ) (y : profile δ) :
    (potential B).value μ x ((y : ℂ) + synth μ Z x y) =
      -(B : ℂ)/2 * ((y : ℂ) + synth μ Z x y)^2 := by
  refine evaluate B hm x y (synth μ Z x y) ?_
  apply disc_inclusion he y.property
  apply mem_closedBall.mpr
  rw [dist_eq_norm, add_sub_cancel_left]
  exact (CompositionSeries.small_graph hρ hz x y).le

variable [SigmaFinite μ]

/-- Remark 3.15(ii), including the Fourier output and the multiplier bound
of Proposition 3.14(a) for each of the two strip measures. -/
theorem nl_N4rem_ii (B : ℝ) (hm : StripMeasure μ) (he : δ ≤ 1/10)
    (hρ : 0 ≤ ρ) {Z : ℝ → C(profile δ,ℂ)} (hZ : AEStronglyMeasurable Z μ)
    (hz : CompositionDifference.size μ ρ Z ≤ 1/32) (L : ℝ) :
    (potential B).ψ = spike (25/32 * |B|) ∧
    AnalyticGraph.mass μ 1 ρ L (potential B).ψ =
      Wiener.bracket μ ρ (fun k => ENNReal.ofReal ((potential B).ψ k)) ∧
    AnalyticGraph.mass μ 1 ρ L (potential B).ψ ≤ ENNReal.ofReal |B| ∧
    ∃ U, CompositionDifference.Composed (potential B) he μ ρ Z U ∧
      (∀ x y, synth μ U x y = -(B : ℂ)/2 * ((y : ℂ) + synth μ Z x y)^2) ∧
      CompositionDifference.size μ ρ U ≤ 2 * ENNReal.ofReal (height B) := by
  obtain ⟨U,hU⟩ := CompositionDifference.nl_N4a (potential B) he hm hρ hZ hz
    ((epsilon B hm ρ).trans_lt ENNReal.ofReal_lt_top)
  refine ⟨psi B, epsilon_one_eq B μ ρ L, ?_, U, hU, fun x y => ?_, ?_⟩
  · rw [epsilon_one B hm]
    exact ENNReal.ofReal_le_ofReal (height_le B)
  · exact (hU.value x y).trans (on_graph B hm he hρ hz x y)
  · exact hU.small.trans_eq (by rw [epsilon B hm])

open VerticalJet (Jet)
open CompositionFirst (part size)

/-- The same polynomial in the first derivative norm of nl:N4(d), with
the exact price of the exterior atom. -/
theorem first_jet (B : ℝ) (hm : StripMeasure μ) (he : δ ≤ 1/10)
    (hρ : 0 ≤ ρ) (hL : 0 ≤ L) {Z : ℝ → Jet (profile δ) 1}
    (hZ : AnalyticGraph.IsGraph μ 1 ρ L Z) (hz : CompositionFirst.Small μ ρ L Z) :
    ∃ U : ℝ → Jet (profile δ) 1, AnalyticGraph.IsGraph μ 1 ρ L U ∧
      CompositionFirst.Represents (potential B) μ Z U ∧
      (∀ x y, synth μ (part 0 U) x y =
        -(B : ℂ)/2 * ((y : ℂ) + synth μ (part 0 Z) x y)^2) ∧
      size μ ρ L U ≤ 8 * CompositionFirst.bound * height B * (1 + size μ ρ L Z)^2 := by
  obtain ⟨U,hu,hv,hs⟩ := CompositionFirst.composition (potential B) he hm hρ hL
    ((epsilon_one B hm ρ L).trans_lt ENNReal.ofReal_lt_top) hZ hz
  refine ⟨U, hu, hv, fun x y => ?_, hs.trans_eq ?_⟩
  · exact (hv x y).trans (on_graph B hm he hρ ((CompositionFirst.small_iff hZ).mp hz) x y)
  · have hh : size μ ρ L (potential B).ψ = height B := by
      rw [CompositionFirst.size, epsilon_one B hm, ENNReal.toReal_ofReal (height_nonneg B)]
    rw [hh]

end Gsqg.ExteriorShearExample

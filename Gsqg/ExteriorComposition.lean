module

public import Gsqg.ExteriorInversion
public import Gsqg.CompositionDifference
public import Gsqg.CompositionHigh

@[expose] public section

/-!
# The first-strip exterior Taylor expansion

Step 4 of Proposition 5.13 applies the nonzero projection after
composition. The Taylor constant alone may drop the horizontal average.
All positive orders come from the full vertical derivative, including
its atom at zero. We compare the resulting coefficients with the mass
proved in Step 3 before integrating any frequency.
-/

noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Topology

namespace Gsqg.ExteriorComposition

open CompositionCauchy Mixed Wiener StarProduct
open ExteriorGaussian (Source centres region open_region closedBall_region)
open ExteriorJets (discs)
open ExteriorImages (period)
open ExteriorZero (frequency)
open ModeLeibniz (profile)

structure Scale (α f : ℝ) (N : ℕ) : Prop where
  positive : 0 < α
  subcritical : α < 1
  lower : 0 < f
  count : 0 < N
  mesh : f/N ≤ 1
  period : 16 ≤ ExteriorImages.period f N

variable {α f : ℝ} {N : ℕ} {k : ℝ} {z : ℂ}

theorem discs_region : discs ⊆ region :=
  fun _ hz => closedBall_region (Or.inl hz) (Metric.mem_closedBall_self (by norm_num))

inductive Part | full | base | slope

def part : Part → ℝ → (ℂ → ℂ) → (ℂ → ℂ)
  | .full, _, g => g
  | .base, k, g => if k = 0 then 0 else g
  | .slope, _, g => deriv g

namespace Scale
variable (s : Scale α f N)

include s in
theorem delta_pos : 0 < f/N := div_pos s.lower (by exact_mod_cast s.count)

theorem analytic (q : Source) (n : ℤ) :
    DifferentiableOn ℂ (frequency α f N q (f * (firstGrid N s.count n))) region := by
  rw [firstGrid_apply,frequency]
  split
  · exact fun _ hz => (ExteriorZero.coefficient_deriv s.positive s.subcritical s.delta_pos
      s.mesh _ q hz).differentiableAt.differentiableWithinAt
  · rename_i hk
    have hn : n ≠ 0 := by rintro rfl; simp at hk
    exact ExteriorImages.holomorphic s.subcritical s.period
      (ExteriorImages.spacing s.lower s.count hn) _ q

/-- Off-grid extension to define strongly measurable coefficients.
For the counting integral only the grid matters. -/
def data (a : Part) (q : Source) (k : ℝ) : ℂ → ℂ := by
  classical
  exact if k ∈ range (firstGrid N s.count) then part a k (frequency α f N q (f*k)) else 0

theorem data_grid (a : Part) (q : Source) (n : ℤ) :
    s.data a q (firstGrid N s.count n) =
      part a (firstGrid N s.count n) (frequency α f N q (f * (firstGrid N s.count n))) := by
  rw [data,ite_eq_left (mem_range_self n)]

theorem measurable (a : Part) (q : Source) (z : ℂ) :
    Measurable fun k => s.data a q k z := by
  apply (measurable_const (a := (0:ℂ))).measurable_of_countable_ne
  apply (countable_range (firstGrid N s.count)).mono
  intro k hk
  by_contra h
  exact hk (by rw [data,ite_eq_right h]; rfl)

theorem holo (a : Part) (q : Source) (k : ℝ) : DifferentiableOn ℂ (s.data a q k) region := by
  by_cases hk : k ∈ range (firstGrid N s.count)
  · obtain ⟨n,rfl⟩ := hk
    rw [data_grid]
    cases a with
    | full => exact s.analytic q n
    | base =>
      rw [part]
      split
      · exact differentiableOn_const _
      · exact s.analytic q n
    | slope => exact (s.analytic q n).deriv open_region
  · rw [data,ite_eq_right hk]
    exact differentiableOn_const _

def field (a : Part) (q : Source) : CompositionCauchy.Field :=
  CompositionCauchy.Field.ofFunction (s.data a q) (fun z _ => s.measurable a q z)
    (fun k => (s.holo a q k).continuousOn.mono discs_region)
    (fun k => (s.holo a q k).mono (interior_subset.trans discs_region))

theorem hat (a : Part) (q : Source) (k : ℝ) (hz : z ∈ discs) :
    (s.field a q).hat k z = s.data a q k z :=
  CompositionCauchy.Field.ofFunction_hat _ _ _ _ k hz

theorem hat_grid (a : Part) (q : Source) (n : ℤ) (hz : z ∈ discs) :
    (s.field a q).hat (firstGrid N s.count n) z =
      part a (firstGrid N s.count n) (frequency α f N q (f * (firstGrid N s.count n))) z := by
  rw [s.hat a q _ hz,data_grid]

theorem base_hat (q : Source) (k : ℝ) (hz : z ∈ discs) :
    (s.field .base q).hat k z = if k = 0 then 0 else (s.field .full q).hat k z := by
  rw [s.hat _ _ _ hz,s.hat _ _ _ hz]
  by_cases hk : k = 0 <;> simp [data,part,hk]

theorem slope_hat (q : Source) (k : ℝ) (hz : z ∈ interior discs) :
    (s.field .slope q).hat k z = deriv ((s.field .full q).hat k) z := by
  have he : (s.field .full q).hat k =ᶠ[𝓝 z] s.data .full q k := by
    filter_upwards [isOpen_interior.mem_nhds hz] with w hw using s.hat _ _ _ (interior_subset hw)
  rw [s.hat _ _ _ (interior_subset hz),he.deriv_eq]
  unfold data
  split
  · rfl
  · simp

theorem base_ψ (q : Source) (k : ℝ) :
    (s.field .base q).ψ k = if k = 0 then 0 else (s.field .full q).ψ k := by
  rw [CompositionCauchy.Field.ψ_eq,CompositionCauchy.Field.ψ_eq]
  by_cases hk : k = 0
  · simp only [s.base_hat q k (Subtype.property _),ite_eq_left hk,norm_zero,ciSup_const]
  · simp only [s.base_hat q k (Subtype.property _),ite_eq_right hk]

/-- The majorant of the adjusted Taylor coefficients. -/
def major (q : Source) (k : ℝ) :=
  (s.field .base q).ψ k + (s.field .slope q).ψ k

theorem major_nonneg (q : Source) (k : ℝ) : 0 ≤ s.major q k :=
  add_nonneg ((s.field .base q).ψ_nonneg k) ((s.field .slope q).ψ_nonneg k)

theorem major_measurable (q : Source) : StronglyMeasurable (s.major q) :=
  (s.field .base q).ψ_measurable.add (s.field .slope q).ψ_measurable

variable {ε : ℝ}

def coeff (q : Source) (he : ε ≤ 1/10) : ℕ → ℝ → C(profile ε,ℂ)
  | 0 => (s.field .base q).coeff he 0
  | n+1 => (s.field .full q).coeff he (n+1)

theorem coeff_measurable (q : Source) (he : ε ≤ 1/10) (n : ℕ) :
    StronglyMeasurable (s.coeff q he n) := by
  cases n
  · exact (s.field .base q).coeff_measurable he 0
  · exact (s.field .full q).coeff_measurable he _

theorem coeff_succ (q : Source) (he : ε ≤ 1/10) (n : ℕ) (k : ℝ) (y : profile ε) :
    s.coeff q he (n+1) k y =
      (s.field .slope q).coeff he n k y / ((n:ℂ)+1) := by
  have heq : (s.field .slope q).hat k =ᶠ[𝓝 (y:ℂ)] deriv ((s.field .full q).hat k) := by
    filter_upwards [isOpen_interior.mem_nhds (profile_inside he y.property)]
      with w hw using s.slope_hat q k hw
  rw [coeff,CompositionCauchy.Field.coeff_apply,CompositionCauchy.Field.coeff_apply,
    iteratedDeriv_succ',heq.iteratedDeriv_eq,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,
    Nat.cast_one,div_div,mul_comm ((n:ℂ)+1)]

theorem coeff_bound (q : Source) (he : ε ≤ 1/10) (n : ℕ) (k : ℝ) :
    ‖s.coeff q he n k‖ ≤ (20/3:ℝ)^n * s.major q k := by
  cases n with
  | zero =>
    exact ((s.field .base q).coeff_bound he 0 k).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ((s.field .slope q).ψ_nonneg k))
        (by positivity))
  | succ n =>
    have h := s.major_nonneg q k
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro y
    have h₁ : 1 ≤ ‖(n:ℂ)+1‖ := by
      rw [← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_add,
        Complex.norm_real,Real.norm_of_nonneg (by positivity)]
      exact le_add_of_nonneg_left (by positivity)
    rw [coeff_succ,norm_div]
    refine (div_le_self (norm_nonneg _) h₁).trans
      (((s.field .slope q).coeff he n k).norm_coe_le_norm y |>.trans ?_)
    refine ((s.field .slope q).coeff_bound he n k).trans ?_
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n))
      (le_add_of_nonneg_left ((s.field .base q).ψ_nonneg k))
      ((s.field .slope q).ψ_nonneg k) (by positivity)

theorem average (q : Source) (n : ℤ) {Y : ℝ} (hY : (Y:ℂ) ∈ discs) :
    (s.field .full q).hat (firstGrid N s.count n) Y =
      ExteriorPeriodic.average α (ExteriorImages.period f N) q n Y := by
  rw [s.hat_grid _ _ _ hY]
  exact (ExteriorPeriodic.all_modes s.positive s.subcritical s.lower s.count s.period
    (discs_region hY) q n).symm

/-- The full horizontal average at k = 0 is finite. The majorant for
the Taylor series only pays for its derivatives. -/
theorem integrable_fields (q : Source) (hi : Integrable (s.major q) (first N s.count)) :
    Integrable (s.field .base q).ψ (first N s.count) ∧
    Integrable (s.field .full q).ψ (first N s.count) := by
  have hB : Integrable (s.field .base q).ψ (first N s.count) := by
    apply hi.mono' (s.field .base q).ψ_measurable.aestronglyMeasurable
    filter_upwards with k
    rw [Real.norm_of_nonneg ((s.field .base q).ψ_nonneg k)]
    exact le_add_of_nonneg_right ((s.field .slope q).ψ_nonneg k)
  refine ⟨hB,?_⟩
  have hatom : Integrable (({0} : Set ℝ).indicator fun _ => (s.field .full q).ψ 0) (first N s.count) :=
    (integrableOn_const (by rw [first_zero N s.count]; norm_num)).integrable_indicator
      (measurableSet_singleton _)
  apply (hB.add hatom).congr
  filter_upwards with k
  rw [Pi.add_apply,base_ψ]
  by_cases hk : k = 0 <;> simp [hk]

/-- Subtract just the zero mode of the uncomposed term. -/
def offset (q : Source) (he : ε ≤ 1/10) : C(profile ε,ℂ) :=
  (s.field .full q).coeff he 0 0

theorem offset_eq (q : Source) (he : ε ≤ 1/10) (y : profile ε) :
    s.offset q he y = (s.field .full q).hat 0 y := by
  simp [offset,CompositionCauchy.Field.coeff_apply]

theorem value_sub (q : Source) (hi : Integrable (s.major q) (first N s.count))
    (x : ℝ) (hz : z ∈ discs) :
    (s.field .full q).value (first N s.count) x z -
      (s.field .base q).value (first N s.count) x z = (s.field .full q).hat 0 z := by
  obtain ⟨hb,hf⟩ := s.integrable_fields q hi
  rw [CompositionCauchy.Field.value,CompositionCauchy.Field.value,
    ← integral_sub ((s.field .full q).value_integrable hf x hz)
      ((s.field .base q).value_integrable hb x hz)]
  have h : (∫ k, (({0} : Set ℝ).indicator fun _ => (s.field .full q).hat 0 z) k ∂first N s.count) =
      (s.field .full q).hat 0 z := by
    rw [integral_indicator_const _ (measurableSet_singleton _),Measure.real,first_zero]
    simp
  refine Eq.trans ?_ h
  apply integral_congr_ae
  filter_upwards with k
  rw [s.base_hat _ _ hz]
  by_cases hk : k = 0 <;> simp [hk]

theorem taylor (q : Source) (he : ε ≤ 1/10) (hi : Integrable (s.major q) (first N s.count))
    (x : ℝ) (y : profile ε) {t : ℂ} (ht : ‖t‖ < 3/20) :
    HasSum (fun n : ℕ =>
      (∫ k, Complex.exp (↑(k*x) * Complex.I) * s.coeff q he n k y ∂first N s.count) * t^n)
      ((s.field .full q).value (first N s.count) x ((y:ℂ)+t) - s.offset q he y) := by
  obtain ⟨hb,hf⟩ := s.integrable_fields q hi
  have h := (hasSum_nat_add_iff' 1).mpr ((s.field .full q).taylor hf he x y ht)
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.sum_range_one,coeff,pow_zero,mul_one,
    (s.field .base q).integral_coeff hb he,(s.field .full q).integral_coeff hf he,
    iteratedDeriv_zero,Nat.factorial_zero,Nat.cast_one,div_one] at h ⊢
  rw [s.offset_eq,← s.value_sub q hi x (interior_subset (profile_inside he y.property)),
    sub_sub,sub_add_cancel]
  exact h

section Family

open ExteriorRescaling (CellSource rescale rescale_rough sources heights heights_mem)
open ExteriorZero (valueMode verticalMode)
variable {I : Type*} [Nonempty I] {L c₁ γ : ℝ}

def weight (q : I → CellSource) :=
  ExteriorLattice.weighted f (valueMode α f N (sources s.delta_pos q) heights)
    (verticalMode α f N (sources s.delta_pos q) heights)

omit [Nonempty I] in
/-- Each individual analytic coefficient is bounded by the common
time supremum, independently at every atom. -/
theorem major_le (q : I → CellSource) (hγ : γ ≤ 1/16)
    (hq : ∀ i, ∀ᵐ p ∂volume.restrict cell,
      |q i p| ≤ exp (-(c₁*L)) ∧ (q i p ≠ 0 → |p.2| ≤ 2*γ*(f/N))) (i : I) (n : ℤ) :
    let k := firstGrid N s.count n
    s.major (rescale s.delta_pos (q i)) k ≤ ExteriorLattice.psi f
      (valueMode α f N (sources s.delta_pos q) heights)
      (verticalMode α f N (sources s.delta_pos q) heights) k := by
  intro k
  have h := ExteriorZero.all_modes s.positive s.subcritical s.lower s.count s.period s.mesh hγ
    (q := sources s.delta_pos q) heights_mem (fun j => rescale_rough s.delta_pos (hq j.1))
  have hb := h.bounded s.count n
  unfold major ExteriorLattice.psi
  rw [add_comm ((s.field .base _).ψ k)]
  apply add_le_add
  · rw [CompositionCauchy.Field.ψ_eq]
    refine ciSup_le fun z => ?_
    rw [s.hat_grid .slope _ _ z.property]
    exact le_ciSup hb.1 (i,z)
  · rw [s.base_ψ]
    by_cases hk : k = 0
    · simp [hk]
    rw [ite_eq_right hk,ite_eq_right hk,CompositionCauchy.Field.ψ_eq]
    refine ciSup_le fun z => ?_
    rw [s.hat_grid .full _ _ z.property]
    exact le_ciSup (hb.2 hk) (i,z)

omit [Nonempty I] in
theorem weighted_le (q : I → CellSource) (hγ : γ ≤ 1/16)
    (hq : ∀ i, ∀ᵐ p ∂volume.restrict cell,
      |q i p| ≤ exp (-(c₁*L)) ∧ (q i p ≠ 0 → |p.2| ≤ 2*γ*(f/N))) (i : I) :
    ∀ᵐ k ∂first N s.count,
      ExteriorLattice.weight f k * s.major (rescale s.delta_pos (q i)) k ≤ s.weight q k :=
  ae_atoms_iff.mpr fun n => mul_le_mul_of_nonneg_left (s.major_le q hγ hq i n)
    (by unfold ExteriorLattice.weight; positivity)

def mass (q : Source) (ρ : ℝ) :=
  bracket (first N s.count) ρ (fun k => ENNReal.ofReal (s.major q k))

omit [Nonempty I] in
theorem mass_le {ρ B : ℝ} (q : I → CellSource) (hγ : γ ≤ 1/16)
    (hq : ∀ i, ∀ᵐ p ∂volume.restrict cell,
      |q i p| ≤ exp (-(c₁*L)) ∧ (q i p ≠ 0 → |p.2| ≤ 2*γ*(f/N)))
    (hi : Integrable (s.weight q) (first N s.count))
    (hb : (∫ k, s.weight q k ∂first N s.count) ≤ B)
    (hρ : ρ ≤ f/16) (i : I) :
    s.mass (rescale s.delta_pos (q i)) ρ ≤ ENNReal.ofReal B := by
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hb)
  have hpos : ∀ᵐ k ∂first N s.count, 0 ≤ s.weight q k :=
    ae_of_all _ fun _ => ExteriorLattice.weighted_nonneg ..
  rw [mass,bracket_eq (s.major_measurable _).measurable.ennreal_ofReal,
    ofReal_integral_eq_lintegral_ofReal hi hpos]
  apply lintegral_mono_ae
  filter_upwards [s.weighted_le q hγ hq i] with k hk
  rw [Wiener.analytic,← ENNReal.ofReal_mul (s.major_nonneg _ _),mul_comm]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (s.major_nonneg _ _)) hk
  exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hρ (abs_nonneg _))).trans
    (le_mul_of_one_le_left (exp_pos _).le
      (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))))

end Family

open CompositionDifference (size)
open Gsqg.CompositionSeries (series)

def atom (u : C(profile ε,ℂ)) := ({0} : Set ℝ).indicator fun _ => u

theorem integrable_atom (u : C(profile ε,ℂ)) :
    Integrable (atom u) (first N s.count) :=
  (integrableOn_const (by rw [first_zero N s.count]; norm_num)).integrable_indicator
    (measurableSet_singleton _)

theorem synth_atom (u : C(profile ε,ℂ)) (x : ℝ) :
    synth (first N s.count) (atom u) x = u := by
  have h : (∫ k, atom u k ∂first N s.count) = u := by
    rw [atom,integral_indicator_const _ (measurableSet_singleton _),Measure.real,first_zero]
    simp
  refine Eq.trans ?_ h
  apply integral_congr_ae
  filter_upwards with k
  by_cases hk : k = 0 <;> simp [atom,hk]

/-- Projection acts on the output after all products and sums. -/
def project (U : ℝ → C(profile ε,ℂ)) := ({0} : Set ℝ)ᶜ.indicator U

@[simp] theorem project_zero (U : ℝ → C(profile ε,ℂ)) : project U 0 = 0 := by
  simp [project]

theorem project_apply {k : ℝ} (hk : k ≠ 0) (U : ℝ → C(profile ε,ℂ)) :
    project U k = U k := by simp [project,hk]

variable {ρ B : ℝ} {Z U V W : ℝ → C(profile ε,ℂ)}

def adjusted (q : Source) (he : ε ≤ 1/10) (U : ℝ → C(profile ε,ℂ)) :=
  U - atom (s.offset q he)

theorem project_adjusted (q : Source) (he : ε ≤ 1/10) (U : ℝ → C(profile ε,ℂ)) :
    project (s.adjusted q he U) = project U := by
  ext k
  by_cases hk : k = 0 <;> simp [project,adjusted,atom,hk]

/-- U itself synthesizes the field composed with the graph. Its adjusted
series differs only by the uncomposed constant mode. -/
structure Result (s : Scale α f N) (q : Source) (he : ε ≤ 1/10)
    (ρ : ℝ) (Z U : ℝ → C(profile ε,ℂ)) : Prop where
  integrable : Integrable U (first N s.count)
  expansion : ∀ x, HasSum
    (fun n => synth (first N s.count) (s.coeff q he n) x * synth (first N s.count) Z x ^ n)
    (synth (first N s.count) (s.adjusted q he U) x)
  synthesis : ∀ x y, synth (first N s.count) U x y =
    (s.field .full q).value (first N s.count) x ((y:ℂ)+synth (first N s.count) Z x y)
  projected : Integrable (project U) (first N s.count)
  pointwise : ∀ᵐ k ∂first N s.count, ‖project U k‖ₑ ≤
    star (first N s.count) (fun r => ENNReal.ofReal (s.major q r))
      (series (first N s.count) (fun r => ‖Z r‖ₑ) (fun n => (20/3)^n)) k
  bound : size (first N s.count) ρ (project U) ≤ 2 * s.mass q ρ

theorem compose (q : Source) (he : ε ≤ 1/10) (hρ : 0 ≤ ρ) (hm : s.mass q ρ < ⊤)
    (hZ : AEStronglyMeasurable Z (first N s.count))
    (hs : size (first N s.count) ρ Z ≤ 1/32) :
    ∃ U, s.Result q he ρ Z U := by
  let m := first N s.count
  obtain ⟨F,hF,hseries,hval,hstar,hb⟩ := CompositionSeries.analytic_compose
    (A := s.coeff q he)
    (Ψ := fun x y t => (s.field .full q).value m x ((y:ℂ)+t) - s.offset q he y)
    (first_conv_ac N s.count) (first_zero N s.count) hρ hZ hs
    (s.major_measurable q) (s.major_nonneg q) hm (s.coeff_measurable q he)
    (s.coeff_bound q he) (fun hi x y _ ht => s.taylor q he hi x y ht)
  let U := F + atom (s.offset q he)
  have hi := s.integrable_atom (s.offset q he)
  have hu : Integrable U m := hF.add hi
  have hd : ∀ᵐ k ∂m, ‖project U k‖ₑ ≤ ‖F k‖ₑ := by
    filter_upwards with k
    by_cases hk : k = 0 <;> simp [U,project,atom,hk]
  refine ⟨U,hu,?_,?_,hu.indicator (measurableSet_singleton _).compl,
    ?_,(bracket_mono hd ρ).trans hb⟩
  · simpa only [adjusted,U,add_sub_cancel_right] using hseries
  · intro x y
    rw [CompositionDifference.synth_add hF hi x,s.synth_atom,
      add_apply,hval,sub_add_cancel]
  · filter_upwards [hd,hstar] with k hk hg using hk.trans hg

open CompositionDifference (Difference energy)
open ModeContinuity (ext ext_apply weighted)

theorem project_difference {d : ℝ≥0∞}
    (h : Difference (first N s.count) ρ d Z W U V) :
    Difference (first N s.count) ρ d Z W (project U) (project V) := by
  refine ⟨?_,(bracket_mono ?_ ρ).trans h.sup,?_⟩
  · obtain ⟨w,hw,hwm,hwi,hb,b,he,hh⟩ := h.pointwise
    refine ⟨w,hw,hwm,hwi,hb,b,he,?_⟩
    filter_upwards [hh] with k hk
    by_cases h₀ : k = 0 <;> simp [project,h₀,hk]
  · filter_upwards with k
    by_cases h₀ : k = 0 <;> simp [project,h₀]
  · intro φ q P B hw
    refine (bracket_mono ?_ ρ).trans (h.vertical hw)
    filter_upwards with k
    by_cases h₀ : k = 0
    · have hzero : weighted φ (0 : C(profile ε,ℂ)) = 0 := by
        have hpoly : (∫ y in profile ε, (φ y * ‖ext (0 : C(profile ε,ℂ)) y‖)^2) = 0 := by
          rw [← integral_zero (μ := volume.restrict (profile ε)) (G := ℝ)]
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem (isCompact_iff_compactSpace.mpr
            (inferInstance : CompactSpace (profile ε))).measurableSet] with y hy
          simp [ext_apply _ hy]
        rw [weighted,hpoly,Real.sqrt_zero]
      simp [energy,h₀,hzero]
    · simp [energy,project_apply h₀]

/-- The same full composition gives the Lipschitz estimates in the
sup and vertical energy norms after deleting its output mean. -/
theorem difference (q : Source) (he : ε ≤ 1/10) (hρ : 0 ≤ ρ) (hm : s.mass q ρ < ⊤)
    (hZ : Integrable Z (first N s.count)) (hW : Integrable W (first N s.count))
    (hz : size (first N s.count) ρ Z ≤ 1/32) (hw : size (first N s.count) ρ W ≤ 1/32)
    (hu : s.Result q he ρ Z U) (hv : s.Result q he ρ W V) :
    Difference (first N s.count) ρ (s.mass q ρ) Z W (project U) (project V) := by
  obtain ⟨ha,hb⟩ := CompositionSeries.coeff_spec hρ (s.major_measurable q)
    (s.major_nonneg q) hm (s.coeff_measurable q he) (s.coeff_bound q he)
  have hi := s.integrable_atom (s.offset q he)
  rw [← s.project_adjusted q he U,← s.project_adjusted q he V]
  exact s.project_difference (CompositionDifference.estimate (.inr ⟨N,s.count,rfl⟩) hρ hm
    ha hb hZ hW hz hw (hu.integrable.sub hi) (hv.integrable.sub hi) hu.expansion hv.expansion)

theorem value_stream (q : Source) (x : ℝ) {Y : ℝ} (hY : (Y:ℂ) ∈ discs) :
    (s.field .full q).value (first N s.count) x Y =
      (ExteriorPeriodic.stream α (ExteriorImages.period f N) q (x/f) Y : ℂ) :=
  ExteriorInversion.value_of_grid s.positive s.subcritical s.lower s.count s.period
    (discs_region hY) q x (fun k => (s.field .full q).hat k Y) (fun n => s.average q n hY)

section Family
open ExteriorRescaling (CellSource rescale)
open FirstScale (waveCount waveCount_bounds)
variable {I : Type*} [Nonempty I] {c c₁ C : ℝ}

/-- At real graph heights, synthesis gives the original torus stream
at x/f, including the horizontal average before projection. -/
theorem physical {γ : ℝ} (hg : γ ≤ 1/16) {θ : CellSource}
    (hθ : ∀ᵐ p ∂volume.restrict cell, θ p ≠ 0 → |p.2| ≤ 2*γ*(f/N))
    (he : ε ≤ 1/10) (hρ : 0 ≤ ρ) (hs : size (first N s.count) ρ Z ≤ 1/32)
    (hu : s.Result (rescale s.delta_pos θ) he ρ Z U)
    (x : ℝ) (y : profile ε) {Y : ℝ}
    (hY : (Y:ℂ) = (y:ℂ) + synth (first N s.count) Z x y) :
    synth (first N s.count) U x y =
      (((((f/N)^2)⁻¹ * ∫ p in cell, ExteriorInversion.original α (f/N) (x/f) Y θ p : ℝ)):ℂ) := by
  have hz : (Y:ℂ) ∈ discs := by
    apply disc_inclusion he y.property
    rw [Metric.mem_closedBall,dist_eq_norm,hY,add_sub_cancel_left]
    exact (CompositionSeries.small_graph hρ hs x y).le
  rw [hu.synthesis,← hY,s.value_stream _ x hz,ExteriorImages.period,
    (ExteriorInversion.original_integral s.positive s.subcritical
      s.delta_pos s.period hg hθ (discs_region hz) (x/f)).2]

/-- The actual torus data imply the small field bound uniformly in
time and throughout the first-strip range of analytic radii. -/
theorem eventual (hα : 0 < α) (ha : α < 1) (hc : 0 < c)
    (hc' : c ≤ 1) (hc₁ : 0 < c₁) :
    ∀ᶠ L : ℝ in atTop, ∀ {f γ : ℝ}, f ∈ Icc c C → γ ≤ 1/16 →
      let N := waveCount α L
      ∀ q : I → CellSource,
        (∀ i, ∀ᵐ p ∂volume.restrict cell,
          |q i p| ≤ exp (-(c₁*L)) ∧ (q i p ≠ 0 → |p.2| ≤ 2*γ*(f/N))) →
        ∃ s : Scale α f N, Integrable (s.weight q) (first N s.count) ∧
          (∫ k, s.weight q k ∂first N s.count) ≤ exp (-(c₁*L)/2) ∧
          ∀ i : I, ∀ ρ ∈ Icc 0 (f/16),
          s.mass (rescale s.delta_pos (q i)) ρ ≤ ENNReal.ofReal (exp (-(c₁*L)/2)) ∧
          ∀ {ε : ℝ} (he : ε ≤ 1/10) {Z : ℝ → C(profile ε,ℂ)},
            AEStronglyMeasurable Z (first N s.count) →
            size (first N s.count) ρ Z ≤ 1/32 →
            ∃ U, s.Result (rescale s.delta_pos (q i)) he ρ Z U ∧
              size (first N s.count) ρ (project U) ≤ 2 * ENNReal.ofReal (exp (-(c₁*L)/2)) := by
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop C,
    ExteriorImages.period_eventual hα ha C,
    ExteriorRescaling.psiper (I:=I) (C:=C) hα ha hc hc' hc₁] with L hL hC hp h
  intro f γ hf hγ N q hq
  obtain ⟨hN,hδ,hi,hb⟩ := h hf hγ q hq
  have hf' := hc.trans_le hf.1
  have hl := hf.2.trans (hC.trans (waveCount_bounds hα ha hL).2.1)
  let t : Scale α f N := ⟨hα,ha,hf',hN,(div_le_one (by positivity)).mpr hl,hp hf' hf.2⟩
  refine ⟨t,hi,hb,?_⟩
  intro i ρ hρ
  have hm := t.mass_le q hγ hq hi hb hρ.2 i
  refine ⟨hm,?_⟩
  intro ε he Z hZ hz
  obtain ⟨U,hU⟩ := t.compose _ he hρ.1 (hm.trans_lt ENNReal.ofReal_lt_top) hZ hz
  exact ⟨U,hU,hU.bound.trans (mul_le_mul_right hm _)⟩

end Family

section Uniform

open Gsqg.CompositionSeries (star_mono power_zero series_bound geometric_bound)

/-- The weight in the first-strip source norm at a single time. -/
def radius (ρ k : ℝ) := ENNReal.ofReal (1+|k|) * Wiener.analytic ρ k

theorem radius_measurable (ρ : ℝ) : Measurable (radius ρ) :=
  (show Continuous (fun k : ℝ => 1+|k|) by fun_prop).measurable.ennreal_ofReal.mul
    (measurable_analytic ρ)

theorem radius_add (hρ : 0 ≤ ρ) (x y : ℝ) :
    radius ρ (x+y) ≤ radius ρ x * radius ρ y := by
  unfold radius
  rw [mul_mul_mul_comm (ENNReal.ofReal (1+|x|))]
  apply mul_le_mul' _ (analytic_add hρ _ _)
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [abs_add_le x y,mul_nonneg (abs_nonneg x) (abs_nonneg y)])

variable {u v a b : ℝ → ℝ≥0∞}

theorem star_radius (hρ : 0 ≤ ρ) (hu : Measurable u) (hv : AEMeasurable v (first N s.count))
    (ha : radius ρ * u ≤ᵐ[first N s.count] a) (hb : radius ρ * v ≤ᵐ[first N s.count] b) :
    radius ρ * star (first N s.count) u v ≤ᵐ[first N s.count] star (first N s.count) a b := by
  have hc := first_conv_ac N s.count
  have hz : radius ρ * hv.mk v ≤ᵐ[first N s.count] b := by
    filter_upwards [hv.ae_eq_mk,hb] with k hk h
    simpa only [Pi.mul_apply,← hk] using h
  have hw := radius_measurable ρ
  have hi := weighted_star_le hc hu hv.measurable_mk hw hw hw (radius_add hρ)
  have h₁ : star (first N s.count) u v ≤ᵐ[first N s.count] star (first N s.count) u (hv.mk v) :=
    star_mono hc (ae_of_all _ fun _ => le_rfl) hv.ae_eq_mk.le
  filter_upwards [hi,h₁,star_mono hc ha hz] with k hk hl ht
  exact (mul_le_mul_right hl _).trans (hk.trans ht)

theorem series_radius (hρ : 0 ≤ ρ) (hv : AEMeasurable v (first N s.count))
    (hb : radius ρ * v ≤ᵐ[first N s.count] b) (d : ℕ → ℝ≥0∞) :
    radius ρ * series (first N s.count) v d ≤ᵐ[first N s.count] series (first N s.count) b d := by
  let m := first N s.count
  have hpow (n : ℕ) : radius ρ * starPow m v n ≤ᵐ[m] starPow m b n := by
    induction n with
    | zero =>
      filter_upwards [power_zero (first_zero N s.count) v,power_zero (first_zero N s.count) b]
        with k hk hl
      rw [Pi.mul_apply,← hk,← hl]
      by_cases h : k = 0
      · simp [h,radius,Wiener.analytic]
      · simp [spike_ne _ h]
    | succ n ih => exact s.star_radius hρ (measurable_starPow m v n) hv ih hb
  filter_upwards [ae_all_iff.mpr hpow] with k hk
  rw [Pi.mul_apply,series,series,← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n => ?_
  rw [mul_left_comm]
  exact mul_le_mul_right (hk n) _

theorem dominant (hρ : 0 ≤ ρ) (hu : Measurable u) (hv : AEMeasurable v (first N s.count))
    (ha : radius ρ * u ≤ᵐ[first N s.count] a) (hb : radius ρ * v ≤ᵐ[first N s.count] b)
    (d : ℕ → ℝ≥0∞) :
    radius ρ * star (first N s.count) u (series (first N s.count) v d) ≤ᵐ[first N s.count]
      star (first N s.count) a (series (first N s.count) b d) := by
  exact s.star_radius hρ hu (Measurable.tsum (f := fun n k => d n * starPow (first N s.count) v n k)
    (fun _ => measurable_const.fun_mul (measurable_starPow _ _ _))).aemeasurable
    ha (s.series_radius hρ hv hb d)

theorem zero_radius (m : Measure ℝ) (g : ℝ → ℝ≥0∞) :
    bracket m 0 g = ∫⁻ k, g k ∂m := by
  simp [bracket,Wiener.mass,Wiener.analytic,withDensity_apply _ MeasurableSet.univ]

theorem radius_size {g : ℝ → ℝ≥0∞} (hZ : AEStronglyMeasurable Z (first N s.count))
    (hg : radius ρ * (fun k => ‖Z k‖ₑ) ≤ᵐ[first N s.count] g) :
    size (first N s.count) ρ Z ≤ bracket (first N s.count) 0 g := by
  rw [zero_radius,CompositionDifference.size,
    TameNorm.bracket_ae hZ.eNorm]
  apply lintegral_mono_ae
  filter_upwards [hg] with k hk
  rw [mul_comm]
  refine le_trans (mul_le_mul_left ?_ _) hk
  exact le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr
    (le_add_of_nonneg_right (abs_nonneg _)))

open ExteriorRescaling (CellSource rescale)
variable {I : Type*} {γ L c₁ : ℝ}

theorem major_uniform (q : I → CellSource) (hγ : γ ≤ 1/16)
    (hq : ∀ i, ∀ᵐ p ∂volume.restrict cell,
      |q i p| ≤ exp (-(c₁*L)) ∧ (q i p ≠ 0 → |p.2| ≤ 2*γ*(f/N)))
    (hρ : ρ ≤ f/16) (i : I) :
    radius ρ * (fun k => ENNReal.ofReal (s.major (rescale s.delta_pos (q i)) k))
      ≤ᵐ[first N s.count] fun k => ENNReal.ofReal (s.weight q k) := by
  filter_upwards [s.weighted_le q hγ hq i] with k hk
  rw [Pi.mul_apply,radius,Wiener.analytic,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right ?_
    (s.major_nonneg _ _)).trans hk)
  exact mul_le_mul (le_self_pow₀ (le_add_of_nonneg_right (abs_nonneg _)) (by norm_num))
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hρ (abs_nonneg _)))
    (exp_pos _).le (sq_nonneg _)

theorem uniform_bound {I : Type*} {ρ : I → ℝ} {Z U : I → ℝ → C(profile ε,ℂ)}
    {g : ℝ → ℝ≥0∞} {p : I → Source}
    (he : ε ≤ 1/10) (hρ : ∀ i, 0 ≤ ρ i)
    (hA : ∀ i, radius (ρ i) * (fun k => ENNReal.ofReal (s.major (p i) k))
      ≤ᵐ[first N s.count] a)
    (hZ : ∀ i, AEStronglyMeasurable (Z i) (first N s.count))
    (hg : ∀ i, radius (ρ i) * (fun k => ‖Z i k‖ₑ) ≤ᵐ[first N s.count] g)
    (hs : bracket (first N s.count) 0 g ≤ 1/32)
    (hU : ∀ i, s.Result (p i) he (ρ i) (Z i) (U i)) :
    (∫⁻ k, ⨆ i, radius (ρ i) k * ‖project (U i) k‖ₑ ∂first N s.count) ≤
      2 * bracket (first N s.count) 0 a := by
  let m := first N s.count
  let d := fun n : ℕ => (20/3:ℝ≥0∞)^n
  have ht (i : I) : ∀ᵐ k ∂m, radius (ρ i) k * ‖project (U i) k‖ₑ ≤
      star m a (series m g d) k := by
    filter_upwards [(hU i).pointwise,s.dominant (hρ i)
      (s.major_measurable _).measurable.ennreal_ofReal
      (hZ i).eNorm (hA i) (hg i) d] with k hk hb
    exact (mul_le_mul_right hk _).trans hb
  have hc := first_conv_ac N s.count
  have hd := series_bound hc (first_zero N s.count) (le_refl (0:ℝ)) hs geometric_bound
  rw [mul_comm]
  refine le_trans ?_ ((bracket_star hc (le_refl (0:ℝ)) a (series m g d)).trans
    (mul_le_mul_right hd _))
  rw [zero_radius]
  apply lintegral_mono_ae
  exact ae_atoms_iff.mpr fun n => iSup_le fun i => ae_atoms_iff.mp (ht i) n

/-- A single bound controls all times after taking the supremum
*inside* the lattice sum. The graph and its radius are sampled at
the same time. No regularity in the time parameter is needed. -/
theorem uniform (q : I → CellSource) (hγ : γ ≤ 1/16)
    (hq : ∀ i, ∀ᵐ p ∂volume.restrict cell,
      |q i p| ≤ exp (-(c₁*L)) ∧ (q i p ≠ 0 → |p.2| ≤ 2*γ*(f/N)))
    (hi : Integrable (s.weight q) (first N s.count))
    (hb : (∫ k, s.weight q k ∂first N s.count) ≤ B)
    {ρ : I → ℝ} (hρ : ∀ i, ρ i ∈ Icc 0 (f/16)) (he : ε ≤ 1/10)
    {Z : I → ℝ → C(profile ε,ℂ)}
    (hZ : ∀ i, AEStronglyMeasurable (Z i) (first N s.count))
    (hs : (∫⁻ k, ⨆ i, radius (ρ i) k * ‖Z i k‖ₑ ∂first N s.count) ≤ 1/32) :
    ∃ U : I → ℝ → C(profile ε,ℂ),
      (∀ i, s.Result (rescale s.delta_pos (q i)) he (ρ i) (Z i) (U i)) ∧
      (∫⁻ k, ⨆ i, radius (ρ i) k * ‖project (U i) k‖ₑ ∂first N s.count) ≤
        2 * ENNReal.ofReal B := by
  let g := fun k => ⨆ i, radius (ρ i) k * ‖Z i k‖ₑ
  have hg (i : I) : radius (ρ i) * (fun k => ‖Z i k‖ₑ) ≤ᵐ[first N s.count] g :=
    ae_of_all _ fun k => le_iSup (fun j => radius (ρ j) k * ‖Z j k‖ₑ) i
  have hs' : bracket (first N s.count) 0 g ≤ 1/32 := by rw [zero_radius]; exact hs
  choose U hu using fun i => s.compose _ he (hρ i).1
    ((s.mass_le q hγ hq hi hb (hρ i).2 i).trans_lt ENNReal.ofReal_lt_top)
    (hZ i) ((s.radius_size (hZ i) (hg i)).trans hs')
  refine ⟨U,hu,(s.uniform_bound he (fun i => (hρ i).1)
    (fun i => s.major_uniform q hγ hq (hρ i).2 i) hZ hg hs' hu).trans ?_⟩
  apply mul_le_mul_right
  have hpos : ∀ᵐ k ∂first N s.count, 0 ≤ s.weight q k :=
    ae_of_all _ fun _ => ExteriorLattice.weighted_nonneg ..
  rw [zero_radius,← ofReal_integral_eq_lintegral_ofReal hi hpos]
  exact ENNReal.ofReal_le_ofReal hb

open VerticalJet (Jet Pair coord)
open CompositionHigh (entry spatial)

def top {E : Type*} [NormedAddCommGroup E] (r : I → ℝ) (F : I → ℝ → E) (k : ℝ) :=
  ⨆ i, radius (r i) k * ‖F i k‖ₑ

def cost {E : Type*} [NormedAddCommGroup E] (r : I → ℝ) (F : I → ℝ → E) :=
  ∫⁻ k, top r F k ∂first N s.count

theorem radius_le {E : Type*} [NormedAddCommGroup E] (r : I → ℝ) (F : I → ℝ → E) (i : I) :
    radius (r i) * (fun k => ‖F i k‖ₑ) ≤ᵐ[first N s.count] top r F :=
  ae_of_all _ fun k => le_iSup (fun j => radius (r j) k * ‖F j k‖ₑ) i

theorem measurable_lattice (g : ℝ → ℝ≥0∞) : AEMeasurable g (first N s.count) := by
  let A := range (firstGrid N s.count)
  refine ⟨A.indicator g,?_,ae_atoms_iff.mpr fun n =>
    (indicator_of_mem (mem_range_self n) g).symm⟩
  apply (measurable_const (a := (0:ℝ≥0∞))).measurable_of_countable_ne
  apply (countable_range (firstGrid N s.count)).mono
  intro k hk
  by_contra h
  exact hk (indicator_of_notMem h g).symm

theorem cost_entry {r : I → ℝ} {F : I → ℝ → Jet (profile ε) 1} (n : ℕ) :
    s.cost r (fun i => entry (F i) n) ≤ s.cost r F := by
  apply lintegral_mono
  intro k
  refine iSup_mono fun i => mul_le_mul_right ?_ _
  rw [← ofReal_norm,← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (VerticalJet.norm_component_le _ _ _ _)

theorem slope_amplitude (q : Source) (ρ : ℝ) :
    CompositionHigh.amplitude (s.field .slope q) (first N s.count) ρ ≤ s.mass q ρ := by
  apply bracket_mono
  exact ae_of_all _ fun k => ENNReal.ofReal_le_ofReal
    (le_add_of_nonneg_left ((s.field .base q).ψ_nonneg k))

/-- Every vertical derivative of the full slope, including its zero
mode, is composed on the same time-indexed family of graphs. -/
theorem slope_uniform (q : I → CellSource) (hγ : γ ≤ 1/16)
    (hq : ∀ i, ∀ᵐ p ∂volume.restrict cell,
      |q i p| ≤ exp (-(c₁*L)) ∧ (q i p ≠ 0 → |p.2| ≤ 2*γ*(f/N)))
    (hi : Integrable (s.weight q) (first N s.count))
    (hb : (∫ k, s.weight q k ∂first N s.count) ≤ B)
    {r : I → ℝ} (hr : ∀ i, r i ∈ Icc 0 (f/16)) (he : ε ≤ 1/10)
    {Z : I → ℝ → C(profile ε,ℂ)}
    (hZ : ∀ i, Integrable (Z i) (first N s.count)) (hs : s.cost r Z ≤ 1/32)
    (j : ℕ) :
    ∃ V : I → ℝ → C(profile ε,ℂ),
      (∀ i, Integrable (V i) (first N s.count)) ∧
      (∀ i x y, synth (first N s.count) (V i) x y =
        iteratedDeriv j ((s.field .slope (rescale s.delta_pos (q i))).value (first N s.count) x)
          ((y:ℂ) + synth (first N s.count) (Z i) x y)) ∧
      s.cost r V ≤ CompositionHigh.bound j * ENNReal.ofReal B := by
  let m := first N s.count
  let p := fun i => rescale s.delta_pos (q i)
  let P := fun i => s.field .slope (p i)
  let a := fun k => ENNReal.ofReal (s.weight q k)
  have ha (i : I) : CompositionHigh.amplitude (P i) m (r i) < ⊤ :=
    (s.slope_amplitude _ _).trans_lt
      ((s.mass_le q hγ hq hi hb (hr i).2 i).trans_lt ENNReal.ofReal_lt_top)
  have hg : bracket m 0 (top r Z) ≤ 1/32 := by rw [zero_radius]; exact hs
  have hz (i : I) := (s.radius_size (hZ i).1 (s.radius_le r Z i)).trans hg
  choose V hV hv ht _ using fun i => CompositionHigh.Psii (P i)
    (.inr ⟨N,s.count,rfl⟩) he (hr i).1 (ha i) (hZ i) (hz i) j
  refine ⟨V,hV,hv,?_⟩
  let d := CompositionHigh.coefficient j
  have hA (i : I) : radius (r i) * CompositionHigh.majorant (P i) ≤ᵐ[m] a := by
    filter_upwards [s.major_uniform q hγ hq (hr i).2 i] with k hk
    exact (mul_le_mul_right (ENNReal.ofReal_le_ofReal
      (le_add_of_nonneg_left ((s.field .base (p i)).ψ_nonneg k))) _).trans hk
  have ht' (i : I) : ∀ᵐ k ∂m, radius (r i) k * ‖V i k‖ₑ ≤
      star m a (series m (top r Z) d) k := by
    filter_upwards [ht i,s.dominant (hr i).1 (P i).ψ_measurable.measurable.ennreal_ofReal
      (hZ i).1.eNorm (hA i) (s.radius_le r Z i) d] with k hk h
    exact (mul_le_mul_right hk _).trans h
  have hc := first_conv_ac N s.count
  have hd := series_bound hc (first_zero N s.count) (le_refl (0:ℝ)) hg
    (CompositionHigh.coefficient_sum j).le
  have hA' : bracket m 0 a ≤ ENNReal.ofReal B := by
    have hpos : ∀ᵐ k ∂first N s.count, 0 ≤ s.weight q k :=
      ae_of_all _ fun _ => ExteriorLattice.weighted_nonneg ..
    rw [zero_radius,← ofReal_integral_eq_lintegral_ofReal hi hpos]
    exact ENNReal.ofReal_le_ofReal hb
  rw [mul_comm]
  refine le_trans ?_ ((bracket_star hc (le_refl (0:ℝ)) a (series m (top r Z) d)).trans
    (mul_le_mul' hA' hd))
  rw [zero_radius]
  apply lintegral_mono_ae
  exact ae_atoms_iff.mpr fun n => iSup_le fun i => ae_atoms_iff.mp (ht' i) n

theorem jet_step {Y : ℝ → C(profile ε,ℂ)} (hρ : 0 ≤ ρ) (D : Set ℝ)
    (hU : Integrable U (first N s.count)) (hV : Integrable V (first N s.count))
    (hY : Integrable Y (first N s.count))
    (ha : radius ρ * (fun k => ‖V k‖ₑ) ≤ᵐ[first N s.count] a)
    (hb : radius ρ * (fun k => ‖Y k‖ₑ) ≤ᵐ[first N s.count] b)
    (hp : ∀ x, Pair (profile ε) (synth (first N s.count) U x)
      (synth (first N s.count) V x + synth (first N s.count) V x * synth (first N s.count) Y x)) :
    ∃ G : ℝ → Jet (profile ε) 1, Integrable G (first N s.count) ∧
      entry G 0 =ᵐ[first N s.count] U ∧
      ∀ᵐ k ∂first N s.count, radius ρ k * ‖D.indicator G k‖ₑ ≤
        radius ρ k * ‖D.indicator U k‖ₑ + a k + star (first N s.count) a b k := by
  let m := first N s.count
  let v := hV.1.eNorm.mk _
  have hv : radius ρ * v ≤ᵐ[m] a := by
    filter_upwards [hV.1.eNorm.ae_eq_mk,ha] with k hk hh
    simpa only [v,Pi.mul_apply,← hk] using hh
  obtain ⟨R,hR,hr,hrb⟩ := CompositionSeries.product (first_conv_ac N s.count) hV hY
    (u := v) (v := fun k => ‖Y k‖ₑ) hV.1.eNorm.ae_eq_mk.le (ae_of_all _ fun _ => le_rfl)
  let F : Fin 2 → ℝ → C(profile ε,ℂ) := ![U,V+R]
  have hf (j : Fin 2) : Integrable (F j) m := by
    fin_cases j
    · exact hU
    · exact hV.add hR
  have hp' (j : Fin 1) (x : ℝ) :
      Pair (profile ε) (synth m (F j.castSucc) x) (synth m (F j.succ) x) := by
    fin_cases j
    change Pair _ (synth m U x) (synth m (V+R) x)
    rw [CompositionDifference.synth_add hV hR,hr]
    exact hp x
  obtain ⟨G,hG,hg⟩ := CompositionHigh.pack (m := 1) (.inr ⟨N,s.count,rfl⟩) F hf hp'
  refine ⟨G,hG,?_,?_⟩
  · filter_upwards [hg] with k hk
    rw [entry,VerticalJet.component_eq _ _ (by norm_num : 0 ≤ 1)]
    exact hk 0
  · filter_upwards [hg,ha,hrb,s.star_radius hρ hV.1.eNorm.measurable_mk hY.1.eNorm hv hb]
      with k hk hv' hr' hh
    by_cases h : k ∈ D
    · rw [indicator_of_mem h,indicator_of_mem h,← ofReal_norm,VerticalJet.norm_eq_sum,
        Fin.sum_univ_two,hk,hk]
      change radius ρ k * ENNReal.ofReal (‖U k‖ + ‖V k+R k‖) ≤ _
      rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),ofReal_norm,ofReal_norm,
        mul_add,add_assoc]
      refine add_le_add le_rfl ((mul_le_mul_right (eNorm_add_le (V k) (R k)) _).trans ?_)
      rw [mul_add]
      exact add_le_add hv' ((mul_le_mul_right hr' _).trans hh)
    · rw [indicator_of_notMem h,← ofReal_norm,norm_zero,ENNReal.ofReal_zero,mul_zero]
      exact zero_le

theorem jet_family {U V Y : I → ℝ → C(profile ε,ℂ)} {r : I → ℝ}
    (hr : ∀ i, 0 ≤ r i) (D : Set ℝ)
    (hU : ∀ i, Integrable (U i) (first N s.count))
    (hV : ∀ i, Integrable (V i) (first N s.count))
    (hY : ∀ i, Integrable (Y i) (first N s.count))
    (hp : ∀ i x, Pair (profile ε) (synth (first N s.count) (U i) x)
      (synth (first N s.count) (V i) x +
        synth (first N s.count) (V i) x * synth (first N s.count) (Y i) x)) :
    ∃ G : I → ℝ → Jet (profile ε) 1,
      (∀ i, Integrable (G i) (first N s.count)) ∧
      (∀ i, entry (G i) 0 =ᵐ[first N s.count] U i) ∧
      s.cost r (fun i => D.indicator (G i)) ≤ s.cost r (fun i => D.indicator (U i)) +
        s.cost r V + s.cost r V * s.cost r Y := by
  let m := first N s.count
  choose G hG hg hh using fun i => s.jet_step (hr i) D (hU i) (hV i) (hY i)
    (s.radius_le r V i) (s.radius_le r Y i) (hp i)
  refine ⟨G,hG,hg,?_⟩
  have hc := bracket_star (first_conv_ac N s.count) (le_refl (0:ℝ)) (top r V) (top r Y)
  simp only [zero_radius] at hc
  let u := fun i => D.indicator (U i)
  unfold cost
  refine le_trans ?_ (add_le_add le_rfl hc)
  rw [← lintegral_add_left' (s.measurable_lattice (top r u)),
    ← lintegral_add_left' (s.measurable_lattice _)]
  apply lintegral_mono_ae
  refine ae_atoms_iff.mpr fun n => iSup_le fun i => ?_
  refine (ae_atoms_iff.mp (hh i) n).trans ?_
  exact add_le_add (add_le_add (ae_atoms_iff.mp (s.radius_le r u i) n) le_rfl) le_rfl

theorem slope_deriv (q : Source) (hρ : 0 ≤ ρ) (hm : s.mass q ρ < ⊤) (x : ℝ)
    (hz : z ∈ interior discs) :
    HasDerivAt ((s.field .full q).value (first N s.count) x)
      ((s.field .slope q).value (first N s.count) x z) z := by
  have hi := (s.integrable_fields q (CompositionSeries.integrable_majorant hρ
    (s.major_measurable q) (s.major_nonneg q) hm)).2
  have h := (s.field .full q).value_jet hi x hz 0
  rw [Nat.zero_add,(s.field .full q).value_deriv hi x 1 hz] at h
  simpa only [iteratedDeriv_zero,CompositionCauchy.Field.term,iteratedDeriv_one,
    CompositionCauchy.Field.value,s.slope_hat _ _ hz] using h

theorem zero_bound : CompositionHigh.bound 0 ≤ 2 := by
  norm_num [CompositionHigh.bound,Nat.factorial]

theorem jet_bound {A B G b a d : ℝ≥0∞} (h : G ≤ A + B + B*d)
    (hA : A ≤ 2*b) (hB : B ≤ a*b) (hd : d ≤ 1/32) : G ≤ (2+a+a)*b := by
  have hd' : d ≤ 1 := hd.trans (by norm_num)
  rw [add_mul,add_mul]
  exact h.trans (add_le_add (add_le_add hA hB) ((mul_le_of_le_one_right' hd').trans hB))

set_option maxHeartbeats 850000 in
/-- The value and slope are synthesized on a common graph. Only the
value estimate removes the horizontal average. The slope estimate
keeps its full input and output, as required for the product with a
graph difference in the source term of Proposition 5.13. -/
theorem uniform_jets (q : I → CellSource) (hγ : γ ≤ 1/16)
    (hq : ∀ i, ∀ᵐ p ∂volume.restrict cell,
      |q i p| ≤ exp (-(c₁*L)) ∧ (q i p ≠ 0 → |p.2| ≤ 2*γ*(f/N)))
    (hi : Integrable (s.weight q) (first N s.count))
    (hb : (∫ k, s.weight q k ∂first N s.count) ≤ B)
    {r : I → ℝ} (hr : ∀ i, r i ∈ Icc 0 (f/16)) (he : ε ≤ 1/10)
    {Z : I → ℝ → Jet (profile ε) 1}
    (hZ : ∀ i, Integrable (Z i) (first N s.count)) (hs : s.cost r Z ≤ 1/32) :
    ∃ G H : I → ℝ → Jet (profile ε) 1,
      (∀ i, Integrable (G i) (first N s.count) ∧ Integrable (H i) (first N s.count)) ∧
      (∀ i, ∃ U, s.Result (rescale s.delta_pos (q i)) he (r i) (entry (Z i) 0) U ∧
        entry (G i) 0 =ᵐ[first N s.count] U) ∧
      (∀ i x y, spatial (first N s.count) (H i) 0 x y =
        deriv ((s.field .full (rescale s.delta_pos (q i))).value (first N s.count) x)
          ((y:ℂ)+spatial (first N s.count) (Z i) 0 x y)) ∧
      s.cost r (fun i => ({0}:Set ℝ)ᶜ.indicator (G i)) ≤ 6 * ENNReal.ofReal B ∧
      s.cost r H ≤ 24 * ENNReal.ofReal B := by
  let m := first N s.count
  let p := fun i => rescale s.delta_pos (q i)
  let P := fun i => s.field .slope (p i)
  let z := fun i => entry (Z i) 0
  let Y := fun i => entry (Z i) 1
  have hz (i) : Integrable (z i) m := (VerticalJet.component (profile ε) 1 0).integrable_comp (hZ i)
  have hy (i) : Integrable (Y i) m := (VerticalJet.component (profile ε) 1 1).integrable_comp (hZ i)
  have hs₀ : s.cost r z ≤ 1/32 := (s.cost_entry (r:=r) (F:=Z) 0).trans hs
  have hs₁ : s.cost r Y ≤ 1/32 := (s.cost_entry (r:=r) (F:=Z) 1).trans hs
  have hm (i) : s.mass (p i) (r i) < ⊤ :=
    (s.mass_le q hγ hq hi hb (hr i).2 i).trans_lt ENNReal.ofReal_lt_top
  have hz' (i) : size m (r i) (z i) ≤ 1/32 := by
    refine (s.radius_size (hz i).1 (s.radius_le r z i)).trans ?_
    rw [zero_radius]
    exact hs₀
  have hinside (i) (x : ℝ) (y : profile ε) :
      (y:ℂ)+synth m (z i) x y ∈ interior discs := by
    apply ball_inside (disc_inclusion he y.property)
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left]
    exact CompositionSeries.small_graph (hr i).1 (hz' i) x y
  obtain ⟨U,hu,bu⟩ := s.uniform (Z:=z) q hγ hq hi hb hr he (fun i => (hz i).1) hs₀
  obtain ⟨V,hV,hv,bv⟩ := s.slope_uniform (Z:=z) q hγ hq hi hb hr he hz hs₀ 0
  obtain ⟨W,hW,hw,bw⟩ := s.slope_uniform (Z:=z) q hγ hq hi hb hr he hz hs₀ 1
  simp only [iteratedDeriv_zero] at hv
  have hv' (i) (x : ℝ) (y : profile ε) :
      synth m (V i) x y = (P i).value m x ((y:ℂ)+synth m (z i) x y) := hv i x y
  have hd (i) (x : ℝ) (y : profile ε) :=
    s.slope_deriv (p i) (hr i).1 (hm i) x (hinside i x y)
  obtain ⟨G,hG,hg,bg⟩ := s.jet_family (r:=r) (U:=U) (V:=V) (Y:=Y) (fun i => (hr i).1) ({0} : Set ℝ)ᶜ
    (fun i => (hu i).integrable) hV hy
    (fun i x => CompositionHigh.chain_pair (Φ := (s.field .full (p i)).value m x)
      (Φ' := (P i).value m x) (CompositionHigh.pair_spatial (hZ i) 0 (by norm_num) x)
      ((hu i).synthesis x) (hv' i x) (hd i x))
  have hP (i) : Integrable (P i).ψ m :=
    CompositionHigh.integrable_ψ (P i) (hr i).1 ((s.slope_amplitude (p i) (r i)).trans_lt (hm i))
  obtain ⟨H,hH,hh,bh⟩ := s.jet_family (r:=r) (U:=V) (V:=W) (Y:=Y) (fun i => (hr i).1) univ hV hW hy
    (fun i x => CompositionHigh.chain_pair (Φ := (P i).value m x)
      (Φ' := iteratedDeriv 1 ((P i).value m x))
      (CompositionHigh.pair_spatial (hZ i) 0 (by norm_num) x)
      (hv' i x) (hw i x) (fun y => by
        have hh := (P i).value_jet (hP i) x (hinside i x y) 0
        rw [iteratedDeriv_zero,Nat.zero_add] at hh
        exact hh))
  simp only [indicator_univ] at bh
  have bv' := bv.trans (mul_le_mul_left zero_bound _)
  have bw' := bw.trans (mul_le_mul_left CompositionHigh.bound_one _)
  refine ⟨G,H,fun i => ⟨hG i,hH i⟩,fun i => ⟨U i,hu i,hg i⟩,?_,?_,?_⟩
  · intro i x y
    have heq : spatial m (H i) 0 x = synth m (V i) x := by
      apply integral_congr_ae
      filter_upwards [hh i] with k hk
      rw [hk]
    exact (congrArg (fun u : C(profile ε,ℂ) => u y) heq).trans
      ((hv' i x y).trans (hd i x y).deriv.symm)
  · simpa only [show (2+2+2:ℝ≥0∞) = 6 by norm_num] using jet_bound bg bu bv' hs₁
  · simpa only [show (2+11+11:ℝ≥0∞) = 24 by norm_num] using jet_bound bh bv' bw' hs₁

/-- The zeroth jet coordinate at real graph heights gives precisely
the 2π-cell convolution. -/
theorem physical_jet {θ : CellSource} (hg : γ ≤ 1/16)
    (hθ : ∀ᵐ p ∂volume.restrict cell, θ p ≠ 0 → |p.2| ≤ 2*γ*(f/N))
    (he : ε ≤ 1/10) (hρ : 0 ≤ ρ) (hs : size (first N s.count) ρ Z ≤ 1/32)
    {G : ℝ → Jet (profile ε) 1}
    (hG : ∃ U, s.Result (rescale s.delta_pos θ) he ρ Z U ∧ entry G 0 =ᵐ[first N s.count] U)
    (x : ℝ) (y : profile ε) {Y : ℝ}
    (hY : (Y:ℂ) = (y:ℂ) + synth (first N s.count) Z x y) :
    spatial (first N s.count) G 0 x y =
      (((((f/N)^2)⁻¹ * ∫ p in cell, ExteriorInversion.original α (f/N) (x/f) Y θ p : ℝ)):ℂ) := by
  obtain ⟨U,hu,heq⟩ := hG
  have h : spatial (first N s.count) G 0 x = synth (first N s.count) U x := by
    apply integral_congr_ae
    filter_upwards [heq] with k hk
    rw [hk]
  rw [h]
  exact s.physical hg hθ he hρ hs hu x y hY

end Uniform

end Scale

end Gsqg.ExteriorComposition

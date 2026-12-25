module

public import Gsqg.FirstNonlinearExterior
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

@[expose] public section

/-!
# Time and data dependence of the first-strip exterior source

At fixed scale we may pay for the full horizontal average of Ψ. The
graph composition can then be estimated before the output projection,
both for Ψ and for its vertical derivative. Norms of differences are
taken with the time supremum inside the lattice sum, as in Step 4 of
Proposition 5.13.
-/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ENNReal Gsqg.GraphFront Gsqg.CompositionCauchy
namespace Gsqg.FirstExteriorContinuous

open FirstNonlinearExterior
open Mixed (first firstGrid ae_atoms_iff)
open ExteriorComposition (Scale discs_region)
open ExteriorGaussian (region Source)
open ExteriorJets (discs)
open ExteriorImages (period)
open ExteriorZero (frequency)
open ExteriorRescaling (CellSource rescale)
abbrev CField := CompositionCauchy.Field
open FirstAnalyticMajorant (size)
open ModeLeibniz (profile)
open VerticalJet (Jet coord component)
open StarProduct (synth)
open Wiener (joint)

variable {I : Type*} {α f ε : ℝ} {N : ℕ} {r : I → ℝ} (s : Scale α f N)

section Kernels

/-- Select the potential or its first vertical derivative. -/
def field (v : Bool) (p : Source) :=
  s.field (if v then .slope else .full) p

theorem frequency_sub (p q : Source) (n : ℤ) {z : ℂ} (hz : z ∈ region) :
    let k := f * firstGrid N s.count n
    frequency α f N (p-q) k z = frequency α f N p k z - frequency α f N q k z := by
  intro k
  unfold frequency
  by_cases hk : k = 0
  · simp only [ite_eq_left hk]
    exact (ExteriorZero.coefficient_sub s.positive s.subcritical s.delta_pos s.mesh _ p q hz).symm
  · simp only [ite_eq_right hk, ExteriorImages.coefficient]
    rw [← mul_sub]
    have hn : n ≠ 0 := by rintro rfl; simp [k] at hk
    exact congrArg (fun w : ℂ => _ * w)
      (ExteriorImages.series_sub s.subcritical s.period
        (ExteriorImages.spacing s.lower s.count hn) p q hz).symm

theorem derivative_sub (p q : Source) (n : ℤ) {z : ℂ} (hz : z ∈ region) :
    let k := f * firstGrid N s.count n
    deriv (frequency α f N (p-q) k) z =
      deriv (frequency α f N p k) z - deriv (frequency α f N q k) z := by
  intro k
  have he : frequency α f N (p-q) k =ᶠ[𝓝 z] frequency α f N p k - frequency α f N q k := by
    filter_upwards [ExteriorGaussian.open_region.mem_nhds hz] with w hw
    exact frequency_sub s p q n hw
  exact he.deriv_eq.trans (deriv_sub
    ((s.analytic p n).differentiableAt (ExteriorGaussian.open_region.mem_nhds hz))
    ((s.analytic q n).differentiableAt (ExteriorGaussian.open_region.mem_nhds hz)))

theorem field_sub (v : Bool) (p q : Source) (n : ℤ) {z : ℂ} (hz : z ∈ discs) :
    let k := firstGrid N s.count n
    (field s v (p-q)).hat k z = (field s v p).hat k z - (field s v q).hat k z := by
  dsimp only [field]
  rw [s.hat_grid _ _ _ hz,s.hat_grid _ _ _ hz,s.hat_grid _ _ _ hz]
  cases v
  · exact frequency_sub s p q n (discs_region hz)
  · exact derivative_sub s p q n (discs_region hz)

theorem field_zero (v : Bool) (n : ℤ) {z : ℂ} (hz : z ∈ discs) :
    (field s v 0).hat (firstGrid N s.count n) z = 0 := by
  simpa only [sub_self] using field_sub s v 0 0 n hz

def factor (_s : Scale α f N) := (f/N)^(-α) / period f N

def meanCost (s : Scale α f N) := factor s * |ExteriorZero.size α (f/N)|

def price (s : Scale α f N) :=
  meanCost s + ExteriorLattice.cost (min f 1) * ExteriorZero.const α *
    (f/N)^(-α) * (N:ℝ)^3 / period f N

theorem meanCost_nonneg : 0 ≤ meanCost s := by
  have hp : 0 < period f N := by linarith [s.period]
  have := s.delta_pos
  unfold meanCost factor
  positivity

theorem price_nonneg : 0 ≤ price s := by
  have hp : 0 < period f N := by linarith [s.period]
  have := s.delta_pos
  have hc := ExteriorLattice.cost_nonneg (lt_min s.lower one_pos)
  have hk := ExteriorZero.const_nonneg α
  exact add_nonneg (meanCost_nonneg s) (by positivity)

theorem mean_bound (p : Source) {z : ℂ} (hz : z ∈ discs) :
    ‖(field s false p).hat 0 z‖ ≤ meanCost s * ‖p‖ := by
  have h := s.hat_grid .full p 0 hz
  have hp : 0 < period f N := by linarith [s.period]
  have := s.delta_pos
  simp only [Mixed.firstGrid_apply,Int.cast_zero,zero_div,mul_zero,ExteriorComposition.part,
    frequency,ite_true] at h
  change ‖(s.field .full p).hat 0 z‖ ≤ _
  rw [h,ExteriorZero.coefficient,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (ExteriorZero.convolve_bound
    (fun _ hv => ExteriorZero.kernel_bound s.subcritical s.delta_pos s.mesh hv) p
      (discs_region hz)) (by positivity : 0 ≤ (f/N)^(-α) / period f N)).trans_eq ?_
  unfold meanCost factor
  ring

def fieldMass (P : I → CField) (N : ℕ) (r : I → ℝ) :=
  size N r (fun i k => ENNReal.ofReal ((P i).ψ k))

theorem joint_le (k ρ : ℝ) (hρ : ρ ≤ f/16) :
    joint 1 ρ 1 k ≤ ENNReal.ofReal (ExteriorLattice.weight f k) := by
  rw [radius_eq,ExteriorComposition.Scale.radius,Wiener.analytic,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul (le_self_pow₀ (le_add_of_nonneg_right (abs_nonneg _)) (by norm_num))
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hρ (abs_nonneg _)))
      (exp_pos _).le (sq_nonneg _))

/-- A uniform bound for both modes, with no support or parity assumption
on the L¹ density. The kernels already restrict to the separated slab. -/
theorem field_bound [Nonempty I] (v : Bool) (p : I → Source)
    {M : ℝ} (hm : 0 ≤ M) (hb : ∀ i, ‖p i‖ ≤ M) (hr : ∀ i, r i ≤ f/16) :
    fieldMass (fun i => field s v (p i)) N r ≤ ENNReal.ofReal (price s * M) := by
  let a : I × discs → Source := fun j => p j.1
  let y : I × discs → ℂ := ExteriorRescaling.heights
  let F := ExteriorZero.valueMode α f N a y - ExteriorZero.valueMode α f N 0 y
  let G := ExteriorZero.verticalMode α f N a y - ExteriorZero.verticalMode α f N 0 y
  let b := ExteriorLattice.weighted f F G
  have h := ExteriorZero.difference_modes s.positive s.subcritical s.lower s.count
    s.period s.mesh (q:=a) (r:=0) ExteriorRescaling.heights_mem hm
    (fun j => by simpa only [Pi.zero_apply,sub_zero] using hb j.1)
  have hc := lt_min s.lower one_pos
  obtain ⟨hi,hi'⟩ := h.integral s.count s.positive s.subcritical hc (min_le_right _ _)
    (min_le_left _ _)
  have hpos : ∀ᵐ k ∂first N s.count, 0 ≤ b k :=
    ae_of_all _ fun _ => ExteriorLattice.weighted_nonneg ..
  have hψ (n : ℤ) (i : I) :
      let k := firstGrid N s.count n
      (field s v (p i)).ψ k ≤ (if k = 0 then meanCost s * M else 0) + ExteriorLattice.psi f F G k := by
    intro k
    have bnd := h.bounded s.count n
    rw [CompositionCauchy.Field.ψ_eq]
    apply ciSup_le
    intro z
    have hz := z.property
    cases v
    · by_cases hk : k = 0
      · rw [ite_eq_left hk]
        refine le_add_of_le_of_nonneg ?_ (ExteriorLattice.psi_nonneg ..)
        rw [hk]
        exact (mean_bound s (p i) hz).trans
          (mul_le_mul_of_nonneg_left (hb i) (meanCost_nonneg s))
      rw [ite_eq_right hk,zero_add,ExteriorLattice.psi,ite_eq_right hk]
      refine le_trans ?_ (le_add_of_nonneg_left (Real.iSup_nonneg (fun _ => norm_nonneg _)))
      refine le_trans ?_ (le_ciSup (bnd.2 hk) (i,z))
      rw [← sub_zero ((field s false (p i)).hat k z),← field_zero s false n hz]
      unfold field k
      rw [s.hat_grid _ _ _ hz,s.hat_grid _ _ _ hz]
      exact le_rfl
    · refine le_trans ?_ (le_add_of_nonneg_left (by
        split
        · exact mul_nonneg (meanCost_nonneg s) hm
        · exact le_rfl))
      rw [ExteriorLattice.psi]
      refine le_trans ?_ (le_add_of_nonneg_right (by
        split
        · exact le_rfl
        · exact Real.iSup_nonneg fun _ => norm_nonneg _))
      refine le_trans ?_ (le_ciSup bnd.1 (i,z))
      rw [← sub_zero ((field s true (p i)).hat k z),← field_zero s true n hz]
      unfold field k
      rw [s.hat_grid _ _ _ hz,s.hat_grid _ _ _ hz]
      exact le_rfl
  let c : ℝ → ℝ := ({0} : Set ℝ).indicator (fun _ => meanCost s * M)
  have hn (k : ℝ) : 0 ≤ c k := indicator_nonneg (fun _ _ => mul_nonneg (meanCost_nonneg s) hm) _
  have hci : Integrable c (first N s.count) :=
    (integrableOn_const (by rw [Mixed.first_zero]; norm_num)).integrable_indicator
      (measurableSet_singleton _)
  have hint : (∫ k, c k + b k ∂first N s.count) ≤ price s * M := by
    rw [integral_add hci hi,show (∫ k, c k ∂first N s.count) = meanCost s * M by
      unfold c; rw [integral_indicator_const _ (measurableSet_singleton _),Measure.real,Mixed.first_zero]; simp]
    refine (add_le_add (le_refl _) hi').trans_eq ?_
    unfold price
    ring
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hint)
  have hab : Integrable (fun k => c k + b k) (first N s.count) := hci.add hi
  rw [ofReal_integral_eq_lintegral_ofReal hab (hpos.mono fun k hk => add_nonneg (hn k) hk)]
  simp only [fieldMass,size,FirstAnalyticMajorant.peak,first,Mixed.atoms,lintegral_sum_measure,
    lintegral_dirac,Mixed.firstGrid_apply]
  refine tsum_le_tsum fun n => iSup_le fun i => ?_
  let k := firstGrid N s.count n
  refine (mul_le_mul_left (joint_le k (r i) (hr i)) _).trans ?_
  have hw : 0 ≤ ExteriorLattice.weight f k := by unfold ExteriorLattice.weight; positivity
  rw [← ENNReal.ofReal_mul hw]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left (hψ n i) hw).trans_eq ?_
  change ExteriorLattice.weight f k * _ = c k + b k
  rw [mul_add]
  congr 1
  change ExteriorLattice.weight f k * (if k = 0 then meanCost s * M else 0) = c k
  by_cases hk : k = 0
  · rw [ite_eq_left hk,hk]
    simp [c,ExteriorLattice.weight]
  · rw [ite_eq_right hk,mul_zero,show c k = 0 by exact indicator_of_notMem hk _]

end Kernels

section Analytic

variable {P : I → CField} {hN : 0 < N}

/-- Taylor coefficients valued in the actual C¹ graph space. -/
def term (P : I → CField) (he : ε ≤ 1/10) (n : ℕ) : FirstNonlinearExterior.Path I (profile ε) :=
  fun i => CompositionFirst.coeff (P i) he n

theorem term_mass (P : I → CField) (hN : 0 < N) (he : ε ≤ 1/10) (n : ℕ) :
    mass N r (term P he n) ≤ ENNReal.ofReal (8 * (40/3:ℝ)^n) * fieldMass P N r := by
  unfold fieldMass
  rw [← FirstAnalyticMajorant.size_mul]
  apply size_mono hN
  intro i
  filter_upwards with k
  have h := ENNReal.ofReal_le_ofReal (CompositionFirst.norm_coeff (P i) he n k)
  rw [ofReal_norm, ENNReal.ofReal_mul (by positivity)] at h
  exact h

theorem term_valid (hN : 0 < N) (he : ε ≤ 1/10) (hr : ∀ i, 0 ≤ r i)
    (hb : fieldMass P N r < ⊤) (n : ℕ) : valid hN (term P he n) := by
  intro i
  refine ⟨(CompositionFirst.measurable_coeff (P i) he n).aestronglyMeasurable,
    hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  exact ((size_ge hN hr _ i).trans (term_mass P hN he n)).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb)

theorem psi_integrable (hN : 0 < N) (hr : ∀ i, 0 ≤ r i)
    (hb : fieldMass P N r < ⊤) (i : I) : Integrable (P i).ψ (first N hN) := by
  refine ⟨(P i).ψ_measurable.aestronglyMeasurable,hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  refine (size_ge hN hr (fun t => (P t).ψ) i).trans_lt ?_
  simpa only [mass,fieldMass,← ofReal_norm,Real.norm_of_nonneg ((P _).ψ_nonneg _)] using hb

theorem small_value (s : Scale α f N) (hr : ∀ i, 0 ≤ r i)
    (Z : Ball (profile ε) s.count r) (i : I) (x : ℝ) (y : profile ε) :
    ‖value s.count Z.val i x y‖ < 3/20 := by
  have hz : Integrable (CompositionHigh.entry (Z.val i) 0) (first N s.count) :=
    (component (profile ε) 1 0).integrable_comp (Z.property.1 i)
  rw [value_entry Z.property.1]
  refine CompositionSeries.small_graph (hr i) ?_ x y
  refine (s.radius_size hz.1 (s.radius_le r (fun j => CompositionHigh.entry (Z.val j) 0) i)).trans ?_
  rw [ExteriorComposition.Scale.zero_radius]
  exact (s.cost_entry (r:=r) (F:=Z.val) 0).trans
    ((mass_cost s r Z.val).symm.le.trans Z.property.2)

def eval (hN : 0 < N) (P : I → CField) {E : Set ℝ} [CompactSpace E] (Z : FirstNonlinearExterior.Path I E)
    (i : I) (x : ℝ) (y : E) :=
  (P i).value (first N hN) x ((y:ℂ) + value hN Z i x y)

theorem eval_sum (he : ε ≤ 1/10) (hr : ∀ i, 0 ≤ r i)
    (hb : fieldMass P N r < ⊤) (Z : Ball (profile ε) s.count r)
    (i : I) (x : ℝ) (y : profile ε) :
    HasSum (fun n => value s.count (term P he n) i x y * value s.count Z.val i x y ^ n)
      (eval s.count P Z.val i x y) := by
  have hi := psi_integrable s.count hr hb i
  have hterm (n) : value s.count (term P he n) i x y =
      ∫ k, Complex.exp (↑(k*x) * Complex.I) * (P i).coeff he n k y ∂first N s.count := by
    rw [value_entry (term_valid s.count he hr hb n)]
    exact CompositionSeries.synth_eval ((P i).coeff_integrable hi he n) x y
  simp_rw [hterm]
  exact (P i).taylor hi he x y (small_value s hr Z i x y)

theorem geometric (B d : ℝ≥0∞) :
    (∑' n : ℕ, ENNReal.ofReal (8 * (40/3:ℝ)^(n+1)) * B * (1/16)^n * d) =
      640 * B * d := by
  let a (n : ℕ) := (320/3:ℝ) * (5/6:ℝ)^n
  have hs : HasSum a 640 := by
    convert! (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 5/6) (by norm_num)).mul_left
      (320/3:ℝ) using 1
    norm_num
  have h (n : ℕ) : ENNReal.ofReal (8 * (40/3:ℝ)^(n+1)) * (1/16)^n =
      ENNReal.ofReal (a n) := by
    rw [show a n = (8 * (40/3:ℝ)^(n+1)) * (1/16)^n by
      unfold a; rw [pow_succ,show (5/6:ℝ) = (40/3)*(1/16) by norm_num, mul_pow]; ring,
      ENNReal.ofReal_mul (by positivity : 0 ≤ 8 * (40/3:ℝ)^(n+1)),
      ENNReal.ofReal_pow (by positivity : (0:ℝ) ≤ 1/16),
      ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  calc
    _ = ∑' n : ℕ, ENNReal.ofReal (a n) * B * d := by
      refine tsum_congr fun n => ?_
      rw [← h]; ac_rfl
    _ = _ := by
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right,
        ← ENNReal.ofReal_tsum_of_nonneg (fun n => by unfold a; positivity) hs.summable,hs.tsum_eq]
      norm_num

set_option maxHeartbeats 700000 in
theorem change_graph (he : ε ≤ 1/10) (hr : ∀ i, 0 ≤ r i)
    (hb : fieldMass P N r < ⊤) (Z W : Ball (profile ε) s.count r) :
    ∃ D : FirstNonlinearExterior.Path I (profile ε), valid s.count D ∧
      (∀ i x y, value s.count D i x y = eval s.count P Z.val i x y - eval s.count P W.val i x y) ∧
      mass N r D ≤ 640 * fieldMass P N r * mass N r (Z.val-W.val) := by
  have hf := term_valid s.count he hr hb
  choose B D _hB hD _hb hd _b d using fun n =>
    powers s.count hr (hf (n+1)) Z.property.1 W.property.1 Z.property.2 W.property.2 n
  have bound : (∑' n, mass N r (D n)) ≤ 640 * fieldMass P N r * mass N r (Z.val-W.val) := by
    rw [← geometric]
    exact tsum_le_tsum fun n =>
      (d n).trans (mul_le_mul_left (mul_le_mul_left (term_mass P s.count he _) _) _)
  have finite : 640 * fieldMass P N r * mass N r (Z.val-W.val) < ⊤ := by
    have hd' := (mass_sub s.count r Z.val W.val).trans (add_le_add Z.property.2 W.property.2)
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) hb) (hd'.trans_lt (by finiteness))
  obtain ⟨U,hU,hu,bu⟩ := value_sum s.count hr D hD (bound.trans_lt finite)
  refine ⟨U,hU,?_,bu.trans bound⟩
  intro i x y
  refine ((ContinuousMap.evalCLM ℂ y).hasSum (hu i x)).unique ?_
  have h := (hasSum_nat_add_iff' 1).mpr
    ((eval_sum s he hr hb Z i x y).sub (eval_sum s he hr hb W i x y))
  change HasSum (fun n => value s.count (D n) i x y) _
  simpa only [hd, mul_apply,sub_apply,pow_apply,
    mul_sub,Finset.sum_range_one,pow_zero,mul_one,sub_self,sub_zero] using h

theorem compose (he : ε ≤ 1/10) (hr : ∀ i, 0 ≤ r i)
    (hb : fieldMass P N r < ⊤) (Z : Ball (profile ε) s.count r) :
    ∃ U : FirstNonlinearExterior.Path I (profile ε), valid s.count U ∧
      (∀ i x y, value s.count U i x y = eval s.count P Z.val i x y) ∧
      mass N r U ≤ 28 * fieldMass P N r := by
  let O := origin (profile ε) s.count r
  obtain ⟨D,hD,hd,bd⟩ := change_graph s he hr hb Z O
  have ht := term_valid s.count he hr hb 0
  refine ⟨D + term P he 0, fun i => (hD i).add (ht i),?_,?_⟩
  · intro i x y
    have hz : value s.count O.val i x = 0 := by simp [O,origin,value,synth]
    have heq : value s.count (term P he 0) i x y = eval s.count P O.val i x y := by
      have h := eval_sum s he hr hb O i x y
      have hu : HasSum (fun n => value s.count (term P he n) i x y *
          value s.count O.val i x y ^ n) (value s.count (term P he 0) i x y) := by
        rw [hz]
        simpa only [pow_zero,mul_one] using hasSum_single (0:ℕ)
          (f:=fun n : ℕ => value s.count (term P he n) i x y * (0:C(profile ε,ℂ)) y ^ n)
          (fun n hn => by simp [hn])
      exact hu.unique h
    rw [value_add hD ht,add_apply,hd,heq,sub_add_cancel]
  refine (mass_add s.count r _ _).trans ((add_le_add bd (term_mass P s.count he 0)).trans ?_)
  rw [show Z.val - O.val = Z.val by exact sub_zero _,pow_zero,mul_one]
  refine (add_le_add (mul_le_mul_right Z.property.2 _) le_rfl).trans_eq ?_
  rw [mul_right_comm _ _ (1/32),← add_mul]
  congr 1
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_div]

end Analytic

section Stability

abbrev Family (I : Type*) (E : Set ℝ) [CompactSpace E] := FirstNonlinearExterior.Path I E
variable {E : Set ℝ} [CompactSpace E]

theorem psi (v : Bool) (p : Source) :
    Integrable (field s v p).ψ (first N s.count) := by
  have h := field_bound s v (fun _ : Unit => p) (norm_nonneg p)
    (fun _ => le_rfl) (r:=fun _ => 0) (fun _ => by linarith [s.lower])
  exact psi_integrable s.count (fun _ => le_rfl) (h.trans_lt ENNReal.ofReal_lt_top) ()

theorem read_slope (p : Source) (x : ℝ) {z : ℂ} (hz : z ∈ interior discs) :
    deriv ((s.field .full p).value (first N s.count) x) z =
      (field s true p).value (first N s.count) x z := by
  have hi : Integrable (s.field .full p).ψ (first N s.count) := psi s false p
  have h := (s.field .full p).value_deriv hi x 1 hz
  simpa only [iteratedDeriv_one,CompositionCauchy.Field.term,CompositionCauchy.Field.value,
    field,ite_true,s.slope_hat _ _ hz] using h

theorem source_sub (v : Bool) (p q : Source) (x : ℝ) {z : ℂ} (hz : z ∈ discs) :
    (field s v (p-q)).value (first N s.count) x z =
      (field s v p).value (first N s.count) x z -
      (field s v q).value (first N s.count) x z := by
  rw [CompositionCauchy.Field.value,CompositionCauchy.Field.value,CompositionCauchy.Field.value,
    ← integral_sub ((field s v p).value_integrable (psi s v p) x hz)
      ((field s v q).value_integrable (psi s v q) x hz)]
  apply integral_congr_ae
  refine ae_atoms_iff.mpr fun n => ?_
  dsimp only
  rw [field_sub s v p q n hz,mul_sub]

theorem graph_inside (he : ε ≤ 1/10) (hr : ∀ i, 0 ≤ r i)
    (Z : Ball (profile ε) s.count r) (i : I) (x : ℝ) (y : profile ε) :
    (y:ℂ)+value s.count Z.val i x y ∈ interior discs := by
  apply CompositionCauchy.ball_inside (CompositionCauchy.disc_inclusion he y.property)
  rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left]
  exact small_value s hr Z i x y

def Reads (v : Bool) (p : I → Source) (Z U : Family I E) : Prop :=
  valid s.count U ∧ ∀ i x y, value s.count U i x y =
    eval s.count (fun t => field s v (p t)) Z i x y

/-- A simultaneous estimate for source variation and graph variation.
The second term vanishes identically at fixed graph. -/
theorem stability [Nonempty I] (hE : E = profile ε) (he : ε ≤ 1/10) (hpos : 0 < ε)
    {v : Bool} {p q : I → Source} {Z W : Ball E s.count r} {U V : Family I E}
    (hr : ∀ i, r i ∈ Icc 0 (f/16))
    (hU : Reads s v p Z.val U) (hV : Reads s v q W.val V)
    {B M : ℝ} (hb : 0 ≤ B) (hm : 0 ≤ M)
    (hd : ∀ i, ‖p i - q i‖ ≤ B) (hq : ∀ i, ‖q i‖ ≤ M) :
    mass N r (U-V) ≤ 28 * ENNReal.ofReal (price s * B) +
      640 * ENNReal.ofReal (price s * M) * mass N r (Z.val-W.val) := by
  subst E
  have hr' i := (hr i).1
  have hd' := field_bound s v (fun i => p i - q i) hb hd (fun i => (hr i).2)
  have hq' := field_bound s v q hm hq (fun i => (hr i).2)
  obtain ⟨D,hD,hd₀,bd⟩ := compose s he hr' (hd'.trans_lt ENNReal.ofReal_lt_top) Z
  obtain ⟨A,hA,ha₀,ba⟩ := change_graph s he hr' (hq'.trans_lt ENNReal.ofReal_lt_top) Z W
  have heq (i : I) : (U-V) i =ᵐ[first N s.count] (D+A) i := by
    apply GraphFrequency.first_injective ((hU.1 i).sub (hV.1 i)) ((hD i).add (hA i))
    funext x
    apply VerticalJet.coord_zero_injective _ _ (CompositionHigh.pieces he) (ModeLeibniz.unique hpos)
    change value s.count (U-V) i x = value s.count (D+A) i x
    rw [value_sub hU.1 hV.1,value_add hD hA]
    ext y
    rw [sub_apply,add_apply,hU.2,hV.2,hd₀,ha₀]
    unfold eval
    rw [source_sub s v (p i) (q i) x (interior_subset (graph_inside s he hr' Z i x y)),
      sub_add_sub_cancel]
  refine le_trans ?_ ((mass_add s.count r D A).trans
    (add_le_add (bd.trans (mul_le_mul_right hd' _))
      (ba.trans (mul_le_mul_left (mul_le_mul_right hq' _) _))))
  apply size_mono s.count
  intro i
  filter_upwards [heq i] with k hk
  exact le_of_eq (congrArg (fun a : J (profile ε) => ‖a‖ₑ) hk)


def cost (s : Scale α f N) := 28 * price s * ((f/N)^2)⁻¹

theorem cost_nonneg : 0 ≤ cost s := by
  have := price_nonneg s
  unfold cost
  positivity

theorem pair (hE : E = profile ε) (he : ε ≤ 1/10) (hr : ∀ i, 0 ≤ r i)
    {q : I → CellSource} {A : ℝ≥0∞} {G H : Ball E s.count r → Family I E}
    (ho : Operator s E q r G H A) (Z : Ball E s.count r) :
    Reads s false (fun i => rescale s.delta_pos (q i)) Z.val (G Z) ∧
      Reads s true (fun i => rescale s.delta_pos (q i)) Z.val (H Z) := by
  subst E
  refine ⟨⟨(ho.integrable Z).1,ho.stream Z⟩,⟨(ho.integrable Z).2,?_⟩⟩
  intro i x y
  rw [ho.slope]
  exact read_slope s _ _ (graph_inside s he hr Z i x y)

theorem source_only [Nonempty I] [TopologicalSpace I] [CompactSpace I]
    (hE : E = profile ε) (he : ε ≤ 1/10) (hpos : 0 < ε)
    {v : Bool} (q q' : C(I,CellSource)) {Z : Ball E s.count r} {U V : Family I E}
    (hr : ∀ i, r i ∈ Icc 0 (f/16))
    (hU : Reads s v (fun i => rescale s.delta_pos (q i)) Z.val U)
    (hV : Reads s v (fun i => rescale s.delta_pos (q' i)) Z.val V) :
    mass N r (U-V) ≤ ENNReal.ofReal (cost s * dist q q') := by
  let p : C(I,Source) := ⟨_, (ExteriorRescaling.rescale_continuous s.delta_pos).comp q'.continuous⟩
  let K := ((f/N)^2)⁻¹
  have hk : 0 ≤ K := by unfold K; positivity
  have hd (i) : ‖rescale s.delta_pos (q i) - rescale s.delta_pos (q' i)‖ ≤ K * dist q q' := by
    rw [← dist_eq_norm, ExteriorRescaling.rescale_dist]
    exact mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist _) hk
  have h := stability s hE he hpos hr hU hV
    (mul_nonneg hk dist_nonneg) (norm_nonneg p) hd (fun i => p.norm_coe_le_norm i)
  have hz : mass N r (Z.val-Z.val) = 0 := by simp [mass,size,FirstAnalyticMajorant.peak,← ofReal_norm]
  rw [hz,mul_zero,add_zero] at h
  refine h.trans_eq ?_
  rw [show (28:ℝ≥0∞) = ENNReal.ofReal 28 by norm_num,← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  unfold cost K
  ring

/-- Fixed-graph Lipschitz bounds for the jets of both actual fields,
before deleting any output atom. The right side uses exactly the
uniform in time cell L¹ distance. -/
theorem data [Nonempty I] [TopologicalSpace I] [CompactSpace I]
    (F : Weighted.Front) (he : F.ε ≤ 1/10)
    (q q' : C(I,CellSource)) (hr : ∀ i, r i ∈ Icc 0 (f/16))
    {G H G' H' : Ball (Weighted.both F) s.count r → Family I (Weighted.both F)}
    {A A' : ℝ≥0∞}
    (ho : Operator s (Weighted.both F) q r G H A)
    (ho' : Operator s (Weighted.both F) q' r G' H' A')
    (Z : Ball (Weighted.both F) s.count r) :
    mass N r (G Z - G' Z) ≤ ENNReal.ofReal (cost s * dist q q') ∧
      mass N r (H Z - H' Z) ≤ ENNReal.ofReal (cost s * dist q q') := by
  obtain ⟨hg,hh⟩ := pair s (KernelProfile.both_eq F) he (fun i => (hr i).1) ho Z
  obtain ⟨hg',hh'⟩ := pair s (KernelProfile.both_eq F) he (fun i => (hr i).1) ho' Z
  exact ⟨source_only s (KernelProfile.both_eq F) he F.small.1 q q' hr hg hg',
    source_only s (KernelProfile.both_eq F) he F.small.1 q q' hr hh hh'⟩

end Stability


section Time

variable {E : Set ℝ} [CompactSpace E] {hN : 0 < N}

def sample (X : Family I E) (i : I) : Family Unit E := fun _ => X i

theorem sample_mass (hN : 0 < N) (X : ℝ → J E) :
    mass N (fun _ : Unit => 0) (fun _ => X) =
      ∫⁻ k, joint 1 0 1 k * ‖X k‖ₑ ∂first N hN := by
  rw [mass_eq hN]
  simp only [iSup_const]

theorem at_zero (hr : ∀ i, 0 ≤ r i) (X : Family I E) (i : I) (k : ℝ) :
    joint 1 0 1 k * ‖X i k‖ₑ ≤ ⨆ t, joint 1 (r t) 1 k * ‖X t k‖ₑ := by
  refine le_trans ?_ (le_iSup (fun t => joint 1 (r t) 1 k * ‖X t k‖ₑ) i)
  apply mul_le_mul_left
  unfold joint
  apply mul_le_mul_left
  rw [Wiener.analytic,zero_mul,exp_zero,ENNReal.ofReal_one]
  exact Wiener.analytic_ge_one (hr i) k

def slice (hr : ∀ i, 0 ≤ r i) (Z : Ball E hN r) (i : I) : Ball E hN (fun _ : Unit => 0) :=
  ⟨sample Z.val i, fun _ => Z.property.1 i, by
    refine le_trans ?_ Z.property.2
    refine (sample_mass hN (Z.val i)).le.trans ?_
    rw [mass_eq hN]
    exact lintegral_mono (at_zero hr Z.val i)⟩

theorem mode_bound (hN : 0 < N) (X : Family Unit E) (n : ℤ) :
    ‖X () (firstGrid N hN n)‖ₑ ≤ mass N (fun _ : Unit => 0) X := by
  let k := firstGrid N hN n
  refine le_trans (le_mul_of_one_le_left zero_le (AnalyticGraph.one_le_joint 1 le_rfl 1 k)) ?_
  exact le_trans (le_iSup (fun t => joint 1 0 1 k * ‖X t k‖ₑ) ())
    (le_tsum (fun j => FirstAnalyticMajorant.peak (fun _ : Unit => 0)
      (fun i k => ‖X i k‖ₑ) (firstGrid N hN j)) n)

theorem sample_limit [TopologicalSpace I] [FirstCountableTopology I]
    (hr : ∀ i, 0 ≤ r i) (Z : Ball E s.count r)
    (hc : ∀ n, Continuous (fun i => Z.val i (firstGrid N s.count n))) (i : I) :
    Tendsto (fun j => mass N (fun _ : Unit => 0) ((slice hr Z j).val - (slice hr Z i).val))
      (𝓝 i) (𝓝 0) := by
  let g := fun k => ⨆ t, joint 1 (r t) 1 k * ‖Z.val t k‖ₑ
  let d := fun j k => joint 1 0 1 k * ‖Z.val j k - Z.val i k‖ₑ
  let m := first N s.count
  have hb : (∫⁻ k, g k ∂m) < ⊤ := by
    rw [show (∫⁻ k, g k ∂m) = mass N r Z.val from (mass_eq s.count r Z.val).symm]
    exact Z.property.2.trans_lt (by finiteness)
  have hfin : (∫⁻ k, g k + g k ∂m) ≠ ∞ := by
    rw [lintegral_add_left' (s.measurable_lattice g)]
    exact ENNReal.add_ne_top.mpr ⟨hb.ne,hb.ne⟩
  have hdom (j : I) (k : ℝ) : d j k ≤ g k + g k := by
    refine le_trans (mul_le_mul_right eNorm_sub_le (joint 1 0 1 k)) ?_
    rw [mul_add]
    exact add_le_add (at_zero hr Z.val j k) (at_zero hr Z.val i k)
  have hlim : ∀ᵐ k ∂m, Tendsto (fun j => d j k) (𝓝 i) (𝓝 0) := by
    refine ae_atoms_iff.mpr fun n => ?_
    have h := tendsto_iff_eNorm_sub_tendsto_zero.mp ((hc n).tendsto i)
    simpa only [d,mul_zero] using ENNReal.Tendsto.const_mul (a:=joint 1 0 1 (firstGrid N s.count n))
      h (Or.inr (by unfold joint Wiener.analytic Wiener.horizontal; finiteness))
  have h := tendsto_lintegral_filter_of_dominated_convergence'
    (l:=𝓝 i) (μ:=m) (F:=d) (f:=fun _ => 0) (fun k => g k + g k)
    (Eventually.of_forall fun j => s.measurable_lattice (d j))
    (Eventually.of_forall fun j => ae_of_all _ (hdom j)) hfin hlim
  rw [lintegral_zero] at h
  exact h.congr (fun j => (sample_mass s.count (Z.val j - Z.val i)).symm)

theorem time_read [TopologicalSpace I] [FirstCountableTopology I]
    (hE : E = profile ε) (he : ε ≤ 1/10) (hpos : 0 < ε)
    {v : Bool} {p : I → Source} (hp : Continuous p)
    (hr : ∀ i, 0 ≤ r i) {Z : Ball E s.count r} {U : Family I E}
    (hu : Reads s v p Z.val U)
    (hc : ∀ n, Continuous (fun i => Z.val i (firstGrid N s.count n))) (n : ℤ) :
    Continuous (fun i => U i (firstGrid N s.count n)) := by
  apply continuous_iff_continuousAt.mpr
  intro i
  apply tendsto_iff_eNorm_sub_tendsto_zero.mpr
  let d := fun j => mass N (fun _ : Unit => 0) ((slice hr Z j).val - (slice hr Z i).val)
  have hr₀ : ∀ _ : Unit, (0:ℝ) ∈ Icc 0 (f/16) := fun _ => ⟨le_rfl,by linarith [s.lower]⟩
  have hs (j : I) : Reads s v (fun _ : Unit => p j) (slice hr Z j).val (sample U j) :=
    ⟨fun _ => hu.1 j,fun _ => hu.2 j⟩
  have hb (j : I) : ‖U j (firstGrid N s.count n) - U i (firstGrid N s.count n)‖ₑ ≤
      28 * ENNReal.ofReal (price s * ‖p j-p i‖) +
      640 * ENNReal.ofReal (price s * ‖p i‖) * d j :=
    (mode_bound s.count (sample U j - sample U i) n).trans
      (stability s hE he hpos (Z:=slice hr Z j) (W:=slice hr Z i)
        (r:=fun _ : Unit => 0) hr₀ (hs j) (hs i) (norm_nonneg _) (norm_nonneg _)
        (fun _ => le_rfl) (fun _ => le_rfl))
  have h₁ := ENNReal.Tendsto.const_mul (a:=28)
    (ENNReal.tendsto_ofReal (((hp.tendsto i).sub (tendsto_const_nhds (x:=p i))).norm.const_mul (price s)))
    (Or.inr (by norm_num))
  have h₂ := ENNReal.Tendsto.const_mul (a:=640 * ENNReal.ofReal (price s * ‖p i‖))
    (sample_limit s hr Z hc i) (Or.inr (by finiteness))
  have h := h₁.add h₂
  simp only [sub_self,norm_zero,mul_zero,ENNReal.ofReal_zero,add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => zero_le) hb

/-- Time continuity at each actual lattice frequency, including the
average, follows from continuity of the data in cell L¹ and of each
graph coefficient. No differentiability of the source is used. -/
theorem time [TopologicalSpace I] [FirstCountableTopology I]
    (F : Weighted.Front) (he : F.ε ≤ 1/10) {q : I → CellSource} (hq : Continuous q)
    (hr : ∀ i, 0 ≤ r i)
    {G H : Ball (Weighted.both F) s.count r → Family I (Weighted.both F)}
    {A : ℝ≥0∞} (ho : Operator s (Weighted.both F) q r G H A)
    (Z : Ball (Weighted.both F) s.count r)
    (hc : ∀ n, Continuous (fun i => Z.val i (firstGrid N s.count n))) (n : ℤ) :
    Continuous (fun i => G Z i (firstGrid N s.count n)) ∧
      Continuous (fun i => H Z i (firstGrid N s.count n)) := by
  obtain ⟨hg,hh⟩ := pair s (KernelProfile.both_eq F) he hr ho Z
  have hp := (ExteriorRescaling.rescale_continuous s.delta_pos).comp hq
  exact ⟨time_read s (KernelProfile.both_eq F) he F.small.1 hp hr hg hc n,
    time_read s (KernelProfile.both_eq F) he F.small.1 hp hr hh hc n⟩

end Time

end Gsqg.FirstExteriorContinuous

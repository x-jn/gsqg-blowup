module

public import Gsqg.ExteriorComposition
public import Gsqg.FirstAnalyticMajorant
public import Gsqg.CompositionFirst
public import Gsqg.KernelProfile

@[expose] public section

/-!
# Exterior terms in the first-strip contraction, Proposition 5.13

The constant Taylor term is independent of the input graph. All higher
orders retain *every* input frequency, including the slope of the horizontal
average. On the first lattice we can sum the series of differences in the
time-dependent analytic norm, with the supremum inside the frequency sum.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Gsqg.CompositionCauchy Gsqg.GraphFront

namespace Gsqg.FirstNonlinearExterior

open FirstAnalyticMajorant (size peak size_add size_star size_sum)
open VerticalJet (Jet coord component prodCLM norm_eq_sum coord_zero_prod)
open Mixed (first firstGrid ae_atoms_iff)
open StarProduct (synth synth_map)
open Wiener (joint)
open ModeLeibniz (profile)

variable {I : Type*} {N : ℕ} {r : I → ℝ}

def mass {B : Type*} [NormedAddCommGroup B] (N : ℕ) (r : I → ℝ) (F : I → ℝ → B) :=
  size N r (fun t k => ‖F t k‖ₑ)

theorem size_mono (hN : 0 < N) {b c : I → ℝ → ℝ≥0∞}
    (h : ∀ t, b t ≤ᵐ[first N hN] c t) : size N r b ≤ size N r c := by
  exact tsum_le_tsum fun n => iSup_mono fun t =>
    mul_le_mul_right (ae_atoms_iff.mp (h t) n) _

theorem mass_sub {B : Type*} [NormedAddCommGroup B] (hN : 0 < N)
    (r : I → ℝ) (F G : I → ℝ → B) :
    mass N r (F-G) ≤ mass N r F + mass N r G := by
  refine le_trans ?_ (size_add N r (fun t k => ‖F t k‖ₑ) (fun t k => ‖G t k‖ₑ))
  apply size_mono hN
  exact fun t => ae_of_all _ fun k => eNorm_sub_le

theorem mass_add {B : Type*} [NormedAddCommGroup B] (hN : 0 < N)
    (r : I → ℝ) (F G : I → ℝ → B) :
    mass N r (F+G) ≤ mass N r F + mass N r G := by
  refine le_trans ?_ (size_add N r (fun t k => ‖F t k‖ₑ) (fun t k => ‖G t k‖ₑ))
  apply size_mono hN
  exact fun t => ae_of_all _ fun k => eNorm_add_le _ _

theorem mass_project {B : Type*} [NormedAddCommGroup B] (hN : 0 < N)
    (r : I → ℝ) (F : I → ℝ → B) :
    mass N r (fun t => ({0}:Set ℝ)ᶜ.indicator (F t)) ≤ mass N r F := by
  apply size_mono hN
  intro i
  filter_upwards with k
  by_cases hk : k = 0 <;> simp [hk]

theorem mass_eq {B : Type*} [NormedAddCommGroup B] (hN : 0 < N)
    (r : I → ℝ) (F : I → ℝ → B) :
    mass N r F = ∫⁻ k, ⨆ i, joint 1 (r i) 1 k * ‖F i k‖ₑ ∂first N hN := by
  simp only [mass,size,peak,first,Mixed.atoms,lintegral_sum_measure,
    lintegral_dirac,Mixed.firstGrid_apply]

theorem size_ge {B : Type*} [NormedAddCommGroup B] (hN : 0 < N)
    (hr : ∀ i, 0 ≤ r i) (F : I → ℝ → B) (i : I) :
    (∫⁻ k, ‖F i k‖ₑ ∂first N hN) ≤ mass N r F := by
  rw [mass_eq hN]
  apply lintegral_mono
  intro k
  refine le_trans (le_mul_of_one_le_left zero_le ?_) (le_iSup
    (fun t => joint 1 (r t) 1 k * ‖F t k‖ₑ) i)
  exact one_le_mul_of_one_le_of_one_le (Wiener.analytic_ge_one (hr i) k)
    (by rw [pow_one]; exact le_add_right le_rfl)

section Products

variable {E : Set ℝ} [CompactSpace E]
abbrev J (E : Set ℝ) [CompactSpace E] := Jet E 1
abbrev Path (I : Type*) (E : Set ℝ) [CompactSpace E] := I → ℝ → J E
variable {U V W Z A : Path I E}

def valid (hN : 0 < N) (U : Path I E) := ∀ i, Integrable (U i) (first N hN)

def value (hN : 0 < N) (U : Path I E) (i : I) (x : ℝ) :=
  coord E 1 0 (synth (first N hN) (U i) x)

theorem prod_norm (u v : J E) : ‖prodCLM E 1 u v‖ ≤ ‖u‖ * ‖v‖ := by
  rw [norm_eq_sum,Fin.sum_univ_two,coord_zero_prod,CompositionFirst.coord_one,
    norm_eq_sum E 1 u,Fin.sum_univ_two,norm_eq_sum E 1 v,Fin.sum_univ_two]
  refine (add_le_add (norm_mul_le _ _)
    ((norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)))).trans ?_
  nlinarith only [mul_nonneg (norm_nonneg (coord E 1 1 u)) (norm_nonneg (coord E 1 1 v))]

theorem product (hN : 0 < N) (hr : ∀ i, 0 ≤ r i) (hu : valid hN U) (hv : valid hN V) :
    ∃ W : Path I E, valid hN W ∧ (∀ i x, value hN W i x = value hN U i x * value hN V i x) ∧
      mass N r W ≤ mass N r U * mass N r V := by
  choose W hw he hb using fun i => StarProduct.product (Wiener.first_conv_ac N hN)
    (prodCLM E 1) (hu i) (hv i)
  refine ⟨W,hw,fun i x => ?_,?_⟩
  · rw [value,he,coord_zero_prod]; rfl
  refine le_trans ?_ (size_star hN hr (fun t k => ‖U t k‖ₑ) (fun t k => ‖V t k‖ₑ))
  apply size_mono hN
  intro i
  have h := hb i (normSeminorm ℝ (J E)) continuous_norm _ _
    (hu i).1.eNorm (hv i).1.eNorm (ae_of_all _ fun z => by
      change ENNReal.ofReal ‖prodCLM E 1 (U i z.1) (V i z.2)‖ ≤ _
      rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (prod_norm _ _))
  simpa only [coe_normSeminorm,ofReal_norm] using h

theorem value_add {hN : 0 < N} (hu : valid hN U) (hv : valid hN V) (i : I) (x : ℝ) :
    value hN (U+V) i x = value hN U i x + value hN V i x := by
  simp only [value,synth,Pi.add_apply,smul_add]
  rw [integral_add (Push.integrable_phase (S:=fun k => k) (hu i) measurable_id x)
      (Push.integrable_phase (S:=fun k => k) (hv i) measurable_id x),map_add]

theorem value_sub {hN : 0 < N} (hu : valid hN U) (hv : valid hN V) (i : I) (x : ℝ) :
    value hN (U-V) i x = value hN U i x - value hN V i x := by
  simp only [value,synth,Pi.sub_apply,smul_sub]
  rw [integral_sub (Push.integrable_phase (S:=fun k => k) (hu i) measurable_id x)
      (Push.integrable_phase (S:=fun k => k) (hv i) measurable_id x),map_sub]


theorem recurrence (A d : ℝ≥0∞) (n : ℕ) :
    A * (1/16)^n * d * (1/32) + A * (1/16)^n * (1/32) * d =
      A * (1/16)^(n+1) * d := by
  rw [mul_right_comm _ (1/32) d,← mul_add,pow_succ,← mul_assoc A,
    mul_right_comm _ (1/16) d]
  have h : (1:ℝ≥0∞)/32 + 1/32 = 1/16 := by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_div]
  rw [h]

/-- Multiply out the difference one factor at a time, keeping the
C¹ norm of the graph difference to the first power. -/
theorem powers (hN : 0 < N) (hr : ∀ i, 0 ≤ r i)
    (hA : valid hN A) (hZ : valid hN Z) (hW : valid hN W)
    (hz : mass N r Z ≤ 1/32) (hw : mass N r W ≤ 1/32) (n : ℕ) :
    ∃ B D : Path I E, valid hN B ∧ valid hN D ∧
      (∀ i x, value hN B i x = value hN A i x * value hN W i x ^ (n+1)) ∧
      (∀ i x, value hN D i x = value hN A i x *
        (value hN Z i x ^ (n+1) - value hN W i x ^ (n+1))) ∧
      mass N r B ≤ mass N r A * (1/16)^n * (1/32) ∧
      mass N r D ≤ mass N r A * (1/16)^n * mass N r (Z-W) := by
  have hd : valid hN (Z-W) := fun i => (hZ i).sub (hW i)
  induction n with
  | zero =>
    obtain ⟨B,hB,hb,b⟩ := product hN hr hA hW
    obtain ⟨D,hD,he,d⟩ := product hN hr hA hd
    refine ⟨B,D,hB,hD,?_,?_,?_,?_⟩
    · simpa only [zero_add,pow_one] using hb
    · intro i x
      rw [he,value_sub hZ hW,zero_add,pow_one,pow_one]
    · simpa using b.trans (mul_le_mul_right hw _)
    · simpa using d
  | succ n ih =>
    obtain ⟨B,D,hB,hD,hb,he,b,d⟩ := ih
    obtain ⟨U,hU,hu,u⟩ := product hN hr hB hW
    obtain ⟨V,hV,hv,v⟩ := product hN hr hD hZ
    obtain ⟨R,hR,ht,t⟩ := product hN hr hB hd
    refine ⟨U,V+R,hU,fun i => (hV i).add (hR i),?_,?_,?_,?_⟩
    · intro i x
      rw [hu,hb,pow_succ _ (n+1),mul_assoc]
    · intro i x
      rw [value_add hV hR,hv,ht,hb,he,value_sub hZ hW,pow_succ _ (n+1),pow_succ _ (n+1)]
      ring
    · have hh : (1:ℝ≥0∞)/32 ≤ 1/16 := by
        apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
        norm_num [ENNReal.toReal_div]
      rw [pow_succ,← mul_assoc]
      exact u.trans (mul_le_mul' (b.trans (mul_le_mul_right hh _)) hw)
    · exact (mass_add hN r V R).trans ((add_le_add
        (v.trans (mul_le_mul' d hz)) (t.trans (mul_le_mul_left b _))).trans_eq
          (recurrence _ _ n))

theorem value_sum (hN : 0 < N) (hr : ∀ i, 0 ≤ r i) (u : ℕ → Path I E)
    (hu : ∀ n, valid hN (u n)) (H : (∑' n, mass N r (u n)) < ⊤) :
    ∃ U, valid hN U ∧ (∀ i x, HasSum (fun n => value hN (u n) i x) (value hN U i x)) ∧
      mass N r U ≤ ∑' n, mass N r (u n) := by
  let U : Path I E := fun i k => ∑' n, u n i k
  have ha (i) : Wiener.Absolute (first N hN) (joint 1 (r i) 1) (fun n => u n i) := by
    refine ⟨fun n => (hu n i).1, lt_of_le_of_lt (tsum_le_tsum fun n => ?_) H⟩
    rw [mass_eq hN]
    refine lintegral_mono fun k => ?_
    rw [mul_comm]
    exact le_iSup (fun t => joint 1 (r t) 1 k * ‖u n t k‖ₑ) i
  refine ⟨U,fun i => (ha i).integrable (AnalyticGraph.one_le_joint 1 (hr i) 1),
    fun i x => (coord E 1 0).hasSum (KernelSeries.synth_hasSum (ha i) (hr i) x),?_⟩
  refine le_trans ?_ (size_sum N r (fun n i k => ‖u n i k‖ₑ))
  apply size_mono hN
  exact fun i => ae_of_all _ fun k => eNorm_tsum_le_tsum_eNorm

theorem value_entry {hN : 0 < N} (hU : valid hN U) (i : I) (x : ℝ) :
    value hN U i x = synth (first N hN) (CompositionHigh.entry (U i) 0) x :=
  (synth_map (component E 1 0) (hU i) x).symm

end Products

open ExteriorComposition (Scale)
open ExteriorGaussian (Source)
open CompositionHigh (entry)
variable {α f ε : ℝ} (s : Scale α f N)

section Coefficients

/-- Taylor degree n+1 of the full field, including its zero mode. -/
def coeff (p : I → Source) (he : ε ≤ 1/10) (n : ℕ) : Path I (profile ε) :=
  fun i => CompositionFirst.coeff (s.field .full (p i)) he (n+1)

theorem coeff_bound (p : I → Source) (he : ε ≤ 1/10) (n : ℕ) (i : I) (k : ℝ) :
    ‖coeff s p he n i k‖ ≤ 8 * 8^n * s.major (p i) k := by
  have hp := s.major_nonneg (p i) k
  have hb (j) : ‖(s.field .slope (p i)).coeff he j k‖ ≤ (20/3:ℝ)^j * s.major (p i) k :=
    ((s.field .slope (p i)).coeff_bound he j k).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ((s.field .base (p i)).ψ_nonneg k))
        (by positivity))
  have h₀ : ‖s.coeff (p i) he (n+1) k‖ ≤ (20/3:ℝ)^n * s.major (p i) k := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro y
    have h₁ : 1 ≤ ‖(n:ℂ)+1‖ := by
      rw [← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add_one]
      exact le_add_of_nonneg_left (by positivity)
    rw [s.coeff_succ,norm_div]
    exact (div_le_self (norm_nonneg _) h₁).trans
      ((((s.field .slope (p i)).coeff he n k).norm_coe_le_norm y).trans (hb n))
  have h₁ : ((↑(n+1:ℕ):ℂ)+1) • s.coeff (p i) he (n+1+1) k =
      (s.field .slope (p i)).coeff he (n+1) k := by
    ext y
    rw [smul_apply,smul_eq_mul,s.coeff_succ,mul_div_cancel₀]
    rw [← Nat.cast_add_one]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  rw [norm_eq_sum,Fin.sum_univ_two]
  change ‖s.coeff (p i) he (n+1) k‖ + ‖((↑(n+1:ℕ):ℂ)+1) •
    s.coeff (p i) he (n+1+1) k‖ ≤ _
  rw [h₁]
  refine (add_le_add h₀ (hb (n+1))).trans ?_
  rw [pow_succ]
  have hpow := pow_le_pow_left₀ (by norm_num) (by norm_num : (20/3:ℝ) ≤ 8) n
  nlinarith only [mul_le_mul_of_nonneg_right hpow hp, show 0 ≤ 8^n * s.major (p i) k by positivity]

def budget (p : I → Source) (r : I → ℝ) :=
  size N r (fun i k => ENNReal.ofReal (s.major (p i) k))

theorem coeff_mass (p : I → Source) (he : ε ≤ 1/10) (n : ℕ) :
    mass N r (coeff s p he n) ≤ 8 * 8^n * budget s p r := by
  unfold budget
  rw [← FirstAnalyticMajorant.size_mul]
  apply size_mono s.count
  intro i
  filter_upwards with k
  have h := ENNReal.ofReal_le_ofReal (coeff_bound s p he n i k)
  rw [ofReal_norm, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)] at h
  norm_num at h
  exact h

theorem coeff_valid (p : I → Source) (he : ε ≤ 1/10) (hr : ∀ i, 0 ≤ r i)
    (hb : budget s p r < ⊤) (n : ℕ) : valid s.count (coeff s p he n) := by
  intro i
  refine ⟨(CompositionFirst.measurable_coeff (s.field .full (p i)) he (n+1)).aestronglyMeasurable,
    hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  exact ((size_ge s.count hr _ i).trans (coeff_mass s p he n)).trans_lt (by finiteness)

end Coefficients

section Difference

variable {Z W G H : Path I (profile ε)} {he : ε ≤ 1/10} {p : I → Source}

/-- This relation refers to the *unprojected* stream and its ordinary
Taylor series, adjusted for the fixed constant independent of the graph. -/
def Represents (p : I → Source) (he : ε ≤ 1/10) (r : I → ℝ)
    (Z G : Path I (profile ε)) : Prop :=
  valid s.count G ∧ ∀ i, ∃ U, s.Result (p i) he (r i) (entry (Z i) 0) U ∧
    entry (G i) 0 =ᵐ[first N s.count] U

theorem adjusted_value (hZ : valid s.count Z) (hG : Represents s p he r Z G) (i : I) (x : ℝ) :
    HasSum (fun n => synth (first N s.count) (s.coeff (p i) he n) x * value s.count Z i x ^ n)
      (value s.count G i x - s.offset (p i) he) := by
  obtain ⟨U,hu,hu'⟩ := hG.2 i
  have heq : value s.count G i x = synth (first N s.count) U x := by
    rw [value_entry hG.1]
    apply integral_congr_ae
    filter_upwards [hu'] with k hk
    simp only [hk]
  have ha := hu.expansion x
  have hadd : synth (first N s.count) (s.adjusted (p i) he U) x =
      synth (first N s.count) U x - s.offset (p i) he := by
    rw [← s.synth_atom (s.offset (p i) he) x]
    simp only [synth,ExteriorComposition.Scale.adjusted,Pi.sub_apply,smul_sub]
    rw [integral_sub (Push.integrable_phase (S:=fun k => k) hu.integrable measurable_id x)
      (Push.integrable_phase (S:=fun k => k) (s.integrable_atom _) measurable_id x)]
  rw [hadd] at ha
  rw [heq,value_entry hZ]
  exact ha

theorem geometric (B d : ℝ≥0∞) :
    (∑' n : ℕ, 8 * 8^n * B * (1/16)^n * d) = 16 * B * d := by
  have h : (8:ℝ≥0∞) * (1/16) = 2⁻¹ := by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_inv]
  calc
    _ = ∑' n : ℕ, (8 * (8*(1/16))^n) * B * d := by
      refine tsum_congr fun n => ?_
      rw [mul_pow]; ac_rfl
    _ = _ := by
      rw [h, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left,
        ENNReal.tsum_geometric_two]
      norm_num

set_option maxHeartbeats 800000 in
/-- C¹ difference estimate in the time-dependent analytic norm. The entire
Taylor coefficient at order 0 cancels before estimating the series. -/
theorem difference (hpos : 0 < ε) (hr : ∀ i, 0 ≤ r i)
    (hb : budget s p r < ⊤) (hZ : valid s.count Z) (hW : valid s.count W)
    (hz : mass N r Z ≤ 1/32) (hw : mass N r W ≤ 1/32)
    (hG : Represents s p he r Z G) (hH : Represents s p he r W H) :
    mass N r (G-H) ≤ 16 * budget s p r * mass N r (Z-W) := by
  have hf := coeff_valid s p he hr hb
  choose B D _hB hD _hb hd _b d using
    fun n => powers s.count hr (hf n) hZ hW hz hw n
  have bound : (∑' n, mass N r (D n)) ≤ 16 * budget s p r * mass N r (Z-W) := by
    rw [← geometric]
    exact tsum_le_tsum fun n =>
      (d n).trans (mul_le_mul_left (mul_le_mul_left (coeff_mass s p he n) _) _)
  have finite : 16 * budget s p r * mass N r (Z-W) < ⊤ := by
    have hd' := (mass_sub s.count r Z W).trans (add_le_add hz hw)
    refine ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) hb) ?_
    exact hd'.trans_lt (by finiteness)
  obtain ⟨U,hU,hu,bu⟩ := value_sum s.count hr D hD (bound.trans_lt finite)
  have eq (i : I) : (G-H) i =ᵐ[first N s.count] U i := by
    apply GraphFrequency.first_injective ((hG.1 i).sub (hH.1 i)) (hU i)
    funext x
    apply VerticalJet.coord_zero_injective _ _ (CompositionHigh.pieces he) (ModeLeibniz.unique hpos)
    change value s.count (G-H) i x = value s.count U i x
    rw [value_sub hG.1 hH.1]
    refine HasSum.unique ?_ (hu i x)
    have h := (hasSum_nat_add_iff' 1).mpr
      ((adjusted_value s hZ hG i x).sub (adjusted_value s hW hH i x))
    have hc (n) : value s.count (coeff s p he n) i x =
        synth (first N s.count) (s.coeff (p i) he (n+1)) x := value_entry (hf n) i x
    simpa only [hd,hc,mul_sub,Finset.sum_range_one,pow_zero,mul_one,sub_self,sub_zero,
      sub_sub_sub_cancel_right] using h
  refine le_trans ?_ (bu.trans bound)
  apply size_mono s.count
  intro i
  filter_upwards [eq i] with k hk
  exact le_of_eq (congrArg (fun a : J (profile ε) => ‖a‖ₑ) hk)

end Difference

section FirstStrip

open ExteriorRescaling (CellSource rescale)
open ExteriorComposition.Scale (radius top zero_radius)
open CompositionHigh (spatial)
open Real (exp)

variable {c₁ L γ B : ℝ}

theorem radius_eq (ρ k : ℝ) : joint 1 ρ 1 k = radius ρ k := by
  rw [radius, joint,pow_one,Wiener.horizontal,one_mul,ENNReal.ofReal_add (by norm_num)
    (abs_nonneg _),ENNReal.ofReal_one,mul_comm]

theorem mass_cost {D : Type*} [NormedAddCommGroup D] (r : I → ℝ) (u : I → ℝ → D) :
    mass N r u = s.cost r u := by
  rw [mass_eq s.count]
  simp only [radius_eq,ExteriorComposition.Scale.cost,top]

theorem budget_le (q : I → CellSource) (hγ : γ ≤ 1/16)
    (hq : ∀ i, ∀ᵐ p ∂volume.restrict cell,
      |q i p| ≤ exp (-(c₁*L)) ∧ (q i p ≠ 0 → |p.2| ≤ 2*γ*(f/N)))
    (hi : Integrable (s.weight q) (first N s.count))
    (hb : (∫ k, s.weight q k ∂first N s.count) ≤ B)
    (hr : ∀ i, r i ∈ Icc 0 (f/16)) :
    budget s (fun i => rescale s.delta_pos (q i)) r ≤ ENNReal.ofReal B := by
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hb)
  have hpos : ∀ᵐ k ∂first N s.count, 0 ≤ s.weight q k :=
    ae_of_all _ fun _ => ExteriorLattice.weighted_nonneg ..
  rw [ofReal_integral_eq_lintegral_ofReal hi hpos]
  simp only [budget,size,peak,first,Mixed.atoms,lintegral_sum_measure,
    lintegral_dirac,Mixed.firstGrid_apply,radius_eq]
  exact tsum_le_tsum fun n => iSup_le fun i =>
    ae_atoms_iff.mp (s.major_uniform q hγ hq (hr i).2 i) n

/-- The two outputs are, respectively, Ψ and Ψ_Y on the same graph.
The latter is unprojected. The bound for Ψ holds also at zero input. -/
theorem represent (q : I → CellSource) (hγ : γ ≤ 1/16)
    (hq : ∀ i, ∀ᵐ p ∂volume.restrict cell,
      |q i p| ≤ exp (-(c₁*L)) ∧ (q i p ≠ 0 → |p.2| ≤ 2*γ*(f/N)))
    (hi : Integrable (s.weight q) (first N s.count))
    (hb : (∫ k, s.weight q k ∂first N s.count) ≤ B)
    (hr : ∀ i, r i ∈ Icc 0 (f/16)) (he : ε ≤ 1/10)
    {Z : Path I (profile ε)} (hZ : valid s.count Z) (hz : mass N r Z ≤ 1/32) :
    ∃ G H : Path I (profile ε),
      Represents s (fun i => rescale s.delta_pos (q i)) he r Z G ∧ valid s.count H ∧
      (∀ i x y, value s.count H i x y =
        deriv ((s.field .full (rescale s.delta_pos (q i))).value (first N s.count) x)
          ((y:ℂ)+value s.count Z i x y)) ∧
      mass N r (fun i => ({0}:Set ℝ)ᶜ.indicator (G i)) ≤ 6 * ENNReal.ofReal B ∧
      mass N r H ≤ 24 * ENNReal.ofReal B := by
  rw [mass_cost s] at hz
  obtain ⟨G,H,hgh,hG,hH,bg,bh⟩ := s.uniform_jets q hγ hq hi hb hr he hZ hz
  have hv : valid s.count H := fun i => (hgh i).2
  refine ⟨G,H,⟨fun i => (hgh i).1,hG⟩,hv,?_,?_,?_⟩
  · intro i x y
    rw [value_entry hv,value_entry hZ]
    exact hH i x y
  · rw [mass_cost s]; exact bg
  · rw [mass_cost s]; exact bh

variable {E : Set ℝ} [CompactSpace E]

/-- The actual graph ball on which to evaluate the exterior part of
the first source. It includes the zero path, also for I empty. -/
abbrev Ball (E : Set ℝ) [CompactSpace E] (hN : 0 < N) (r : I → ℝ) :=
  {Z : Path I E // valid hN Z ∧ mass N r Z ≤ 1/32}

def origin (E : Set ℝ) [CompactSpace E] (hN : 0 < N) (r : I → ℝ) : Ball E hN r :=
  ⟨0, fun _ => integrable_zero _ _ _, by simp [mass,size,peak,← ofReal_norm]⟩

/-- An operator with a full physical value and a full derivative.
The estimates for a source problem apply *after* removal of the
horizontal average. The difference bound needs no projection. -/
structure Operator (E : Set ℝ) [CompactSpace E] (q : I → CellSource) (r : I → ℝ)
    (G H : Ball E s.count r → Path I E) (A : ℝ≥0∞) : Prop where
  integrable : ∀ Z, valid s.count (G Z) ∧ valid s.count (H Z)
  stream : ∀ Z i x y, value s.count (G Z) i x y =
    (s.field .full (rescale s.delta_pos (q i))).value (first N s.count) x
      ((y:ℂ)+value s.count Z.val i x y)
  slope : ∀ Z i x y, value s.count (H Z) i x y =
    deriv ((s.field .full (rescale s.delta_pos (q i))).value (first N s.count) x)
      ((y:ℂ)+value s.count Z.val i x y)
  physical : ∀ Z i x (y : E) (Y : ℝ), (Y:ℂ) = (y:ℂ) + value s.count Z.val i x y →
    value s.count (G Z) i x y =
      (((((f/N)^2)⁻¹ * ∫ p in cell, ExteriorInversion.original α (f/N) (x/f) Y (q i) p : ℝ)):ℂ)
  projected : ∀ Z, mass N r (fun i => ({0}:Set ℝ)ᶜ.indicator (G Z i)) ≤ 6 * A
  derivative : ∀ Z, mass N r (H Z) ≤ 24 * A
  difference : ∀ Z W, mass N r (G Z-G W) ≤ 16*A*mass N r (Z.val-W.val)

set_option maxHeartbeats 800000 in
theorem operator_of_shape (hE : E = profile ε) (he : ε ≤ 1/10) (hpos : 0 < ε)
    (q : I → CellSource) (hγ : γ ≤ 1/16)
    (hq : ∀ i, ∀ᵐ p ∂volume.restrict cell,
      |q i p| ≤ exp (-(c₁*L)) ∧ (q i p ≠ 0 → |p.2| ≤ 2*γ*(f/N)))
    (hi : Integrable (s.weight q) (first N s.count))
    (hb : (∫ k, s.weight q k ∂first N s.count) ≤ B)
    (hr : ∀ i, r i ∈ Icc 0 (f/16)) :
    ∃ G H, Operator s E q r G H (ENNReal.ofReal B) := by
  subst E
  choose G H hG hH hs bg bh using fun Z : Ball (profile ε) s.count r =>
    represent s q hγ hq hi hb hr he Z.property.1 Z.property.2
  refine ⟨G,H,fun Z => ⟨(hG Z).1,hH Z⟩,?_,hs,?_,bg,bh,?_⟩
  · intro Z i x y
    obtain ⟨U,hu,heq⟩ := (hG Z).2 i
    have h : value s.count (G Z) i x = synth (first N s.count) U x := by
      rw [value_entry (hG Z).1]
      apply integral_congr_ae
      filter_upwards [heq] with k hk
      rw [hk]
    rw [h,value_entry Z.property.1]
    exact hu.synthesis x y
  · intro Z i x y Y hY
    have hz : Integrable (entry (Z.val i) 0) (first N s.count) :=
      (component (profile ε) 1 0).integrable_comp (Z.property.1 i)
    have small : CompositionDifference.size (first N s.count) (r i) (entry (Z.val i) 0)
        ≤ 1/32 := by
      refine (s.radius_size hz.1 (s.radius_le r (fun i => entry (Z.val i) 0) i)).trans ?_
      rw [zero_radius]
      exact (s.cost_entry (r:=r) (F:=Z.val) 0).trans
        ((mass_cost s r Z.val).symm.le.trans Z.property.2)
    rw [value_entry Z.property.1] at hY
    rw [value_entry (hG Z).1]
    exact s.physical_jet (θ:=q i) (G:=G Z i) hγ ((hq i).mono fun _ h => h.2) he (hr i).1 small
      ((hG Z).2 i) x y hY
  · intro Z W
    have h := budget_le s q hγ hq hi hb hr
    exact (difference s hpos (fun i => (hr i).1) (h.trans_lt ENNReal.ofReal_lt_top)
      Z.property.1 W.property.1 Z.property.2 W.property.2 (hG Z) (hG W)).trans
        (mul_le_mul_left (mul_le_mul_right h _) _)

theorem operator (F : Weighted.Front) (he : F.ε ≤ 1/10)
    (q : I → CellSource) (hγ : γ ≤ 1/16)
    (hq : ∀ i, ∀ᵐ p ∂volume.restrict cell,
      |q i p| ≤ exp (-(c₁*L)) ∧ (q i p ≠ 0 → |p.2| ≤ 2*γ*(f/N)))
    (hi : Integrable (s.weight q) (first N s.count))
    (hb : (∫ k, s.weight q k ∂first N s.count) ≤ B)
    (hr : ∀ i, r i ∈ Icc 0 (f/16)) :
    ∃ G H, Operator s (Weighted.both F) q r G H (ENNReal.ofReal B) :=
  operator_of_shape s (KernelProfile.both_eq F) he F.small.1 q hγ hq hi hb hr

end FirstStrip

section Asymptotics

open ExteriorRescaling (CellSource)
open Real
open FirstScale (waveCount)
open scoped Topology

variable {E : Set ℝ} [CompactSpace E] {q : I → CellSource}
  {L c c₁ C : ℝ} {A : ℝ≥0∞}

/-- The polynomial savings are uniform even after multiplying the
small first-strip forcing by the cost of lifting a graph difference. -/
theorem savings (hc₁ : 0 < c₁) (K : ℝ) (hK : 0 ≤ K) (m n : ℕ) :
    ∀ᶠ L : ℝ in atTop,
      ENNReal.ofReal K * ENNReal.ofReal (exp (-(c₁*L)/2)) * ENNReal.ofReal (L^m) ≤
        ENNReal.ofReal ((L^n)⁻¹) := by
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    ((n:ℝ)+(m:ℝ)) (c₁/2) (by positivity)).const_mul K
  rw [mul_zero] at hlim
  filter_upwards [eventually_gt_atTop (0:ℝ),hlim.eventually (gt_mem_nhds zero_lt_one)]
    with L hL ht
  rw [← ENNReal.ofReal_mul hK,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← one_div,le_div_iff₀ (by positivity)]
  rw [Real.rpow_add hL,Real.rpow_natCast,Real.rpow_natCast,
    show -(c₁/2)*L = -(c₁*L)/2 by ring] at ht
  exact le_trans (le_of_eq (by ac_rfl)) ht.le

/-- The numerical bounds are stated before division by r₀² or by Λᵢ.
In particular the first bound applies at the wave (z = 0). -/
structure Scaled (E : Set ℝ) [CompactSpace E] (r : I → ℝ)
    (G H : Ball E s.count r → Path I E) (L : ℝ) : Prop where
  projected : ∀ Z, mass N r (fun i => ({0}:Set ℝ)ᶜ.indicator (G Z i)) ≤
    ENNReal.ofReal ((L^476)⁻¹)
  derivative : ∀ Z, mass N r (H Z) ≤ ENNReal.ofReal ((L^476)⁻¹)
  difference : ∀ (Z W : Ball E s.count r) (d : ℝ≥0∞), mass N r (Z.val-W.val) ≤ ENNReal.ofReal (L^122) * d →
    mass N r (G Z-G W) ≤ ENNReal.ofReal ((L^266)⁻¹) * d

theorem scaled {G H : Ball E s.count r → Path I E} (ho : Operator s E q r G H A)
    (h₀ : 24*A ≤ ENNReal.ofReal ((L^476)⁻¹))
    (h₁ : 16*A*ENNReal.ofReal (L^122) ≤ ENNReal.ofReal ((L^266)⁻¹)) :
    Scaled s E r G H L := by
  refine ⟨fun Z => (ho.projected Z).trans ((mul_le_mul_left (by norm_num : (6:ℝ≥0∞) ≤ 24)
    A).trans h₀),fun Z => (ho.derivative Z).trans h₀,?_⟩
  intro Z W d hd
  refine (ho.difference Z W).trans ((mul_le_mul_right hd _).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_left h₁ _

/-- First lattice chosen by the paper and the actual cell source.
The choice of a large enough L precedes even the set of time indices,
so these may be a closed interval depending on L. -/
theorem operator_eventual (hα : 0 < α) (ha : α < 1) (hc : 0 < c)
    (hc' : c ≤ 1) (hc₁ : 0 < c₁) :
    ∀ᶠ L : ℝ in atTop, ∀ {f γ : ℝ}, f ∈ Icc c C → γ ≤ 1/16 →
      let N := waveCount α L
      ∃ t : Scale α f N, ∀ {I : Type*} [Nonempty I], ∀ q : I → CellSource,
        (∀ i, ∀ᵐ p ∂volume.restrict cell,
          |q i p| ≤ exp (-(c₁*L)) ∧ (q i p ≠ 0 → |p.2| ≤ 2*γ*(f/N))) →
        ∀ (F : Weighted.Front), F.ε ≤ 1/10 →
          ∀ r : I → ℝ, (∀ i, r i ∈ Icc 0 (f/16)) →
            ∃ G H, Operator t (Weighted.both F) q r G H (ENNReal.ofReal (exp (-(c₁*L)/2))) ∧
              Scaled t (Weighted.both F) r G H L := by
  have hp := ExteriorLattice.cost_nonneg hc
  have hk := ExteriorZero.const_nonneg α
  let K := ExteriorLattice.cost c * ExteriorZero.const α * (1/c)
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop C,
    ExteriorImages.period_eventual hα ha C,
    ExteriorLattice.absorb (K:=K) hα ha (by unfold K; positivity) hc₁,
    savings hc₁ 24 (by norm_num) 0 476,savings hc₁ 16 (by norm_num) 122 266]
    with L hL hC hP hab h₀ h₁
  intro f γ hf hγ N
  have hf' := hc.trans_le hf.1
  have hl : L ≤ (N:ℝ) := (FirstScale.waveCount_bounds hα ha hL).2.1
  have hn : 0 < (N:ℝ) := by linarith
  have hN : 0 < N := by exact_mod_cast hn
  let t : Scale α f N := ⟨hα,ha,hf',hN,(div_le_one hn).mpr (hf.2.trans (hC.trans hl)),
    hP hf' hf.2⟩
  refine ⟨t,?_⟩
  intro J _ q hq F he r hr
  have modes := ExteriorZero.all_modes (q:=ExteriorRescaling.sources t.delta_pos q)
    hα ha hf' hN t.period t.mesh hγ ExteriorRescaling.heights_mem
    (fun j => ExteriorRescaling.rescale_rough t.delta_pos (hq j.1))
  obtain ⟨hi,hi'⟩ := modes.integral hN hα ha hc hc' hf.1
  have hinv : (f/N)^(-α) ≤ (N:ℝ) * (1/c) := ExteriorLattice.inverse_power hN hc hc'
    (div_le_div_of_nonneg_right hf.1 hn.le) ⟨by linarith,by linarith⟩
  have hb : (∫ k, t.weight q k ∂first N hN) ≤ exp (-(c₁*L)/2) := by
    refine hi'.trans ?_
    calc
      _ ≤ ExteriorLattice.cost c *
          (ExteriorZero.const α * ((N:ℝ) * (1/c)) * exp (-(c₁*L))) * (N:ℝ)^3 := by gcongr
      _ = K * (N:ℝ)^4 * exp (-(c₁*L)) := by unfold K; ring
      _ ≤ _ := hab
  obtain ⟨G,H,ho⟩ := operator t F he q hγ hq hi hb hr
  refine ⟨G,H,ho,scaled t ho ?_ ?_⟩
  · simpa using h₀
  · simpa using h₁

theorem zero_input {G H : Ball E s.count r → Path I E} (ho : Operator s E q r G H A)
    (i : I) (x : ℝ) (y : E) :
    let stream := (s.field .full (ExteriorRescaling.rescale s.delta_pos (q i))).value
      (first N s.count) x
    value s.count (G (origin E s.count r)) i x y = stream (y:ℂ) ∧
      value s.count (H (origin E s.count r)) i x y = deriv stream (y:ℂ) := by
  have hz : value s.count (origin E s.count r).val i x = 0 := by
    simp [value,origin,synth]
  rw [ho.stream,ho.slope,hz]
  simp

theorem projected_diff {G H : Ball E s.count r → Path I E} (h : Scaled s E r G H L)
    (Z W : Ball E s.count r) (d : ℝ≥0∞)
    (hd : mass N r (Z.val-W.val) ≤ ENNReal.ofReal (L^122)*d) :
    mass N r (fun i => ({0}:Set ℝ)ᶜ.indicator (G Z i) - ({0}:Set ℝ)ᶜ.indicator (G W i)) ≤
      ENNReal.ofReal ((L^266)⁻¹) * d := by
  simpa only [Pi.sub_apply,Set.indicator_sub'] using
    (mass_project s.count r (G Z - G W)).trans (h.difference Z W d hd)

end Asymptotics

end Gsqg.FirstNonlinearExterior

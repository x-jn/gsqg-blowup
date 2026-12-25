module

public import Gsqg.EvolutionSelected
public import Gsqg.EvolutionSource
public import Gsqg.EvolutionComparison
public import Gsqg.EvolutionDisjoint
public import Gsqg.EvolutionHigh

@[expose] public section

/-!
# Proposition 4.5 for the time-dependent physical block

The constants for the comparison problem precede the front, frequency
and scale choices. All source estimates use essential upper bounds.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped NNReal
open Gsqg.Weighted (Front Pair)
open Gsqg.WeightedBlock (physical)
open Gsqg.CriticalBand (Thin)
open Gsqg.CriticalWindow (critical critical_spec)
open Gsqg.EvolutionFrozen (radius Source scaleQ shearCap branchRate budget)
open Gsqg.EvolutionSelected (paths cutoff degree)
open Gsqg.GraphEndpoint (freeze parameters Data Selected)
open Gsqg.EvolutionEstimates (cost Bounds)
open Gsqg.GraphEnergy (generator)

namespace Gsqg.EvolutionPhysical

set_option maxHeartbeats 800000

/-- The conditions (Λ1) and (Λ2), allowing the shear to attain zero.
The lengths S and Q are parameters here. In the final theorem they are
evaluated at the frequency selected in Lemma 2.11. -/
structure Slab (a T Q CΛ l : ℝ) (lam B : ℝ → ℝ) : Prop where
  time : 0 ≤ T
  start : a < -(2*T)
  duration : |a| ≤ Q^2
  large : 3 ≤ CΛ
  frequency : 0 < l
  final : lam 0 = l
  nonnegative : ∀ t ∈ Icc a 0, 0 ≤ B t
  lip : ∃ R, LipschitzOnWith R lam (Icc a 0)
  lipB : ∃ R, LipschitzOnWith R B (Icc a 0)
  anti : AntitoneOn lam (Icc a 0)
  antiB : AntitoneOn B (Icc a 0)
  derivative : ∀ᵐ t ∂volume.restrict (Ioo a 0),
    lam t + B t + |deriv lam t| + |deriv B t| ≤ Q^CΛ ∧ 1/Q^3 ≤ -deriv B t
  late : ∀ t ∈ Icc (-(2*T)) 0, |lam t - l| + B t ≤ Q^(-(1/2) : ℝ)

variable {F : Front} {α L Q a T CΛ l μ k I J r₀ c ε : ℝ} {lam B : ℝ → ℝ}
    {ha : 0 < α} {h1 : α < 1} {hf : Thin α F} {g : ℝ → Pair F}

namespace Slab
variable (w : Slab a T Q CΛ l lam B)
include w

theorem start_neg : a < 0 := by linarith only [w.time,w.start]

theorem join : -T ∈ Icc a 0 := by
  constructor <;> linarith only [w.time,w.start]

theorem join_late : Icc (-T) 0 ⊆ Icc (-(2*T)) 0 :=
  Icc_subset_Icc_left (by linarith only [w.time])

theorem final_pos : 0 < lam 0 := w.final.symm ▸ w.frequency

theorem late_shear (t : ℝ) (ht : t ∈ Icc (-T) 0) :
    |lam t - lam 0| + B t ≤ Q ^ (-(1/2) : ℝ) := by
  rw [w.final]
  exact w.late t (w.join_late ht)

/-- A concrete compact box for the exact paths, for every positive k. -/
def coeff (hk : 0 < k) :=
  paths w.start_neg.le hk w.final_pos w.nonnegative w.lip.choose_spec.continuousOn
    w.lipB.choose_spec.continuousOn w.anti w.antiB

end Slab

/-- EI and EJ for a given measurable forcing. The estimate applies to
every selected solution. A direction and the unique solution for that
direction are also constructed. -/
def Estimate (ha : 0 < α) (h1 : α < 1) (hf : Thin α F)
    (w : Slab a T Q CΛ l lam B) (hk : 0 < k) (μ r₀ c I J : ℝ) (g : ℝ → Pair F) : Prop :=
  let C := w.coeff hk
  let D := parameters F ha h1 hf C w.join (Q^(-cutoff α CΛ)) μ l (lam (-T))
  let re := freeze ha h1 C w.join
  let rf := freeze ha h1 C (right_mem_Icc.mpr w.start_neg.le)
  let tag := Data F re rf (critical ha h1 hf (B 0))
  let sel y := Selected F ha h1 C (-T) y (D.branch k) g
  (∃ y X, tag y (D.branch k) ∧ sel y X ∧ ∀ V, sel y V → EqOn X V (Icc a 0)) ∧
    ∀ y X, tag y (D.branch k) → sel y X →
      Bounds Q a (-T) 0 c I J (radius (l*μ) r₀) (cost (degree α CΛ) 1) X

/-- A single lower threshold for the large scale, before choosing the
time-dependent paths. -/
def threshold (α b : ℝ) := max (EvolutionGrowth.threshold α)
  (max b⁻¹ (5/4 + WeightedBlock.D₀ α + 2 * FrozenKernel.g α))

set_option maxHeartbeats 1800000 in
/-- The two energy estimates at a finite scale. The only spectral inputs
are Lemma 4.4 and the separation of the two spectral tests. -/
theorem finite {b : ℝ} (hb : 0 < b) (hl : b ≤ l) (hQ : threshold α b ≤ Q)
    (w : Slab a T Q CΛ l lam B) (hk : k ∈ Ioc 0 (7/2))
    (hμ : 0 ≤ μ) (hr : 0 < r₀)
    (hI : 0 ≤ I) (hJ : 0 ≤ J)
    (hm : AEStronglyMeasurable g (volume.restrict (Icc a 0)))
    (he : ∀ᵐ t, t ∈ Icc a (-T) → ‖g t‖ ≤ I)
    (hj : Source (l*k) (l*μ) r₀ T J g) :
    let hB := w.nonnegative 0 (right_mem_Icc.mpr w.start_neg.le)
    let P := Dispersion.input ha h1 hB (l*k)
    let τ := branchRate ha h1 hf hB (l*k)
    EvolutionComparison.Bounds F P τ Q (l*μ) T c ε
      (fun t => generator F ha h1 (lam t*k) (B t)) →
    (l*μ < l*k*τ → lam (-T)*k < critical ha h1 hf (B (-T))) →
    Estimate ha h1 hf w hk.1 μ r₀ c I J g := by
  intro hB P τ frozen hdis
  let hstar := critical ha h1 hf (B 0)
  obtain ⟨hQ',hQ''⟩ := max_le_iff.mp hQ
  obtain ⟨hqi,hqs⟩ := max_le_iff.mp hQ''
  have hq : 2 ≤ Q := (by norm_num : (2:ℝ) ≤ 5).trans ((le_max_left _ _).trans hQ')
  have hpos := mul_pos w.frequency hk.1
  have hd := EvolutionEstimates.Inputs.of_source hq w.join w.duration frozen.coeff
    hI hJ hpos (mul_nonneg w.frequency.le hμ) hr hm he hj
  let C := w.coeff hk.1
  let D := parameters F ha h1 hf C w.join (Q^(-cutoff α CΛ)) μ l (lam (-T))
  let rf := freeze ha h1 C (right_mem_Icc.mpr w.start_neg.le)
  have hκ : l*k = C.κ 0 := by change l*k = lam 0*k; rw [w.final]
  have ht := GraphEndpoint.physical_tests (c := C) (k := k) (le := lam (-T))
    hf ha h1 w.join (Q^(-cutoff α CΛ)) hμ w.frequency.le hκ rfl
  have hh : D.k₁ ≤ k → k ≤ 7/2 →
      EvolutionGrowth.Regime α Q a 0 (degree α CΛ) C.κ C.B := by
    intro hlow hhigh
    exact EvolutionGrowth.Regime.of_Lambda1 (CΛ := CΛ) (C₁ := cutoff α CΛ) (lam := lam) (B := B)
      w.start_neg hQ' hb hqi (hl.trans_eq w.final.symm) hlow hhigh w.nonnegative
      w.lip.choose_spec w.lipB.choose_spec w.anti w.antiB w.derivative
  unfold Estimate
  dsimp only
  refine ⟨EvolutionSelected.exists_selected w.join ht hh hd.source,?_⟩
  intro y X hx hX
  by_cases hlow : k < D.k₁
  · have hb' : D.branch k = .zeroInitial := ite_eq_left (Or.inl hlow)
    change Selected F ha h1 C (-T) y (D.branch k) g X at hX
    rw [hb'] at hX
    have hup := EvolutionSelected.upper w.start_neg w.lip.choose_spec.continuousOn
      w.lipB.choose_spec.continuousOn w.derivative
    have hpos' (t : ℝ) (ht : t ∈ Icc a 0) : 0 < lam t :=
      w.final_pos.trans_le (w.anti ht (right_mem_Icc.mpr w.start_neg.le) ht.2)
    have hj' : Source (lam 0*k) (l*μ) r₀ T J g := by rw [w.final]; exact hj
    exact EvolutionEstimates.small (q := 1) (d := degree α CΛ) (hα := ha) (h1 := h1) (C₁ := cutoff α CΛ) hqs
      (by linarith [w.large] : 0 ≤ CΛ)
      ((le_max_left (2*CΛ+3) (CΛ+3/α)).trans (le_add_of_nonneg_right zero_le_one))
      ((le_max_right (2*CΛ+3) (CΛ+3/α)).trans (le_add_of_nonneg_right zero_le_one))
      hk.1 hlow hpos' w.nonnegative w.lip.choose_spec.continuousOn
      w.lipB.choose_spec.continuousOn hup hd frozen.duration hj' hX
  have hkm := le_of_not_gt hlow
  have hr' := hh hkm hk.2
  have hg : Source (C.κ 0) D.h r₀ T J g := by rw [← hκ]; exact hj
  have hp : P = physical rf := by
    rw [show P = Dispersion.input ha h1 hB (l*k) from rfl,hκ]
    exact HyperplaneGrowth.input_eq rf
  have hτ : τ = EvolutionSelected.rate F rf hstar := by
    change branchRate ha h1 hf hB (l*k) = _
    rw [hκ]
    rfl
  have hf' : EvolutionComparison.Bounds F (physical rf) (EvolutionSelected.rate F rf hstar)
      Q D.h T c ε (fun t => generator F ha h1 (C.κ t) (C.B t)) := by
    rw [←hp,←hτ]
    exact frozen
  have hA := GraphEnergy.generator_continuousOn F ha h1 C.positiveκ C.contκ
    C.nonnegativeB C.contB
  refine EvolutionSelected.middle (q := 1) (ε := ε) (D := D) (C := C) hr' w.join ht ⟨hkm,hk.2⟩ hdis hd
    (by simpa using frozen.cap : c ≤ Q^1) hg hx hX ?_ ?_
  · exact ⟨w.time,hr,hf'.coeff,hf'.err,hf'.small.trans (by norm_num),
      hA.mono (Icc_subset_Icc_left w.join.1),hf'.late w.time,hf'.frozen r₀ hr⟩
  · intro hgrowth t ht
    rw [pow_one]
    exact hf'.group hgrowth t ht

/-- All frequencies at a single scale. The two bounds overlap at k=7/2;
both are asserted there. The weight amplitude is arbitrary and positive. -/
def AtScale (ha : 0 < α) (h1 : α < 1) (hf : Thin α F) (L l Z C : ℝ) : Prop :=
  let μ := (L^40)⁻¹
  let Q := scaleQ L
  ∀ c₀ ∈ Ioc (0:ℝ) 1,
    let T := c₀*L/(l*μ)
    ∀ a CΛ : ℝ, ∀ lam B : ℝ → ℝ, ∀ w : Slab a T Q CΛ l lam B,
      (∀ k : ℝ, ∀ hk : k ∈ Ioc 0 (7/2),
        ∀ r₀ > 0, ∀ I ≥ 0, ∀ J ≥ 0, ∀ g : ℝ → Pair F,
          AEStronglyMeasurable g (volume.restrict (Icc a 0)) →
          (∀ᵐ t, t ∈ Icc a (-T) → ‖g t‖ ≤ I) → Source (l*k) (l*μ) r₀ T J g →
          Estimate ha h1 hf w hk.1 μ r₀ (budget Z k μ L) I J g) ∧
      ∀ k ≥ (7:ℝ)/2, ∃ Φ,
        GraphAC.Propagator (fun t => generator F ha h1 (lam t*k) (B t)) a 0 Φ ∧
        (∀ u ∈ Icc (-T) 0, ∀ s ∈ Icc u 0, ‖Φ s u‖ ≤ C) ∧
        (∀ u ∈ Icc a 0, ∀ s ∈ Icc u 0, ‖Φ s u‖ ≤ Q^CΛ)

/-- The selected direction itself is unique. In the early projection
case the positive-phase ground state removes any complex scalar freedom. -/
theorem Estimate.unique (w : Slab a T Q CΛ l lam B) (hk : 0 < k)
    (v : Estimate ha h1 hf w hk μ r₀ c I J g) :
    let C := w.coeff hk
    let D := parameters F ha h1 hf C w.join (Q^(-cutoff α CΛ)) μ l (lam (-T))
    let re := freeze ha h1 C w.join
    let rf := freeze ha h1 C (right_mem_Icc.mpr w.start_neg.le)
    let tag := Data F re rf (critical ha h1 hf (B 0))
    let sel y := Selected F ha h1 C (-T) y (D.branch k) g
    ∃ y X, tag y (D.branch k) ∧ sel y X ∧ ∀ z V,
      tag z (D.branch k) → sel z V → z = y ∧ EqOn X V (Icc a 0) := by
  intro C D re rf tag sel
  obtain ⟨y,X,hy,hX,hu⟩ := v.1
  refine ⟨y,X,hy,hX,?_⟩
  intro z V hz hV
  have he : z = y := by
    change tag y (D.branch k) at hy
    unfold Exceptional.Parameters.branch at hy hz
    split at hy
    next h =>
      rw [ite_eq_left h] at hz
      exact (show z = 0 from hz).trans (show y = 0 from hy).symm
    next h =>
      rw [ite_eq_right h] at hz
      split at hy
      next h' =>
        rw [ite_eq_left h'] at hz
        exact (show z = GraphEndpoint.decay F rf (critical ha h1 hf (B 0)) from hz).trans
          (show y = GraphEndpoint.decay F rf (critical ha h1 hf (B 0)) from hy).symm
      next h' =>
        rw [ite_eq_right h'] at hz
        obtain ⟨u,hu,e⟩ := hy
        obtain ⟨u',hu',e'⟩ := hz
        have hlt : re.κ < critical ha h1 hf (B (-T)) :=
          lt_of_not_ge (fun hh => h (Or.inr (Or.inr hh)))
        have hm := (critical_spec ha h1 hf re.hB).left re.κ ⟨re.hk,hlt⟩
        change WeightedBlock.m F (Dispersion.input re.hα re.h1 re.hB re.κ) < 0 at hm
        rw [HyperplaneGrowth.input_eq] at hm
        obtain ⟨_,_,_,_,hbound⟩ := WeightedBlock.uniform_bounds ha h1
        have hb := hbound F (hf.small ha h1) re rfl
        have hd := hb.hd
        have hk' := re.hB
        have heq := FrozenGround.nonnegative_unique F re hb (hm.trans (by positivity))
          u' u hu'.unit hu.unit hu'.nonnegative hu.nonnegative hu'.eigen hu.eigen
        rw [e',heq,e]
  exact ⟨he,hu V (he ▸ hV)⟩

/-- A positive, strictly decreasing shear realizing the two slab
conditions. The frequency need not decrease strictly. -/
theorem slab_witness (hQ : 3 ≤ Q) (hl : 0 < l) (hl' : l ≤ Q)
    (hC : 3 ≤ CΛ) (hT : 0 ≤ T) (hT' : 3*T ≤ Q) :
    Slab (-Q) T Q CΛ l (fun _ => l) (fun t => (1-t)/Q^3) ∧
      ∀ t ∈ Icc (-Q) (0:ℝ), 0 < (1-t)/Q^3 := by
  have hp : 0 < Q := by linarith
  have hq : 1 ≤ Q := by linarith
  have hx : -Q < -(2*T) := by linarith
  have hv : 1 ≤ Q^3 := one_le_pow₀ hq
  have hp' (t : ℝ) (ht : t ∈ Icc (-Q) 0) : 0 < (1-t)/Q^3 :=
    div_pos (by linarith only [ht.2]) (by positivity)
  have hb (t : ℝ) (ht : t ∈ Icc (-Q) 0) : (1-t)/Q^3 ≤ 1/Q := by
    rw [div_le_div_iff₀ (by positivity) hp]
    have hi : 1-t ≤ Q^2 := by nlinarith only [hQ,ht.1]
    simpa [pow_succ] using mul_le_mul_of_nonneg_right hi hp.le
  refine ⟨⟨hT,hx,?_,hC,hl,rfl,fun t ht => (hp' t ht).le,⟨0,?_⟩,
    ⟨1,?_⟩,fun _ _ _ _ _ => le_rfl,?_,?_,?_⟩,hp'⟩
  · rw [abs_neg,abs_of_pos hp]
    exact le_self_pow₀ hq (by norm_num)
  · exact LipschitzOnWith.of_dist_le_mul (fun _ _ _ _ => by simp)
  · refine LipschitzOnWith.of_dist_le_mul (fun x _ y _ => ?_)
    rw [NNReal.coe_one,one_mul,Real.dist_eq,Real.dist_eq,← sub_div,
      show (1-x)-(1-y) = y-x by ring,abs_div,abs_of_pos (pow_pos hp _),abs_sub_comm]
    exact div_le_self (abs_nonneg _) hv
  · exact fun _ _ _ _ h => div_le_div_of_nonneg_right (sub_le_sub_left h _) (by positivity)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hd : HasDerivAt (fun t : ℝ => (1-t)/Q^3) (-(1/Q^3)) t := by
      simpa [neg_div] using ((hasDerivAt_id' t).const_sub (1:ℝ)).div_const (Q^3)
    rw [hd.deriv,deriv_const,abs_zero,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 1/Q^3),
      neg_neg]
    refine ⟨?_,le_rfl⟩
    have hu := (hb _ (Ioo_subset_Icc_self ht)).trans (one_div_le_one_div_of_le zero_lt_one hq)
    have hu' := one_div_le_one_div_of_le zero_lt_one hv
    have hh := Real.rpow_le_rpow_of_exponent_le hq
      ((by norm_num : (2:ℝ) ≤ 3).trans hC)
    rw [Real.rpow_two] at hh
    exact (by nlinarith : l + (1-t)/Q^3 + 0 + 1/Q^3 ≤ Q^2).trans hh
  · intro t ht
    rw [sub_self,abs_zero,zero_add]
    refine (hb t ⟨hx.le.trans ht.1,ht.2⟩).trans ?_
    rw [one_div,← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hq (by norm_num)

open scoped ENNReal

/-- Ordinary essential norm of the early source, with the restriction
made before taking the norm. -/
def earlyNorm (a T : ℝ) (g : ℝ → Pair F) :=
  (eLpNormEssSup g (volume.restrict (Icc a (-T)))).toReal

/-- Specialize to the actual n_I and n_J of the manuscript for every
essentially bounded source, with no assumptions on representatives. -/
theorem AtScale.of_memLp {Z C c₀ : ℝ} (u : AtScale ha h1 hf L l Z C)
    (hc₀ : c₀ ∈ Ioc 0 1) (hk : k ∈ Ioc 0 (7/2)) (hr : 0 < r₀) :
    let μ := (L^40)⁻¹
    let S := c₀*L/(l*μ)
    ∀ w : Slab a S (scaleQ L) CΛ l lam B,
      MemLp g ∞ (volume.restrict (Icc a 0)) →
      Estimate ha h1 hf w hk.1 μ r₀ (budget Z k μ L)
        (earlyNorm a S g) (EvolutionFrozen.sourceNorm (l*k) (l*μ) r₀ S g) g := by
  intro μ S w hg
  have hI := hg.mono_measure (Measure.restrict_mono (Icc_subset_Icc_right w.join.2) le_rfl)
  have hJ := hg.mono_measure (Measure.restrict_mono (Icc_subset_Icc_left w.join.1) le_rfl)
  have hfin := hI.eLpNorm_lt_top
  rw [eLpNorm_exponent_top hI.aestronglyMeasurable] at hfin
  have hv := (ae_restrict_iff' measurableSet_Icc).mp (EvolutionFrozen.ae_le_real hfin)
  have hμ : 0 ≤ μ := inv_nonneg.mpr (Even.pow_nonneg (show Even 40 from ⟨20,rfl⟩) _)
  have hs := EvolutionFrozen.source_of_memLp (mul_pos w.frequency hk.1)
    (mul_nonneg w.frequency.le hμ) hr hJ
  exact (u c₀ hc₀ a CΛ lam B w).1 k hk r₀ hr _ ENNReal.toReal_nonneg _
    ENNReal.toReal_nonneg g hg.aestronglyMeasurable hv hs

theorem tendsto_scale : Tendsto scaleQ atTop atTop :=
  Real.tendsto_exp_atTop.comp ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp
    Real.tendsto_log_atTop)

/-- Proposition 4.5 with the physical frequency of Lemma 2.11, the
strict selection law of Definition 4.3 and the two budgets in (ev:ck).
All polynomial exponents are explicit functions of α and CΛ. -/
theorem ev_E (ha : 0 < α) (h1 : α < 1) :
    ∃ e > 0, e ≤ 1/4 ∧ ∃ Z > 0,
      ∀ F : Front, ∀ hf : Thin α F, F.ε ≤ e → ∃ C ≥ 1,
        ∀ κ₂ c A, ∀ R : SpectralBounds.RateData α κ₂ (critical ha h1 hf 0) c A
          (branchRate ha h1 hf (le_refl 0)),
          ∀ᶠ L : ℝ in atTop, AtScale ha h1 hf L (R.frequency (L^40)⁻¹) Z C := by
  obtain ⟨e,he,he',Z,hZ,M,_,hcomp⟩ := EvolutionComparison.physical ha h1
  refine ⟨e,he,he',Z,hZ,?_⟩
  intro F hf hfront
  obtain ⟨C,hC,hhigh⟩ := EvolutionHigh.ev_E_high ha h1 hf
  refine ⟨C,hC,?_⟩
  intro κ₂ c A R
  let b := 3/4 * critical ha h1 hf 0
  have hb : 0 < b := mul_pos (by norm_num) (critical_spec ha h1 hf le_rfl).pos
  filter_upwards [hcomp F hf hfront κ₂ c A R, EvolutionDisjoint.at_scale ha h1,
    R.scaled_frequency, tendsto_scale.eventually (eventually_ge_atTop (threshold α b)),
    tendsto_scale.eventually (eventually_ge_atTop C)] with L hw hdis hl hQ hQ'
  let l := R.frequency (L^40)⁻¹
  have hp := hl.1
  have hlow : b ≤ l := hl.2.2.1
  intro c₀ hc₀ T a CΛ lam B w
  constructor
  · intro k hk r₀ hr I hI J hJ g hm he hj
    have hs : Icc (-(2*T)) 0 ⊆ Icc a 0 := Icc_subset_Icc_left w.start.le
    have hb' := right_mem_Icc.mpr w.start_neg.le
    have hB := w.nonnegative 0 hb'
    have hw' := hw k hk c₀ hc₀ lam B w.final (w.anti.mono hs)
      (fun t ht => w.nonnegative t (hs ht)) w.late (B 0) ⟨hB,le_rfl⟩
    apply finite hb hlow hQ w hk (by positivity) hr hI hJ hm he hj hw'
    exact hdis F hf (B 0) (B (-T)) l (lam (-T)) k hB
      (w.antiB w.join hb' w.join.2) hlow (w.late _ (w.join_late (left_mem_Icc.mpr w.join.2))) hk.1
  · intro k hk
    exact hhigh w.start_neg w.join hQ' w.large hk (hlow.trans_eq w.final.symm)
      w.nonnegative w.lip.choose_spec w.lipB.choose_spec w.anti w.antiB
      w.derivative w.late_shear

/-- Realize the thin front and the spectral branch in the statement. -/
theorem realized (ha : 0 < α) (h1 : α < 1) :
    ∃ Z > 0, ∃ F : Front, ∃ hf : Thin α F, ∃ C ≥ 1, ∃ κ₂ c A,
      ∃ R : SpectralBounds.RateData α κ₂ (critical ha h1 hf 0) c A
        (branchRate ha h1 hf (le_refl 0)),
        ∀ᶠ L : ℝ in atTop, AtScale ha h1 hf L (R.frequency (L^40)⁻¹) Z C := by
  obtain ⟨e,he,_,Z,hZ,hs⟩ := ev_E ha h1
  obtain ⟨F,hf,hF,κ₂,c,A,R⟩ := EvolutionFrozen.physical_inputs ha h1 he
  obtain ⟨C,hC,h⟩ := hs F hf hF
  exact ⟨Z,hZ,F,hf,C,hC,κ₂,c,A,R,h κ₂ c A R⟩

/-- For the very same selected frequencies, each sufficiently large
scale admits nontrivial coefficient paths for every allowed c₀ and CΛ.
The shear is strictly positive on the closed interval. -/
theorem eventually_slabs {κ₂ c' A : ℝ}
    (R : SpectralBounds.RateData α κ₂ (critical ha h1 hf 0) c' A
      (branchRate ha h1 hf (le_refl 0))) :
    ∀ᶠ L : ℝ in atTop,
      let μ := (L^40)⁻¹
      let l := R.frequency μ
      let Q := scaleQ L
      ∀ c₀ ∈ Ioc (0:ℝ) 1, ∀ CΛ ≥ (3:ℝ),
        let T := c₀*L/(l*μ)
        Slab (-Q) T Q CΛ l (fun _ => l) (fun t => (1-t)/Q^3) ∧
          ∀ t ∈ Icc (-Q) (0:ℝ), 0 < (1-t)/Q^3 := by
  let b := 3/4 * critical ha h1 hf 0
  have hb : 0 < b := mul_pos (by norm_num) (critical_spec ha h1 hf le_rfl).pos
  have hZ : 0 < 3/b := by positivity
  filter_upwards [R.scaled_frequency,eventually_ge_atTop (1:ℝ),
    tendsto_scale.eventually (eventually_ge_atTop (critical ha h1 hf 0)),
    tendsto_scale.eventually (eventually_ge_atTop 3),EvolutionComparison.budget_scale hZ]
    with L hw hL hl hQ hbudget
  intro μ l Q c₀ hc CΛ hC T
  have hl₀ : b ≤ l := hw.2.2.1
  have hl' := hb.trans_le hl₀
  have hμ : 0 < μ := inv_pos.mpr (pow_pos hw.1 40)
  have hμ' : μ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL)
  have hz : 3 ≤ 3/b*l := (div_mul_cancel₀ 3 hb.ne').symm.le.trans
    (mul_le_mul_of_nonneg_left hl₀ hZ.le)
  have ht := EvolutionComparison.duration_le hZ hl' hz hL hμ hμ' hc.2 1
  have hT : 0 ≤ T := (div_pos (mul_pos hc.1 hw.1) (mul_pos hl' hμ)).le
  exact slab_witness hQ hl' (hw.2.2.2.1.le.trans hl) hC hT (ht.trans (hbudget 1))

end Gsqg.EvolutionPhysical

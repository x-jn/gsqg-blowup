module

public import Gsqg.LateSynthesis
public import Gsqg.LateOfRaw
public import Gsqg.SlowProfile

@[expose] public section

/-!
# Time regularity and sharp profile bounds for the correction (st:z)

The graph equation is differentiated at each nonzero signed frequency.
Its majorant retains a factor of |k| on the scalar source. A common
integrable bound then gives the derivative of the mixed inverse transform,
including one-sided endpoint derivatives. The separate spatial estimates
use the projected windows, without a loss of the full jet comparison constant.
-/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Gsqg.GraphFront ENNReal ComplexConjugate
namespace Gsqg.LateTime

open Weighted (Front both)
open VerticalJet (Jet coord domain prodCLM)
open Mixed (mixed)
open LateSpace (Space Params raw J)
open LateSynthesis (U row synthesis wave radiusOK)
open LateContraction (jet jet_mass jet_nonneg jet_point Resolves)
open GraphFront (graphOperator kernel graphOperator_zero)
open GraphExistence (generator_apply norm_convolveJet Window)
open GraphDuhamel (constant)
open StripLinearSplit (denom val SourceJets)
open StripLinearLow (Raw second slot)
open StarProduct (synth)
open SourceCutoff (massCost Mass)
open EvolutionPhysical (Slab)

set_option maxRecDepth 4000
set_option maxHeartbeats 350000

variable {F : Front} {p : Params}

section SpaceBounds
variable (z : Space F p) (i : Fin 2) {s : ℝ}

def distCost (z : Space F p) (k : ℝ) := massCost (fun ξ => jet z 0 ξ + jet z 1 ξ) k

theorem jet_le (k : ℝ) : jet z i k ≤ jet z 0 k + jet z 1 k := by
  fin_cases i
  · exact le_add_of_nonneg_right (jet_nonneg z _ _)
  exact le_add_of_nonneg_left (jet_nonneg z _ _)

private theorem reindex_norm {D E : Set ℝ} [CompactSpace D] [CompactSpace E]
    (h : D = E) (u : Jet D 1) (j : Fin 2) :
    ‖coord E 1 j (SlowProjection.reindex h 1 u)‖ = ‖coord D 1 j u‖ := by
  subst E; rfl

theorem project (hs : s ∈ Icc p.a 0) (k : ℝ) :
    (1+|k|)*‖coord (domain F.ε) 1 i (row z s k)‖ ≤ (p.deriv i).d s * distCost z k := by
  have hr := (p.radius s ⟨p.ha.1.trans hs.1,hs.2⟩).1
  have h := (le_mul_of_one_le_left (show 0 ≤ val i (raw z k s) from norm_nonneg _)
    (Real.one_le_exp (mul_nonneg hr (abs_nonneg k)))).trans (jet_point z i k hs)
  have he : ‖coord (domain F.ε) 1 i (row z s k)‖ = val i (raw z k s) :=
    reindex_norm (SlowProjection.both_eq F) (raw z k s) i
  rw [he,distCost,massCost,mul_left_comm ((p.deriv i).d s)]
  exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left (jet_le z i k)
    (p.w.denom_pos _ _).le)) (by positivity)

theorem coordinate_estimate (hs : s ∈ Icc p.a 0) (x : ℝ) (n : ℕ) (hn : n ≤ 1) :
    ‖coord (domain F.ε) 1 i (synthesis z n s x)‖ ≤ (p.deriv i).d s * ‖z‖ := by
  have hp (k : ℝ) : |k| ^ n ≤ 1 + |k| := by
    interval_cases n
    · simp [abs_nonneg]
    · simp
  have hi : Integrable (wave z n s x) mixed := by
    refine (((jet_mass z).summable.const_mul ((p.deriv 0).d s)).add
      ((jet_mass z).summable.const_mul ((p.deriv 1).d s))).mono'
      (LateSynthesis.wave_meas ..) (Eventually.of_forall fun k => ?_)
    rw [LateSynthesis.wave_norm]
    refine (mul_le_mul_of_nonneg_right (hp k) (norm_nonneg _)).trans ?_
    rw [VerticalJet.norm_eq_sum,Fin.sum_univ_two,mul_add]
    exact add_le_add (project z 0 hs k) (project z 1 hs k)
  rw [synthesis,← (coord (domain F.ε) 1 i).integral_comp_comm hi]
  refine (norm_integral_le_of_norm_le ((jet_mass z).summable.const_mul ((p.deriv i).d s))
    (Eventually.of_forall ?_)).trans ?_
  · intro k
    rw [wave,map_smul,norm_smul,SlowSynthesis.factor_norm]
    exact (mul_le_mul_of_nonneg_right (hp k) (norm_nonneg _)).trans (project z i hs k)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (jet_mass z).price (p.w.denom_pos _ _).le

def ordinate (z : Space F p) (s x y : ℝ) :=
  (GraphIncrement.profile (synth mixed (row z s) x) y).re

theorem ordinate_bound (hs : s ∈ Icc p.a 0) (x : ℝ)
    {y : ℝ} (hy : y ∈ LevelGraph.bands F.ε) :
    |ordinate z s x y| ≤ (p.deriv 0).d s * ‖z‖ := by
  rw [← LevelVelocity.domain_eq] at hy
  rw [ordinate,GraphIncrement.profile,Compactness.rep_of_mem _ hy,← LateSynthesis.synthesis_zero]
  exact (Complex.abs_re_le_norm _).trans
    ((ContinuousMap.norm_coe_le_norm _ _).trans (coordinate_estimate z 0 hs x 0 zero_le_one))

open SlowProfile (get get_mem get_eq)

theorem ordinate_eq (s x y : ℝ) :
    ordinate z s x y = get (domain F.ε) 1 0 y (synthesis z 0 s x) := by
  rw [get_eq,VerticalJet.component_eq _ _ zero_le_one,LateSynthesis.synthesis_zero]
  rfl

theorem horizontal (hs : s ∈ Icc p.a 0) (x : ℝ) {r : ℝ} (hr : radiusOK p r)
    {y : ℝ} (hy : y ∈ LevelGraph.bands F.ε) :
    |deriv (fun u => ordinate z s u y) x| ≤ (p.deriv 0).d s * ‖z‖ := by
  rw [← LevelVelocity.domain_eq] at hy
  have hx := (get (domain F.ε) 1 0 y).hasFDerivAt.comp_hasDerivAt x
    (LateSynthesis.horizontal_deriv z hr 0 s x)
  have hd : HasDerivAt (fun u => ordinate z s u y)
      (get (domain F.ε) 1 0 y (synthesis z 1 s x)) x := by
    simp_rw [ordinate_eq]; exact hx
  rw [hd.deriv,get_mem hy,VerticalJet.component_eq _ _ zero_le_one]
  exact (Complex.abs_re_le_norm _).trans
    ((ContinuousMap.norm_coe_le_norm _ _).trans (coordinate_estimate z 0 hs x 1 le_rfl))

theorem vertical (hs : s ∈ Icc p.a 0) (x : ℝ)
    {y : ℝ} (hy : y ∈ LevelGraph.bands F.ε) :
    ∃ v, HasDerivWithinAt (ordinate z s x) v (LevelGraph.bands F.ε) y ∧
      |v| ≤ (p.deriv 1).d s * ‖z‖ := by
  rw [← LevelVelocity.domain_eq] at hy ⊢
  have hl : VerticalJet.LocalPieces (domain F.ε) :=
    SlowProjection.both_eq F ▸ GraphFront.both_local F
  refine ⟨get (domain F.ε) 1 1 y (synthesis z 0 s x),?_,?_⟩
  · have he : ordinate z s x = fun t => get (domain F.ε) 1 0 t (synthesis z 0 s x) :=
      funext (ordinate_eq z s x)
    rw [he]
    exact SlowProfile.get_deriv hl zero_lt_one _ hy
  rw [get_mem hy,VerticalJet.component_eq _ _ (le_refl 1)]
  exact (Complex.abs_re_le_norm _).trans
    ((ContinuousMap.norm_coe_le_norm _ _).trans (coordinate_estimate z 1 hs x 0 zero_le_one))

def spectralCost (p : Params) (s l : ℝ) :=
  (1+l) * ((p.deriv 0).d s + (p.deriv 1).d s)

theorem spectralCost_nonneg (p : Params) (s : ℝ) {l : ℝ} (hl : 0 ≤ l) :
    0 ≤ spectralCost p s l :=
  mul_nonneg (by positivity) (add_nonneg (p.w.denom_pos _ _).le (p.w.denom_pos _ _).le)

/-- The mass required for admissibility in ComparisonProfiles.Late. -/
theorem spectral (hs : s ∈ Icc p.a 0) {l : ℝ} (hl : 0 ≤ l) :
    AnalyticGraph.mass mixed 1 0 l (row z s) ≤
      ENNReal.ofReal (spectralCost p s l * ‖z‖) := by
  have hp := spectralCost_nonneg p s hl
  have hnn (k : ℝ) : 0 ≤ spectralCost p s l * distCost z k :=
    mul_nonneg hp (mul_nonneg (by positivity) ((jet_mass z).pos k))
  have hi : Integrable (fun k => spectralCost p s l * distCost z k) mixed :=
    (jet_mass z).summable.const_mul _
  have he : (∫ k, spectralCost p s l * distCost z k ∂mixed) ≤ spectralCost p s l * ‖z‖ := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (jet_mass z).price hp
  apply le_trans _ (ENNReal.ofReal_le_ofReal he)
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hnn)]
  apply lintegral_mono
  intro k
  simp only [Wiener.joint,Wiener.analytic,zero_mul,Real.exp_zero,ENNReal.ofReal_one,
    one_mul,pow_one,Wiener.horizontal]
  have ha : 1 + ENNReal.ofReal (l*|k|) = ENNReal.ofReal (1+l*|k|) := by
    rw [ENNReal.ofReal_add zero_le_one (mul_nonneg hl (abs_nonneg _)),ENNReal.ofReal_one]
  rw [← ofReal_norm,ha,← ENNReal.ofReal_mul (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hk : 1+l*|k| ≤ (1+l)*(1+|k|) := by
    nlinarith only [hl,abs_nonneg k]
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_right hk (norm_nonneg _)).trans ?_
  rw [spectralCost,mul_assoc,mul_assoc,add_mul ((p.deriv 0).d s),VerticalJet.norm_eq_sum,
    Fin.sum_univ_two,mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add (project z 0 hs k) (project z 1 hs k))
    (by positivity)

end SpaceBounds

section Evolution

variable {α k a b T Q CΛ l μ : ℝ} {lam B κ : ℝ → ℝ}
    {ha : 0 < α} {h1 : α < 1} {hf : CriticalBand.Thin α F}
    {u N : ℝ → J F} {w : ℝ → ℂ}

def response (ha : 0 < α) (h1 : α < 1) (k : ℝ) (lam B : ℝ → ℝ)
    (u N : ℝ → J F) (t : ℝ) :=
  if k = 0 then 0 else
  (if 0 < k then graphOperator F ha h1 1 (lam t*|k|) (B t) (u t)
   else -graphOperator F ha h1 1 (lam t*|k|) (B t) (u t)) +
    (Complex.I * ((lam t * k : ℝ) : ℂ)) • N t

theorem positive (s : Slab a T Q CΛ l lam B) {t : ℝ} (ht : t ∈ Icc a 0) :
    0 < lam t :=
  s.final_pos.trans_le (s.anti ht (right_mem_Icc.mpr s.start_neg.le) ht.2)

theorem operator_cont (ha : 0 < α) (h1 : α < 1) (s : Slab a T Q CΛ l lam B)
    (hk : 0 < k) : ContinuousOn (fun t => graphOperator F ha h1 1 (lam t*k) (B t))
      (Icc a 0) := by
  have hc := s.lip.choose_spec.continuousOn.mul (continuousOn_const (c := k))
  exact GraphExistence.generator_continuousOn (GraphFront.both_local F)
    (prodCLM (both F) 1 (GraphFront.profile F 1))
    (GraphExistence.flat_prod (GraphFront.profile_flat F 1)) hc
    (GraphFront.kernel_continuousOn ha h1 (fun t ht => mul_pos (positive s ht) hk) hc)
    ((prodCLM (both F) 1).continuous.comp_continuousOn
      ((GraphFront.field_continuous F 1 ha h1).comp_continuousOn s.lipB.choose_spec.continuousOn))

theorem response_cont (ha : 0 < α) (h1 : α < 1) (s : Slab a T Q CΛ l lam B)
    (k : ℝ) (hu : ContinuousOn u (Icc a 0)) (hN : ContinuousOn N (Icc a 0)) :
    ContinuousOn (response ha h1 k lam B u N) (Icc a 0) := by
  unfold response
  by_cases hk : k = 0
  · simpa only [hk,ite_true] using
      (continuousOn_const (s := Icc a 0) (c := (0 : J F)))
  have he := (operator_cont ha h1 s (abs_pos.mpr hk)).clm_apply hu
  have hc : ContinuousOn (fun t => Complex.I * ((lam t*k:ℝ):ℂ)) (Icc a 0) :=
    continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
      (s.lip.choose_spec.continuousOn.mul continuousOn_const))
  by_cases h : 0 < k
  · simp only [ite_eq_right hk,ite_eq_left h]
    exact he.add (hc.smul hN)
  simp only [ite_eq_right hk,ite_eq_right h]
  exact he.neg.add (hc.smul hN)

theorem graph_deriv (s : Slab a T Q CΛ l lam B) (hk : 0 < k)
    (hN : ContinuousOn N (Icc a 0))
    (hu : GraphFront.Solution F 1 ha h1 (fun t => lam t*k) B N a 0 a (u a) u)
    {t : ℝ} (ht : t ∈ Icc a 0) :
    HasDerivWithinAt u (graphOperator F ha h1 1 (lam t*k) (B t) (u t) +
      (Complex.I * ((lam t*k:ℝ):ℂ)) • N t) (Icc a 0) t := by
  let A t := graphOperator F ha h1 1 (lam t*k) (B t)
  let g t := (Complex.I * ((lam t*k:ℝ):ℂ)) • N t
  have hA : ContinuousOn A (Icc a 0) := operator_cont ha h1 s hk
  have hg : ContinuousOn g (Icc a 0) :=
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
      (s.lip.choose_spec.continuousOn.mul continuousOn_const))).smul hN
  have hstart := left_mem_Icc.mpr s.start_neg.le
  have hm := (GraphExistence.solves_iff_mild (u := u) (x := u a) hA
    (hg.intervalIntegrable_of_Icc s.start_neg.le) hstart).mp hu
  have h := (hA.clm_apply hm.1).add hg
  have hi := (h.mono (uIcc_subset_Icc hstart ht)).intervalIntegrable (μ := volume)
  have : Fact (t ∈ Icc a 0) := ⟨ht⟩
  let : SecondCountableTopologyEither ℝ (J F) := ⟨Or.inl inferInstance⟩
  have hd : HasDerivWithinAt (fun v => u a + ∫ r in a..v, A r (u r) + g r)
      (A t (u t) + g t) (Icc a 0) t :=
    (intervalIntegral.integral_hasDerivWithinAt_right hi
      (h.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (h t ht)).const_add _
  exact hd.congr_of_mem hm.2 ht

def merged (N : ℝ → J F) (w : ℝ → ℂ) : ℝ → J F := N + fun t => constant F (w t)

/-- Conjugation in the negative-frequency branch changes the sign of
the generator as well as that of the imaginary scalar. -/
theorem selected_deriv (s : Slab a T Q CΛ l lam B) (hk : k ≠ 0)
    (hN : ContinuousOn (merged N w) (Icc a 0))
    (hu : Resolves ha h1 hf s hk μ N w u) {t : ℝ} (ht : t ∈ Icc a 0) :
    HasDerivWithinAt u (response ha h1 k lam B u (merged N w) t) (Icc a 0) t := by
  obtain ⟨x,_,hg⟩ := hu
  have hp := abs_pos.mpr hk
  unfold response
  rw [ite_eq_right hk]
  split
  next hk' =>
    rw [ite_eq_left hk'] at hg
    obtain ⟨g,he⟩ := hg
    have hd := graph_deriv s hp hN (StripLinearHigh.graph_solution ha h1 hf s hp μ x g) ht
    have hs : Complex.I * ((lam t*k:ℝ):ℂ) = Complex.I * ((lam t*|k|:ℝ):ℂ) := by rw [abs_of_pos hk']
    rw [he ht,hs]
    exact hd.congr_of_mem he ht
  next hk' =>
    rw [ite_eq_right hk'] at hg
    obtain ⟨g,he⟩ := hg
    have hm (v : ℝ) :
        merged (StripLinearHigh.reflect N) (StripLinearHigh.scalar w) v =
        GraphNegative.jet (both F) 1 (merged N w v) := by
      rw [merged,merged,Pi.add_apply,Pi.add_apply,map_add,StripLinearHigh.constant_jet]
      rfl
    have hc : ContinuousOn (merged (StripLinearHigh.reflect N) (StripLinearHigh.scalar w))
        (Icc a 0) := by
      rw [funext hm]
      exact (GraphNegative.jet (both F) 1).continuous.comp_continuousOn hN
    let r : WeightedBlock.Regime := ⟨α,lam t*|k|,B t,ha,h1,mul_pos (positive s ht) hp,
      s.nonnegative _ ht⟩
    let v := StripLinearHigh.graph ha h1 hf s hp μ x g
    have hd : HasDerivWithinAt v (graphOperator F ha h1 1 (lam t*|k|) (B t) (v t) +
        (Complex.I * ((lam t*|k|:ℝ):ℂ)) • merged (StripLinearHigh.reflect N)
          (StripLinearHigh.scalar w) t) (Icc a 0) t :=
      graph_deriv s hp hc (StripLinearHigh.graph_solution ha h1 hf s hp μ x g) ht
    have hx := (GraphNegative.jet (both F) 1).hasFDerivAt.comp_hasDerivWithinAt t hd
    rw [map_add,GraphNegative.jet_smul,hm,GraphNegative.jet_involutive,
      map_mul,Complex.conj_I,Complex.conj_ofReal] at hx
    have hop : GraphNegative.jet (both F) 1 (graphOperator F ha h1 1 (lam t*|k|) (B t) (v t)) =
        -graphOperator F ha h1 1 (lam t*|k|) (B t) (GraphNegative.jet (both F) 1 (v t)) :=
      GraphNegative.jet_operator F 1 r (v t)
    have hi : -Complex.I * ((lam t * |k|:ℝ):ℂ) = Complex.I * ((lam t*k:ℝ):ℂ) := by
      rw [abs_of_nonpos (le_of_not_gt hk'),mul_neg,Complex.ofReal_neg,neg_mul,mul_neg,neg_neg]
    rw [hop,hi] at hx
    rw [he ht]
    exact hx.congr_of_mem he ht

end Evolution

section Linear
variable {α κ B D L : ℝ} (F : Front) (ha : 0 < α) (h1 : α < 1)

def kernelCost := volume.real (both F) * ‖prodCLM (both F) 1 (GraphFront.profile F 1)‖ *
  FrozenKernel.g α

theorem kernelCost_nonneg (F : Front) {α : ℝ} (h1 : α < 1) : 0 ≤ kernelCost (α := α) F :=
  mul_nonneg (by positivity) (FrozenKernel.g_pos h1).le

def fieldCost (B : ℝ) := ‖prodCLM (both F) 1 (GraphFront.field F 1 ha h1 B)‖

private theorem factor_identity (hk : 0 < κ) (α g P D u : ℝ) :
    κ * (P * (g * κ^(α-1)) * u + D*u) = (P*g*κ^α + D*κ)*u := by
  rw [Real.rpow_sub_one hk.ne']
  field_simp

set_option maxHeartbeats 450000 in
theorem graph_bound (hk : 0 < κ)
    (hd : fieldCost F ha h1 B ≤ D) (u : J F) :
    ‖graphOperator F ha h1 1 κ B u‖ ≤
      (kernelCost (α := α) F * κ ^ α + D*κ) * ‖u‖ := by
  let P := prodCLM (both F) 1 (GraphFront.profile F 1)
  let Y := prodCLM (both F) 1 (GraphFront.field F 1 ha h1 B)
  let K := (kernel ha h1 κ).restrict Window
  let A := GraphExistence.convolveJetCLM (GraphFront.both_local F) P
    (GraphExistence.flat_prod (GraphFront.profile_flat F 1))
  have hK : ‖K‖ ≤ FrozenKernel.g α * κ ^ (α-1) := by
    have hg := FrozenKernel.g_pos h1
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro v
    change ‖kernel ha h1 κ v‖ ≤ _
    rw [GraphFront.kernel_apply ha h1 hk.le,Complex.norm_real,Real.norm_eq_abs]
    exact FrozenKernel.G_high ha h1 hk _
  have hc : ‖A K u‖ ≤ volume.real (both F) * ‖P‖ *
      (FrozenKernel.g α * κ ^ (α-1)) * ‖u‖ :=
    (norm_convolveJet (GraphFront.both_local F) P
      (GraphExistence.flat_prod (GraphFront.profile_flat F 1)) K u).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK (by positivity)) (norm_nonneg _))
  rw [graphOperator,generator_apply,norm_smul,norm_mul,Complex.norm_I,one_mul,
    Complex.norm_real,Real.norm_of_nonneg hk.le]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le (A K u) (Y u)).trans
    (add_le_add hc (Y.le_of_opNorm_le hd _))) hk.le).trans_eq ?_
  exact factor_identity hk α (FrozenKernel.g α) (volume.real (both F)*‖P‖) D ‖u‖

theorem sublinear (ha : 0 < α) (h1 : α < 1) (hk : 0 < κ) :
    κ ^ α ≤ 1 + κ := by
  rcases le_total κ 1 with h|h
  · exact (Real.rpow_le_one hk.le h ha.le).trans (le_add_of_nonneg_right hk.le)
  exact (Real.rpow_le_rpow_of_exponent_le h h1.le).trans
    (by rw [Real.rpow_one]; exact le_add_of_nonneg_left zero_le_one)

set_option maxHeartbeats 700000 in
theorem linear_control {a T Q CΛ l : ℝ} {lam B : ℝ → ℝ} (s : Slab a T Q CΛ l lam B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a 0, ∀ k : ℝ, k ≠ 0 → ∀ u : J F,
      ‖graphOperator F ha h1 1 (lam t*|k|) (B t) u‖ ≤ C * ((1+|k|)*‖u‖) := by
  have hb := (GraphFront.field_continuous F 1 ha h1).comp_continuousOn s.lipB.choose_spec.continuousOn
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hb
  obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn s.lip.choose_spec.continuousOn
  let H := (2^((1:ℕ)+1)-1:ℝ) * |D|
  have hh : 0 ≤ H := mul_nonneg (by norm_num) (abs_nonneg _)
  let g := kernelCost (α := α) F
  have hg : 0 ≤ g := kernelCost_nonneg F h1
  refine ⟨(g + H)*(1+|R|),by positivity,?_⟩
  intro t ht k hk u
  have hp := mul_pos (positive s ht) (abs_pos.mpr hk)
  have hlam := (Real.le_norm_self _).trans ((hR _ ht).trans (le_abs_self _))
  have hq : 1 + lam t*|k| ≤ (1+|R|)*(1+|k|) := by
    nlinarith only [mul_le_mul_of_nonneg_right hlam (abs_nonneg k),abs_nonneg k,abs_nonneg R]
  have hd : fieldCost F ha h1 (B t) ≤ H := by
    apply ContinuousLinearMap.opNorm_le_bound _ hh
    intro x
    exact (VerticalJet.norm_prodCLM_le (both F) 1 (GraphFront.field F 1 ha h1 (B t)) x).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((hD t ht).trans (le_abs_self _)) (by norm_num)) (norm_nonneg _))
  refine (graph_bound F ha h1 hp hd u).trans ?_
  rw [← mul_assoc _ (1+|k|)]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [mul_assoc (g + H),add_mul g]
  exact add_le_add (mul_le_mul_of_nonneg_left ((sublinear ha h1 hp).trans hq) hg)
    (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left zero_le_one).trans hq) hh)

end Linear

section Source

variable {L k R A v v₀ v₁ w lam : ℝ} {N : J F} {c : ℂ}

/-- In the first window the scalar weight already includes λ|k|.
In the second it is min(1,|k|). Both absorb the possible singularity. -/
theorem source_aux (hl : 0 ≤ lam) (hL : 1 ≤ L) (hu : lam ≤ L)
    {b : ℝ} (hb : lam*|k| ≤ L*(1+|k|)*b)
    (hN : ‖N‖ + b * ‖c‖ ≤ A) :
    ‖(Complex.I * ((lam*k:ℝ):ℂ)) • (N + constant F c)‖ ≤ L * ((1+|k|)*A) := by
  have hp := zero_le_one.trans hL
  rw [norm_smul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_mul,abs_of_nonneg hl]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans_eq
    (congrArg (‖N‖ + ·) (GraphDuhamel.constant_norm (F := F) c))) (by positivity)).trans ?_
  rw [← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hN (by positivity))
  rw [mul_add,mul_add,← mul_assoc (L*(1+|k|))]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul hu (le_add_of_nonneg_left zero_le_one) (abs_nonneg _) hp) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

theorem source_floor (hl : 0 ≤ lam) (hu : lam ≤ L) (k : ℝ) :
    lam*|k| ≤ L*(1+|k|)*min 1 |k| := by
  rw [mul_assoc]
  refine mul_le_mul hu ?_ (abs_nonneg _) (hl.trans hu)
  rcases le_total 1 |k| with h|h
  · rw [min_eq_left h,mul_one]; exact le_add_of_nonneg_left zero_le_one
  rw [min_eq_right h]
  exact le_mul_of_one_le_left (abs_nonneg _) (le_add_of_nonneg_right (abs_nonneg _))

def slotWeight (p : Params) (δ : ℝ) (i : ℕ) (t : ℝ) :=
  second p.T p.h p.r₀ p.ω δ t * slot p.Q p.μ p.T p.h p.r₀ p.n₇ i t

theorem slotBound (p : Params) (δ : ℝ) (i : ℕ) :
    ∃ A, ∀ t ∈ Icc (-p.T) 0, slotWeight p δ i t ≤ A := by
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((StripLinearLow.second_continuous p.T p.h p.r₀ p.ω δ).mul
      (StripLinearLow.slot_continuous p.Q p.μ p.T p.h p.w.amp p.n₇ i).continuousOn)
  exact ⟨A,fun t ht => (Real.le_norm_self _).trans (hA t ht)⟩

variable {δ l CΛ : ℝ} {stretch B : ℝ → ℝ}

theorem late_value {N : ℝ → J F} {c : ℝ → ℂ} {t : ℝ} (ht : t ∈ Icc (-p.T) 0)
    (hρ : 0 ≤ p.ρ t)
    (hs : SourceJets p.Q p.μ p.T p.h p.r₀ p.ω δ |k| v₀ v₁ p.n₇ p.ρ N c)
    (h₀ : slotWeight p δ 0 t ≤ A) (h₁ : slotWeight p δ 1 t ≤ A) :
    ‖N t‖ + min 1 |k| * ‖c t‖ ≤ A * (v₀ + v₁) := by
  have he := Real.one_le_exp (mul_nonneg hρ (abs_nonneg k))
  have h₀' : val 0 (N t) + min 1 |k| * ‖c t‖ ≤ A * v₀ := by
    refine (le_mul_of_one_le_left ?_ he).trans
      ((hs.bound₀ t ht).trans (mul_le_mul_of_nonneg_right h₀ hs.zero))
    exact add_nonneg (norm_nonneg _) (mul_nonneg (le_min zero_le_one (abs_nonneg _)) (norm_nonneg _))
  have h₁' : val 1 (N t) ≤ A * v₁ :=
    (le_mul_of_one_le_left (norm_nonneg _) he).trans
      ((hs.bound₁ t ht).trans (mul_le_mul_of_nonneg_right h₁ hs.first))
  rw [VerticalJet.norm_eq_sum,Fin.sum_univ_two,add_right_comm,mul_add]
  exact add_le_add h₀' h₁'

theorem source_control (s : Slab p.a p.T p.Q CΛ l stretch B) (F : Front) (δ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k v v₀ v₁ w, ∀ N : ℝ → J F, ∀ c : ℝ → ℂ,
      Raw p.Q p.μ p.a p.T p.h p.r₀ p.ω δ |k| v w stretch p.ρ N c →
      SourceJets p.Q p.μ p.T p.h p.r₀ p.ω δ |k| v₀ v₁ p.n₇ p.ρ N c →
      ∀ t ∈ Icc p.a 0, ‖(Complex.I * ((stretch t*k:ℝ):ℂ)) • merged N c t‖ ≤
        C * ((1+|k|)*(v₀+v₁+w)) := by
  obtain ⟨A,hA⟩ := slotBound p δ 0
  obtain ⟨D,hD⟩ := slotBound p δ 1
  obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn s.lip.choose_spec.continuousOn
  let L := max 1 R
  let G := max p.ω (max A D)
  have hL : 1 ≤ L := le_max_left _ _
  have hG : 0 < G := p.w.omega.trans_le (le_max_left _ _)
  have hL' := zero_le_one.trans hL
  refine ⟨L*G,mul_nonneg hL' hG.le,?_⟩
  intro k x x₀ x₁ y P c hr hs t ht
  have hu := (Real.le_norm_self _).trans ((hR t ht).trans (le_max_right 1 R))
  have hl := (positive s ht).le
  have hρ := (p.radius _ ⟨p.ha.1.trans ht.1,ht.2⟩).1
  rw [merged,Pi.add_apply,mul_assoc L,mul_left_comm G]
  rcases le_total (-p.T) t with he|he
  · have ht' : t ∈ Icc (-p.T) 0 := ⟨he,ht.2⟩
    refine source_aux hl hL hu (source_floor hl hu k) ?_
    exact (late_value ht' hρ hs ((hA t ht').trans
      ((le_max_left _ _).trans (le_max_right _ _))) ((hD t ht').trans
      ((le_max_right _ _).trans (le_max_right _ _)))).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hr.early) hG.le)
  have h₁ := one_le_mul_of_one_le_of_one_le hL
    (le_add_of_nonneg_right (abs_nonneg k))
  refine source_aux hl hL hu (le_mul_of_one_le_left (mul_nonneg hl (abs_nonneg k)) h₁) ?_
  refine (le_mul_of_one_le_left (by positivity) (Real.one_le_exp (mul_nonneg hρ (abs_nonneg k)))).trans
    ((hr.first t ⟨ht.1,he⟩).trans ?_)
  exact mul_le_mul (le_max_left _ _) (le_add_of_nonneg_left (add_nonneg hs.zero hs.first))
    hr.early hG.le

end Source

section Integral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P D : ℝ → ℝ → E} {a t : ℝ} {b : ℝ → ℝ}

/-- No measurability in frequency is assumed for the derivative. It is a
limit of difference quotients, also at the two endpoints. -/
theorem derivative_meas (ha : a < 0) (ht : t ∈ Icc a 0)
    (hP : ∀ s, Integrable (P s) mixed)
    (hd : ∀ᵐ k ∂mixed, HasDerivWithinAt (P · k) (D t k) (Icc a 0) t) :
    AEStronglyMeasurable (D t) mixed := by
  have : (𝓝[Icc a 0 \ {t}] t).NeBot :=
    accPt_principal_iff_nhdsWithin.mp ((uniqueDiffOn_Icc ha) _ ht).accPt
  apply aestronglyMeasurable_of_tendsto_ae (𝓝[Icc a 0 \ {t}] t)
    (f := fun r k => slope (P · k) t r)
  · intro r
    simp only [slope_def_module]
    exact ((hP r).sub (hP t)).aestronglyMeasurable.const_smul _
  filter_upwards [hd] with k hk
  exact hasDerivWithinAt_iff_tendsto_slope.mp hk

theorem derivative_integral (ht : t ∈ Icc a 0) (hP : ∀ s, Integrable (P s) mixed)
    (hb : Integrable b mixed)
    (hd : ∀ᵐ k ∂mixed, ∀ s ∈ Icc a 0,
      HasDerivWithinAt (P · k) (D s k) (Icc a 0) s ∧ ‖D s k‖ ≤ b k) :
    HasDerivWithinAt (fun s => ∫ k, P s k ∂mixed) (∫ k, D t k ∂mixed) (Icc a 0) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  let H := fun u k => slope (P · k) t u
  have hu : ∀ᶠ u in 𝓝[Icc a 0 \ {t}] t, u ∈ Icc a 0 ∧ u ≠ t := self_mem_nhdsWithin
  have hH : Tendsto (fun u => ∫ k, H u k ∂mixed)
      (𝓝[Icc a 0 \ {t}] t) (𝓝 (∫ k, D t k ∂mixed)) := by
    refine tendsto_integral_filter_of_dominated_convergence b ?_ ?_ hb ?_
    · filter_upwards with u
      simp only [H,slope_def_module]
      exact ((hP u).sub (hP t)).aestronglyMeasurable.const_smul _
    · filter_upwards [hu] with u h
      filter_upwards [hd] with k hk
      have hm := (convex_Icc a 0).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun r => P r k) (f' := fun r => D r k) (C := b k)
        (fun r hr => (hk r hr).1) (fun r hr => (hk r hr).2) ht h.1
      rw [show H u k = slope (P · k) t u from rfl,slope_def_module,norm_smul,norm_inv,
        inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr h.2)),mul_comm]
      exact hm
    filter_upwards [hd] with k hk
    exact hasDerivWithinAt_iff_tendsto_slope.mp (hk t ht).1
  refine hH.congr' ?_
  filter_upwards with u
  simp only [H,slope_def_module,integral_smul,integral_sub (hP u) (hP t)]

end Integral

section Data

variable {α δ CΛ l : ℝ} {ha : 0 < α} {h1 : α < 1} {hf : CriticalBand.Thin α F}
    {lam B : ℝ → ℝ} {sl : Slab p.a p.T p.Q CΛ l lam B}
    {N : ℝ → ℝ → J F} {z : Space F p}

/-- The input consists of the actual selector and the two source
estimates. Only the combined source needs a continuous time version. -/
structure Data (ha : 0 < α) (h1 : α < 1) (hf : CriticalBand.Thin α F)
    (sl : Slab p.a p.T p.Q CΛ l lam B) (δ : ℝ)
    (z : Space F p) (N : ℝ → ℝ → J F) : Prop where
  continuous : ∀ᵐ k ∂mixed, k ≠ 0 → ContinuousOn (N k) (Icc p.a 0)
  selector : ∀ᵐ k ∂mixed, ∀ hk : k ≠ 0, Resolves ha h1 hf sl hk p.μ (N k) 0 (raw z k)
  bounds : ∃ v₀ v₁ w : ℝ → ℝ, Integrable (massCost (fun k => v₀ k + v₁ k + w k)) mixed ∧
    ∀ᵐ k ∂mixed, k ≠ 0 → ∃ (v : ℝ) (V : ℝ → J F) (c : ℝ → ℂ),
      Raw p.Q p.μ p.a p.T p.h p.r₀ p.ω δ |k| v (w k) lam p.ρ V c ∧
      SourceJets p.Q p.μ p.T p.h p.r₀ p.ω δ |k| (v₀ k) (v₁ k) p.n₇ p.ρ V c ∧
      (N k =ᵐ[volume.restrict (Icc p.a 0)] fun t => V t + constant F (c t))

def D (ha : 0 < α) (h1 : α < 1) (lam B : ℝ → ℝ)
    (z : Space F p) (N : ℝ → ℝ → J F) (s k : ℝ) :=
  response ha h1 k lam B (raw z k) (N k) (p.clamp s)

theorem D_at (ha : 0 < α) (h1 : α < 1) (lam B : ℝ → ℝ)
    (z : Space F p) (N : ℝ → ℝ → J F) {s : ℝ} (hs : s ∈ Icc p.a 0) (k : ℝ) :
    D ha h1 lam B z N s k = response ha h1 k lam B (raw z k) (N k) s := by
  simp only [D,Params.clamp,min_eq_left hs.2,max_eq_right hs.1]

theorem clamp_in (p : Params) (s : ℝ) : (p.clamp s).val ∈ Icc p.a 0 :=
  ⟨le_max_left _ _,(p.clamp s).property.2⟩

namespace Data
variable (d : Data ha h1 hf sl δ z N)
include d

theorem derivative : ∀ᵐ k ∂mixed, ∀ t ∈ Icc p.a 0,
    HasDerivWithinAt (raw z k) (D ha h1 lam B z N t k) (Icc p.a 0) t := by
  filter_upwards [d.continuous,d.selector] with k hc hk
  intro t ht
  rw [D_at _ _ _ _ _ _ ht]
  by_cases he : k = 0
  · subst k
    rw [response,ite_eq_left rfl,show raw z 0 = fun _ => 0 from funext (LateSpace.raw_zero z)]
    exact hasDerivWithinAt_const ..
  have hs : merged (N k) 0 = N k := by ext t : 1; simp [merged]
  have hd := selected_deriv sl he (hs.symm ▸ hc he) (hk he) ht
  rwa [hs] at hd

theorem cont : ∀ᵐ k ∂mixed, Continuous (fun t => D ha h1 lam B z N t k) := by
  filter_upwards [d.continuous] with k hc
  by_cases he : k = 0
  · simp only [D,response,ite_eq_left he]; exact continuous_const
  exact (response_cont ha h1 sl k (LateSpace.raw_continuous z k).continuousOn
    (hc he)).comp_continuous (continuous_const.max (continuous_id.min continuous_const))
    (clamp_in p)

theorem measurable (t : ℝ) : AEStronglyMeasurable (D ha h1 lam B z N t) mixed := by
  have ht := clamp_in p t
  have hh : D ha h1 lam B z N t = D ha h1 lam B z N (p.clamp t) :=
    funext fun k => (D_at ha h1 lam B z N ht k).symm
  rw [hh]
  apply derivative_meas (P := fun s k => raw z k s) sl.start_neg ht
  · exact fun s => EarlySpectral.evaluated (LateSpace.rep_integrable z) (p.clamp s)
  filter_upwards [d.derivative] with k hk
  exact hk _ ht

theorem common_bound :
    ∃ b : ℝ → ℝ, Integrable b mixed ∧ ∀ᵐ k ∂mixed, ∀ t : ℝ,
      ‖D ha h1 lam B z N t k‖ ≤ b k := by
  obtain ⟨A,hA,hlin⟩ := linear_control F ha h1 sl
  obtain ⟨C,_,hsrc⟩ := source_control sl F δ
  obtain ⟨v₀,v₁,w,hi,hu⟩ := d.bounds
  let h (k : ℝ) := C * massCost (fun q => v₀ q + v₁ q + w q) k
  let b (k : ℝ) := A * LateSynthesis.major z k + h k
  have hb : Integrable b mixed :=
    ((LateSynthesis.major_integrable z).const_mul A).add (hi.const_mul _)
  refine ⟨fun k => ‖b k‖,hb.norm,?_⟩
  filter_upwards [hu,d.continuous] with k hk hc
  by_cases hzero : k = 0
  · intro t; simp only [D,response,ite_eq_left hzero,norm_zero]; exact norm_nonneg _
  obtain ⟨v,V,c,hv,hj,he⟩ := hk hzero
  have hbound := hsrc k v (v₀ k) (v₁ k) (w k) V c hv hj
  have hder (s : ℝ) (ht : s ∈ Icc p.a 0) :
      ‖graphOperator F ha h1 1 (lam s*|k|) (B s) (raw z k s)‖ ≤
        A * LateSynthesis.major z k := by
    refine (hlin s ht k hzero _).trans (mul_le_mul_of_nonneg_left ?_ hA)
    let u : p.I := ⟨s,p.ha.1.trans ht.1,ht.2⟩
    have hmajor := LateSynthesis.major_le z u k
    rw [LateSynthesis.row,LinearIsometryEquiv.norm_map] at hmajor
    have hp := Real.one_le_exp (mul_nonneg (p.radius s u.property).1 (abs_nonneg k))
    exact (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) hp) (norm_nonneg (raw z k s))).trans hmajor
  let R := response ha h1 k lam B (raw z k) (N k)
  have hcR : ContinuousOn R (Icc p.a 0) := response_cont ha h1 sl k
    (LateSpace.raw_continuous z k).continuousOn (hc hzero)
  have heq : (fun s => max ‖R s‖ (b k)) =ᵐ[volume.restrict (Icc p.a 0)] fun _ => b k := by
    filter_upwards [he,ae_restrict_mem measurableSet_Icc] with s hs ht
    apply max_eq_right
    rw [show R s = response ha h1 k lam B (raw z k) (N k) s from rfl,response,
      ite_eq_right hzero,hs]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hbound s ht))
    split
    · exact hder s ht
    rw [norm_neg]
    exact hder s ht
  have hcl : Icc p.a 0 ⊆ closure (interior (Icc p.a 0)) := by
    rw [interior_Icc,closure_Ioo sl.start_neg.ne]
  have hmax := Measure.eqOn_of_ae_eq heq (hcR.norm.sup continuousOn_const)
    continuousOn_const hcl
  exact fun t => (max_eq_right_iff.mp (hmax (clamp_in p t))).trans (Real.le_norm_self _)

end Data
end Data

section Transform

variable {α δ CΛ l : ℝ} {ha : 0 < α} {h1 : α < 1} {hf : CriticalBand.Thin α F}
    {lam B : ℝ → ℝ} {sl : Slab p.a p.T p.Q CΛ l lam B}
    {N : ℝ → ℝ → J F} {z : Space F p}

def dWave (ha : 0 < α) (h1 : α < 1) (lam B : ℝ → ℝ)
    (z : Space F p) (N : ℝ → ℝ → J F) (s x k : ℝ) :=
  SlowSynthesis.factor 0 x k • SlowProjection.front F 1 (D ha h1 lam B z N s k)

def dGraph (ha : 0 < α) (h1 : α < 1) (lam B : ℝ → ℝ)
    (z : Space F p) (N : ℝ → ℝ → J F) (s x : ℝ) :=
  ∫ k, dWave ha h1 lam B z N s x k ∂mixed

theorem dWave_norm (ha : 0 < α) (h1 : α < 1) (lam B : ℝ → ℝ)
    (z : Space F p) (N : ℝ → ℝ → J F) (s x k : ℝ) :
    ‖dWave ha h1 lam B z N s x k‖ = ‖D ha h1 lam B z N s k‖ := by
  rw [dWave,norm_smul,SlowSynthesis.factor_norm,pow_zero,one_mul,LinearIsometryEquiv.norm_map]

namespace Data

variable (d : Data ha h1 hf sl δ z N)
include d

theorem dwave_meas (s x : ℝ) : AEStronglyMeasurable (dWave ha h1 lam B z N s x) mixed := by
  have hc : Continuous (SlowSynthesis.factor 0 x) := by unfold SlowSynthesis.factor; fun_prop
  exact hc.aestronglyMeasurable.smul
    ((SlowProjection.front F 1).continuous.comp_aestronglyMeasurable (d.measurable s))

theorem dwave_deriv (x : ℝ) : ∀ᵐ k ∂mixed, ∀ s ∈ Icc p.a 0,
    HasDerivWithinAt (fun t => wave z 0 t x k) (dWave ha h1 lam B z N s x k) (Icc p.a 0) s := by
  filter_upwards [d.derivative] with k hk
  intro s hs
  let A := (SlowProjection.front F 1).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have h := A.hasFDerivAt.comp_hasDerivWithinAt s (hk s hs)
  exact h.const_smul (SlowSynthesis.factor 0 x k)

theorem dgraph_cont :
    Continuous (fun u : ℝ × ℝ => dGraph ha h1 lam B z N u.1 u.2) := by
  obtain ⟨b,hb,hd⟩ := d.common_bound
  refine continuous_of_dominated
    (F := fun u : ℝ × ℝ => dWave ha h1 lam B z N u.1 u.2)
    (fun _ => d.dwave_meas ..) ?_ hb ?_
  · intro u
    filter_upwards [hd] with k hk
    rw [dWave_norm]
    exact hk _
  filter_upwards [d.cont] with k hk
  have hw : Continuous (fun u : ℝ × ℝ => SlowSynthesis.factor 0 u.2 k) := by
    unfold SlowSynthesis.factor; fun_prop
  exact hw.smul ((SlowProjection.front F 1).continuous.comp (hk.comp continuous_fst))

/-- The inverse transform evolves as a full C¹(E)-valued curve. -/
theorem time_deriv {s : ℝ} (hs : s ∈ Icc p.a 0) (x : ℝ) :
    HasDerivWithinAt (fun t => synthesis z 0 t x)
      (dGraph ha h1 lam B z N s x) (Icc p.a 0) s := by
  obtain ⟨b,hb,hd⟩ := d.common_bound
  refine derivative_integral (P := fun t k => wave z 0 t x k)
    (D := fun t k => dWave ha h1 lam B z N t x k) hs ?_ hb ?_
  · intro t
    exact (LateSynthesis.row_integrable z t).norm.mono' (LateSynthesis.wave_meas ..)
      (Eventually.of_forall fun k => by rw [LateSynthesis.wave_norm,pow_zero,one_mul])
  filter_upwards [d.dwave_deriv x,hd] with k hk hu
  exact fun t ht => ⟨hk t ht,by rw [dWave_norm]; exact hu t⟩

omit d in
private theorem joint_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a : ℝ} (ha : a < 0) {V A H : ℝ → ℝ → E}
    (hA : Continuous (fun w : ℝ × ℝ => A w.1 w.2))
    (hH : Continuous (fun w : ℝ × ℝ => H w.1 w.2))
    (ht : ∀ t ∈ Icc a 0, ∀ x, HasDerivWithinAt (fun s => V s x) (A t x) (Icc a 0) t)
    (hx : ∀ t x, HasDerivAt (V t) (H t x) x) :
    ContDiffOn ℝ 1 (fun v : ℝ × ℝ => V v.1 v.2) (Icc a 0 ×ˢ univ) := by
  have hm : MapsTo (fun t : ℝ => a+t) (Icc 0 (-a)) (Icc a 0) :=
    fun t hu => ⟨le_add_of_nonneg_right hu.1,by linarith only [hu.2]⟩
  have hc : Continuous (fun v : ℝ × ℝ => (a+v.1,v.2)) := by fun_prop
  have hd (t : ℝ) (hu : t ∈ Icc 0 (-a)) (x : ℝ) :
      HasDerivWithinAt (fun s => V (a+s) x) (A (a+t) x) (Icc 0 (-a)) t := by
    have hh := (ht _ (hm hu) x).scomp t ((hasDerivAt_id' t).const_add a).hasDerivWithinAt hm
    rw [one_smul] at hh
    exact hh
  have hv := SlowSynthesis.joint (F := fun t => V (a+t)) (A := fun t => A (a+t))
    (B := fun t => H (a+t)) (neg_pos.mpr ha) (hA.comp hc) (hH.comp hc)
    hd (fun t _ x => hx _ x)
  let W (u : ℝ × ℝ) := (u.1 - a,u.2)
  have hw : MapsTo W (Icc a 0 ×ˢ univ) (Icc 0 (-a) ×ˢ (univ : Set ℝ)) := by
    intro u hu
    exact ⟨⟨sub_nonneg.mpr hu.1.1,by change u.1 - a ≤ -a; linarith only [hu.1.2]⟩,trivial⟩
  have he := hv.comp (f := W) (by unfold W; fun_prop) hw
  simpa only [Function.comp_def,W,show ∀ v : ℝ, a + (v-a) = v by intro; ring] using he

theorem joint {r : ℝ} (h : radiusOK p r) :
    ContDiffOn ℝ 1 (fun v : ℝ × ℝ => synthesis z 0 v.1 v.2) (Icc p.a 0 ×ˢ univ) :=
  joint_shift sl.start_neg (V := synthesis z 0) (A := dGraph ha h1 lam B z N)
    (H := synthesis z 1) d.dgraph_cont (LateSynthesis.synthesis_continuous z h 1)
    (fun _ hs => d.time_deriv hs) (LateSynthesis.horizontal_deriv z h 0)

theorem smooth {r : ℝ} (h : radiusOK p r) :
    ContDiffOn ℝ 1 (fun v : LevelGraph.Point => ordinate z v.1.1 v.1.2 v.2)
      (LevelGraph.shape (Icc p.a 0) (LevelGraph.bands F.ε)) := by
  rw [← LevelVelocity.domain_eq]
  have hE : VerticalJet.LocalPieces (domain F.ε) :=
    SlowProjection.both_eq F ▸ GraphFront.both_local F
  have hu : UniqueDiffOn ℝ (domain F.ε) := SlowProjection.both_eq F ▸ GraphFront.unique_diff F
  simp_rw [ordinate_eq]
  exact SlowProfile.sheet_one hE hu ((uniqueDiffOn_Icc sl.start_neg).prod uniqueDiffOn_univ)
    (j := 0) zero_lt_one (d.joint h)

theorem point_deriv {s : ℝ} (hs : s ∈ Icc p.a 0) (x y : ℝ) :
    HasDerivWithinAt (fun t => ordinate z t x y)
      (SlowProfile.get (domain F.ε) 1 0 y (dGraph ha h1 lam B z N s x)) (Icc p.a 0) s := by
  simp_rw [ordinate_eq]
  exact (SlowProfile.get (domain F.ε) 1 0 y).hasFDerivAt.comp_hasDerivWithinAt s
    (d.time_deriv hs x)

end Data
end Transform

end Gsqg.LateTime

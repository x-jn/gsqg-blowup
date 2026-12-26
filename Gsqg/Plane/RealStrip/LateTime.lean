module

public import Gsqg.LateTime
public import Gsqg.Plane.RealStrip.LateSynthesis
public import Gsqg.Plane.RealStrip.LateOfRaw

@[expose] public section

/-!
# Time derivative and first-order bounds of the enlarged correction

Use the full complex frequency equation, including the factor of |k|
on the scalar forcing. Its integrable majorant holds simultaneously for
all times. Both endpoints are included in the derivative identity.
-/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Gsqg.GraphFront ENNReal ComplexConjugate
namespace Gsqg.Plane.RealStrip.LateTime

open Weighted (Front)
open VerticalJet (Jet coord domain)
open Mixed (mixed)
open LateSpace (Params J)
open Correction (Space raw jet jet_mass jet_nonneg jet_point)
export Gsqg.LateTime (spectralCost spectralCost_nonneg positive operator_cont response response_cont
  merged selected_deriv linear_control source_control derivative_meas derivative_integral clamp_in)
open Gsqg.Plane.RealStrip.LateSynthesis (row synthesis wave radiusOK)
open LateContraction (Resolves)
open GraphFront (graphOperator)
open GraphDuhamel (constant)
open StripLinearSplit (val SourceJets)
open StripLinearLow (Raw)
open StarProduct (synth)
open SourceCutoff (massCost)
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
    rw [response,ite_eq_left rfl,show raw z 0 = fun _ => 0 from funext (Correction.raw_zero z)]
    exact hasDerivWithinAt_const ..
  have hs : merged (N k) 0 = N k := by ext t : 1; simp [merged]
  have hd := selected_deriv sl he (hs.symm ▸ hc he) (hk he) ht
  rwa [hs] at hd

theorem cont : ∀ᵐ k ∂mixed, Continuous (fun t => D ha h1 lam B z N t k) := by
  filter_upwards [d.continuous] with k hc
  by_cases he : k = 0
  · simp only [D,response,ite_eq_left he]; exact continuous_const
  exact (response_cont ha h1 sl k (Correction.raw_continuous z k).continuousOn
    (hc he)).comp_continuous (continuous_const.max (continuous_id.min continuous_const))
    (clamp_in p)

theorem measurable (t : ℝ) : AEStronglyMeasurable (D ha h1 lam B z N t) mixed := by
  have ht := clamp_in p t
  have hh : D ha h1 lam B z N t = D ha h1 lam B z N (p.clamp t) :=
    funext fun k => (D_at ha h1 lam B z N ht k).symm
  rw [hh]
  apply derivative_meas (P := fun s k => raw z k s) sl.start_neg ht
  · exact fun s => EarlySpectral.evaluated (Correction.rep_integrable z) (p.clamp s)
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
    (Correction.raw_continuous z k).continuousOn (hc hzero)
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

end Gsqg.Plane.RealStrip.LateTime

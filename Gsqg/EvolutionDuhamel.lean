module

public import Gsqg.EvolutionFrozen
public import Gsqg.GraphExistence

@[expose] public section

/-!
# The two-sided Duhamel operator

At an arbitrary time anchor the convolution is a product of the operator
exponential and a Bochner primitive. This yields the strong equation for
measurable data, without differentiating a representative at the endpoints.
-/

noncomputable section
open MeasureTheory Set Filter NormedSpace
open scoped Topology
namespace Gsqg.EvolutionFrozen

open Weighted WeightedBlock WeightedProjection WeightedGroup
open WeightedConjugacy WeightedFlow GraphExistence

variable {F : Front} {P : Data} {p : H F × H F} {a s T h r₀ N M τ κ : ℝ}
variable {G H₁ : ℝ → Pair F}

lemma starNorm_add (hk : 0 < κ) (X Y : Pair F) :
    starNorm κ (X+Y) ≤ starNorm κ X + starNorm κ Y := by
  change (1 + κ⁻¹) * ‖X.fst + Y.fst‖ + ‖X.snd + Y.snd‖ ≤ _
  unfold starNorm
  linarith only [mul_le_mul_of_nonneg_left (norm_add_le X.fst Y.fst)
    (show 0 ≤ 1 + κ⁻¹ by positivity),norm_add_le X.snd Y.snd]

theorem Source.add (hG : Source κ h r₀ T N G) (hH : Source κ h r₀ T M H₁) (hk : 0 < κ) :
    Source κ h r₀ T (N + M) (G + H₁) := by
  refine ⟨hG.meas.add hH.meas,?_⟩
  filter_upwards [hG.bound,hH.bound] with u hg hh hu
  rw [add_mul]
  exact (starNorm_add hk _ _).trans (add_le_add (hg hu) (hh hu))

theorem Source.sub (hG : Source κ h r₀ T N G) (hH : Source κ h r₀ T M H₁) (hk : 0 < κ) :
    Source κ h r₀ T (N + M) (G - H₁) := by
  rw [sub_eq_add_neg]
  apply hG.add _ hk
  refine ⟨hH.meas.neg,?_⟩
  filter_upwards [hH.bound] with u hu ht
  change (1 + κ⁻¹) * ‖-(H₁ u).fst‖ + ‖-(H₁ u).snd‖ ≤ _
  rw [norm_neg,norm_neg]
  exact hu ht

theorem Source.interval (hG : Source P.κ h r₀ T N G) (s : ℝ)
    (L : Pair F →L[ℂ] Pair F) {a b : ℝ} (ha : a ∈ Icc (-T) 0) (hb : b ∈ Icc (-T) 0) :
    IntervalIntegrable (fun u => S F P (s-u) (L (G u))) volume a b :=
  ⟨(hG.integrable s L).mono_set
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc ha.1 hb.2)),
    (hG.integrable s L).mono_set
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc hb.1 ha.2))⟩

theorem solution_sub (hG : Source P.κ h r₀ T N G) (hH : Source P.κ h r₀ T M H₁)
    (hs : s ∈ Icc (-T) 0) (p : H F × H F) (τ : ℝ) :
    solution F P p τ h T (G - H₁) s =
      solution F P p τ h T G s - solution F P p τ h T H₁ s := by
  have he := hs.1.trans hs.2
  have hf (L : Pair F →L[ℂ] Pair F) : forward F P T L (G-H₁) s =
      forward F P T L G s - forward F P T L H₁ s := by
    unfold forward
    simp only [Pi.sub_apply,map_sub]
    exact intervalIntegral.integral_sub (hG.interval s L (left_mem_Icc.mpr he) hs)
      (hH.interval s L (left_mem_Icc.mpr he) hs)
  have hb : backward F P p τ (G-H₁) s =
      backward F P p τ G s - backward F P p τ H₁ s := by
    unfold backward
    simp only [Pi.sub_apply,map_sub]
    exact intervalIntegral.integral_sub (hG.interval s _ hs (right_mem_Icc.mpr he))
      (hH.interval s _ hs (right_mem_Icc.mpr he))
  unfold solution
  split
  · rw [splitSolution, splitSolution, splitSolution, hf, hb]
    abel
  · exact hf _

theorem solution_initial (hh : P.κ*τ ≤ h) (p : H F × H F) (T : ℝ) (G : ℝ → Pair F) :
    solution F P p τ h T G (-T) = 0 := by
  rw [solution, ite_eq_right (not_lt.mpr hh),forward,intervalIntegral.integral_same]

theorem solution_terminal (hh : h < P.κ*τ) (h₀ : 0 ≤ h) (hp : RealPair F P τ p)
    (hG : Source P.κ h r₀ T N G) (hT : 0 ≤ T) :
    proj F p τ (solution F P p τ h T G 0) = 0 := by
  rw [solution,ite_eq_left hh]
  exact split_terminal hp (pos_of_mul_pos_right (h₀.trans_lt hh) P.hk.le) hG hT

private theorem ac_pair {E V : Type*} [NormedAddCommGroup E] [NormedAddCommGroup V]
    {f : ℝ → E} {g : ℝ → V}
    (hf : AbsolutelyContinuousOnInterval f (-T) 0)
    (hg : AbsolutelyContinuousOnInterval g (-T) 0) :
    AbsolutelyContinuousOnInterval (fun t => (f t,g t)) (-T) 0 := by
  apply squeeze_zero (fun _ => Finset.sum_nonneg (fun _ _ => dist_nonneg)) (fun u => ?_)
    (by simpa using Tendsto.add hf hg)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => max_le
    (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg)

private theorem exp_smooth (L : Pair F →L[ℂ] Pair F) : ContDiff ℝ 1 (evolve L) := by
  have hd (s : ℝ) : HasDerivAt (evolve L)
      (L.restrictScalars ℝ * evolve L s) s :=
    hasDerivAt_exp_smul_const' (L.restrictScalars ℝ) s
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s => (hd s).differentiableAt,?_⟩
  rw [show deriv (evolve L) = fun s => L.restrictScalars ℝ * evolve L s from
    funext fun s => (hd s).deriv]
  exact continuous_const.mul (continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt)

private theorem exp_ac {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : ℝ → V →L[ℝ] V} (hA : ContDiff ℝ 1 A)
    {f : ℝ → V} (hf : AbsolutelyContinuousOnInterval f (-T) 0) :
    AbsolutelyContinuousOnInterval (fun t => A t (f t)) (-T) 0 := by
  have hid : AbsolutelyContinuousOnInterval (id : ℝ → ℝ) (-T) 0 :=
    LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
  have h := ac_pair hid hf
  have he : ContDiff ℝ 1 (fun z : ℝ × V => A z.1 z.2) :=
    (hA.comp contDiff_fst).clm_apply contDiff_snd
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc.image_of_continuousOn h.continuousOn)
    he.locallyLipschitz.locallyLipschitzOn
  exact hK.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) h


/-- The anchor may be either endpoint. Integration from the right
automatically contributes the minus sign of the terminal term. -/
def anchored (F : Front) (P : Data) (a : ℝ) (L : Pair F →L[ℂ] Pair F)
    (G : ℝ → Pair F) (s : ℝ) :=
  ∫ u in a..s, S F P (s-u) (L (G u))

theorem anchored_solves (P : Data) (L : Pair F →L[ℂ] Pair F)
    (hG : Source P.κ h r₀ T N G) (ha : a ∈ Icc (-T) 0) :
    GraphExistence.Solves (fun _ => (block F P).restrictScalars ℝ) (fun u => L (G u)) (-T) 0
      (-T) (anchored F P a L G (-T)) (anchored F P a L G) := by
  let f u := S F P (0-u) (L (G u))
  let V t := ∫ u in a..t, f u
  let R := block F P
  have ht := ha.1.trans ha.2
  have hi : IntervalIntegrable f volume (-T) 0 :=
    hG.interval 0 L (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
  have hv : AbsolutelyContinuousOnInterval V (-T) 0 := by
    simpa only [zero_add] using Indefinite.primitive_ac hi (Icc_subset_uIcc ha) 0
  have he (t : ℝ) (ht : t ∈ Icc (-T) 0) :
      evolve R t (V t) = anchored F P a L G t := by
    have hu : IntervalIntegrable f volume a t := hG.interval 0 L ha ht
    rw [show V t = ∫ u in a..t, f u from rfl,
      ← (evolve R t).intervalIntegral_comp_comm hu,anchored]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only
    rw [show f u = S F P (0-u) (L (G u)) from rfl, S_apply, S_apply]
    change (evolve R t * evolve R (0-u)) (L (G u)) = evolve R (t-u) (L (G u))
    rw [← evolve_add, show t+(0-u) = t-u by ring]
  refine ⟨(exp_ac (exp_smooth R) hv).congr (by rw [uIcc_of_le ht]; exact he),rfl,?_⟩
  filter_upwards [hi.ae_hasDerivAt_integral, Measure.ae_ne volume (-T),
    Measure.ae_ne volume 0] with t hd h₁ h₂ hs
  have ht' : HasDerivAt V (f t) t := hd (Icc_subset_uIcc hs) a (Icc_subset_uIcc ha)
  have de := (hasDerivAt_exp_smul_const' (R.restrictScalars ℝ) t).clm_apply ht'
  change HasDerivAt (fun t => evolve R t (V t))
    (R (evolve R t (V t)) + evolve R t (f t)) t at de
  have hz : evolve R t (f t) = L (G t) := by
    rw [show f t = S F P (0-t) (L (G t)) from rfl, S_apply]
    change (evolve R t * evolve R (0-t)) (L (G t)) = _
    rw [← evolve_add,show t+(0-t) = 0 by ring,evolve_zero]
    rfl
  rw [hz,he t hs] at de
  apply de.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds (lt_of_le_of_ne hs.1 h₁.symm)
    (lt_of_le_of_ne hs.2 h₂)] with s hs' using (he s hs').symm

theorem solution_solves (hG : Source P.κ h r₀ T N G) (hT : 0 ≤ T)
    (p : H F × H F) (τ : ℝ) :
    GraphExistence.Solves (fun _ => (block F P).restrictScalars ℝ) G (-T) 0 (-T)
      (solution F P p τ h T G (-T)) (solution F P p τ h T G) := by
  have ht := neg_nonpos.mpr hT
  rw [solution]
  split
  · have hf := anchored_solves P (1 - proj F p τ) hG (left_mem_Icc.mpr ht)
    have hb := anchored_solves P (proj F p τ) hG (right_mem_Icc.mpr ht)
    have he : splitSolution F P p τ T G = anchored F P (-T) (1 - proj F p τ) G +
        anchored F P 0 (proj F p τ) G := by
      ext t : 1
      rw [splitSolution,forward,backward,Pi.add_apply,anchored,anchored,
        intervalIntegral.integral_symm t 0, sub_eq_add_neg]
    rw [he]
    refine ⟨hf.1.add hb.1,rfl,?_⟩
    filter_upwards [hf.2.2,hb.2.2] with t h₁ h₂ hs
    have hd := (h₁ hs).add (h₂ hs)
    rw [Pi.add_apply, map_add]
    convert hd using 1
    show _ = (_ + (G t - proj F p τ (G t))) + (_ + proj F p τ (G t))
    abel
  · exact anchored_solves P 1 hG (left_mem_Icc.mpr ht)

/-- The homogeneous part of the comparison, with value x at -T. -/
theorem homogeneous_solves (F : Front) (P : Data) (T : ℝ) (x : Pair F) :
    GraphExistence.Solves (fun _ => (block F P).restrictScalars ℝ) (fun _ => 0)
      (-T) 0 (-T) x (fun s => S F P (s+T) x) := by
  have hc : ContDiff ℝ 1 (fun s => S F P (s+T) x) := by
    simp_rw [S_apply]
    exact ((exp_smooth (block F P)).comp (contDiff_id.add contDiff_const)).clm_apply
      contDiff_const
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc (a := -T) (b := (0:ℝ))) hc.locallyLipschitz.locallyLipschitzOn
  refine ⟨hK.absolutelyContinuousOnInterval,by simp only [neg_add_cancel,S_zero],?_⟩
  filter_upwards with t _
  rw [add_zero]
  change HasDerivAt (fun s => S F P (s+T) x) (block F P (S F P (t+T) x)) t
  simpa only [Function.comp_def,one_smul] using
    (S_deriv F P x (t+T)).scomp t ((hasDerivAt_id' t).add_const T)

end Gsqg.EvolutionFrozen

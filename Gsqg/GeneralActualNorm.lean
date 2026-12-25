module

public import Gsqg.GeneralActualStage

@[expose] public section

/-!
# Real integrals and zero-frequency representatives for Lemma 5.8

Pass from the nonnegative integral used by the contraction to real
weighted integrals. The difference admits representatives with all
four controls and the residual cost zero at the atom. The two-shift
inequality holds pointwise, including the atom. Only the output is
modified, after all products and compositions.
-/

noncomputable section
namespace Gsqg.GeneralActualNorm

open Set Filter MeasureTheory
open Weighted (Front)
open Mixed (mixed nonzero nonzero_zero nonzero_apply)
open LateSpace (Params Space raw)
open LateSourceAggregate (Source Scalar Cost Split Estimates)
open LateContraction (Cap Difference ball energy energy_nonneg)
open SourceCutoff (Mass massCost)
open LateParameters (integrable_price price_nonneg)

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

variable {F : Front}

section Abstract
variable {p : Params} {κ : ℝ → ℝ}
  {f N : Source F} {z : Scalar} {v v₀ v₁ w g : Cost} {A C : ℝ}

/-- Restrict the cost to nonzero outputs and choose a nonnegative representative. -/
def clean (v : Cost) := nonzero (fun k => max 0 (v k))

@[simp] theorem clean_zero (v : Cost) : clean v 0 = 0 := nonzero_zero _

theorem clean_pos (v : Cost) (k : ℝ) : 0 ≤ clean v k := by
  by_cases hk : k = 0
  · simp [hk]
  rw [clean,nonzero_apply _ hk]
  exact le_max_left _ _

theorem clean_at {k : ℝ} (hk : k ≠ 0) (h : 0 ≤ v k) : clean v k = v k := by
  rw [clean,nonzero_apply _ hk,max_eq_right h]

theorem mass_of_cap (h : Cap v C) (hn : ∀ᵐ k ∂mixed, 0 ≤ v k)
    (hg : ∀ k, 0 ≤ g k) (hz : g 0 = 0)
    (he : ∀ᵐ k ∂mixed, k ≠ 0 → g k = v k) : Mass g C := by
  have he' : g =ᵐ[mixed] nonzero v := by
    filter_upwards [he] with k hk
    by_cases h₀ : k = 0
    · simp [h₀,hz]
    exact (hk h₀).trans (nonzero_apply v h₀).symm
  have hm : AEMeasurable g mixed :=
    (h.meas.indicator (measurableSet_singleton (0:ℝ)).compl).congr he'.symm
  have h' : Cap g C := by
    refine ⟨h.nonneg,hm,h.mono ?_⟩
    filter_upwards [he,hn] with k hk hnn
    by_cases h₀ : k = 0
    · subst k
      rwa [hz]
    exact (hk h₀).le
  have hi := integrable_price h' (ae_of_all _ hg)
  refine ⟨hg,hz,hi,?_⟩
  have hp : ∀ k, 0 ≤ massCost g k := fun k => mul_nonneg (by positivity) (hg k)
  rw [← ENNReal.ofReal_le_ofReal_iff h.nonneg,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hp)]
  exact h'.bound

theorem restrict_split {u u₀ u₁ b : Cost} (h : Split p κ f N z v v₀ v₁ w)
    (h₀ : u 0 = 0 ∧ u₀ 0 = 0 ∧ u₁ 0 = 0 ∧ b 0 = 0)
    (he : ∀ᵐ k ∂mixed, k ≠ 0 →
      u k = v k ∧ u₀ k = v₀ k ∧ u₁ k = v₁ k ∧ b k = w k) :
    Split p κ f (nonzero N) (nonzero z) u u₀ u₁ b := by
  refine ⟨?_,h₀,?_⟩
  · filter_upwards [h.eq] with k hk
    intro hne
    rw [nonzero_apply _ hne,nonzero_apply _ hne]
    exact hk hne
  filter_upwards [h.bounds,he] with k hk heq
  intro hne
  obtain ⟨ha,hb,hc,hd⟩ := heq hne
  rw [nonzero_apply _ hne,nonzero_apply _ hne,ha,hb,hc,hd]
  exact hk hne

def pair (A : ℝ) (x g : Cost) (k : ℝ) := A * (x (k-1)+x (k+1)) + g k

def RealDifference (p : Params) (κ : ℝ → ℝ) (f : Source F) (x : Cost) (A d : ℝ) :=
  ∃ (N : Source F) (z : Scalar) (v v₀ v₁ w g : Cost), N 0 = 0 ∧ z 0 = 0 ∧
    Split p κ f N z v v₀ v₁ w ∧
    (∀ k, 0 ≤ v k ∧ v k ≤ pair A x g k) ∧
    (∀ k, 0 ≤ v₀ k ∧ 0 ≤ v₁ k) ∧
    Mass g ((p.L^70)⁻¹*d) ∧ Mass (v₀+v₁) (A*d) ∧
    Mass w (StripLinearLow.tiny p.L*d)

theorem difference {x : Cost} {d : ℝ} (h : Split p κ f N z v v₀ v₁ w)
    (hA : 0 ≤ A) (hx : ∀ k, 0 ≤ x k) (hc : Difference p.L A d x v v₀ v₁ w) :
    RealDifference p κ f x A d := by
  obtain ⟨G,hG,hp⟩ := hc.pair
  let u : Cost := fun k => min (clean v k) (pair A x (clean G) k)
  have hn := price_nonneg h
  have hu (k : ℝ) : 0 ≤ u k :=
    le_min (clean_pos _ _) (add_nonneg (mul_nonneg hA
      (add_nonneg (hx _) (hx _))) (clean_pos _ _))
  have he : ∀ᵐ k ∂mixed, k ≠ 0 →
      u k = v k ∧ clean v₀ k = v₀ k ∧ clean v₁ k = v₁ k ∧ clean w k = w k := by
    filter_upwards [hp,hn] with k h₁ h₂
    intro hk
    refine ⟨?_,clean_at hk h₂.2.1,clean_at hk h₂.2.2.1,clean_at hk h₂.2.2.2⟩
    unfold u
    rw [clean_at hk h₂.1,pair,clean_at hk h₁.1,min_eq_left h₁.2]
  have hu₀ : u 0 = 0 := le_antisymm ((min_le_left _ _).trans (clean_zero v).le) (hu 0)
  refine ⟨_,_,u,clean v₀,clean v₁,clean w,clean G,nonzero_zero N,nonzero_zero z,
    restrict_split h ⟨hu₀,clean_zero _,clean_zero _,clean_zero _⟩ he,
    fun k => ⟨hu k,min_le_right _ _⟩,fun k => ⟨clean_pos _ _,clean_pos _ _⟩,?_,?_,?_⟩
  · exact mass_of_cap hG (hp.mono fun _ hk => hk.1) (clean_pos _) (clean_zero _)
      (hp.mono fun _ hk hne => clean_at hne hk.1)
  · refine mass_of_cap hc.jets (hn.mono fun _ hk => add_nonneg hk.2.1 hk.2.2.1)
      (fun k => add_nonneg (clean_pos _ _) (clean_pos _ _)) (by simp) ?_
    filter_upwards [he] with k hk
    intro hne
    exact congrArg₂ (· + ·) (hk hne).2.1 (hk hne).2.2.1
  exact mass_of_cap hc.early (hn.mono fun _ hk => hk.2.2.2) (clean_pos _) (clean_zero _)
    (he.mono fun _ hk hne => (hk hne).2.2.2)

def RealOrigin (p : Params) (κ : ℝ → ℝ) (f : Source F) :=
  ∃ (N : Source F) (z : Scalar) (v v₀ v₁ w : Cost), N 0 = 0 ∧ z 0 = 0 ∧
    Split p κ f N z v v₀ v₁ w ∧
    (∀ k, 0 ≤ v k ∧ 0 ≤ v₀ k ∧ 0 ≤ v₁ k) ∧
    Mass (v+v₀+v₁) (p.Q^(-(1/6):ℝ)) ∧ Mass w (LateSourceAggregate.early p)

theorem origin (h : LateSourceScale.Origin p κ f) : RealOrigin p κ f := by
  obtain ⟨N,z,v,v₀,v₁,w,hs,hv,hw⟩ := h
  have hn := price_nonneg hs
  have he : ∀ᵐ k ∂mixed, k ≠ 0 →
      clean v k = v k ∧ clean v₀ k = v₀ k ∧ clean v₁ k = v₁ k ∧ w k = w k :=
    hn.mono fun _ hk hne =>
      ⟨clean_at hne hk.1,clean_at hne hk.2.1,clean_at hne hk.2.2.1,rfl⟩
  refine ⟨_,_,clean v,clean v₀,clean v₁,w,nonzero_zero N,nonzero_zero z,
    restrict_split hs ⟨clean_zero _,clean_zero _,clean_zero _,hw.zero⟩ he,
    fun _ => ⟨clean_pos _ _,clean_pos _ _,clean_pos _ _⟩,?_,hw⟩
  refine mass_of_cap (Cap.of_mass hv) (ae_of_all _ hv.pos)
    (fun _ => add_nonneg (add_nonneg (clean_pos _ _) (clean_pos _ _)) (clean_pos _ _))
    (by simp) ?_
  filter_upwards [he] with k hk
  intro hne
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (hk hne).1 (hk hne).2.1) (hk hne).2.2.1

def RealEstimates (p : Params) (κ : ℝ → ℝ) (A : ℝ) (f : Space F p → Source F) :=
  RealOrigin p κ (f 0) ∧
  ∀ u v, ‖u‖ ≤ ball p.Q → ‖v‖ ≤ ball p.Q →
    RealDifference p κ (f u - f v)
      (energy p.Q p.a p.T p.h p.r₀ p.ω p.ρ (raw (u-v))) A ‖u-v‖

theorem estimates {S : Space F p → Source F}
    (hA : 0 ≤ A) (h₀ : LateSourceScale.Origin p κ (S 0)) (h : Estimates p κ A S) :
    RealEstimates p κ A S := by
  refine ⟨origin h₀,?_⟩
  intro u v hu hv
  obtain ⟨N,z,V,V₀,V₁,W,hS,hD⟩ := h.sub u v hu hv
  exact difference hS hA (energy_nonneg (u-v)) hD

end Abstract

theorem tiny_eq (l : ℝ) :
    StripLinearLow.tiny (StripTimes.nextScale l) = StripTimes.epsilon l ^ (1/2:ℝ) := by
  rw [StripLinearLow.tiny, StripTimes.epsilon, ← Real.exp_mul, mul_one_div]

open GeneralClock (Clock)
open GeneralWaves (Waves params)
open GeneralExterior (Fields)
open GeneralSlowPath (Family)
open GeneralSolved (forcing)

variable {s : GeneralInputs.Params} {lo f U D V N R Z C' K : ℝ} {he : F.ε ≤ 1/10}
  {n₆ n₇ m : ℕ} {hf : CriticalBand.Thin s.α F} {b : Clock s lo U f}
  {Y : GeneralInputs.Datum s → LevelGraph.Point → ℝ}
  (A : GeneralScale.Data b.valid.alpha b.valid.upper hf he
    s.l f s.c₀ s.c s.C s.τ U D V N R Z C' lo s.c₁ s.CV s.CM n₆ n₇ m)
  (w : Waves F he b U D V N) (y : Family F m K b Y) (d : Fields s)

/-- Lemma 5.8 with real integrals and pointwise nonnegative controls
for the physical source in the full admissible family. -/
theorem st_src (hd : 8 ≤ s.d) (i : GeneralInputs.Datum s) :
    let p := params A.scale.prepared w i
    let κ := (w.trace i).κ
    let N₀ := forcing A w y d hd i
    RealEstimates p κ
      (SourceCouplingPaid.A b.valid.alpha b.valid.upper F he lo U V N + 2) N₀ ∧
    ∀ z : LateSpectralLimit.Disc F p,
      LateSourceScale.Realizes p
        (N₀ z.val - LateSourceParts.discrepancy b.valid.alpha b.valid.upper hd κ z.val)
        (fun t X u => (GeneralEvolution.actual w i (Y i) z.val t X u : ℂ)) := by
  obtain ⟨h₀,hc,hR⟩ := GeneralSolved.st_src A w y d hd i
  exact ⟨estimates (add_nonneg (SourceCouplingPaid.A_nonneg b.valid.alpha b.valid.upper F he lo U V N)
    (by norm_num)) h₀ hc,hR⟩

end Gsqg.GeneralActualNorm

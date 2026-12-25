module

public import Gsqg.EvolutionDuhamel
public import Gsqg.HyperplaneGrowth
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.Order.ProjIcc

@[expose] public section

/-!
# Weighted perturbation on the last interval of Proposition 4.5

The continuous unknown is divided by the time weight before using the
Banach contraction principle. This avoids dividing the contraction radius
by the exponentially small weight at the join.
-/

noncomputable section
open MeasureTheory Set
open Gsqg.Weighted (Front Pair H)
open Gsqg.WeightedBlock (Data RealPair)
open Gsqg.WeightedConjugacy (block)
open Gsqg.WeightedGroup (S)
open Gsqg.EvolutionFrozen

namespace Gsqg.EvolutionFeedback

abbrev Curves (F : Front) (T : ℝ) := C(Icc (-T) (0:ℝ), Pair F)

variable {F : Front} {T h r₀ c ε J τ M : ℝ} {P : Data} {p : H F × H F}
    {A : ℝ → Pair F →L[ℝ] Pair F} {g X : ℝ → Pair F}

lemma continuous_radius (h r₀ : ℝ) : Continuous (radius h r₀) :=
  continuous_const.mul (continuous_const.mul continuous_id).rexp

/-- Divide a continuous physical curve by its time weight. -/
def scaled (h : ℝ) (hr : 0 < r₀) (hc : ContinuousOn X (Icc (-T) 0)) : Curves F T :=
  ⟨fun t => (radius h r₀ t)⁻¹ • X t, by
    have hv : Continuous (fun t : Icc (-T) (0:ℝ) => radius h r₀ t) :=
      (continuous_radius h r₀).comp continuous_subtypeVal
    have hi : Continuous (fun t : Icc (-T) (0:ℝ) => (radius h r₀ t)⁻¹) :=
      hv.inv₀ (fun t => (radius_pos hr h t).ne')
    have hx : Continuous (fun t : Icc (-T) (0:ℝ) => X t) := hc.domRestrict
    exact hi.smul hx⟩

theorem scaled_norm (h : ℝ) (hr : 0 < r₀) (hc : ContinuousOn X (Icc (-T) 0))
    (t : Icc (-T) (0:ℝ)) :
    ‖scaled h hr hc t‖ = (radius h r₀ t)⁻¹ * ‖X t‖ := by
  change ‖(radius h r₀ t)⁻¹ • X t‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (radius_pos hr h t))]

theorem pointwise (h : ℝ) (hr : 0 < r₀) (hc : ContinuousOn X (Icc (-T) 0))
    (t : ℝ) (ht : t ∈ Icc (-T) 0) :
    ‖X t‖ ≤ ‖scaled h hr hc‖ * radius h r₀ t := by
  have he := (scaled h hr hc).norm_coe_le_norm ⟨t,ht⟩
  rw [scaled_norm,inv_mul_le_iff₀ (radius_pos hr _ _)] at he
  rwa [mul_comm] at he

/-- Hypotheses of the perturbation step. The two operator bounds are
precisely the conclusions of ev:frozen(i) and (ii). -/
structure Perturbation (F : Front) (P : Data) (p : H F × H F)
    (τ h r₀ T c ε : ℝ) (A : ℝ → Pair F →L[ℝ] Pair F) : Prop where
  time : 0 ≤ T
  pos : 0 < r₀
  coeff : 0 ≤ c
  err : 0 ≤ ε
  small : c * ε ≤ 1
  cont : ContinuousOn A (Icc (-T) 0)
  diff : ∀ t ∈ Icc (-T) 0, ∀ x,
    starNorm P.κ ((A t - (block F P).restrictScalars ℝ) x) ≤ ε * ‖x‖
  frozen : ∀ N, 0 ≤ N → ∀ G : ℝ → Pair F, Source P.κ h r₀ T N G →
    ∀ t ∈ Icc (-T) 0, ‖solution F P p τ h T G t‖ ≤ c/4*N*radius h r₀ t

/-- Write the difference of generators as an operator on a path. -/
def errorTerm (P : Data) (A : ℝ → Pair F →L[ℝ] Pair F) (X : ℝ → Pair F) (t : ℝ) :=
  (A t - (block F P).restrictScalars ℝ) (X t)

namespace Perturbation
variable (w : Perturbation F P p τ h r₀ T c ε A)

include w in
theorem error_source (hc : ContinuousOn X (Icc (-T) 0))
    (hx : ∀ t ∈ Icc (-T) 0, ‖X t‖ ≤ M * radius h r₀ t) :
    Source P.κ h r₀ T (ε*M) (errorTerm P A X) := by
  have he : ContinuousOn (errorTerm P A X) (Icc (-T) 0) :=
    (w.cont.sub continuousOn_const).clm_apply hc
  refine ⟨he.aestronglyMeasurable measurableSet_Icc, Filter.Eventually.of_forall ?_⟩
  intro t ht
  rw [mul_assoc]
  exact (w.diff t ht _).trans (mul_le_mul_of_nonneg_left (hx t ht) w.err)

/-- Reconstruct physical values (the clipping outside the interval is
irrelevant to the Bochner integral). -/
def physical (u : Curves F T) (t : ℝ) : Pair F :=
  radius h r₀ t • u (projIcc (-T) 0 (neg_nonpos.mpr w.time) t)

theorem physical_cont (u : Curves F T) : Continuous (w.physical u) :=
  (continuous_radius _ _).smul (u.continuous.comp continuous_projIcc)

theorem physical_norm (u : Curves F T) (t : ℝ) :
    ‖w.physical u t‖ ≤ ‖u‖ * radius h r₀ t := by
  rw [physical,norm_smul,Real.norm_eq_abs,abs_of_pos (radius_pos w.pos _ _),mul_comm]
  exact mul_le_mul_of_nonneg_right (u.norm_coe_le_norm _) (radius_pos w.pos _ _).le

def input (g : ℝ → Pair F) (u : Curves F T) := g + errorTerm P A (w.physical u)

theorem source (hg : Source P.κ h r₀ T J g) (u : Curves F T) :
    Source P.κ h r₀ T (J+ε*‖u‖) (w.input g u) :=
  hg.add (w.error_source (w.physical_cont u).continuousOn
    (fun t _ => w.physical_norm u t)) P.hk

theorem source_sub (g : ℝ → Pair F) (u v : Curves F T) :
    Source P.κ h r₀ T (ε*‖u-v‖) (w.input g u - w.input g v) := by
  have he : w.input g u - w.input g v = errorTerm P A (w.physical (u-v)) := by
    funext t
    simp only [input,Pi.sub_apply,Pi.add_apply,add_sub_add_left_eq_sub,errorTerm,physical,
      sub_apply,smul_sub,map_sub]
  rw [he]
  exact w.error_source (w.physical_cont _).continuousOn (fun t _ => w.physical_norm _ t)

theorem green_cont (hg : Source P.κ h r₀ T J g) (u : Curves F T) :
    ContinuousOn (solution F P p τ h T (w.input g u)) (Icc (-T) 0) := by
  have h := (solution_solves (w.source hg u) w.time p τ).1.continuousOn
  rwa [uIcc_of_le (neg_nonpos.mpr w.time)] at h

def step (hg : Source P.κ h r₀ T J g) (u : Curves F T) :=
  scaled h w.pos (w.green_cont hg u)

theorem step_norm (hg : Source P.κ h r₀ T J g) (hJ : 0 ≤ J) (u : Curves F T) :
    ‖w.step hg u‖ ≤ c/4 * (J+ε*‖u‖) := by
  have hε := w.err
  have hc := w.coeff
  refine (ContinuousMap.norm_le _ (by positivity)).mpr ?_
  intro t
  rw [step,scaled_norm,inv_mul_le_iff₀ (radius_pos w.pos _ _),mul_comm]
  exact w.frozen _ (by positivity) _ (w.source hg u) _ t.property

theorem contract (hg : Source P.κ h r₀ T J g) :
    ContractingWith (1/4) (w.step hg) := by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul (fun u v => ?_)⟩
  rw [dist_eq_norm,dist_eq_norm]
  refine (ContinuousMap.norm_le _ (by positivity)).mpr ?_
  intro t
  change ‖(radius h r₀ t)⁻¹ • solution F P p τ h T (w.input g u) t -
    (radius h r₀ t)⁻¹ • solution F P p τ h T (w.input g v) t‖ ≤ _
  rw [← smul_sub,← solution_sub (w.source hg u) (w.source hg v) t.property,norm_smul,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (radius_pos w.pos _ _)),
    inv_mul_le_iff₀ (radius_pos w.pos _ _),mul_comm]
  refine (w.frozen _ (mul_nonneg w.err (norm_nonneg _)) _ (w.source_sub g u v)
    _ t.property).trans (mul_le_mul_of_nonneg_right ?_ (radius_pos w.pos _ _).le)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num; linarith [w.small]) (norm_nonneg _)

include w in
/-- The late comparison solution (ev:XJ) satisfies the true perturbed
equation and the exact boundary condition used in its construction. -/
theorem comparison (hg : Source P.κ h r₀ T J g) (hJ : 0 ≤ J) :
    ∃ Z : ℝ → Pair F,
      GraphExistence.Solves A g (-T) 0 (-T) (Z (-T)) Z ∧
      (∀ t ∈ Icc (-T) 0, ‖Z t‖ ≤ c/2*J*radius h r₀ t) ∧
      (P.κ * τ ≤ h → Z (-T) = 0) ∧
      (h < P.κ * τ → 0 ≤ h → RealPair F P τ p → WeightedProjection.proj F p τ (Z 0) = 0) := by
  let u := ContractingWith.fixedPoint (w.step hg) (w.contract hg)
  have he : w.step hg u = u := (w.contract hg).fixedPoint_isFixedPt
  have hu : ‖u‖ ≤ c/2 * J := by
    have hx := w.step_norm hg hJ u
    rw [he] at hx
    linarith only [hx,mul_le_mul_of_nonneg_right w.small (norm_nonneg u),norm_nonneg u]
  let Z := solution F P p τ h T (w.input g u)
  have hz (t : ℝ) (ht : t ∈ Icc (-T) 0) : w.physical u t = Z t := by
    have he' : (radius h r₀ t)⁻¹ • Z t = u ⟨t,ht⟩ :=
      congrArg (fun f : Curves F T => f ⟨t,ht⟩) he
    rw [physical,projIcc_of_mem _ ht,← he',smul_inv_smul₀ (radius_pos w.pos h t).ne']
  have hi := w.source hg u
  have hs := solution_solves hi w.time p τ
  refine ⟨Z, ⟨hs.1,rfl,?_⟩, ?_,fun hh => solution_initial hh _ _ _,
    fun hh hh' hp => solution_terminal hh hh' hp hi w.time⟩
  · filter_upwards [hs.2.2] with t hv ht
    have hsub : A t (Z t) + g t = (block F P).restrictScalars ℝ (Z t) + w.input g u t := by
      rw [input,Pi.add_apply,errorTerm,hz t ht,sub_apply]
      abel
    rw [hsub]
    exact hv ht
  · intro t ht
    rw [← hz t ht]
    exact (w.physical_norm u t).trans (mul_le_mul_of_nonneg_right hu (radius_pos w.pos _ _).le)

include w in
/-- Variation of constants about the final generator in the unsplit
branch, including equality at the growth cutoff. -/
theorem forward_identity (hh : P.κ*τ ≤ h) (hg : Source P.κ h r₀ T J g)
    (hgi : IntervalIntegrable g volume (-T) 0)
    (hX : GraphExistence.Solves A g (-T) 0 (-T) (X (-T)) X) :
    ∀ t ∈ Icc (-T) 0, X t = S F P (t+T) (X (-T)) +
      solution F P p τ h T (g + errorTerm P A X) t := by
  have ht := neg_nonpos.mpr w.time
  have hc : ContinuousOn X (Icc (-T) 0) := by
    rw [← uIcc_of_le ht]
    exact hX.1.continuousOn
  have he : ContinuousOn (errorTerm P A X) (Icc (-T) 0) :=
    (w.cont.sub continuousOn_const).clm_apply hc
  have hb := hg.add (w.error_source hc (pointwise h w.pos hc)) P.hk
  let G := g + errorTerm P A X
  let L := (block F P).restrictScalars ℝ
  let U := fun t => S F P (t+T) (X (-T))
  let V := solution F P p τ h T G
  have hu := homogeneous_solves F P T (X (-T))
  have hv := solution_solves hb w.time p τ
  have hv₀ : V (-T) = 0 := solution_initial hh _ _ _
  have hs : GraphExistence.Solves (fun _ => L) G (-T) 0 (-T) (X (-T)) (U + V) := by
    refine ⟨hu.1.add hv.1,?_,?_⟩
    · rw [Pi.add_apply, hv₀, add_zero]
      exact hu.2.1
    filter_upwards [hu.2.2,hv.2.2] with t h₁ h₂ ht'
    have hd : HasDerivAt (U+V) ((L (U t) + 0) + (L (V t) + G t)) t :=
      (h₁ ht').add (h₂ ht')
    rw [Pi.add_apply,map_add,add_assoc]
    simpa only [add_zero] using hd
  have hs' : GraphExistence.Solves (fun _ => L) G (-T) 0 (-T) (X (-T)) X := by
    refine ⟨hX.1,rfl,?_⟩
    filter_upwards [hX.2.2] with t hd ht'
    have heq : L (X t) + G t = A t (X t) + g t := by
      unfold G L
      rw [Pi.add_apply,errorTerm,sub_apply]
      abel
    rw [heq]
    exact hd ht'
  obtain ⟨_,_,huniq⟩ := GraphExistence.strong_exists_unique
    (A := fun _ => L) continuousOn_const (hgi.add (he.intervalIntegrable_of_Icc ht))
    (left_mem_Icc.mpr ht) (X (-T))
  exact fun _ ht' => ((huniq X hs').symm.trans (huniq (U + V) hs)) ht'

include w in
/-- Absorb the perturbation directly into the supremum of the
normalized path. This keeps the initial contribution separate from
the source term. -/
theorem forward_bound (hh : P.κ*τ ≤ h) (hg : Source P.κ h r₀ T J g) (hJ : 0 ≤ J)
    (hgi : IntervalIntegrable g volume (-T) 0)
    (hX : GraphExistence.Solves A g (-T) 0 (-T) (X (-T)) X)
    (hM : 0 ≤ M)
    (hS : ∀ t ∈ Icc 0 T, ∀ x, ‖S F P t x‖ ≤ M * Real.exp (h*t) * ‖x‖) :
    ∀ t ∈ Icc (-T) 0, ‖X t‖ ≤ c * J * radius h r₀ t +
      2 * M * (‖X (-T)‖ * radius h r₀ t / radius h r₀ (-T)) := by
  have hc : ContinuousOn X (Icc (-T) 0) := by
    rw [← uIcc_of_le (neg_nonpos.mpr w.time)]
    exact hX.1.continuousOn
  let u := scaled h w.pos hc
  have hr := radius_pos w.pos h (-T)
  have hb := hg.add (w.error_source hc (pointwise h w.pos hc)) P.hk
  have hε := w.err
  have hC := w.coeff
  have hx : ‖u‖ ≤ M * ‖X (-T)‖ / radius h r₀ (-T) + c/4 * (J+ε*‖u‖) := by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr ?_
    intro t
    have ht : (t:ℝ)+T ∈ Icc 0 T := by
      constructor <;> linarith only [t.property.1,t.property.2]
    have hid : Real.exp (h*((t:ℝ)+T)) * radius h r₀ (-T) = radius h r₀ t := by
      rw [radius,radius,mul_left_comm,← Real.exp_add]
      congr 2
      ring
    unfold u
    rw [scaled_norm,inv_mul_le_iff₀ (radius_pos w.pos _ _),mul_comm,add_mul]
    rw [w.forward_identity hh hg hgi hX _ t.property]
    refine (norm_add_le _ _).trans (add_le_add ((hS _ ht _).trans_eq ?_)
      (w.frozen _ (by positivity) _ hb _ t.property))
    rw [← hid]
    field_simp
  have hu : ‖u‖ ≤ c * J + 2 * M * (‖X (-T)‖ / radius h r₀ (-T)) := by
    rw [mul_div_assoc] at hx
    linarith only [hx, mul_le_mul_of_nonneg_right w.small (norm_nonneg u),
      norm_nonneg u, mul_nonneg hC hJ]
  intro t ht
  refine (pointwise h w.pos hc t ht).trans
    ((mul_le_mul_of_nonneg_right hu (radius_pos w.pos _ _).le).trans_eq ?_)
  ring

end Perturbation
end Gsqg.EvolutionFeedback

module

public import Gsqg.LevelComparison
public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

@[expose] public section

/-!
# Uniform bounds for the initial profile of the first strip

Proposition 5.13(iii),(v), Step 5. We allow a different finite graph
bound at every order. The only contraction hypothesis is on the vertical
derivative. This also allows comparison in each fixed order at a fixed
scale. All graph estimates use derivatives within the two closed bands,
so no regular extension beyond either band is needed.
-/

noncomputable section
open Set MeasureTheory
open scoped ContDiff NNReal

namespace Gsqg.FirstGraphBound

open LevelComparison
open LevelGraph (bands plus minus unique_bands smooth_part)

variable {e a b : ℝ} {r : Field}

/-- Only the vertical slope enters the inverse contraction. -/
def Small (e : ℝ) (r : Field) : Prop :=
  ∀ x ∈ domain e, ‖fderivWithin ℝ r (domain e) x (0,1)‖ ≤ 1/2

theorem small_of_first (he : 0 < e) (h : Bounded (domain e) 1 (1/4) r) : Small e r := by
  intro x hx
  have hu : UniqueDiffOn ℝ (domain e) := uniqueDiffOn_univ.prod (unique_bands he)
  have hb := h.bound 1 le_rfl x hx
  rw [← norm_iteratedFDerivWithin_fderivWithin (n := 0) hu hx,
    norm_iteratedFDerivWithin_zero] at hb
  refine ((fderivWithin ℝ r (domain e) x).le_opNorm _).trans ?_
  simpa using hb.trans (by norm_num : (1:ℝ)/4 ≤ 1/2)

section Sheet

/-- One band with a small vertical slope. Horizontal derivatives
need only be bounded. -/
structure Local (a b : ℝ) (r : Field) : Prop where
  width : a < b
  reg : ContDiffOn ℝ 1 r (strip a b)
  slope : ∀ x ∈ strip a b, ‖fderivWithin ℝ r (strip a b) x (0,1)‖ ≤ 1/2

theorem local_of_small (hab : a < b) (hs : Icc a b ⊆ bands e)
    (hr : ContDiffOn ℝ 1 r (domain e)) (h : Small e r) : Local a b r := by
  have hu : strip a b ⊆ domain e := fun _ hx => ⟨trivial,hs hx.2⟩
  refine ⟨hab,hr.mono hu,fun x hx => ?_⟩
  rw [fderivWithin_subset hu (unique_strip hab x hx)
    (hr.differentiableOn one_ne_zero _ (hu hx))]
  exact h x (hu hx)

def sheet (h : Local a b r) : Sheet a b where
  le := h.width.le
  H := displacement r
  A := fun z => height + -((fderivWithin ℝ r (strip a b) (projection z)).comp projection)
  smooth := continuousOn_const.add (((h.reg.continuousOn_fderivWithin
    (unique_strip h.width) le_rfl).comp projection.continuous.continuousOn project).clm_comp
      continuousOn_const).neg
  deriv := fun z hz => height.hasFDerivWithinAt.sub
    (((h.reg.differentiableOn one_ne_zero _ (project hz)).hasFDerivWithinAt).comp z
      projection.hasFDerivWithinAt project)
  K := 1/2
  small := by norm_num
  bound := by
    intro z hz
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    let D := fderivWithin ℝ r (strip a b) (projection z)
    change ‖(0:ℝ) + -(D (0,v))‖ ≤ _
    rw [zero_add,norm_neg,show ((0,v):Point) = v • ((0,1):Point) by simp,
      map_smul,norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_right ((h.slope _ (project hz)).trans (by norm_num))
      (norm_nonneg _)

theorem indicator_integrable (h : Local a b r) {p : ℝ → ℝ} (hp : Continuous p) (z : Point) :
    Integrable ({y | displacement r (z,y) < y}.indicator ((Icc a b).indicator p)) := by
  let A := sheet h
  have hi : Integrable ((Icc a b).indicator p) :=
    (integrable_indicator_iff measurableSet_Icc).mpr hp.integrableOn_Icc
  refine (hi.indicator (measurableSet_Ioi (a := A.invY z))).congr
    (Filter.Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ Icc a b
  · change (Ioi (A.invY z)).indicator _ y = {v | A.H (z,v)<v}.indicator _ y
    simp only [indicator,mem_Ioi,mem_ofPred_eq,A.threshold_iff trivial hy]
  · simp [indicator,hy]

theorem split (ha : Local (1-e) (1+e) r) (hb : Local (-1-e) (-1+e) r)
    {p : ℝ → ℝ} (hp : Continuous p)
    (hs : (plus e).indicator p + (minus e).indicator p = p) :
    scalar ((plus e).indicator p) r + scalar ((minus e).indicator p) r = scalar p r := by
  unfold plus minus at hs ⊢
  funext z
  simp only [Pi.add_apply,scalar,LevelGraph.levels]
  rw [← integral_add' (indicator_integrable ha hp z) (indicator_integrable hb hp z),
    ← indicator_add',hs]

end Sheet

/-- A pair of physical graphs. The right graph supplies one additional
derivative to control evaluation at displaced inverse labels. -/
structure Pair (e : ℝ) (n : ℕ) (C : ℝ) where
  R : Field
  S : Field
  δ : ℝ≥0
  size : δ ≤ 1
  right : Bounded (domain e) (n+2) C S
  error : Bounded (domain e) (n+1) δ (R-S)
  leftSlope : Small e R
  rightSlope : Small e S

namespace Pair

variable {n : ℕ} {C : ℝ}

theorem base (i : Pair e n C) : ContDiffOn ℝ 1 i.S (domain e) :=
  i.right.reg.of_le (by exact_mod_cast (show 1 ≤ n+2 from by omega))

theorem perturbed (i : Pair e n C) : ContDiffOn ℝ 1 i.R (domain e) := by
  have hd : ContDiffOn ℝ 1 (i.R-i.S) (domain e) := i.error.reg.of_le (by simp)
  simpa using hd.add i.base

theorem left (i : Pair e n C) (hab : a < b) (hs : Icc a b ⊆ bands e) : Local a b i.R :=
  local_of_small hab hs i.perturbed i.leftSlope

theorem rightBand (i : Pair e n C) (hab : a < b) (hs : Icc a b ⊆ bands e) : Local a b i.S :=
  local_of_small hab hs i.base i.rightSlope

theorem jets (he : 0 < e) (hab : a < b) (hs : Icc a b ⊆ bands e) (C : ℝ) :
    Jets (Pair.δ (e := e) (n := n) (C := C)) (strip a b) (n+1) Pair.R Pair.S := by
  have hu : UniqueDiffOn ℝ (domain e) := uniqueDiffOn_univ.prod (unique_bands he)
  have hsub : strip a b ⊆ domain e := fun _ h => ⟨trivial,hs h.2⟩
  refine Jets.of_difference (unique_strip hab) (convex_univ.prod (convex_Icc ..))
    Pair.size (abs_nonneg C) ?_ (fun i => i.error.mono hsub (unique_strip hab) hu)
  intro i
  have hb := i.right.mono hsub (unique_strip hab) hu
  exact ⟨hb.reg,fun k hk x hx => (hb.bound k hk x hx).trans (le_abs_self C)⟩

theorem compare (he : 0 < e) (hab : a < b) (hs : Icc a b ⊆ bands e) (C : ℝ) :
    Comparison (Pair.δ (e := e) (n := n) (C := C)) n
      (fun i => sheet (i.left hab hs)) (fun i => sheet (i.rightBand hab hs)) := by
  have hj := jets (n := n) he hab hs C
  refine ⟨hab,fun _ => ⟨le_rfl,le_rfl⟩,?_,?_⟩
  · obtain ⟨K,hK,_,_,hk⟩ := hj.base
    refine ⟨2*(1+K),by positivity,?_⟩
    intro i x y
    let A := sheet (i.left hab hs)
    let B := sheet (i.rightBand hab hs)
    let v := A.clip (A.invY x)
    have hv := A.clip_mem (A.invY x)
    have hd := (B.contract (u := y) trivial).dist_le_of_fixedPoint (A.invY x)
      (y := B.invY y) (B.fixed trivial)
    have h₁ : dist (A.invY x) (B.extH (y,A.invY x)) ≤ (1+K)*(i.δ+dist x y) := by
      have hh : x.2 - i.R (x.1,v) = A.invY x := A.fixed trivial
      change dist (A.invY x) (y.2 - i.S (y.1,v)) ≤ _
      rw [← hh]
      have hxy := hk i (x.1,v) (y.1,v) ⟨trivial,hv⟩ ⟨trivial,hv⟩
      rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg] at hxy
      refine (dist_sub_sub_le _ _ _ _).trans ?_
      rw [Prod.dist_eq] at *
      exact (add_le_add (le_max_right _ _) hxy).trans (by
        nlinarith [i.δ.coe_nonneg,le_max_left (dist x.1 y.1) (dist x.2 y.2)])
    change _ ≤ _ / (1-((1/2 : ℝ≥0):ℝ)) at hd
    norm_num at hd
    change dist (A.invY x) (B.invY y) ≤ _
    linarith
  · have hu : UniqueDiffOn ℝ (Slab a b) := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hab)
    have hd := (hj.deriv (unique_strip hab)).precomp (unique_strip hab) hu projection project
    exact (Jets.const hu height).add ((hd.comp (Jets.const hu projection) hu).neg hu) hu

end Pair

/-- Recombine the two smooth densities after comparing each inverse
separately. The estimates are uniform in the pair of graphs. -/
theorem combined (B : Weighted.Front) (he : B.ε ≤ 1/10) (n : ℕ) (C : ℝ) :
    Jets (Pair.δ (e := B.ε) (n := n) (C := C)) univ (n+1)
      (fun i => scalar (Weighted.p B) i.R) (fun i => scalar (Weighted.p B) i.S) := by
  let e := B.ε
  let p := Weighted.p B
  have hp := LevelVelocity.smooth_p B
  have hs := LevelVelocity.support_p B
  have hpos : 0 < e := B.small.1
  have ha : 1-e < 1+e := by linarith
  have hb : -1-e < -1+e := by linarith
  have hd : Disjoint (plus e) (minus e) := by
    refine Set.disjoint_left.mpr ?_
    intro y hy hz
    linarith [show 1-e ≤ y from hy.1,show y ≤ -1+e from hz.2,show e ≤ 1/10 from he]
  have heq : (plus e).indicator p + (minus e).indicator p = p := by
    rw [Pi.add_def,← indicator_union_of_disjoint hd]
    ext y
    by_cases hy : y ∈ plus e ∪ minus e
    · exact indicator_of_mem hy _
    · rw [indicator_of_notMem hy]
      exact (hs y (fun h => hy (h.elim (fun h => Or.inl (interior_subset h))
        (fun h => Or.inr (interior_subset h))))).symm
  have h₁ := Pair.compare (n := n) hpos ha subset_union_left C
  have h₂ := Pair.compare (n := n) hpos hb subset_union_right C
  have hplus : Jets (Pair.δ (e := e) (n := n) (C := C)) univ (n+1)
      (fun i => scalar ((plus e).indicator p) i.R)
      (fun i => scalar ((plus e).indicator p) i.S) := by
    apply h₁.levels_jets (smooth_part isClosed_Icc isClosed_Icc hd heq hp)
    intro y hy
    by_cases h : y ∈ plus e
    · change (plus e).indicator p y = 0
      rw [indicator_of_mem h]
      exact hs y (fun h' => h'.elim hy (fun hy => Set.disjoint_left.mp hd h (interior_subset hy)))
    · exact indicator_of_notMem h _
  have hminus : Jets (Pair.δ (e := e) (n := n) (C := C)) univ (n+1)
      (fun i => scalar ((minus e).indicator p) i.R)
      (fun i => scalar ((minus e).indicator p) i.S) := by
    apply h₂.levels_jets (smooth_part isClosed_Icc isClosed_Icc hd.symm
      ((add_comm _ _).trans heq) hp)
    intro y hy
    by_cases h : y ∈ minus e
    · change (minus e).indicator p y = 0
      rw [indicator_of_mem h]
      exact hs y (fun h' => h'.elim (fun hy => Set.disjoint_left.mp hd (interior_subset hy) h) hy)
    · exact indicator_of_notMem h _
  have hR : (fun i : Pair e n C => scalar ((plus e).indicator p) i.R +
      scalar ((minus e).indicator p) i.R) = fun i => scalar p i.R :=
    funext fun i => split (i.left ha subset_union_left) (i.left hb subset_union_right)
      hp.continuous heq
  have hS : (fun i : Pair e n C => scalar ((plus e).indicator p) i.S +
      scalar ((minus e).indicator p) i.S) = fun i => scalar p i.S :=
    funext fun i => split (i.rightBand ha subset_union_left) (i.rightBand hb subset_union_right)
      hp.continuous heq
  rw [← hR,← hS]
  exact hplus.add hminus uniqueDiffOn_univ

/-- Two-profile version of LevelComparison.terminal with an arbitrary
upper bound C at order n+2. The same K controls the Lipschitz dependence
on the perturbation at order n+1. -/
theorem comparison (B : Weighted.Front) (he : B.ε ≤ 1/10) (n : ℕ) (C : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (δ : ℝ≥0), δ ≤ 1 → ∀ R S : Field,
      Bounded (domain B.ε) (n+2) C S → Bounded (domain B.ε) (n+1) δ (R-S) →
      Small B.ε R → Small B.ε S →
      Bounded univ (n+1) K (scalar (Weighted.p B) R) ∧
      Bounded univ (n+1) K (scalar (Weighted.p B) S) ∧
      Bounded univ (n+1) (K*δ) (scalar (Weighted.p B) R - scalar (Weighted.p B) S) := by
  obtain ⟨K,hK,h⟩ := (combined B he n C).difference uniqueDiffOn_univ
  exact ⟨K,hK,fun δ hd R S hS hE hR hS' => h ⟨R,S,δ,hd,hS,hE,hR,hS'⟩⟩

theorem single (B : Weighted.Front) (he : B.ε ≤ 1/10) (n : ℕ) (C : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : Field, Bounded (domain B.ε) (n+2) C r →
      Small B.ε r → Bounded univ (n+1) K (scalar (Weighted.p B) r) := by
  obtain ⟨K,hK,h⟩ := comparison B he n C
  refine ⟨K,hK,fun r hr hs => (h 0 zero_le_one r r hr ?_ hs hs).1⟩
  rw [sub_self]
  refine ⟨contDiffOn_const,?_⟩
  intro k hk x hx
  cases k with
  | zero => rw [norm_iteratedFDerivWithin_zero]; simp
  | succ k =>
    change ‖iteratedFDerivWithin ℝ (k+1) (fun _ : Point => (0:ℝ)) (domain B.ε) x‖ ≤ _
    rw [iteratedFDerivWithin_const_of_ne (by omega : k+1 ≠ 0)]
    simp

/-- A common sequence of constants, chosen before the graph r. -/
theorem regular_vertical (B : Weighted.Front) (he : B.ε ≤ 1/10) (C : ℕ → ℝ) :
    ∃ K : ℕ → ℝ, ∀ r : Field, (∀ n, Bounded (domain B.ε) n (C n) r) →
      Small B.ε r →
      ContDiff ℝ ∞ (scalar (Weighted.p B) r) ∧
      ∀ k z, ‖iteratedFDeriv ℝ k (scalar (Weighted.p B) r) z‖ ≤ K k := by
  choose K hK h using fun n => single B he n (C (n+2))
  refine ⟨K,fun r hr hs => ?_⟩
  have hu (n : ℕ) := h n r (hr _) hs
  refine ⟨contDiff_infty.mpr (fun n => ?_),fun k z => ?_⟩
  · exact (contDiffOn_univ.mp (hu n).reg).of_le (by simp)
  · simpa only [iteratedFDerivWithin_univ] using
      (hu k).bound k (Nat.le_succ _) z (mem_univ z)

/-- Version accepting a small first-order graph norm on the physical
bands. No common smallness threshold is imposed on higher derivatives. -/
theorem regular (B : Weighted.Front) (he : B.ε ≤ 1/10) (C : ℕ → ℝ) :
    ∃ K : ℕ → ℝ, ∀ r : Point → ℝ, (∀ n, Bounded (domain B.ε) n (C n) r) →
      Bounded (domain B.ε) 1 (1/4) r →
      ContDiff ℝ ∞ (scalar (Weighted.p B) r) ∧
      ∀ k z, ‖iteratedFDeriv ℝ k (scalar (Weighted.p B) r) z‖ ≤ K k := by
  obtain ⟨K,h⟩ := regular_vertical B he C
  exact ⟨K,fun r hr hs => h r hr (small_of_first B.small.1 hs)⟩


section Continuity
open Filter Topology

/-- In (v), uniform convergence on the bands through order n+1 gives
convergence on the whole plane through that order. Only the limit
graph needs a bound at order n+2. -/
theorem uniform (B : Weighted.Front) (he : B.ε ≤ 1/10)
    {ι : Type*} {l : Filter ι} {u : ι → Field} {n : ℕ} {C : ℝ}
    (hr : Bounded (domain B.ε) (n+2) C r) (hs : Small B.ε r)
    (hv : ∀ i, Small B.ε (u i))
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l, Bounded (domain B.ε) (n+1) δ (u i-r))
    (k : ℕ) (hk : k ≤ n+1) :
    TendstoUniformly (fun i => iteratedFDeriv ℝ k (scalar (Weighted.p B) (u i)))
      (iteratedFDeriv ℝ k (scalar (Weighted.p B) r)) l := by
  obtain ⟨K,hK,hb⟩ := comparison B he n C
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  let δ : ℝ≥0 := ⟨min 1 (ε/(1+K)),by positivity⟩
  have hδ : (0:ℝ) < δ := lt_min one_pos (by positivity)
  have hd : δ ≤ 1 := by exact_mod_cast (show (δ:ℝ) ≤ 1 from min_le_left _ _)
  have hsmall : K*(δ:ℝ) < ε := by
    have ht' : (δ:ℝ) * (1+K) ≤ ε :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    linarith
  filter_upwards [h δ hδ] with i hi z
  obtain ⟨h₁,h₂,h₃⟩ := hb δ hd (u i) r hr hi (hv i) hs
  have hh := h₃.bound k hk z (mem_univ z)
  rw [iteratedFDerivWithin_sub_apply
    (h₁.reg.of_le (by exact_mod_cast hk) z trivial)
    (h₂.reg.of_le (by exact_mod_cast hk) z trivial) uniqueDiffOn_univ (mem_univ z),
    iteratedFDerivWithin_univ,iteratedFDerivWithin_univ,← dist_eq_norm,dist_comm] at hh
  exact hh.trans_lt hsmall

/-- Continuous dependence in the product of the uniform topologies
of the physical jets at time zero. -/
theorem continuous (B : Weighted.Front) (he : B.ε ≤ 1/10)
    {P : Type*} [TopologicalSpace P] {u : P → Field} {C : ℕ → ℝ}
    (hu : ∀ p n, Bounded (domain B.ε) n (C n) (u p)) (hv : ∀ p, Small B.ε (u p))
    (h : ∀ p n, ∀ δ : ℝ, 0 < δ → ∀ᶠ q in 𝓝 p, Bounded (domain B.ε) n δ (u q-u p))
    (k : ℕ) :
    Continuous (fun p => UniformFun.ofFun (iteratedFDeriv ℝ k (scalar (Weighted.p B) (u p)))) := by
  rw [continuous_iff_continuousAt]
  intro p
  exact UniformFun.tendsto_iff_tendstoUniformly.mpr
    (uniform B he (n := k) (hu p _) (hv p) hv (h p _) k (Nat.le_succ _))

end Continuity
end Gsqg.FirstGraphBound

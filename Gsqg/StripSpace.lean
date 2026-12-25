module

public import Gsqg.Compactness
public import Gsqg.Plateau
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.UniformSpace.Pi
public import Mathlib.Topology.ContinuousMap.LocallyConvex
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-!
# The outer strip space in `ou:X`

We retain all iterated derivatives of the periodic lift as coordinates. Their
topology is uniform convergence on compact subsets of the plane, separately for
each order. Derivative consistency is imposed on the whole plane, so the seams
of the period cell require no separate boundary conditions. The index 0 is the
first strip. Its profile varies while its amplitude stays fixed.
-/

noncomputable section
open Set Filter Metric Real
open scoped Topology ContDiff NNReal

namespace Gsqg.StripSpace

/-- Global derivative consistency is a closed condition in the compact-open
topology. Around each point use the closed graph on a compact ball. -/
theorem closed_graph {F P : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace P] {f : P → C(Point,F)} {d : P → C(Point, Point →L[ℝ] F)}
    (hf : Continuous f) (hd : Continuous d) :
    IsClosed {p | ∀ x, HasFDerivAt (f p) (d p x) x} := by
  apply isClosed_of_closure_subset
  intro p hp x
  let B := closedBall x 1
  have hB : B ∈ 𝓝 x := closedBall_mem_nhds _ one_pos
  let i : C(B, Point) := ⟨Subtype.val, continuous_subtypeVal⟩
  let f₀ : P → C(B,F) := fun q => (f q).comp i
  let d₀ : P → C(B,Point →L[ℝ] F) := fun q => (d q).comp i
  have hcf : Continuous f₀ := (ContinuousMap.continuous_precomp i).comp hf
  have hcd : Continuous d₀ := (ContinuousMap.continuous_precomp i).comp hd
  have hset := Compactness.closed_derivative_graph (convex_closedBall x 1) hcf hcd
  have hsub : {q | ∀ z, HasFDerivAt (f q) (d q z) z} ⊆
      {q | ∀ z ∈ B, HasFDerivWithinAt (Compactness.rep (f₀ q)) (Compactness.rep (d₀ q) z) B z} := by
    intro q hq z hz
    rw [Compactness.rep_of_mem _ hz]
    apply (hq z).hasFDerivWithinAt.congr' _ hz
    intro y hy
    rw [Compactness.rep_of_mem _ hy]
    rfl
  have h := (closure_minimal hsub hset hp x (mem_of_mem_nhds hB)).hasFDerivAt hB
  rw [Compactness.rep_of_mem _ (mem_of_mem_nhds hB)] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [hB] with y hy
  rw [Compactness.rep_of_mem _ hy]
  rfl

abbrev Tensor (n : ℕ) := Point [×n]→L[ℝ] ℝ
abbrev Profile := ∀ n : ℕ, C(Point, Tensor n)

def unpack (n : ℕ) : Tensor (n+1) ≃ₗᵢ[ℝ] Point →L[ℝ] Tensor n :=
  continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => Point) ℝ

def base : Tensor 0 ≃ₗᵢ[ℝ] ℝ := continuousMultilinearCurryFin0 ℝ Point ℝ

theorem finite_tensor (n : ℕ) : FiniteDimensional ℝ (Tensor n) := by
  induction n with
  | zero => exact base.symm.toLinearEquiv.finiteDimensional
  | succ n ih =>
    let : FiniteDimensional ℝ (Tensor n) := ih
    exact Module.Finite.equiv (unpack n).symm.toLinearEquiv

def value (p : Profile) (x : Point) : ℝ := base (p 0 x)

theorem continuous_value (x : Point) : Continuous fun p : Profile => value p x :=
  base.continuous.comp ((continuous_apply 0).eval_const x)

def derived (n : ℕ) (p : Profile) : C(Point, Point →L[ℝ] Tensor n) :=
  (⟨unpack n, (unpack n).continuous⟩ : C(Tensor (n+1), _)).comp (p (n+1))

def bounded (R : ℕ → ℝ) : Set Profile :=
  {p | (∀ n x, ‖p n x‖ ≤ R n) ∧ ∀ n x, HasFDerivAt (p n) (derived n p x) x}

theorem closed_bounded (R : ℕ → ℝ) : IsClosed (bounded R) := by
  unfold bounded
  rw [ofPred_and]
  apply IsClosed.inter
  · simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun x =>
      isClosed_le (((continuous_apply i).eval_const x).norm) continuous_const
  · rw [ofPred_forall]
    refine isClosed_iInter fun n => closed_graph (continuous_apply n)
      (show Continuous (derived n) from ?_)
    exact (ContinuousMap.continuous_postcomp
      (⟨unpack n, (unpack n).continuous⟩ : C(Tensor (n+1), _))).comp (continuous_apply (n+1))

theorem compact_bounded (R : ℕ → ℝ) : IsCompact (bounded R) := by
  let : ∀ n, ProperSpace (Tensor n) := fun n => by
    let : FiniteDimensional ℝ (Tensor n) := finite_tensor n
    exact FiniteDimensional.proper ℝ _
  have h : IsCompact (univ.pi (fun n : ℕ => {f : C(Point,Tensor n) |
      (∀ x, ‖f x‖ ≤ R n) ∧ LipschitzWith (R (n+1)).toNNReal f})) :=
    isCompact_univ_pi fun n => Compactness.compact_lipschitz _ _
  refine h.of_isClosed_subset (closed_bounded R) ?_
  intro p hp n _
  refine ⟨hp.1 n, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have hb (z : Point) (_ : z ∈ (univ : Set Point)) :
      ‖derived n p z‖ ≤ (R (n+1)).toNNReal := by
    change ‖unpack n (p (n+1) z)‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    exact (hp.1 _ _).trans (Real.le_coe_toNNReal _)
  rw [dist_eq_norm, dist_eq_norm]
  exact (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (hp.2 n z).hasFDerivWithinAt) hb (mem_univ y) (mem_univ x)

theorem convex_bounded (R : ℕ → ℝ) : Convex ℝ (bounded R) := by
  intro p hp q hq a b ha hb hab
  constructor
  · intro n x
    change ‖a • p n x + b • q n x‖ ≤ R n
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (hp.1 n x) ha)
      (mul_le_mul_of_nonneg_left (hq.1 n x) hb))
    rw [← add_mul, hab, one_mul]
  · intro n x
    exact ((hp.2 n x).const_smul a).add ((hq.2 n x).const_smul b)

theorem value_derivatives {R : ℕ → ℝ} {p : Profile} (hp : p ∈ bounded R) (n : ℕ) :
    iteratedFDeriv ℝ n (value p) = p n := by
  induction n with
  | zero =>
    funext x
    exact base.symm_apply_apply (p 0 x)
  | succ n ih =>
    rw [iteratedFDeriv_succ_eq_comp_left, ih]
    funext x
    rw [Function.comp_apply, (hp.2 n x).fderiv]
    exact (unpack n).symm_apply_apply (p (n+1) x)

theorem smooth_value {R : ℕ → ℝ} {p : Profile} (hp : p ∈ bounded R) :
    ContDiff ℝ ∞ (value p) := by
  apply contDiff_of_differentiable_iteratedFDeriv
  intro n _
  rw [value_derivatives hp n]
  exact fun x => (hp.2 n x).differentiableAt

def ofSmooth (f : Field) (hf : ContDiff ℝ ∞ f) : Profile :=
  fun n => ⟨iteratedFDeriv ℝ n f, hf.continuous_iteratedFDeriv (by simp)⟩

theorem ofSmooth_mem (f : Field) (hf : ContDiff ℝ ∞ f) (R : ℕ → ℝ)
    (hR : ∀ n x, ‖iteratedFDeriv ℝ n f x‖ ≤ R n) : ofSmooth f hf ∈ bounded R :=
  ⟨hR, fun n x => (hf.differentiable_iteratedFDeriv (m := n) (by simp) x).hasFDerivAt⟩


/-- A single factor of the compact set. The two sets specify the plateau
and the zero region respectively. -/
def profiles (R : ℕ → ℝ) (A B : Set Point) : Set Profile :=
  {p | p ∈ bounded R ∧ Periodic (value p) ∧ (∀ x, value p (-x) = value p x) ∧
    (∀ x, value p x ∈ Icc (0 : ℝ) 1) ∧ (∀ x ∈ A, value p x = 1) ∧
    (∀ x ∈ B, value p x = 0)}

theorem compact_profiles (R : ℕ → ℝ) (A B : Set Point) : IsCompact (profiles R A B) := by
  unfold profiles Periodic
  rw [ofPred_and]
  apply (compact_bounded R).inter_right
  simp only [ofPred_and, ofPred_forall]
  refine IsClosed.inter ?_ (.inter ?_ (.inter ?_ (.inter ?_ ?_)))
  · exact isClosed_iInter fun x => isClosed_iInter fun k =>
      isClosed_eq (continuous_value _) (continuous_value x)
  · exact isClosed_iInter fun x => isClosed_eq (continuous_value _) (continuous_value x)
  · exact isClosed_iInter fun x => isClosed_Icc.preimage (continuous_value x)
  · exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_eq (continuous_value x) continuous_const
  · exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_eq (continuous_value x) continuous_const

theorem value_add_smul (a b : ℝ) (p q : Profile) (z : Point) :
    value (a • p + b • q) z = a * value p z + b * value q z := by
  change base (a • p 0 z + b • q 0 z) = _
  rw [map_add, map_smul, map_smul]
  rfl

theorem convex_profiles (R : ℕ → ℝ) (A B : Set Point) : Convex ℝ (profiles R A B) := by
  intro p hp q hq a b ha hb hab
  obtain ⟨hp₁, hp₂, hp₃, hp₄, hp₅, hp₆⟩ := hp
  obtain ⟨hq₁, hq₂, hq₃, hq₄, hq₅, hq₆⟩ := hq
  refine ⟨convex_bounded R hp₁ hq₁ ha hb hab, ?_, ?_, ?_, ?_, ?_⟩
  · intro x k
    rw [value_add_smul, value_add_smul, hp₂ x k, hq₂ x k]
  · intro x
    rw [value_add_smul, value_add_smul, hp₃, hq₃]
  · intro x
    rw [value_add_smul]
    exact convex_Icc (0 : ℝ) 1 (hp₄ x) (hq₄ x) ha hb hab
  · intro x hx
    rw [value_add_smul, hp₅ x hx, hq₅ x hx, mul_one, mul_one, hab]
  · intro x hx
    rw [value_add_smul, hp₆ x hx, hq₆ x hx, mul_zero, mul_zero, add_zero]

/-- Separate all-order bounds at each scale and a common bound for each
order once the strip is sufficiently thin. -/
structure Parameters where
  α : ℝ
  δ : ℝ
  c : ℝ
  C : ℝ
  L : ℕ → ℝ
  threshold : ℕ → ℝ
  fixedBound : ℕ → ℕ → ℝ
  commonBound : ℕ → ℝ

namespace Parameters

variable (b : Parameters)

def width (n : ℕ) := exp (-√(b.L n))

def cap (n : ℕ) := FlatSum.orderCap b.threshold (n+2) (b.L (n+1))

def laterBound (n k : ℕ) : ℝ :=
  (if k ≤ b.cap n then min (b.fixedBound (n+1) k) (b.commonBound k)
    else b.fixedBound (n+1) k) / b.width n ^ k

def first : Set Profile :=
  profiles (b.fixedBound 0) {x | |x.2| ≤ 3 / 4 * b.δ}
    {x | x ∈ cell ∧ 5 / 4 * b.δ ≤ |x.2|}

def later (n : ℕ) : Set Profile :=
  profiles (b.laterBound n)
    {x | |x.1| ≤ 1 / 2 * Plateau.horizontal b.α (b.L n) ∧ |x.2| ≤ 3 / 4 * b.width n}
    {x | x ∈ cell ∧ ¬(|x.1| ≤ Plateau.horizontal b.α (b.L n) ∧ |x.2| ≤ 5 / 4 * b.width n)}

def amps (n : ℕ) := Icc (exp (-b.C * b.L n)) (exp (-b.c * b.L n))

abbrev Data := Profile × (ℕ → ℝ × Profile)

def space : Set Data := b.first ×ˢ univ.pi fun n => b.amps n ×ˢ b.later n

def amplitude (x : Data) : ℕ → ℝ
  | 0 => b.δ ^ b.α
  | n+1 => (x.2 n).1

def component (x : Data) : ℕ → Profile
  | 0 => x.1
  | n+1 => (x.2 n).2

def profile (x : Data) (n : ℕ) : Field := value (component x n)

theorem compact_space : IsCompact b.space :=
  (compact_profiles _ _ _).prod (isCompact_univ_pi fun _ =>
    isCompact_Icc.prod (compact_profiles _ _ _))

theorem convex_space : Convex ℝ b.space :=
  (convex_profiles _ _ _).prod (convex_pi fun _ _ =>
    (convex_Icc _ _).prod (convex_profiles _ _ _))

theorem locally_convex : LocallyConvexSpace ℝ Data := inferInstance
open TopologicalSpace
open scoped Uniformity

private theorem countable_product (A : ℕ → Type*) [∀ i, TopologicalSpace (A i)]
    [∀ i, MetrizableSpace (A i)] : MetrizableSpace (∀ i, A i) := by
  let : ∀ i, UniformSpace (A i) := fun i => pseudoMetrizableSpaceUniformity (A i)
  have : ∀ i, IsCountablyGenerated (𝓤 (A i)) :=
    fun i => pseudoMetrizableSpaceUniformity_countably_generated (A i)
  have : IsCountablyGenerated (𝓤 (∀ i, A i)) := inferInstance
  exact PseudoMetrizableSpace.toMetrizableSpace

theorem metrizable : MetrizableSpace b.space := by
  let : MetrizableSpace Profile := countable_product (fun n => C(Point, Tensor n))
  let : MetrizableSpace (ℕ → ℝ × Profile) := countable_product (fun _ => ℝ × Profile)
  exact MetrizableSpace.subtype b.space

/-- The geometric part of `ou:X` in the exact form used by the common
witness of §7. No component is replaced when constructing the datum. -/
theorem stripBounds {x : Data} (hx : x ∈ b.space) :
    Plateau.StripBounds b.α b.δ b.c b.C b.L b.threshold (b.amplitude x) (profile x) := by
  have hfirst := hx.1
  have hlater (n : ℕ) : (x.2 n).2 ∈ b.later n := (hx.2 n (mem_univ _)).2
  refine ⟨rfl, fun n => (hx.2 n (mem_univ _)).1, ?_, ?_, ?_, hfirst.2.2.2.2.1, ?_, ?_, ?_⟩
  · rintro (_ | n)
    · exact ⟨smooth_value hfirst.1, hfirst.2.1⟩
    · exact ⟨smooth_value (hlater n).1, (hlater n).2.1⟩
  · rintro (_ | n)
    · exact hfirst.2.2.1
    · exact (hlater n).2.2.1
  · rintro (_ | n)
    · exact hfirst.2.2.2.1
    · exact (hlater n).2.2.2.1
  · exact fun n z h₁ h₂ => (hlater n).2.2.2.2.1 z ⟨h₁,h₂⟩
  · intro n z hz hne
    by_contra h
    exact hne ((hlater n).2.2.2.2.2 z ⟨hz,h⟩)
  · intro k
    refine ⟨|b.commonBound k|, abs_nonneg _, ?_⟩
    intro n hk z _
    change b.width n ^ k * ‖iteratedFDeriv ℝ k (value (x.2 n).2) z‖ ≤ _
    rw [value_derivatives (hlater n).1 k, mul_comm]
    have h := (hlater n).1.1 k z
    rw [laterBound, ite_eq_left (show k ≤ b.cap n from hk)] at h
    have hw : 0 < b.width n := exp_pos _
    exact ((le_div_iff₀ (pow_pos hw k)).mp h).trans
      ((min_le_right _ _).trans (le_abs_self _))

end Parameters
end Gsqg.StripSpace

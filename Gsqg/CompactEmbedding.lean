module

public import Gsqg.StripSeries
public import Gsqg.StripNonempty
public import Gsqg.Quotient
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Dynamics.FixedPoints.Basic

@[expose] public section

/-!
# A normed model for the compact convex set in ou:map

The map reads the amplitude and the scalar on the closed period square at
every index. It recovers the periodic lift and all of its derivatives by the
defining identities of the compact set. Multiplication by positive weights
depending only on the index gives a norm-continuous embedding. Compactness
then identifies the induced topology with the original topology on all jets.

The final reduction isolates the remaining normed-space fixed point theorem.
-/

noncomputable section
open Set Filter Function
open scoped Topology BoundedContinuousFunction

namespace Gsqg.CompactEmbedding

/-- Encode continuous coordinates of a compact space in a single normed
space. The weights depend only on the coordinate maps and are strictly
positive even for identically zero coordinates. -/
theorem weighted_coordinates {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (F : ℕ → C(X,E)) :
    ∃ (w : ℕ → ℝ) (B : X → ℕ →ᵇ E), (∀ j, 0 < w j) ∧ Continuous B ∧
      (∀ x j, B x j = w j • F j x) ∧ ∀ x j, ‖B x j‖ ≤ (1/2 : ℝ)^j := by
  let w : ℕ → ℝ := fun j => (1/2 : ℝ)^j / (1 + ‖F j‖)
  have hw (j : ℕ) : 0 < w j := by unfold w; positivity
  have bound (x : X) (j : ℕ) : ‖w j • F j x‖ ≤ (1/2 : ℝ)^j := by
    rw [norm_smul, Real.norm_of_nonneg (hw j).le]
    calc
      w j * ‖F j x‖ ≤ w j * (1 + ‖F j‖) :=
        mul_le_mul_of_nonneg_left ((F j).norm_coe_le_norm x |>.trans
          (le_add_of_nonneg_left zero_le_one)) (hw j).le
      _ = (1/2 : ℝ)^j := div_mul_cancel₀ _ (by positivity)
  let B (x : X) : ℕ →ᵇ E := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun j => w j • F j x) 1 fun j =>
      (bound x j).trans (pow_le_one₀ (by norm_num) (by norm_num))
  refine ⟨w, B, hw, ?_, fun _ _ => rfl, bound⟩
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ))
      (by norm_num)).eventually (gt_mem_nhds (show 0 < ε/4 by positivity)))
  have hhead : ∀ᶠ y in 𝓝 x, ∀ j ∈ Finset.range N, dist (B y j) (B x j) < ε/2 := by
    apply (eventually_all_finset _).mpr
    intro j _
    have hj : Continuous fun y => B y j := continuous_const.smul (F j).continuous
    exact Metric.tendsto_nhds.mp hj.continuousAt _ (half_pos hε)
  filter_upwards [hhead] with y hy
  refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (half_pos hε).le).mpr ?_)
    (half_lt_self hε)
  intro j
  rcases lt_or_ge j N with h | h
  · exact (hy j (Finset.mem_range.mpr h)).le
  · refine (dist_le_norm_add_norm _ _).trans ?_
    have hj := hN j h
    have h₁ : ‖B y j‖ ≤ ε/4 := (bound y j).trans hj.le
    have h₂ : ‖B x j‖ ≤ ε/4 := (bound x j).trans hj.le
    linarith

/-- The exact normed-space input used in the reduction. -/
def CompactConvexFixedPoint (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ K : Set E, IsCompact K → Convex ℝ K → K.Nonempty →
    ∀ f : C(K,K), ∃ x, IsFixedPt f x

/-- Fixed points pull back along any homeomorphism. -/
theorem pullback {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (h : ∀ g : C(Y,Y), ∃ y, IsFixedPt g y) (f : C(X,X)) : ∃ x, IsFixedPt f x := by
  let g : C(Y,Y) := ⟨fun y => e (f (e.symm y)),
    e.continuous.comp (f.continuous.comp e.symm.continuous)⟩
  obtain ⟨y,hy⟩ := h g
  refine ⟨e.symm y, e.injective ?_⟩
  rw [e.apply_symm_apply]
  exact hy

end Gsqg.CompactEmbedding

namespace Gsqg.StripSpace.Parameters

open Gsqg.CompactEmbedding
local instance : CompactSpace cell := isCompact_iff_compactSpace.mp isCompact_Icc

abbrev Coordinate := ℝ × C(cell, ℝ)
abbrev Model := ℕ →ᵇ Coordinate

variable (b : Parameters)

/-- Retain the first profile, with its prescribed amplitude, as coordinate 0. -/
def coordinate (j : ℕ) : C(b.space, Coordinate) where
  toFun x := (b.amplitude x j, ⟨fun z => profile x j z,
    (((b.stripBounds x.property).regular j).1.continuous.comp continuous_subtypeVal)⟩)
  continuous_toFun := by
    refine (b.continuous_amplitude j).prodMk ?_
    let i : C(cell, Point) := ⟨Subtype.val, continuous_subtypeVal⟩
    let t : C(Tensor 0, ℝ) := ⟨base, base.continuous⟩
    exact (ContinuousMap.continuous_postcomp t).comp
      ((ContinuousMap.continuous_precomp i).comp
        ((continuous_apply 0).comp (b.continuous_component j)))

theorem coordinates_separate {x y : b.space}
    (h : ∀ j, b.coordinate j x = b.coordinate j y) : x = y := by
  have hv (j : ℕ) : profile x j = profile y j := by
    funext z
    obtain ⟨w,hw,k,rfl⟩ := Gsqg.Quotient.exists_cell z
    rw [((b.stripBounds x.property).regular j).2 w k,
        ((b.stripBounds y.property).regular j).2 w k]
    exact DFunLike.congr_fun (congrArg Prod.snd (h j)) (⟨w, hw⟩ : cell)
  have hc (j : ℕ) : component x j = component y j := by
    funext n
    apply ContinuousMap.ext
    intro z
    have hd := congrArg (fun f => iteratedFDeriv ℝ n f) (hv j)
    rw [b.component_derivatives, b.component_derivatives] at hd
    exact congrFun hd z
  apply Subtype.ext
  refine Prod.ext (hc 0) ?_
  funext n
  have h₁ := congrArg Prod.fst (h (n+1))
  exact Prod.ext h₁ (hc (n+1))

theorem coordinate_mixture (x y : b.space) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) (j : ℕ) :
    b.coordinate j ⟨s • x.val + t • y.val, b.convex_space x.property y.property hs ht hst⟩ =
      s • b.coordinate j x + t • b.coordinate j y := by
  apply Prod.ext
  · cases j with
    | zero =>
      change b.δ ^ b.α = s * (b.δ ^ b.α) + t * (b.δ ^ b.α)
      rw [← add_mul, hst, one_mul]
    | succ n => rfl
  · apply ContinuousMap.ext
    intro z
    cases j with
    | zero => exact value_add_smul s t x.val.1 y.val.1 z
    | succ n => exact value_add_smul s t (x.val.2 n).2 (y.val.2 n).2 z

/-- A compact convex realization of the actual strip space in the Banach
space of bounded sequences of amplitude and continuous profile pairs. -/
theorem normed_model :
    ∃ K : Set Model, IsCompact K ∧ Convex ℝ K ∧ Nonempty (b.space ≃ₜ K) := by
  let : CompactSpace b.space := isCompact_iff_compactSpace.mp b.compact_space
  obtain ⟨w,B,hw,hB,hread,_⟩ := weighted_coordinates b.coordinate
  have hinj : Injective B := by
    intro x y h
    apply b.coordinates_separate
    intro j
    apply (smul_right_inj (hw j).ne').mp
    rw [← hread, ← hread, h]
  refine ⟨range B, isCompact_range hB, ?_, ⟨(hB.isClosedEmbedding hinj).isEmbedding.toHomeomorph⟩⟩
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ s t hs ht hst
  refine ⟨⟨_, b.convex_space x.property y.property hs ht hst⟩, ?_⟩
  apply BoundedContinuousFunction.ext
  intro j
  change B _ j = s • B x j + t • B y j
  rw [hread, hread, hread, b.coordinate_mixture x y hs ht hst, smul_add,
    smul_comm (w j) s, smul_comm (w j) t]

theorem fixedPoint_of_schauder (hS : CompactConvexFixedPoint Model)
    (hne : b.space.Nonempty) (f : C(b.space,b.space)) : ∃ x, IsFixedPt f x := by
  obtain ⟨K,hK,hcv,⟨e⟩⟩ := b.normed_model
  obtain ⟨x,hx⟩ := hne
  exact pullback e (hS K hK hcv ⟨_,(e ⟨x,hx⟩).property⟩) f

/-- The parameter threshold comes from the actual plateau and support
construction. No extra nonemptiness hypothesis is used at the application. -/
theorem fixedPoint_enlarged_of_schauder (hS : CompactConvexFixedPoint Model) :
    ∃ N : ℝ, ∀ a : Parameters, 0 < a.α → a.α < 1 → 0 < a.δ → a.δ ≤ 1 →
      a.c ≤ a.C → N ≤ a.L 0 → (∀ n, a.L (n+1) = a.L n ^ (5/4 : ℝ)) →
        ∀ f : C(a.enlarge.space,a.enlarge.space), ∃ x, IsFixedPt f x := by
  obtain ⟨N,hN⟩ := nonempty_enlarged
  exact ⟨N, fun a hα hα' hδ hδ' hc hL hr =>
    a.enlarge.fixedPoint_of_schauder hS (hN a hα hα' hδ hδ' hc hL hr)⟩

end Gsqg.StripSpace.Parameters

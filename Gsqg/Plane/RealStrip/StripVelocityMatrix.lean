module

public import Gsqg.StripVelocityMatrix
public import Gsqg.Plane.RealStrip.Graph

@[expose] public section

/-!
# The central matrix of a real level graph

Taylor expansion only uses the range and plateau of the graph.
The reflected frequency identity is used on the oriented wave alone.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.StripVelocityMatrix

open Set MeasureTheory Filter Topology
open scoped ContDiff Real GraphFront
open MatrixContinuity (Plane)
open LevelVelocity (slice slice_smooth smooth_p positive_p mass_p both_eq)
open LevelGraph (Admissible bands W)
open Gsqg.StripVelocityMatrix (Envelope matrix background kernel variation displacement
  matrix_difference taylor bands_p displacement_measurable kernel_integrable at_slice
  entry21 beta leading mem_both variation_bound front_bands variation_sub leading_measurable
  entry21_bound entry21_apply background_column st_vel_first)
open Weighted (Front p)
open WaveResolvent (Space)

variable {ρ : ℝ → ℝ} {α C d : ℝ}

section Taylor
variable {I : Set ℝ} {e t η : ℝ} {p lam : ℝ → ℝ} {Z : LevelGraph.Point → ℝ}

theorem slice_bounds (A : Admissible e I p Z) (hi : UniqueDiffOn ℝ I)
    (ht : t ∈ I) (hl : ContDiffOn ℝ 1 lam I) (hp : ContDiff ℝ ∞ p)
    (hpos : ∀ y ∈ LevelGraph.plus e, 0 ≤ p y)
    (hmass : (∫ y in LevelGraph.plus e, p y) = 1) :
    Continuous (slice (W p lam Z) t) ∧
      (∀ z, slice (W p lam Z) t z ∈ Icc (0:ℝ) 1) ∧
      (∀ z : Plane, |z.2| ≤ 17/20 → slice (W p lam Z) t z = 1) := by
  have hc := A.W_smooth hi 0 (lam := lam) (by simpa using hl) hp (by simpa using A.smooth)
  have H (z : Plane) := RealStrip.W_bounds (lam := lam) A hi ht z.1 z.2 hpos hmass
  exact ⟨(slice_smooth (by simpa using hc) ht).continuous,fun z ↦ (H z).1,
    fun z h ↦ (H z).2.1 (by linarith)⟩

/-- The actual central derivative of the level solution has a quadratic
remainder with a constant independent of d, λ and the graph. -/
theorem st_vel_taylor (hρ : HeatCutoff.Cutoff ρ C) (h1 : α < 1) (hd : 0 < d)
    {B : ℝ → ℝ} (h : Envelope (kernel ρ α d) B)
    (A : Admissible e I p Z) (hi : UniqueDiffOn ℝ I) (ht : t ∈ I)
    (hl : ContDiffOn ℝ 1 lam I) (hp : ContDiff ℝ ∞ p)
    (hpos : ∀ y ∈ LevelGraph.plus e, 0 ≤ p y)
    (hmass : (∫ y in LevelGraph.plus e, p y) = 1)
    (hη : 0 ≤ η) (hu : η ≤ 1/32) (hb : ∀ x, ∀ y ∈ bands e, |Z ((t,x),y)| ≤ η) :
    ‖matrix ρ α d (slice (W p lam Z) t) - matrix ρ α d (background p) -
      variation (kernel ρ α d) p (displacement e t (lam t) Z)‖ ≤
      (∫ x, B x) * (∫ y, ‖p y‖) * η^2 := by
  have A₀ : Admissible e I p 0 := by
    refine ⟨A.positive,A.narrow,A.density,A.odd,A.support,contDiffOn_const,?_,?_⟩
    · intros; norm_num
    · intros; simp
  have he : slice (W p lam 0) t = background p := by
    funext z
    rw [slice,LevelGraph.W_eq_profile,MovingJoin.profile,background,LevelGraph.tail,
      ← integral_indicator measurableSet_Ioi]
    simp only [Pi.zero_apply,add_zero]
    rfl
  obtain ⟨hf,hff,hf'⟩ := slice_bounds A hi ht hl hp hpos hmass
  have hg := slice_bounds A₀ hi ht hl hp hpos hmass
  rw [he] at hg
  obtain ⟨hg,hgg,hg'⟩ := hg
  rw [matrix_difference hρ h1 hd hf hg hff hgg (fun z hy ↦ ⟨hf' z hy,hg' z hy⟩)]
  refine taylor h A.integrable (bands_p A) (displacement_measurable A ht (lam t)) hη hu ?_
    (kernel_integrable hρ α hd) (F := fun z ↦ slice (W p lam Z) t z - background p z)
    (fun x v ↦ congrArg (· - LevelGraph.tail p v) (at_slice A t x v lam)) ?_
  · intro x y hy
    have hmem : y ∈ bands e := by_contra fun hn ↦ hy (A.support_bands hn)
    rw [displacement,indicator_of_mem (show (x,y) ∈ (univ : Set ℝ) ×ˢ bands e from ⟨trivial,hmem⟩)]
    exact hb _ _ hmem
  · refine (kernel_integrable hρ α hd).bdd_smul 1 (hf.sub hg).aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs,Pi.sub_apply]
    exact abs_le.mpr ⟨by linarith [(hff z).1,(hgg z).2],by linarith [(hff z).2,(hgg z).1]⟩

end Taylor

variable {F : Front} {v : Space F 0} {δ : ℝ}

/-- Direct interface to (S4). Take δ = C(L⁻⁷⁵r + ε*²) from the approximation
by the first wave. The bound and the error hold for the same Jacobian. -/
theorem st_vel_error (hρ : HeatCutoff.Cutoff ρ C) (hen : ∀ r, ρ (-r) = ρ r)
    (ha : 0 < α) (h1 : α < 1) (hd : 0 < d) (hn : ‖v‖ = 1) (hv : WavePhase.Symmetric F v)
    {B : ℝ → ℝ} (h : Envelope (kernel ρ α d) B)
    {I : Set ℝ} {t η r : ℝ} {lam : ℝ → ℝ} {Z : LevelGraph.Point → ℝ}
    (H : Admissible F.ε I (p F) Z) (hi : UniqueDiffOn ℝ I) (ht : t ∈ I)
    (hl : ContDiffOn ℝ 1 lam I)
    (hη : 0 ≤ η) (hu : η ≤ 1/32) (hb : ∀ x, ∀ y ∈ bands F.ε, |Z ((t,x),y)| ≤ η)
    (hδ : 0 ≤ δ)
    (hr : ∀ x, ∀ y ∈ bands F.ε, |Z ((t,x),y) - r * WavePhase.first F v x y| ≤ δ) :
    let A := matrix ρ α d (slice (W (p F) lam Z) t)
    let L := (∫ x, B x) * ∫ y, ‖p F y‖
    ‖A - matrix ρ α d (background (p F))‖ ≤ L * (η + η^2) ∧
    |entry21 A - r * beta ρ α d (lam t) F v| ≤ L * (δ + η^2) := by
  intro A L
  let D := kernel ρ α d
  let Z' := displacement F.ε t (lam t) Z
  let V := fun z ↦ r * leading F v (lam t) z
  let U := matrix ρ α d (background (p F))
  have htay : ‖A - U - variation D (p F) Z'‖ ≤ L * η^2 :=
    st_vel_taylor hρ h1 hd h H hi ht hl (smooth_p F)
      (fun y hy ↦ by rw [positive_p F y hy]; positivity) (mass_p F) hη hu hb
  have hZ (x y : ℝ) (hy : p F y ≠ 0) :
      |Z' (x,y)| ≤ η ∧ |Z' (x,y) - V (x,y)| ≤ δ := by
    have hm := mem_both hy
    rw [both_eq] at hm
    unfold Z'
    rw [displacement,indicator_of_mem (show (x,y) ∈ (univ : Set ℝ) ×ˢ bands F.ε from ⟨trivial,hm⟩)]
    exact ⟨hb _ _ hm,hr _ _ hm⟩
  have hm := displacement_measurable H ht (lam t)
  have hb' := fun x y hy ↦ (hZ x y hy).1
  have hlin : ‖variation D (p F) Z'‖ ≤ L*η :=
    (variation_bound h H.integrable (front_bands H.narrow) hm hb' hη).2
  have hsub : ‖variation D (p F) Z' - variation D (p F) V‖ ≤ L*δ :=
    variation_sub h H.integrable (front_bands H.narrow) hm
      (measurable_const.mul (leading_measurable v (lam t))) hη hδ hb'
      (fun x y hy ↦ (hZ x y hy).2)
  constructor
  · have hs := norm_add_le (A-U-variation D (p F) Z') (variation D (p F) Z')
    rw [sub_add_cancel] at hs
    exact hs.trans ((add_le_add htay hlin).trans_eq (by ring))
  · have hh : ‖A-U-variation D (p F) V‖ ≤ L*(δ+η^2) := by
      have he := norm_add_le (A-U-variation D (p F) Z')
        (variation D (p F) Z'-variation D (p F) V)
      rw [sub_add_sub_cancel] at he
      exact he.trans ((add_le_add htay hsub).trans_eq (by ring))
    have he := (entry21_bound _).trans hh
    have he' : entry21 U = 0 := by
      rw [entry21_apply,show U (1,0) = 0 from background_column _ _ _ _]; rfl
    have hf : entry21 (variation D (p F) V) = r * beta ρ α d (lam t) F v :=
      st_vel_first hρ hen ha hd H.narrow hn hv _ _
    rw [map_sub,map_sub,he',sub_zero,hf] at he
    exact he

end Gsqg.Plane.RealStrip.StripVelocityMatrix

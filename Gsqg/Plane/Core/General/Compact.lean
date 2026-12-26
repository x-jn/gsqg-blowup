module

public import Gsqg.Plane.Core.General.Space
public import Gsqg.Plane.Core.Packets.Single

/-!
# Compactness of the full product

Planar profiles are stored as jets of a smooth function on the whole
plane. Their existence follows by taking the central copies of the
symmetric family. The new factors allow arbitrary real profiles and
an independent Lipschitz path in each generation.
-/

@[expose] public section
noncomputable section

open Set Filter TopologicalSpace
open scoped ContDiff Uniformity NNReal

namespace Gsqg.Plane.Core

open StripSpace (Parameters Profile Tensor bounded value continuous_value ofSmooth)
open StripTimes (epsilon)

set_option maxHeartbeats 850000
set_option maxRecDepth 10000

namespace General

variable {p : Plan} {a : Parameters}

theorem compact_profiles (a : Parameters) (n : ℕ) : IsCompact (profiles a n) := by
  unfold profiles
  rw [ofPred_and]
  apply (StripSpace.compact_bounded _).inter_right
  simp only [ofPred_and,ofPred_forall]
  refine IsClosed.inter ?_ (.inter ?_ ?_)
  · exact isClosed_iInter fun z => isClosed_Icc.preimage (continuous_value z)
  · exact isClosed_iInter fun z => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq (continuous_value z) continuous_const
  · apply isClosed_iInter
    intro z
    by_cases h : |z.1| ≤ Plateau.horizontal a.α (a.L n) ∧ |z.2| ≤ 5/4 * a.width n
    · simp [h]
    · simpa only [h, imp_false,ne_eq,not_not] using
        (show IsClosed {q : Profile | value q z = 0} from
          isClosed_eq (continuous_value z) continuous_const)

theorem convex_profiles (a : Parameters) (n : ℕ) : Convex ℝ (profiles a n) := by
  intro u hu v hv s t hs ht hst
  refine ⟨StripSpace.convex_bounded _ hu.1 hv.1 hs ht hst,?_,?_,?_⟩
  · intro z
    rw [StripSpace.value_add_smul]
    exact convex_Icc (0:ℝ) 1 (hu.2.1 z) (hv.2.1 z) hs ht hst
  · intro z hx hy
    rw [StripSpace.value_add_smul,hu.2.2.1 z hx hy,hv.2.2.1 z hx hy,mul_one,mul_one,hst]
  · intro z hz
    by_cases h : value u z = 0
    · refine hv.2.2.2 z (fun h' => hz ?_)
      rw [StripSpace.value_add_smul,h,h',mul_zero,mul_zero,add_zero]
    · exact hu.2.2.2 z h

def offsets (T l : ℝ) : Set C(Icc (0:ℝ) T,Point) :=
  {f | (∀ t, ‖f t‖ ≤ epsilon l) ∧
    ∀ t u, ‖f t - f u‖ ≤ Real.sqrt (epsilon l) * |t.val-u.val|}

theorem compact_offsets (T l : ℝ) : IsCompact (offsets T l) := by
  let k : ℝ≥0 := ⟨Real.sqrt (epsilon l),Real.sqrt_nonneg _⟩
  have h := Compactness.compact_lipschitz (B := Icc (0 : ℝ) T) (F := Point) (epsilon l) k
  have he : offsets T l = {f : C(Icc (0:ℝ) T,Point) |
      (∀ t, ‖f t‖ ≤ epsilon l) ∧ LipschitzWith k f} := by
    ext f
    refine and_congr_right fun _ => ?_
    constructor
    · intro hv
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [dist_eq_norm,Subtype.dist_eq,Real.dist_eq]
      exact hv x y
    · intro hv x y
      have hd := hv.dist_le_mul x y
      rw [dist_eq_norm,Subtype.dist_eq,Real.dist_eq] at hd
      exact hd
  rw [he]
  exact h

theorem convex_offsets (T l : ℝ) : Convex ℝ (offsets T l) := by
  intro u hu v hv s t hs ht hst
  have aux {x y : Point} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
      ‖s • x + t • y‖ ≤ r :=
    (norm_add_le ..).trans (by
      rw [norm_smul_of_nonneg hs,norm_smul_of_nonneg ht]
      refine (add_le_add (mul_le_mul_of_nonneg_left hx hs)
        (mul_le_mul_of_nonneg_left hy ht)).trans_eq ?_
      rw [← add_mul,hst,one_mul])
  refine ⟨fun z => aux (hu.1 z) (hv.1 z),?_⟩
  intro z w
  change ‖s • u z + t • v z - (s • u w + t • v w)‖ ≤ _
  rw [add_sub_add_comm,← smul_sub,← smul_sub]
  exact aux (hu.2 z w) (hv.2 z w)

private theorem countable_product (A : ℕ → Type*) [∀ i, TopologicalSpace (A i)]
    [∀ i, MetrizableSpace (A i)] : MetrizableSpace (∀ i, A i) := by
  let : ∀ i, UniformSpace (A i) := fun i => pseudoMetrizableSpaceUniformity (A i)
  have : ∀ i, IsCountablyGenerated (𝓤 (A i)) :=
    fun i => pseudoMetrizableSpaceUniformity_countably_generated (A i)
  have : IsCountablyGenerated (𝓤 (∀ i, A i)) := inferInstance
  exact PseudoMetrizableSpace.toMetrizableSpace

/-- Symmetric data furnish at least one choice in every enlarged
planar factor, after removing all translated copies. -/
theorem of_symmetric (hr : p.Ready a) (x : a.enlarge.space) (n : ℕ) :
    ofSmooth (Core.packet a x n) (hr.box.packet_smooth x n) ∈ profiles a n := by
  have h := hr.box
  have hq := (x.property.2 n (mem_univ _)).2.1
  refine ⟨StripSpace.ofSmooth_mem _ _ _ ?_, h.packet_range x n, h.packet_one x n,
    h.packet_support x n⟩
  intro k z
  rcases lt_or_ge ‖z‖ Real.pi with hz|hz
  · have he : EqOn (Core.packet a x n) (StripSpace.Parameters.profile x.val (n+1)) cell :=
      fun y hy => h.packet_cell x n y hy
    rw [((Core.Packets.near he hz).iteratedFDeriv ℝ k).eq_of_nhds,
      a.enlarge.component_derivatives x (n+1) k]
    exact hq.1 k z
  · have he := Core.Packets.far (h.packet_size x n) ((half_lt_self Real.pi_pos).trans_le hz)
    rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]
    simpa using (norm_nonneg _).trans (hq.1 k z)

end General

namespace Plan.Ready

open General

variable {p : Plan} {a : Parameters}

theorem compact_space (_h : p.Ready a) : CompactSpace (Space p a) := by
  let : ∀ n, CompactSpace (a.amps n) := fun n => isCompact_iff_compactSpace.mp isCompact_Icc
  let : ∀ n, CompactSpace (profiles a n) :=
    fun n => isCompact_iff_compactSpace.mp (compact_profiles a n)
  let : ∀ n, CompactSpace (RealStrip.Offset p.T (Scales.L p.b n)) :=
    fun n => isCompact_iff_compactSpace.mp (compact_offsets _ _)
  unfold Space Factors
  infer_instance

theorem metrizable_space (_h : p.Ready a) : MetrizableSpace (Space p a) := by
  let : MetrizableSpace Profile := countable_product (fun n => C(Point, Tensor n))
  exact countable_product (Factors p a)

theorem nonempty_space (hr : p.Ready a) : Nonempty (Space p a) := by
  obtain ⟨x,hx⟩ := hr.box.data.nonempty
  refine ⟨fun n => (⟨_,(hx.2 n (mem_univ _)).1⟩,
    ⟨_,of_symmetric hr ⟨x,hx⟩ n⟩,⟨0,?_,?_⟩)⟩
  · intro t
    rw [zero_apply,norm_zero]
    exact (Real.exp_pos _).le
  · intro t u
    rw [zero_apply,zero_apply,sub_self,norm_zero]
    positivity

end Plan.Ready

end Gsqg.Plane.Core

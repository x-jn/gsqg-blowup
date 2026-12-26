module

public import Gsqg.Plane.RealStrip.Input
public import Gsqg.StripGevrey

/-!
# The real strip field on the closed square

On a fixed admissible class, the values alone give a closed embedding
into the product of the pointwise spaces. This allows the use of
pointwise limits, including at the faces of the square. For a continuous
family of such values all the derivatives then depend continuously on
the parameters in their uniform topologies.
-/

@[expose] public section
noncomputable section

open Set Filter Metric
open scoped Topology ContDiff

namespace Gsqg.Plane.Core.General

open Compactness (box fieldBounds rep_of_mem)
open RealStrip (Class coord compact_fields)
open StripProjection (decode)

/-- The restriction of a genuine H3 jet. Values outside the box have no role. -/
def FieldOn (α D C d R : ℝ) (f : Point → Point) : Prop :=
  ∃ u : Class α D C d R, EqOn (coord u []) f (box R)

namespace FieldOn

variable {α D C d R : ℝ} {f : Point → Point}

theorem of_admissible (hs : ∀ z ∈ box R, ContDiffAt ℝ ∞ f z)
    (ha : RealStrip.FieldBounds α D C d R f) : FieldOn α D C d R f := by
  have h : StripExterior.Regular R (fun _ : Unit => f) := by
    refine ⟨fun _ => hs,fun w => ?_⟩
    have hw : ContinuousOn (MixedDeriv.jet w f) (box R) :=
      fun z hz => (StripGevrey.jet_smooth_at (hs z hz) w).continuousAt.continuousWithinAt
    exact hw.comp_continuous continuous_snd.subtypeVal (fun z => z.2.property)
  refine ⟨⟨StripProjection.input h (), RealStrip.input_mem h ha⟩,fun z hz => ?_⟩
  rw [coord, rep_of_mem _ hz]
  exact StripProjection.decode_encode _

def values (u : Class α D C d R) : box R → Point :=
  fun z => coord u [] z

theorem continuous_values :
    Continuous (values (α := α) (D := D) (C := C) (d := d) (R := R)) := by
  refine continuous_pi fun z => ?_
  have h : Continuous fun u : Class α D C d R => u.val [] z :=
    ((continuous_apply []).comp continuous_subtypeVal).eval_const z
  exact (decode.continuous.comp h).congr fun u => by rw [values,coord,rep_of_mem _ z.property]; rfl

theorem injective_values (hr : 0 < R) :
    Function.Injective (values (α := α) (D := D) (C := C) (d := d) (R := R)) := by
  intro u v h
  exact RealStrip.coord_injective hr (fun z hz => congrFun h ⟨z,hz⟩)

theorem closed_embedding (hr : 0 < R) :
    Topology.IsClosedEmbedding (values (α := α) (D := D) (C := C) (d := d) (R := R)) := by
  let : CompactSpace (Class α D C d R) := isCompact_iff_compactSpace.mp
    (compact_fields (convex_closedBall _ _) (fieldBounds α D C d))
  exact continuous_values.isClosedEmbedding (injective_values hr)

theorem of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    (hr : 0 < R) {F : ι → Point → Point}
    (h : ∀ᶠ i in l, FieldOn α D C d R (F i))
    (ht : ∀ z ∈ box R, Tendsto (fun i => F i z) l (𝓝 (f z))) :
    FieldOn α D C d R f := by
  let S := Set.range (values (α := α) (D := D) (C := C) (d := d) (R := R))
  have hc : IsClosed S := (closed_embedding hr).isClosed_range
  have hl : Tendsto (fun i (z : box R) => F i z) l (𝓝 fun z : box R => f z) :=
    tendsto_pi_nhds.mpr (fun z => ht z z.property)
  have hs : ∀ᶠ i in l, (fun z : box R => F i z) ∈ S := by
    filter_upwards [h] with i hi
    obtain ⟨u,hu⟩ := hi
    exact ⟨u,funext fun z => hu z.property⟩
  obtain ⟨u,hu⟩ := hc.mem_of_tendsto hl hs
  exact ⟨u,fun z hz => congrFun hu ⟨z,hz⟩⟩

/-- Choosing a representative of a jet does not introduce a discontinuity. -/
theorem continuous_lift {X : Type*} [TopologicalSpace X] {V : X → Point → Point}
    (hr : 0 < R) (h : ∀ x, FieldOn α D C d R (V x))
    (hc : ∀ z ∈ box R, Continuous fun x => V x z) :
    ∃ p : C(X,Class α D C d R), ∀ x, EqOn (coord (p x) []) (V x) (box R) := by
  choose p hp using h
  have hp' : Continuous p := by
    apply (closed_embedding hr).isEmbedding.continuous_iff.mpr
    exact continuous_pi fun z =>
      (hc z z.property).congr (fun x => (hp x z.property).symm)
  exact ⟨⟨p,hp'⟩,hp⟩

end FieldOn
end Gsqg.Plane.Core.General

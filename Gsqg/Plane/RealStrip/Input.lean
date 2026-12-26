module

public import Gsqg.GeneralInputs

@[expose] public section

/-!
# Real strip data and their common clock

The smooth path consists of actual spatial jets on the closed square.
The only linear constraint on these jets is zero divergence. The fourth
coordinate is an unrestricted real L¹ path satisfying the size and support
conditions of H4. Erasing the two exterior paths gives an input to the
original clock and wave construction, with definitionally the same frame.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip

open Set Filter Real MeasureTheory MovingFrame
open Compactness (PlaneJet planeClass box fieldBounds rep rep_of_mem)
open StripProjection (Vec encode decode unique_box)
open GeneralInputs (Params Valid)
open ExteriorGaussian (Source Rough)
open scoped Topology ContDiff

set_option maxRecDepth 10000
set_option maxHeartbeats 700000

/-- The divergence-free part of the compact space of jets. -/
def fields (S : Set Point) (B : ℕ → ℝ) : Set (PlaneJet S Vec) :=
  {p | p ∈ planeClass S Vec B ∧ ∀ z : S, p [false] z 0 + p [true] z 1 = 0}

theorem compact_fields {S : Set Point} [CompactSpace S] (hs : Convex ℝ S) (B : ℕ → ℝ) :
    IsCompact (fields S B) := by
  have hd : IsClosed {p : PlaneJet S Vec | ∀ z : S, p [false] z 0 + p [true] z 1 = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun z => isClosed_eq
      (((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp
        ((continuous_apply [false]).eval_const z)).add
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp
          ((continuous_apply [true]).eval_const z))) continuous_const
  exact (Compactness.compact_planeClass hs B).inter_right hd

theorem convex_fields (S : Set Point) (B : ℕ → ℝ) : Convex ℝ (fields S B) := by
  intro p hp q hq a b ha hb hab
  refine ⟨Compactness.convex_planeClass B hp.1 hq.1 ha hb hab, ?_⟩
  intro z
  change (a • p [false] z + b • q [false] z) 0 + (a • p [true] z + b • q [true] z) 1 = 0
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination a * hp.2 z + b * hq.2 z

theorem zero_fields (S : Set Point) {B : ℕ → ℝ} (h : ∀ n, 0 ≤ B n) :
    (0 : PlaneJet S Vec) ∈ fields S B :=
  ⟨Compactness.zero_planeClass B h, (Compactness.zero_fieldClass B h).2.2⟩

abbrev Class (α D C d R : ℝ) := ↥(fields (box R) (fieldBounds α D C d))

variable {α D C d R : ℝ}

/-- Forget the reflection constraint on a field without changing its jets. -/
def includeField : C(StripProjection.Class α D C d R, Class α D C d R) where
  toFun u := ⟨u.val, u.property.1, u.property.2.2⟩
  continuous_toFun := continuous_subtypeVal.subtype_mk _

def coord (q : Class α D C d R) (w : List Bool) (x : Point) : Point :=
  decode (rep (q.val w) x)

@[simp] theorem coord_include (q : StripProjection.Class α D C d R) (w : List Bool) :
    coord (includeField q) w = StripProjection.coord q w := rfl

theorem coord_smooth (hr : 0 < R) (q : Class α D C d R) (w : List Bool) :
    ContDiffOn ℝ ∞ (coord q w) (box R) :=
  decode.contDiff.comp_contDiffOn
    (Compactness.smooth_planeClass (unique_box hr) q.property.1 w)

theorem coord_bound (q : Class α D C d R) (w : List Bool) (x : Point) (hx : x ∈ box R) :
    Kernel.radius (coord q w x) ≤ fieldBounds α D C d w.length := by
  rw [coord, StripProjection.radius_decode, rep_of_mem _ hx]
  exact q.property.1.1 w ⟨x,hx⟩

theorem coord_derivative (hr : 0 < R) (q : Class α D C d R) (w : List Bool)
    (x : Point) (hx : x ∈ box R) (v : Point) :
    fderivWithin ℝ (coord q w) (box R) x v =
      v.1 • coord q (false :: w) x + v.2 • coord q (true :: w) x := by
  have hd := decode.hasFDerivAt.comp_hasFDerivWithinAt x (q.property.1.2 w x hx)
  change fderivWithin ℝ (decode ∘ rep (q.val w)) (box R) x v = _
  rw [hd.fderivWithin (unique_box hr x hx), ContinuousLinearMap.comp_apply,
    rep_of_mem _ hx, Compactness.grad_apply, map_add, map_smul, map_smul, coord, coord,
    rep_of_mem _ hx, rep_of_mem _ hx]

theorem coord_div (hr : 0 < R) (q : Class α D C d R) (x : Point) (hx : x ∈ box R) :
    (fderivWithin ℝ (coord q []) (box R) x (1,0)).1 +
    (fderivWithin ℝ (coord q []) (box R) x (0,1)).2 = 0 := by
  rw [coord_derivative hr q _ _ hx, coord_derivative hr q _ _ hx]
  simp only [zero_smul, one_smul, add_zero, zero_add, coord, rep_of_mem _ hx]
  exact q.property.2 ⟨x,hx⟩

theorem coord_injective (hr : 0 < R) {q r : Class α D C d R}
    (h : EqOn (coord q []) (coord r []) (box R)) : q = r := by
  refine Subtype.ext (Compactness.planeClass_ext (unique_box hr) q.property.1 r.property.1 ?_)
  ext1 z
  have hz := h z.property
  rw [coord, coord, rep_of_mem _ z.property, rep_of_mem _ z.property] at hz
  simpa only [StripProjection.encode_decode] using congrArg encode hz

open StripExterior MixedDeriv

structure FieldBounds (α D C d R : ℝ) (f : Point → Point) : Prop where
  bound : ∀ w : List (Fin 2), ∀ z ∈ box R,
    Kernel.radius (jet w f z) ≤ fieldBounds α D C d w.length
  div : ∀ z ∈ box R, (fderiv ℝ f z (1,0)).1 + (fderiv ℝ f z (0,1)).2 = 0

theorem input_mem {X : Type*} [TopologicalSpace X] {F : X → Point → Point}
    (h : StripExterior.Regular R F) {u : X} (ha : FieldBounds α D C d R (F u)) :
    StripProjection.input h u ∈ fields (box R) (fieldBounds α D C d) := by
  refine ⟨⟨?_, StripProjection.input_hasFDeriv h u⟩, ?_⟩
  · intro w z
    change ‖encode (jet (StripProjection.word w) (F u) z)‖ ≤ _
    rw [StripProjection.norm_encode]
    simpa only [StripProjection.word, List.length_map] using
      ha.bound (StripProjection.word w) z z.property
  · intro z
    simpa [StripProjection.input, StripProjection.word, StripProjection.index] using
      ha.div z z.property

abbrev Smooth (s : Params) := Class s.α s.D s.CV s.d s.R

abbrev Paths (s : Params) :=
  C(s.I,Mat) × C(s.Ip,ℝ) × C(s.I,Smooth s) × C(s.I,Source)

structure Admissible (s : Params) (x : Paths s) : Prop where
  box : ∀ t ∈ s.I, FirstStretch.Box (rep x.1 t) (s.C*s.Hp)
  flow : ∃ F : Frame s.T (rep x.1), exp (s.c*s.l) ≤ F.g s.T ∧
    TimeChange.Data s.T s.Hp s.c s.C s.τ s.l s.L s.Q F (rep x.2.1)
  rough : ∀ t, Rough s.R s.γ s.c₁ s.L (x.2.2.2 t)

abbrev Datum (s : Params) := {x : Paths s // Admissible s x}

variable {s : Params}

def zeroField (hs : Valid s) : s.Field :=
  ⟨0, Compactness.zero_fieldClass _ (by
    intro n
    have hd := s.d_pos
    have hD := s.D_pos
    have hc := zero_lt_one.trans_le hs.hV
    unfold fieldBounds
    positivity)⟩

theorem rough_zero (R γ c₁ L : ℝ) : Rough R γ c₁ L (0 : Source) := by
  constructor
  · filter_upwards [Lp.coeFn_zero ℝ 1 (volume : Measure Point)] with p hp
    rw [hp, Pi.zero_apply, abs_zero]
    exact (exp_pos _).le
  · filter_upwards [Lp.coeFn_zero ℝ 1 (volume : Measure Point)] with p hp
    exact fun h => False.elim (h hp)

theorem neg_preserves : MeasurePreserving Neg.neg (volume : Measure Point) volume := by
  rw [Measure.volume_eq_prod]
  exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
    (Measure.measurePreserving_neg (volume : Measure ℝ))

theorem even_zero : ∀ᵐ y ∂volume, (0 : Source) (-y) = (0 : Source) y := by
  have hz := Lp.coeFn_zero ℝ 1 (volume : Measure Point)
  filter_upwards [hz, neg_preserves.quasiMeasurePreserving.ae hz]
    with y hy hn
  exact hn.trans hy.symm

namespace Datum

variable (x : Datum s)

def M := rep x.val.1
def b₀ := rep x.val.2.1
def p : C(s.I,Smooth s) := x.val.2.2.1
def θ : C(s.I,Source) := x.val.2.2.2
def frame : Frame s.T x.M := x.property.flow.choose

theorem lower : exp (s.c*s.l) ≤ x.frame.g s.T := x.property.flow.choose_spec.1

theorem data : TimeChange.Data s.T s.Hp s.c s.C s.τ s.l s.L s.Q x.frame x.b₀ :=
  x.property.flow.choose_spec.2

theorem rough : ∀ t, Rough s.R s.γ s.c₁ s.L (x.θ t) := x.property.rough

/-- Only the first two paths are used in the selection of the linear evolution. -/
def base (hs : Valid s) : GeneralInputs.Datum s :=
  ⟨(x.val.1, x.val.2.1, ContinuousMap.const _ (zeroField hs), 0),
    x.property.box, x.property.flow, fun _ => rough_zero .., fun _ => even_zero⟩

@[simp] theorem base_M (hs : Valid s) : (x.base hs).M = x.M := rfl
@[simp] theorem base_b₀ (hs : Valid s) : (x.base hs).b₀ = x.b₀ := rfl
@[simp] theorem base_frame (hs : Valid s) : (x.base hs).frame = x.frame := rfl
@[simp] theorem base_p (hs : Valid s) (t : s.I) : (x.base hs).p t = zeroField hs := rfl
@[simp] theorem base_θ (hs : Valid s) (t : s.I) : (x.base hs).θ t = 0 := rfl

theorem base_congr (hs : Valid s) {y : Datum s}
    (hM : x.val.1 = y.val.1) (hb : x.val.2.1 = y.val.2.1) : x.base hs = y.base hs := by
  apply Subtype.ext
  exact Prod.ext hM (Prod.ext hb rfl)

theorem continuous (hs : Valid s) : ContinuousOn x.M s.I := (x.base hs).continuous
theorem reference (hs : Valid s) : ContinuousOn x.b₀ s.Ip := (x.base hs).reference

end Datum

/-- Old admissible data also supply real admissible data. -/
def ofSymmetric (x : GeneralInputs.Datum s) : Datum s :=
  ⟨(x.val.1, x.val.2.1, includeField.comp x.p, x.θ),
    x.property.box, x.property.flow, x.rough⟩

theorem continuous_base (hs : Valid s) : Continuous (fun x : Datum s => x.base hs) :=
  (continuous_subtypeVal.fst.prodMk (continuous_subtypeVal.snd.fst.prodMk
    (continuous_const.prodMk continuous_const))).subtype_mk _

theorem continuous_ofSymmetric (s : Params) :
    Continuous (ofSymmetric (s := s)) := by
  have h : Continuous (fun x : GeneralInputs.Datum s => includeField.comp x.p) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact includeField.continuous.comp (GeneralInputs.continuous_p s)
  exact (continuous_subtypeVal.fst.prodMk (continuous_subtypeVal.snd.fst.prodMk
    (h.prodMk (GeneralInputs.path_θ s)))).subtype_mk _

@[simp] theorem base_twice (hs : Valid s) (x : Datum s) :
    (ofSymmetric (x.base hs)).base hs = x.base hs := rfl

theorem continuous_M (hs : Valid s) :
    Continuous fun z : Datum s × s.I => z.1.M z.2 :=
  (GeneralInputs.continuous_M s).comp
    (((continuous_base hs).comp continuous_fst).prodMk continuous_snd)

theorem continuous_b₀ (hs : Valid s) :
    Continuous fun z : Datum s × s.Ip => z.1.b₀ z.2 :=
  (GeneralInputs.continuous_b₀ s).comp
    (((continuous_base hs).comp continuous_fst).prodMk continuous_snd)

theorem path_p (s : Params) : Continuous (fun x : Datum s => x.p) :=
  continuous_subtypeVal.snd.snd.fst

theorem path_θ (s : Params) : Continuous (fun x : Datum s => x.θ) :=
  continuous_subtypeVal.snd.snd.snd

theorem continuous_p (s : Params) :
    Continuous fun z : Datum s × s.I => z.1.p z.2 :=
  ((path_p s).comp continuous_fst).eval continuous_snd

theorem continuous_θ (s : Params) :
    Continuous fun z : Datum s × s.I => z.1.θ z.2 :=
  ((path_θ s).comp continuous_fst).eval continuous_snd

open TopologicalSpace
open scoped Uniformity

theorem smooth_metrizable (s : Params) : MetrizableSpace (Smooth s) := by
  have : IsCountablyGenerated (𝓤 (PlaneJet (box s.R) Vec)) := inferInstance
  let : MetrizableSpace (PlaneJet (box s.R) Vec) :=
    PseudoMetrizableSpace.toMetrizableSpace
  exact MetrizableSpace.subtype _

instance firstCountable (s : Params) : FirstCountableTopology (Datum s) := by
  let : MetrizableSpace (Smooth s) := smooth_metrizable s
  let : MetrizableSpace (Paths s) := by unfold Paths; infer_instance
  let : MetrizableSpace (Datum s) := MetrizableSpace.subtype {x : Paths s | Admissible s x}
  infer_instance

end Gsqg.Plane.RealStrip

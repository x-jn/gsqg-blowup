module

public import Gsqg.StripRemainder

@[expose] public section

/-!
# The physical field projection in `ou:map` and `ou:proj`

The maximum norm describes the spatial box. The Euclidean norm describes
the vector values and their real L² projection. We identify the compact
space of jets with its classical odd, divergence-free fields, including
all coordinate derivatives on the faces of the box.
-/

noncomputable section
open Set Filter Real Metric Module MeasureTheory
open scoped Topology ContDiff

namespace Gsqg.StripProjection
open Compactness StripExterior MixedDeriv

abbrev Vec := Compactness.Vector

def encode : Point →L[ℝ] Vec :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single 0 1)
  + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single 1 1)

def decode : Vec →L[ℝ] Point :=
  (EuclideanSpace.proj 0).prod (EuclideanSpace.proj 1)

@[simp] theorem encode_zero (x : Point) : encode x 0 = x.1 := by
  simp [encode,EuclideanSpace.single]

@[simp] theorem encode_one (x : Point) : encode x 1 = x.2 := by
  simp [encode,EuclideanSpace.single]

@[simp] theorem decode_encode (x : Point) : decode (encode x) = x :=
  Prod.ext (encode_zero x) (encode_one x)

@[simp] theorem encode_decode (v : Vec) : encode (decode v) = v := by
  ext i
  fin_cases i
  · exact encode_zero (decode v)
  · exact encode_one (decode v)

@[simp] theorem norm_encode (x : Point) : ‖encode x‖ = Kernel.radius x := by
  rw [EuclideanSpace.norm_eq,Fin.sum_univ_two,encode_zero,encode_one,
    Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  rfl

@[simp] theorem radius_decode (x : Vec) : Kernel.radius (decode x) = ‖x‖ := by
  rw [← norm_encode,encode_decode]

def index : Bool → Fin 2
  | false => 0
  | true => 1

def word (w : List Bool) := w.map index

variable {α D C d R : ℝ} {X : Type*} [TopologicalSpace X] {F : X → Point → Point}

/-- Physical pointwise hypotheses for `ou:proj` on one time slice. -/
structure Admissible (α D C d R : ℝ) (f : Point → Point) : Prop where
  bound : ∀ w : List (Fin 2), ∀ z ∈ box R, Kernel.radius (jet w f z) ≤ fieldBounds α D C d w.length
  odd : ∀ z ∈ box R, f (-z) = -f z
  div : ∀ z ∈ box R, (fderiv ℝ f z (1,0)).1 + (fderiv ℝ f z (0,1)).2 = 0

private theorem smooth_word {f : Point → Point} {z : Point}
    (h : ContDiffAt ℝ ∞ f z) (w : List (Fin 2)) :
    ContDiffAt ℝ ∞ (jet w f) z := by
  induction w with
  | nil => exact h
  | cons i w ih => exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

/-- The jets of the unprojected field in the topology used for the retraction. -/
def input (h : Regular R F) (p : X) : PlaneJet (box R) Vec :=
  fun w => ⟨fun z => encode (jet (word w) (F p) z),
    encode.continuous.comp ((h.word (word w)).comp (continuous_const.prodMk continuous_id))⟩

theorem input_continuous (h : Regular R F) : Continuous (input h) := by
  apply continuous_pi
  intro w
  exact (⟨_,encode.continuous.comp (h.word (word w))⟩ :
    C(X × box R,Vec)).curry.continuous

private theorem frame_expansion (L : Point →L[ℝ] Vec) (u : Point) :
    L u = u.1 • L (1,0) + u.2 • L (0,1) := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  ext <;> simp

theorem input_hasFDeriv (h : Regular R F) (p : X) (w : List Bool)
    (z : Point) (hz : z ∈ box R) :
    HasFDerivWithinAt (rep (input h p w)) (rep (grad w (input h p)) z) (box R) z := by
  have hs := (smooth_word (h.smooth p z hz) (word w)).differentiableAt (by simp)
  have hd := encode.hasFDerivAt.comp z hs.hasFDerivAt
  have he : rep (grad w (input h p)) z = encode.comp (fderiv ℝ (jet (word w) (F p)) z) := by
    apply ContinuousLinearMap.ext
    intro u
    rw [rep_of_mem _ hz, grad_apply, frame_expansion (encode.comp _) u]
    simp [input,word,index]
  rw [he]
  apply hd.hasFDerivWithinAt.congr
  · intro y hy
    rw [rep_of_mem _ hy]
    rfl
  · rw [rep_of_mem _ hz]
    rfl

theorem input_mem (h : Regular R F) {p : X} (ha : Admissible α D C d R (F p)) :
    input h p ∈ fieldClass (box R) (fieldBounds α D C d) := by
  refine ⟨⟨?_,input_hasFDeriv h p⟩,?_,?_⟩
  · intro w z
    change ‖encode (jet (word w) (F p) z)‖ ≤ _
    rw [norm_encode]
    simpa only [word,List.length_map] using ha.bound (word w) z z.property
  · intro x y hy
    change encode (F p y) = -encode (F p x)
    rw [hy,ha.odd x x.property,map_neg]
  · intro z
    simpa [input,word,index] using ha.div z z.property

abbrev Class (α D C d R : ℝ) := ↥(fieldClass (box R) (fieldBounds α D C d))

attribute [local instance] Compactness.boxFinite

abbrev Hilbert (R : ℝ) := Lp Vec 2 (boxMeasure R)

def asLp (q : PlaneJet (box R) Vec) : Hilbert R :=
  ContinuousMap.toLp 2 (boxMeasure R) ℝ (q [])

theorem asLp_continuous : Continuous (asLp (R := R)) :=
  (ContinuousMap.toLp 2 (boxMeasure R) ℝ).continuous.comp (continuous_apply [])

def inclusion (q : Class α D C d R) : Hilbert R := asLp q.val

/-- A single projection is fixed for each set of strip constants. -/
structure Projector (α D C d R : ℝ) where
  pos : 0 < R
  project : Hilbert R → Class α D C d R
  continuous : UniformContinuous project
  fixes : ∀ q, project (inclusion q) = q
  nearest : ∀ x, ‖x - inclusion (project x)‖ = ⨅ w : range
    (inclusion (α := α) (D := D) (C := C) (d := d) (R := R)), ‖x - w‖
  nonexpansive : ∀ x y, dist (inclusion (project x)) (inclusion (project y)) ≤ dist x y

theorem exists_projector (α : ℝ) (hD : 0 < D) (hd : 0 < d) (hr : 0 < R)
    (hC : 1 ≤ C) : Nonempty (Projector α D C d R) := by
  obtain ⟨P,h₁,h₂,h₃,h₄⟩ := project_box α hD hd hr hC
  exact ⟨⟨hr,P,h₁,h₂,h₃,h₄⟩⟩

theorem unique_box (hr : 0 < R) : UniqueDiffOn ℝ (box R) :=
  uniqueDiffOn_convex (convex_closedBall _ _)
    ⟨0,ball_subset_interior_closedBall (mem_ball_self (by positivity))⟩

/-- Full smoothness of each coordinate on the closed box. -/
def coord (q : Class α D C d R) (w : List Bool) (x : Point) : Point :=
  decode (rep (q.val w) x)

theorem coord_smooth (hr : 0 < R) (q : Class α D C d R) (w : List Bool) :
    ContDiffOn ℝ ∞ (coord q w) (box R) :=
  decode.contDiff.comp_contDiffOn (smooth_planeClass (unique_box hr) q.property.1 w)

theorem coord_bound (q : Class α D C d R) (w : List Bool) (x : Point) (hx : x ∈ box R) :
    Kernel.radius (coord q w x) ≤ fieldBounds α D C d w.length := by
  rw [coord,radius_decode,rep_of_mem _ hx]
  exact q.property.1.1 w ⟨x,hx⟩

theorem coord_odd (q : Class α D C d R) (x : Point) (hx : x ∈ box R) :
    coord q [] (-x) = -coord q [] x := by
  have hn : -x ∈ box R := by
    rw [mem_closedBall_zero_iff,norm_neg]
    exact mem_closedBall_zero_iff.mp hx
  rw [coord,coord,rep_of_mem _ hn,rep_of_mem _ hx,
    q.property.2.1 ⟨x,hx⟩ ⟨-x,hn⟩ rfl,map_neg]

theorem coord_derivative (hr : 0 < R) (q : Class α D C d R) (w : List Bool)
    (x : Point) (hx : x ∈ box R) (v : Point) :
    fderivWithin ℝ (coord q w) (box R) x v =
      v.1 • coord q (false :: w) x + v.2 • coord q (true :: w) x := by
  have hd := decode.hasFDerivAt.comp_hasFDerivWithinAt x (q.property.1.2 w x hx)
  change fderivWithin ℝ (decode ∘ rep (q.val w)) (box R) x v = _
  rw [hd.fderivWithin (unique_box hr x hx),ContinuousLinearMap.comp_apply,
    rep_of_mem _ hx,grad_apply,map_add,map_smul,map_smul,coord,coord,rep_of_mem _ hx,
    rep_of_mem _ hx]

theorem coord_div (hr : 0 < R) (q : Class α D C d R) (x : Point) (hx : x ∈ box R) :
    (fderivWithin ℝ (coord q []) (box R) x (1,0)).1 +
    (fderivWithin ℝ (coord q []) (box R) x (0,1)).2 = 0 := by
  rw [coord_derivative hr q _ _ hx,coord_derivative hr q _ _ hx]
  simp only [zero_smul,one_smul,add_zero,zero_add,coord,rep_of_mem _ hx]
  exact q.property.2.2 ⟨x,hx⟩

/-- True iterated coordinate differentiation on the closed square. -/
def within (R : ℝ) : List (Fin 2) → (Point → Point) → (Point → Point)
  | [], f => f
  | i :: w, f => fun z => fderivWithin ℝ (within R w f) (box R) z (Basis.finTwoProd ℝ i)

def axis (i : Fin 2) : Bool := if i = 0 then false else true

theorem within_eq (hr : 0 < R) (q : Class α D C d R) (w : List (Fin 2)) :
    EqOn (within R w (coord q [])) (coord q (w.map axis)) (box R) := by
  induction w with
  | nil => exact fun _ _ => rfl
  | cons i w ih =>
    intro x hx
    simp only [within, fderivWithin_congr ih (ih hx), coord_derivative hr q _ x hx]
    fin_cases i <;> simp [axis]

theorem within_bound (hr : 0 < R) (q : Class α D C d R) (w : List (Fin 2))
    (x : Point) (hx : x ∈ box R) :
    Kernel.radius (within R w (coord q []) x) ≤ fieldBounds α D C d w.length := by
  rw [within_eq hr q w hx]
  simpa only [List.length_map] using coord_bound q (w.map axis) x hx


theorem convex_image : Convex ℝ (range
    (inclusion (α := α) (D := D) (C := C) (d := d) (R := R))) := by
  rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩ a b ha hb hab
  refine ⟨⟨a • p.val + b • q.val,convex_fieldClass _ p.property q.property ha hb hab⟩,?_⟩
  simp only [inclusion,asLp,Pi.add_apply,Pi.smul_apply,map_add,map_smul]

namespace Projector

variable (P : Projector α D C d R)

theorem unique (x : Hilbert R) (q : Class α D C d R)
    (h : ‖x - inclusion q‖ = ⨅ w : range
      (inclusion (α := α) (D := D) (C := C) (d := d) (R := R)), ‖x - w‖) :
    P.project x = q := by
  have h' := Projection.nearest_dist_le convex_image (mem_range_self (P.project x))
    (mem_range_self q) (P.nearest x) h
  rw [dist_self] at h'
  have he := congrArg P.project (dist_le_zero.mp h')
  rw [P.fixes,P.fixes] at he
  exact he

def output (h : Regular R F) : C(X,Class α D C d R) :=
  ⟨fun p => P.project (asLp (input h p)),
    P.continuous.continuous.comp (asLp_continuous.comp (input_continuous h))⟩

theorem minimizes (h : Regular R F) (p : X) :
    ‖asLp (input h p) - inclusion (P.output h p)‖ = ⨅ w : range
      (inclusion (α := α) (D := D) (C := C) (d := d) (R := R)),
      ‖asLp (input h p) - w‖ :=
  P.nearest _

theorem inactive (h : Regular R F) {p : X} (ha : Admissible α D C d R (F p)) :
    (P.output h p).val = input h p :=
  congrArg Subtype.val (P.fixes ⟨input h p,input_mem h ha⟩)

/-- When the physical field obeys (H3), projection leaves it and all of
its spatial derivatives unchanged on the entire box. -/
theorem inactive_coord (h : Regular R F) {p : X} (ha : Admissible α D C d R (F p))
    (w : List Bool) (z : Point) (hz : z ∈ box R) :
    coord (P.output h p) w z = jet (word w) (F p) z := by
  rw [coord,P.inactive h ha,rep_of_mem _ hz]
  exact decode_encode _

theorem inactive_value (h : Regular R F) {p : X} (ha : Admissible α D C d R (F p)) :
    EqOn (coord (P.output h p) []) (F p) (box R) :=
  fun z hz => P.inactive_coord h ha [] z hz

theorem output_continuous (h : Regular R F) (w : List Bool) :
    Continuous fun q : X × box R => coord (P.output h q.1) w q.2 := by
  have hq : Continuous (fun x : X => (P.output h x).val w) :=
    (continuous_apply w).comp (P.output h).continuous.subtypeVal
  apply (decode.continuous.comp ((hq.comp continuous_fst).eval continuous_snd)).congr
  intro q
  rw [coord,rep_of_mem _ q.2.property]
  rfl

theorem output_within_continuous (h : Regular R F) (w : List (Fin 2)) :
    Continuous fun q : X × box R => within R w (coord (P.output h q.1) []) q.2 :=
  (P.output_continuous h (w.map axis)).congr fun q =>
    (within_eq P.pos _ w q.2.property).symm

/-- The same projection for all times, continuous in each derivative in
the uniform norm on time and space. -/
def path {T : ℝ} {G : X × Icc 0 T → Point → Point}
    (h : Regular R G) (w : List (Fin 2)) : C(X,C(Icc 0 T,C(box R,Point))) :=
  (⟨_,P.output_within_continuous h w⟩ : C((X × Icc 0 T) × box R,Point)).curry.curry

theorem path_apply {T : ℝ} {G : X × Icc 0 T → Point → Point}
    (h : Regular R G) (w : List (Fin 2)) (x : X) (t : Icc 0 T) (z : box R) :
    P.path h w x t z = within R w (coord (P.output h (x,t)) []) z := rfl

end Projector

/-- A single family of outputs with both the minimum-distance identity and
pointwise recovery, even if (H3) is known only at one time. -/
structure Realizes (h : Regular R F) (V : C(X,Class α D C d R)) : Prop where
  minimum : ∀ p, ‖asLp (input h p) - inclusion (V p)‖ = ⨅ w : range
    (inclusion (α := α) (D := D) (C := C) (d := d) (R := R)), ‖asLp (input h p) - w‖
  inactive : ∀ p, Admissible α D C d R (F p) → EqOn (coord (V p) []) (F p) (box R)
  continuous : ∀ w, Continuous fun q : X × box R => within R w (coord (V q.1) []) q.2

theorem Projector.realizes (P : Projector α D C d R) (h : Regular R F) :
    Realizes h (P.output h) :=
  ⟨P.minimizes h,fun _ => P.inactive_value h,P.output_within_continuous h⟩

theorem Realizes.unique (hr : 0 < R) (hD : 0 < D) (hd : 0 < d) (hC : 1 ≤ C)
    {h : Regular R F} {V W : C(X,Class α D C d R)} (hv : Realizes h V) (hw : Realizes h W) :
    V = W := by
  obtain ⟨P⟩ := exists_projector α hD hd hr hC
  exact ContinuousMap.ext fun p =>
    (P.unique _ _ (hv.minimum p)).symm.trans (P.unique _ _ (hw.minimum p))

open StripSpace StripSource MovingFrame StripRegions

/-- `ou:map` and `ou:proj` for the five actual terms of `ou:V0o`.
The exclusion radius Dstar and the derivative scale D are kept distinct. -/
theorem project_raw {a : Parameters} {T Dstar Cρ : ℝ} (v : Family a T) (j : ℕ)
    (M : C(a.space × Icc 0 T, Mat)) (δ : C(a.space × Icc 0 T, ℝ))
    (e : C(a.space × Icc 0 T, Point)) (hδ : ∀ p, 0 < δ p)
    (he : ∀ p, dot (e p) (e p) = 1) (B : C(a.space × Icc 0 T, ℝ)) (γ : ℝ)
    (hα : 0 < a.α) (h1 : a.α < 1) (h : StripData.Conclusions a)
    (hR : 2*R < Dstar) (hb : ∀ p, 1 ≤ B p) (hs : ∀ p, 2*δ p*Dstar ≤ π/2)
    {ρ : ℝ → ℝ} (hρ : HeatCutoff.Cutoff ρ Cρ)
    (hD : 0 < D) (hd : 0 < d) (hr : 0 < R) (hC : 1 ≤ C) :
    let O := older δ e hδ he δ.continuous e.continuous B B.continuous Dstar
    let N := later δ e hδ he δ.continuous e.continuous R γ
    ∃ hF : Regular R (StripRemainder.raw v j M O N ρ d),
      ∃! V : C(a.space × Icc 0 T,Class a.α D C d R), Realizes hF V := by
  have hstar : 0 < Dstar := by linarith
  have hF := StripRemainder.raw_regular v j M δ e hδ he δ.continuous e.continuous B
    B.continuous γ d hα h1 h hR hstar hb hs M.continuous hρ
  obtain ⟨P⟩ := exists_projector a.α hD hd hr hC
  exact ⟨hF,P.output hF,P.realizes hF,fun _ hw => Realizes.unique hr hD hd hC hw (P.realizes hF)⟩

end Gsqg.StripProjection

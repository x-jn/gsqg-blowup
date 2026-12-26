module

public import Gsqg.Plane.Local.Flow
public import Mathlib.Topology.Order.ProjIcc

/-!
# The two-time planar characteristic flow

We adapt the two-time construction from `Gsqg.Transport`. The field has a
uniform spatial Lipschitz constant on a closed slab. Whenever the flow is
evaluated outside the slab we project the time to the nearest endpoint.
The transport law and joint smoothness hold on the closed slab itself.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff NNReal

namespace Gsqg.Plane.Local

open Gsqg.Transport (Trajectory)

variable {S s t : ℝ} {v : Velocity} {f : Field} {b : Path} {X Y : ℝ → Point}

theorem Passive.transported (h : Passive S f b v) (hX : Trajectory S v X)
    (ht : t ∈ Icc 0 S) : b t (X t) = f (X 0) := by
  have he := (convex_Icc (0 : ℝ) S).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => b r (X r)) (f' := fun _ => (0 : ℝ))
    (C := 0) (fun _ hr => Transport.passive_along h.positive h.smooth h.transport hX hr)
    (by simp) (left_mem_Icc.mpr h.positive.le) ht
  simpa [h.initial, sub_eq_zero] using he

/-- The regularity and boundedness needed for global characteristics
over this time interval. -/
structure SmoothField (S : ℝ) (v : Velocity) : Prop where
  positive : 0 < S
  smooth : ContDiffOn ℝ ∞ v.uncurry (Slab S)
  bounded : ∃ M : ℝ, ∀ t ∈ Icc 0 S, ∀ x, ‖v t x‖ ≤ M ∧ ‖fderiv ℝ (v t) x‖ ≤ M

/-- The coordinate trace of the velocity derivative vanishes. -/
def DivergenceFree (S : ℝ) (v : Velocity) : Prop :=
  ∀ t ∈ Icc 0 S, ∀ x, (fderiv ℝ (v t) x (1,0)).1 + (fderiv ℝ (v t) x (0,1)).2 = 0

namespace SmoothField

theorem slice (h : SmoothField S v) (ht : t ∈ Icc 0 S) : ContDiff ℝ ∞ (v t) :=
  h.smooth.comp_contDiff ((contDiff_const (c := t)).prodMk contDiff_id)
    (fun _ => ⟨ht, trivial⟩)

theorem lipschitz (h : SmoothField S v) :
    ∃ K : ℝ≥0, ∀ r ∈ Icc 0 S, LipschitzWith K (v r) := by
  obtain ⟨M,hM⟩ := h.bounded
  exact ⟨M.toNNReal, spatial_lipschitz h.smooth hM⟩

theorem exists_trajectory (h : SmoothField S v) (hs : s ∈ Icc 0 S) (x : Point) :
    ∃ X, Trajectory S v X ∧ X s = x := by
  obtain ⟨_,hM⟩ := h.bounded
  exact trajectory h.positive h.smooth hM hs x

theorem trajectory_unique (h : SmoothField S v) (hs : s ∈ Icc 0 S)
    (hX : Trajectory S v X) (hY : Trajectory S v Y) (he : X s = Y s) :
    EqOn X Y (Icc 0 S) := by
  obtain ⟨K, hK⟩ := h.lipschitz
  have hXC := HasDerivWithinAt.continuousOn hX
  have hYC := HasDerivWithinAt.continuousOn hY
  have h1 : Icc 0 s ⊆ Icc 0 S := Icc_subset_Icc_right hs.2
  have h2 : Icc s S ⊆ Icc 0 S := Icc_subset_Icc_left hs.1
  rw [← Icc_union_Icc_eq_Icc hs.1 hs.2]
  refine EqOn.union ?_ ?_
  · exact ODE_solution_unique_of_mem_Icc_left (s := fun _ => univ) (v := v)
      (fun r hr => (hK r (h1 (Ioc_subset_Icc_self hr))).lipschitzOnWith)
      (hXC.mono h1)
      (fun r hr => (hX r (h1 (Ioc_subset_Icc_self hr))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ⟨hr.1, hr.2.trans hs.2⟩))
      (fun _ _ => trivial) (hYC.mono h1)
      (fun r hr => (hY r (h1 (Ioc_subset_Icc_self hr))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ⟨hr.1, hr.2.trans hs.2⟩))
      (fun _ _ => trivial) he
  · exact ODE_solution_unique_of_mem_Icc_right (s := fun _ => univ) (v := v)
      (fun r hr => (hK r (h2 (Ico_subset_Icc_self hr))).lipschitzOnWith)
      (hXC.mono h2)
      (fun r hr => (hX r (h2 (Ico_subset_Icc_self hr))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨hs.1.trans hr.1, hr.2⟩))
      (fun _ _ => trivial) (hYC.mono h2)
      (fun r hr => (hY r (h2 (Ico_subset_Icc_self hr))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨hs.1.trans hr.1, hr.2⟩))
      (fun _ _ => trivial) he

/-- A genuine two-time flow on the plane. Its inverse is the same flow
with the time arguments interchanged. -/
def tracePath (h : SmoothField S v) (a : Icc 0 S) (x : Point) : ℝ → Point :=
  (exists_trajectory h a.property x).choose

theorem trace_start (h : SmoothField S v) (a : Icc 0 S) (x : Point) :
    tracePath h a x a = x :=
  (exists_trajectory h a.property x).choose_spec.2

theorem trace_solves (h : SmoothField S v) (a : Icc 0 S) (x : Point) :
    Trajectory S v (tracePath h a x) :=
  (exists_trajectory h a.property x).choose_spec.1

theorem trace_comp (h : SmoothField S v) (a b c : Icc 0 S) (x : Point) :
    tracePath h b (tracePath h a x b) c = tracePath h a x c :=
  trajectory_unique h b.property (trace_solves h b _) (trace_solves h a _)
    (trace_start h b _) c.property

def flow (h : SmoothField S v) (a b : Icc 0 S) : Point ≃ Point where
  toFun x := tracePath h a x b
  invFun x := tracePath h b x a
  left_inv x := (trace_comp h a b a x).trans (trace_start h a x)
  right_inv x := (trace_comp h b a b x).trans (trace_start h b x)

theorem flow_trans (h : SmoothField S v) (a b c : Icc 0 S) (x : Point) :
    flow h b c (flow h a b x) = flow h a c x :=
  trace_comp h a b c x

theorem flow_transport (h : SmoothField S v) (hp : Passive S f b v)
    (a c : Icc 0 S) (x : Point) : b c (h.flow a c x) = b a x := by
  refine (hp.transported (h.trace_solves a x) c.property).trans ?_
  simpa only [trace_start] using (hp.transported (h.trace_solves a x) a.property).symm

theorem flow_odd (h : SmoothField S v) (ho : ∀ r ∈ Icc 0 S, ∀ x, v r (-x) = -(v r x))
    (a c : Icc 0 S) (x : Point) : h.flow a c (-x) = -(h.flow a c x) := by
  have hz : Trajectory S v (fun r => -(h.tracePath a x r)) := by
    intro r hr
    rw [ho r hr]
    exact (h.trace_solves a x r hr).neg
  exact h.trajectory_unique a.property (h.trace_solves a _) hz
    (by rw [trace_start, trace_start]) c.property

theorem trace_smooth (h : SmoothField S v) (a : Icc 0 S) :
    ContDiffOn ℝ ∞ (fun p : Z => h.tracePath a p.2 p.1) (Slab S) := by
  obtain ⟨_,hK⟩ := h.lipschitz
  exact flow_joint (X := fun p => h.tracePath a p.2) (a := fun _ => a.val) (b := Prod.fst)
    h.positive h.smooth hK (fun _ _ => h.trace_solves a _)
    contDiffOn_const contDiffOn_fst (fun _ _ => a.property) (fun _ hp => hp.1)
    (contDiffOn_snd.congr fun _ _ => h.trace_start a _)

theorem flow_smooth (h : SmoothField S v) (a c : Icc 0 S) : ContDiff ℝ ∞ (h.flow a c) :=
  (h.trace_smooth a).comp_contDiff (f := fun x : Point => (c.val,x))
    (contDiff_const.prodMk contDiff_id) (fun _ => ⟨c.property,trivial⟩)

def start (h : SmoothField S v) : Icc 0 S := ⟨0,left_mem_Icc.mpr h.positive.le⟩

def forward (h : SmoothField S v) : Velocity :=
  fun r => h.flow h.start (projIcc 0 S h.positive.le r)

def backward (h : SmoothField S v) : Velocity :=
  fun r => h.flow (projIcc 0 S h.positive.le r) h.start

theorem forward_eq (h : SmoothField S v) (ht : t ∈ Icc 0 S) :
    h.forward t = h.flow h.start ⟨t,ht⟩ := by
  rw [forward, projIcc_of_mem _ ht]

theorem backward_eq (h : SmoothField S v) (ht : t ∈ Icc 0 S) :
    h.backward t = h.flow ⟨t,ht⟩ h.start := by
  rw [backward, projIcc_of_mem _ ht]

theorem forward_zero (h : SmoothField S v) : h.forward 0 = id := by
  rw [h.forward_eq (left_mem_Icc.mpr h.positive.le)]
  exact funext (h.trace_start h.start)

theorem backward_zero (h : SmoothField S v) : h.backward 0 = id := by
  rw [h.backward_eq (left_mem_Icc.mpr h.positive.le)]
  exact funext (h.trace_start h.start)

theorem left_inverse (h : SmoothField S v) (t : ℝ) :
    Function.LeftInverse (h.backward t) (h.forward t) :=
  (h.flow h.start (projIcc 0 S h.positive.le t)).left_inv

theorem right_inverse (h : SmoothField S v) (t : ℝ) :
    Function.RightInverse (h.backward t) (h.forward t) :=
  (h.flow h.start (projIcc 0 S h.positive.le t)).right_inv

theorem forward_odd (h : SmoothField S v) (ho : ∀ r ∈ Icc 0 S, ∀ x, v r (-x) = -(v r x))
    (t : ℝ) (x : Point) : h.forward t (-x) = -(h.forward t x) :=
  h.flow_odd ho h.start (projIcc 0 S h.positive.le t) x

theorem backward_odd (h : SmoothField S v) (ho : ∀ r ∈ Icc 0 S, ∀ x, v r (-x) = -(v r x))
    (t : ℝ) (x : Point) : h.backward t (-x) = -(h.backward t x) :=
  h.flow_odd ho (projIcc 0 S h.positive.le t) h.start x

theorem forward_trajectory (h : SmoothField S v) (x : Point) :
    Trajectory S v (fun t => h.forward t x) := by
  intro t ht
  have he (s) (hs : s ∈ Icc 0 S) : h.forward s x = h.tracePath h.start x s := by
    rw [h.forward_eq hs]
    rfl
  change HasDerivWithinAt (fun r => h.forward r x) (v t (h.forward t x)) (Icc 0 S) t
  rw [he _ ht]
  exact (h.trace_solves h.start x t ht).congr_of_mem he ht

theorem backward_trace (h : SmoothField S v) (hX : Trajectory S v X)
    (ht : t ∈ Icc 0 S) : h.backward t (X t) = X 0 := by
  rw [h.backward_eq ht]
  exact h.trajectory_unique ht (h.trace_solves ⟨t,ht⟩ _) hX (h.trace_start _ _) h.start.property

theorem forward_transport (h : SmoothField S v) (hp : Passive S f b v)
    (ht : t ∈ Icc 0 S) (x : Point) : b t (h.forward t x) = f x := by
  simpa only [forward_zero, id_eq] using hp.transported (h.forward_trajectory x) ht

theorem pullback (h : SmoothField S v) (hp : Passive S f b v)
    (ht : t ∈ Icc 0 S) : b t = f ∘ h.backward t := by
  funext x
  have he := h.forward_transport hp ht (h.backward t x)
  rw [h.right_inverse t x] at he
  exact he

theorem forward_smooth (h : SmoothField S v) :
    ContDiffOn ℝ ∞ h.forward.uncurry (Slab S) := by
  refine (h.trace_smooth h.start).congr ?_
  intro p hp
  change h.forward p.1 p.2 = _
  rw [h.forward_eq hp.1]
  rfl

theorem backward_smooth (h : SmoothField S v) :
    ContDiffOn ℝ ∞ h.backward.uncurry (Slab S) := by
  obtain ⟨_,hK⟩ := h.lipschitz
  let X : Z → ℝ → Point := fun p => h.tracePath (projIcc 0 S h.positive.le p.1) p.2
  refine flow_joint (X := X) (a := Prod.fst) (b := fun _ => 0) h.positive h.smooth hK
    (fun _ _ => h.trace_solves _ _) contDiffOn_fst contDiffOn_const (fun _ hp => hp.1)
    (fun _ _ => h.start.property) (contDiffOn_snd.congr ?_)
  intro p hp
  unfold X
  rw [projIcc_of_mem _ hp.1]
  exact h.trace_start ⟨p.1,hp.1⟩ _

end SmoothField
end Gsqg.Plane.Local

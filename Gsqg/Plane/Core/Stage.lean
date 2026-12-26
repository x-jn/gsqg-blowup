module

public import Gsqg.Plane.Core.Plan

/-!
# The first matrix class and the current amplitude

All closed sets are subsets of the original trial space. The inverse
flow and observations are unchanged on passage to a smaller set.
-/

@[expose] public section
noncomputable section

open Set

namespace Gsqg.Plane.Core.Scene

open MovingFrame
open StripSpace (Parameters)
open FirstStretch (b₀)
open Successive

set_option maxHeartbeats 700000
set_option maxRecDepth 7000

variable {p : Plan} {a : Parameters} {d : Scene p a} {n : ℕ}
  {A B : Set a.enlarge.space}

def JointM (d : Scene p a) : Prop :=
  ∀ n, Continuous fun z : a.enlarge.space × p.I => d.M n z.1 z.2.val

theorem JointM.on_set (h : d.JointM) (n : ℕ) (A : Set a.enlarge.space) :
    Continuous fun z : A × p.I => d.M n z.1.val z.2.val :=
  (h n).comp (f := fun z : A × p.I => (z.1.val,z.2))
    (continuous_fst.subtypeVal.prodMk continuous_snd)

structure FirstData (d : Scene p a) (A : ℝ → Mat) (f : ℝ) : Prop where
  frequency : f ∈ Icc p.lo p.hi
  data : ∀ x, FirstStretch.Data p.cA p.CA f p.τ p.b A (d.M 0 x - A)
  plateau : ∀ x, ∀ t ∈ p.I, ∀ z : Point, Kernel.radius z ≤ 2*(p.γ/d.σ) →
    d.q (d.σ • d.family.Ψ x t z) = 1

/-- Start on the whole product, before a single ordinary assignment. -/
theorem FirstData.stage {U : ℝ → Mat} {f : ℝ} (h : FirstData d U f)
    (hr : p.Ready a) (hc : d.JointM) : Nonempty (d.Stage 0 univ) := by
  have first (x : a.enlarge.space) := Matrix.first hr.first h.frequency (h.data x)
  let F := fun x : (univ : Set a.enlarge.space) => (first x.val).1.some
  have hm (x : (univ : Set a.enlarge.space)) := (first x.val).2 (F x)
  obtain ⟨x₀,hx₀⟩ := hr.box.data.nonempty
  have hu : Continuous fun t : p.I => U t.val :=
    continuousOn_iff_continuous_domRestrict.mp (h.data ⟨x₀,hx₀⟩).Bcont
  have hu' : Continuous fun z : ↥(univ : Set a.enlarge.space) × p.I => U z.2.val :=
    hu.comp continuous_snd
  refine ⟨⟨F,fun x => b₀ U (F x),hm,
    Matrix.joint_reference (B := fun _ => U) hr.time.le (hc.on_set 0 univ) F hu',?_⟩⟩
  exact fun x => hr.widths.first hr.scale d.scale d.contraction x.val (hm x) (h.plateau x.val)

namespace Stage

def restrict (s : d.Stage n A) (h : B ⊆ A) : d.Stage n B where
  frame x := s.frame ⟨x.val,h x.property⟩
  reference x := s.reference ⟨x.val,h x.property⟩
  member x := s.member ⟨x.val,h x.property⟩
  continuous := s.continuous.comp
    ((continuous_fst.subtypeVal.subtype_mk (fun z => h z.1.property)).prodMk continuous_snd)
  recovered x := s.recovered ⟨x.val,h x.property⟩

def amplitude (s : d.Stage n A) (x : A) : ℝ :=
  StripMap.imageAmplitude a n ((s.frame x).g p.T)

def Matched (s : d.Stage n A) : Prop :=
  ∀ x : A, a.amplitude x.val.val (n+1) = s.amplitude x

def assigned (s : d.Stage n A) : d.Stage n (amplitudeSet n s.amplitude) :=
  s.restrict (amplitude_subset n s.amplitude)

theorem matched (s : d.Stage n A) : s.assigned.Matched :=
  amplitude_eq s.amplitude

theorem admissible (s : d.Stage n A) (hr : p.Ready a) (hc : d.JointM) :
    Continuous s.amplitude ∧ ∀ x, s.amplitude x ∈ a.amps n := by
  let T : p.I := ⟨p.T,right_mem_Icc.mpr hr.time.le⟩
  have h := FrameExistence.frame_continuous hr.time.le (hc.on_set n A) s.frame
  have hg : Continuous (fun x : A => (s.frame x).g p.T) :=
    h.g.comp (continuous_id.prodMk (continuous_const (y := T)))
  refine amplitude_of_stretch hr.storage hg (fun x => ?_)
  rw [hr.scale]
  exact (s.member x).grow

theorem growth (s : d.Stage n A) (x : A) :
    p.c * Scales.H p.b n ≤ ‖d.M n x.val p.T‖ :=
  (s.member x).final

end Stage

end Gsqg.Plane.Core.Scene

module

public import Gsqg.Plane.Core.Stage
public import Gsqg.Plane.Core.Packets.Match

/-!
# Updating the frame on the exact profile set

The first use of stretching controls the prediction rate. The physical
comparison then supplies the plateau and error estimates. A second
use yields the frame of the actual observation.
-/

@[expose] public section
noncomputable section

open Set

namespace Gsqg.Plane.Core.Scene

open MovingFrame
open StripSpace (Parameters)
open FirstStretch (b₀)
open Successive
open Scales (L Q H)
open TimeChange (speed)
open PredictionRate (predicted)

set_option maxHeartbeats 750000
set_option maxRecDepth 8000

variable {p : Plan} {a : Parameters} {d : Scene p a} {n : ℕ}
  {B : Set a.enlarge.space}

namespace Stage

def prediction (s : d.Stage n B) (U : B → ℝ → Mat) (x : B) :=
  predicted (s.frame x) (speed a.α (H p.b (n+1)) p.T (s.frame x).g) (U x)

def Recovered (s : d.Stage n B) (U : B → ℝ → Mat) (x : B) : Prop :=
  (∀ t ∈ p.I, ∀ z : Point, Kernel.radius z ≤ 2*(p.γ * (s.frame x).δ (a.width n) t) →
    packet a x.val n (d.family.Ψ x.val t z) = 1) ∧
    Matrix.Recovered p.T p.τ (L p.b (n+1)) (H p.b (n+1)) (d.M (n+1) x.val)
      (s.prediction U x)

/-- Quantitative strip outputs, with a recovery test at exactly the
points selecting this profile. -/
structure Output (s : d.Stage n B) where
  f : ℝ
  range : f ∈ Icc p.lo p.hi
  q : B → Field
  shape : ∀ x, StripMap.PlaneResult a n (q x)
  value : ∀ z ∈ cell, Continuous fun x => q x z
  U : B → ℝ → Mat
  continuous : Continuous fun z : B × p.I => U z.1 z.2.val
  strip : ∀ x, Matrix.Strip p.T (Q p.b (n+1)) (L p.b (n+1))
    (FirstScale.duration p.c₀ f (L p.b (n+1))) p.β p.cA p.CA f p.τ
    (speed a.α (H p.b (n+1)) p.T (s.frame x).g) (U x)
  recover : ∀ x, packet a x.val n = q x →
    Matrix.Rate p.T p.τ (L p.b (n+1)) (H p.b (n+1)) p.CA (s.prediction U x) →
    s.Recovered U x

namespace Output

variable {s : d.Stage n B} (u : s.Output)

theorem rate (hr : p.Ready a) (x : B) :
    Matrix.Rate p.T p.τ (L p.b (n+1)) (H p.b (n+1)) p.CA (s.prediction u.U x) :=
  Matrix.rate (hr.transition n) hr.large.le hr.widths.log hr.τpos.le hr.window
    u.range (s.member x) (u.strip x)

theorem prediction_continuous (hr : p.Ready a) (hc : d.JointM) :
    Continuous fun z : B × p.I => s.prediction u.U z.1 z.2.val :=
  Matrix.joint_prediction a.α (H p.b (n+1)) hr.time.le
    (hc.on_set n B) s.frame u.continuous

/-- On this set the old conditions, the amplitude equation and the
new planar profile equation all hold. -/
theorem successor (hr : p.Ready a) (hc : d.JointM) (ha : s.Matched) :
    Nonempty (d.Stage (n+1) (profileSet n u.q)) := by
  let D := profileSet n u.q
  let i := profileInclusion n u.q
  have hrec (x : D) : s.Recovered u.U (i x) :=
    u.recover (i x) (hr.box.packet_of_profileSet u.shape x) (u.rate hr (i x))
  have step (x : D) := Matrix.step (hr.transition n) hr.large.le hr.widths.log
    hr.τpos.le hr.window u.range (s.member (i x)) (u.strip (i x)) hr.budget (hrec x).2
  let G : ∀ x : D, Frame p.T (d.M (n+1) x.val) := fun x => (step x).1.some
  let U := fun x : D => s.prediction u.U (i x)
  have hu : Continuous fun z : D × p.I => U z.1 z.2.val :=
    (u.prediction_continuous hr hc).comp (f := fun z : D × p.I => (i z.1,z.2))
      ((i.continuous.comp continuous_fst).prodMk continuous_snd)
  refine ⟨⟨G,fun x => b₀ (U x) (G x),fun x => ((step x).2 (G x)).1,
    Matrix.joint_reference (B := U) hr.time.le (hc.on_set (n+1) D) G hu,?_⟩⟩
  intro x
  obtain ⟨r,hs⟩ := s.recovered (i x)
  have ht := (step x).2 (G x)
  exact hr.widths.succ hr.box hr.scale (s.member (i x)) hs (ha (i x))
    (hrec x).1 ht.1 ht.2

end Output
end Stage

/-- Two continuous assignments at each level force a single point
where the actual terminal observations are unbounded. -/
theorem contradiction {U : ℝ → Mat} {f : ℝ} (hr : p.Ready a) (hc : d.JointM)
    (hfirst : d.FirstData U f)
    (later : ∀ n (B : Set a.enlarge.space), IsClosed B → B.Nonempty → ∀ s : d.Stage n B,
      s.Matched → Nonempty s.Output) : False := by
  let I := fun n A => Nonempty (d.Stage n A)
  refine no_growth hr.box.data hr.storage I (hfirst.stage hr hc) ?_ hr.large hr.cpos
    (fun x n => ‖d.M n x p.T‖) ?_ (d.bounded hr.box)
  · rintro n A _ _ ⟨s⟩
    obtain ⟨hf,hm⟩ := s.admissible hr hc
    refine ⟨s.amplitude,hf,hm,?_⟩
    intro B hB hb
    obtain ⟨u⟩ := later n B hB hb s.assigned s.matched
    exact ⟨u.q,u.shape,u.value,fun _ _ => u.successor hr hc s.matched⟩
  · rintro n A ⟨s⟩ x hx
    exact s.growth ⟨x,hx⟩

end Gsqg.Plane.Core.Scene

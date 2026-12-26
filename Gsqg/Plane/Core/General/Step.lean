module

public import Gsqg.Plane.Core.General.Stage
public import Gsqg.Plane.Core.General.Successive
public import Gsqg.Plane.Core.General.Widths

/-!
# Updating the frame on the exact profile set

Both the assigned planar profile and the assigned trajectory are
matched before invoking recovery. The recovered observation and
plateau are then used for the next physical frame.
-/

@[expose] public section
noncomputable section

open Set

namespace Gsqg.Plane.Core.General.Scene

open MovingFrame
open StripSpace (Parameters)
open FirstStretch (b₀)
open Scales (L Q H)
open TimeChange (speed)
open PredictionRate (predicted)

set_option maxHeartbeats 750000
set_option maxRecDepth 8000

variable {p : Plan} {a : Parameters} {d : Scene p a} {n : ℕ}
  {A B : Set (Space p a)}

namespace Stage

def restrict (s : d.Stage n A) (h : B ⊆ A) : d.Stage n B where
  frame x := s.frame ⟨x.val,h x.property⟩
  reference x := s.reference ⟨x.val,h x.property⟩
  member x := s.member ⟨x.val,h x.property⟩
  continuous := s.continuous.comp
    ((continuous_fst.subtypeVal.subtype_mk (fun z => h z.1.property)).prodMk continuous_snd)
  recovered x := s.recovered ⟨x.val,h x.property⟩

def assigned (s : d.Stage n A) : d.Stage n (amplitudeSet n s.amplitude) :=
  s.restrict (amplitude_subset n s.amplitude)

theorem matched (s : d.Stage n A) : s.assigned.Matched :=
  fun x => x.property.choose_spec

theorem admissible (s : d.Stage n A) (hr : p.Ready a) (hc : d.JointM) :
    Continuous s.amplitude ∧ ∀ x, s.amplitude x ∈ a.amps n := by
  let T : p.I := ⟨p.T,right_mem_Icc.mpr hr.time.le⟩
  have h := FrameExistence.frame_continuous hr.time.le (hc.on_set n A) s.frame
  have hg : Continuous (fun x : A => (s.frame x).g p.T) :=
    h.g.comp (continuous_id.prodMk (continuous_const (y := T)))
  have hR (x : A) :
      (s.frame x).g p.T ∈ Icc (Real.exp (p.c*a.L n)) (Real.exp (p.C*a.L n)) := by
    rw [hr.scale]
    exact (s.member x).grow
  have hp (x) := (Real.exp_pos _).trans_le (hR x).1
  have hw : 0 < a.width n := Real.exp_pos _
  have hd : Continuous fun x : A => a.width n / (s.frame x).g p.T :=
    continuous_const.div hg (fun x => (hp x).ne')
  exact ⟨continuous_const.mul (hd.rpow_const fun x => Or.inl (div_pos hw (hp x)).ne'),
    fun x => hr.storage.amplitude n _ (hR x).1 (hR x).2⟩

theorem growth (s : d.Stage n A) (x : A) :
    p.c * Scales.H p.b n ≤ ‖d.M n x.val p.T‖ :=
  (s.member x).final

def prediction (s : d.Stage n B) (U : B → ℝ → Mat) (x : B) :=
  predicted (s.frame x) (speed a.α (H p.b (n+1)) p.T (s.frame x).g) (U x)

def Recovered (s : d.Stage n B) (U : B → ℝ → Mat) (x : B) : Prop :=
  (∀ t ∈ p.I, ∀ z : Point, Kernel.radius z ≤ 2*(p.γ * (s.frame x).δ (a.width n) t) →
    packet x.val n (d.family.Ψ x.val t z) = 1) ∧
    Matrix.Recovered p.T p.τ (L p.b (n+1)) (H p.b (n+1)) (d.M (n+1) x.val)
      (s.prediction U x)

/-- Quantitative strip outputs, with a recovery test at exactly the
points selecting this profile. -/
structure Output (s : d.Stage n B) where
  f : ℝ
  range : f ∈ Icc p.lo p.hi
  q : B → profiles a n
  value : ∀ z : Point, Continuous fun x => StripSpace.value (q x).val z
  h : C(B,RealStrip.Offset p.T (L p.b n))
  U : B → ℝ → Mat
  continuous : Continuous fun z : B × p.I => U z.1 z.2.val
  strip : ∀ x, Matrix.Strip p.T (Q p.b (n+1)) (L p.b (n+1))
    (FirstScale.duration p.c₀ f (L p.b (n+1))) p.β p.cA p.CA f p.τ
    (speed a.α (H p.b (n+1)) p.T (s.frame x).g) (U x)
  recover : ∀ x, packet x.val n = StripSpace.value (q x).val → offset x.val n = h x →
    s.Recovered U x

namespace Output

variable {s : d.Stage n B} (u : s.Output)

theorem prediction_continuous (hr : p.Ready a) (hc : d.JointM) :
    Continuous fun z : B × p.I => s.prediction u.U z.1 z.2.val :=
  Matrix.joint_prediction a.α (H p.b (n+1)) hr.time.le
    (hc.on_set n B) s.frame u.continuous

/-- On this set the old conditions, the amplitude equation and the
new planar profile equation all hold. -/
theorem successor (hr : p.Ready a) (hc : d.JointM) (ha : s.Matched) :
    Nonempty (d.Stage (n+1) (profileSet n u.q u.h)) := by
  let D := profileSet n u.q u.h
  let i := profileInclusion n u.q u.h
  have hrec (x : D) : s.Recovered u.U (i x) :=
    u.recover (i x) (profile_eq u.q u.h x).1 (profile_eq u.q u.h x).2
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
  exact Separated.succ hr (s.member (i x)) hs (ha (i x))
    (hrec x).1 ht.1 ht.2

end Output
end Stage

/-- Two continuous assignments at each level force a single point
where the actual terminal observations are unbounded. -/
theorem unbounded (hr : p.Ready a) (hc : d.JointM)
    (hfirst : Nonempty (d.Stage 0 univ))
    (later : ∀ n (B : Set (Space p a)), IsClosed B → B.Nonempty → ∀ s : d.Stage n B,
      s.Matched → Nonempty s.Output) :
    ∃ x : Space p a, ∀ n, p.c * H p.b n ≤ ‖d.M n x p.T‖ := by
  let I := fun n A => Nonempty (d.Stage n A)
  have step : ∀ n A, Prefix n A → I n A →
      ∃ D : Set (Space p a), D ⊆ A ∧ Prefix (n+1) D ∧ I (n+1) D := by
    rintro n A hA ⟨s⟩
    obtain ⟨hf,hm⟩ := s.admissible hr hc
    have hb := hA.amplitude hr s.amplitude hf hm
    obtain ⟨u⟩ := later n _ hb.closed (hb.nonempty hr) s.assigned s.matched
    exact ⟨_,(profile_subset n u.q u.h).trans (amplitude_subset n s.amplitude),
      hb.profile hr u.q u.value u.h,u.successor hr hc s.matched⟩
  obtain ⟨x,hx⟩ := common hr I hfirst step
  refine ⟨x,fun n => ?_⟩
  obtain ⟨A,⟨s⟩,ha⟩ := hx n
  exact s.growth ⟨x,ha⟩

end Gsqg.Plane.Core.General.Scene

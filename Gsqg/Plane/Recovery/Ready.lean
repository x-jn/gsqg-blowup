module

public import Gsqg.Plane.Recovery.Field
public import Gsqg.Plane.Core.Stage
public import Gsqg.Plane.Core.Matrix.Recovery
public import Gsqg.Plane.Core.Input.Field
public import Gsqg.GeneralEarly

/-! # Uniform planar recovery for an ordinary generation

The same measured matrix and the same strip frame occur in the input
and the output. All estimates are on the closed slab.
-/

@[expose] public section
noncomputable section
open Set
namespace Gsqg.Plane.Recovery
open MovingFrame

variable {p : Core.Plan} {a : StripSpace.Parameters} {d : Core.Scene p a}
  {n : ℕ} {A : Set a.enlarge.space}

set_option maxRecDepth 10000

/-- Derivative at zero of the cutoff self-velocity in the strip chart. -/
def selfMatrix (α d : ℝ) (W : Path) (t : ℝ) : Mat :=
  fderiv ℝ (LevelVelocity.Kd GevreyBump.ρ α d (W t)) 0

/-- The rates and plateau of the true next prefix. -/
def Recovered (s : d.Stage n A) (x : A) (W : Path) : Prop :=
    Core.Matrix.Recovered p.T p.τ (Scales.L p.b (n+1)) (Scales.H p.b (n+1))
      (d.M (n+1) x.val)
      (PredictionRate.predicted (s.frame x)
        (TimeChange.speed a.α (Scales.H p.b (n+1)) p.T (s.frame x).g)
        (selfMatrix a.α (p.params a n).d W)) ∧
    ∀ t ∈ p.I, ∀ z : Point, Kernel.radius z ≤ 2*(p.γ*(s.frame x).δ (a.width n) t) →
      Core.packet a x.val n (d.family.Ψ x.val t z) = 1

/-- Uniformity over all closed subfamilies, before and after matching. -/
structure Results (d : Core.Scene p a) : Prop where
  continuous : ∀ {n : ℕ} {A : Set a.enlarge.space},
    p.Ready a → d.JointM → ∀ [CompactSpace A] (s : d.Stage n A),
    Continuous (fun z : (A × p.I) × Compactness.box (p.params a n).R =>
      V₀ d z.1.1.val (s.frame z.1.1) z.1.2 z.2)
  field : ∀ {n : ℕ} {A : Set a.enlarge.space},
    p.Ready a → ∀ (s : d.Stage n A), s.Matched → ∀ (x : A) (t : p.I),
      Core.FieldOn a.α (p.params a n).D p.CV (p.params a n).d
        (p.params a n).R (V₀ d x.val (s.frame x) t)
  recover : ∀ {n : ℕ} {A : Set a.enlarge.space},
    p.Ready a → d.JointM → ∀ (s : d.Stage n A), s.Matched → ∀ (x : A)
      {u : GeneralInputs.Datum (p.params a n)},
      Core.InputReads u (d.M n x.val) (s.reference x) (s.frame x)
        (fun t => V₀ d x.val (s.frame x) t) (fun t => source d x.val (s.frame x) t) →
      ∀ {W : Path} {q₀ : Field} {m : ℕ} {B : ℕ → ℝ} {V₀ V₁ : Velocity},
        GeneralEarly.Result u.frame a.α (p.Cw+6) (Scales.L p.b n) (Scales.H p.b n)
          p.γ (a.width n) (fun t => StripProjection.coord (u.p t) []) u.θ V₀ V₁ W q₀ m B →
        Core.packet a x.val n = q₀ → Recovered s x W

def Ready (α K : ℝ) (p : Core.Plan) : Prop :=
  ∀ {a : StripSpace.Parameters} {d : Core.Scene p a}, a.α = α → d.K = K → Results d

theorem Ready.continuous (h : Ready a.α d.K p) (hr : p.Ready a)
    (hj : d.JointM) [CompactSpace A] (s : d.Stage n A) :
    Continuous (fun z : (A × p.I) × Compactness.box (p.params a n).R =>
      V₀ d z.1.1.val (s.frame z.1.1) z.1.2 z.2) :=
  (h (d := d) rfl rfl).continuous hr hj s

theorem Ready.field (h : Ready a.α d.K p) (hr : p.Ready a)
    (s : d.Stage n A) (ham : s.Matched) (x : A) (t : p.I) :
    Core.FieldOn a.α (p.params a n).D p.CV (p.params a n).d
      (p.params a n).R (V₀ d x.val (s.frame x) t) :=
  (h (d := d) rfl rfl).field hr s ham x t

theorem Ready.recover (h : Ready a.α d.K p) (hr : p.Ready a)
    (hj : d.JointM) (s : d.Stage n A) (ham : s.Matched) (x : A)
    {u : GeneralInputs.Datum (p.params a n)}
    (reads : Core.InputReads u (d.M n x.val) (s.reference x) (s.frame x)
      (fun t => V₀ d x.val (s.frame x) t) (fun t => source d x.val (s.frame x) t))
    {W : Path} {q₀ : Field} {m : ℕ} {B : ℕ → ℝ} {V₀ V₁ : Velocity}
    (scalar : GeneralEarly.Result u.frame a.α (p.params a n).CM (p.params a n).l
      (p.params a n).Hp p.γ (a.width n) (fun t => StripProjection.coord (u.p t) []) u.θ
      V₀ V₁ W q₀ m B)
    (hq : Core.packet a x.val n = q₀) : Recovered s x W :=
  (h (d := d) rfl rfl).recover hr hj s ham x reads scalar hq

end Gsqg.Plane.Recovery

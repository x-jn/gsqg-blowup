module

public import Gsqg.Plane.Core.General.History

/-! # Physical observations on the closed subfamilies -/

@[expose] public section
noncomputable section

open Set

namespace Gsqg.Plane.Core.General

open MovingFrame
open StripSpace (Parameters)

set_option maxHeartbeats 700000
set_option maxRecDepth 8000

/-- A normalized realization of the particular compact family. -/
structure Scene (p : Plan) (a : Parameters) where
  K : ℝ
  R : ℝ
  σ : ℝ
  η : ℝ
  q : Field
  kernel : 1 ≤ K
  seed : Seed R q
  scale : 0 < σ
  contraction : σ ≤ 1
  small : η ∈ Ioc (0 : ℝ) 1
  family : Family (X := Space p a) a.α K η p.T (normalizedTrial q σ)

namespace Scene

variable {p : Plan} {a : Parameters}

def M (d : Scene p a) (n : ℕ) (x : Space p a) : ℝ → Mat :=
  observe a.α (prefixField d.q d.σ x n) (d.family.Ψ x) (d.family.V x)

/-- A fixed finite prefix uses the actual flow and all its old plateaux.
Only the frame and reference have to be chosen jointly. -/
structure Stage (d : Scene p a) (n : ℕ) (A : Set (Space p a)) where
  frame : ∀ x : A, Frame p.T (d.M n x.val)
  reference : A → ℝ → ℝ
  member : ∀ x, LaterStretch.Member p.c p.C p.τ (Scales.L p.b n) (Scales.H p.b n)
    (Scales.p p.b n) (frame x) (reference x)
  continuous : Continuous fun z : A × p.I => reference z.1 z.2.val
  recovered : ∀ x : A, ∃ r, Separated d.q d.σ x.val
    (d.family.Ψ x.val) n r (frame x)

variable {d : Scene p a}

def JointM (d : Scene p a) : Prop :=
  ∀ n, Continuous fun z : Space p a × p.I => d.M n z.1 z.2.val

theorem JointM.on_set (h : d.JointM) (n : ℕ) (A : Set (Space p a)) :
    Continuous fun z : A × p.I => d.M n z.1.val z.2.val :=
  (h n).comp (f := fun z : A × p.I => (z.1.val,z.2))
    (continuous_fst.subtypeVal.prodMk continuous_snd)

namespace Stage

variable {n : ℕ} {A : Set (Space p a)} (s : d.Stage n A)

def shift (_s : d.Stage n A) (x : A) : ℝ → Point := General.shift x.val n

def amplitude (x : A) : ℝ :=
  StripMap.imageAmplitude a n ((s.frame x).g p.T)

def Matched : Prop := ∀ x : A, General.amplitude x.val n = s.amplitude x

end Stage
end Scene

end Gsqg.Plane.Core.General

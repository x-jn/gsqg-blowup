module

public import Gsqg.Plane.Core.Assembly
public import Gsqg.Plane.Core.Assign
public import Gsqg.Plane.Recovery.Ready
public import Gsqg.GeneralOutputsTopology
public import Gsqg.StripVelocityEarly
public import Gsqg.GeneralClock

/-!
# Restriction of an ordinary strip to a closed amplitude set

Both profile assignment and physical comparison use the same selected
scalar. The original physical frame and the normalized representative
of the input agree on the entire time interval.
-/

@[expose] public section
noncomputable section

open Set

namespace Gsqg.Plane.Core

open StripSpace (Parameters)
open Scales (L Q H)
open StripVelocityEarly (matrix)
open FirstScale (duration)

set_option maxHeartbeats 1000000
set_option maxRecDepth 16000

/-- The parts of a selected general strip used in the induction. -/
structure Selected (p : Plan) (a : Parameters) (n : ℕ) where
  f : ℝ
  range : f ∈ Icc p.lo p.hi
  W : GeneralInputs.Datum (p.params a n) → Path
  q : GeneralInputs.Datum (p.params a n) → Field
  shape : ∀ u, StripMap.PlaneResult a n (q u)
  scalar : ∀ u : GeneralInputs.Datum (p.params a n), ∃ (V₀ V₁ : Velocity) (m : ℕ) (D : ℕ → ℝ),
    GeneralEarly.Result u.frame a.α (p.Cw+6) (L p.b n) (H p.b n) p.γ (a.width n)
      (fun t => StripProjection.coord (u.p t) []) u.θ V₀ V₁ (W u) (q u) m D
  strip : ∀ u : GeneralInputs.Datum (p.params a n), Matrix.Strip p.T (Q p.b (n+1)) (L p.b (n+1))
    (duration p.c₀ f (L p.b (n+1))) p.β p.cA p.CA f p.τ
    (GeneralClock.rate u) (matrix a.α (p.params a n).d (W u))
  outputs : GeneralOutputs.S5 (p.params a n).R (a.width n) p.T q
    (fun u => matrix a.α (p.params a n).d (W u))

variable {p : Plan} {a : Parameters} {d : Scene p a} {K : ℝ}
  {n : ℕ} {B : Set a.enlarge.space}

theorem Selected.apply (v : Selected p a n) (hr : p.Ready a)
    (hc : d.JointM) (hB : IsClosed B) (s : d.Stage n B) (ham : s.Matched)
    (hrc : Recovery.Results d) : Nonempty s.Output := by
  let : CompactSpace a.enlarge.space := isCompact_iff_compactSpace.mp hr.box.data.compact
  let : CompactSpace B := isCompact_iff_compactSpace.mp hB.isCompact
  obtain ⟨u,hu⟩ := s.assign hr hc hB (hrc.continuous hr hc s)
    (fun z => hrc.field hr s ham z.1 z.2)
  have hj := v.outputs.comp u.continuous
  refine ⟨⟨v.f,v.range,v.q ∘ u,fun x => v.shape (u x),fun z _ => hj.value z,
    fun x => matrix a.α (p.params a n).d (v.W (u x)),hj.joint_matrix,?_,?_⟩⟩
  · intro x
    exact (v.strip (u x)).congr (Matrix.speed_congr a.α (H p.b (n+1)) (hu x).length)
  · intro x hq _
    obtain ⟨V₀,V₁,m,D,hscalar⟩ := v.scalar (u x)
    have h := hrc.recover hr hc s ham x (hu x) hscalar hq
    exact ⟨h.2,h.1⟩

theorem Later.of_selected (hr : p.Ready a) (hrc : Recovery.Ready a.α K p)
    (h : ∀ n, Nonempty (Selected p a n)) : Later p a K := by
  intro d he hj n B hB _ s ham
  obtain ⟨v⟩ := h n
  exact v.apply hr hj hB s ham (hrc rfl he)

end Gsqg.Plane.Core

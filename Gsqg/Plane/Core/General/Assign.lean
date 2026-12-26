module

public import Gsqg.Plane.Core.General.Compact
public import Gsqg.Plane.Core.General.Input
public import Gsqg.Plane.Recovery.OffsetReady

/-!
# Continuous physical inputs on a closed amplitude set

The frame, the actual flow and the offset at the chosen index all
come from the same trial. The recovery estimates give the H3 field
on its fixed square. The younger source uses the full physical tail
before truncation.
-/

@[expose] public section
noncomputable section

open Set

namespace Gsqg.Plane.Core.General.Scene.Stage

open StripSpace (Parameters)
open Compactness (box)
open Recovery.Offset (V₀ source)

set_option maxHeartbeats 900000
set_option maxRecDepth 12000

variable {p : Plan} {a : Parameters} {d : Scene p a} {n : ℕ}
  {A : Set (Space p a)} (s : d.Stage n A)

def field (z : A × p.I) : Point → Point := V₀ d z.1.val (s.frame z.1) z.2.val

def Reads (x : A) (u : RealStrip.Datum (p.params a n)) : Prop :=
  InputReads u (d.M n x.val) (s.reference x) (s.frame x)
    (fun t => V₀ d x.val (s.frame x) t.val)
    (fun t => source d x.val (s.frame x) t.val)

theorem window_continuous (hr : p.Ready a) :
    Continuous fun z : A × (p.params a n).Ip => s.reference z.1 z.2.val :=
  let i : (p.params a n).Ip → p.I := fun t =>
    ⟨t.val,(hr.valid n).start.trans t.property.1,t.property.2⟩
  have hi : Continuous i := continuous_subtypeVal.subtype_mk _
  s.continuous.comp (continuous_fst.prodMk (hi.comp continuous_snd))

private theorem inverse_continuous :
    Joint p.T (fun x : A => d.family.Ψ x.val) := by
  let i := fun z : A × p.I × Point => (z.1.val,z.2)
  have hi : Continuous i := continuous_fst.subtypeVal.prodMk continuous_snd
  have h := d.family.continuous_Ψ
  unfold Joint at h
  exact h.comp hi

theorem assign (hr : p.Ready a) (hj : d.JointM) (hA : IsClosed A)
    (hV : Continuous fun z : (A × p.I) × box (p.params a n).R => s.field z.1 z.2)
    (hv : ∀ z, FieldOn a.α (p.params a n).D p.CV (p.params a n).d
      (p.params a n).R (s.field z)) :
    ∃ u : C(A,RealStrip.Datum (p.params a n)), ∀ x, s.Reads x (u x) := by
  let : CompactSpace (Space p a) := hr.compact_space
  let : TopologicalSpace.MetrizableSpace (Space p a) := hr.metrizable_space
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA.isCompact
  exact continuous_tail_input hr n
    (show Continuous (fun x : A => x.val) from continuous_subtypeVal)
    (inverse_continuous (A := A) (d := d)) s.frame s.member
    (hj.on_set n A) (s.window_continuous hr) hV hv

theorem continuous_input (hr : p.Ready a) (hj : d.JointM) (hA : IsClosed A)
    (ham : s.Matched) (hrec : Recovery.Offset.Results d) :
    ∃ u : C(A,RealStrip.Datum (p.params a n)), ∀ x, s.Reads x (u x) := by
  let : CompactSpace (Space p a) := hr.compact_space
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA.isCompact
  exact s.assign hr hj hA (hrec.continuous hr hj s)
    (fun z => hrec.field hr s ham z.1 z.2)

end Gsqg.Plane.Core.General.Scene.Stage

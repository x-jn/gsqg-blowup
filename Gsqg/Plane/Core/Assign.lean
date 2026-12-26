module

public import Gsqg.Plane.Core.Stage
public import Gsqg.Plane.Core.Input
public import Gsqg.Plane.Recovery.Field

/-!
# Supplying the four physical paths on an amplitude set

Only the value topology on the H3 field is needed. The H4 input is
the entire transported younger scalar restricted to the prescribed
rectangle. Both use the original flow at each trial.
-/

@[expose] public section
noncomputable section

open Set

namespace Gsqg.Plane.Core.Scene.Stage

open StripSpace (Parameters)
open Compactness (box)
open Recovery (V₀ source)

set_option maxHeartbeats 900000
set_option maxRecDepth 8000

variable {p : Plan} {a : Parameters} {d : Scene p a} {n : ℕ}
  {B : Set a.enlarge.space} (s : d.Stage n B)

/-- Actual field before packaging in the jet topology. -/
def field (z : B × p.I) : Point → Point := V₀ d z.1.val (s.frame z.1) z.2.val

def Reads (x : B) (u : GeneralInputs.Datum (p.params a n)) : Prop :=
  InputReads u (d.M n x.val) (s.reference x) (s.frame x)
    (fun t => V₀ d x.val (s.frame x) t.val)
    (fun t => source d x.val (s.frame x) t.val)

theorem window_continuous (hr : p.Ready a) :
    Continuous fun z : B × (p.params a n).Ip => s.reference z.1 z.2.val :=
  let i : (p.params a n).Ip → p.I := fun t =>
    ⟨t.val,(hr.valid n).start.trans t.property.1,t.property.2⟩
  have hi : Continuous i := continuous_subtypeVal.subtype_mk _
  s.continuous.comp (continuous_fst.prodMk (hi.comp continuous_snd))

private theorem inverse_continuous :
    Joint p.T (fun x : B => d.family.Ψ x.val) := by
  let i := fun z : B × p.I × Point => (z.1.val,z.2)
  have hi : Continuous i := continuous_fst.subtypeVal.prodMk continuous_snd
  have h := d.family.continuous_Ψ
  unfold Joint at h
  exact h.comp hi

theorem assign (hr : p.Ready a) (hc : d.JointM) (hB : IsClosed B)
    (hV : Continuous fun z : (B × p.I) × box (p.params a n).R => s.field z.1 z.2)
    (hv : ∀ z, FieldOn a.α (p.params a n).D p.CV (p.params a n).d
      (p.params a n).R (s.field z)) :
    ∃ u : C(B,GeneralInputs.Datum (p.params a n)), ∀ x, s.Reads x (u x) := by
  let : CompactSpace a.enlarge.space := isCompact_iff_compactSpace.mp hr.box.data.compact
  let : TopologicalSpace.MetrizableSpace a.enlarge.space := hr.box.data.metrizable
  let : CompactSpace B := isCompact_iff_compactSpace.mp hB.isCompact
  have hl : (p.params a n).l = a.L n := by rw [hr.scale]; rfl
  exact continuous_tail_input (hr.valid n) hr.box hr.small hl rfl (hr.scale_large n)
    (hr.p_bound n) (show Continuous (fun x : B => x.val) from continuous_subtypeVal)
    (fun x : B => d.family.flow x.val) (inverse_continuous (B := B) (d := d))
    s.frame s.member (hc.on_set n B) (s.window_continuous hr) hV hv

end Gsqg.Plane.Core.Scene.Stage

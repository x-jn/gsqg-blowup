module

public import Gsqg.Plane.Recovery.OffsetControl
public import Gsqg.Plane.Recovery.SpreadGeneral
public import Gsqg.Plane.Core.General.Input.Field

/-!
# Admission of the displaced physical field to the real strip

The older field is estimated after translation. The other two terms
have already been centered at the material origin and translated.
All three bounds therefore refer to the same reference square, including
its faces. Their traces vanish on the entire plane.
-/

@[expose] public section
noncomputable section
open Set
open scoped ContDiff
namespace Gsqg.Plane.Recovery.Offset

open Core.General (Scene Space FieldOn)
open StripTrace (Free)
open StripGevrey (three_terms)

set_option maxRecDepth 12000
set_option maxHeartbeats 600000

variable {p : Core.Plan} {a : StripSpace.Parameters} {d : Scene p a}
  {n : ℕ} {A : Set (Space p a)}

/-- The same field has global smoothness and zero divergence, and
satisfies the full H3 jet estimate on the prescribed closed square. -/
theorem field_admissible (hr : p.Ready a) (s : d.Stage n A) (ham : s.Matched)
    (x : A) (t : p.I) (ho : OldControl a.α d.K p.γ p.CV p.b)
    (hb : Boxes a.α p.c p.C p.b) (hf : FarControl a.α p.CV p.Cw p.c p.b) :
    let f := V₀ d x.val (s.frame x) t
    ContDiff ℝ ∞ f ∧ (∀ z, Free f z) ∧
      RealStrip.FieldBounds a.α (p.params a n).D p.CV (p.params a n).d (p.params a n).R f := by
  intro f
  obtain ⟨Z,hG,hv⟩ := hb rfl rfl rfl rfl hr ho s ham x
  obtain ⟨hu,_,_,_,hu',h₁⟩ := ho rfl rfl rfl rfl rfl hr s x t
  obtain ⟨h₂,h₃,hw,hy,hw',hy'⟩ := hf rfl rfl rfl rfl rfl hr s ham x hG hv t
  have ht : ContDiff ℝ ∞ (fun z : Point => z - Core.General.shift x.val n t) :=
    contDiff_id.sub contDiff_const
  have hs : ContDiff ℝ ∞ f := ((hu.comp ht).add hw).add hy
  have hg (z : Point) : Free f z := ((hu' z).add (hw' z)).add (hy' z)
  have hj : ∀ z ∈ Compactness.box (p.params a n).R, ContDiffAt ℝ ∞ f z :=
    fun _ _ => hs.contDiffAt
  exact ⟨hs,hg,three_terms (p.params a n).R_pos hj h₁ h₂ h₃ (Set.eqOn_refl _ _),
    fun z _ => (hg z).zero⟩

/-- The real-strip input stores the given field exactly on the square. -/
theorem field_on (hr : p.Ready a) (s : d.Stage n A) (ham : s.Matched) (x : A) (t : p.I)
    (ho : OldControl a.α d.K p.γ p.CV p.b) (hb : Boxes a.α p.c p.C p.b)
    (hf : FarControl a.α p.CV p.Cw p.c p.b) :
    FieldOn a.α (p.params a n).D p.CV (p.params a n).d (p.params a n).R
      (V₀ d x.val (s.frame x) t) := by
  obtain ⟨hs,_,ha⟩ := field_admissible hr s ham x t ho hb hf
  exact Core.General.FieldOn.of_admissible (fun _ _ => hs.contDiffAt) ha

end Gsqg.Plane.Recovery.Offset

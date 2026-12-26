module

public import Gsqg.Plane.Core.General.Assembly
public import Gsqg.Plane.Core.General.Assign
public import Gsqg.Plane.Core.General.Offset.Fixed

/-!
# The moving strip on the closed amplitude set

The sampled profile uses the input displacement. On the next closed
set the selected path agrees with this displacement, giving the
physical trajectory tested by recovery.
-/

@[expose] public section
noncomputable section

open Set

namespace Gsqg.Plane.Core.General

open StripSpace (Parameters)
open Scales (L Q H)
open RealStrip (sampleMatrix)

set_option maxHeartbeats 1600000
set_option maxRecDepth 18000

variable {p : Plan} {a : Parameters} {d : Scene p a} {K : ℝ}
  {n : ℕ} {B : Set (Space p a)}

theorem Selected.apply (v : Selected p a n) (hr : p.Ready a)
    (hc : d.JointM) (hB : IsClosed B) (s : d.Stage n B) (ham : s.Matched)
    (hrc : Recovery.Offset.Results d) : Nonempty s.Output := by
  obtain ⟨u,hu⟩ := s.continuous_input hr hc hB ham hrc
  let r := fun x : B => offset x.val n
  let U := fun x : B => sampleMatrix a.α (p.params a n).d (v.W (u x)) (r x)
  have hr' : Continuous r := by
    have h : Continuous (fun x : B => x.val n) := (continuous_apply n).comp continuous_subtypeVal
    exact h.snd.snd
  have hp := u.continuous.prodMk hr'
  have hU : Continuous fun z : B × p.I => U z.1 z.2.val :=
    v.readout.matrix.comp ((hp.comp continuous_fst).prodMk continuous_snd)
  have hstrip (x : B) : Matrix.Strip p.T (Q p.b (n+1)) (L p.b (n+1))
      (FirstScale.duration p.c₀ v.f (L p.b (n+1))) p.β p.cA p.CA v.f p.τ
      (TimeChange.speed a.α (H p.b (n+1)) p.T (s.frame x).g) (U x) :=
    (v.strip (u x) (r x)).congr (Matrix.speed_congr a.α (H p.b (n+1)) (hu x).length)
  obtain ⟨h,hd⟩ := Offset.select_fixed (p := p) (a := a) (n := n)
    (X := ↥B) (x := fun x : B => x.val)
    (M := fun x => d.M n x.val) (r := s.reference) (u := ⇑u) (W := v.W) (D := v.E) (freq := v.f)
    hr v.scale s.frame (hc.on_set n B) continuous_subtypeVal u.continuous v.readout
    v.force v.range s.member hstrip
  refine ⟨⟨v.f,v.range,fun x => v.q (u x) (r x),fun z => (v.value z).comp hp,
    h,U,hU,hstrip,?_⟩⟩
  intro x hq he
  obtain ⟨V₀,V₁,q₀,m,D,hscalar,hinit⟩ := v.scalar (u x)
  have hi := hinit (r x)
  rw [← hq] at hi
  have hrec := hrc.recover hr hc s ham x (hu x) hscalar hi (hd x (hu x) he)
  exact ⟨hrec.2,hrec.1⟩

theorem Later.of_selected (hr : p.Ready a) (hrc : Recovery.Offset.Ready a.α K p)
    (h : ∀ n, Nonempty (Selected p a n)) : Later p a K := by
  intro d he hj n B hB _ s ham
  obtain ⟨v⟩ := h n
  exact v.apply hr hj hB s ham (hrc rfl he)

end Gsqg.Plane.Core.General

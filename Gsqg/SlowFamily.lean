module

public import Gsqg.SlowStrip

@[expose] public section

/-!
# A common interval for families of slow solutions

In §5.11 Step 2 the length T stays fixed. Replacing the duration field
by T makes every weighted density live in the same Bochner L¹ space.
No identification of the varying analytic weights is involved.
-/

noncomputable section
open Set
namespace Gsqg.SlowFixedContinuous
open SlowStrip

variable {T : ℝ}

def retime (p : {p : Scales // p.T = T}) : Scales where
  T := T
  time_pos := p.property ▸ p.val.time_pos
  c := p.val.c
  c_pos := p.val.c_pos
  L := p.val.L
  L_pos := p.val.L_pos
  bar := p.val.bar
  scale := p.val.scale
  bar_pos := p.val.bar_pos
  anti := by obtain ⟨q,rfl⟩ := p; exact q.anti
  lower := by obtain ⟨q,rfl⟩ := p; exact q.lower
  upper := by obtain ⟨q,rfl⟩ := p; exact q.upper

theorem retime_eq (p : {p : Scales // p.T = T}) : retime p = p.val := by
  obtain ⟨p,rfl⟩ := p
  rfl

end Gsqg.SlowFixedContinuous

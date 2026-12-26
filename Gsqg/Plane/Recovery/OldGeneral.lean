module

public import Gsqg.Plane.Recovery.OldGeneralControl
public import Gsqg.Plane.Recovery.OldGeneralTransport
public import Gsqg.Plane.Core.General.Packets.Waves

/-!
# Uniform older-field control on the moving-center stages

The estimate applies before the new amplitude is matched. It uses the
recovered older plateaux and the actual frame of their observed gradient.
-/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology

namespace Gsqg.Plane.Recovery.Offset

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

theorem eventually_old_control {α K γ : ℝ} (ha : 0 < α) (hu : α < 1)
    (hK : 1 ≤ K) (hγ : 0 < γ) :
    ∃ CV₀ : ℝ, 1 ≤ CV₀ ∧ ∀ {CV}, CV₀ ≤ CV → ∀ᶠ b in atTop, OldControl α K γ CV b := by
  obtain ⟨B,hB,ho⟩ := old_transport ha hu hK hγ
  refine ⟨B,hB,?_⟩
  intro CV hcv
  filter_upwards [ho] with b hb
  intro p a d A n he hk hg hv hbase h s x t
  subst α K γ b
  obtain ⟨r,hsep⟩ := s.recovered x
  have hw : 0 < a.width n := Real.exp_pos _
  have hh := hb (n := n) (m := Core.General.height d.σ x.val) (R := fun i => r i t)
    (q := Core.General.wave d.q d.σ x.val) (f := Core.General.prefixField d.q d.σ x.val n)
    (F := s.frame x) (d.family.flow x.val) (d.family.background x.val) d.small.2
    (Core.General.prefixField_sum d.q d.σ x.val n)
    (fun i _ => h.height_pos d.scale x.val i) (fun i hi => hsep.pos i hi t t.property)
    (fun i hi => hsep.ordered i hi t t.property) (fun i hi => hsep.cost i hi t t.property)
    (fun i _ => h.wave_smooth d.seed d.σ x.val i)
    (fun i _ => h.wave_compact d.seed d.scale x.val i)
    (fun i _ => h.wave_range d.seed d.σ x.val i)
    (fun i hi => hsep.plateau i hi t t.property) hw t.property (hsep.gap t t.property) rfl
  obtain ⟨hs,hz,hf,hl,hg',ht⟩ := hh
  refine ⟨hs,hz,hf,hl,hg' (Core.General.shift x.val n t),?_⟩
  have hthird := ht (p.params a n).d (p.params a n).d_pos (old_cutoff_le h n)
    (Core.General.shift x.val n t) (old_shift_fits h x.val n t)
  exact StripGevrey.Third.mono (p.params a n).D_pos (p.params a n).d_pos
    (zero_le_one.trans hB) (hcv.trans_eq hv.symm) hthird

end Gsqg.Plane.Recovery.Offset

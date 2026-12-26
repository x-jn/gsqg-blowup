module

public import Gsqg.Plane.Recovery.OffsetTrial
public import Gsqg.Plane.Recovery.OffsetAdmissible
public import Gsqg.Plane.Recovery.OffsetPlateau
public import Gsqg.Plane.Recovery.CompareOffsetSmall
public import Gsqg.Plane.Recovery.OldGeneral
public import Gsqg.Plane.Recovery.FarJoint
public import Gsqg.Plane.Recovery.TimeGeneral
public import Gsqg.Plane.Core.General.Widths

/-! # Recovery of the actual matrix and plateau in a material frame

For each family the strip velocity and the profile are read from the
same ordinary strip solution. The additional sampling ODE gives the
location at which the self-matrix is evaluated. All estimates refer
to the true inverse flow, including the initial foot of each orbit.
-/

@[expose] public section
noncomputable section
open Set Filter Real
namespace Gsqg.Plane.Recovery.Offset
open Core.General (Scene shift packet)
open Scales

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

variable {p : Core.Plan} {a : StripSpace.Parameters} {d : Scene p a}

/-- The estimates use only the part of the preceding history included
in a stage. The fields and the comparison are uniform in that history. -/
private theorem results {B C J : ℝ}
    (ho : OldControl a.α d.K p.γ p.CV p.b)
    (hf : FarControl a.α p.CV p.Cw p.c p.b)
    (hb : Boxes a.α p.c p.C p.b)
    (ht : Time.General.Projection a.α p.γ p.b)
    (hk : Cutoff a.α B C)
    (hc : ComparisonData.Caps a.α p.b)
    (hj : ComparisonField.PlaneBound a.α J)
    (he : ∀ n : ℕ, p.T * ComparisonField.allowance a.α (a.α*p.c/2) p.CV J p.b n ≤ p.γ/8)
    (hrange : ∀ n : ℕ, ComparisonScales.Bounds a.α (a.α*p.c/2)
      p.γ B p.Cw p.C (p.CV^2/3) p.b n)
    (hnum : ∀ n : ℕ, Margins a.α p.γ (a.α*p.c/2) p.Cw C p.b n) :
    Results d := by
  constructor
  · intro n A hr hm hA s
    exact continuous_V₀ hr hm s
  · intro n A hr s ham x t
    exact field_on hr s ham x t ho hb hf
  · intro n A hr _ s ham x u reads W q₀ m bound V₀' V₁' scalar hs₃ hode
    obtain ⟨Z,hG,hv⟩ := hb rfl rfl rfl rfl hr ho s ham x
    have hstrip := hrange n
    have hext := he n
    have hm := hnum n
    rw [← hr.lower] at hstrip hext hm
    let o := reads.plan_output hr (s.member x) hj hext
      (by linarith only [hstrip.large]) scalar hs₃
    let r := trial hr s ham x reads o hs₃ hode hG hk hj hext hstrip hm
    have hplateau (t : p.I) (z : Point) (hz : Kernel.radius z ≤ 2*p.γ) :
        fhat d x.val (s.frame x) t z = 1 :=
      r.final_plateau t z ((Kernel.norm_le_radius _).trans hz)
    have herror (t : p.I) (z : Point) (hz : ‖z‖ ≤ D a.α p.b n) :
        |fhat d x.val (s.frame x) t z - W t (z + shift x.val n t)| ≤
          exp (-ComparisonScales.depth p.b p.Cw n/2) :=
      r.final_error t z hz
    have hself (t : p.I) := (hf rfl rfl rfl rfl rfl hr s ham x hG hv t).1
    have hd := (hk.control (p.params a n).d_pos).2.1
    have hsmall := small hr s ham x o ⟨zero_le_one.trans hk.positive,hd⟩ hstrip le_rfl hc
      (shift_small x.val hm) hself hplateau herror
    have hp : ∀ t ∈ p.I, ∀ z : Point, Kernel.radius z ≤
        2 * (p.γ * (s.frame x).δ (a.width n) t) →
        packet x.val n (d.family.Ψ x.val t z) = 1 := by
      intro t htm z hz
      rw [← mul_assoc] at hz
      exact (plateau_iff d x.val (s.frame x) ⟨t,htm⟩ (2*p.γ)).mp
        (hplateau ⟨t,htm⟩) z hz
    obtain ⟨rad,hs⟩ := s.recovered x
    have hp' := Core.General.Separated.append hr (s.member x) hs (ham x) hp
    exact ⟨ht.recovered rfl rfl rfl hr d x.val (n+1) hp' hsmall,hp⟩

/-- The lower bounds are fixed before choosing a physical scene or
selecting any closed subfamily. -/
theorem eventually_ready {α γ K : ℝ} (ha : 0 < α) (hu : α < 1)
    (hγ : 0 < γ) (_hγ' : γ ≤ 1/16) (hK : 1 ≤ K) :
    ∃ CV₀ : ℝ, 1 ≤ CV₀ ∧ ∀ {CV Cw c C : ℝ},
      CV₀ ≤ CV → 2 ≤ Cw → 0 < c → 1 ≤ C →
      ∀ᶠ b : ℝ in atTop, ∀ p : Core.Plan,
        p.b = b → p.γ = γ → p.CV = CV → p.Cw = Cw → p.c = c → p.C = C →
        Ready α K p := by
  obtain ⟨U,hU,ho⟩ := eventually_old_control ha hu hK hγ
  obtain ⟨V,_,hf⟩ := eventually_far_control ha hu
  obtain ⟨B,X,hk⟩ := cutoff_control ha hu
  obtain ⟨J,hJ⟩ := ComparisonField.plane_bound ha hu GevreyBump.cutoff
  refine ⟨max U V,hU.trans (le_max_left _ _),?_⟩
  intro CV Cw c C hcv hcw hpc hpC
  obtain ⟨hou,hfv⟩ := max_le_iff.mp hcv
  have hv := zero_le_one.trans (hU.trans hou)
  have hc : 0 < α*c/2 := by positivity
  filter_upwards [ho hou,hf hfv hcw hpc,eventually_boxes ha hu hpc hpC,
    Time.General.projection ha hu hγ,ComparisonData.eventually_caps ha,
    ComparisonField.allowance_small hJ hc hγ hv,
    ComparisonScales.uniform ha hu hc hγ (by linarith : 0 ≤ Cw) B C (CV^2/3),
    eventually_margins ha hu hc hγ hcw X] with b hold hfar hbox htime hcap hext hbound hnum
  intro p hb hg hcv' hcw' hpc' hpC' a d hα hK'
  subst α K γ CV Cw c C b
  exact results hold hfar hbox htime hk hcap hJ hext hbound hnum

end Gsqg.Plane.Recovery.Offset

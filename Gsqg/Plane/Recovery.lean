module

public import Gsqg.Plane.Recovery.Admissible
public import Gsqg.Plane.Recovery.Data
public import Gsqg.Plane.Recovery.ComparePlateau
public import Gsqg.Plane.Recovery.FieldContinuous
public import Gsqg.Plane.Recovery.TimeProjection
public import Gsqg.Plane.Recovery.FarFormula
public import Gsqg.Plane.Core.Input.Compare

/-! # Uniform recovery of the true planar matrix and plateau

Fix a single lower threshold on the Gevrey constant, then a single
threshold on the first scale. These thresholds precede the choices
of physical motion, closed family and ordinary generation. The jet
test uses only the current amplitude. The physical comparison uses
the current profile after matching it to the solved strip.
-/

@[expose] public section
noncomputable section

open Set Filter
namespace Gsqg.Plane.Recovery

set_option maxRecDepth 15000
set_option maxHeartbeats 1100000

variable {p : Core.Plan} {a : StripSpace.Parameters} {d : Core.Scene p a}

/-- Assemble the estimates at all stages of one normalized family. -/
private theorem results {B J : ℝ}
    (ho : OldControl a.α d.K p.γ p.CV p.b)
    (hf : FarControl a.α p.CV p.Cw p.c p.b)
    (hb : Boxes a.α p.c p.C p.b)
    (ht : Time.Projection a.α p.γ p.b)
    (hB : 0 < B) (hu : ComparisonData.Uniform a.α GevreyBump.ρ B)
    (hc : ComparisonData.Caps a.α p.b)
    (hj : ComparisonField.PlaneBound a.α J)
    (he : ∀ n : ℕ, p.T * ComparisonField.allowance a.α (a.α*p.c/2) p.CV J p.b n ≤ p.γ/8)
    (hrange : ∀ n : ℕ, ComparisonScales.Bounds a.α (a.α*p.c/2)
      p.γ B p.Cw p.C (p.CV^2/3) p.b n) : Results d := by
  constructor
  · intro n A hr hm hA s
    exact continuous_V₀ hr hm s
  · intro n A hr s ham x t
    exact field_on hr s ham x t ho hb hf
  · intro n A hr _ s ham x u reads W q₀ m bound V₀' V₁' scalar hq
    obtain ⟨Z,hG,hv⟩ := hb rfl rfl rfl rfl hr ho s ham x
    have hstrip := hrange n
    have hext := he n
    rw [← hr.lower] at hstrip hext
    let i := reads.inputs hr (s.member x) (ham x) hq hB.le hstrip hG hj hext scalar
    have hformula := formula hr s ham x reads i
    have hself (t : p.I) := (hf rfl rfl rfl rfl rfl hr s ham x hG hv t).1
    have hsmall := i.small hu hformula hself le_rfl hc
    have hp : ∀ t ∈ p.I, ∀ z : Point, Kernel.radius z ≤
        2 * (p.γ * (s.frame x).δ (a.width n) t) →
        Core.packet a x.val n (d.family.Ψ x.val t z) = 1 :=
      fun t ht z hz => i.plateau_closed hu hformula ⟨t,ht⟩ z hz
    obtain ⟨r,hs⟩ := s.recovered x
    have hp' := hr.widths.append hr.box hr.scale (s.member x) hs (ham x) hp
    exact ⟨ht.recovered rfl rfl rfl hr d x.val (n+1) hp' hsmall,hp⟩

/-- The planar comparison threshold is independent of the first wave,
the physical contraction, and the number of recovered generations. -/
theorem eventually_ready {α γ K : ℝ} (ha : 0 < α) (hu : α < 1)
    (hγ : 0 < γ) (_hγ' : γ ≤ 1/16) (hK : 1 ≤ K) :
    ∃ CV₀ : ℝ, 1 ≤ CV₀ ∧ ∀ {CV Cw c C : ℝ},
      CV₀ ≤ CV → 2 ≤ Cw → 0 < c → 1 ≤ C →
      ∀ᶠ b : ℝ in atTop, ∀ p : Core.Plan,
        p.b = b → p.γ = γ → p.CV = CV → p.Cw = Cw → p.c = c → p.C = C →
        Ready α K p := by
  obtain ⟨U,hU,ho⟩ := eventually_old_control ha hu hK hγ
  obtain ⟨V,_,hf⟩ := eventually_far_control ha hu
  obtain ⟨B,hB,hreg⟩ := ComparisonData.uniform ha hu GevreyBump.cutoff
  obtain ⟨J,hJ⟩ := ComparisonField.plane_bound ha hu GevreyBump.cutoff
  refine ⟨max U V,hU.trans (le_max_left _ _),?_⟩
  intro CV Cw c C hcv hcw hpc hpC
  obtain ⟨hou,hfv⟩ := max_le_iff.mp hcv
  have hv := zero_le_one.trans (hU.trans hou)
  have hc : 0 < α*c/2 := by positivity
  filter_upwards [ho hou, hf hfv hcw hpc, eventually_boxes ha hu hpc hpC,
    Time.projection ha hu hγ, ComparisonData.eventually_caps ha,
    ComparisonField.allowance_small hJ hc hγ hv,
    ComparisonScales.uniform ha hu hc hγ (by linarith : 0 ≤ Cw) B C (CV^2/3)]
    with b hold hfar hbox htime hcap hext hbound
  intro p hb hg hcv' hcw' hpc' hpC' a d hα hk
  subst α K γ CV Cw c C b
  exact results hold hfar hbox htime hB hreg hcap hJ hext hbound

end Gsqg.Plane.Recovery

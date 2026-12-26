module

public import Gsqg.Plane.Recovery.Control
public import Gsqg.Plane.Recovery.SpreadFields
public import Gsqg.Plane.Core.Input.Field
public import Gsqg.Plane.Core.Terminal.Formula

/-! # Admissibility of the actual exterior strip field

The linear subtraction uses the measured derivative. The trace is taken
before the pullback, so the cancellation is preserved by the entire
scaled rotation. Each of the three terms pays a third of the jet bound.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace Gsqg.Plane.Recovery
open MovingFrame StripTrace StripGevrey

set_option maxRecDepth 10000
set_option maxHeartbeats 600000

variable {p : Core.Plan} {a : StripSpace.Parameters} {d : Core.Scene p a}
  {n : ℕ} {A : Set a.enlarge.space}

theorem K_odd (α : ℝ) {f : Field} (he : ∀ y, f (-y) = f y) (z : Point) :
    Local.K α f (-z) = -Local.K α f z := by
  have h := convolution_odd MeasurableSet.univ (fun _ => by simp) he (plane_odd α) z
  simp only [StripTrace.convolution,Measure.restrict_univ] at h
  rw [K_eq,Kernel.convolve_eq,Kernel.convolve_eq,h]

private theorem old_odd (h : Core.Box a) (d : Core.Scene p a) (x : a.enlarge.space)
    (F : Frame p.T (d.M n x)) (t : p.I) (z : Point) :
    old d x F t (-z) = -old d x F t z := by
  have he (y : Point) :
      (Core.prefixField a d.q d.σ x n ∘ d.family.Ψ x t) (-y) =
        (Core.prefixField a d.q d.σ x n ∘ d.family.Ψ x t) y := by
    have hf := d.family.flow x
    have hi := hf.left t t.property (-(d.family.Ψ x t y))
    rw [hf.forward_odd t t.property, hf.right t t.property y] at hi
    simp only [Function.comp_apply, hi, Core.prefixField_sum, h.wave_even d.seed]
  simp only [old,prefixFieldVelocity,map_neg,Pi.add_apply,K_odd _ he,
    (d.family.background x).odd t t.property]
  rw [← neg_add, ← neg_sub', map_neg]

private theorem old_free (h : Core.Box a) (s : d.Stage n A)
    (x : A) (t : p.I) (z : Point) : Free (old d x.val (s.frame x) t) z := by
  obtain ⟨hs,hc⟩ := h.prefix_transported d.seed d.scale x.val n
    (d.family.flow x.val) t.property
  have hk (y : Point) : Free
      (Local.K a.α (Core.prefixField a d.q d.σ x.val n ∘ d.family.Ψ x.val t)) y :=
    ⟨(Core.Terminal.K_smooth h.αpos h.αlt hs hc).differentiable (by simp) y,
      Core.Terminal.K_traceless h.αpos h.αlt hs hc y⟩
  have hv := d.family.background x.val
  have hV (y : Point) : Free (d.family.V x.val t) y :=
    ⟨(Core.Terminal.slice_smooth hv.smooth t.property).differentiable (by simp) y,
      hv.free t t.property y⟩
  let N := SpreadPhysical.snapshot a.enlarge (s.frame x) n t
  let y := N.forward (x.val,t) z
  exact Free.pull N (x.val,t) z (((hk y).add (hV y)).sub
    (Free.linear ((s.member x).trace t t.property)))

/-- The smooth representative is odd and divergence free on the full plane. -/
theorem geometric (hr : p.Ready a) (s : d.Stage n A) (x : A) (t : p.I) (z : Point) :
    V₀ d x.val (s.frame x) t (-z) = -V₀ d x.val (s.frame x) t z ∧
      Free (V₀ d x.val (s.frame x) t) z := by
  obtain ⟨hf,hfc,hfu,hfe⟩ := fhat_regular hr.box d x.val (s.frame x) t
  obtain ⟨hp,hpc,hpu,hpe⟩ := phat_regular hr.box d x.val (s.frame x) t
  obtain ⟨hm,hmc,hmu,hme⟩ := masked_regular p.γ (p.params a n).R hp hpc hpu hpe
  have hd := (p.params a n).d_pos
  constructor
  · simp only [V₀,Pi.add_apply,old_odd hr.box,selfField,outerField,
      Far.odd GevreyBump.even hfe,Far.odd GevreyBump.even hme,neg_add]
  · exact ((old_free hr.box s x t z).add
      (Far.free GevreyBump.cutoff hd _ _ hf.measurable hfc hfu z)).add
      (Far.free GevreyBump.cutoff hd _ _ hm hmc hmu z)

/-- The exterior chart sees precisely the unmodified physical field. -/
theorem field_on (hr : p.Ready a) (s : d.Stage n A) (ham : s.Matched) (x : A) (t : p.I)
    (ho : OldControl a.α d.K p.γ p.CV p.b) (hb : Boxes a.α p.c p.C p.b)
    (hf : FarControl a.α p.CV p.Cw p.c p.b) :
    Core.FieldOn a.α (p.params a n).D p.CV (p.params a n).d (p.params a n).R
      (V₀ d x.val (s.frame x) t) := by
  obtain ⟨Z,hG,hv⟩ := hb rfl rfl rfl rfl hr ho s ham x
  obtain ⟨hu,_,h₁⟩ := ho rfl rfl rfl rfl rfl hr s x t
  obtain ⟨h₂,h₃,hw,hy⟩ := hf rfl rfl rfl rfl rfl hr s ham x hG hv t
  have hs : ∀ z ∈ Compactness.box (p.params a n).R,
      ContDiffAt ℝ ∞ (V₀ d x.val (s.frame x) t) z :=
    fun _ _ => ((hu.add hw).add hy).contDiffAt
  exact Core.FieldOn.of_admissible hs
    ⟨three_terms (p.params a n).R_pos hs h₁ h₂ h₃ (Set.eqOn_refl _ _),
      fun z _ => (geometric hr s x t z).1, fun z _ => (geometric hr s x t z).2.zero⟩

end Gsqg.Plane.Recovery

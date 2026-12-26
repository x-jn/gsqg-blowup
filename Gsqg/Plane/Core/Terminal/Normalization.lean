module

public import Gsqg.Plane.Core.Terminal.Plateau
public import Gsqg.Kernel

/-!
# Dividing a prefix by its own central value

The actual finite sum is positive at the origin, with its maximum
attained there. The additional factor in the physical observation can
therefore be restored continuously after working with a unit plateau.
-/

@[expose] public section
noncomputable section

open Set Function Metric Filter
open scoped ContDiff Topology

namespace Gsqg.Plane.Core

variable {a : StripSpace.Parameters} {R σ C η T : ℝ} {q : Field}
  {f : a.enlarge.space → Field}

theorem Box.prefix_center (h : Box a) (hq : Seed R q) (hσ : 0 < σ)
    (x : a.enlarge.space) (n : ℕ) :
    0 < prefixField a q σ x n 0 := by
  rw [prefixField,scaledSeed,smul_zero,hq.plateau.self_of_nhds,mul_one]
  exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hσ _) (h.block_range x n 0).1

theorem Box.prefix_range (h : Box a) (hq : Seed R q) (hσ : 0 < σ)
    (x : a.enlarge.space) (n : ℕ) (z : Point) :
    prefixField a q σ x n z ∈ Icc (0 : ℝ) (prefixField a q σ x n 0) := by
  have hs := Real.rpow_pos_of_pos hσ (-a.α)
  refine ⟨add_nonneg (mul_nonneg hs.le (hq.range _).1) (h.block_range x n z).1,
    add_le_add ?_ ?_⟩
  · rw [scaledSeed,scaledSeed,smul_zero,hq.plateau.self_of_nhds]
    exact mul_le_mul_of_nonneg_left (hq.range _).2 hs.le
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [h.packet_zero]
    exact mul_le_mul_of_nonneg_left (h.packet_range x i z).2
      (h.data.amplitudes x (i+1)).le

theorem Box.prefix_continuous (h : Box a) (hq : Seed R q) (hσ : 0 < σ) (n : ℕ) :
    Continuous fun p : a.enlarge.space × Point => prefixField a q σ p.1 n p.2 :=
  ((hq.scaled_regular a.α hσ).1.continuous.comp continuous_snd).add (h.block_continuous n)

namespace Terminal

abbrev Slice (a : StripSpace.Parameters) (T : ℝ) := a.enlarge.space × Icc (0 : ℝ) T

/-- The transported finite sum at the given trial and time. -/
def carried (q : Field) (σ : ℝ) (F : Family a.α C η T f) (n : ℕ)
    (p : Slice a T) : Field := prefixField a q σ p.1 n ∘ F.Ψ p.1 p.2

/-- Unit central plateau for integration off the pole. -/
def normalized (u : Field) : Field := (u 0)⁻¹ • u

variable {X : Type*} [TopologicalSpace X] {u : X → Field}

theorem normalized_continuous (hu : Continuous (uncurry u)) (hp : ∀ x, 0 < u x 0) :
    Continuous (uncurry (fun x => normalized (u x))) := by
  have hc : Continuous (fun x => u x 0) :=
    hu.comp (continuous_id.prodMk continuous_const)
  exact (((hc.inv₀ (fun x => (hp x).ne')).comp continuous_fst).mul hu)

theorem normalized_compact {b : Field} (hc : HasCompactSupport b) :
    HasCompactSupport (normalized b) :=
  hc.comp_left (g := fun z => (b 0)⁻¹ * z) (mul_zero _)

theorem normalized_range {b : Field} (hp : 0 < b 0) {z : Point}
    (hz : b z ∈ Icc (0 : ℝ) (b 0)) : normalized b z ∈ Icc (0 : ℝ) 1 := by
  change (b 0)⁻¹ * b z ∈ _
  rw [← div_eq_inv_mul]
  exact ⟨div_nonneg hz.1 hp.le,(div_le_one hp).mpr hz.2⟩

theorem normalized_eq_one {b : Field} (hp : 0 < b 0) {z : Point} (hz : b z = b 0) :
    normalized b z = 1 := by
  change (b 0)⁻¹ * b z = 1
  rw [hz,inv_mul_cancel₀ hp.ne']

/-- The factor is restored before adding the derivative of the background. -/
theorem restore_gradient {α : ℝ} (ha : 0 < α) (hb : α < 1)
    {b : Field} (hs : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) (hp : 0 < b 0) :
    b 0 • fderiv ℝ (Local.K α (normalized b)) 0 = fderiv ℝ (Local.K α b) 0 := by
  have hi : Local.BddInput b := (Local.reg_compact 1 hs hc [] 1).base.input
    (left_mem_Icc.mpr zero_le_one)
  rw [normalized,Local.K_smul ha hb hi, fderiv_const_smul_field,Pi.smul_apply,
    smul_inv_smul₀ hp.ne']

theorem slice_smooth {v : Velocity} (hv : ContDiffOn ℝ ∞ v.uncurry (Local.Slab T))
    {t : ℝ} (ht : t ∈ Icc 0 T) : ContDiff ℝ ∞ (v t) :=
  hv.comp_contDiff (f := fun z => (t,z)) (contDiff_const.prodMk contDiff_id)
    (fun _ => ⟨ht,trivial⟩)

variable (h : Box a) (hq : Seed R q) (hσ : 0 < σ) (F : Family a.α C η T f) (n : ℕ)
include h hq hσ

theorem carried_positive (p : Slice a T) : 0 < carried q σ F n p 0 := by
  rw [carried,comp_apply,inverse_zero (F.flow p.1) p.2.property]
  exact h.prefix_center hq hσ p.1 n

theorem carried_range (p : Slice a T) (z : Point) :
    carried q σ F n p z ∈ Icc (0 : ℝ) (carried q σ F n p 0) := by
  rw [carried,comp_apply,comp_apply,inverse_zero (F.flow p.1) p.2.property]
  exact h.prefix_range hq hσ p.1 n _

theorem carried_continuous : Continuous (uncurry (carried q σ F n)) :=
  (h.prefix_continuous hq hσ n).comp
    (continuous_fst.fst.prodMk (joint F.Ψ F.continuous_Ψ))

theorem carried_regular (p : Slice a T) :
    ContDiff ℝ ∞ (carried q σ F n p) ∧ HasCompactSupport (carried q σ F n p) := by
  obtain ⟨hu,⟨S,hS,hs⟩,_⟩ := h.prefix_regular hq hσ
  have ht := p.2.property
  refine ⟨(hu p.1 n).comp (slice_smooth (F.flow p.1).backward ht),
    HasCompactSupport.of_support_subset_isCompact
      (hS.image (slice_smooth (F.flow p.1).forward ht).continuous) ?_⟩
  exact support_transport ((F.flow p.1).right _ ht) (hs p.1) n

theorem normalized_data :
    let g := fun p => normalized (carried q σ F n p)
    Continuous (uncurry g) ∧ (∀ p, HasCompactSupport (g p)) ∧
      (∀ p z, g p z ∈ Icc (0 : ℝ) 1) ∧
      ∃ r : ℝ, 0 < r ∧ ∀ p z, Kernel.radius z < 2*r → g p z = 1 := by
  have hp := carried_positive h hq hσ F n
  refine ⟨normalized_continuous (carried_continuous h hq hσ F n) hp,
    fun p => normalized_compact (carried_regular h hq hσ F n p).2,
    fun p z => normalized_range (hp p) (carried_range h hq hσ F n p z),?_⟩
  let : CompactSpace a.enlarge.space := isCompact_iff_compactSpace.mp h.data.compact
  obtain ⟨r,hr,hp'⟩ := uniform_plateau F
    (u := fun x => prefixField a q σ x n) (h.prefix_plateau hq σ n)
  refine ⟨r/2,half_pos hr,fun p z hz => normalized_eq_one (hp p) ?_⟩
  exact hp' p z ((Kernel.norm_le_radius z).trans (by linarith))

theorem observe_restore (p : Slice a T) :
    observe a.α (prefixField a q σ p.1 n) (F.Ψ p.1) (F.V p.1) p.2 =
      carried q σ F n p 0 • fderiv ℝ (Local.K a.α (normalized (carried q σ F n p))) 0 +
        fderiv ℝ (F.V p.1 p.2) 0 := by
  obtain ⟨hs,hc⟩ := carried_regular h hq hσ F n p
  have hk := K_smooth h.αpos h.αlt hs hc
  have hv := slice_smooth (F.background p.1).smooth p.2.property
  rw [restore_gradient h.αpos h.αlt hs hc (carried_positive h hq hσ F n p)]
  exact fderiv_add (hk.differentiable (by simp) 0) (hv.differentiable (by simp) 0)

end Terminal

end Gsqg.Plane.Core

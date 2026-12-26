module

public import Gsqg.Plane.Seed.KernelGradient
public import Gsqg.Plane.Recovery.OldPlateau
public import Gsqg.Plane.Recovery.Kernel

/-!
# The exact centre derivative of a plane layer

Absolute convergence on a horizontal layer permits the use of the
increment identity even for a profile periodic in the first coordinate.
The integral of the kernel increment is zero, so the constant plateau
can be subtracted before differentiating.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory

namespace Gsqg.Plane.Seed.SlabKernel

open HeatAnalytic (plane)

variable {α B : ℝ} {q W : Field}

theorem plane_eq (α : ℝ) : plane α = J α 0 :=
  Recovery.plane_potential α (GevreyBump.cutoff.plateau 0 (by norm_num))

theorem velocity_eq (α : ℝ) (f : Field) :
    Local.K α f = Kernel.convolve (J α 0) f := by
  rw [Recovery.K_eq,plane_eq]

/-- The centred estimate applies to signed profiles without any symmetry,
including the difference of a transported and a reference profile. -/
theorem weighted_layer (ha : 0 < α) (hu : α < 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ {B M δ : ℝ} {e : Field},
    0 < B → 0 ≤ M → 0 ≤ δ → Measurable e →
    (∀ z : Point, B ≤ |z.2| → e z = 0) →
    (∀ z, |e z| ≤ M) → (∀ z, |e z| ≤ δ * (1+‖z‖)) → ∀ x : Point,
      ‖Local.K α e x‖ ≤ D * B ^ (1-α) * M ∧
      ‖Local.K α e x - Local.K α e 0‖ ≤ D * B ^ (1-α) * δ * (1+‖x‖) := by
  obtain ⟨C,h⟩ := bounds α
  let D := max (C * mass α) (2 * loss α C * mass α)
  have h₁ : C * mass α ≤ D := le_max_left _ _
  have h₂ : 2 * loss α C * mass α ≤ D := le_max_right _ _
  refine ⟨D,(mul_pos h.pos (mass_pos ha hu)).trans_le h₁,?_⟩
  intro B M δ e hB hM hδ he hs hb hw x
  have hi := h.absolute ha hu hB hM he hs hb (σ := 0) le_rfl
  rw [velocity_eq]
  refine ⟨(hi x).2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₁ (by positivity)) hM),?_⟩
  rw [Kernel.convolve_eq,Kernel.convolve_eq,← integral_sub (hi x).1 (hi 0).1]
  simp only [← smul_sub,zero_sub]
  exact (h.increment ha hu hB hδ he hs hw x).2.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₂ (by positivity)) hδ) (by positivity))

theorem layer_increment (ha : 0 < α) (hu : α < 1) (hB : 0 < B)
    (hq : Continuous q) (hb : ∀ z, q z ∈ Icc (0:ℝ) 1)
    (hs : ∀ z : Point, B ≤ |z.2| → q z = 0) (x : Point) :
    Integrable (fun z => (q z-1) • (plane α (x-z) - plane α (0-z))) ∧
    Local.K α q x - Local.K α q 0 =
      ∫ z, (q z-1) • (plane α (x-z) - plane α (0-z)) := by
  obtain ⟨C,h⟩ := bounds α
  have hi (y : Point) : Integrable (fun z => q z • plane α (y-z)) := by
    rw [plane_eq]
    exact (h.absolute ha hu hB zero_le_one hq.measurable hs
      (fun z => (abs_of_nonneg (hb z).1).trans_le (hb z).2) le_rfl y).1
  obtain ⟨hj,he⟩ := Recovery.plane_increment ha hu x
  simp_rw [sub_smul,one_smul,smul_sub]
  have hdiff : Integrable (fun z => q z • plane α (x-z) - q z • plane α (0-z)) :=
    (hi x).sub (hi 0)
  refine ⟨hdiff.sub hj,?_⟩
  rw [Recovery.K_eq,Kernel.convolve_eq,Kernel.convolve_eq,
    integral_sub hdiff hj,he,sub_zero]
  exact (integral_sub (hi x) (hi 0)).symm

theorem profile_derivative (ha : 0 < α) (hu : α < 1) (hB : 0 < B)
    (hq : Continuous q) (hb : ∀ z, q z ∈ Icc (0:ℝ) 1)
    (hs : ∀ z : Point, B ≤ |z.2| → q z = 0)
    {r : ℝ} (hr : 0 < r) (hp : ∀ z : Point, Kernel.radius z < 2*r → q z = 1) :
    HasFDerivAt (Local.K α q) (∫ z, moment α 0 q z) 0 := by
  have hi := layer_increment ha hu hB hq hb hs
  have hd := Recovery.Old.field_derivative ha hu hr hq hb hp
    (fun x => (hi x).1) (fun x => (hi x).2)
    (Recovery.Old.zone_mem (x := 0) hr (by simpa using hr.le))
  rw [plane_eq] at hd
  simpa only [moment,zero_sub] using hd

/-- The full velocity gradients are close without imposing parity on
the transported layer or the comparison profile. -/
theorem gradient_layer (ha : 0 < α) (hu : α < 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ {B δ : ℝ} {q W : Field}, 0 < B → 0 ≤ δ →
    Continuous q → Continuous W →
    (∀ z, q z ∈ Icc (0:ℝ) 1) → (∀ z, W z ∈ Icc (0:ℝ) 1) →
    (∀ z : Point, B ≤ |z.2| → q z = 0) → (∀ z : Point, B ≤ |z.2| → W z = 0) →
    (∀ z : Point, ‖z‖ ≤ 1/8 → q z = 1) → (∀ z : Point, ‖z‖ ≤ 1/8 → W z = 1) →
    Close δ q W →
    ‖fderiv ℝ (Local.K α q) 0 - fderiv ℝ (Local.K α W) 0‖ ≤ D * B ^ (1-α) * δ := by
  obtain ⟨C,h⟩ := bounds α
  refine ⟨9*C*mass α,mul_pos (mul_pos (by norm_num) h.pos) (mass_pos ha hu),?_⟩
  intro B δ q W hB hδ hq hW hqv hWv hqs hWs hp hw he
  have hr : (0:ℝ) < 1/16 := by norm_num
  have hg (z : Point) (hz : Kernel.radius z < 2*(1/16:ℝ)) : ‖z‖ ≤ 1/8 :=
    (Kernel.norm_le_radius z).trans (by linarith)
  rw [(profile_derivative ha hu hB hq hqv hqs hr (fun z hz => hp z (hg z hz))).fderiv,
      (profile_derivative ha hu hB hW hWv hWs hr (fun z hz => hw z (hg z hz))).fderiv]
  exact h.defect_difference ha hu hB hδ hqs hWs
    (h.integrable_defect ha hq.measurable hqv hp le_rfl)
    (h.integrable_defect ha hW.measurable hWv hw le_rfl) he hp hw

theorem has_derivative (ha : 0 < α) (hu : α < 1) (hB : 1 ≤ B)
    (hq : Layer B q) (hp : ∀ z : Point, ‖z‖ ≤ 1/8 → q z = 1) :
    HasFDerivAt (Local.K α q) (∫ z, moment α 0 q z) 0 :=
  profile_derivative ha hu (zero_lt_one.trans_le hB) hq.continuous hq.range hq.support
    (by norm_num : (0:ℝ) < 1/16) (fun z hz =>
      hp z ((Kernel.norm_le_radius z).trans (by linarith)))

theorem derivative (ha : 0 < α) (hu : α < 1) (hW : Layer 2 W)
    (hp : ∀ z : Point, |z.2| ≤ 17/20 → W z = 1) :
    fderiv ℝ (Local.K α W) 0 = ∫ z, moment α 0 W z :=
  (has_derivative ha hu (by norm_num) hW (small_plateau hp)).fderiv

end Gsqg.Plane.Seed.SlabKernel

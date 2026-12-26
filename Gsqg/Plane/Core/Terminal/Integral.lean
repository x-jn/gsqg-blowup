module

public import Gsqg.Plane.Core.Terminal.Formula
public import Gsqg.Plane.Recovery.OldStrip

/-!
# Agreement with the centered integral observation

On a recovered prefix, the centered scalar vanishes on the disk of
the last recovered plateau. The kernel gradient then gives an absolutely
convergent integral, independent of how one cuts it off inside that
disk. This identifies the differential used in the recursion with the
integral in the physical comparison.
-/

@[expose] public section
noncomputable section

open Set Function MeasureTheory
open scoped ContDiff

namespace Gsqg.Plane.Core

namespace Terminal

open Recovery.Old

/-- The central value need not be one. -/
theorem K_centered {α r : ℝ} (ha : 0 < α) (hb : α < 1) (hr : 0 < r)
    {f : Field} (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (h₀ : 0 < f 0)
    (hv : ∀ z, f z ∈ Icc (0 : ℝ) (f 0)) (hp : ∀ z, Kernel.radius z < 2*r → f z = f 0) :
    let g := fun z => (f z - f 0) • fderiv ℝ (HeatAnalytic.plane α) (0-z)
    Integrable g ∧ fderiv ℝ (Local.K α f) 0 = ∫ z, g z := by
  let u := normalized f
  have hu : Continuous u := hs.continuous.const_smul _
  have huc : HasCompactSupport u := normalized_compact hc
  have huv (z : Point) : u z ∈ Icc (0 : ℝ) 1 := normalized_range h₀ (hv z)
  have hup (z : Point) (hz : Kernel.radius z < 2*r) : u z = 1 :=
    normalized_eq_one h₀ (hp z hz)
  let v := fun z => (u z - 1) • fderiv ℝ (HeatAnalytic.plane α) (0-z)
  have hi : Integrable v := by
    obtain ⟨C,_,hC⟩ := majorant ha hb
    have hz : (0 : Point) ∈ zone r := zone_mem hr (by simpa using hr.le)
    refine (tail_integrable ha hr C 0).mono'
      ((hu.sub continuous_const).aestronglyMeasurable.smul
        ((measurable_fderiv ℝ (HeatAnalytic.plane α)).comp
          (measurable_const.sub measurable_id)).aestronglyMeasurable) ?_
    refine ae_of_all _ fun z => ?_
    rw [norm_smul,← norm_iteratedFDeriv_one]
    exact hC hr huv hup 0 0 hz z
  have he : (fun z => (f z - f 0) • fderiv ℝ (HeatAnalytic.plane α) (0-z)) =
      fun z => f 0 • v z := by
    funext z
    have h : f 0 * u z = f z := mul_inv_cancel_left₀ h₀.ne' _
    rw [show v z = (u z - 1) • fderiv ℝ (HeatAnalytic.plane α) (0-z) from rfl,
      smul_smul,mul_sub,h,mul_one]
  dsimp only
  rw [he]
  refine ⟨hi.smul (f 0),?_⟩
  rw [integral_smul,← restore_gradient ha hb hs hc h₀,
    K_derivative ha hb hr hu huc huv hup]

end Terminal

variable {a : StripSpace.Parameters} {q : Field} {R σ γ b C η t : ℝ}
  {x : a.enlarge.space} {n : ℕ} {r : ℕ → ℝ → ℝ} {v Φ Ψ V : Velocity}

/-- The actual finite sum is constant on the last recovered disk. -/
theorem Plateaux.constant (P : Plateaux a q σ γ b x Ψ n r)
    (ht : t ∈ Icc 0 (b^40)) {z : Point} (hz : Kernel.radius z ≤ 2 * r n t) :
    prefixField a q σ x n (Ψ t z) = prefixField a q σ x n (Ψ t 0) := by
  rw [prefixField_sum,prefixField_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h₁ := hz.trans (mul_le_mul_of_nonneg_left (P.ordered i hi' t ht) (by norm_num))
  have h₂ : Kernel.radius 0 ≤ 2 * r i t := by
    simpa [Kernel.radius] using mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (P.pos i hi' t ht).le
  rw [P.plateau i hi' _ ht _ h₁,P.plateau i hi' _ ht _ h₂]

/-- Every cutoff equal to one outside the recovered disk gives the same
observation. The integrability assertion holds for that very cutoff. -/
theorem Box.observe_cutoff (h : Box a) (hq : Seed R q) (hσ : 0 < σ)
    (hf : Flow (b^40) v Φ Ψ) (hV : Background C η (b^40) V)
    (P : Plateaux a q σ γ b x Ψ n r) (ht : t ∈ Icc 0 (b^40))
    (χ : Field) (hχ : ∀ z, 2 * r n t ≤ Kernel.radius z → χ z = 1) :
    let u := prefixField a q σ x n ∘ Ψ t
    let g := fun z => (χ z * (u z - u 0)) • fderiv ℝ (HeatAnalytic.plane a.α) (0-z)
    Integrable g ∧
      observe a.α (prefixField a q σ x n) Ψ V t = fderiv ℝ (V t) 0 + ∫ z, g z := by
  let u := prefixField a q σ x n ∘ Ψ t
  have h₀ : 0 < u 0 := by
    rw [show u 0 = prefixField a q σ x n (Ψ t 0) from rfl,Terminal.inverse_zero hf ht]
    exact h.prefix_center hq hσ x n
  have hu (z : Point) : u z ∈ Icc (0 : ℝ) (u 0) := by
    rw [show u 0 = prefixField a q σ x n (Ψ t 0) from rfl,Terminal.inverse_zero hf ht]
    exact h.prefix_range hq hσ x n _
  obtain ⟨hs,hc⟩ := h.prefix_transported hq hσ x n hf ht
  obtain ⟨hi,he⟩ := Terminal.K_centered h.αpos h.αlt (P.pos n le_rfl t ht) hs hc h₀ hu
    (fun z hz => P.constant ht hz.le)
  have ha (z : Point) : χ z * (u z - u 0) = u z - u 0 := by
    rcases le_total (Kernel.radius z) (2 * r n t) with hz|hz
    · rw [show u z = u 0 from P.constant ht hz,sub_self,mul_zero]
    · rw [hχ z hz,one_mul]
  have ha' (z : Point) :
      χ z * ((prefixField a q σ x n ∘ Ψ t) z - (prefixField a q σ x n ∘ Ψ t) 0) =
        (prefixField a q σ x n ∘ Ψ t) z - (prefixField a q σ x n ∘ Ψ t) 0 := ha z
  dsimp only
  simp only [ha']
  refine ⟨hi,?_⟩
  rw [h.observe_add hq hσ x n hf hV ht]
  exact congrArg (fderiv ℝ (V t) 0 + ·) he

end Gsqg.Plane.Core

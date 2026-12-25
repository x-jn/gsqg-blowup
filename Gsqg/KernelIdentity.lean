module

public import Gsqg.KernelFubini

@[expose] public section

/-!
# Both physical kernels of (3.19)–(3.20)

The operator is first constructed in the displacement variables. The result
below identifies each original mode and its inverse with the integrals
using the actual product cutoff or the uncut homogeneous kernel.
-/

noncomputable section

open MeasureTheory Set Function
open Gsqg.Multilinear Gsqg.CauchyKernel Gsqg.ModeContinuity Gsqg.KernelFubini
open Gsqg.VerticalJet (Jet component)

namespace Gsqg.KernelIdentity

variable {ι : Type*} [Fintype ι] {μ : Measure ℝ} {l : ℝ}
    {q : ℝ → ℂ} {χ : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    {E : Set ℝ} {α c : ℝ}
variable [CompactSpace E] [Nonempty E] [SigmaFinite μ] [DecidableEq ι]
    {m : ι → ℕ} {Jp Jm : Set ℝ} {s : Finset ι}

/-- The conclusion common to both the finite cutoff and the uncut
kernel. The raw product integral, the mode in the original coordinates,
the C⁰-valued outer integral, and the physical double integral are all
absolutely convergent. -/
def Identity (μ : Measure ℝ) (E : Set ℝ) [CompactSpace E]
    (α c : ℝ) (χ : ℝ → ℝ) (G : ℝ → ℝ → ℝ) (q : ℝ → ℂ) (l x : ℝ)
    (a : ι → ℝ → ℝ → ℂ) : Prop :=
  let L := coefficient (Fintype.card ι-1) α c χ q
  (∀ y ∈ E, Integrable (raw L l x a y) (Multilinear.joint ι μ)) ∧
  ∃ M : (ι → ℝ) → C(E,ℂ),
    StronglyMeasurable M ∧ Integrable M (frequencies ι μ) ∧
    (∀ k (y : E),
      let H := original (Fintype.card ι-1) G q l y (fun i => a i (k i)) k
      Integrable (uncurry H) (volume.prod (volume.restrict E)) ∧
      M k y = ∫ r : ℝ, ∫ t in E, H r t) ∧
    let f := fun k => phase ((∑ i, k i)*x) • M k
    Integrable f (frequencies ι μ) ∧ ∀ y : E,
      Integrable (uncurry (physical μ G q l x y a)) (volume.prod (volume.restrict E)) ∧
      (∫ k, f k ∂frequencies ι μ) y = ∫ r : ℝ, ∫ t in E, physical μ G q l x y a r t

variable (A : ∀ i, ℝ → Jet E (m i)) (d : ι → ℕ)

/-- Combine the joint continuity theorem for single modes with the
C⁰-valued inversion theorem and return to the variables of the article. -/
theorem identity_of_derivative (x : ℝ) (geom : Geometry E Jp Jm)
    (hn : s.card + 2 = Fintype.card ι) (hd : ∀ i ∈ s, d i < m i) (hl : 0 ≤ l)
    (hA : ∀ i, StronglyMeasurable (A i))
    (hf : ∀ i ∉ s, Integrable (fun k => ‖component E (m i) (d i) (A i k)‖) μ)
    (hw : ∀ i ∈ s, Integrable (fun k => (1+l*|k|) *
      (‖component E (m i) (d i) (A i k)‖ + ‖component E (m i) (d i+1) (A i k)‖)) μ)
    (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    (hχ : Measurable χ) (hχb : ∀ r, |χ r| ≤ 1)
    (hq : Continuous q) (hs : ∀ t ∉ E, q t = 0)
    (hG : ∀ r v, |v| ≤ 3 → iteratedDeriv (Fintype.card ι-1) (G r) v =
      χ r * iteratedDeriv (Fintype.card ι-1) (potential α c r) v) :
    Identity μ E α c χ G q l x (scalar A d) := by
  let qE : C(E,ℂ) := ⟨fun y => q y, hq.comp continuous_subtypeVal⟩
  have hqb (t : ℝ) : ‖q t‖ ≤ ‖qE‖ := by
    by_cases h : t ∈ E
    · exact qE.norm_coe_le_norm ⟨t,h⟩
    · rw [hs _ h, norm_zero]; exact norm_nonneg _
  have hEc : IsCompact E := isCompact_iff_compactSpace.mpr inferInstance
  have ha := inputs A d geom hn hd hl hA hf hw
  obtain ⟨M,hM⟩ := mode_bounds geom.union geom.plus geom.minus geom.separation hn
    h₀ h₁ hc hχ hχb hq hqb hs
  let N := fun k => M (params A d geom hd hl k)
  have hN : StronglyMeasurable N :=
    mode_stronglyMeasurable A d geom hd hA (fun _ => hl) measurable_const
      (k := id) (fun i => measurable_pi_apply i) M
  obtain ⟨hraw,f,hf',hi,hout⟩ :=
    term_inversion A d x geom hn hd hl hA hf hw h₀ h₁ hc hχ hχb hq hs
  have he : (fun k => phase ((∑ i, k i)*x) • N k) = f := by
    funext k
    ext y
    rw [hf']
    change phase _ * M _ y = _
    rw [hM.value]
    rfl
  have hN' : Integrable N (frequencies ι μ) := by
    refine hi.norm.mono' hN.aestronglyMeasurable (Filter.Eventually.of_forall fun k => ?_)
    rw [← he, norm_smul, norm_phase, one_mul]
  refine ⟨hraw,N,hN,hN',?_,?_⟩
  · intro k y
    have h := original_coordinates hEc.measurableSet hs (geom.diameter y y.2) hG
      (hM.absolute (params A d geom hd hl k) y)
    exact ⟨h.1,(hM.value _ _).trans h.2⟩
  · dsimp only
    rw [he]
    refine ⟨hi,fun y => ?_⟩
    have hL := coefficient_bound_card h₀ h₁ hc hχ hχb hq hqb hs (ha y y.2)
    have h := physical_identification hEc.measurableSet (by omega) hs
      (geom.diameter y y.2) hG (inversion x h₀ h₁ (ha y y.2) hL).2.1
    exact ⟨h.1,(hout y).trans h.2⟩

/-- The two actual kernels in (3.19)–(3.20). Choose d=0 as the derivative
multi-index for the original form. For each Leibniz term the paid set
and the derivative multi-index may be changed. -/
theorem both_kernels (x : ℝ) (geom : Geometry E Jp Jm)
    (hn : s.card + 2 = Fintype.card ι) (hd : ∀ i ∈ s, d i < m i) (hl : 0 ≤ l)
    (hA : ∀ i, StronglyMeasurable (A i))
    (hf : ∀ i ∉ s, Integrable (fun k => ‖component E (m i) (d i) (A i k)‖) μ)
    (hw : ∀ i ∈ s, Integrable (fun k => (1+l*|k|) *
      (‖component E (m i) (d i) (A i k)‖ + ‖component E (m i) (d i+1) (A i k)‖)) μ)
    (h₀ : 0 < α) (h₁ : α < 1) (hc : 0 ≤ c)
    {D : ℝ} {ρ : ℝ → ℝ} (hD : 8 ≤ D) (hr : Measurable ρ)
    (hrb : ∀ t, ρ t ∈ Icc (0:ℝ) 1) (hrc : ∀ t, |t| ≤ 1/2 → ρ t = 1)
    (hq : Continuous q) (hs : ∀ t ∉ E, q t = 0) :
    Identity μ E α c (fun r => ρ (r/D)) (cutoff ρ D α c) q l x (scalar A d) ∧
    Identity μ E α c (fun _ => 1) (potential α c) q l x (scalar A d) := by
  obtain ⟨hχ,hχb,_⟩ := Schur.cutoff_bounds hD hr hrb hrc
  exact ⟨identity_of_derivative A d x geom hn hd hl hA hf hw h₀ h₁ hc hχ hχb hq hs
      (fun r _ hv => cutoff_deriv_eq _ α c r hrc hD (by linarith)),
    identity_of_derivative A d x geom hn hd hl hA hf hw h₀ h₁ hc measurable_const (by simp) hq hs
      (fun _ _ _ => (one_mul _).symm)⟩

end Gsqg.KernelIdentity

module

public import Gsqg.Plane.Statement

/-!
# Weighted Fourier representatives and approximation

The real Schwartz space maps continuously and injectively into the
specified L² model of H^s for every real s. The approximation arguments
keep the constraint on the perturbation of a Schwartz approximant.
The target in the completion need have no pointwise Fourier values.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped FourierTransform RealInnerProductSpace ENNReal
namespace Gsqg.Plane

theorem weight_pos (s : ℝ) (x : E) : 0 < weight s x := by
  unfold weight
  positivity

theorem weight_temperate (s : ℝ) : Function.HasTemperateGrowth (weight s) := by
  have h := (Function.hasTemperateGrowth_one_add_norm_sq_rpow E (s / 2)).comp
    (((2 * Real.pi) • ContinuousLinearMap.id ℝ E).hasTemperateGrowth)
  change Function.HasTemperateGrowth (fun x : E => (1 + ‖(2 * Real.pi) • x‖ ^ 2) ^ (s / 2)) at h
  simp only [norm_smul, Real.norm_of_nonneg (show 0 ≤ 2 * Real.pi by positivity)] at h
  exact h

def weightedTransform (s : ℝ) : Data →L[ℝ] SchwartzMap E ℂ :=
  SchwartzMap.smulLeftCLM ℂ (weight s) ∘L
    FourierTransform.fourierCLM ℝ (SchwartzMap E ℂ) ∘L
      SchwartzMap.postcompCLM Complex.ofRealCLM

theorem weightedTransform_apply (s : ℝ) (f : Data) (x : E) :
    weightedTransform s f x = weighted s f x :=
  SchwartzMap.smulLeftCLM_apply_apply (weight_temperate s) _ x

def hsMap (s : ℝ) : Data →L[ℝ] Spectrum :=
  SchwartzMap.toLpCLM ℝ ℂ 2 volume ∘L weightedTransform s

variable {s ε τ α K : ℝ} {F G : Spectrum} {f b : Data} {p : Bool}

theorem hsMap_represents (s : ℝ) (f : Data) : Represents s f (hsMap s f) := by
  refine (SchwartzMap.coeFn_toLp (weightedTransform s f) (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    volume).trans ?_
  exact Filter.Eventually.of_forall (weightedTransform_apply s f)

theorem represents_iff : Represents s f F ↔ F = hsMap s f := by
  constructor
  · intro h
    exact Lp.ext (h.trans (hsMap_represents s f).symm)
  · rintro rfl
    exact hsMap_represents s f

theorem hsMap_injective (s : ℝ) : Function.Injective (hsMap s) := by
  intro f g h
  have hae : (weightedTransform s f : E → ℂ) =ᵐ[volume] (weightedTransform s g : E → ℂ) := by
    exact (SchwartzMap.coeFn_toLp (weightedTransform s f) (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      volume).symm.trans ((show (hsMap s f : E → ℂ) =ᵐ[volume] (hsMap s g : E → ℂ)
      from Filter.EventuallyEq.of_eq (by rw [h])).trans
      (SchwartzMap.coeFn_toLp (weightedTransform s g) (by norm_num : (2 : ℝ≥0∞) ≠ 0) volume))
  have heq := (Continuous.ae_eq_iff_eq volume (weightedTransform s f).continuous
    (weightedTransform s g).continuous).mp hae
  have ht : 𝓕 (complexify f) = 𝓕 (complexify g) := by
    apply SchwartzMap.ext
    intro x
    apply smul_right_injective ℂ (weight_pos s x).ne'
    have hx := congrFun heq x
    rw [weightedTransform_apply, weightedTransform_apply] at hx
    exact hx
  have hc : complexify f = complexify g := by
    simpa only [FourierTransform.fourierInv_fourier_eq] using
      congrArg (fun a : SchwartzMap E ℂ => 𝓕⁻ a) ht
  exact SchwartzMap.ext fun x => Complex.ofReal_injective (congrArg (fun a : SchwartzMap E ℂ => a x) hc)

theorem small_iff : Small s ε f ↔ ‖hsMap s f‖ < ε := by
  simp [Small, represents_iff]

theorem hsMap_mem (s : ℝ) (h : Parity p f) : hsMap s f ∈ Hs p s :=
  subset_closure ⟨f,h,hsMap_represents s f⟩

theorem Parity.add (hf : Parity p f) (hb : Parity p b) : Parity p (f + b) := by
  intro h x
  change f (-x) + b (-x) = f x + b x
  rw [hf h x, hb h x]

theorem fourier_add (f b : Data) (ξ : E) :
    fourier (f + b) ξ = fourier f ξ + fourier b ξ := by
  unfold fourier complexify
  rw [map_add, FourierTransform.fourier_add]
  rfl

theorem Gap.preserves (h : Gap K b) (f : Data) :
    EqOn (fourier (f + b)) (fourier f) (Metric.closedBall 0 K) := by
  intro ξ hξ
  rw [fourier_add, h ξ (by simpa using hξ), add_zero]

/-- The low frequencies are those of the approximant g. The element F may
belong to a negative Sobolev space and occurs only in the distance bound. -/
theorem approximate_with (hF : F ∈ Hs p s) (hε : 0 < ε) (P : Data → Prop)
    (insert : ∀ g : Data, Parity p g → ∀ δ : ℝ, 0 < δ →
      ∃ d : Data, Parity p d ∧ P d ∧ Small s δ d ∧ Short α τ (g + d)) :
    ∃ g d : Data, Parity p g ∧ Parity p d ∧ P d ∧
      Small s (ε/2) d ∧ Short α τ (g + d) ∧ dist (hsMap s (g+d)) F < ε := by
  obtain ⟨G, ⟨g,hg,hG⟩, hdist⟩ := Metric.mem_closure_iff.mp hF (ε/2) (half_pos hε)
  obtain ⟨d, hd, hP, hsm, hs⟩ := insert g hg (ε/2) (half_pos hε)
  refine ⟨g,d,hg,hd,hP,hsm,hs,?_⟩
  rw [represents_iff] at hG
  subst G
  rw [map_add]
  refine (dist_triangle _ (hsMap s g) _).trans_lt ?_
  rw [add_comm (hsMap s g) (hsMap s d), dist_add_self_left, dist_comm]
  exact (add_lt_add (small_iff.mp hsm) hdist).trans_eq (add_halves ε)

theorem density_of_insertion (p : Bool) (h : BStatement p ∨ CStatement p) :
    DensityStatement p := by
  intro a ha hu s hs τ hτ F hF ε hε
  have ins : ∀ g : Data, Parity p g → ∀ δ : ℝ, 0 < δ →
      ∃ d : Data, Parity p d ∧ True ∧ Small s δ d ∧ Short a τ (g + d) := by
    intro g hg δ hδ
    rcases h with h|h
    · obtain ⟨d, hd, _, _, hm, ht⟩ := h a ha hu g hg s hs δ τ hδ hτ 0
      exact ⟨d,hd,trivial,hm,ht⟩
    · obtain ⟨d, hd, _, hm, ht⟩ := h a ha hu g hg s hs δ τ hδ hτ 1 one_pos
      exact ⟨d,hd,trivial,hm,ht⟩
  obtain ⟨g,d,hg,hd,_,_,ht,hdist⟩ := approximate_with hF hε (fun _ => True) ins
  exact ⟨g+d,hg.add hd,ht,_,hsMap_represents _ _,hdist⟩

theorem density_of_frequency (p : Bool) (h : CStatement p) : DensityStatement p :=
  density_of_insertion p (.inr h)

theorem density_of_moments (p : Bool) (h : BStatement p) : DensityStatement p :=
  density_of_insertion p (.inl h)

end Gsqg.Plane

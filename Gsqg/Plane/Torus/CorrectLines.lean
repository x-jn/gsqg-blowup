module

public import Gsqg.Plane.Kernel
public import Gsqg.Plane.Moments

/-!
# Exterior correction for finitely many lines through the origin

A translation orthogonal to a frequency vector has phase one on the
entire line spanned by that vector. A symmetric first difference therefore
kills this whole line. Successive differences retain all the zeros created
at earlier steps. Displacements are chosen outside the support reached so
far. Averaging operators whose added parts have disjoint supports makes
the correction small in every derivative simultaneously.

The resulting operator works at every concentration scale. In particular
the zero frequency is allowed, and the input need not be even.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped FourierTransform RealInnerProductSpace Classical

namespace Gsqg.Plane.Torus

open MomentCorrection

namespace Correct

def Vanishes (F : Finset E) (f : Data) : Prop :=
  ∀ k ∈ F, ∀ δ : ℝ, Plane.fourier f (δ • k) = 0

theorem far_perpendicular (w : E) (R : ℝ) : ∃ a : E, R < ‖a‖ ∧ ⟪a,w⟫ = 0 := by
  have hex : ∃ b : E, 0 < ‖b‖ ∧ ⟪b,w⟫ = 0 := by
    by_cases h : w = 0
    · refine ⟨!₂[1,0], norm_pos_iff.mpr ?_, by simp [h]⟩
      intro he
      have hz := congrArg (fun x : E => x 0) he
      simp at hz
    · refine ⟨rot w, by rw [norm_rot]; exact norm_pos_iff.mpr h, ?_⟩
      simp [PiLp.inner_apply, Fin.sum_univ_two, rot]
      ring
  obtain ⟨b,hb,hw⟩ := hex
  let t := max R 0 + 1
  have ht : 0 < t := by unfold t; positivity
  refine ⟨(t / ‖b‖) • b, ?_, by rw [real_inner_smul_left, hw, mul_zero]⟩
  rw [norm_smul, Real.norm_of_nonneg (div_pos ht hb).le, div_mul_cancel₀ t hb.ne']
  exact (le_max_left R 0).trans_lt (lt_add_one _)

theorem shift_fixed {a ζ : E} (ha : ⟪a,ζ⟫ = 0) (f : Data) :
    (𝓕 (complexify (shift a f))) ζ = (𝓕 (complexify f)) ζ := by
  let F : E → ℂ := complexify f
  have he : (complexify (shift a f) : E → ℂ) = F ∘ (fun x => x + -a) := by
    funext x
    change ((f (x - a) : ℝ) : ℂ) = ((f (x + -a) : ℝ) : ℂ)
    rw [sub_eq_add_neg]
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, he]
  change VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ E)
    (F ∘ (fun x => x + -a)) ζ = VectorFourier.fourierIntegral Real.fourierChar
      volume (innerₗ E) F ζ
  rw [VectorFourier.fourierIntegral_comp_add_right]
  simp [ha]

theorem kills {a ζ : E} (ha : ⟪a,ζ⟫ = 0) (f : Data) :
    (𝓕 (complexify (difference a 1 f))) ζ = 0 := by
  have he : complexify (f - shift a f) = complexify f - complexify (shift a f) :=
    map_sub (SchwartzMap.postcompCLM Complex.ofRealCLM) _ _
  change (𝓕 (complexify (f - shift a f))) ζ = 0
  rw [he, FourierTransform.fourier_sub, sub_apply, shift_fixed ha, sub_self]

theorem blend_zero {f g : Data} {ζ : E}
    (hf : (𝓕 (complexify f)) ζ = 0) (hg : (𝓕 (complexify g)) ζ = 0) :
    (𝓕 (complexify (average f g))) ζ = 0 := by
  have h := average_fourier f g ζ
  simpa [hf, hg] using h

theorem step_vanishes {a : E} {k : E} {F : Finset E} {f : Data}
    (ha : ⟪a,k⟫ = 0) (hf : Vanishes F f) :
    Vanishes (insert k F) (symmetricDifference a 0 f) := by
  intro p hp δ
  rcases Finset.mem_insert.mp hp with hp | hp
  · subst p
    let ζ := (2 * Real.pi)⁻¹ • δ • k
    have hz : ⟪a,ζ⟫ = 0 := by simp [ζ, real_inner_smul_right, ha]
    have hn : ⟪-a,ζ⟫ = 0 := by rw [inner_neg_left, hz, neg_zero]
    exact blend_zero (kills hz f) (kills hn f)
  · have h := symmetricDifference_fourier a 0 f ((2 * Real.pi)⁻¹ • δ • p)
    have he := hf p hp δ
    unfold Plane.fourier at he ⊢
    rw [he, norm_zero, mul_zero, norm_le_zero_iff] at h
    exact h

/-- First build the terminating product. The radius of the support is
fixed before the eventual choice of input. -/
theorem product (F : Finset E) (r R : ℝ) (hr : r ≤ R) :
    ∃ S : ℝ, R < S ∧ ∃ A : Operator,
      (∀ f, Vanishes F (A f)) ∧ (∀ f, Central f → Central (A f)) ∧
      (∀ f ζ, ‖(𝓕 (complexify (A f))) ζ‖ ≤ 2 ^ F.card * ‖(𝓕 (complexify f)) ζ‖) ∧
      ∀ f, Confined r f → Confined S (A f) ∧
        (∀ x : E, ‖x‖ ≤ R → A f x = f x) ∧
        ∀ k C, jetBound f k C → jetBound (A f) k (2 ^ F.card * C) := by
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨R + 1, lt_add_one _, ContinuousLinearMap.id ℝ Data,
      fun _ _ h => (Finset.notMem_empty _ h).elim, fun _ h => h, by simp, ?_⟩
    intro f hf
    refine ⟨hf.mono (hr.trans (lt_add_one _).le), fun _ _ => rfl, ?_⟩
    intro k C h
    simpa using h
  | @insert k F hk ih =>
    obtain ⟨S,hS,A,hz,hc,hfA,ha⟩ := ih
    obtain ⟨a,hlen,horth⟩ := far_perpendicular k (S + R)
    let T := S + ‖a‖
    refine ⟨T, hS.trans_le (le_add_of_nonneg_right (norm_nonneg _)),
      (symmetricDifference a 0).comp A, fun f => step_vanishes horth (hz f),
      fun f h => symmetricDifference_even (hc f h) a 0, ?_, ?_⟩
    · intro f ζ
      rw [Finset.card_insert_of_notMem hk, pow_succ', mul_assoc]
      refine (symmetricDifference_fourier a 0 (A f) ζ).trans ?_
      simpa using mul_le_mul_of_nonneg_left (hfA f ζ) zero_le_two
    intro f hf
    obtain ⟨hs,he,hj⟩ := ha f hf
    change Confined T (symmetricDifference a 0 (A f)) ∧ _
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rw [symmetricDifference, blend_apply, average_apply, difference_confined hs a (0 + 1) x
        (by simpa [T] using hx), difference_confined hs (-a) (0 + 1) x (by simpa [T] using hx),
        add_zero, mul_zero]
    · intro x hx
      have hlen' : S + ‖x‖ < ‖a‖ := by linarith
      change symmetricDifference a 0 (A f) x = f x
      rw [symmetricDifference, blend_apply, average_apply, difference_core hs a _ x hlen',
        difference_core hs (-a) _ x (by rwa [norm_neg]), he x hx]
      ring
    · intro i C h
      rw [Finset.card_insert_of_notMem hk, pow_succ', mul_assoc]
      have h' := hj i C h
      have hb := average_jet_bound (difference_jet h' a 1) (difference_jet h' (-a) 1)
      rw [pow_one] at hb
      exact hb

def Bounds (F : Finset E) (r R S ε : ℝ) (A : Operator) : Prop :=
  (∀ f, Vanishes F (A f)) ∧ (∀ f, Central f → Central (A f)) ∧
  (∀ f ζ, ‖(𝓕 (complexify (A f))) ζ‖ ≤ 2 ^ F.card * ‖(𝓕 (complexify f)) ζ‖) ∧
  ∀ f, Confined r f → Confined S (A f) ∧
    (∀ x : E, ‖x‖ ≤ R → A f x = f x) ∧
    ∀ k C, jetBound f k C → jetBound (A f - f) k (ε * C)

theorem dyadic (F : Finset E) (r : ℝ) (m : ℕ) (R : ℝ) (hr : r ≤ R) :
    ∃ S : ℝ, R < S ∧ ∃ A : Operator,
      Bounds F r R S ((1 / 2 : ℝ) ^ m * (2 ^ F.card + 1)) A := by
  induction m generalizing R with
  | zero =>
    obtain ⟨S,hS,A,hz,hc,hfA,ha⟩ := product F r R hr
    rw [pow_zero, one_mul]
    refine ⟨S,hS,A,hz,hc,hfA,?_⟩
    intro f hf
    obtain ⟨hs,he,hj⟩ := ha f hf
    refine ⟨hs,he,?_⟩
    intro k C h x
    rw [sub_jet, add_mul, one_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hj k C h x) (h x))
  | succ m ih =>
    obtain ⟨S,hS,A,hz,hc,hfA,ha⟩ := ih R hr
    obtain ⟨T,hT,B,hz',hc',hfB,hb⟩ := ih (S+1) (by linarith)
    refine ⟨T,by linarith,blend A B,?_,?_,?_,?_⟩
    · intro f k hk δ
      exact blend_zero (hz f k hk δ) (hz' f k hk δ)
    · intro f hf x
      rw [blend_apply, average_apply, hc f hf x, hc' f hf x, average_apply]
    · intro f ζ
      rw [blend_apply]
      exact (average_fourier _ _ _).trans (by linarith [hfA f ζ, hfB f ζ])
    · intro f hf
      obtain ⟨hs,he,hj⟩ := ha f hf
      obtain ⟨ht,he',hj'⟩ := hb f hf
      rw [blend_apply]
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        rw [average_apply, hs x (by linarith), ht x hx, add_zero, mul_zero]
      · intro x hx
        rw [average_apply, he x hx, he' x (by linarith)]
        ring
      · intro k C h
        rw [show (1 / 2 : ℝ) ^ (m + 1) * (2 ^ F.card + 1) * C =
          ((1 / 2 : ℝ) ^ m * (2 ^ F.card + 1) * C) / 2 by ring]
        exact average_disjoint (lt_add_one S) hs (hf.mono (hr.trans hS.le)) he'
          (hj k C h) (hj' k C h)

end Correct

end Gsqg.Plane.Torus

module

public import Gsqg.Plane.Torus.CorrectLines
public import Gsqg.Plane.Sobolev
public import Gsqg.Plane.SobolevScale

/-!
# Joint compact compensation of Fourier lines and polynomial moments

The directions are arbitrary real planar vectors. The constraints hold for
the entire lines through the origin, including arbitrarily high frequencies.
All constraints concern one compactly supported perturbation, and every
positive rescaling preserves the same lines.
-/

@[expose] public section
noncomputable section

open scoped FourierTransform

namespace Gsqg.Plane

open MomentCorrection

/-- The angular Fourier transform vanishes on each line spanned by a
member of `D`. A zero direction requests just the value at the origin. -/
def LineGaps (D : Finset E) (f : Data) : Prop :=
  ∀ v ∈ D, ∀ t : ℝ, fourier f (t • v) = 0

variable {D : Finset E} {b q : Data} {δ A : ℝ}

theorem LineGaps.rescale (hq : LineGaps D q) (hδ : 0 < δ)
    (hb : ∀ x : E, b x = A * q (δ⁻¹ • x)) : LineGaps D b := by
  intro v hv t
  rw [fourier_rescale hδ hb, smul_smul, hq v hv, smul_zero]

theorem LineGaps.preserves (hb : LineGaps D b) (f : Data) :
    ∀ v ∈ D, ∀ t : ℝ, fourier (f + b) (t • v) = fourier f (t • v) := by
  intro v hv t
  rw [fourier_add, hb v hv t, add_zero]

theorem LineGaps.of_fourier_bound (hq : LineGaps D q) {C : ℝ}
    (h : ∀ ζ : E, ‖(𝓕 (complexify b)) ζ‖ ≤ C * ‖(𝓕 (complexify q)) ζ‖) :
    LineGaps D b := by
  intro v hv t
  apply norm_le_zero_iff.mp
  exact (h _).trans (by
    change C * ‖fourier q (t • v)‖ ≤ 0
    rw [hq v hv t, norm_zero, mul_zero])

/-- A change of center multiplies the Fourier transform by a unit phase. -/
theorem LineGaps.shift (hq : LineGaps D q) (a : E) :
    LineGaps D (MomentCorrection.shift a q) := by
  apply hq.of_fourier_bound (C := 1)
  intro ζ
  rw [shift_fourier, one_mul]

/-- The profile may also be inserted at an arbitrary center with an
independent amplitude and positive length scale. -/
theorem LineGaps.insert_at (hq : LineGaps D q) (a : E) (hδ : 0 < δ)
    (hb : ∀ x : E, b x = A * q (δ⁻¹ • (x - a))) : LineGaps D b := by
  apply (hq.shift (δ⁻¹ • a)).rescale (A := A) hδ
  intro x
  change b x = A * q (δ⁻¹ • x - δ⁻¹ • a)
  rw [hb, smul_sub]

namespace LineCorrection

theorem compose_jet {f g h : Data} {k : ℕ} {C e d : ℝ}
    (hf : jetBound f k C) (hg : jetBound (g - f) k (e * C))
    (hh : ∀ B, jetBound g k B → jetBound (h - g) k (d * B)) :
    jetBound (h - f) k ((d * (e + 1) + e) * C) := by
  have hg' : jetBound g k ((e + 1) * C) := by
    intro x
    have hsub := hg x
    rw [sub_jet] at hsub
    rw [← sub_add_cancel (iteratedFDeriv ℝ k (g : E → ℝ) x)
      (iteratedFDeriv ℝ k (f : E → ℝ) x)]
    exact (norm_add_le _ _).trans (by linarith [hf x])
  intro x
  have h₁ := hg x
  have h₂ := hh _ hg' x
  rw [sub_jet] at h₁ h₂ ⊢
  rw [← sub_add_sub_cancel _ (iteratedFDeriv ℝ k (g : E → ℝ) x) _]
  exact (norm_add_le _ _).trans (by linarith)

theorem compose_fourier {f g h : Data} {m n : ℕ}
    (hg : ∀ ζ, ‖(𝓕 (complexify g)) ζ‖ ≤ 2 ^ n * ‖(𝓕 (complexify f)) ζ‖)
    (hh : ∀ ζ, ‖(𝓕 (complexify h)) ζ‖ ≤ 2 ^ (m + 1) * ‖(𝓕 (complexify g)) ζ‖) :
    ∀ ζ, ‖(𝓕 (complexify h)) ζ‖ ≤ 2 ^ (m + n + 1) * ‖(𝓕 (complexify f)) ζ‖ := by
  intro ζ
  rw [Nat.add_right_comm, pow_add, mul_assoc]
  exact (hh ζ).trans (mul_le_mul_of_nonneg_left (hg ζ) (by positivity))

private theorem exists_factor (n : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ l : ℕ, (1 / 2 : ℝ) ^ l * (2 ^ n + 1) < η := by
  have h : 0 < (2 : ℝ) ^ n + 1 := by positivity
  obtain ⟨l, hl⟩ := exists_pow_lt_of_lt_one (div_pos hη h) (by norm_num : (1 / 2 : ℝ) < 1)
  exact ⟨l, (lt_div_iff₀ h).mp hl⟩

/-- First cancel the prescribed Fourier lines. Next place the moment
correction outside the entire support obtained in the first step.
Its pointwise Fourier bound ensures that all line zeros survive. -/
theorem bounds (D : Finset E) (m : ℕ) (r R : ℝ) {δ : ℝ} (hr : r ≤ R) (hδ : 0 < δ) :
    ∃ S : ℝ, R < S ∧ ∃ A : Operator,
      (∀ f : Data, Moments m (A f)) ∧
      (∀ f : Data, LineGaps D (A f)) ∧
      (∀ f : Data, Central f → Central (A f)) ∧
      (∀ f : Data, ∀ ζ : E, ‖(𝓕 (complexify (A f))) ζ‖ ≤
        2 ^ (m + D.card + 1) * ‖(𝓕 (complexify f)) ζ‖) ∧
      ∀ f : Data, Confined r f → Confined S (A f) ∧ (∀ x : E, ‖x‖ ≤ R → A f x = f x) ∧
        ∀ k : ℕ, ∀ C : ℝ, jetBound f k C → jetBound (A f - f) k (δ * C) := by
  obtain ⟨l, hl⟩ := exists_factor D.card (half_pos hδ)
  let e := (1 / 2 : ℝ) ^ l * (2 ^ D.card + 1)
  have he : e < δ / 2 := hl
  have he' : 0 < e + 1 := by
    unfold e
    positivity
  obtain ⟨n, hn⟩ := exists_factor (m + 1) (div_pos (half_pos hδ) he')
  let d := (1 / 2 : ℝ) ^ n * (2 ^ (m + 1) + 1)
  have hd : d * (e + 1) < δ / 2 := (lt_div_iff₀ he').mp hn
  obtain ⟨T, hT, P, hg, hp, hP, hpc⟩ := Torus.Correct.dyadic D r l R hr
  obtain ⟨S, hS, Q, hm, hq, hQ, hqc⟩ := dyadic_bounds m T n T le_rfl
  refine ⟨S, hT.trans hS, Q.comp P, fun f => hm (P f),
    fun f => LineGaps.of_fourier_bound (hg f) (hQ (P f)), fun f hf => hq _ (hp _ hf),
    fun f => compose_fourier (hP f) (hQ (P f)), ?_⟩
  intro f hf
  obtain ⟨ht, hp', hpj⟩ := hpc f hf
  obtain ⟨hs, hq', hqj⟩ := hqc _ ht
  refine ⟨hs, fun x hx => (hq' x (hx.trans hT.le)).trans (hp' x hx), ?_⟩
  intro k C hk x
  have hC : 0 ≤ C := (norm_nonneg _).trans (hk x)
  exact (compose_jet hk (hpj k C hk) (hqj k) x).trans
    (mul_le_mul_of_nonneg_right (show d * (e + 1) + e ≤ δ by linarith) hC)

end LineCorrection

/-- A single continuous real linear operator on Schwartz space enforces
both constraints. It is the identity on the prescribed disk for inputs
confined to the smaller disk. Its added term is as small as requested
in every unweighted derivative simultaneously, and its Sobolev cost is
uniform over all real orders, input radii and direction choices with a
given cardinality. -/
theorem exterior_line_operator (D : Finset E) (m : ℕ) (r R : ℝ)
    {δ : ℝ} (hr : r ≤ R) (hδ : 0 < δ) :
    ∃ S : ℝ, R < S ∧ ∃ A : Data →L[ℝ] Data,
      (∀ f : Data, Moments m (A f)) ∧
      (∀ f : Data, LineGaps D (A f)) ∧
      (∀ f : Data, Central f → Central (A f)) ∧
      (∀ f : Data, ∀ s ε : ℝ, Small s ε f → Small s (2 ^ (m + D.card + 1) * ε) (A f)) ∧
      ∀ f : Data, (∀ x : E, r < ‖x‖ → f x = 0) →
        Compact (A f) ∧ (∀ x : E, S < ‖x‖ → A f x = 0) ∧
        (∀ x : E, ‖x‖ ≤ R → A f x = f x) ∧
        ∀ k : ℕ, ∀ x : E, ‖iteratedFDeriv ℝ k ((A f - f : Data) : E → ℝ) x‖ ≤
          δ * (SchwartzMap.seminorm ℝ 0 k) f := by
  obtain ⟨S, hS, A, hm, hg, he, hF, hb⟩ := LineCorrection.bounds D m r R hr hδ
  refine ⟨S, hS, A, hm, hg, he, fun f _ _ hf =>
    small_of_fourier_bound (by positivity) (hF f) hf, ?_⟩
  intro f hf
  obtain ⟨hs, ha, hbound⟩ := hb f hf
  exact ⟨hs.compact, hs, ha, fun k => hbound k _
    (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ f k)⟩

/-- The same compact extension preserves all specified Fourier values
when added to any background. A nonzero profile stays nonzero because
its entire original support lies in the unchanged disk. -/
theorem compact_line_extension (D : Finset E) (m : ℕ) (R : ℝ) {δ : ℝ}
    (hδ : 0 < δ) (f : Data) (hf : Compact f) :
    ∃ g : Data, Compact g ∧ Moments m g ∧ LineGaps D g ∧
      (∀ b : Data, ∀ v ∈ D, ∀ t : ℝ, fourier (b + g) (t • v) = fourier b (t • v)) ∧
      (f ≠ 0 → g ≠ 0) ∧ (Central f → Central g) ∧
      (∀ x : E, ‖x‖ ≤ R → g x = f x) ∧
      (∀ s ε : ℝ, Small s ε f → Small s (2 ^ (m + D.card + 1) * ε) g) ∧
      ∀ k : ℕ, ∀ x : E, ‖iteratedFDeriv ℝ k ((g - f : Data) : E → ℝ) x‖ ≤
        δ * (SchwartzMap.seminorm ℝ 0 k) f := by
  obtain ⟨r, hr⟩ := (HasCompactSupport.isCompact hf).isBounded.subset_closedBall (0 : E)
  have hconf : Confined r f := by
    intro x hx
    by_contra h
    have hx' := hr (subset_tsupport (f : E → ℝ) (Function.mem_support.mpr h))
    rw [Metric.mem_closedBall, dist_zero_right] at hx'
    exact hx.not_ge hx'
  obtain ⟨_, _, A, hm, hg, he, hs, ha⟩ :=
    exterior_line_operator D m r (max r R) (le_max_left _ _) hδ
  obtain ⟨hc, _, hcore, hj⟩ := ha f hconf
  refine ⟨A f, hc, hm f, hg f, (hg f).preserves, ?_, he f,
    fun x hx => hcore x (hx.trans (le_max_right _ _)), hs f, hj⟩
  intro hne hzero
  apply hne
  ext x
  rcases lt_or_ge r ‖x‖ with hx | hx
  · exact hconf x hx
  · rw [← hcore x (hx.trans (le_max_left _ _)), hzero]

end Gsqg.Plane

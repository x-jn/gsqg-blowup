module

public import Gsqg.Spec
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.LinearAlgebra.Basis.Fin
public import Mathlib.LinearAlgebra.Multilinear.Basis

@[expose] public section

/-!
# Coordinate partials in Theorem 1.1

In `in:main` the multi-index is an arbitrary pair of nonnegative integers.
For smooth real fields on the plane we compare these partials with evaluations
of the Fréchet derivatives on arbitrary words in the two coordinate vectors.
The fixed-order mixed partials suffice by symmetry of the second derivative
applied repeatedly to the intervening smooth functions.
-/

noncomputable section

open scoped ContDiff
open Module

namespace Gsqg.Partials

variable {f : Field} {n : ℕ}

/-- Coordinate differentiation via the linear differential. -/
def coord (i : Fin 2) (f : Field) : Field :=
  fun x => fderiv ℝ f x (Basis.finTwoProd ℝ i)

/-- Iteration in the conventional order ∂₁ᵃ ∂₂ᵇ. -/
def mixed (a b : ℕ) (f : Field) : Field := (coord 0)^[a] ((coord 1)^[b] f)

/-- Coordinate derivatives taken with the other variable fixed. -/
def dx (f : Field) : Field := fun x => deriv (fun t => f (t, x.2)) x.1
def dy (f : Field) : Field := fun x => deriv (fun t => f (x.1, t)) x.2

theorem hasDerivAt_coord_zero (hf : ContDiff ℝ ∞ f) (x : Point) :
    HasDerivAt (fun t => f (t, x.2)) (coord 0 f x) x.1 := by
  have h := (hf.differentiable (by simp) x).hasFDerivAt
  have s := (hasDerivAt_id' x.1).prodMk (hasDerivAt_const x.1 x.2)
  simpa [coord, Function.comp_def] using h.comp_hasDerivAt_of_eq x.1 s rfl

theorem hasDerivAt_coord_one (hf : ContDiff ℝ ∞ f) (x : Point) :
    HasDerivAt (fun t => f (x.1, t)) (coord 1 f x) x.2 := by
  have h := (hf.differentiable (by simp) x).hasFDerivAt
  have s := (hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' x.2)
  simpa [coord, Function.comp_def] using h.comp_hasDerivAt_of_eq x.2 s rfl

theorem coord_zero (hf : ContDiff ℝ ∞ f) : coord 0 f = dx f :=
  funext fun x => (hasDerivAt_coord_zero hf x).deriv.symm

theorem coord_one (hf : ContDiff ℝ ∞ f) : coord 1 f = dy f :=
  funext fun x => (hasDerivAt_coord_one hf x).deriv.symm

theorem smooth_coord (hf : ContDiff ℝ ∞ f) (i : Fin 2) : ContDiff ℝ ∞ (coord i f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem smooth_iterate (hf : ContDiff ℝ ∞ f) (i : Fin 2) (a : ℕ) :
    ContDiff ℝ ∞ ((coord i)^[a] f) := by
  induction a with
  | zero => exact hf
  | succ a ih => rw [Function.iterate_succ_apply']; exact smooth_coord ih i

theorem smooth_mixed (hf : ContDiff ℝ ∞ f) (a b : ℕ) : ContDiff ℝ ∞ (mixed a b f) :=
  smooth_iterate (smooth_iterate hf 1 b) 0 a

theorem mixed_eq_partials (hf : ContDiff ℝ ∞ f) (a b : ℕ) :
    mixed a b f = dx^[a] (dy^[b] f) := by
  induction a with
  | zero =>
    simp only [mixed, Function.iterate_zero_apply]
    induction b with
    | zero => rfl
    | succ b ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        coord_one (smooth_iterate hf 1 b), ih]
  | succ a ih =>
    change (coord 0)^[a+1] ((coord 1)^[b] f) = _
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change coord 0 (mixed a b f) = _
    rw [coord_zero (smooth_mixed hf a b), ih]

theorem smooth_partials (hf : ContDiff ℝ ∞ f) (a b : ℕ) :
    ContDiff ℝ ∞ (dx^[a] (dy^[b] f)) := by
  rw [← mixed_eq_partials hf]
  exact smooth_mixed hf a b

/-- Schwarz's theorem for two successive coordinate derivatives. -/
theorem commute (hf : ContDiff ℝ ∞ f) (i j : Fin 2) :
    coord i (coord j f) = coord j (coord i f) := by
  funext x
  have d := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  unfold coord
  rw [fderiv_clm_apply d (differentiableAt_const _),
      fderiv_clm_apply d (differentiableAt_const _)]
  simpa using (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
    (Basis.finTwoProd ℝ i) (Basis.finTwoProd ℝ j)

theorem coord_first_mixed (a b : ℕ) (f : Field) :
    coord 0 (mixed a b f) = mixed (a+1) b f := by
  rw [mixed, mixed, Function.iterate_succ_apply']

theorem coord_second_mixed (hf : ContDiff ℝ ∞ f) (a b : ℕ) :
    coord 1 (mixed a b f) = mixed a (b+1) f := by
  induction a with
  | zero => simp only [mixed, Function.iterate_zero_apply, Function.iterate_succ_apply']
  | succ a ih =>
    rw [← coord_first_mixed, commute (smooth_mixed hf a b), ih, coord_first_mixed]

/-- Evaluating the order-`n` tensor on an ordered selection of coordinate vectors. -/
def entry (w : Fin n → Fin 2) (f : Field) : Field :=
  fun x => iteratedFDeriv ℝ n f x (fun i => Basis.finTwoProd ℝ (w i))

theorem entry_succ (hf : ContDiff ℝ ∞ f) (w : Fin (n+1) → Fin 2) :
    entry w f = coord (w 0) (entry (Fin.tail w) f) := by
  funext x
  have h := hf.differentiable_iteratedFDeriv (m := n) (by simp) x
  exact h.iteratedFDeriv_succ_apply_left' (m := fun i => Basis.finTwoProd ℝ (w i))

theorem entry_cons (hf : ContDiff ℝ ∞ f) (i : Fin 2) (w : Fin n → Fin 2) :
    entry (Fin.cons i w) f = coord i (entry w f) := by
  simp [entry_succ hf]

/-- Every ordering reduces to two integer counts. -/
theorem entry_eq_mixed (hf : ContDiff ℝ ∞ f) (w : Fin n → Fin 2) :
    ∃ a b : ℕ, a + b = n ∧ entry w f = mixed a b f := by
  induction n with
  | zero => exact ⟨0, 0, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨a, b, hab, h⟩ := ih (Fin.tail w)
    rw [entry_succ hf, h]
    have hw : w 0 = 0 ∨ w 0 = 1 := by omega
    rcases hw with hw | hw
    · exact ⟨a+1, b, by omega, by rw [hw, coord_first_mixed]⟩
    · exact ⟨a, b+1, by omega, by rw [hw, coord_second_mixed hf]⟩

/-- Conversely every multi-index is realized by an ordered selection. -/
theorem mixed_eq_entry (hf : ContDiff ℝ ∞ f) (a b : ℕ) :
    ∃ n : ℕ, n = a+b ∧ ∃ w : Fin n → Fin 2, mixed a b f = entry w f := by
  induction a with
  | zero =>
    induction b with
    | zero => exact ⟨0, rfl, Fin.elim0, rfl⟩
    | succ b ih =>
      obtain ⟨n, hn, w, h⟩ := ih
      exact ⟨n+1, by omega, Fin.cons 1 w,
        by rw [← coord_second_mixed hf, h, entry_cons hf]⟩
  | succ a ih =>
    obtain ⟨n, hn, w, h⟩ := ih
    exact ⟨n+1, by omega, Fin.cons 0 w, by rw [← coord_first_mixed, h, entry_cons hf]⟩

/-- Multilinearity alone is enough for the basis test. -/
theorem tensor_zero_iff (x : Point) :
    iteratedFDeriv ℝ n f x = 0 ↔ ∀ w : Fin n → Fin 2, entry w f x = 0 := by
  constructor
  · intro h w
    simp [entry, h]
  · intro h
    apply ContinuousMultilinearMap.toMultilinearMap_injective
    apply Module.Basis.ext_multilinear (fun _ => Basis.finTwoProd ℝ)
    exact h

/-- The flatness component of the specification is exactly the quantification
over all positive-order multi-indices in `in:main`. -/
theorem flat_iff (hf : ContDiff ℝ ∞ f) (x : Point) :
    (∀ n : ℕ, 0 < n → iteratedFDeriv ℝ n f x = 0) ↔
    ∀ a b : ℕ, 0 < a+b → dx^[a] (dy^[b] f) x = 0 := by
  constructor
  · intro h a b hab
    obtain ⟨n, hn, w, hw⟩ := mixed_eq_entry hf a b
    rw [← mixed_eq_partials hf, hw]
    exact (tensor_zero_iff x).mp (h n (hn.symm ▸ hab)) w
  · intro h n hn
    apply (tensor_zero_iff x).mpr
    intro w
    obtain ⟨a, b, hab, hw⟩ := entry_eq_mixed hf w
    rw [hw, mixed_eq_partials hf]
    exact h a b (hab.symm ▸ hn)

theorem datum_iff :
    Datum f ↔ SmoothPeriodic f ∧ mean f = 0 ∧ (∀ x, f (-x) = f x) ∧
      (∀ x, x ∉ Set.range lattice → f x < f 0) ∧
      (∀ a b : ℕ, 0 < a+b → dx^[a] (dy^[b] f) 0 = 0) := by
  constructor
  · intro h
    exact ⟨h.regular, h.mean_zero, h.even, h.strict, (flat_iff h.regular.1 0).mp h.flat⟩
  · rintro ⟨hf, hm, he, hs, hp⟩
    exact ⟨hf, hm, he, hs, (flat_iff hf.1 0).mpr hp⟩

/-- The scalar gradient convention also uses the ordinary partial derivatives. -/
theorem gradSize_eq (hf : ContDiff ℝ ∞ f) (x : Point) :
    gradSize f x = Real.sqrt (dx f x ^ 2 + dy f x ^ 2) := by
  rw [← coord_zero hf, ← coord_one hf]
  simp [gradSize, coord]

/-- Expanded target with the same real scalar, lifespan and solution witnesses. -/
theorem mainStatement_iff :
    MainStatement ↔
      ∀ α : ℝ, 0 < α → α < 1 → ∃ (f : Field) (T : ℝ),
        SmoothPeriodic f ∧ mean f = 0 ∧ (∀ x, f (-x) = f x) ∧
        (∀ x, x ∉ Set.range lattice → f x < f 0) ∧
        (∀ a b : ℕ, 0 < a+b → dx^[a] (dy^[b] f) 0 = 0) ∧
        0 < T ∧ lifetime α f = ENNReal.ofReal T ∧
        ∃ θ u, Maximal α f θ u ∧ Diverges θ T := by
  simp only [MainStatement, BlowupAt, datum_iff, and_assoc]

end Gsqg.Partials

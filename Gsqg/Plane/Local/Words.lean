module

public import Gsqg.Plane.Local.Regularity
public import Gsqg.PicardJets
public import Gsqg.Plane.Local.ToSolves

/-!
# Wordwise bounds and Schwartz continuity

The estimates compare coordinate derivatives with the operator norm of
the full Fréchet tensor. The derivative induction works for operator-valued
functions, which keeps the factor at each step equal to two.
-/

@[expose] public section
noncomputable section
open Gsqg.MixedDeriv Set Filter Module
open scoped ContDiff Topology

namespace Gsqg.Plane.Local

section Words
variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {g : Point → F}

/-- The two-column estimate used in `Gsqg.EarlyRestart.coordinate_bound`. -/
theorem two_columns {T : Point →L[ℝ] F} {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ i, ‖T (Basis.finTwoProd ℝ i)‖ ≤ A) : ‖T‖ ≤ 2 * A := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro x
  have hx : x.1 • Basis.finTwoProd ℝ 0 + x.2 • Basis.finTwoProd ℝ 1 = x := by
    ext <;> simp
  have he : T x = x.1 • T (Basis.finTwoProd ℝ 0) + x.2 • T (Basis.finTwoProd ℝ 1) := by
    rw [← map_smul T,← map_smul T,← map_add,hx]
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul]
  exact (add_le_add (mul_le_mul (norm_fst_le x) (h 0) (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul (norm_snd_le x) (h 1) (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)

theorem jet_post (hg : ContDiff ℝ ∞ g) (T : F →L[ℝ] G) (p : Word) :
    jet p (fun x => T (g x)) = fun x => T (jet p g x) := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    funext x
    rw [jet_cons, ih]
    have hd := T.hasFDerivAt.comp x
      (((jet_smooth hg p).differentiable (by simp) x).hasFDerivAt)
    change fderiv ℝ (T ∘ jet p g) x (Basis.finTwoProd ℝ i) = _
    rw [hd.fderiv]
    rfl

theorem tensor_bound (hg : ContDiff ℝ ∞ g) (m : ℕ) (x : Point) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ p : Word, p.length = m → ‖jet p g x‖ ≤ A) :
    ‖iteratedFDeriv ℝ m g x‖ ≤ 2^m * A := by
  induction m generalizing F A with
  | zero => simpa using h [] rfl
  | succ m ih =>
    have hd := hg.fderiv_right (m := ∞) (by simp)
    rw [← norm_iteratedFDeriv_fderiv, pow_succ, mul_assoc]
    apply ih hd (by positivity)
    intro p hp
    apply two_columns hA
    intro i
    have he := jet_post hd (ContinuousLinearMap.apply ℝ F (Basis.finTwoProd ℝ i)) p
    have hw := h (p ++ [i]) (by simp [hp])
    rw [PicardJets.jet_append] at hw
    have he' : jet p (jet [i] g) x = jet p (fderiv ℝ g) x (Basis.finTwoProd ℝ i) :=
      congrFun he x
    exact he' ▸ hw

theorem word_bound (hg : ContDiff ℝ ∞ g) (p : Word) (x : Point) :
    ‖jet p g x‖ ≤ ‖iteratedFDeriv ℝ p.length g x‖ := by
  induction p generalizing g with
  | nil => simp [norm_iteratedFDeriv_zero]
  | cons i p ih =>
    have he : ‖Basis.finTwoProd ℝ i‖ = 1 := by
      fin_cases i <;> simp [Prod.norm_def]
    have hd := norm_iteratedFDeriv_clm_apply_const (x := x) (c := Basis.finTwoProd ℝ i)
      ((hg.fderiv_right (m := ∞) (by simp)).contDiffAt)
      (by simp : (p.length : WithTop ℕ∞) ≤ ∞)
    rw [norm_iteratedFDeriv_fderiv, he, one_mul] at hd
    rw [jet_cons, ← jet_spatial hg]
    exact (ih ((hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)).trans hd

end Words

/-- A finite collection of Schwartz seminorms controls all words up to order `m`. -/
theorem schwartz_bound (f : SchwartzMap Point ℝ) (k m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ AtMost k m f M := by
  let A := 2^(2*k) * (Finset.Iic (2*k,m)).sup (schwartzSeminormFamily ℝ Point ℝ) f
  have hA : 0 ≤ A := mul_nonneg (by positivity) (apply_nonneg _ _)
  refine ⟨2^k * A, by positivity, fun p hp x => ?_⟩
  have hw : W k x ≤ 2^k * (1 + ‖x‖)^(2*k) := by
    rw [W, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (Q_pos _).le
      ((Q_bounds x).2.trans (by nlinarith [norm_nonneg x])) _
  rw [← Real.norm_eq_abs]
  refine (mul_le_mul hw (word_bound (f.smooth ⊤) p x)
    (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (SchwartzMap.one_add_le_sup_seminorm_apply
    (𝕜 := ℝ) (m := (2*k,m)) (le_refl (2*k)) hp f x) (by positivity)

theorem pull_bound (f : Data) (k m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ AtMost k m (pull f) M :=
  schwartz_bound (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ L f) k m

theorem smooth_pull (f : Data) : ContDiff ℝ ∞ (pull f) :=
  (f.smooth ⊤).comp L.contDiff

theorem pull_low (f : Data) : AtMost 2 1 (pull f) (2 * low f) := by
  have h0 : 0 ≤ SchwartzMap.seminorm ℝ 0 0 f := apply_nonneg _ _
  have h1 : 0 ≤ SchwartzMap.seminorm ℝ 0 1 f := apply_nonneg _ _
  have h2 : 0 ≤ SchwartzMap.seminorm ℝ 4 0 f := apply_nonneg _ _
  have h3 : 0 ≤ SchwartzMap.seminorm ℝ 4 1 f := apply_nonneg _ _
  intro p hp x
  have hw : W 2 x ≤ 2 * (1 + ‖L x‖^4) := by
    rw [W, Q_eq]
    nlinarith [sq_nonneg (‖L x‖^2-1)]
  have h (y : ℝ) (hy : 0 ≤ y) (n : ℕ) (hn : n ≤ 1)
      (hb : y ≤ ‖iteratedFDeriv ℝ n f (L x)‖) : W 2 x * y ≤ 2 * low f := by
    refine (mul_le_mul hw hb hy (by positivity)).trans ?_
    rw [mul_assoc, add_mul, one_mul]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (add_le_add (f.norm_iteratedFDeriv_le_seminorm ℝ n (L x))
      (f.le_seminorm ℝ 4 n (L x))).trans ?_
    unfold low
    interval_cases n <;> linarith
  cases p with
  | nil =>
    apply h _ (abs_nonneg _) 0 (by decide)
    simp [pull]
  | cons i p =>
    have hp' : p = [] := by simpa using hp
    subst p
    apply h _ (abs_nonneg _) 1 le_rfl
    have he : ‖L (Basis.finTwoProd ℝ i)‖ = 1 := by
      fin_cases i <;> simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    change |fderiv ℝ (pull f) x (Basis.finTwoProd ℝ i)| ≤ _
    rw [pull_deriv, ← Real.norm_eq_abs, norm_iteratedFDeriv_one]
    exact ((fderiv ℝ f (L x)).le_opNorm _).trans_eq (by rw [he, mul_one])

end Gsqg.Plane.Local

module

public import Gsqg.Plane.Tests.Basic
public import Mathlib.Analysis.Analytic.Constructions

/-!
# Fixed annular columns and reflection

The span of the correcting functions stays fixed while the scale varies.
We impose the reflected equations as well, so averaging an operator with
its reflected conjugate gives a single linear choice for all inputs.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace Gsqg.Plane.Tests

variable {ι : Type}

/-- An annular finite-rank synthesis map and a coefficient bound. -/
structure Columns where
  X : Type
  [group : NormedAddCommGroup X]
  [space : NormedSpace ℝ X]
  [finite : FiniteDimensional ℝ X]
  col : X →L[ℝ] Data
  support : ∀ b x, col b x ≠ 0 → 7 < ‖x‖ ∧ ‖x‖ < 8
  B : ℝ
  pos : 0 < B

attribute [instance] Columns.group Columns.space Columns.finite

def Columns.Valid (Q : Columns) (φ : ι → E → ℝ) (t : ℝ) (a : Data →L[ℝ] Q.X) : Prop :=
  (∀ u : Data, ‖a u‖ ≤ Q.B * ∫ x, ‖u x‖) ∧
  ∀ u : Data, (∀ x : E, 8 < ‖x‖ → u x = 0) → Scaled φ t (u + Q.col (a u))

def mirror : Data →L[ℝ] Data :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (LinearIsometryEquiv.neg ℝ (E := E))

theorem mirror_apply (u : Data) (x : E) : mirror u x = u (-x) := rfl

def doubled (φ : ι → E → ℝ) : ι ⊕ ι → E → ℝ := Sum.elim φ fun i x => φ i (-x)

theorem doubled_analytic {φ : ι → E → ℝ} (h : ∀ i, AnalyticAt ℝ (φ i) 0) :
    ∀ i, AnalyticAt ℝ (doubled φ i) 0 := by
  rintro (i | i)
  · exact h i
  · have he : AnalyticAt ℝ (fun x : E => -x) 0 := analyticAt_id.neg
    exact (h i).comp_of_eq he neg_zero

theorem Scaled.left {φ : ι → E → ℝ} {t : ℝ} {u : Data}
    (h : Scaled (doubled φ) t u) : Scaled φ t u :=
  fun i => h (.inl i)

theorem Scaled.reflected {φ : ι → E → ℝ} {t : ℝ} {u : Data}
    (h : Scaled (doubled φ) t u) : Scaled φ t (mirror u) := by
  intro i
  let F : E → ℝ := fun x => φ i (-(t • x)) * u x
  have hf : Integrable F ∧ (∫ x, F x) = 0 := h (.inr i)
  have he : (fun x => φ i (t • x) * mirror u x) = fun x => F (-x) := by
    funext x
    simp only [F,mirror_apply,smul_neg,neg_neg]
  change Integrable (fun x => φ i (t • x) * mirror u x) ∧
    (∫ x, φ i (t • x) * mirror u x) = 0
  rw [he]
  exact ⟨by simpa only [neg_one_smul] using hf.1.comp_smul (by norm_num : (-1:ℝ) ≠ 0),
    (integral_neg_eq_self F volume).trans hf.2⟩

theorem Scaled.average {φ : ι → E → ℝ} {t : ℝ} {u v : Data}
    (hu : Scaled φ t u) (hv : Scaled φ t v) :
    Scaled φ t ((1/2:ℝ) • (u+v)) := by
  intro i
  have h (x : E) :
      φ i (t • x) * ((1/2:ℝ) • (u+v) : Data) x =
        (1/2:ℝ) * (φ i (t • x) * u x + φ i (t • x) * v x) := by
    change φ i (t • x) * (1/2 * (u x + v x)) = _
    ring
  simp only [h]
  refine ⟨((hu i).1.add (hv i).1).const_mul _,?_⟩
  rw [integral_const_mul, integral_add (hu i).1 (hv i).1, (hu i).2, (hv i).2,
    zero_add, mul_zero]

namespace Columns

def paired (Q : Columns) : Columns where
  X := Q.X × Q.X
  col := (1/2:ℝ) •
    (Q.col.comp (ContinuousLinearMap.fst ℝ Q.X Q.X) +
      mirror.comp (Q.col.comp (ContinuousLinearMap.snd ℝ Q.X Q.X)))
  support := by
    intro b x hx
    change 1/2 * (Q.col b.1 x + Q.col b.2 (-x)) ≠ 0 at hx
    by_cases h : Q.col b.1 x = 0
    · have hn : Q.col b.2 (-x) ≠ 0 := fun he => hx (by rw [h,he,zero_add,mul_zero])
      simpa only [norm_neg] using Q.support b.2 (-x) hn
    exact Q.support b.1 x h
  B := Q.B
  pos := Q.pos

theorem symmetrize {Q : Columns} {φ : ι → E → ℝ} {t : ℝ} {a : Data →L[ℝ] Q.X}
    (h : Q.Valid (doubled φ) t a) :
    ∃ b : Data →L[ℝ] Q.paired.X, Q.paired.Valid φ t b ∧
      ∀ u : Data, Central u → Central (Q.paired.col (b u)) := by
  let b : Data →L[ℝ] Q.paired.X := a.prod (a.comp mirror)
  have he (u : Data) : Q.paired.col (b u) =
      (1/2:ℝ) • (Q.col (a u) + mirror (Q.col (a (mirror u)))) := rfl
  refine ⟨b,⟨?_,?_⟩,?_⟩
  · intro u
    change ‖(a u, a (mirror u))‖ ≤ Q.B * ∫ x, ‖u x‖
    rw [Prod.norm_def]
    refine max_le (h.1 u) ?_
    have hm : (∫ x, ‖mirror u x‖) = ∫ x, ‖u x‖ :=
      integral_neg_eq_self (fun x => ‖u x‖) volume
    exact (h.1 (mirror u)).trans_eq (by rw [hm])
  · intro u hu
    have hu' : ∀ x : E, 8 < ‖x‖ → mirror u x = 0 := fun x hx =>
      hu (-x) (by rwa [norm_neg])
    have h₁ := (h.2 u hu).left
    have h₂ := (h.2 (mirror u) hu').reflected
    have hid : mirror (mirror u) = u := by
      ext x
      rw [mirror_apply,mirror_apply,neg_neg]
    rw [map_add,hid] at h₂
    have ha := h₁.average h₂
    rw [add_add_add_comm,smul_add,← two_smul ℝ u,smul_smul,
      div_mul_cancel₀ (1:ℝ) two_ne_zero,one_smul] at ha
    rw [he u]
    exact ha
  · intro u hu
    have hm : mirror u = u := by
      ext x
      exact hu x
    rw [he u,hm]
    intro x
    change 1/2 * (Q.col (a u) (-x) + Q.col (a u) (- -x)) =
      1/2 * (Q.col (a u) x + Q.col (a u) (-x))
    rw [neg_neg,add_comm]

end Columns

end Gsqg.Plane.Tests

module

public import Gsqg.Plane.Local.SplitBasic
public import Gsqg.Plane.Local.FarField.Spatial
public import Gsqg.Plane.VelocityBounds

/-!
# Velocity bounds adapted to the outer transport equation

At an observation point separated from the transported core, every
velocity derivative of order at most `m` is bounded linearly by the
unweighted outer scalar derivatives through that order. At the remaining
points all differentiated transport terms of the outer scalar vanish.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Gsqg.MixedDeriv
open scoped ContDiff

namespace Gsqg.Plane.Local

variable {α S t A r δ B : ℝ} {F G f : Data} {x₀ : E} {θ φ ψ : ScalarPath}
    {u : VectorPath} {m n : ℕ}

private theorem outer_self (ha : 0 < α) (hb : α < 1) (hA : 0 ≤ A)
    (h : AtMost 0 m (pull f) A) (hn : n+1 ≤ m) (x : E) :
    ‖iteratedFDeriv ℝ (n+1) (velocity α f) x‖ ≤
      gradientConstant α * 8^n * (1 + 2^(n+1)) * A := by
  have hn' (y : E) : ‖iteratedFDeriv ℝ (n+1) f y‖ ≤ 2^(n+1) * A := by
    simpa only [pow_zero,one_mul] using h.physical_tensor hA hn y
  have h₀ (y : E) : ‖f y‖ ≤ A := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using
      h.physical_tensor hA (Nat.zero_le m) y
  refine (norm_iteratedFDeriv_velocity_le ha hb n f h₀ hn' x).trans_eq ?_
  ring

private theorem outer_tensor (ha : 0 < α) (hb : α < 1) (F G : Data)
    (hd : 0 < δ) (n : ℕ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ {S : ℝ} {θ φ ψ : ScalarPath} {u : VectorPath},
      Solves α (F+G) S θ u →
      Passive S (pull F) (fun t => pull (φ t)) (pullVelocity u) →
      Passive S (pull G) (fun t => pull (ψ t)) (pullVelocity u) →
      ∀ {t : ℝ}, t ∈ Icc 0 S → ∀ {A : ℝ}, 0 ≤ A →
      ∀ {m : ℕ}, n ≤ m → AtMost 0 m (pull (ψ t)) A → ∀ x : E,
      (∀ y, ‖x-y‖ < δ → φ t y = 0) →
      ‖iteratedFDeriv ℝ n (u t) x‖ ≤ H * (1 + A) := by
  cases n with
  | zero =>
    have hM := datumSize_nonneg ha hb (F+G)
    refine ⟨_,hM,?_⟩
    intro S θ φ ψ u h _ _ t ht A hA m _ _ x _
    rw [norm_iteratedFDeriv_zero]
    exact (physical_velocity_bound ha hb h ht x).trans
      (le_mul_of_one_le_right hM (le_add_of_nonneg_right hA))
  | succ n =>
    obtain ⟨C,hC,hfar⟩ := far_velocity_bound ha hb hd (n+1)
    let M := C * ∫ y, ‖F y‖
    let J := gradientConstant α * 8^n * (1 + 2^(n+1))
    have hM : 0 ≤ M := mul_nonneg hC (integral_nonneg fun _ => norm_nonneg _)
    have hJ : 0 ≤ J :=
      mul_nonneg (mul_nonneg (gradientConstant_nonneg ha hb) (by positivity)) (by positivity)
    refine ⟨M+J,add_nonneg hM hJ,?_⟩
    intro S θ φ ψ u h hc hp t ht A hA m hn hat x hx
    have hf := hfar (φ t) x hx
    rw [(passive_rearranged ha hb h hc ht).integral_eq (fun z => ‖z‖)] at hf
    rw [split_velocity ha hb h hc hp ht,
      iteratedFDeriv_add_apply ((velocity_smooth ha hb _).of_le (by simp)).contDiffAt
        ((velocity_smooth ha hb _).of_le (by simp)).contDiffAt]
    refine (norm_add_le _ _).trans ((add_le_add hf (outer_self ha hb hA hat hn x)).trans ?_)
    change M + J * A ≤ _
    linarith only [hJ,mul_nonneg hM hA]

/-- Uniform alternative for the transport commutator on the outer
scalar. The constant can depend on the spatial gap but is independent
of the length of the regular interval. -/
theorem outside_velocity (ha : 0 < α) (hb : α < 1) (_hr : 0 < r) (hd : 0 < δ) (m : ℕ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ {S : ℝ} {θ : ScalarPath} {u : VectorPath},
    Solves α (F+G) S θ u → Separated S F G r δ B x₀ u → ∀ {ψ : ScalarPath},
    Passive S (pull G) (fun t => pull (ψ t)) (pullVelocity u) →
    ∀ {t : ℝ}, t ∈ Icc 0 S → ∀ {A : ℝ}, 0 ≤ A → AtMost 0 m (pull (ψ t)) A →
    ∀ x : Point, (∀ p : Word, 0 < p.length → jet p (pull (ψ t)) x = 0) ∨
      (∀ p : Word, p.length ≤ m → ‖jet p (pullVelocity u t) x‖ ≤ H * (1 + A)) := by
  choose D hD hδ using outer_tensor ha hb F G hd
  let H := ∑ i ∈ Finset.Iic m, D i * 2^i
  have hP (i : ℕ) : 0 ≤ D i * 2^i := mul_nonneg (hD i) (by positivity)
  refine ⟨H,Finset.sum_nonneg (fun _ _ => hP _),?_⟩
  intro S θ u h hs ψ hp t ht A hA hAt x
  obtain ⟨φ,_,hc⟩ := exists_passive_path ha hb h F
  rcases outside_alternative ha hb h hs hc hp ht x with hzero | hfar
  · exact Or.inl hzero
  right
  intro p hlen
  have htens := hδ p.length h hc hp ht hA hlen hAt (L x) hfar
  have ht' := Exterior.inChart_iterated (u t) x p.length
  have hH : D p.length * 2^p.length ≤ H :=
    Finset.single_le_sum (fun i _ => hP i) (Finset.mem_Iic.mpr hlen)
  refine (word_bound ((physical ha hb h).slice ht) p x).trans (ht'.trans ?_)
  refine (mul_le_mul_of_nonneg_right htens (by positivity)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right hH (by positivity)

end Gsqg.Plane.Local

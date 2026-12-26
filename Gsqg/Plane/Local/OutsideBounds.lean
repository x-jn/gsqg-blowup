module

public import Gsqg.Plane.Local.Split
public import Gsqg.Plane.Local.OutsideBounds.Time

/-!
# Uniform Schwartz bounds on the transported exterior

Fix the initial split, a spatial gap, a bound on the first exterior
derivative and an upper time horizon. Every weighted spatial derivative
of the transported exterior, as well as its first time derivative, is
bounded independently of the regular endpoint. These estimates apply
even if high derivatives of the core are becoming unbounded.
-/

@[expose] public section
noncomputable section

open Set Gsqg.MixedDeriv
open scoped ContDiff

namespace Gsqg.Plane.Local

variable {α r δ B T : ℝ} {F G : Data} {x₀ : E}

private theorem outside_step {S : ℝ} {θ ψ : ScalarPath} {u : VectorPath}
    (ha : 0 < α) (hb : α < 1) (h : Solves α (F+G) S θ u)
    (hp : Passive S (pull G) (fun t => pull (ψ t)) (pullVelocity u)) :
    ∃ C : ℝ, Step C S (pull G) (fun t => pull (θ t)) (fun t => pull (ψ t))
      (pullVelocity u) := by
  obtain ⟨C,_,hK⟩ := K_bound ha hb
  refine ⟨C,hp,?_,(physical ha hb h).bounded⟩
  intro t ht p A hA hAt x
  have he : jet p (K α (pull (θ t))) = K α (jet p (pull (θ t))) :=
    jet_KV ha hb (a := fun _ => pull (θ t)) (reg_pull 1 (θ t) [])
      p (left_mem_Icc.mpr zero_le_one)
  rw [pullVelocity_eq h ht,he]
  exact hK _ A (jet_smooth (smooth_pull _) p).continuous hA hAt x

/-- The constants for the exterior component are uniform over all regular
closed subintervals satisfying the same separation hypothesis. -/
theorem outside_bounds (ha : 0 < α) (hb : α < 1) (hr : 0 < r) (hd : 0 < δ)
    (_hB : 0 ≤ B) (_hT : 0 < T) (k m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : ℝ} {θ : ScalarPath} {u : VectorPath},
      Solves α (F+G) S θ u → S ≤ T → Separated S F G r δ B x₀ u → ∀ {ψ : ScalarPath},
      Passive S (pull G) (fun t => pull (ψ t)) (pullVelocity u) →
      ContinuousOn ψ (Icc 0 S) → ∀ t ∈ Icc 0 S, AtMost k m (pull (ψ t)) C := by
  choose H hH htest using outside_velocity (F := F) (G := G) (x₀ := x₀) (B := B) ha hb hr hd
  obtain ⟨C,hC,hjets⟩ := Outside.all_jets T (datumSize_nonneg ha hb (F+G)) hH
    (pull_bound G) (max B (SchwartzMap.seminorm ℝ 0 0 G)) k m
  refine ⟨C,hC,?_⟩
  intro S θ u h hl hs ψ hp hc
  obtain ⟨_,hstep⟩ := outside_step ha hb h hp
  refine hjets hstep hl ⟨(velocity_bounds ha hb h).2.1,
    fun _ ht => outside_first ha hb h hs hp ht, Dependence.uniform_gauge hc, ?_⟩
  exact fun n _ ht _ hA hAt => htest n h hs hp ht hA hAt

/-- Up to a sign, these are the fixed-point time derivatives of the
exterior jets by `Outside.fixed_deriv`. -/
theorem outside_adv (ha : 0 < α) (hb : α < 1) (hr : 0 < r) (hd : 0 < δ)
    (hB : 0 ≤ B) (hT : 0 < T) (k m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : ℝ} {θ : ScalarPath} {u : VectorPath},
      Solves α (F+G) S θ u → S ≤ T → Separated S F G r δ B x₀ u → ∀ {ψ : ScalarPath},
      Passive S (pull G) (fun t => pull (ψ t)) (pullVelocity u) →
      ContinuousOn ψ (Icc 0 S) → ∀ t ∈ Icc 0 S,
      AtMost k m (PicardJets.adv (pull (ψ t)) (pullVelocity u t)) C := by
  obtain ⟨A,hA,hspace⟩ := outside_bounds (F := F) (G := G) (x₀ := x₀)
    ha hb hr hd hB hT k (m+1)
  obtain ⟨H,hH,htest⟩ := outside_velocity (F := F) (G := G) (x₀ := x₀) (B := B)
    ha hb hr hd m
  refine ⟨2^(m+1) * (A * (H * (1+A))), by positivity, ?_⟩
  intro S θ u h hl hs ψ hp hc t ht
  have hat := hspace h hl hs hp hc t ht
  have hlow : AtMost 0 m (pull (ψ t)) A := fun p hlen x =>
    (mul_le_mul_of_nonneg_right (W_mono (Nat.zero_le k) x) (abs_nonneg _)).trans
      (hat p (Nat.le_succ_of_le hlen) x)
  exact Outside.adv_bound (smooth_pull _) ((physical ha hb h).slice ht) hA
    (by positivity) hat (htest h hs hp ht hA hlow)

/-- Uniform time Lipschitz continuity in every coordinate Schwartz
seminorm, including both endpoints of each regular slab. -/
theorem outside_time (ha : 0 < α) (hb : α < 1) (hr : 0 < r) (hd : 0 < δ)
    (hB : 0 ≤ B) (hT : 0 < T) (k m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : ℝ} {θ : ScalarPath} {u : VectorPath},
      Solves α (F+G) S θ u → S ≤ T → Separated S F G r δ B x₀ u → ∀ {ψ : ScalarPath},
      Passive S (pull G) (fun t => pull (ψ t)) (pullVelocity u) →
      ContinuousOn ψ (Icc 0 S) → ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 S,
      AtMost k m (pull (ψ s - ψ t)) (C * |s-t|) := by
  obtain ⟨C,hC,hadv⟩ := outside_adv (F := F) (G := G) (x₀ := x₀) ha hb hr hd hB hT k m
  refine ⟨C,hC,?_⟩
  intro S θ u h hl hs ψ hp hc s h₁ t h₂
  exact Outside.time_bound hp (hadv h hl hs hp hc) h₁ h₂

end Gsqg.Plane.Local

module

public import Gsqg.JetEnergy
public import Gsqg.PicardJets

@[expose] public section

/-!
# Bounds for families of active and passive fields on a common interval

In ou:local(ii), a uniform budget for the time integral of the active
gradient bounds the inverse flow. This first controls one derivative of
each transported scalar. An induction using the commutator estimate and a
weighted space-time maximum then controls every order on the same slab.
All constants may depend on the order and the fixed time horizon.
-/

noncomputable section
open MeasureTheory Set Module Filter
open scoped ContDiff ENNReal
namespace Gsqg.CommonBounds
open MixedDeriv PicardEnergy PicardJets Transport GradientControl

section Single
variable {α S C A D t : ℝ} {B : ℝ≥0∞} {f g : Field} {θ ψ : Path} {u : Velocity}

/-- An active solution also solves the frozen transport problem with its own input. -/
theorem active_step (h : Solves α f S θ u) : Step α S f θ θ u :=
  ⟨h.positive, h.initial, fun _ ht => (Lifetime.slice h ht).1.continuous, h.smooth,
    h.velocitySmooth, h.periodic, h.velocityPeriodic, h.law, h.transport⟩

theorem lift_initial (k : Step α S g θ ψ u) {m : ℕ}
    (hD : ∀ p : Word, p.length ≤ m → ∀ x ∈ cell, |jet p g x| ≤ D)
    (p : Word) (hp : p.length ≤ m) (x : Point) : |jet p g x| ≤ D := by
  have hg : Periodic g := k.initial ▸ k.periodic 0 (left_mem_Icc.mpr k.positive.le)
  obtain ⟨y,hy,j,rfl⟩ := Quotient.exists_cell x
  rw [jet_periodic hg p]
  exact hD p hp y hy

/-- Uniform Lipschitz control of the passive scalar. The only integrated
quantity is the gradient of the active scalar, including when `ψ = θ`. -/
theorem transported_bound (hC : 0 ≤ C) (hb : Uniqueness.OperatorBound α C)
    (h : Solves α f S θ u) (k : Step α S g θ ψ u)
    (hB : B ≠ ⊤) (hg : (∫⁻ r in Ico 0 S, gradSup (θ r)) ≤ B)
    (hD : 0 ≤ D) (hd : ∀ p : Word, p.length ≤ 1 → ∀ x, |jet p g x| ≤ D)
    (ht : t ∈ Icc 0 S) (x y : Point) :
    ‖ψ t x - ψ t y‖ ≤
      2 * D * (1 + Real.sqrt (2 * Real.exp (4 * (2 * C * B.toReal)))) * ‖x - y‖ := by
  let M := Real.sqrt (2 * Real.exp (4 * (2 * C * B.toReal)))
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have h₀ : SmoothPeriodic g := k.initial ▸ k.slice (left_mem_Icc.mpr k.positive.le)
  have hgrad (z : Point) : ‖fderiv ℝ g z‖ ≤ 2 * D := by
    apply linear_bound
    · simpa only [jet_cons, jet_nil, Basis.finTwoProd_zero, Real.norm_eq_abs] using
        hd [0] le_rfl z
    · simpa only [jet_cons, jet_nil, Basis.finTwoProd_one, Real.norm_eq_abs] using
        hd [1] le_rfl z
  obtain ⟨X,rfl,hX⟩ := exists_trajectory h ht x
  obtain ⟨Y,rfl,hY⟩ := exists_trajectory h ht y
  have hback : ‖X 0 - Y 0‖ ≤ (1 + M) * ‖X t - Y t‖ := by
    rcases ht.1.eq_or_lt with hzero | hpos
    · subst t
      exact le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right hM)
    have hsub : Icc 0 t ⊆ Icc 0 S := Icc_subset_Icc_right ht.2
    have hgt : (∫⁻ r in Ico 0 t, gradSup (θ r)) ≤ B :=
      (lintegral_mono_set (Ico_subset_Ico_right ht.2)).trans hg
    exact (backward_bound hC hb (Lifetime.restrict h hpos ht.2) hB hgt
      (X := X) (Y := Y) (fun r hr => (hX r (hsub hr)).mono hsub)
      (fun r hr => (hY r (hsub hr)).mono hsub)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))
  rw [Picard.step_transported k hX ht, Picard.step_transported k hY ht, mul_assoc (2 * D)]
  exact ((convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => h₀.1.differentiable (by simp) z)
    (fun z _ => hgrad z) (mem_univ (Y 0)) (mem_univ (X 0))).trans
      (mul_le_mul_of_nonneg_left hback (by positivity))

theorem first_order (hC : 0 ≤ C) (hb : Uniqueness.OperatorBound α C)
    (h : Solves α f S θ u) (k : Step α S g θ ψ u)
    (hB : B ≠ ⊤) (hg : (∫⁻ r in Ico 0 S, gradSup (θ r)) ≤ B)
    (hD : 0 ≤ D) (hd : ∀ p : Word, p.length ≤ 1 → ∀ x ∈ cell, |jet p g x| ≤ D)
    (ht : t ∈ Icc 0 S) (p : Word) (hp : p.length ≤ 1) (x : Point) :
    |jet p (ψ t) x| ≤ max D
      (2 * D * (1 + Real.sqrt (2 * Real.exp (4 * (2 * C * B.toReal))))) := by
  cases p with
  | nil =>
    obtain ⟨X,rfl,hX⟩ := exists_trajectory h ht x
    rw [jet_nil, Picard.step_transported k hX ht]
    exact le_trans (lift_initial k hd [] (by simp) (X 0)) (le_max_left ..)
  | cons i p =>
    have he : p = [] := by simpa using hp
    subst p
    have hi : ‖Basis.finTwoProd ℝ i‖ ≤ 1 := by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp
    rw [jet_cons, jet_nil, ← Real.norm_eq_abs]
    exact ((ContinuousLinearMap.unit_le_opNorm _ _ hi).trans
      (norm_fderiv_le_of_lip' ℝ (by positivity) (Eventually.of_forall fun y =>
        transported_bound hC hb h k hB hg hD (lift_initial k hd) ht y x))).trans
      (le_max_right ..)

/-- At a maximum of the weighted top derivative, the transport term
vanishes. Both slots in the commutator now refer to the very same scalar. -/
theorem weighted_active {m : ℕ} (hm : 1 ≤ m)
    (hC : 0 ≤ C) (hb : Uniqueness.OperatorBound α C)
    (h : Solves α f S θ u) (hA : 0 ≤ A)
    (hl : ∀ r ∈ Icc 0 S, ∀ p : Word, p.length ≤ m → ∀ x, |jet p (θ r) x| ≤ A)
    (hD : 0 ≤ D) (hd : ∀ p : Word, p.length ≤ m+1 → ∀ x, |jet p f x| ≤ D) :
    ∀ r ∈ Icc 0 S, ∀ p : Word, p.length ≤ m+1 → ∀ x,
      weighted (2 ^ (m+2) * A * C + 1) θ p r x ≤ D := by
  let b := 2 ^ (m+2) * A * C + 1
  have k := active_step h
  obtain ⟨p,hp,t,ht,x,hmax⟩ := exists_weighted_max (regular_step k) b (m+1)
  suffices htop : weighted b θ p t x ≤ D from
    fun r hr q hq y => (hmax q hq r hr y).trans htop
  by_contra! hgt
  have ht0 : 0 < t := by
    rcases ht.1.eq_or_lt with e | e
    · subst t
      exact False.elim (hgt.not_ge (by simpa [weighted, h.initial] using hd p hp x))
    · exact e
  have hpos : 0 < |jet p (θ t) x| :=
    pos_of_mul_pos_left (hD.trans_lt hgt) (Real.exp_pos _).le
  have hnow (q : Word) (hq : q.length ≤ m+1) (y : Point) :
      |jet q (θ t) y| ≤ |jet p (θ t) x| :=
    le_of_mul_le_mul_right (hmax q hq t ht y) (Real.exp_pos _)
  obtain ⟨hspace, htime⟩ := maximum_rate (B := b) (x := x)
    ((regular_step k).jet_reg p) ht ht0 (hmax p hp)
  have hcom := commutator_bound hm hA hpos.le hC hb (k.slice ht) (k.slice ht)
    (velocity_slice h ht) (h.velocityPeriodic t ht) (h.law t ht)
    (hl t ht) (hl t ht) hnow hnow p hp x
  have hzero : adv (jet p (θ t)) (u t) x = 0 := by
    unfold adv
    rw [hspace]
    rfl
  rw [hzero, sub_zero] at hcom
  unfold b at htime
  rw [time_equation k ht, Pi.neg_apply, abs_neg, add_mul, one_mul] at htime
  exact (not_le_of_gt (lt_add_of_pos_right _ hpos)) (htime.trans hcom)


end Single

section Family

variable {ι : Type*} {α S C : ℝ} {B : ℝ≥0∞} {f g : ι → Field}
    {θ ψ : ι → Path} {u : ι → Velocity}

/-- The constants for the initial derivatives are independent of the
family member. Only a fundamental cell is needed. -/
def InitialBounds (f : ι → Field) : Prop :=
  ∀ m : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ i (p : List (Fin 2)), p.length ≤ m →
    ∀ x ∈ cell, |jet p (f i) x| ≤ A

/-- Both scalars have all spatial jets bounded at once on the full closed
time interval. A single constant bounds both at each given order. -/
theorem pair_jets (hC : 0 ≤ C) (hb : Uniqueness.OperatorBound α C)
    (h : ∀ i, Solves α (f i) S (θ i) (u i))
    (hB : B ≠ ⊤) (hg : ∀ i, (∫⁻ t in Ico 0 S, gradSup (θ i t)) ≤ B)
    (h0 : InitialBounds f)
    (k : ∀ i, Step α S (g i) (θ i) (ψ i) (u i)) (k0 : InitialBounds g) (m : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ i t, t ∈ Icc 0 S → ∀ p : Word, p.length ≤ m → ∀ x,
      |jet p (θ i t) x| ≤ A ∧ |jet p (ψ i t) x| ≤ A := by
  have init (n : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ i (p : Word), p.length ≤ n → ∀ x ∈ cell,
      |jet p (f i) x| ≤ D ∧ |jet p (g i) x| ≤ D := by
    obtain ⟨D,hD,hd⟩ := h0 n
    obtain ⟨E,_,he⟩ := k0 n
    exact ⟨max D E, hD.trans (le_max_left ..), fun i p hp x hx =>
      ⟨(hd i p hp x hx).trans (le_max_left ..), (he i p hp x hx).trans (le_max_right ..)⟩⟩
  have first (n : ℕ) (hn : n ≤ 1) :
      ∃ A : ℝ, 0 ≤ A ∧ ∀ i t, t ∈ Icc 0 S → ∀ p : Word, p.length ≤ n → ∀ x,
        |jet p (θ i t) x| ≤ A ∧ |jet p (ψ i t) x| ≤ A := by
    obtain ⟨D,hD,hd⟩ := init 1
    refine ⟨max D (2 * D * (1 + Real.sqrt (2 * Real.exp (4 * (2 * C * B.toReal))))),
      hD.trans (le_max_left ..), fun i t ht p hp x => ?_⟩
    exact ⟨first_order hC hb (h i) (active_step (h i)) hB (hg i) hD
      (fun q hq y hy => (hd i q hq y hy).1) ht p (hp.trans hn) x,
      first_order hC hb (h i) (k i) hB (hg i) hD
      (fun q hq y hy => (hd i q hq y hy).2) ht p (hp.trans hn) x⟩
  induction m with
  | zero => exact first 0 zero_le_one
  | succ m ih =>
    rcases m.eq_zero_or_pos with rfl | hm
    · exact first 1 le_rfl
    obtain ⟨A,hA,ha⟩ := ih
    obtain ⟨D,hD,hd⟩ := init (m+1)
    let b := 2 ^ (m+2) * A * C + 1
    have hbn : 0 ≤ b := by unfold b; positivity
    refine ⟨D * Real.exp (b * S), by positivity, fun i t ht p hp x => ?_⟩
    have ha₁ (r) (hr : r ∈ Icc 0 S) (q : Word) (hq : q.length ≤ m) (y) :=
      (ha i r hr q hq y).1
    have ha₂ (r) (hr : r ∈ Icc 0 S) (q : Word) (hq : q.length ≤ m) (y) :=
      (ha i r hr q hq y).2
    have hw := weighted_active hm hC hb (h i) hA ha₁ hD
      (lift_initial (active_step (h i)) (fun q hq y hy => (hd i q hq y hy).1))
    have hw' := weighted_step hm hC hb (k i) (fun _ hr => Lifetime.slice (h i) hr)
      hA ha₁ ha₂ hD (lift_initial (k i) (fun q hq y hy => (hd i q hq y hy).2)) rfl hw
    have unweight (v : Path) (hv : weighted b v p t x ≤ D) :
        |jet p (v t) x| ≤ D * Real.exp (b * S) := by
      rw [weighted, neg_mul, Real.exp_neg, ← div_eq_mul_inv] at hv
      exact ((div_le_iff₀ (Real.exp_pos _)).mp hv).trans
        (mul_le_mul_of_nonneg_left (Real.exp_monotone (mul_le_mul_of_nonneg_left ht.2 hbn)) hD)
    exact ⟨unweight _ (hw t ht p hp x), unweight _ (hw' t ht p hp x)⟩

theorem uniform_jets (hC : 0 ≤ C) (hb : Uniqueness.OperatorBound α C)
    (h : ∀ i, Solves α (f i) S (θ i) (u i))
    (hB : B ≠ ⊤) (hg : ∀ i, (∫⁻ t in Ico 0 S, gradSup (θ i t)) ≤ B)
    (h0 : InitialBounds f) (m : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ i t, t ∈ Icc 0 S → ∀ p : Word, p.length ≤ m →
      ∀ x, |jet p (θ i t) x| ≤ A := by
  obtain ⟨A,hA,ha⟩ := pair_jets hC hb h hB hg h0 (fun i => active_step (h i)) h0 m
  exact ⟨A,hA, fun i t ht p hp x => (ha i t ht p hp x).1⟩

theorem uniform_energy (hC : 0 ≤ C) (hb : Uniqueness.OperatorBound α C)
    (h : ∀ i, Solves α (f i) S (θ i) (u i))
    (hB : B ≠ ⊤) (hg : ∀ i, (∫⁻ t in Ico 0 S, gradSup (θ i t)) ≤ B)
    (h0 : InitialBounds f) (m : ℕ) :
    ∃ A : ℝ, ∀ i t, t ∈ Icc 0 S → SobolevEmbedding.energy m (θ i t) ≤ A := by
  obtain ⟨A,_,ha⟩ := uniform_jets hC hb h hB hg h0 m
  exact ⟨3 ^ m * A ^ 2, fun i t ht => JetEnergy.energy_le (Lifetime.slice (h i) ht) m
    (fun p hp x _ => ha i t ht p hp x)⟩

theorem passive_energy (hC : 0 ≤ C) (hb : Uniqueness.OperatorBound α C)
    (h : ∀ i, Solves α (f i) S (θ i) (u i))
    (hB : B ≠ ⊤) (hg : ∀ i, (∫⁻ t in Ico 0 S, gradSup (θ i t)) ≤ B)
    (h0 : InitialBounds f)
    (k : ∀ i, Step α S (g i) (θ i) (ψ i) (u i)) (k0 : InitialBounds g) (m : ℕ) :
    ∃ A : ℝ, ∀ i t, t ∈ Icc 0 S → SobolevEmbedding.energy m (ψ i t) ≤ A := by
  obtain ⟨A,_,ha⟩ := pair_jets hC hb h hB hg h0 k k0 m
  exact ⟨3 ^ m * A ^ 2, fun i t ht => JetEnergy.energy_le ((k i).slice ht) m
    (fun p hp x _ => (ha i t ht p hp x).2)⟩

end Family
end Gsqg.CommonBounds

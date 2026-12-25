module

public import Gsqg.GraphDissipation

@[expose] public section

/-!
# Polynomial propagation for the actual frequency band of Lemma 4.2(a)

The cost of the singular kernel at small frequency is bounded using the lower
cutoff for k and the terminal lower bound for λ from Lemma 2.11. The exponent
does not depend on the time interval, frequency or choice of terminal hyperplane.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped NNReal
open Gsqg.Weighted (Front Pair H)
open Gsqg.GraphInitial (diagonal)
open Gsqg.Indefinite (energy bracket flat)

namespace Gsqg.EvolutionGrowth

/-- Threshold depending only on the kernel constants at the given α. -/
def threshold (α : ℝ) := max 5 (max (WeightedBlock.D₀ α) (FrozenKernel.g α))

/-- Exponent of N in the proof of Lemma 4.2. -/
def exponent (d : ℕ) := d + (d + 2)

/-- Polynomial bounds on κ, κ⁻¹ and B together with the order and regularity
conditions from (Λ1). Only the derivative of B needs a quantitative bound here. -/
structure Regime (α Q a b : ℝ) (d : ℕ) (κ B : ℝ → ℝ) : Prop where
  ab : a ≤ b
  large : threshold α ≤ Q
  pos : ∀ t ∈ Icc a b, 0 < κ t
  B_nonneg : ∀ t ∈ Icc a b, 0 ≤ B t
  upper : ∀ t ∈ Icc a b, κ t ≤ Q ^ d
  lower : ∀ t ∈ Icc a b, (κ t)⁻¹ ≤ Q ^ d
  B_upper : ∀ t ∈ Icc a b, B t ≤ Q ^ d
  lipκ : ∃ K, LipschitzOnWith K κ (Icc a b)
  lipB : ∃ K, LipschitzOnWith K B (Icc a b)
  antiκ : AntitoneOn κ (Icc a b)
  antiB : AntitoneOn B (Icc a b)
  dB : ∀ᵐ t ∂volume.restrict (Ioo a b), deriv B t ≤ -(1/Q^3)

section Generic
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

local instance : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V

private theorem abs_energy {D : V →L[ℝ] V} {N : ℝ} (hD : ‖D‖ ≤ N) (x : V) :
    |energy D x| ≤ N * ‖x‖^2 := by
  calc
    _ ≤ ‖x‖ * ‖D x‖ := abs_real_inner_le_norm x (D x)
    _ ≤ ‖x‖ * (N * ‖x‖) := mul_le_mul_of_nonneg_left (D.le_of_opNorm_le hD x) (norm_nonneg _)
    _ = _ := by ring

private theorem zero_solves (J : Indefinite.Exchange V) (κ : ℝ → ℝ)
    (L : ℝ → V →L[ℝ] V) (a b : ℝ) :
    Indefinite.Solves J κ L (fun _ => 0) a b := by
  intro t _
  simpa [Indefinite.velocity] using hasDerivWithinAt_const t (Icc a b) (0 : V)

end Generic

namespace Regime
variable {α Q a b : ℝ} {d : ℕ} {κ B : ℝ → ℝ} (h : Regime α Q a b d κ B)

include h in
theorem q : 2 ≤ Q := (by norm_num : (2 : ℝ) ≤ 5).trans ((le_max_left _ _).trans h.large)

include h in
theorem N : 1 ≤ Q ^ exponent d := one_le_pow₀ (one_le_two.trans h.q)

include h in
theorem restrict {s t : ℝ} (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    Regime α Q s t d κ B := by
  have hi := Icc_subset_Icc has htb
  obtain ⟨M,hM⟩ := h.lipκ
  obtain ⟨L,hL⟩ := h.lipB
  exact ⟨hst, h.large, fun u hu => h.pos u (hi hu), fun u hu => h.B_nonneg u (hi hu),
    fun u hu => h.upper u (hi hu), fun u hu => h.lower u (hi hu),
    fun u hu => h.B_upper u (hi hu), ⟨M,hM.mono hi⟩, ⟨L,hL.mono hi⟩,
    h.antiκ.mono hi, h.antiB.mono hi,
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo has htb) h.dB⟩

/-- Obtain the regime on [s₀,0] directly from the band in Lemma 4.2,
the value bound in (Λ1), and the lower bound c for the terminal frequency.
The constants CΛ and C₁ may be rounded up independently. -/
theorem of_band {c k CΛ C₁ : ℝ} {m n : ℕ} {lam : ℝ → ℝ} {M L : ℝ≥0}
    (ha : a ≤ 0) (hQ : threshold α ≤ Q) (hc : 0 < c) (hcQ : c⁻¹ ≤ Q)
    (hlam : c ≤ lam 0) (hm : CΛ ≤ m) (hn : C₁ ≤ n)
    (hk : Q ^ (-C₁) ≤ k) (hk' : k ≤ 7/2)
    (hB : ∀ t ∈ Icc a 0, 0 ≤ B t)
    (hub : ∀ t ∈ Icc a 0, lam t + B t ≤ Q ^ CΛ)
    (hlamL : LipschitzOnWith M lam (Icc a 0)) (hBL : LipschitzOnWith L B (Icc a 0))
    (hlamm : AntitoneOn lam (Icc a 0)) (hBm : AntitoneOn B (Icc a 0))
    (hB' : ∀ᵐ t ∂volume.restrict (Ioo a 0), deriv B t ≤ -(1/Q^3)) :
    Regime α Q a 0 (max m n + 1) (fun t => lam t * k) B := by
  have h5 : 5 ≤ Q := (le_max_left _ _).trans hQ
  have h1 : 1 ≤ Q := by linarith
  have hq : 0 < Q := by linarith
  have hkp : 0 < k := lt_of_lt_of_le (Real.rpow_pos_of_pos hq _) hk
  have hc' (t : ℝ) (ht : t ∈ Icc a 0) : c ≤ lam t :=
    hlam.trans (hlamm ht (right_mem_Icc.mpr ha) ht.2)
  have hu (t : ℝ) (ht : t ∈ Icc a 0) : lam t + B t ≤ Q ^ max m n := by
    refine (hub t ht).trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1
      (hm.trans (Nat.cast_le.mpr (le_max_left _ _)))
  have hki : k⁻¹ ≤ Q ^ max m n := by
    rw [Real.rpow_neg hq.le] at hk
    have hi := one_div_le_one_div_of_le (inv_pos.mpr (Real.rpow_pos_of_pos hq _)) hk
    rw [one_div, one_div, inv_inv] at hi
    refine hi.trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1
      (hn.trans (Nat.cast_le.mpr (le_max_right _ _)))
  refine ⟨ha,hQ,fun t ht => mul_pos (hc.trans_le (hc' t ht)) hkp,hB,?_,?_,?_,?_,
    ⟨L,hBL⟩,fun s hs t ht hst => mul_le_mul_of_nonneg_right (hlamm hs ht hst) hkp.le,
    hBm,hB'⟩
  · intro t ht
    rw [pow_succ]
    exact mul_le_mul (by linarith [hu t ht, hB t ht]) (by linarith) hkp.le (by positivity)
  · intro t ht
    rw [mul_inv, pow_succ, mul_comm (lam t)⁻¹]
    exact mul_le_mul hki ((inv_anti₀ hc (hc' t ht)).trans hcQ)
      (inv_nonneg.mpr (hc.trans_le (hc' t ht)).le) (by positivity)
  · intro t ht
    exact le_trans (by linarith [hc' t ht, hu t ht] : B t ≤ Q ^ max m n)
      (pow_le_pow_right₀ h1 (Nat.le_succ _))
  · exact ⟨_, ((ContinuousLinearMap.id ℝ ℝ).smulRight k).lipschitzWith
      |>.comp_lipschitzOnWith hlamL⟩

/-- In (Λ1) even an a.e. value bound suffices. Extend it to both
endpoints by continuity on the closed interval. -/
theorem of_Lambda1 {c k CΛ C₁ : ℝ} {lam : ℝ → ℝ} {M L : ℝ≥0}
    (ha : a < 0) (hQ : threshold α ≤ Q) (hc : 0 < c) (hcQ : c⁻¹ ≤ Q)
    (hlam : c ≤ lam 0) (hk : Q ^ (-C₁) ≤ k) (hk' : k ≤ 7/2)
    (hB : ∀ t ∈ Icc a 0, 0 ≤ B t)
    (hlamL : LipschitzOnWith M lam (Icc a 0)) (hBL : LipschitzOnWith L B (Icc a 0))
    (hlamm : AntitoneOn lam (Icc a 0)) (hBm : AntitoneOn B (Icc a 0))
    (hae : ∀ᵐ t ∂volume.restrict (Ioo a 0),
      lam t + B t + |deriv lam t| + |deriv B t| ≤ Q ^ CΛ ∧ 1/Q^3 ≤ -deriv B t) :
    Regime α Q a 0 (max ⌈CΛ⌉₊ ⌈C₁⌉₊ + 1) (fun t => lam t * k) B := by
  refine of_band ha.le hQ hc hcQ hlam (Nat.le_ceil CΛ) (Nat.le_ceil C₁) hk hk' hB
    ?_ hlamL hBL hlamm hBm ?_
  · have hh : (fun t => max (lam t + B t) (Q ^ CΛ)) =ᵐ[volume.restrict (Icc a 0)]
        (fun _ => Q ^ CΛ) := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      filter_upwards [hae] with t ht
      exact max_eq_right (by linarith [ht.1,abs_nonneg (deriv lam t),abs_nonneg (deriv B t)])
    have hcl : Icc a 0 ⊆ closure (interior (Icc a 0)) := by
      rw [interior_Icc, closure_Ioo ha.ne]
    have he := Measure.eqOn_of_ae_eq hh
      ((hlamL.continuousOn.add hBL.continuousOn).sup continuousOn_const) continuousOn_const hcl
    exact fun t ht => max_eq_right_iff.mp (he ht)
  · filter_upwards [hae] with t ht
    linarith [ht.2]

include h in
/-- The singular factor κ^(α−1) costs at most one power of the inverse cutoff. -/
theorem singular (hα : 0 < α) (h1 : α < 1) (t : ℝ) (ht : t ∈ Icc a b) :
    κ t ^ (α-1) ≤ Q ^ d := by
  have hk := (h.pos t ht).le
  rw [show α - 1 = -(1-α) by ring, Real.rpow_neg hk, ← Real.inv_rpow hk]
  exact (Real.rpow_le_rpow (inv_nonneg.mpr hk) (h.lower t ht) (sub_nonneg.mpr h1.le)).trans
    (Real.rpow_le_self_of_one_le (one_le_pow₀ (one_le_two.trans h.q)) (by linarith))

include h in
theorem scalar_bound (hα : 0 < α) (h1 : α < 1) (t : ℝ) (ht : t ∈ Icc a b) :
    5/4 * B t + WeightedBlock.D₀ α + 2 * (FrozenKernel.g α * κ t ^ (α-1)) ≤
      Q ^ (d + 2) := by
  have h5 : 5 ≤ Q := (le_max_left _ _).trans h.large
  have hq : 0 < Q := by linarith
  have h1q : 1 ≤ Q := by linarith
  have hD : WeightedBlock.D₀ α ≤ Q :=
    (le_max_left _ _).trans ((le_max_right _ _).trans h.large)
  have hg : FrozenKernel.g α ≤ Q :=
    (le_max_right _ _).trans ((le_max_right _ _).trans h.large)
  have hx : 0 ≤ Q ^ d := by positivity
  have hB := (h.B_upper t ht).trans (le_mul_of_one_le_left hx h1q)
  have hD' := hD.trans (le_mul_of_one_le_right hq.le (one_le_pow₀ (n := d) h1q))
  have hg' := mul_le_mul hg (h.singular hα h1 t ht)
    (Real.rpow_nonneg (h.pos t ht).le _) hq.le
  calc
    _ ≤ 5 * (Q * Q ^ d) := by linarith [mul_nonneg hq.le hx]
    _ ≤ Q * (Q * Q ^ d) := mul_le_mul_of_nonneg_right h5 (by positivity)
    _ = _ := by rw [pow_add]; ring

variable (F : Front) (hα : 0 < α) (h1 : α < 1)

include h

theorem diagonal_lipschitz :
    ∃ M, LipschitzOnWith M (fun t => diagonal F hα h1 (κ t) (B t)) (Icc a b) := by
  obtain ⟨_, hk⟩ := h.lipκ
  obtain ⟨_, hB⟩ := h.lipB
  exact GraphDissipation.diagonal_lipschitz F hα h1 h.pos hk hB

theorem diagonal_symmetric :
    ∀ t ∈ Icc a b, Indefinite.Symmetric (diagonal F hα h1 (κ t) (B t)) :=
  fun t ht => GraphInitial.diagonal_symmetric F hα h1 (h.pos t ht) (h.B_nonneg t ht)

theorem decreasing :
    Indefinite.Decreasing (fun t => diagonal F hα h1 (κ t) (B t)) a b (1/(2*Q^3)) :=
  GraphDissipation.decreasing F hα h1 (zero_lt_two.trans_le h.q)
    h.pos h.antiκ h.antiB h.dB

theorem diagonal_bound :
    ∀ t ∈ Icc a b, ‖diagonal F hα h1 (κ t) (B t)‖ ≤ Q ^ exponent d := by
  intro t ht
  exact ((GraphDissipation.diagonal_bound F hα h1 (h.pos t ht)
    (h.B_nonneg t ht)).trans (h.scalar_bound hα h1 t ht)).trans
    (pow_le_pow_right₀ (one_le_two.trans h.q) (Nat.le_add_left _ _))

theorem generator_bound :
    ∀ t ∈ Icc a b, ∀ x, ‖GraphEnergy.generator F hα h1 (κ t) (B t) x‖ ≤
      Q ^ exponent d * ‖x‖ := by
  intro t ht x
  have hq := zero_lt_two.trans_le h.q
  refine (GraphDissipation.generator_bound F hα h1 (h.pos t ht) (h.B_nonneg t ht) x).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [exponent, pow_add]
  exact (mul_le_mul_of_nonneg_left (h.scalar_bound hα h1 t ht) (h.pos t ht).le).trans
    (mul_le_mul_of_nonneg_right (h.upper t ht) (by positivity))

theorem velocity_bound :
    ∀ t ∈ Icc a b, ∀ x, ‖Indefinite.velocity (flat (H F))
      (κ t) (diagonal F hα h1 (κ t) (B t)) x‖ ≤ Q ^ exponent d * ‖x‖ :=
  GraphInitial.velocity_bound h.pos h.B_nonneg (h.generator_bound F hα h1)

/-- The same N controls the absolute value of the quadratic form. -/
theorem energy_bound (t : ℝ) (ht : t ∈ Icc a b) (x : Pair F) :
    |energy (diagonal F hα h1 (κ t) (B t)) x| ≤ Q ^ exponent d * ‖x‖^2 := by
  exact abs_energy (h.diagonal_bound F hα h1 t ht) x

/-- Prescribed data at any point of the interval determine a unique homogeneous solution. -/
theorem propagator {s : ℝ} (hs : s ∈ Icc a b) (x : Pair F) :
    ∃ X, Indefinite.Solves (flat (H F)) κ
      (fun t => diagonal F hα h1 (κ t) (B t)) X a b ∧ X s = x ∧
      ∀ Y, Indefinite.Solves (flat (H F)) κ
        (fun t => diagonal F hα h1 (κ t) (B t)) Y a b → Y s = x → EqOn X Y (Icc a b) := by
  obtain ⟨_, hL⟩ := h.diagonal_lipschitz F hα h1
  obtain ⟨_, hk⟩ := h.lipκ
  exact Indefinite.solution_exists_unique _ (zero_le_one.trans h.N)
    hk.continuousOn hL.continuousOn (h.velocity_bound F hα h1) hs x

variable {F hα h1} {X Y : ℝ → Pair F}

/-- Lemma 4.2(a), accessed on the full interval or by restriction. Initial
orthogonality alone suffices. No nonzero or null assumption is needed for Y
in this part of the estimate. -/
theorem growth
    (hX : Indefinite.Solves (flat (H F)) κ (fun t => diagonal F hα h1 (κ t) (B t)) X a b)
    (hY : Indefinite.Solves (flat (H F)) κ (fun t => diagonal F hα h1 (κ t) (B t)) Y a b)
    (hterm : ∀ x, bracket (flat (H F)) (Y b) x = 0 →
      0 ≤ energy (diagonal F hα h1 (κ b) (B b)) x)
    (horth : bracket (flat (H F)) (Y a) (X a) = 0) :
    (∀ t ∈ Icc a b, 0 ≤ energy (diagonal F hα h1 (κ t) (B t)) (X t)) ∧
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      ‖X t‖ ≤ Q ^ (exponent d + 3) * ‖X s‖ := by
  obtain ⟨_, hL⟩ := h.diagonal_lipschitz F hα h1
  rw [pow_add]
  exact Indefinite.homogeneous_bound _ h.ab h.q h.N hL
    (h.diagonal_symmetric F hα h1) (h.diagonal_bound F hα h1)
    (h.velocity_bound F hα h1) (h.decreasing F hα h1) hX hY hterm horth

/-- The chosen normal has the same propagation bound as the solutions it annihilates. -/
theorem normal_growth
    (hY : Indefinite.Solves (flat (H F)) κ (fun t => diagonal F hα h1 (κ t) (B t)) Y a b)
    (hnull : bracket (flat (H F)) (Y b) (Y b) = 0)
    (hterm : ∀ x, bracket (flat (H F)) (Y b) x = 0 →
      0 ≤ energy (diagonal F hα h1 (κ b) (B b)) x) :
    (∀ t ∈ Icc a b, 0 ≤ energy (diagonal F hα h1 (κ t) (B t)) (Y t)) ∧
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      ‖Y t‖ ≤ Q ^ (exponent d + 3) * ‖Y s‖ :=
  h.growth hY hY hterm ((Indefinite.bracket_constant _ (h.diagonal_symmetric F hα h1)
    hY hY b (right_mem_Icc.mpr h.ab)).symm.trans hnull)

/-- The terminal normal at each earlier time is still nonzero and null
and defines a nonnegative energy hyperplane for the new endpoint. -/
theorem earlier
    (hY : Indefinite.Solves (flat (H F)) κ (fun t => diagonal F hα h1 (κ t) (B t)) Y a b)
    (hne : Y b ≠ 0) (hnull : bracket (flat (H F)) (Y b) (Y b) = 0)
    (hterm : ∀ x, bracket (flat (H F)) (Y b) x = 0 →
      0 ≤ energy (diagonal F hα h1 (κ b) (B b)) x)
    (s : ℝ) (hs : s ∈ Icc a b) :
    Y s ≠ 0 ∧ bracket (flat (H F)) (Y s) (Y s) = 0 ∧
      ∀ x, bracket (flat (H F)) (Y s) x = 0 →
        0 ≤ energy (diagonal F hα h1 (κ s) (B s)) x := by
  obtain ⟨_, hL⟩ := h.diagonal_lipschitz F hα h1
  obtain ⟨_, hk⟩ := h.lipκ
  have hq := zero_lt_two.trans_le h.q
  exact Indefinite.transport_hyperplane _ (by positivity : 0 ≤ 1/(2*Q^3))
    (zero_le_one.trans h.N) hL hk.continuousOn (h.diagonal_symmetric F hα h1)
    (h.decreasing F hα h1) (h.velocity_bound F hα h1) hY hne hnull hterm s hs

/-- If the terminal form is nonnegative, no scalar condition is needed at all. -/
theorem full_growth
    (hX : Indefinite.Solves (flat (H F)) κ (fun t => diagonal F hα h1 (κ t) (B t)) X a b)
    (hterm : ∀ x, 0 ≤ energy (diagonal F hα h1 (κ b) (B b)) x) :
    (∀ t ∈ Icc a b, 0 ≤ energy (diagonal F hα h1 (κ t) (B t)) (X t)) ∧
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      ‖X t‖ ≤ Q ^ (exponent d + 3) * ‖X s‖ := by
  have hzero : Indefinite.Solves (flat (H F)) κ
      (fun t => diagonal F hα h1 (κ t) (B t)) (fun _ => 0) a b := by
    exact zero_solves _ _ _ _ _
  exact h.growth hX hzero (fun x _ => hterm x) (by simp [bracket])

/-- In the zero-source case the absolutely continuous formulation of
(ev:eq) and the one-sided differentiable formulation agree, including
for a singleton interval. The proof uses uniqueness with the terminal
value held fixed, without assuming pointwise differentiability of X. -/
theorem solves_iff :
    GraphExistence.Solves (fun t => GraphEnergy.generator F hα h1 (κ t) (B t))
      (fun _ => 0) a b b (X b) X ↔
    Indefinite.Solves (flat (H F)) κ (fun t => diagonal F hα h1 (κ t) (B t)) X a b := by
  obtain ⟨_,hk⟩ := h.lipκ
  obtain ⟨_,hB⟩ := h.lipB
  have hA := GraphEnergy.generator_continuousOn F hα h1 h.pos hk.continuousOn
    h.B_nonneg hB.continuousOn
  have hb := right_mem_Icc.mpr h.ab
  have hg : IntervalIntegrable (fun _ => (0 : Pair F)) volume a b := intervalIntegrable_const
  have convert (Y : ℝ → Pair F)
      (hY : Indefinite.Solves (flat (H F)) κ (fun t => diagonal F hα h1 (κ t) (B t)) Y a b) :
      GraphExistence.Solves (fun t => GraphEnergy.generator F hα h1 (κ t) (B t))
        (fun _ => 0) a b b (Y b) Y := by
    rcases h.ab.eq_or_lt with he|hlt
    · apply (GraphExistence.solves_iff_mild hA hg hb).mpr
      constructor
      · rw [he, Icc_self]
        exact continuousOn_singleton Y b
      · intro t ht
        rw [show t = b by exact le_antisymm ht.2 (he ▸ ht.1)]
        simp
    · exact GraphInitial.energy_strong h.pos h.B_nonneg (h.generator_bound F hα h1)
        hY hlt (zero_le_one.trans h.N)
  refine ⟨fun hX => ?_, convert X⟩
  obtain ⟨Y,hY,he,_⟩ := h.propagator F hα h1 hb (X b)
  have hy := convert Y hY
  rw [he] at hy
  obtain ⟨Z,_,hu⟩ := GraphExistence.strong_exists_unique hA hg hb (X b)
  have heq := (hu X hX).symm.trans (hu Y hy)
  intro t ht
  exact ((hY t ht).congr_of_mem (fun _ hu => heq hu) ht).congr_deriv
    (by rw [heq ht])

/-- Lemma 4.2(a) in the absolutely continuous convention of (ev:eq).
Only Y needs to be defined all the way back to a. X can start at s₁, and
the same exponent works for every choice of s₁ and s₂. -/
theorem ev_hyp_a {s₁ : ℝ} (hs₁ : s₁ ∈ Icc a b)
    (hX : GraphExistence.Solves (fun t => GraphEnergy.generator F hα h1 (κ t) (B t))
      (fun _ => 0) s₁ b b (X b) X)
    (hY : GraphExistence.Solves (fun t => GraphEnergy.generator F hα h1 (κ t) (B t))
      (fun _ => 0) a b b (Y b) Y)
    (hterm : ∀ x, bracket (flat (H F)) (Y b) x = 0 →
      0 ≤ energy (diagonal F hα h1 (κ b) (B b)) x)
    (horth : bracket (flat (H F)) (Y s₁) (X s₁) = 0) :
    (∀ t ∈ Icc s₁ b, 0 ≤ energy (diagonal F hα h1 (κ t) (B t)) (X t)) ∧
    ∀ s₂ ∈ Icc s₁ b, ‖X s₂‖ ≤ Q ^ (exponent d + 3) * ‖X s₁‖ := by
  have hr := h.restrict hs₁.1 hs₁.2 le_rfl
  have hy := Indefinite.restrict_solution _ hs₁.1 le_rfl (h.solves_iff.mp hY)
  have hx := hr.growth (hr.solves_iff.mp hX) hy hterm horth
  exact ⟨hx.1,fun s₂ hs₂ => hx.2 s₁ (left_mem_Icc.mpr hs₁.2) s₂ hs₂ hs₂.1⟩

end Regime
end Gsqg.EvolutionGrowth

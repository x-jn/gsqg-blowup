module

public import Gsqg.WeightedGroup
public import Gsqg.EvolutionGrowth
public import Gsqg.GraphInitial
public import Gsqg.CriticalBand
public import Gsqg.ModeScale

@[expose] public section

/-!
# Terminal hyperplanes and forced evolution in ev:hyp

We verify both terminal vectors used in ev:sel and the full-space endpoint
at or above the critical frequency. The proof for the decaying mode slides
along that mode until the first component is orthogonal to the profile.
The energy is unchanged on the prescribed hyperplane under this operation.
-/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
namespace Gsqg.HyperplaneGrowth

open Weighted (Front Pair H profile)
open WeightedBlock
open GraphInitial (diagonal)
open Indefinite (bracket energy flat)

variable {F : Front}

section Terminal

/-- The three terminal hypotheses in ev:hyp, in the physical pair space. -/
structure Terminal (F : Front) {α : ℝ} (hα : 0 < α) (h1 : α < 1)
    (k B : ℝ) (y : Pair F) : Prop where
  ne : y ≠ 0
  null : bracket (flat (H F)) y y = 0
  nonneg : ∀ x, bracket (flat (H F)) y x = 0 → 0 ≤ energy (diagonal F hα h1 k B) x

/-- A null vector solving the generalized eigenvalue relation can be
subtracted with any complex coefficient on its bracket hyperplane. -/
theorem energy_slide {L : Pair F →L[ℝ] Pair F} {x y : Pair F} {z : ℂ}
    (hs : Indefinite.Symmetric L) (he : L y = z • (flat (H F)).op y)
    (hn : bracket (flat (H F)) y y = 0) (hx : bracket (flat (H F)) y x = 0) (c : ℂ) :
    energy L (x - c • y) = energy L x := by
  have ho (u : Pair F) (hu : bracket (flat (H F)) y u = 0) :
      ⟪L y, u⟫_ℂ = 0 := by
    rw [he, inner_smul_left, show ⟪(flat (H F)).op y,u⟫_ℂ = 0 from hu, mul_zero]
  have ht : ⟪L x,y⟫_ℂ = 0 :=
    inner_eq_zero_symm.mp ((hs y x).symm.trans (ho x hx))
  change (⟪x - c • y,L (x - c • y)⟫_ℂ).re = (⟪x,L x⟫_ℂ).re
  have hs' (u v : Pair F) : ⟪L u,v⟫_ℂ = ⟪u,L v⟫_ℂ := hs u v
  rw [inner_sub_left, inner_smul_left, ← hs' x, ← hs' y, inner_sub_right, inner_sub_right,
    inner_smul_right, inner_smul_right, ho x hx, ho y hn, ht, hs' x x]
  simp

variable (F) (r : Regime)

theorem energy_physical (x : Pair F) :
    energy (diagonal F r.hα r.h1 r.κ r.B) x =
    Coercivity.form (D F (physical r)) x.fst + Coercivity.form (K F (physical r)) x.snd := by
  rw [GraphInitial.diagonal_eq F r, energy, real_inner_eq_re_inner ℂ,
    WithLp.prod_inner_apply, map_add]
  rfl

theorem second_nonneg (h : CriticalBand.Thin r.α F) (q : H F) :
    0 ≤ Coercivity.form (K F (physical r)) q := by
  obtain ⟨_,_,_,_,hu⟩ := uniform_bounds r.hα r.h1
  have hb := hu F (h.small r.hα r.h1) r rfl
  exact (mul_nonneg (mul_pos hb.hc (θ_pos _)).le (sq_nonneg _)).trans (K_lower F _ hb q)

/-- The endpoint used on the nonnegative side, including equality at
the spectral crossing. -/
theorem full_terminal (h : CriticalBand.Thin r.α F) (hm : 0 ≤ m F (physical r))
    (x : Pair F) : 0 ≤ energy (diagonal F r.hα r.h1 r.κ r.B) x := by
  rw [energy_physical]
  exact add_nonneg ((mul_nonneg hm (sq_nonneg _)).trans
    (CriticalBand.inf_form (Weighted.unit F) (D_sa F (physical r)) x.fst))
    (second_nonneg F r h x.snd)

/-- At a joining time below the threshold we use (0,iv) for a unit
ground vector v of D. Only its orthogonal complement enters the estimate. -/
theorem ground_terminal (h : CriticalBand.Thin r.α F) (hm : m F (physical r) < 0)
    (v : H F) (hn : ‖v‖ = 1) (he : D F (physical r) v = (m F (physical r) : ℂ) • v) :
    Terminal F r.hα r.h1 r.κ r.B (WithLp.toLp 2 (0,Complex.I • v)) := by
  constructor
  · intro hy
    have he' : Complex.I • v = 0 := congrArg (fun x : Pair F => x.snd) hy
    have h0 := congrArg norm he'
    simp [norm_smul,hn] at h0
  · rw [Indefinite.bracket_pair]
    change ⟪(0 : H F), Complex.I • v⟫_ℂ + ⟪Complex.I • v, (0 : H F)⟫_ℂ = 0
    simp
  · intro x hx
    rw [Indefinite.bracket_pair] at hx
    change ⟪(0 : H F),x.snd⟫_ℂ + ⟪Complex.I • v,x.fst⟫_ℂ = 0 at hx
    rw [inner_zero_left, zero_add, inner_smul_left, Complex.conj_I] at hx
    have hv := (mul_eq_zero.mp hx).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
    obtain ⟨_,_,_,_,hu⟩ := uniform_bounds r.hα r.h1
    have hb := hu F (h.small r.hα r.h1) r rfl
    have hp : 0 < 3 * d₀ r.α * (1 + r.B) := by
      have := hb.hd
      have := r.hB
      positivity
    have hg := FrozenGround.ground_gap F r hb (hm.trans hp) v hn he
    rw [energy_physical]
    exact add_nonneg ((mul_nonneg hp.le (sq_nonneg _)).trans (hg x.fst hv))
      (second_nonneg F r h x.snd)

theorem exists_ground_terminal (h : CriticalBand.Thin r.α F) (hm : m F (physical r) < 0) :
    ∃ v : H F, ‖v‖ = 1 ∧ Weighted.Nonnegative F v ∧
      D F (physical r) v = (m F (physical r) : ℂ) • v ∧
      Terminal F r.hα r.h1 r.κ r.B (WithLp.toLp 2 (0,Complex.I • v)) := by
  obtain ⟨_,_,_,_,hu⟩ := uniform_bounds r.hα r.h1
  have hb := hu F (h.small r.hα r.h1) r rfl
  have hp : 0 < 2 * d₀ r.α * (1 + r.B) := by
    have := hb.hd
    have := r.hB
    positivity
  obtain ⟨v,hn,hv,_,he⟩ := FrozenGround.ground F r hb (hm.trans hp) h
  exact ⟨v,hn,hv,he,ground_terminal F r h hm v hn he⟩

/-- The negative mode of fr:npm satisfies L n₋ = -iτ n₋♭. -/
theorem mode_diagonal {τ : ℝ} {p : H F × H F} (hp : RealPair F (physical r) τ p) :
    diagonal F r.hα r.h1 r.κ r.B (ModeScale.eigenmode F p (-τ) Complex.I) =
      (Complex.I * (-τ : ℝ)) • (flat (H F)).op (ModeScale.eigenmode F p (-τ) Complex.I) := by
  rw [GraphInitial.diagonal_eq F r]
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ (H F) (H F)).injective
  apply Prod.ext
  · change D F (physical r) p.1 =
      (Complex.I * (-τ : ℝ)) • (Complex.I * (-τ : ℝ)) • p.2
    rw [hp.1.2.1, smul_smul, ← sq, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, neg_sq,
      neg_one_mul, Complex.ofReal_neg]
  · change K F (physical r) ((Complex.I * (-τ : ℝ)) • p.2) =
      (Complex.I * (-τ : ℝ)) • p.1
    rw [map_smul, hp.1.1]

/-- The terminal vector n₋ used for the backward projection. This proof
needs only the profile gap and the exact normalized mode equations. -/
theorem mode_terminal (h : CriticalBand.Thin r.α F) {τ : ℝ} {p : H F × H F}
    (hp : RealPair F (physical r) τ p) :
    Terminal F r.hα r.h1 r.κ r.B (ModeScale.eigenmode F p (-τ) Complex.I) := by
  let y := ModeScale.eigenmode F p (-τ) Complex.I
  obtain ⟨a,ha,he⟩ := hp.1.2.2.2
  have hne : ⟪profile F, y.fst⟫_ℂ ≠ 0 :=
    he.symm ▸ Complex.ofReal_ne_zero.mpr ha.ne'
  have hn : bracket (flat (H F)) y y = 0 := by
    rw [Indefinite.bracket_pair]
    change ⟪p.1,(Complex.I * (-τ : ℝ)) • p.2⟫_ℂ +
      ⟪(Complex.I * (-τ : ℝ)) • p.2,p.1⟫_ℂ = 0
    have hh : ⟪p.2,p.1⟫_ℂ = 1 := by rw [← inner_conj_symm,hp.1.2.2.1,map_one]
    rw [inner_smul_right, inner_smul_left, hp.1.2.2.1, hh, map_mul, Complex.conj_I,
      Complex.conj_ofReal]
    ring
  refine ⟨?_, hn, ?_⟩
  · change y ≠ 0
    intro hy
    simp [hy] at hne
  · intro x hx
    let c := ⟪profile F,x.fst⟫_ℂ / ⟪profile F,y.fst⟫_ℂ
    have hc : ⟪profile F,(x - c • y).fst⟫_ℂ = 0 := by
      change ⟪profile F,x.fst - c • y.fst⟫_ℂ = 0
      rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ hne, sub_self]
    have hs := GraphInitial.diagonal_symmetric F r.hα r.h1 r.hk r.hB
    rw [← energy_slide hs (mode_diagonal F r hp) hn hx c, energy_physical]
    obtain ⟨_,_,_,_,hu⟩ := uniform_bounds r.hα r.h1
    have hb := hu F (h.small r.hα r.h1) r rfl
    have hp' : 0 < 3*d₀ r.α*(1+(physical r).B) := by
      have := hb.hd
      have := (physical r).hB
      positivity
    exact add_nonneg ((mul_nonneg hp'.le (sq_nonneg _)).trans
      (D_gap F (physical r) hb (x - c • y).fst hc)) (second_nonneg F r h _)

theorem input_eq : Dispersion.input r.hα r.h1 r.hB r.κ = physical r := by
  unfold Dispersion.input
  congr 1
  simp [Dispersion.regime, r.hk]

/-- Above the strict growth cutoff the decaying vector is built with
the canonical real pair of the actual squared growth branch. -/
theorem growth_terminal {l h : ℝ} (hc : CriticalBand.Crossing F r.hα r.h1 r.hB l)
    (hh : 0 ≤ h)
    (hg : h < Band.growth l (Dispersion.physicalSquare r.hα r.h1 r.hB F) r.κ) :
    Terminal F r.hα r.h1 r.κ r.B
      (ModeScale.eigenmode F (Dispersion.modes F (physical r))
        (-Band.rate l (Dispersion.physicalSquare r.hα r.h1 r.hB F) r.κ) Complex.I) := by
  have hlt : r.κ < l := lt_of_not_ge fun he => by
    rw [Band.growth_right he] at hg
    exact hg.not_ge hh
  have hx : r.κ ∈ Ioo 0 l := ⟨r.hk,hlt⟩
  have hm := hc.left _ hx
  rw [input_eq] at hm
  obtain ⟨_,_,_,_,hu⟩ := uniform_bounds r.hα r.h1
  have hb := hu F (hc.thin.small r.hα r.h1) r rfl
  rw [Band.rate, ite_eq_left hx, Dispersion.physicalSquare, input_eq]
  exact mode_terminal F r hc.thin (Dispersion.front_root hb hm).2.2.2

/-- The two possible endpoints at the earlier joining time. Equality
at the threshold gives the full-space estimate rather than a split. -/
theorem joining_terminal {l : ℝ} (hc : CriticalBand.Crossing F r.hα r.h1 r.hB l) :
    (l ≤ r.κ → ∀ x, 0 ≤ energy (diagonal F r.hα r.h1 r.κ r.B) x) ∧
    (r.κ < l → ∃ v : H F, ‖v‖ = 1 ∧ Weighted.Nonnegative F v ∧
      D F (physical r) v = (m F (physical r) : ℂ) • v ∧
      Terminal F r.hα r.h1 r.κ r.B (WithLp.toLp 2 (0,Complex.I • v))) := by
  constructor
  · intro hl
    apply full_terminal F r hc.thin
    rw [← input_eq r]
    rcases hl.eq_or_lt with he|he
    · rw [← he, hc.zero]
    exact (hc.right _ he).le
  · intro hl
    apply exists_ground_terminal F r hc.thin
    rw [← input_eq r]
    exact hc.left _ ⟨r.hk,hl⟩

end Terminal

section Strong
variable {α a b s : ℝ} {hα : 0 < α} {h1 : α < 1} {κ B : ℝ → ℝ}
    {g X : ℝ → Pair F} {x : Pair F}

/-- Convert a strong energy solution on the whole slab to the forced
equation on a subinterval ending at s, allowing s = a. -/
theorem forced_until (hk : ∀ t ∈ Icc a s, 0 < κ t) (hB : ∀ t ∈ Icc a s, 0 ≤ B t)
    (hs : s ∈ Icc a b)
    (hX : GraphExistence.Solves (fun t => GraphEnergy.generator F hα h1 (κ t) (B t))
      g a b a x X) :
    Indefinite.Forced (flat (H F)) κ (fun t => diagonal F hα h1 (κ t) (B t)) X g a s := by
  refine ⟨hX.1.mono (uIcc_subset_uIcc_left (Icc_subset_uIcc hs)), ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hX.2.2] with t ht hd
  have ht' := Ioo_subset_Icc_self ht
  rw [GraphInitial.diagonal_velocity F hα h1 (hk t ht') (hB t ht')]
  exact hd ⟨ht'.1,ht'.2.trans hs.2⟩

/-- Resetting the target at an earlier endpoint preserves the initial
selection exactly, with no error proportional to the length of the interval. -/
theorem target_restrict {Y : ℝ → Pair F} (hs : s ∈ Icc a b)
    (hY : ContinuousOn Y (Icc a b)) (hg : IntervalIntegrable g volume a b) (z : ℂ) :
    Indefinite.target (flat (H F)) Y g s (Indefinite.target (flat (H F)) Y g b z s) a =
    Indefinite.target (flat (H F)) Y g b z a := by
  have hy : ContinuousOn Y (uIcc a b) := by rwa [uIcc_of_le (hs.1.trans hs.2)]
  have hi := Indefinite.bracket_integrable (flat (H F)) hy hg
  unfold Indefinite.target
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hi.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc hs)))
    (hi.mono_set (uIcc_subset_uIcc_right (Icc_subset_uIcc hs)))]
  abel

theorem absorb {Q : ℝ} (hQ : 2 ≤ Q) (n : ℕ) :
    27 * (Q ^ n)^3 * Q^6 ≤ Q^(n*3+11) := by
  have hq := zero_lt_two.trans_le hQ
  have hc : 27 ≤ Q^5 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hQ 5
    norm_num at h
    linarith
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)).trans_eq ?_
  rw [pow_add, pow_mul]
  ring

end Strong

section Growth
open EvolutionGrowth (exponent)
open Indefinite (correction target)

variable {α Q a b s : ℝ} {d : ℕ} {κ B : ℝ → ℝ}
    {hα : 0 < α} {h1 : α < 1} {g X Y : ℝ → Pair F} {z : ℂ}

/-- The forced bound has an explicit exponent depending only on the two
powers of Q controlling the frequency window and the coefficient size. -/
def power (d : ℕ) := exponent d * 3 + 11

/-- Lemma 4.2(b), including the terminal scalar. The physical solution X
may already be defined beyond the selected endpoint. The estimate involves
only the source on the interval of selection. -/
theorem selected_until (h : EvolutionGrowth.Regime α Q a b d κ B) (hs : s ∈ Icc a b)
    (hY : Indefinite.Solves (flat (H F)) κ (fun t => diagonal F hα h1 (κ t) (B t)) Y a s)
    (ht : Terminal F hα h1 (κ s) (B s) (Y s))
    (hg : IntervalIntegrable g volume a b)
    (hX : GraphExistence.Solves (fun t => GraphEnergy.generator F hα h1 (κ t) (B t))
      g a b a (correction (flat (H F)) (Y a) (target (flat (H F)) Y g s z a)) X) :
    (∀ t ∈ Icc a s, bracket (flat (H F)) (Y t) (X t) = target (flat (H F)) Y g s z t) ∧
    ∀ t ∈ Icc a s, ‖X t‖ ≤ Q ^ power d * (‖z‖ / ‖Y s‖ + ∫ u in a..s, ‖g u‖) := by
  have hr := h.restrict le_rfl hs.1 hs.2
  obtain ⟨_,hL⟩ := hr.diagonal_lipschitz F hα h1
  obtain ⟨_,hk⟩ := hr.lipκ
  have hgs := hg.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc hs))
  obtain ⟨he,hb⟩ := Indefinite.selected_estimate (flat (H F)) hr.ab hr.q hr.N hL
    hk.continuousOn (hr.diagonal_symmetric F hα h1) (hr.diagonal_bound F hα h1)
    (hr.velocity_bound F hα h1) (hr.decreasing F hα h1)
    hY ht.ne ht.null ht.nonneg hgs z (forced_until hr.pos hr.B_nonneg hs hX) hX.2.1
  have hi : 0 ≤ ∫ u in a..s, ‖g u‖ :=
    intervalIntegral.integral_nonneg hs.1 (fun _ _ => norm_nonneg _)
  exact ⟨he,fun t hx => (hb t hx).trans
    (mul_le_mul_of_nonneg_right (absorb h.q (exponent d)) (by positivity))⟩

/-- Lemma 4.2(b), final clause. No normal vector is required, even when
the terminal energy is degenerate. -/
theorem full_until (h : EvolutionGrowth.Regime α Q a b d κ B) (hs : s ∈ Icc a b)
    (ht : ∀ x, 0 ≤ energy (diagonal F hα h1 (κ s) (B s)) x)
    (hg : IntervalIntegrable g volume a b)
    (hX : GraphExistence.Solves (fun t => GraphEnergy.generator F hα h1 (κ t) (B t))
      g a b a 0 X) :
    ∀ t ∈ Icc a s, ‖X t‖ ≤ Q ^ power d * ∫ u in a..s, ‖g u‖ := by
  have hr := h.restrict le_rfl hs.1 hs.2
  obtain ⟨_,hL⟩ := hr.diagonal_lipschitz F hα h1
  obtain ⟨_,hk⟩ := hr.lipκ
  have hgs := hg.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc hs))
  have hb := Indefinite.full_space_estimate (flat (H F)) hr.ab hr.q hr.N hL
    hk.continuousOn (hr.diagonal_symmetric F hα h1) (hr.diagonal_bound F hα h1)
    (hr.velocity_bound F hα h1) (hr.decreasing F hα h1) ht hgs
    (forced_until hr.pos hr.B_nonneg hs hX) hX.2.1
  have hi : 0 ≤ ∫ u in a..s, ‖g u‖ :=
    intervalIntegral.integral_nonneg hs.1 (fun _ _ => norm_nonneg _)
  exact fun t hx => (hb t hx).trans (mul_le_mul_of_nonneg_right (absorb h.q (exponent d)) hi)

/-- Existence and uniqueness for the physical rule ev:rule, with data
specified at the selected terminal time. Uniqueness is on the interval
where the equation is imposed, both for Y and for X. -/
theorem selection (h : EvolutionGrowth.Regime α Q a b d κ B) (hs : s ∈ Icc a b)
    {y : Pair F} (ht : Terminal F hα h1 (κ s) (B s) y)
    (hg : IntervalIntegrable g volume a b) (z : ℂ) :
    ∃ Y X : ℝ → Pair F,
      Indefinite.Solves (flat (H F)) κ (fun t => diagonal F hα h1 (κ t) (B t)) Y a s ∧
      Y s = y ∧
      (∀ W, Indefinite.Solves (flat (H F)) κ (fun t => diagonal F hα h1 (κ t) (B t)) W a s →
        W s = y → EqOn Y W (Icc a s)) ∧
      GraphExistence.Solves (fun t => GraphEnergy.generator F hα h1 (κ t) (B t))
        g a b a (correction (flat (H F)) (Y a) (target (flat (H F)) Y g s z a)) X ∧
      (∀ V, GraphExistence.Solves (fun t => GraphEnergy.generator F hα h1 (κ t) (B t))
        g a b a (correction (flat (H F)) (Y a) (target (flat (H F)) Y g s z a)) V →
        EqOn X V (Icc a b)) ∧
      bracket (flat (H F)) y (X s) = z ∧
      (∀ t ∈ Icc a s, bracket (flat (H F)) (Y t) (X t) = target (flat (H F)) Y g s z t) ∧
      ∀ t ∈ Icc a s, ‖X t‖ ≤ Q ^ power d * (‖z‖ / ‖y‖ + ∫ u in a..s, ‖g u‖) := by
  have hr := h.restrict le_rfl hs.1 hs.2
  have hs' := right_mem_Icc.mpr hs.1
  obtain ⟨Y,hY,hy,hu⟩ := hr.propagator F hα h1 hs' y
  obtain ⟨_,hk⟩ := h.lipκ
  obtain ⟨_,hB⟩ := h.lipB
  have hc := GraphEnergy.generator_continuousOn F hα h1 h.pos hk.continuousOn
    h.B_nonneg hB.continuousOn
  obtain ⟨X,hX,hv⟩ := GraphExistence.strong_exists_unique hc hg (left_mem_Icc.mpr h.ab)
    (correction (flat (H F)) (Y a) (target (flat (H F)) Y g s z a))
  obtain ⟨he,hb⟩ := selected_until h hs hY (hy.symm ▸ ht) hg hX
  refine ⟨Y,X,hY,hy,hu,hX,hv,?_,he,?_⟩
  · simpa only [hy, target, intervalIntegral.integral_same, sub_zero] using he s hs'
  · rwa [hy] at hb

/-- The estimate on I in the split case of ev:E. Resetting the scalar
to the bracket at s costs at most the norm of any comparison vector Z at
s with the same bracket. The later forcing does not enter as an L¹ norm. -/
theorem split_until (h : EvolutionGrowth.Regime α Q a b d κ B) (hs : s ∈ Icc a b)
    (hY : Indefinite.Solves (flat (H F)) κ (fun t => diagonal F hα h1 (κ t) (B t)) Y a b)
    (ht : Terminal F hα h1 (κ b) (B b) (Y b))
    (hg : IntervalIntegrable g volume a b)
    (hX : GraphExistence.Solves (fun t => GraphEnergy.generator F hα h1 (κ t) (B t))
      g a b a (correction (flat (H F)) (Y a) (target (flat (H F)) Y g b z a)) X)
    (Z : Pair F) (hZ : bracket (flat (H F)) (Y s) (X s - Z) = 0) :
    ∀ t ∈ Icc a s, ‖X t‖ ≤ Q ^ power d * (‖Z‖ + ∫ u in a..s, ‖g u‖) := by
  have hb := right_mem_Icc.mpr h.ab
  have hy := (selected_until h hb hY ht hg hX).1 s hs
  have hc : ContinuousOn Y (Icc a b) := fun t h => (hY t h).continuousWithinAt
  have hi := target_restrict hs hc hg z
  rw [← hi] at hX
  obtain ⟨hn,hnul,hpos⟩ := h.earlier hY ht.ne ht.null ht.nonneg s hs
  have hYs := Indefinite.restrict_solution _ le_rfl hs.2 hY
  have he := (selected_until h hs hYs ⟨hn,hnul,hpos⟩ hg hX).2
  have hcost : ‖target (flat (H F)) Y g b z s‖ / ‖Y s‖ ≤ ‖Z‖ := by
    have hz : bracket (flat (H F)) (Y s) (X s) = bracket (flat (H F)) (Y s) Z :=
      sub_eq_zero.mp (by simpa only [bracket, inner_sub_right] using hZ)
    rw [← hy, hz, div_le_iff₀ (norm_pos_iff.mpr hn), mul_comm]
    exact Indefinite.norm_bracket_le _ _ _
  have hq := zero_lt_two.trans_le h.q
  exact fun t hx => (he t hx).trans (mul_le_mul_of_nonneg_left
    (add_le_add_left hcost _) (by positivity))

/-- The final orthogonality in the split Green operator is exactly the
vanishing of the bracket against the selected decaying mode. -/
theorem projection_iff {P : Data} {τ : ℝ} {p : H F × H F} (hp : RealPair F P τ p)
    (hτ : 0 < τ) (u : Pair F) :
    WeightedProjection.proj F p τ u = 0 ↔
    bracket (flat (H F)) (ModeScale.eigenmode F p (-τ) Complex.I) u = 0 := by
  rw [Indefinite.bracket_pair]
  change _ ↔ WeightedGroup.bracket F (ModeScale.eigenmode F p (-τ) Complex.I) u = 0
  have hd : 2 * Complex.I * (τ:ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hτ.ne')
  constructor
  · intro he
    have hc := congrArg (WeightedProjection.coeff F p τ) he
    rw [WeightedProjection.proj_apply, map_smul, (WeightedGroup.coeff_mode F P hp hτ.ne').1,
      smul_eq_mul, mul_one, map_zero, WeightedGroup.coeff_bracket F p hτ.ne'] at hc
    exact (div_eq_zero_iff.mp hc).resolve_right hd
  · intro he
    rw [WeightedProjection.proj_apply, WeightedGroup.coeff_bracket F p hτ.ne', he,
      zero_div, zero_smul]

/-- AC formulation of Lemma 4.2(b), in the same notation as ev_hyp_a. -/
theorem ev_hyp_b (h : EvolutionGrowth.Regime α Q a b d κ B)
    (hY : GraphExistence.Solves (fun t => GraphEnergy.generator F hα h1 (κ t) (B t))
      (fun _ => 0) a b b (Y b) Y)
    (ht : Terminal F hα h1 (κ b) (B b) (Y b))
    (hg : IntervalIntegrable g volume a b)
    (hX : GraphExistence.Solves (fun t => GraphEnergy.generator F hα h1 (κ t) (B t))
      g a b a (correction (flat (H F)) (Y a) (target (flat (H F)) Y g b z a)) X) :
    (∀ t ∈ Icc a b, bracket (flat (H F)) (Y t) (X t) = target (flat (H F)) Y g b z t) ∧
    ∀ t ∈ Icc a b, ‖X t‖ ≤ Q ^ power d * (‖z‖ / ‖Y b‖ + ∫ u in a..b, ‖g u‖) :=
  selected_until h (right_mem_Icc.mpr h.ab) (h.solves_iff.mp hY) ht hg hX

/-- The two estimates on I and J in the split case of ev:E, before
inserting the separate contraction estimate on the final slab. Only
the comparison solution on J needs a terminal bracket constraint. -/
theorem split_control (h : EvolutionGrowth.Regime α Q a b d κ B) (hs : s ∈ Icc a b)
    (hY : Indefinite.Solves (flat (H F)) κ (fun t => diagonal F hα h1 (κ t) (B t)) Y a b)
    (ht : Terminal F hα h1 (κ b) (B b) (Y b))
    (hg : IntervalIntegrable g volume a b)
    (hX : GraphExistence.Solves (fun t => GraphEnergy.generator F hα h1 (κ t) (B t))
      g a b a (correction (flat (H F)) (Y a) (target (flat (H F)) Y g b 0 a)) X)
    {Z : ℝ → Pair F} {x : Pair F}
    (hZ : GraphExistence.Solves (fun t => GraphEnergy.generator F hα h1 (κ t) (B t))
      g s b s x Z)
    (hz : bracket (flat (H F)) (Y b) (Z b) = 0) :
    (∀ t ∈ Icc a s, ‖X t‖ ≤ Q ^ power d * (‖Z s‖ + ∫ u in a..s, ‖g u‖)) ∧
    ∀ t ∈ Icc s b, ‖X t‖ ≤ ‖Z t‖ + Q ^ (exponent d+3) * (‖X s‖ + ‖Z s‖) := by
  have hr := h.restrict hs.1 hs.2 le_rfl
  have hw : GraphExistence.Solves (fun t => GraphEnergy.generator F hα h1 (κ t) (B t))
      (fun _ => 0) s b b ((X-Z) b) (X-Z) := by
    refine ⟨(hX.1.mono (uIcc_subset_uIcc_right (Icc_subset_uIcc hs))).sub hZ.1, rfl, ?_⟩
    filter_upwards [hX.2.2,hZ.2.2] with t hx hz' ht'
    simpa only [Pi.sub_apply, map_sub, add_zero, add_sub_add_right_eq_sub] using
      (hx ⟨hs.1.trans ht'.1,ht'.2⟩).sub (hz' ht')
  have hw' := hr.solves_iff.mp hw
  have hy := Indefinite.restrict_solution _ hs.1 le_rfl hY
  have hb := right_mem_Icc.mpr h.ab
  have hx : bracket (flat (H F)) (Y b) (X b) = 0 := by
    simpa only [target, intervalIntegral.integral_same, sub_zero] using
      (selected_until h hb hY ht hg hX).1 b hb
  have ho : bracket (flat (H F)) (Y s) ((X-Z) s) = 0 := by
    rw [← Indefinite.bracket_constant _ (hr.diagonal_symmetric F hα h1) hy hw'
      b (right_mem_Icc.mpr hs.2)]
    simp only [Pi.sub_apply, bracket, inner_sub_right] at hx hz ⊢
    rw [hx,hz,sub_self]
  refine ⟨split_until h hs hY ht hg hX (Z s) ho, ?_⟩
  have hq := zero_lt_two.trans_le h.q
  intro t hu
  have he := (hr.growth hw' hy ht.nonneg ho).2 s (left_mem_Icc.mpr hs.2) t hu hu.1
  rw [Pi.sub_apply, Pi.sub_apply] at he
  refine le_trans (norm_le_norm_sub_add (X t) (Z t)) ?_
  rw [add_comm]
  exact add_le_add le_rfl (he.trans
    (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)))

/-- The zero-initial-value selection on the full-space branch. The
solution extends through the final interval even when the terminal
nonnegativity is available only at the joining point. -/
theorem full_selection (h : EvolutionGrowth.Regime α Q a b d κ B) (hs : s ∈ Icc a b)
    (ht : ∀ x, 0 ≤ energy (diagonal F hα h1 (κ s) (B s)) x)
    (hg : IntervalIntegrable g volume a b) :
    ∃ X : ℝ → Pair F,
      GraphExistence.Solves (fun t => GraphEnergy.generator F hα h1 (κ t) (B t))
        g a b a 0 X ∧
      (∀ V, GraphExistence.Solves (fun t => GraphEnergy.generator F hα h1 (κ t) (B t))
        g a b a 0 V → EqOn X V (Icc a b)) ∧
      ∀ t ∈ Icc a s, ‖X t‖ ≤ Q ^ power d * ∫ u in a..s, ‖g u‖ := by
  obtain ⟨_,hk⟩ := h.lipκ
  obtain ⟨_,hB⟩ := h.lipB
  have hc := GraphEnergy.generator_continuousOn F hα h1 h.pos hk.continuousOn
    h.B_nonneg hB.continuousOn
  obtain ⟨X,hX,hu⟩ := GraphExistence.strong_exists_unique hc hg (left_mem_Icc.mpr h.ab) 0
  exact ⟨X,hX,hu,full_until h hs ht hg hX⟩

end Growth
end Gsqg.HyperplaneGrowth

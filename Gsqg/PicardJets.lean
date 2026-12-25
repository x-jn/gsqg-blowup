module

public import Gsqg.MixedDeriv
public import Gsqg.Picard
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Data.List.Induction

@[expose] public section

/-!
# Propagation of all spatial derivatives in the frozen transport scheme

For ou:local, commute the frozen transport equation with an ordered word
of coordinate derivatives. Every commutator term contains at least one
derivative on each factor. At order at least two, at most one factor can
have the top order. We close the induction by a maximum principle on the
whole space-time slab with an exponential weight independent of the
iterate. This loses no time as the derivative order increases.
-/

noncomputable section
namespace Gsqg.PicardJets

open Gsqg.MixedDeriv Gsqg.UniformDecay Gsqg.PicardEnergy MeasureTheory Set Filter Module
open scoped ContDiff Topology

variable {α S t C A B L : ℝ} {f g : Field} {z : Point → Point}
  {a θ : Path} {u : Velocity}

abbrev Word := List (Fin 2)

theorem jet_append {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p q : Word) (g : Point → E) : jet (p ++ q) g = jet p (jet q g) := by
  induction p with
  | nil => rfl
  | cons i p ih => simp only [List.cons_append, jet_cons, ih]

theorem jet_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (p : Word) :
    jet p (f + g) = jet p f + jet p g := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    funext x
    simp only [jet_cons, ih, fderiv_add ((jet_smooth hf p).differentiable (by simp) x)
      ((jet_smooth hg p).differentiable (by simp) x)]
    rfl

theorem jet_neg (p : Word) (f : Field) : jet p (-f) = -jet p f := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    funext x
    simp only [jet_cons, ih, fderiv_neg]
    rfl

def adv (f : Field) (z : Point → Point) : Field := fun x => fderiv ℝ f x (z x)

theorem adv_smooth (hf : ContDiff ℝ ∞ f) (hz : ContDiff ℝ ∞ z) :
    ContDiff ℝ ∞ (adv f z) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply hz

theorem adv_single (hf : ContDiff ℝ ∞ f) (hz : ContDiff ℝ ∞ z) (i : Fin 2) :
    jet [i] (adv f z) = adv (jet [i] f) z + adv f (jet [i] z) := by
  funext x
  have d := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  unfold adv
  simp only [jet_cons, jet_nil, Pi.add_apply]
  rw [swap_spatial hf _ (z x) x, fderiv_clm_apply d (hz.differentiable (by simp) x),
    fderiv_clm_apply d (differentiableAt_const _)]
  simp [add_comm]

/-- Controlling both the full product rule and its commutator by the same
induction keeps multiplicities explicit without parametrising partitions. -/
theorem adv_estimate (hf : ContDiff ℝ ∞ f) (hz : ContDiff ℝ ∞ z)
    (p : Word) (cancel : Bool) (x : Point) (hA : 0 ≤ A)
    (h : ∀ i j : Word, i.length + j.length = p.length + 1 → 0 < i.length →
      (cancel = true → 0 < j.length) → |jet i f x| * ‖jet j z x‖ ≤ A) :
    |jet p (adv f z) x - (if cancel then adv (jet p f) z x else 0)| ≤
      2 ^ (p.length + 1) * A := by
  induction p using List.reverseRecOn generalizing f z cancel with
  | nil =>
    cases cancel with
    | true => simp [hA]
    | false =>
      have h₁ := h [0] [] rfl (by simp) (by simp)
      have h₂ := h [1] [] rfl (by simp) (by simp)
      simp only [jet_cons, jet_nil, Basis.finTwoProd_zero, Basis.finTwoProd_one] at h₁ h₂
      simp only [jet_nil, Bool.false_eq_true, ↓reduceIte, sub_zero, adv, List.length_nil,
        zero_add, pow_one]
      rw [EnergyUnique.gradient_components, two_mul]
      apply (abs_add_le _ _).trans
      refine add_le_add (le_trans ?_ h₁) (le_trans ?_ h₂)
      · rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (by simpa using norm_fst_le (z x)) (by positivity)
      · rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (by simpa using norm_snd_le (z x)) (by positivity)
  | append_singleton p k ih =>
    have hd := jet_smooth hf [k]
    have he := jet_smooth hz [k]
    have h₁ := ih hd hz cancel (by
      intro i j hij hi hj
      rw [← jet_append]
      apply h _ _ _ _ hj <;> simp only [List.length_append, List.length_singleton] <;> omega)
    have h₂ := ih hf he false (by
      intro i j hij hi _
      rw [← jet_append]
      apply h _ _ _ hi _ <;> simp only [List.length_append, List.length_singleton] <;> omega)
    simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at h₂
    rw [jet_append, adv_single hf hz, jet_add (adv_smooth hd hz) (adv_smooth hf he),
      Pi.add_apply, jet_append, add_sub_right_comm]
    refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
    rw [List.length_append, List.length_singleton, pow_succ _ (p.length + 1)]
    exact le_of_eq (by ring)

theorem velocity_jet (hf : SmoothPeriodic f) (hz : ContDiff ℝ ∞ z) (hp : Periodic z)
    (hl : VelocityLaw α f z) (p : Word) : VelocityLaw α (jet p f) (jet p z) := by
  induction p with
  | nil => exact hl
  | cons i p ih =>
    exact Parseval.velocity_derivative ((jet_smooth hf.1 p).of_le (by simp))
      (jet_periodic hf.2 p) ((jet_smooth hz p).of_le (by simp)) (jet_periodic hp p) ih _

theorem velocity_jet_bound (hb : Uniqueness.OperatorBound α C) (hf : SmoothPeriodic f)
    (hz : ContDiff ℝ ∞ z) (hp : Periodic z) (hl : VelocityLaw α f z) (p : Word)
    (h : ∀ y, |jet p f y| ≤ A) (x : Point) : ‖jet p z x‖ ≤ C * A := by
  have h₁ : SmoothPeriodic (jet p f) := ⟨jet_smooth hf.1 p, jet_periodic hf.2 p⟩
  have h₂ : SmoothPeriodic (fun _ => 0) := ⟨contDiff_const, fun _ _ => rfl⟩
  have h₃ : VelocityLaw α (fun _ => 0) (fun _ => 0) := by intro k; simp [fourier]
  obtain ⟨y,hy,k,rfl⟩ := Quotient.exists_cell x
  rw [jet_periodic hp p]
  simpa only [sub_zero] using hb h₁ h₂ (jet_smooth hz p).continuous continuous_const
    (jet_periodic hp p) (fun _ _ => rfl) (velocity_jet hf hz hp hl p) h₃ A
    (fun y _ => by simpa only [sub_zero] using h y) y hy

/-- The lower-order bound A always pays for one factor. B only occurs once. -/
theorem commutator_bound {m : ℕ} (hm : 1 ≤ m) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hb : Uniqueness.OperatorBound α C)
    (hf : SmoothPeriodic f) (hg : SmoothPeriodic g) (hz : ContDiff ℝ ∞ z)
    (hp : Periodic z) (hl : VelocityLaw α f z)
    (ha : ∀ p : Word, p.length ≤ m → ∀ y, |jet p f y| ≤ A)
    (ha' : ∀ p : Word, p.length ≤ m → ∀ y, |jet p g y| ≤ A)
    (hd : ∀ p : Word, p.length ≤ m+1 → ∀ y, |jet p f y| ≤ B)
    (hd' : ∀ p : Word, p.length ≤ m+1 → ∀ y, |jet p g y| ≤ B)
    (p : Word) (hw : p.length ≤ m+1) (x : Point) :
    |jet p (adv g z) x - adv (jet p g) z x| ≤ 2 ^ (m+2) * A * C * B := by
  have h (i j : Word) (hij : i.length + j.length = p.length + 1) (hi : 0 < i.length)
      (hj : true = true → 0 < j.length) : |jet i g x| * ‖jet j z x‖ ≤ A * C * B := by
    have := hj rfl
    by_cases h' : i.length ≤ m
    · have hv := velocity_jet_bound hb hf hz hp hl j (hd j (by omega)) x
      exact (mul_le_mul (ha' i h' x) hv (norm_nonneg _) hA).trans (le_of_eq (by ring))
    · have hv := velocity_jet_bound hb hf hz hp hl j (ha j (by omega)) x
      exact (mul_le_mul (hd' i (by omega) x) hv (norm_nonneg _) hB).trans (le_of_eq (by ring))
  refine (adv_estimate hg.1 hz p true x (by positivity : 0 ≤ A * C * B) h).trans ?_
  calc
    _ ≤ (2:ℝ) ^ (m+2) * (A*C*B) := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
    _ = _ := by ring

theorem regular_step (h : Step α S f a θ u) : Regular S θ :=
  ⟨h.positive, h.smooth, h.periodic⟩

theorem time_equation (h : Step α S f a θ u) (ht : t ∈ Icc 0 S) (p : Word) :
    time S (fun r => jet p (θ r)) t = -jet p (adv (θ t) (u t)) := by
  have hd : time S θ t = -adv (θ t) (u t) :=
    funext fun x => (h.transport t ht x).derivWithin (uniqueDiffOn_Icc h.positive _ ht)
  rw [(regular_step h).time_jet ht, hd, jet_neg]

def weighted (B : ℝ) (θ : Path) (p : Word) (t : ℝ) (x : Point) : ℝ :=
  |jet p (θ t) x| * Real.exp (-B * t)

theorem exists_weighted_max (h : Regular S θ) (B : ℝ) (m : ℕ) :
    ∃ p : Word, p.length ≤ m ∧ ∃ t ∈ Icc 0 S, ∃ x : Point,
      ∀ q : Word, q.length ≤ m → ∀ r ∈ Icc 0 S, ∀ y, weighted B θ q r y ≤ weighted B θ p t x := by
  have hmax (p : Word) : ∃ t ∈ Icc 0 S, ∃ x : Point,
      ∀ r ∈ Icc 0 S, ∀ y, weighted B θ p r y ≤ weighted B θ p t x := by
    let F : ℝ × Point → ℝ := fun z => weighted B θ p z.1 z.2
    have hF : ContinuousOn F (Icc 0 S ×ˢ cell) := by
      have he : Continuous (fun z : ℝ × Point => Real.exp (-B * z.1)) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_fst)
      exact ((h.jet_reg p).smooth.continuousOn.abs.mono
        (prod_mono_right (subset_univ cell))).mul he.continuousOn
    have hne := (nonempty_Icc.mpr h.positive.le).prod Gradient.cell_nonempty
    obtain ⟨⟨t,x⟩,⟨ht,_⟩,hm⟩ :=
      (isCompact_Icc.prod Gradient.cell_compact).exists_isMaxOn hne hF
    refine ⟨t,ht,x,fun r hr y => ?_⟩
    obtain ⟨z,hz,k,rfl⟩ := Quotient.exists_cell y
    unfold weighted
    rw [jet_periodic (h.periodic r hr) p]
    have hs : F (r,z) ≤ F (t,x) := hm ⟨hr,hz⟩
    exact hs
  choose t ht x hx using hmax
  obtain ⟨p,hp,hm⟩ := Set.exists_max_image {p : Word | p.length ≤ m}
    (fun p => weighted B θ p (t p) (x p)) (List.finite_length_le (Fin 2) m)
    ⟨[],Nat.zero_le m⟩
  exact ⟨p,hp,t p,ht p,x p, fun q hq r hr y => (hx q r hr y).trans (hm q hq)⟩

/-- At a positive-time maximum of a weighted absolute value the top spatial
derivative vanishes. The one-sided time derivative suffices at t = S. -/
theorem maximum_rate (h : Regular S θ) (ht : t ∈ Icc 0 S) (ht0 : 0 < t)
    {x : Point} (hm : ∀ r ∈ Icc 0 S, ∀ y,
      |θ r y| * Real.exp (-B * r) ≤ |θ t x| * Real.exp (-B * t)) :
    fderiv ℝ (θ t) x = 0 ∧ B * |θ t x| ≤ |time S θ t x| := by
  obtain ⟨d, hd, he⟩ : ∃ d : ℝ, |d| = 1 ∧ d * θ t x = |θ t x| := by
    rcases le_total 0 (θ t x) with hp | hn
    · exact ⟨1, abs_one, by simp [abs_of_nonneg hp]⟩
    · exact ⟨-1, by simp, by simp [abs_of_nonpos hn]⟩
  have hu (v : ℝ) : d * v ≤ |v| := (le_abs_self _).trans (by rw [abs_mul, hd, one_mul])
  have hspace : IsMaxOn (fun y => d * θ t y) univ x := by
    intro y _
    change d * θ t y ≤ d * θ t x
    rw [he]
    exact (hu _).trans (le_of_mul_le_mul_right (hm t ht y) (Real.exp_pos _))
  have hzero := (hspace.isLocalMax univ_mem).fderiv_eq_zero
  rw [fderiv_const_mul ((h.slice ht).1.differentiable (by simp) x) d] at hzero
  have hd0 : d ≠ 0 := fun heq => by simp [heq] at hd
  refine ⟨(smul_eq_zero.mp hzero).resolve_left hd0, ?_⟩
  have htime : IsMaxOn (fun r => d * θ r x * Real.exp (-B * r)) (Icc 0 S) t := by
    intro r hr
    change d * θ r x * Real.exp (-B * r) ≤ d * θ t x * Real.exp (-B * t)
    rw [he]
    exact (mul_le_mul_of_nonneg_right (hu _) (Real.exp_pos _).le).trans (hm r hr x)
  have hdexp : HasDerivWithinAt (fun s => Real.exp (-B * s))
      (Real.exp (-B * t) * -B) (Icc 0 S) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (-B)).exp.hasDerivWithinAt
  have hrate := Uniqueness.time_deriv_nonneg ht ht0 htime
    (((h.time_deriv ht x).const_mul d).mul hdexp)
  change 0 ≤ d * time S θ t x * Real.exp (-B * t) +
    d * θ t x * (Real.exp (-B * t) * -B) at hrate
  rw [he] at hrate
  exact (le_of_mul_le_mul_right (by linarith) (Real.exp_pos (-B * t))).trans
    (hu (time S θ t x))

theorem initial_bound (hf : SmoothPeriodic f) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ p : Word, p.length ≤ m → ∀ x, |jet p f x| ≤ D := by
  have h : Regular 1 (fun _ => f) :=
    ⟨zero_lt_one, (hf.1.comp contDiff_snd).contDiffOn, fun _ _ => hf.2⟩
  obtain ⟨p,_,t,_,x,hmax⟩ := exists_weighted_max h 0 m
  refine ⟨_,abs_nonneg (jet p f x),fun q hq y => ?_⟩
  simpa [weighted] using hmax q hq 0 (left_mem_Icc.mpr zero_le_one) y

theorem weighted_step {m : ℕ} {D : ℝ} (hm : 1 ≤ m)
    (hC : 0 ≤ C) (hb : Uniqueness.OperatorBound α C)
    (h : Step α S f a θ u) (ha : ∀ r ∈ Icc 0 S, SmoothPeriodic (a r))
    (hA : 0 ≤ A)
    (ha₁ : ∀ r ∈ Icc 0 S, ∀ p : Word, p.length ≤ m → ∀ y, |jet p (a r) y| ≤ A)
    (ha₂ : ∀ r ∈ Icc 0 S, ∀ p : Word, p.length ≤ m → ∀ y, |jet p (θ r) y| ≤ A)
    (hD : 0 ≤ D) (hf : ∀ p : Word, p.length ≤ m+1 → ∀ y, |jet p f y| ≤ D)
    (hB : B = 2 ^ (m+2) * A * C + 1)
    (hw : ∀ r ∈ Icc 0 S, ∀ p : Word, p.length ≤ m+1 → ∀ y, weighted B a p r y ≤ D) :
    ∀ r ∈ Icc 0 S, ∀ p : Word, p.length ≤ m+1 → ∀ y, weighted B θ p r y ≤ D := by
  obtain ⟨p,hp,t,ht,x,hmax⟩ := exists_weighted_max (regular_step h) B (m+1)
  suffices htop : weighted B θ p t x ≤ D from
    fun r hr q hq y => (hmax q hq r hr y).trans htop
  by_contra! hgt
  have ht0 : 0 < t := by
    rcases ht.1.eq_or_lt with e | e
    · subst t
      exact False.elim (hgt.not_ge (by simpa [weighted, h.initial] using hf p hp x))
    · exact e
  have hpos : 0 < |jet p (θ t) x| :=
    pos_of_mul_pos_left (hD.trans_lt hgt) (Real.exp_pos _).le
  have hnow (q : Word) (hq : q.length ≤ m+1) (y : Point) :
      |jet q (θ t) y| ≤ |jet p (θ t) x| :=
    le_of_mul_le_mul_right (hmax q hq t ht y) (Real.exp_pos _)
  have hprev (q : Word) (hq : q.length ≤ m+1) (y : Point) :
      |jet q (a t) y| ≤ |jet p (θ t) x| :=
    le_of_mul_le_mul_right ((hw t ht q hq y).trans hgt.le) (Real.exp_pos _)
  obtain ⟨hspace, htime⟩ := maximum_rate (B := B) (x := x)
    ((regular_step h).jet_reg p) ht ht0 (hmax p hp)
  have hcom := commutator_bound hm hA hpos.le hC hb (ha t ht) (h.slice ht)
    (Picard.smooth_velocity h ht) (h.velocityPeriodic t ht) (h.law t ht)
    (ha₁ t ht) (ha₂ t ht) hprev hnow p hp x
  have hzero : adv (jet p (θ t)) (u t) x = 0 := by
    unfold adv
    rw [hspace]
    rfl
  rw [hzero, sub_zero] at hcom
  rw [time_equation h ht, Pi.neg_apply, abs_neg, hB, add_mul, one_mul] at htime
  exact (not_le_of_gt (lt_add_of_pos_right _ hpos)) (htime.trans hcom)

variable {w : ℕ → Path} {v : ℕ → Velocity}

theorem uniform_successor {m : ℕ} (hm : 1 ≤ m)
    (hC : 0 ≤ C) (hb : Uniqueness.OperatorBound α C) (hf : SmoothPeriodic f)
    (h : ∀ n, Step α S f (w n) (w (n+1)) (v n)) (h0 : ∀ r ∈ Icc 0 S, w 0 r = f)
    (hA : 0 ≤ A)
    (hl : ∀ n r, r ∈ Icc 0 S → ∀ p : Word, p.length ≤ m → ∀ y, |jet p (w n r) y| ≤ A) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n r, r ∈ Icc 0 S → ∀ p : Word, p.length ≤ m+1 →
      ∀ y, |jet p (w n r) y| ≤ D := by
  obtain ⟨D,hD,hinit⟩ := initial_bound hf (m+1)
  let B := 2 ^ (m+2) * A * C + 1
  have hB : 0 ≤ B := by unfold B; positivity
  have hw (n : ℕ) : ∀ r ∈ Icc 0 S, ∀ p : Word, p.length ≤ m+1 → ∀ y,
      weighted B (w n) p r y ≤ D := by
    induction n with
    | zero =>
      intro r hr p hp y
      unfold weighted
      rw [h0 r hr]
      exact (mul_le_of_le_one_right (abs_nonneg _)
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hB)
          hr.1))).trans (hinit p hp y)
    | succ n ih =>
      exact weighted_step hm hC hb (h n) (Picard.iterate_smooth hf h h0 n)
        hA (hl n) (hl (n+1)) hD hinit rfl ih
  refine ⟨D * Real.exp (B * S), by positivity, fun n r hr p hp y => ?_⟩
  have hx := hw n r hr p hp y
  rw [weighted, neg_mul, Real.exp_neg, ← div_eq_mul_inv] at hx
  exact ((div_le_iff₀ (Real.exp_pos _)).mp hx).trans
    (mul_le_mul_of_nonneg_left (Real.exp_monotone (mul_le_mul_of_nonneg_left hr.2 hB)) hD)

theorem uniform_first (hC : 0 ≤ C) (hb : Uniqueness.OperatorBound α C)
    (hf : SmoothPeriodic f)
    (h : ∀ n, Step α S f (w n) (w (n+1)) (v n)) (h0 : ∀ r ∈ Icc 0 S, w 0 r = f)
    (hL : ∀ n r, r ∈ Icc 0 S → ∀ x, ‖fderiv ℝ (w n r) x‖ ≤ L) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n r, r ∈ Icc 0 S → ∀ p : Word, p.length ≤ 1 →
      ∀ x, |jet p (w n r) x| ≤ A := by
  obtain ⟨D,hD,hinit⟩ := initial_bound hf 0
  have hL0 := (norm_nonneg _).trans (hL 0 0 (left_mem_Icc.mpr (h 0).positive.le) 0)
  have hv (n : ℕ) (r : ℝ) (hr : r ∈ Icc 0 S) (x : Point) :
      ‖fderiv ℝ (v n r) x‖ ≤ 2 * C * (2 * L) :=
    (Picard.step_velocity_gradient hb (h n) hr (Picard.iterate_smooth hf h h0 n r hr) x).trans
      (mul_le_mul_of_nonneg_left (GradientControl.gradSup_le_of_fderiv_le hL0 (hL n r hr))
        (by positivity))
  refine ⟨max D L, hD.trans (le_max_left ..), fun n r hr p hp x => ?_⟩
  cases p with
  | nil =>
    apply le_trans _ (le_max_left ..)
    cases n with
    | zero =>
      rw [h0 r hr]
      exact hinit [] (by simp) x
    | succ n =>
      obtain ⟨X,rfl,hX⟩ := Picard.step_trajectory (h n) hr (hv n) x
      rw [jet_nil, Picard.step_transported (h n) hX hr]
      exact hinit [] (by simp) _
  | cons i p =>
    have he : p = [] := by simpa using hp
    subst p
    have hi : ‖Basis.finTwoProd ℝ i‖ ≤ 1 := by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp
    rw [jet_cons, jet_nil, ← Real.norm_eq_abs]
    exact ((ContinuousLinearMap.unit_le_opNorm _ _ hi).trans (hL n r hr x)).trans
      (le_max_right ..)

/-- Every spatial order is bounded uniformly in the Picard iteration, on the
same slab as the first-order bound. The constants may depend on the order. -/
theorem uniform_jets (hC : 0 ≤ C) (hb : Uniqueness.OperatorBound α C)
    (hf : SmoothPeriodic f)
    (h : ∀ n, Step α S f (w n) (w (n+1)) (v n)) (h0 : ∀ r ∈ Icc 0 S, w 0 r = f)
    {L : ℝ} (hL : ∀ n r, r ∈ Icc 0 S → ∀ x, ‖fderiv ℝ (w n r) x‖ ≤ L) (m : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n r, r ∈ Icc 0 S → ∀ p : List (Fin 2), p.length ≤ m →
      ∀ x, |jet p (w n r) x| ≤ A := by
  induction m with
  | zero =>
    obtain ⟨A,hA,ha⟩ := uniform_first hC hb hf h h0 hL
    exact ⟨A,hA,fun n r hr p hp => ha n r hr p (hp.trans (Nat.zero_le 1))⟩
  | succ m ih =>
    rcases m.eq_zero_or_pos with hm | hm
    · subst m
      exact uniform_first hC hb hf h h0 hL
    · obtain ⟨A,hA,ha⟩ := ih
      exact uniform_successor hm hC hb hf h h0 hA ha

/-- The operator bound and the explicit time restriction suffice for all
spatial orders, without an a priori bound on the sequence. -/
theorem common_interval {M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hb : Uniqueness.OperatorBound α C) (hf : SmoothPeriodic f)
    (hg : (gradSup f).toReal ≤ M) (hS : S ≤ Picard.duration C M)
    (h : ∀ n, Step α S f (w n) (w (n+1)) (v n)) (h0 : ∀ r ∈ Icc 0 S, w 0 r = f)
    (m : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n r, r ∈ Icc 0 S → ∀ p : Word, p.length ≤ m →
      ∀ x, |jet p (w n r) x| ≤ A :=
  uniform_jets hC hb hf h h0 (Picard.uniform_gradient hC hM hb hf hg hS h h0) m

end Gsqg.PicardJets

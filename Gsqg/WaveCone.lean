module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel
public import Gsqg.GraphSymmetry
public import Gsqg.EvolutionDifference
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-!
# The growing mode in Proposition 4.6

Step 4, from (ev:cone) and the two-sided estimate (ev:ellsize). The time
labels are u = -2S, w = u + t₁, j = -S, b = 0. After entry we take a maximum
of the exponentially weighted solution on the *whole* remaining interval.
This yields the terminal normalization and both bounds in (ev:ell) directly,
without taking a last exit time from a cone.
-/

noncomputable section
open Set MeasureTheory

namespace Gsqg.WaveCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {v : E} {X : ℝ → E} {a a' : ℝ → ℝ}
variable {u w j b p t h R δ D y η M : ℝ}

/-- The component off the growing mode. -/
def rest (v : E) (X : ℝ → E) (a : ℝ → ℝ) (t : ℝ) : E :=
  X t - a t • v

/-- The differential and integral inequalities of (ev:cone), with a common
bound R for the eigenvector, coefficient functional and frozen evolution on
the complementary space. Here δ incorporates the frozen perturbation size. -/
structure Estimates (u b h R δ : ℝ) (v : E) (X : ℝ → E) (a a' : ℝ → ℝ) : Prop where
  rate : 0 ≤ h
  large : 1 ≤ R
  nonneg : 0 ≤ δ
  vector : ‖v‖ ≤ R
  coeff : ∀ t ∈ Icc u b, |a t| ≤ R * ‖X t‖
  cont : ContinuousOn X (Icc u b)
  deriv : ∀ t ∈ Icc u b, HasDerivWithinAt a (a' t) (Icc u b) t
  error : ∀ t ∈ Icc u b, |a' t - h * a t| ≤ δ * ‖X t‖
  remainder : ∀ s ∈ Icc u b, ∀ t ∈ Icc s b,
    ‖rest v X a t‖ ≤ R * ‖rest v X a s‖ + δ * ∫ r in s..t, ‖X r‖

/-- Exponential comparison in (ev:ellsize), y = |y₀|, D = Q^C. -/
structure Size (u j h D y : ℝ) (X : ℝ → E) : Prop where
  factor : 0 < D
  positive : 0 < y
  lower : ∀ t ∈ Icc u j, y * Real.exp (h * (t - j)) ≤ D * ‖X t‖
  upper : ∀ t ∈ Icc u j, ‖X t‖ ≤ D * y * Real.exp (h * (t - j))

omit [NormedSpace ℝ E] in
private lemma integral_bound {c : ℝ} (hX : ContinuousOn X (Icc u b))
    (hpu : u ≤ p) (ht : t ∈ Icc p b) (hM : 0 ≤ M)
    (bound : ∀ r ∈ Icc p t, c * ‖X r‖ ≤ M) :
    c * (∫ r in p..t, ‖X r‖) ≤ (b - u) * M := by
  have hi : IntervalIntegrable (fun r => c * ‖X r‖) volume p t :=
    (continuousOn_const.mul (hX.norm.mono (Icc_subset_Icc hpu ht.2))).intervalIntegrable_of_Icc ht.1
  have hle := intervalIntegral.integral_mono_on ht.1 hi intervalIntegrable_const bound
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hle
  exact hle.trans (mul_le_mul_of_nonneg_right (sub_le_sub ht.2 hpu) hM)

private lemma absorb {x c d : ℝ} (hx : 0 ≤ x) (hc : c ≤ 1 / 2)
    (h : x ≤ d + c * x) : x ≤ 2 * d := by
  linarith only [h, mul_le_mul_of_nonneg_right hc hx]

namespace Estimates

variable (e : Estimates u b h R δ v X a a')
include e

lemma Rpos : 0 < R := zero_lt_one.trans_le e.large

lemma decomposition (t : ℝ) : ‖X t‖ ≤ ‖rest v X a t‖ + |a t| * R := by
  calc
    _ = ‖rest v X a t + a t • v‖ := by rw [rest, sub_add_cancel]
    _ ≤ ‖rest v X a t‖ + ‖a t • v‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left e.vector (abs_nonneg _))

lemma remainder_upper (ht : t ∈ Icc u b) : ‖rest v X a t‖ ≤ (1 + R^2) * ‖X t‖ := by
  calc
    _ ≤ ‖X t‖ + ‖a t • v‖ := norm_sub_le _ _
    _ ≤ ‖X t‖ + (R * ‖X t‖) * R := by
      rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add le_rfl (mul_le_mul (e.coeff t ht) e.vector (norm_nonneg _)
        (mul_nonneg e.Rpos.le (norm_nonneg _)))
    _ = _ := by ring

/-- If the growing component never catches the remainder, the growth factor
on [u,w] is at most polynomial in R. -/
lemma before_entry (hw : w ∈ Icc u b) (small : (R + 1) * δ * (b-u) ≤ 1/2)
    (outside : ∀ r ∈ Icc u w, |a r| ≤ ‖rest v X a r‖) :
    ‖X w‖ ≤ 2 * (R+1) * R * (1 + R^2) * ‖X u‖ := by
  obtain ⟨m, hm, hmmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hw.1)
    (e.cont.norm.mono (Icc_subset_Icc le_rfl hw.2))
  have hub := hw.1.trans hw.2
  have hmb : m ∈ Icc u b := ⟨hm.1, hm.2.trans hw.2⟩
  have hi : (∫ r in u..m, ‖X r‖) ≤ (b-u) * ‖X m‖ := by
    simpa only [one_mul] using integral_bound (c := 1) e.cont le_rfl hmb (norm_nonneg (X m))
      (fun r hr => by rw [one_mul]; exact hmmax (show r ∈ Icc u w from ⟨hr.1,hr.2.trans hm.2⟩))
  have hr : ‖rest v X a m‖ ≤ R * ((1 + R^2) * ‖X u‖) + δ * ((b-u) * ‖X m‖) :=
    (e.remainder u (left_mem_Icc.mpr hub) m hmb).trans
      (add_le_add (mul_le_mul_of_nonneg_left (e.remainder_upper (left_mem_Icc.mpr hub)) e.Rpos.le)
        (mul_le_mul_of_nonneg_left hi e.nonneg))
  have hmle : ‖X m‖ ≤ (R+1) * R * (1 + R^2) * ‖X u‖ + (R+1) * δ * (b-u) * ‖X m‖ := by
    have hc := mul_le_mul_of_nonneg_right (outside m hm) e.Rpos.le
    have hr' := mul_le_mul_of_nonneg_left hr (add_nonneg e.Rpos.le zero_le_one)
    linarith only [e.decomposition m, hc, hr']
  have hx := absorb (norm_nonneg _) small hmle
  apply le_trans (show ‖X w‖ ≤ ‖X m‖ from hmmax (right_mem_Icc.mpr hw.1))
  exact hx.trans_eq (by ring)

/-- Under the lower and upper exponential estimates of Step 3, a time p
with a nonzero growing coefficient and a small remainder exists before w. -/
theorem enter (hw : w ∈ Icc u j) (hj : j ≤ b)
    (small : (R + 1) * δ * (b-u) ≤ 1/2) (size : Size u j h D y X)
    (growth : 2 * (R+1) * R * (1 + R^2) * D^2 < Real.exp (h * (w-u))) :
    ∃ p ∈ Icc u w, ‖rest v X a p‖ ≤ |a p| ∧ a p ≠ 0 := by
  have hy := size.positive
  have hD := size.factor
  have hex : ∃ p ∈ Icc u w, ‖rest v X a p‖ ≤ |a p| := by
    by_contra! hn
    have hR := e.Rpos
    have hwle := e.before_entry ⟨hw.1,hw.2.trans hj⟩ small (fun r hr => (hn r hr).le)
    have hule := size.upper u (left_mem_Icc.mpr (hw.1.trans hw.2))
    let C := 2 * (R+1) * R * (1 + R^2)
    have hC : 0 ≤ C := by unfold C; positivity
    have hchain := (size.lower w hw).trans (mul_le_mul_of_nonneg_left
      (hwle.trans (mul_le_mul_of_nonneg_left hule hC)) hD.le)
    apply (not_lt_of_ge hchain)
    calc
      _ = (2 * (R+1) * R * (1+R^2) * D^2) * (y * Real.exp (h * (u-j))) := by ring
      _ < Real.exp (h * (w-u)) * (y * Real.exp (h * (u-j))) :=
        mul_lt_mul_of_pos_right growth (by positivity)
      _ = y * Real.exp (h * (w-j)) := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring
  obtain ⟨p,hp,hrest⟩ := hex
  refine ⟨p,hp,hrest,?_⟩
  intro hz
  have hle := e.decomposition p
  rw [hz,abs_zero] at hrest hle
  have hx : ‖X p‖ ≤ 0 := by linarith only [hle,hrest]
  have hl := (size.lower p ⟨hp.1,hp.2.trans hw.2⟩).trans (mul_nonpos_of_nonneg_of_nonpos hD.le hx)
  exact (not_lt_of_ge hl) (by positivity)

end Estimates


/-- Integrating factor, equal to 1 at entry. -/
def weight (h p t : ℝ) := Real.exp (-h * (t - p))

lemma weight_pos (h p t : ℝ) : 0 < weight h p t := Real.exp_pos _

@[simp] lemma weight_self (h p : ℝ) : weight h p p = 1 := by simp [weight]

lemma weight_antitone (hh : 0 ≤ h) (p : ℝ) : Antitone (weight h p) :=
  fun _ _ hr => Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (sub_le_sub_right hr p) (neg_nonpos.mpr hh))

lemma weight_deriv (h p t : ℝ) :
    HasDerivAt (weight h p) (weight h p t * -h) t := by
  have hd := (((hasDerivAt_id' t).sub_const p).const_mul (-h)).exp
  unfold weight
  simpa only [mul_one] using hd

lemma weight_mul (h p t b : ℝ) :
    weight h p t * Real.exp (h * (t-b)) = weight h p b := by
  unfold weight
  rw [← Real.exp_add]
  congr 1
  ring

namespace Estimates

variable (e : Estimates u b h R δ v X a a')
include e

/-- Uniform weighted bound for the growing coefficient's variation. -/
lemma weighted_coeff (hp : p ∈ Icc u b) (hM : 0 ≤ M)
    (bound : ∀ r ∈ Icc p b, weight h p r * ‖X r‖ ≤ M) (ht : t ∈ Icc p b) :
    |weight h p t * a t - a p| ≤ δ * (b-u) * M := by
  let f (r : ℝ) := weight h p r * a r
  let g (r : ℝ) := weight h p r * (a' r - h * a r)
  have hd : ∀ r ∈ Icc p b, HasDerivWithinAt f (g r) (Icc p b) r := by
    intro r hr
    have ha := (e.deriv r ⟨hp.1.trans hr.1,hr.2⟩).mono (Icc_subset_Icc hp.1 le_rfl)
    have hfg := (weight_deriv h p r).hasDerivWithinAt.mul ha
    convert hfg using 1
    unfold g
    ring
  have he : ∀ r ∈ Ico p b, ‖g r‖ ≤ δ * M := by
    intro r hr
    have hr' := Ico_subset_Icc_self hr
    unfold g
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (weight_pos _ _ _)]
    calc
      _ ≤ weight h p r * (δ * ‖X r‖) :=
        mul_le_mul_of_nonneg_left (e.error r ⟨hp.1.trans hr.1,hr.2.le⟩) (weight_pos _ _ _).le
      _ = δ * (weight h p r * ‖X r‖) := mul_left_comm _ _ _
      _ ≤ δ * M := mul_le_mul_of_nonneg_left (bound r hr') e.nonneg
  have hl := norm_image_sub_le_of_norm_deriv_le_segment' hd he t ht
  simp only [Real.norm_eq_abs,f,weight_self,one_mul] at hl
  exact hl.trans ((mul_le_mul_of_nonneg_left (sub_le_sub ht.2 hp.1)
    (mul_nonneg e.nonneg hM)).trans_eq (by ring))

/-- Duhamel's remainder bound with the weight at the observation time. -/
lemma weighted_rest (hp : p ∈ Icc u b) (entry : ‖rest v X a p‖ ≤ |a p|) (hM : 0 ≤ M)
    (bound : ∀ r ∈ Icc p b, weight h p r * ‖X r‖ ≤ M) (ht : t ∈ Icc p b) :
    weight h p t * ‖rest v X a t‖ ≤ R * weight h p t * |a p| + δ * (b-u) * M := by
  have hi : weight h p t * (∫ r in p..t, ‖X r‖) ≤ (b-u) * M := by
    apply integral_bound e.cont hp.1 ht hM
    intro r hr
    exact (mul_le_mul_of_nonneg_right (weight_antitone e.rate p hr.2) (norm_nonneg _)).trans
      (bound r ⟨hr.1,hr.2.trans ht.2⟩)
  have hpos := (weight_pos h p t).le
  calc
    _ ≤ weight h p t * (R * |a p| + δ * ∫ r in p..t, ‖X r‖) :=
      mul_le_mul_of_nonneg_left ((e.remainder p hp t ht).trans
        (add_le_add (mul_le_mul_of_nonneg_left entry e.Rpos.le) le_rfl)) hpos
    _ = R * weight h p t * |a p| + δ * (weight h p t * ∫ r in p..t, ‖X r‖) := by ring
    _ ≤ _ := by
      rw [mul_assoc δ]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hi e.nonneg)

/-- Taking a maximum on the full compact interval avoids the need for a
strict cone-exit argument. The factor 4R is independent of the entry time. -/
theorem weighted_bound (hp : p ∈ Icc u b) (entry : ‖rest v X a p‖ ≤ |a p|)
    (small : (R+1) * δ * (b-u) ≤ 1/2) :
    ∀ r ∈ Icc p b, weight h p r * ‖X r‖ ≤ 4 * R * |a p| := by
  have hc : Continuous (weight h p) := continuous_iff_continuousAt.mpr
    (fun t => (weight_deriv h p t).continuousAt)
  obtain ⟨m,hm,hmmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hp.2)
    (hc.continuousOn.mul (e.cont.norm.mono (Icc_subset_Icc hp.1 le_rfl)))
  let M := weight h p m * ‖X m‖
  have hM : 0 ≤ M := mul_nonneg (weight_pos _ _ _).le (norm_nonneg _)
  have bound : ∀ r ∈ Icc p b, weight h p r * ‖X r‖ ≤ M := fun _ hr => hmmax hr
  have ha : weight h p m * |a m| ≤ δ * (b-u) * M + |a p| := by
    have haux := abs_sub_abs_le_abs_sub (weight h p m * a m) (a p)
    rw [abs_mul,abs_of_pos (weight_pos _ _ _)] at haux
    linarith only [haux,e.weighted_coeff hp hM bound hm]
  have hr := e.weighted_rest hp entry hM bound hm
  have hw : weight h p m ≤ 1 := (weight_antitone e.rate p hm.1).trans_eq (weight_self _ _)
  have hb := mul_le_mul_of_nonneg_left (e.decomposition m) (weight_pos h p m).le
  have hsmall : M ≤ 2 * R * |a p| + (R+1) * δ * (b-u) * M := by
    have hwr := mul_le_mul_of_nonneg_right hw (mul_nonneg e.Rpos.le (abs_nonneg (a p)))
    have ha' := mul_le_mul_of_nonneg_left ha e.Rpos.le
    change weight h p m * ‖X m‖ ≤ _
    linarith only [hb,hr,hwr,ha']
  have hx := absorb hM small hsmall
  intro r hr
  exact (bound r hr).trans (hx.trans_eq (by ring))

end Estimates


/-- Finite inequalities on the scale. In the application η = Q^(-1/3).
Only the linear error (not the generator or the solution) needs to be small. -/
structure Accuracy (u w j b h R δ η : ℝ) : Prop where
  small : (R+1) * δ * (b-u) ≤ 1 / 2
  drift : 4 * R * δ * (b-u) * (1 + 2 * R) ≤ η
  decay : R * weight h w j ≤ η
  cap : η ≤ 1 / 2

private lemma compare (h : ℝ) (p t b : ℝ) (hv : ‖v‖ ≤ R) (X : ℝ → E) (a : ℝ → ℝ) :
    weight h p t * ‖X t - (Real.exp (h * (t-b)) * a b) • v‖ ≤
    weight h p t * ‖rest v X a t‖ + |weight h p t * a t - weight h p b * a b| * R := by
  let c := Real.exp (h * (t-b)) * a b
  have hident : X t - c • v = rest v X a t + (a t - c) • v := by
    rw [rest,sub_smul]
    abel
  have hac : |weight h p t * a t - weight h p b * a b| =
      weight h p t * |a t - c| := by
    rw [← weight_mul h p t b,mul_assoc (weight h p t),← mul_sub,abs_mul,abs_of_pos (weight_pos _ _ _)]
  change weight h p t * ‖X t - c • v‖ ≤ _
  rw [hident,hac]
  calc
    _ ≤ weight h p t * (‖rest v X a t‖ + ‖(a t - c) • v‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (weight_pos _ _ _).le
    _ ≤ weight h p t * (‖rest v X a t‖ + |a t - c| * R) := by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv (abs_nonneg _))) (weight_pos _ _ _).le
    _ = _ := by ring

namespace Estimates

variable (e : Estimates u b h R δ v X a a')
include e

/-- Relative late-time bound in terms of the terminal normalization.
The proof controls a single weighted supremum and never divides by
an intermediate-time coefficient. -/
theorem from_entry (hp : p ∈ Icc u w) (hw : w ≤ j) (hj : j ≤ b)
    (entry : ‖rest v X a p‖ ≤ |a p|) (hne : a p ≠ 0)
    (acc : Accuracy u w j b h R δ η) :
    a b ≠ 0 ∧ ∀ t ∈ Icc j b,
      ‖X t - (Real.exp (h * (t-b)) * a b) • v‖ ≤ 4 * η * (Real.exp (h * (t-b)) * |a b|) := by
  have hp' : p ∈ Icc u b := ⟨hp.1,hp.2.trans (hw.trans hj)⟩
  have hR := e.Rpos
  have hδ := e.nonneg
  have hu := sub_nonneg.mpr (hp'.1.trans hp'.2)
  have hpos := abs_pos.mpr hne
  let L := 4 * R * δ * (b-u)
  have hL : 0 ≤ L := by unfold L; positivity
  have hdr : L * (1 + 2 * R) ≤ η := acc.drift
  have hη : L ≤ η := le_trans (le_mul_of_one_le_right hL (by linarith only [hR])) hdr
  have hM : 0 ≤ 4 * R * |a p| := by positivity
  have bound := e.weighted_bound hp' entry acc.small
  have hg (t : ℝ) (ht : t ∈ Icc p b) :
      |weight h p t * a t - a p| ≤ L * |a p| :=
    (e.weighted_coeff hp' hM bound ht).trans_eq (by unfold L; ring)
  have hb := hg b (right_mem_Icc.mpr hp'.2)
  have hhalf : |a p| ≤ 2 * |weight h p b * a b| := by
    have ht := abs_sub_abs_le_abs_sub (a p) (weight h p b * a b)
    rw [abs_sub_comm] at ht
    linarith only [ht,hb,mul_le_mul_of_nonneg_right (hη.trans acc.cap) hpos.le]
  refine ⟨?_,?_⟩
  · intro hz
    rw [hz,mul_zero,abs_zero] at hhalf
    linarith only [hhalf,hpos]
  intro t ht
  have ht' : t ∈ Icc p b := ⟨hp.2.trans (hw.trans ht.1),ht.2⟩
  have hd : R * weight h p t ≤ η := by
    apply le_trans _ acc.decay
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (sub_le_sub ht.1 hp.2) (neg_nonpos.mpr e.rate))) hR.le
  have hg' : |weight h p t * a t - weight h p b * a b| ≤ 2 * L * |a p| := by
    calc
      _ ≤ |weight h p t * a t - a p| + |a p - weight h p b * a b| := abs_sub_le _ _ _
      _ ≤ L * |a p| + L * |a p| := by
        rw [abs_sub_comm (a p)]
        exact add_le_add (hg t ht') hb
      _ = _ := by ring
  have hr := e.weighted_rest hp' entry hM bound ht'
  have hr' : weight h p t * ‖rest v X a t‖ ≤ η * |a p| + L * |a p| :=
    hr.trans (add_le_add (mul_le_mul_of_nonneg_right hd hpos.le) (le_of_eq (by unfold L; ring)))
  apply (mul_le_mul_iff_right₀ (weight_pos h p t)).mp
  calc
    _ ≤ _ := compare h p t b e.vector X a
    _ ≤ η * |a p| + L * |a p| + (2 * L * |a p|) * R :=
      add_le_add hr' (mul_le_mul_of_nonneg_right hg' hR.le)
    _ ≤ 2 * η * |a p| := by linarith only [mul_le_mul_of_nonneg_right hdr hpos.le]
    _ ≤ 2 * η * (2 * |weight h p b * a b|) :=
      mul_le_mul_of_nonneg_left hhalf (mul_nonneg (by norm_num) (hL.trans hη))
    _ = _ := by
      rw [abs_mul,abs_of_pos (weight_pos _ _ _),← weight_mul h p t b]
      ring

/-- Proposition 4.6, Step 4, before normalization. -/
theorem terminal (hw : w ∈ Icc u j) (hj : j ≤ b)
    (size : Size u j h D y X)
    (growth : 2 * (R+1) * R * (1 + R^2) * D^2 < Real.exp (h * (w-u)))
    (acc : Accuracy u w j b h R δ η) :
    a b ≠ 0 ∧ ∀ t ∈ Icc j b,
      ‖X t - (Real.exp (h * (t-b)) * a b) • v‖ ≤ 4 * η * (Real.exp (h * (t-b)) * |a b|) := by
  obtain ⟨p,hp,entry,hne⟩ := e.enter hw hj acc.small size growth
  exact e.from_entry hp hw.2 hj entry hne acc

end Estimates


/-- The negative sign is part of the orientation of X₁ in (ev:wave). -/
def direction (F : ℝ) (v : E) := -(F⁻¹ • v)

def amplitude (r h b t : ℝ) := r * Real.exp (h * (t-b))

def normalizer (r F c : ℝ) := (-r / F) / c

lemma normalize {r F c θ : ℝ} (hc : c ≠ 0) :
    θ * c = -r / F ↔ θ = normalizer r F c := (eq_div_iff hc).symm

lemma scale_error {r F c ε θ : ℝ} (hr : 0 < r) (hF : 0 < F) (hε : 4 * η ≤ ε * F)
    (hθ : θ * c = -r / F)
    (err : ‖X t - (Real.exp (h * (t-b)) * c) • v‖ ≤ 4 * η * (Real.exp (h * (t-b)) * |c|)) :
    ‖θ • X t - amplitude r h b t • direction F v‖ ≤ ε * amplitude r h b t := by
  have hid : θ • ((Real.exp (h * (t-b)) * c) • v) = amplitude r h b t • direction F v := by
    rw [smul_smul,mul_left_comm,hθ,amplitude,direction,← neg_smul,smul_smul]
    congr 1
    ring
  have hs : |θ| * |c| = r / F := by
    rw [← abs_mul,hθ,abs_div,abs_neg,abs_of_pos hr,abs_of_pos hF]
  rw [← hid,← smul_sub,norm_smul,Real.norm_eq_abs]
  calc
    _ ≤ |θ| * (4 * η * (Real.exp (h * (t-b)) * |c|)) :=
      mul_le_mul_of_nonneg_left err (abs_nonneg _)
    _ = 4 * η * (Real.exp (h * (t-b)) * (|θ| * |c|)) := by ring
    _ = 4 * η * (Real.exp (h * (t-b)) * (r / F)) := by rw [hs]
    _ ≤ ε * F * (Real.exp (h * (t-b)) * (r / F)) :=
      mul_le_mul_of_nonneg_right hε (by positivity)
    _ = _ := by
      unfold amplitude
      rw [mul_comm (Real.exp _),← mul_assoc, mul_assoc ε F, mul_div_cancel₀ _ hF.ne',mul_assoc]

lemma scale_early {r F ε θ K P : ℝ} (hr : 0 < r) (hK : 0 ≤ K)
    (hP : K * (ε + ‖direction F v‖) ≤ P)
    (hj : ‖θ • X j - amplitude r h b j • direction F v‖ ≤ ε * amplitude r h b j)
    (early : ‖X t‖ ≤ K * ‖X j‖) :
    ‖θ • X t‖ ≤ P * amplitude r h b j := by
  have hpos : 0 < amplitude r h b j := mul_pos hr (Real.exp_pos _)
  calc
    _ ≤ K * ‖θ • X j‖ := by
      rw [norm_smul,norm_smul,mul_left_comm K]
      exact mul_le_mul_of_nonneg_left early (norm_nonneg _)
    _ ≤ K * (ε * amplitude r h b j + ‖amplitude r h b j • direction F v‖) := by
      apply mul_le_mul_of_nonneg_left _ hK
      exact (norm_le_norm_sub_add _ _).trans (add_le_add hj le_rfl)
    _ = K * (ε + ‖direction F v‖) * amplitude r h b j := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hpos]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hP hpos.le

/-- Initial and final normalizations are on the same real line. In
particular, a real scalar is forced by the value at b. The solution at j
used to estimate the early interval is the late solution's own trace. -/
theorem Estimates.ell (e : Estimates u b h R δ v X a a')
    (hw : w ∈ Icc u j) (hj : j ≤ b) (size : Size u j h D y X)
    (growth : 2 * (R+1) * R * (1 + R^2) * D^2 < Real.exp (h * (w-u)))
    (acc : Accuracy u w j b h R δ η)
    {s r F ε K P : ℝ} (hr : 0 < r) (hF : 0 < F) (hε : 4 * η ≤ ε * F)
    (hK : 0 ≤ K) (hP : K * (ε + ‖direction F v‖) ≤ P)
    (early : ∀ t ∈ Icc s j, ‖X t‖ ≤ K * ‖X j‖) :
    let θ := normalizer r F (a b)
    a b ≠ 0 ∧ (∀ d : ℝ, d * a b = -r / F ↔ d = θ) ∧
    (∀ t ∈ Icc s j, ‖θ • X t‖ ≤ P * amplitude r h b j) ∧
    (∀ t ∈ Icc j b, ‖θ • X t - amplitude r h b t • direction F v‖ ≤ ε * amplitude r h b t) := by
  intro θ
  obtain ⟨hb,herr⟩ := e.terminal hw hj size growth acc
  have hθ : θ * a b = -r / F := (normalize hb).mpr rfl
  have late := fun t ht => scale_error hr hF hε hθ (herr t ht)
  exact ⟨hb,fun _ => normalize hb,fun t ht =>
    scale_early hr hK hP (late j (left_mem_Icc.mpr hj)) (early t ht),late⟩


section Scale

open Real Filter

/-- The choice t₁ = S/2 suffices and avoids logarithmic rounding of t₁.
Thus h (w-u) = h (j-w) = c₀ L / 2. -/
def midpoint (S : ℝ) := -(2*S) + S/2

/-- Data needed for (ev:ell) at the prescribed scale. The exponent d
bounds the two comparison constants in Step 3 by Q^d. -/
structure Threshold (S h Q R d m V : ℝ) : Prop where
  time : midpoint S ∈ Icc (-(2*S)) (-S)
  join : -S ≤ 0
  large : 1 ≤ Q
  growth : 2 * (R+1) * R * (1 + R^2) * (Q^d)^2 < exp (h * (midpoint S - -(2*S)))
  error : Accuracy (-(2*S)) (midpoint S) (-S) 0 h R (R * Q^(-(1/2) : ℝ)) (Q^(-(1/3) : ℝ))
  late : 4 * Q^(-(1/3) : ℝ) ≤ Q^(-(1/4) : ℝ) * m
  early : Q^d * (Q^(-(1/4) : ℝ) + V) ≤ Q^(d+1)

variable {S Q d m V L C c f : ℝ}

private theorem drift_bound (hQ : 1 ≤ Q) (hR : 1 ≤ R) (hS : 0 ≤ S)
    (drift : 24 * R^3 * S ≤ Q^(1/6 : ℝ)) :
    4 * R * (R * Q^(-(1/2) : ℝ)) * (0 - -(2*S)) * (1 + 2 * R) ≤ Q^(-(1/3) : ℝ) := by
  have hq := zero_lt_one.trans_le hQ
  have hr := zero_lt_one.trans_le hR
  calc
    _ ≤ 4 * R * (R * Q^(-(1/2) : ℝ)) * (0 - -(2*S)) * (3 * R) :=
      mul_le_mul_of_nonneg_left (by linarith only [hR]) (by rw [sub_neg_eq_add,zero_add]; positivity)
    _ = 24 * R^3 * S * Q^(-(1/2) : ℝ) := by ring
    _ ≤ Q^(1/6 : ℝ) * Q^(-(1/2) : ℝ) := mul_le_mul_of_nonneg_right drift (by positivity)
    _ = _ := by rw [← Real.rpow_add hq]; norm_num

private theorem decay_bound (hQ : 1 ≤ Q) (hR : R ≤ Q)
    (decay : Q^2 ≤ exp (h * S / 2)) :
    R * weight h (midpoint S) (-S) ≤ Q ^ (-(1/3) : ℝ) := by
  have hq := zero_lt_one.trans_le hQ
  rw [weight, show -h * (-S - midpoint S) = -(h*S/2) by unfold midpoint; ring,
    Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  apply le_trans _ (mul_le_mul_of_nonneg_left decay (by positivity))
  rw [← Real.rpow_natCast, ← Real.rpow_add hq]
  exact hR.trans (Real.self_le_rpow_of_one_le hQ (by norm_num))

theorem finite (hQ : 1 ≤ Q) (hR : 1 ≤ R) (hS : 0 ≤ S)
    (power : 8 * R^4 < Q) (drift : 24 * R^3 * S ≤ Q^(1/6 : ℝ))
    (cap : 2 ≤ Q^(1/3 : ℝ)) (growth : Q^(1+2*d) ≤ exp (h * S / 2))
    (decay : Q^2 ≤ exp (h * S / 2)) (late : 4 ≤ Q^(1/12 : ℝ) * m) (early : 1 + V ≤ Q) :
    Threshold S h Q R d m V := by
  have hq := zero_lt_one.trans_le hQ
  have hr := zero_lt_one.trans_le hR
  have hrq : R ≤ Q := by
    calc
      R ≤ R^4 := le_self_pow₀ hR (by norm_num)
      _ ≤ 8 * R^4 := le_mul_of_one_le_left (by positivity) (by norm_num)
      _ ≤ _ := power.le
  have hd := drift_bound hQ hR hS drift
  have hcap : Q^(-(1/3) : ℝ) ≤ 1/2 := by
    rw [Real.rpow_neg hq.le, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) cap
  refine ⟨by unfold midpoint; constructor <;> linarith, neg_nonpos.mpr hS, hQ, ?_,
    ⟨?_,hd,decay_bound hQ hrq decay,hcap⟩,?_,?_⟩
  · have h1 : R+1 ≤ 2*R := by linarith only [hR]
    have h2 : 1+R^2 ≤ 2*R^2 := by linarith only [one_le_pow₀ hR (n := 2)]
    have hprod : 2 * (R+1) * R * (1 + R^2) < Q := by
      calc
        _ ≤ 2 * (2*R) * R * (2*R^2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1
            (by norm_num)) hr.le) h2 (by positivity) (by positivity)
        _ = 8 * R^4 := by ring
        _ < _ := power
    apply lt_of_lt_of_le (mul_lt_mul_of_pos_right hprod (by positivity))
    rw [show h * (midpoint S - -(2*S)) = h * S / 2 by unfold midpoint; ring]
    apply le_of_eq_of_le _ growth
    rw [Real.rpow_add hq,Real.rpow_one,mul_comm (2:ℝ) d,← Real.rpow_mul_natCast hq.le d 2]
    norm_num
  · apply le_trans _ (hd.trans hcap)
    simp only [sub_neg_eq_add,zero_add]
    apply le_trans _ (le_mul_of_one_le_right (by positivity) (by linarith only [hr]))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith only [hR]) (by positivity)) (by positivity)
  · calc
      _ ≤ Q^(1/12 : ℝ) * m * Q^(-(1/3) : ℝ) := mul_le_mul_of_nonneg_right late (by positivity)
      _ = _ := by rw [mul_right_comm,← Real.rpow_add hq]; norm_num
  · rw [Real.rpow_add_one hq.ne']
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (add_le_add (Real.rpow_le_one_of_one_le_of_nonpos hQ (by norm_num)) le_rfl).trans early

/-- The scale used throughout §§4 and 5. -/
def Qof (L : ℝ) := Real.exp (Real.log L ^ 2)

private theorem absorb_power (C : ℝ) (n : ℕ) {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ L : ℝ in atTop, C * L^n < Qof L ^ β := by
  filter_upwards [eventually_gt_atTop C, eventually_gt_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop ((n+1 : ℝ) / β)] with L hl h1 hlog
  have hL := zero_lt_one.trans h1
  calc
    _ < L^(n+1) := by
      rw [pow_succ,mul_comm C]
      exact mul_lt_mul_of_pos_left hl (by positivity)
    _ ≤ _ := by
      rw [Qof,← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,
        Real.log_rpow (Real.exp_pos _),Real.log_exp]
      push_cast
      convert mul_le_mul_of_nonneg_right ((div_le_iff₀' hβ).mp hlog)
        (Real.log_nonneg h1.le) using 1
      ring

private theorem absorb_Q (d : ℝ) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, Qof L ^ d ≤ exp (c * L / 2) := by
  have hl := ((isLittleO_log_rpow_rpow_atTop 2 zero_lt_one).const_mul_left d).def
    (show 0 < c/2 by positivity)
  filter_upwards [eventually_gt_atTop 0,hl] with L hL h
  rw [show (2:ℝ) = (↑(2:ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_one,
    Real.norm_of_nonneg hL.le] at h
  rw [Qof,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,Real.exp_le_exp]
  linarith only [(Real.le_norm_self _).trans h]

set_option maxRecDepth 4096 in
/-- The threshold is uniform for f ≥ f₀ > 0. R = C L^40 may dominate
the projection, vector and coefficient estimates separately. -/
theorem eventual_threshold {f₀ : ℝ} (hc : 0 < c) (hf₀ : 0 < f₀) (hm : 0 < m)
    (hC : 1 ≤ C) (d V : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ f ≥ f₀,
      let h := f * (L^40)⁻¹
      let S := c * L / h
      Threshold S h (Qof L) (C * L^40) d m V := by
  filter_upwards [eventually_gt_atTop 1, absorb_power (8*C^4) 160 zero_lt_one,
    absorb_power (24*C^3*(c/f₀)) 161 (show (0:ℝ) < 1/6 by norm_num),
    absorb_power 2 0 (show (0:ℝ) < 1/3 by norm_num),
    absorb_Q (1+2*d) hc, absorb_Q 2 hc,
    absorb_power (4/m) 0 (show (0:ℝ) < 1/12 by norm_num),
    absorb_power (1+V) 0 zero_lt_one] with L hL hp hd hcap hg hdec hl he
  intro f hf h S
  have hpos := zero_lt_one.trans hL
  have hf' := hf₀.trans_le hf
  have hh : 0 < h := by unfold h; positivity
  have hS : 0 < S := by unfold S; positivity
  have hid : h * S = c * L := mul_div_cancel₀ _ hh.ne'
  have hq : 1 ≤ Qof L := Real.one_le_exp (sq_nonneg _)
  simp only [pow_zero,mul_one,Real.rpow_one] at hp hcap hl he
  rw [show (2:ℝ) = ↑(2:ℕ) by norm_num,Real.rpow_natCast] at hdec
  have hR := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (n := 40) hL.le)
  refine finite hq hR hS.le ?_ ?_ hcap.le ?_ ?_ ((div_le_iff₀ hm).mp hl.le) he.le
  · refine lt_of_eq_of_lt ?_ hp
    ring
  · have hsl : S ≤ (c / f₀) * L^41 := by
      calc
        S = (c / f) * L^41 := by
          unfold S h
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hc.le hf₀ hf)
          (by positivity)
    have hcp := zero_lt_one.trans_le hC
    refine (mul_le_mul_of_nonneg_left hsl (by positivity)).trans (le_of_eq_of_le ?_ hd.le)
    ring
  · rw [hid]; exact hg
  · rw [hid]; exact hdec

/-- Both estimates with the physical exponents of (ev:ell). -/
theorem ell_at_scale (hs : Threshold S h Q R d m V)
    (e : Estimates (-(2*S)) 0 h R (R * Q^(-(1/2) : ℝ)) v X a a')
    (size : Size (-(2*S)) (-S) h (Q^d) y X)
    {s r F : ℝ} (hr : 0 < r) (hF : 0 < F) (hm : m ≤ F)
    (hv : ‖direction F v‖ ≤ V) (early : ∀ t ∈ Icc s (-S), ‖X t‖ ≤ Q^d * ‖X (-S)‖) :
    let θ := normalizer r F (a 0)
    let ρ := fun t => r * Real.exp (h*t)
    a 0 ≠ 0 ∧ (∀ d : ℝ, d * a 0 = -r / F ↔ d = θ) ∧
    (∀ t ∈ Icc s (-S), ‖θ • X t‖ ≤ Q^(d+1) * ρ (-S)) ∧
    (∀ t ∈ Icc (-S) 0, ‖θ • X t - ρ t • direction F v‖ ≤ Q^(-(1/4) : ℝ) * ρ t) := by
  have hq := zero_lt_one.trans_le hs.large
  have hl := hs.late.trans (mul_le_mul_of_nonneg_left hm (by positivity))
  have hp := le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hv)
    (Real.rpow_pos_of_pos hq d).le) hs.early
  simpa only [amplitude,sub_zero] using e.ell hs.time hs.join size hs.growth hs.error
    hr hF hl (Real.rpow_pos_of_pos hq d).le hp early

end Scale


section Duhamel

open NormedSpace
variable [CompleteSpace E] {A : ℝ → E →L[ℝ] E} {B q : E →L[ℝ] E}

/-- Duhamel for a projected homogeneous trajectory, with the frozen
generator B. It suffices that q commutes with B and the original trajectory
is continuously differentiable on the closed interval. -/
theorem projected_duhamel (hA : ContinuousOn A (Icc u b))
    (hX : ∀ r ∈ Icc u b, HasDerivWithinAt X (A r (X r)) (Icc u b) r)
    (comm : ∀ x, B (q x) = q (B x))
    (hp : p ∈ Icc u b) (ht : t ∈ Icc p b) :
    q (X t) = exp ((t-p) • B) (q (X p)) +
      ∫ r in p..t, exp ((t-r) • B) (q ((A r - B) (X r))) := by
  let Φ (r : ℝ) := exp ((t-r) • B)
  let Z (r : ℝ) := Φ r (q (X r))
  let f (r : ℝ) := Φ r (q ((A r - B) (X r)))
  have ds (r : ℝ) : HasDerivAt Φ (-(Φ r * B)) r := by
    have he := hasDerivAt_exp_smul_const B (t-r)
    have hv := he.scomp r ((hasDerivAt_id' r).const_sub t)
    simpa only [one_smul,neg_smul] using! hv
  have hc : ContinuousOn X (Icc u b) := fun r hr => (hX r hr).continuousWithinAt
  have hsub := Icc_subset_Icc hp.1 ht.2
  have hZ (r : ℝ) (hr : r ∈ Icc p t) : HasDerivWithinAt Z (f r) (Icc p t) r := by
    have hv := q.hasFDerivAt.comp_hasDerivWithinAt r ((hX r (hsub hr)).mono hsub)
    have hw := (ds r).hasDerivWithinAt.clm_apply hv
    refine hw.congr_deriv ?_
    change -(Φ r (B (q (X r)))) + Φ r (q (A r (X r))) = Φ r (q (A r (X r) - B (X r)))
    rw [map_sub, map_sub,comm, sub_eq_neg_add]
  have hi : ContinuousOn f (Icc p t) := by
    have hs : ContinuousOn Φ (Icc p t) := fun r _ => (ds r).continuousAt.continuousWithinAt
    exact hs.clm_apply (continuousOn_const.clm_apply
      (((hA.sub continuousOn_const).clm_apply hc).mono hsub))
  have he : (∫ r in p..t, f r) = Z t - Z p := by
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right _ _
      (hi.intervalIntegrable_of_Icc ht.1)
    · rw [uIcc_of_le ht.1]
      exact fun r hr => (hZ r hr).continuousWithinAt
    · intro r hr
      rw [min_eq_left ht.1,max_eq_right ht.1] at hr
      exact ((hZ r (Ioo_subset_Icc_self hr)).hasDerivAt
        (Icc_mem_nhds hr.1 hr.2)).hasDerivWithinAt
  have hz : Z t = q (X t) := by simp [Z,Φ]
  change q (X t) = Z p + ∫ r in p..t, f r
  rw [he,hz,add_sub_cancel]

/-- Quantitative form, using the norm of S(t) q only for t ≥ 0. -/
theorem projected_bound (hA : ContinuousOn A (Icc u b))
    (hX : ∀ r ∈ Icc u b, HasDerivWithinAt X (A r (X r)) (Icc u b) r)
    (comm : ∀ x, B (q x) = q (B x)) (idem : ∀ x, q (q x) = q x)
    (forward : ∀ s : ℝ, s ≥ 0 → ∀ z, ‖exp (s • B) (q z)‖ ≤ R * ‖z‖)
    (err : ∀ r ∈ Icc u b, R * ‖(A r - B) (X r)‖ ≤ δ * ‖X r‖)
    (hp : p ∈ Icc u b) (ht : t ∈ Icc p b) :
    ‖q (X t)‖ ≤ R * ‖q (X p)‖ + δ * ∫ r in p..t, ‖X r‖ := by
  have hsub := Icc_subset_Icc hp.1 ht.2
  have hc : ContinuousOn X (Icc u b) := fun r hr => (hX r hr).continuousWithinAt
  have hf : Continuous (fun r => exp ((t-r) • B)) := by
    apply continuous_iff_continuousAt.mpr
    intro r
    exact ((hasDerivAt_exp_smul_const B (t-r)).scomp r
      ((hasDerivAt_id' r).const_sub t)).continuousAt
  have hi : ContinuousOn (fun r => exp ((t-r) • B) (q ((A r - B) (X r)))) (Icc p t) :=
    hf.continuousOn.clm_apply (continuousOn_const.clm_apply
      (((hA.sub continuousOn_const).clm_apply hc).mono hsub))
  rw [projected_duhamel hA hX comm hp ht]
  apply le_trans (norm_add_le _ _)
  apply add_le_add
  · simpa only [idem] using forward (t-p) (sub_nonneg.mpr ht.1) (q (X p))
  · rw [← intervalIntegral.integral_const_mul]
    apply le_trans (intervalIntegral.norm_integral_le_integral_norm ht.1)
    apply intervalIntegral.integral_mono_on ht.1 (hi.norm.intervalIntegrable_of_Icc ht.1)
      ((continuousOn_const.mul (hc.norm.mono hsub)).intervalIntegrable_of_Icc ht.1)
    intro r hr
    exact (forward (t-r) (sub_nonneg.mpr hr.2) _).trans (err r (hsub hr))

end Duhamel


section Physical

open Gsqg.Weighted (Front H Pair)
open Gsqg.WeightedBlock (physical RealPair Regime)
open Gsqg.WeightedConjugacy (block)
open Gsqg.WeightedProjection (proj coeff)
open Gsqg.ModeScale (eigenmode)
open Gsqg.GraphSymmetry (reflect)
open Gsqg.WeightedGroup
open scoped ComplexConjugate

variable {F : Front} {r : Regime} {τ K G : ℝ} {z : H F × H F}
    {A : ℝ → Pair F →L[ℝ] Pair F} {Y : ℝ → Pair F}

/-- Real functional on the energy space, restricted below to the physical
fixed vectors. -/
def cPlus (F : Front) (z : H F × H F) (τ : ℝ) : Pair F →L[ℝ] ℝ :=
  Complex.reCLM.comp ((coeff F z τ).restrictScalars ℝ)

theorem coefficient_real (hz : RealPair F (physical r) τ z) (ht : τ ≠ 0)
    {x : Pair F} (hx : reflect F x = x) :
    ((cPlus F z τ x : ℝ) : ℂ) = coeff F z τ x := by
  have hn := GraphSymmetry.mode_fixed hz (-τ)
  have hi := GraphSymmetry.bracket_imaginary F hn hx
  rw [Indefinite.bracket_pair] at hi
  change conj (bracket F (eigenmode F z (-τ) Complex.I) x) =
    -bracket F (eigenmode F z (-τ) Complex.I) x at hi
  have he : conj (coeff F z τ x) = coeff F z τ x := by
    rw [coeff_bracket F z ht,map_div₀,hi,map_mul,map_mul,map_ofNat,Complex.conj_I,
      Complex.conj_ofReal,mul_neg,neg_mul,neg_div_neg_eq]
  have him := congrArg Complex.im he
  rw [Complex.conj_im] at him
  exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith only [him])

theorem coefficient_block (hz : RealPair F (physical r) τ z) (x : Pair F) :
    cPlus F z τ (block F (physical r) x) = (physical r).κ * τ * cPlus F z τ x := by
  change (coeff F z τ (block F (physical r) x)).re = _ * (coeff F z τ x).re
  rw [coeff_block F (physical r) hz,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]

theorem coefficient_bound (hc : ‖coeff F z τ‖ ≤ K) (x : Pair F) :
    |cPlus F z τ x| ≤ K * ‖x‖ :=
  (Complex.abs_re_le_norm _).trans ((coeff F z τ).le_of_opNorm_le hc x)

/-- Both inequalities of (ev:cone) for the actual frozen block and
real growing coefficient. K is a bound for the coefficient functional
and for the forward group on the complement. R may exceed K to absorb
the size of the perturbation constant in Lemma 4.4(ii). -/
theorem cone (hz : RealPair F (physical r) τ z) (ht : 0 < τ)
    (hG : Growth F (physical r) z τ G)
    (hP : G + ‖proj F z (-τ)‖ ≤ K) (hc : ‖coeff F z τ‖ ≤ K)
    (hv : ‖eigenmode F z τ Complex.I‖ ≤ R) (hK : K ≤ R) (hR : 1 ≤ R) (hδ : 0 ≤ δ)
    (hA : ContinuousOn A (Icc u b))
    (hY : ∀ t ∈ Icc u b, HasDerivWithinAt Y (A t (Y t)) (Icc u b) t)
    (hr : ∀ t ∈ Icc u b, reflect F (Y t) = Y t)
    (err : ∀ t ∈ Icc u b, K * ‖(A t - (block F (physical r)).restrictScalars ℝ) (Y t)‖ ≤
      δ * ‖Y t‖) :
    Estimates u b ((physical r).κ * τ) R δ (eigenmode F z τ Complex.I) Y
      (fun t => cPlus F z τ (Y t)) (fun t => cPlus F z τ (A t (Y t))) := by
  let B := (block F (physical r)).restrictScalars ℝ
  let q := ((1 : Pair F →L[ℂ] Pair F) - proj F z τ).restrictScalars ℝ
  have hrate := (mul_pos (physical r).hk ht).le
  have hcomm (x : Pair F) : B (q x) = q (B x) := by
    change block F (physical r) (x - proj F z τ x) =
      block F (physical r) x - proj F z τ (block F (physical r) x)
    rw [map_sub,proj_comm F _ hz]
  have hidem (x : Pair F) : q (q x) = q x := by
    change x - proj F z τ x - proj F z τ (x - proj F z τ x) = x - proj F z τ x
    rw [map_sub,(projections F _ hz ht.ne' x).1,sub_self,sub_zero]
  have hq (t : ℝ) (ht' : t ∈ Icc u b) : q (Y t) =
      rest (eigenmode F z τ Complex.I) Y (fun s => cPlus F z τ (Y s)) t := by
    change Y t - proj F z τ (Y t) = Y t - cPlus F z τ (Y t) • eigenmode F z τ Complex.I
    rw [WeightedProjection.proj_apply,RCLike.real_smul_eq_coe_smul (K := ℂ),
      RCLike.ofReal_eq_complex_ofReal,coefficient_real hz ht.ne' (hr t ht')]
  have hf (l : ℝ) (hl : 0 ≤ l) (x : Pair F) :
      ‖NormedSpace.exp (l • B) (q x)‖ ≤ K * ‖x‖ := by
    have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hrate hl))
    have hu := (hG.forward l).trans ((add_le_add le_rfl
      (mul_le_of_le_one_left (norm_nonneg _) he)).trans hP)
    have hx := (S F (physical r) l ∘L (1 - proj F z τ)).le_of_opNorm_le hu x
    rw [ContinuousLinearMap.comp_apply,S_apply] at hx
    exact hx
  refine ⟨hrate,hR,hδ,hv,fun t _ => coefficient_bound (hc.trans hK) _,
    fun t ht => (hY t ht).continuousWithinAt,?_,?_,?_⟩
  · intro t ht
    exact (cPlus F z τ).hasFDerivAt.comp_hasDerivWithinAt t (hY t ht)
  · intro t ht'
    rw [← coefficient_block hz,← map_sub]
    exact (coefficient_bound hc _).trans (err t ht')
  · intro s hs t ht'
    rw [← hq t ⟨hs.1.trans ht'.1,ht'.2⟩,← hq s hs]
    exact (projected_bound hA hY hcomm hidem hf err hs ht').trans
      (add_le_add (mul_le_mul_of_nonneg_right hK (norm_nonneg _)) le_rfl)

end Physical


section Line

variable [CompleteSpace E] {A : ℝ → E →L[ℝ] E} {x : E}

/-- Passing from the strong equation with zero source to its pointwise
one-sided derivative. -/
theorem homogeneous_derivative (hu : u ≤ b) (hA : ContinuousOn A (Icc u b))
    (hX : GraphExistence.Solves A (fun _ => 0) u b u x X) :
    ∀ t ∈ Icc u b, HasDerivWithinAt X (A t (X t)) (Icc u b) t := by
  have hs := left_mem_Icc.mpr hu
  have hm := (GraphExistence.solves_iff_mild hA intervalIntegrable_const hs).mp hX
  have hc := hA.clm_apply hm.1
  intro t ht
  have : Fact (t ∈ Icc u b) := ⟨ht⟩
  have hi := (hc.mono (uIcc_subset_Icc hs ht)).intervalIntegrable (μ := volume)
  have hd : HasDerivWithinAt (fun z => x + ∫ r in u..z, A r (X r)) (A t (X t)) (Icc u b) t :=
    (intervalIntegral.integral_hasDerivWithinAt_right hi
      (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hc t ht)).const_add x
  exact hd.congr_of_mem (fun z hz => by simpa only [add_zero] using hm.2 z hz) ht

omit [CompleteSpace E] in
theorem rescale (hX : GraphExistence.Solves A (fun _ => 0) u b u x X) (d : ℝ) :
    GraphExistence.Solves A (fun _ => 0) u b u (d • x) (fun t => d • X t) := by
  let f : E →L[ℝ] E := d • ContinuousLinearMap.id ℝ E
  have hf : ∀ t ∈ Icc u b, ∀ z, f (A t z) = A t (f z) := fun t _ z =>
    ((A t).map_smul d z).symm
  have he := GraphExistence.intertwine f hf hX
  simp only [map_zero] at he
  exact he

/-- Prescribe a real initial line and a terminal linear functional. -/
def OnLine (A : ℝ → E →L[ℝ] E) (u b : ℝ) (x : E) (q : E →L[ℝ] ℝ)
    (c : ℝ) (Y : ℝ → E) : Prop :=
  (∃ d : ℝ, GraphExistence.Solves A (fun _ => 0) u b u (d • x) Y) ∧ q (Y b) = c

theorem line_unique (hu : u ≤ b) (hA : ContinuousOn A (Icc u b))
    (hX : GraphExistence.Solves A (fun _ => 0) u b u x X) (q : E →L[ℝ] ℝ)
    (hn : q (X b) ≠ 0) (c : ℝ) :
    let Z := fun t => (c / q (X b)) • X t
    OnLine A u b x q c Z ∧ ∀ Y, OnLine A u b x q c Y → EqOn Z Y (Icc u b) := by
  intro Z
  refine ⟨⟨⟨_,rescale hX _⟩,?_⟩,?_⟩
  · exact ((q.map_smul _ _).trans (div_mul_cancel₀ _ hn))
  · rintro Y ⟨⟨d,hd⟩,hy⟩
    obtain ⟨_,_,hu'⟩ := GraphExistence.strong_exists_unique hA
      (g := fun _ => 0) intervalIntegrable_const (left_mem_Icc.mpr hu) (d • x)
    have he := (hu' _ (rescale hX d)).symm.trans (hu' Y hd)
    have he' : d * q (X b) = c :=
      (q.map_smul d (X b)).symm.trans ((congrArg q (he (right_mem_Icc.mpr hu))).trans hy)
    unfold Z
    rw [← (eq_div_iff hn).mpr he']
    exact he

end Line


section Data

open Gsqg.Weighted (Front H Pair)
open Gsqg.WeightedBlock (RealPair)
open Gsqg.WeightedConjugacy (block)
open Gsqg.WeightedProjection (proj coeff)
open Gsqg.ModeScale (eigenmode)
open Gsqg.GraphSymmetry (reflect)
open Gsqg.WeightedGroup (Growth)
open Gsqg.GraphEnergy (generator generator_continuousOn)
open Gsqg.GraphContinuity (Coeff)

variable {F : Front} {α s T Q m V d τ K G l U ρ N ε : ℝ} {z : H F × H F}
    {ha : 0 < α} {h1 : α < 1} {C : Coeff ε M s 0} {Y : ℝ → Pair F} {x : Pair F}

/-- The cost in (ev:frozen)(ii), evaluated at mode one. -/
def perturb (α l U : ℝ) := EvolutionDifference.cost α ((U+1)*(7/2)) / min 1 l

/-- All physical spectral inputs precede the choice of the time-dependent
trajectory. K = C₀ L^40 and R can be chosen as (1+perturb) K. -/
structure Frozen (F : Front) (ha : 0 < α) (h1 : α < 1)
    (f τ K G : ℝ) (z : H F × H F) : Prop where
  pos : 0 < τ
  eigen : RealPair F (Dispersion.input ha h1 (le_refl 0) f) τ z
  group : Growth F (Dispersion.input ha h1 (le_refl 0) f) z τ G
  projection : G + ‖proj F z (-τ)‖ ≤ K
  coefficient : ‖coeff F z τ‖ ≤ K
  vector : ‖eigenmode F z τ Complex.I‖ ≤ K

/-- The two-strip overlap in (Λ2). -/
structure Path (C : Coeff ε M s 0) (l U T Q : ℝ) : Prop where
  start : s ≤ -(2*T)
  time : 0 ≤ T
  large : 1 ≤ Q
  pos : 0 < l
  final : C.κ 0 ∈ Icc l U
  order : ∀ t ∈ Icc (-(2*T)) 0, C.κ 0 ≤ C.κ t
  late : ∀ t ∈ Icc (-(2*T)) 0, |C.κ t - C.κ 0| + C.B t ≤ Q^(-(1/2) : ℝ)

lemma Path.full (w : Path C l U T Q) : s ≤ 0 :=
  w.start.trans (neg_nonpos.mpr (mul_nonneg (by norm_num) w.time))

theorem Path.error (w : Path C l U T Q) (F : Front) (ha : 0 < α) (h1 : α < 1) :
    let P := Dispersion.input ha h1 (le_refl 0) (C.κ 0)
    ∀ t ∈ Icc (-(2*T)) 0, ∀ v : Pair F,
      ‖(generator F ha h1 (C.κ t) (C.B t) - (block F P).restrictScalars ℝ) v‖ ≤
        perturb α l U * Q^(-(1/2) : ℝ) * ‖v‖ := by
  intro P t ht v
  have hδ : Q^(-(1/2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos w.large (by norm_num)
  have he := EvolutionDifference.interval_block F ha h1
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) w.time) (show (1:ℝ) ∈ Ioc 0 (7/2) by norm_num)
    w.pos w.final hδ (fun t h => C.nonnegativeB t (Icc_subset_Icc_left w.start h))
    w.order w.late ⟨le_rfl,C.nonnegativeB 0 (right_mem_Icc.mpr w.full)⟩ t ht v
  simp only [mul_one] at he
  exact (EvolutionFrozen.norm_le_starNorm P.hk _).trans he

theorem Path.estimates (w : Path C l U T Q) (f : Frozen F ha h1 (C.κ 0) τ K G z)
    (hK : K ≤ R) (hR : 1 ≤ R) (hpert : K * perturb α l U ≤ R)
    (hx : reflect F x = x)
    (hY : GraphExistence.Solves (fun t => generator F ha h1 (C.κ t) (C.B t)) 0 s 0 s x Y) :
    let A := fun t => generator F ha h1 (C.κ t) (C.B t)
    Estimates (-(2*T)) 0 (C.κ 0 * τ) R (R * Q^(-(1/2) : ℝ))
      (eigenmode F z τ Complex.I) Y
      (fun t => cPlus F z τ (Y t)) (fun t => cPlus F z τ (A t (Y t))) := by
  intro A
  have hA : ContinuousOn A (Icc s 0) :=
    generator_continuousOn F ha h1 C.positiveκ C.contκ C.nonnegativeB C.contB
  have hD := homogeneous_derivative w.full hA hY
  have hreal := GraphSymmetry.invariant (c := C) (ha := ha) (h1 := h1)
    (left_mem_Icc.mpr w.full) hx intervalIntegrable_const
    (Filter.Eventually.of_forall fun _ => map_zero _) hY
  have hq := zero_lt_one.trans_le w.large
  have hr := zero_lt_one.trans_le hR
  have h₀ := (norm_nonneg _).trans f.coefficient
  have hw : Icc (-(2*T)) 0 ⊆ Icc s 0 := Icc_subset_Icc_left w.start
  have he : (Dispersion.input ha h1 (le_refl 0) (C.κ 0)).κ = C.κ 0 :=
    ite_eq_left (w.pos.trans_le w.final.1)
  have hc := cone (r := Dispersion.regime ha h1 (le_refl 0) (C.κ 0))
    (δ := R * Q^(-(1/2) : ℝ)) f.eigen f.pos f.group f.projection f.coefficient
    (f.vector.trans hK) hK hR (by positivity) (hA.mono hw)
    (Y := Y) (fun t ht => (hD t (hw ht)).mono hw) (fun t ht => hreal t (hw ht))
  rw [← he]
  apply hc
  intro t ht
  apply le_trans (mul_le_mul_of_nonneg_left (w.error F ha h1 t ht _) h₀)
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpert (by positivity)) (norm_nonneg _)



/-- The real line of initial values and the complex terminal coefficient
in Proposition 4.6; no initial scalar is specified in advance. -/
def Prescribed (A : ℝ → Pair F →L[ℝ] Pair F) (s : ℝ) (x : Pair F) (z : H F × H F)
    (τ ρ N : ℝ) (Z : ℝ → Pair F) : Prop :=
  (∃ d : ℝ, GraphExistence.Solves A 0 s 0 s (d • x) Z) ∧
  coeff F z τ (Z 0) = ((-ρ / N : ℝ) : ℂ)

set_option maxHeartbeats 550000 in
/-- Step 4 of (ev:wave) applied to the actual energy evolution. The size
and early-time estimates are the two outputs of Step 3 for the same Y.
The threshold is uniform over the compact final frequency range. -/
theorem Path.wave (w : Path C l U T Q) (f : Frozen F ha h1 (C.κ 0) τ K G z)
    (hK : K ≤ R) (hR : 1 ≤ R) (hpert : K * perturb α l U ≤ R)
    (hx : reflect F x = x)
    (hY : GraphExistence.Solves (fun t => generator F ha h1 (C.κ t) (C.B t)) 0 s 0 s x Y)
    (size : Size (-(2*T)) (-T) (C.κ 0 * τ) (Q^d) y Y)
    (early : ∀ t ∈ Icc s (-T), ‖Y t‖ ≤ Q^d * ‖Y (-T)‖)
    (hs : Threshold T (C.κ 0 * τ) Q R d m V)
    (hρ : 0 < ρ) (hm : 0 < m) (hN : m ≤ N)
    (hv : ‖direction N (eigenmode F z τ Complex.I)‖ ≤ V) :
    let θ := normalizer ρ N (cPlus F z τ (Y 0))
    let Z := fun t => θ • Y t
    let A := fun t => generator F ha h1 (C.κ t) (C.B t)
    let amp := fun t => ρ * Real.exp (C.κ 0 * τ * t)
    cPlus F z τ (Y 0) ≠ 0 ∧
    Prescribed A s x z τ ρ N Z ∧
    (∀ W, Prescribed A s x z τ ρ N W → EqOn Z W (Icc s 0)) ∧
    (∀ t ∈ Icc s 0, reflect F (Z t) = Z t) ∧
    (∀ t ∈ Icc s (-T), ‖Z t‖ ≤ Q^(d+1) * amp (-T)) ∧
    (∀ t ∈ Icc (-T) 0, ‖Z t - amp t • direction N (eigenmode F z τ Complex.I)‖ ≤
      Q^(-(1/4) : ℝ) * amp t) := by
  intro θ Z A amp
  have hA : ContinuousOn A (Icc s 0) :=
    generator_continuousOn F ha h1 C.positiveκ C.contκ C.nonnegativeB C.contB
  obtain ⟨hn,_,he,hl⟩ := ell_at_scale hs (w.estimates f hK hR hpert hx hY) size
    hρ (hm.trans_le hN) hN hv early
  have hreal := GraphSymmetry.invariant (c := C) (ha := ha) (h1 := h1)
    (left_mem_Icc.mpr w.full) hx intervalIntegrable_const
    (Filter.Eventually.of_forall fun _ => map_zero _) hY
  have hz (t : ℝ) (ht : t ∈ Icc s 0) : reflect F (Z t) = Z t := by
    change reflect F (θ • Y t) = θ • Y t
    rw [map_smul,hreal t ht]
  obtain ⟨hZ,huniq⟩ := line_unique w.full hA hY (cPlus F z τ) hn (-ρ/N)
  refine ⟨hn,⟨hZ.1,?_⟩,?_,hz,he,hl⟩
  · rw [← coefficient_real f.eigen f.pos.ne' (hz 0 (right_mem_Icc.mpr w.full))]
    exact congrArg Complex.ofReal hZ.2
  · rintro W ⟨hW,hw⟩
    apply huniq
    exact ⟨hW,congrArg Complex.re hw⟩

end Data



section Uniform

open Filter

def enlarged (α l U C : ℝ) := C * (1 + |perturb α l U|)

/-- All enlargements of the constants in the cone proof can be made
before fixing the scale, the thickness and the time-dependent paths. -/
theorem uniform {c l m C : ℝ} (hc : 0 < c) (hl : 0 < l) (hm : 0 < m)
    (hC : 1 ≤ C) (α U d V : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ f ≥ l,
      let h := f * (L^40)⁻¹
      let T := c * L / h
      let K := C * L^40
      let R := enlarged α l U C * L^40
      K ≤ R ∧ 1 ≤ R ∧ K * perturb α l U ≤ R ∧ Threshold T h (Qof L) R d m V := by
  have hcp := zero_lt_one.trans_le hC
  have hE : C ≤ enlarged α l U C :=
    le_mul_of_one_le_right hcp.le (le_add_of_nonneg_right (abs_nonneg _))
  have hp : C * perturb α l U ≤ enlarged α l U C :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      (le_add_of_nonneg_left zero_le_one)) hcp.le
  filter_upwards [eventual_threshold hc hl hm (hC.trans hE) d V, eventually_ge_atTop 1]
    with L he hL
  intro f hf h T K R
  have hpow := one_le_pow₀ hL (n := 40)
  refine ⟨mul_le_mul_of_nonneg_right hE (zero_le_one.trans hpow),
    one_le_mul_of_one_le_of_one_le (hC.trans hE) hpow,?_,he f hf⟩
  exact le_trans (mul_right_comm C (L^40) _).le
    (mul_le_mul_of_nonneg_right hp (zero_le_one.trans hpow))

end Uniform

end Gsqg.WaveCone

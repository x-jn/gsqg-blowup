module

public import Gsqg.HyperplaneGrowth
public import Gsqg.GraphSymmetry
public import Gsqg.EvolutionPhysical

@[expose] public section

/-!
# Step 3 of Proposition 4.6

Use the same homogeneous solution X with X(a) = i Y(a)ᵇ on each
truncated interval. Its nonzero bracket fixes the scalar in the selection
lemma at every possible terminal time. Applying that lemma before
dividing by the norm of Y gives a two-sided product estimate. Comparison
at the joining time alone gives the early bound on the full interval.
-/

noncomputable section
open MeasureTheory Set

namespace Gsqg.WaveDrift

open Weighted (Front Pair H)
open Indefinite (bracket flat correction target)
open GraphInitial (diagonal)
open HyperplaneGrowth (Terminal selected_until power)

variable {F : Front} {α Q a b j S h r : ℝ} {d : ℕ} {κ B : ℝ → ℝ}
variable {ha : 0 < α} {h1 : α < 1} {X Y : ℝ → Pair F}

/-- Exponent used for both the early bound and (ev:ellsize).
The exponent r is the one supplied by the estimates of the normal Y. -/
def cost (d : ℕ) (r : ℝ) := (power d : ℝ) + r

theorem cost_nonneg (d : ℕ) (hr : 0 ≤ r) : 0 ≤ cost d r := by
  unfold cost
  positivity

theorem cost_power (hQ : 0 < Q) (d : ℕ) (r : ℝ) :
    Q ^ cost d r = Q ^ power d * Q ^ r := by
  rw [cost,Real.rpow_add hQ,Real.rpow_natCast]

theorem cost_ge (hQ : 1 ≤ Q) (d : ℕ) (hr : 0 ≤ r) :
    Q ^ power d ≤ Q ^ cost d r ∧ Q ^ r ≤ Q ^ cost d r := by
  have hn := zero_lt_one.trans_le hQ
  rw [cost_power hn]
  exact ⟨le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hQ hr),
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ hQ)⟩

def initial (y : Pair F) := Complex.I • (flat (H F)).op y
def charge (y : Pair F) : ℂ := Complex.I * (‖y‖:ℂ)^2

theorem norm_charge (y : Pair F) : ‖charge y‖ = ‖y‖^2 := by
  rw [charge,norm_mul,Complex.norm_I,one_mul,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _)]

theorem initial_eq {y : Pair F} (hy : y ≠ 0) :
    initial y = correction (flat (H F)) y (charge y) := by
  have hn := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hy))
  rw [correction,charge,mul_div_cancel_right₀ _ hn]
  rfl

/-- The bracket and one estimate for *every* earlier endpoint, with
no normalization by an unproved nonzero component of X. -/
structure Comparison (a j Q : ℝ) (d : ℕ) (X Y : ℝ → Pair F) : Prop where
  positive : 0 < ‖Y a‖^2
  conserved : ∀ s ∈ Icc a j, bracket (flat (H F)) (Y s) (X s) = charge (Y a)
  lower : ∀ s ∈ Icc a j, ‖Y a‖^2 ≤ ‖Y s‖ * ‖X s‖
  upper : ∀ s ∈ Icc a j, ∀ t ∈ Icc a s, ‖Y s‖ * ‖X t‖ ≤ Q ^ power d * ‖Y a‖^2


theorem comparison (Hq : EvolutionGrowth.Regime α Q a b d κ B) (hj : j ∈ Icc a b)
    (hY : Indefinite.Solves (flat (H F)) κ (fun t => diagonal F ha h1 (κ t) (B t)) Y a j)
    (ht : Terminal F ha h1 (κ j) (B j) (Y j))
    (hX : GraphExistence.Solves (fun t => GraphEnergy.generator F ha h1 (κ t) (B t))
      (fun _ => 0) a b a (initial (Y a)) X) :
    Comparison a j Q d X Y := by
  have Hr := Hq.restrict le_rfl hj.1 hj.2
  have hy := Hr.earlier hY ht.ne ht.null ht.nonneg
  have hn := (hy a (left_mem_Icc.mpr hj.1)).1
  have hg : IntervalIntegrable (fun _ => (0:Pair F)) volume a b := intervalIntegrable_const
  have htarget (s t : ℝ) :
      target (flat (H F)) Y (fun _ => 0) s (charge (Y a)) t = charge (Y a) := by
    simp [target,bracket]
  have Haux (s : ℝ) (hs : s ∈ Icc a j) :
      bracket (flat (H F)) (Y s) (X s) = charge (Y a) ∧
        ∀ t ∈ Icc a s, ‖Y s‖ * ‖X t‖ ≤ Q ^ power d * ‖Y a‖^2 := by
    have Hs : s ∈ Icc a b := ⟨hs.1,hs.2.trans hj.2⟩
    have hYs := Indefinite.restrict_solution _ le_rfl hs.2 hY
    obtain ⟨hne,hnull,hpos⟩ := hy s hs
    have hsol : GraphExistence.Solves (fun t => GraphEnergy.generator F ha h1 (κ t) (B t))
        (fun _ => 0) a b a (correction (flat (H F)) (Y a)
          (target (flat (H F)) Y (fun _ => 0) s (charge (Y a)) a)) X := by
      rw [htarget,← initial_eq hn]
      exact hX
    obtain ⟨he,hu⟩ := selected_until Hq Hs hYs ⟨hne,hnull,hpos⟩ hg hsol
    refine ⟨(he s (right_mem_Icc.mpr hs.1)).trans (htarget _ _),?_⟩
    intro t ht
    have he' := hu t ht
    simp only [norm_zero,intervalIntegral.integral_zero,add_zero,norm_charge,
      ← mul_div_assoc] at he'
    rw [mul_comm]
    exact (le_div_iff₀ (norm_pos_iff.mpr hne)).mp he'
  refine ⟨sq_pos_of_pos (norm_pos_iff.mpr hn),fun s hs => (Haux s hs).1,?_,
    fun s hs => (Haux s hs).2⟩
  intro s hs
  rw [← norm_charge,← (Haux s hs).1]
  exact Indefinite.norm_bracket_le _ _ _

theorem Comparison.early (Hq : Comparison a j Q d X Y) (hQ : 1 ≤ Q) (hr : 0 ≤ r)
    (hj : a ≤ j) (t : ℝ) (ht : t ∈ Icc a j) :
    ‖X t‖ ≤ Q^cost d r * ‖X j‖ := by
  have hm := right_mem_Icc.mpr hj
  have hlow := Hq.lower j hm
  have hn := pos_of_mul_pos_left (Hq.positive.trans_le hlow) (norm_nonneg _)
  apply (mul_le_mul_iff_right₀ hn).mp
  refine (Hq.upper j hm t ht).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul (cost_ge hQ d hr).1 hlow (sq_nonneg _) (Real.rpow_nonneg
    (zero_le_one.trans hQ) _)


/-- Transfer the two estimates of Step 2 to X on the overlap. -/
theorem Comparison.size {u : ℝ} (Hq : Comparison a j Q d X Y)
    (hQ : 1 ≤ Q) (hr : 0 ≤ r) (ha : a ≤ u)
    (hY : ∀ t ∈ Icc u j, Real.exp (h*(j-t)) ≤ Q^r * ‖Y t‖ ∧
      ‖Y t‖ ≤ Q^r * Real.exp (h*(j-t))) :
    0 < Q ^ cost d r ∧ 0 < ‖Y a‖^2 ∧
    (∀ t ∈ Icc u j, ‖Y a‖^2 * Real.exp (h*(t-j)) ≤ Q^cost d r * ‖X t‖) ∧
    (∀ t ∈ Icc u j, ‖X t‖ ≤ Q^cost d r * ‖Y a‖^2 * Real.exp (h*(t-j))) := by
  have hp := zero_lt_one.trans_le hQ
  have he (t : ℝ) : Real.exp (h*(j-t)) * Real.exp (h*(t-j)) = 1 := by
    rw [← Real.exp_add,show h*(j-t)+h*(t-j) = 0 by ring,Real.exp_zero]
  refine ⟨Real.rpow_pos_of_pos hp _, Hq.positive,?_,?_⟩
  · intro t ht
    have hlow := Hq.lower t ⟨ha.trans ht.1,ht.2⟩
    calc
      _ ≤ (Q^r * Real.exp (h*(j-t)) * ‖X t‖) * Real.exp (h*(t-j)) :=
        mul_le_mul_of_nonneg_right (hlow.trans
          (mul_le_mul_of_nonneg_right (hY t ht).2 (norm_nonneg _))) (Real.exp_pos _).le
      _ = Q^r * ‖X t‖ := by
        rw [mul_right_comm _ _ ‖X t‖,mul_assoc,he,mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right (cost_ge hQ d hr).2 (norm_nonneg _)
  · intro t ht
    have hm : t ∈ Icc a j := ⟨ha.trans ht.1,ht.2⟩
    have hu := Hq.upper t hm t (right_mem_Icc.mpr hm.1)
    have hbound : Real.exp (h*(j-t)) * ‖X t‖ ≤ Q^cost d r * ‖Y a‖^2 := by
      refine (mul_le_mul_of_nonneg_right (hY t ht).1 (norm_nonneg _)).trans ?_
      rw [cost_power hp,mul_comm (Q^power d),mul_assoc,mul_assoc]
      exact mul_le_mul_of_nonneg_left hu (by positivity)
    calc
      _ = Real.exp (h*(j-t)) * ‖X t‖ * Real.exp (h*(t-j)) := by
        rw [mul_right_comm,he,one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le

/-- Construct both homogeneous solutions on the full time interval.
The normal Y has its value prescribed at j, whereas X starts at a. -/
theorem construct (Hq : EvolutionGrowth.Regime α Q a b d κ B) (hj : j ∈ Icc a b)
    {y : Pair F} (ht : Terminal F ha h1 (κ j) (B j) y) :
    let A := fun t => GraphEnergy.generator F ha h1 (κ t) (B t)
    ∃ Y X, GraphExistence.Solves A (fun _ => 0) a b j y Y ∧
      (∀ Z, GraphExistence.Solves A (fun _ => 0) a b j y Z → EqOn Y Z (Icc a b)) ∧
      GraphExistence.Solves A (fun _ => 0) a b a (initial (Y a)) X ∧
      (∀ Z, GraphExistence.Solves A (fun _ => 0) a b a (initial (Y a)) Z → EqOn X Z (Icc a b)) ∧
      Comparison a j Q d X Y := by
  intro A
  obtain ⟨_,hk⟩ := Hq.lipκ
  obtain ⟨_,hB⟩ := Hq.lipB
  have hc : ContinuousOn A (Icc a b) := GraphEnergy.generator_continuousOn F ha h1
    Hq.pos hk.continuousOn Hq.B_nonneg hB.continuousOn
  have hg : IntervalIntegrable (fun _ => (0 : Pair F)) volume a b := intervalIntegrable_const
  obtain ⟨Y,hY,hu⟩ := GraphExistence.strong_exists_unique hc hg hj y
  obtain ⟨X,hX,hv⟩ := GraphExistence.strong_exists_unique hc hg (left_mem_Icc.mpr Hq.ab)
    (initial (Y a))
  have hy : Indefinite.Solves (flat (H F)) κ (fun t => diagonal F ha h1 (κ t) (B t)) Y a b :=
    Hq.solves_iff.mp ⟨hY.1,rfl,hY.2.2⟩
  exact ⟨Y,X,hY,hu,hX,hv,comparison Hq hj (Indefinite.restrict_solution _ le_rfl hj.2 hy)
    (hY.2.1.symm ▸ ht) hX⟩


/-- One exponent in the cone and early estimates for the backward
comparison with constant Q. -/
theorem Comparison.step_three (Hq : Comparison a (-S) Q d X Y)
    (hQ : 1 ≤ Q) (ha : a ≤ -(2*S)) (hS : 0 ≤ S)
    (hY : ∀ t ∈ Icc (-(2*S)) (-S), Real.exp (h*(-S-t)) ≤ Q * ‖Y t‖ ∧
      ‖Y t‖ ≤ Q * Real.exp (h*(-S-t))) :
    let D := Q ^ cost d 1
    let y := ‖Y a‖^2
    0 < D ∧ 0 < y ∧
    (∀ t ∈ Icc (-(2*S)) (-S), y * Real.exp (h*(t- -S)) ≤ D * ‖X t‖) ∧
    (∀ t ∈ Icc (-(2*S)) (-S), ‖X t‖ ≤ D*y * Real.exp (h*(t- -S))) ∧
    (∀ t ∈ Icc a (-S), ‖X t‖ ≤ D * ‖X (-S)‖) := by
  obtain ⟨hp,hy,hl,hu⟩ := Hq.size (h := h) hQ zero_le_one ha (by
    rw [Real.rpow_one]
    exact hY)
  exact ⟨hp,hy,hl,hu,Hq.early hQ zero_le_one (by linarith only [ha,hS])⟩

open GraphSymmetry (reflect)
open WeightedBlock (Regime physical)

theorem real_solutions (Hq : EvolutionGrowth.Regime α Q a b d κ B) (hj : j ∈ Icc a b)
    {v : H F} (hv : Weighted.Nonnegative F v)
    (hY : GraphExistence.Solves (fun t => GraphEnergy.generator F ha h1 (κ t) (B t))
      (fun _ => 0) a b j (WithLp.toLp 2 (0,Complex.I • v)) Y)
    (hX : GraphExistence.Solves (fun t => GraphEnergy.generator F ha h1 (κ t) (B t))
      (fun _ => 0) a b a (initial (Y a)) X) :
    (∀ t ∈ Icc a b, reflect F (Y t) = Y t) ∧
    (∀ t ∈ Icc a b, reflect F (X t) = X t) := by
  have hv' := GraphSymmetry.ground_fixed (F := F) (v := v) (hv.mono fun _ ht => ht.2)
  have hy := GraphSymmetry.invariant (c := GraphEndpoint.coefficients Hq) (ha := ha) (h1 := h1)
    hj hv' intervalIntegrable_const (Filter.Eventually.of_forall fun _ => map_zero _) hY
  have ht := left_mem_Icc.mpr Hq.ab
  exact ⟨hy,GraphSymmetry.invariant (c := GraphEndpoint.coefficients Hq) (ha := ha) (h1 := h1)
    ht (GraphSymmetry.wave_fixed F (hy a ht)) intervalIntegrable_const
    (Filter.Eventually.of_forall fun _ => map_zero _) hX⟩


/-- Feed the actual early crossing into the construction of the two
solutions. The chosen v is a real, nonnegative unit ground vector. -/
theorem ground (ha : 0 < α) (h1 : α < 1) (hf : CriticalBand.Thin α F)
    (Hq : EvolutionGrowth.Regime α Q a b d κ B) (hj : j ∈ Icc a b)
    (hl : κ j < CriticalWindow.critical ha h1 hf (B j)) :
    let A := fun t => GraphEnergy.generator F ha h1 (κ t) (B t)
    let r : Regime := ⟨α,κ j,B j,ha,h1,Hq.pos j hj,Hq.B_nonneg j hj⟩
    WeightedBlock.m F (physical r) < 0 ∧
    ∃ v : H F, ModeGroundDerivative.Ground F r v ∧
    ∃ Y X, GraphExistence.Solves A (fun _ => 0) a b j (WithLp.toLp 2 (0,Complex.I • v)) Y ∧
      (∀ Z, GraphExistence.Solves A (fun _ => 0) a b j (WithLp.toLp 2 (0,Complex.I • v)) Z →
        EqOn Y Z (Icc a b)) ∧
      GraphExistence.Solves A (fun _ => 0) a b a (initial (Y a)) X ∧
      (∀ Z, GraphExistence.Solves A (fun _ => 0) a b a (initial (Y a)) Z → EqOn X Z (Icc a b)) ∧
      Comparison a j Q d X Y ∧ (∀ t ∈ Icc a b, reflect F (Y t) = Y t) ∧
      (∀ t ∈ Icc a b, reflect F (X t) = X t) := by
  intro A r
  have hc := CriticalWindow.critical_spec ha h1 hf (Hq.B_nonneg j hj)
  have hm : WeightedBlock.m F (physical r) < 0 := by
    rw [← HyperplaneGrowth.input_eq]
    exact hc.left _ ⟨r.hk,hl⟩
  obtain ⟨v,hn,hv,he,ht⟩ := HyperplaneGrowth.exists_ground_terminal F r hf hm
  obtain ⟨Y,X,hY,hu,hX,hw,hm'⟩ := construct Hq hj ht
  exact ⟨hm,v,⟨hn,hv,he⟩,Y,X,hY,hu,hX,hw,hm',real_solutions Hq hj hv hY hX⟩

/-- At k = 1 no rescaling remains in the coefficient path. -/
theorem slab {l CΛ c : ℝ} (w : EvolutionPhysical.Slab a S Q CΛ l κ B)
    (hc : 0 < c) (hl : c ≤ l) (hQ : EvolutionPhysical.threshold α c ≤ Q) :
    EvolutionGrowth.Regime α Q a 0 (EvolutionSelected.degree α CΛ) κ B := by
  obtain ⟨hQ',hQ''⟩ := max_le_iff.mp hQ
  have h₁ : 1 ≤ Q := (by norm_num : (1:ℝ) ≤ 5).trans ((le_max_left _ _).trans hQ')
  have hcut : 0 < EvolutionSelected.cutoff α CΛ := by
    unfold EvolutionSelected.cutoff
    linarith only [w.large,le_max_left (2*CΛ+3) (CΛ+3/α)]
  have hk := Real.rpow_le_one_of_one_le_of_nonpos h₁ (neg_nonpos.mpr hcut.le)
  have hg := EvolutionGrowth.Regime.of_Lambda1 (CΛ := CΛ) (C₁ := EvolutionSelected.cutoff α CΛ)
    (lam := κ) (B := B) w.start_neg hQ' hc (max_le_iff.mp hQ'').1 (hl.trans_eq w.final.symm)
    hk (by norm_num) w.nonnegative w.lip.choose_spec w.lipB.choose_spec w.anti w.antiB w.derivative
  simpa only [mul_one, EvolutionSelected.degree] using hg


end Gsqg.WaveDrift

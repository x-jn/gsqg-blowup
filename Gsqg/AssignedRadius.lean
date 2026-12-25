module

public import Gsqg.OldWidths

@[expose] public section

/-!
# The mask radius in the recursive map (ou:Mo)

The assigned matrix at index j determines the next radius on the whole
product of data and physical times. Its positive lower bound and its
upper bound are independent of the datum. No fixed-point or inactivity
assumption enters the construction.
-/

noncomputable section

namespace Gsqg.AssignedRadius
open Set Real Filter StripSpace StripSpace.Parameters StripSource StripMatrix
  MovingFrame OldWidths Outer
open scoped NNReal

variable {a : Parameters} {b c C γ : ℝ}

theorem width_small (hL : a.L = Scales.L b) (hlog : 8 ≤ log b) (hb : 0 < b)
    (j : ℕ) : 2 * a.width j ≤ 1 := by
  have hbase : 1 ≤ b := by linarith [Real.log_le_sub_one_of_pos hb]
  have hl : 1 ≤ a.L j := by
    rw [hL]
    exact hbase.trans (Scales.initial_le_L hbase j)
  rw [width,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul]
  linarith [Real.one_le_sqrt.mpr hl,Real.add_one_le_exp (√(a.L j))]

variable (p : Prediction a (b^40)) (v : Family a (b^40)) (j : ℕ)
  (hα : 0 < a.α) (h1 : a.α < 1) (hd : StripData.Conclusions a) (hT : 0 ≤ b^40)
  (hL : a.L = Scales.L b) (hγ : 0 < γ) (hγ' : γ ≤ 1) (hlog : 8 ≤ log b) (hb : 0 < b)
  (hM : ∀ x, M1 c C b j (p.frame v j hα h1 hd hT x))

include hlog hb hM in
theorem frame_bound (x : a.space) (t : Icc (0:ℝ) (b^40)) :
    (p.frame v j hα h1 hd hT x).δ (a.width j) t ≤ 2 * a.width j := by
  have hg := ((hM x).bounds hlog hb t t.property).1
  rw [(p.frame v j hα h1 hd hT x).g_zero] at hg
  rw [Frame.δ,div_le_iff₀ ((p.frame v j hα h1 hd hT x).positive _ t.property),
    mul_comm 2,mul_assoc]
  exact le_mul_of_one_le_right (Real.exp_pos _).le hg

/-- Radius for the next mask, strictly positive at every datum and time. -/
def radius : Radius a (b^40) where
  val z := γ * (p.frame v j hα h1 hd hT z.1).δ (a.width j) z.2
  continuous := continuous_const.mul (continuous_const.div
    (p.regular v j hα h1 hd hT).g fun z =>
      ((p.frame v j hα h1 hd hT z.1).positive _ z.2.property).ne')
  pos z := mul_pos hγ ((p.frame v j hα h1 hd hT z.1).δ_pos (w := a.width j) (exp_pos _) z.2.property)
  upper z := (mul_le_of_le_one_left
    ((p.frame v j hα h1 hd hT z.1).δ_pos (w := a.width j) (exp_pos _) z.2.property).le hγ').trans
      ((frame_bound p v j hα h1 hd hT hlog hb hM z.1 z.2).trans (width_small hL hlog hb j))

theorem radius_val (x : a.space) (t : Icc (0:ℝ) (b^40)) :
    (radius p v j hα h1 hd hT hL hγ hγ' hlog hb hM).val (x,t) =
      γ * (p.frame v j hα h1 hd hT x).δ (a.width j) t := rfl

theorem initial (x : a.space) :
    (radius p v j hα h1 hd hT hL hγ hγ' hlog hb hM).val (x,⟨0,le_rfl,hT⟩) =
      γ * a.width j := by
  rw [radius_val,Frame.δ]
  simp only [Frame.g_zero,div_one]

theorem terminal (x : a.space) :
    (radius p v j hα h1 hd hT hL hγ hγ' hlog hb hM).val (x,⟨b^40,hT,le_rfl⟩) =
      γ * (a.width j / p.stretch v j hα h1 hd hT x) := rfl

/-- Uniform positive lower bound including the terminal time. -/
theorem lower (hC : 1 ≤ C) (x : a.space) (t : Icc (0:ℝ) (b^40)) :
    γ * exp (-2*C*a.L j) ≤ (radius p v j hα h1 hd hT hL hγ hγ' hlog hb hM).val (x,t) := by
  have hl : 4 ≤ a.L j := by
    rw [hL]
    have hbase : 4 ≤ b := by linarith [Real.log_le_sub_one_of_pos hb]
    exact hbase.trans (Scales.initial_le_L (by linarith) j)
  obtain ⟨hg,hg'⟩ := (hM x).bounds hlog hb t t.property
  rw [(p.frame v j hα h1 hd hT x).g_zero] at hg
  have hR : p.stretch v j hα h1 hd hT x ≤ exp (C * a.L j) := by
    rw [hL]
    exact (hM x).grow.2
  have hpos : 1/2 ≤ (p.frame v j hα h1 hd hT x).g t := by linarith
  exact mul_le_mul_of_nonneg_left (Widths.width_bounds hC hl hpos hg' hR).1 hγ.le

/-- Apply directly with the width identity of the assigned exterior
geometry. The same scale then occurs in the mask and both moving boxes. -/
theorem source (m : Family.Frame a (b^40) C j)
    (hm : ∀ (x : a.space) (t : Icc 0 (b^40)),
      m.δ (x,t) = (p.frame v j hα h1 hd hT x).δ (a.width j) t)
    (z : a.space × Icc 0 (b^40)) :
    (radius p v j hα h1 hd hT hL hγ hγ' hlog hb hM).val z = γ * m.δ z :=
  congrArg (γ * ·) (hm z.1 z.2).symm

/-- In the completed sequence the mask radii are the physical widths
required by `OldWidths.projected` and `PredictionWidths.later`. -/
theorem physical {P : ℕ → Prediction a (b^40)} (he : P j = p)
    (x : a.space) (t : Icc (0:ℝ) (b^40)) :
    (radius p v j hα h1 hd hT hL hγ hγ' hlog hb hM).val (x,t) =
      γ * physicalWidth (fun i => (P i).frame v i hα h1 hd hT x) a.δ t (j+1) := by
  rw [radius_val]
  change _ = γ * ((P j).frame v j hα h1 hd hT x).δ (Widths.w (Scales.L b j)) t
  rw [he,show a.width j = Widths.w (Scales.L b j) from by rw [width,hL]; rfl]

/-- One recurrence step with the assigned cutoff, for arbitrary
central-field output A and the prescribed retraction budgets. -/
theorem successor {P : ℕ → Prediction a (b^40)} (he : P j = p)
    (H : ℝ) (A : C(a.space × Icc 0 (b^40),Mat)) (hA : ∀ z, traceless (A z))
    (t₀ : Icc (0:ℝ) (b^40)) (ρ L : ℝ≥0)
    (hnext : P (j+1) = p.successor v j hα h1 hd hT H A hA
      (radius p v j hα h1 hd hT hL hγ hγ' hlog hb hM) t₀ ρ L)
    (x : a.space) (t : Icc (0:ℝ) (b^40)) :
    (P (j+1)).radius.val (x,t) =
      γ * physicalWidth (fun i => (P i).frame v i hα h1 hd hT x) a.δ t (j+1) := by
  rw [hnext]
  exact physical p v j hα h1 hd hT hL hγ hγ' hlog hb hM he x t

/-- The time-slice premise supplied to the matrix induction. The base
case uses the constant radius of the first strip. The next case uses
only the frame of its immediate predecessor. -/
theorem sequence (P : ℕ → Prediction a (b^40))
    (h : ∀ i x, M1 c C b i ((P i).frame v i hα h1 hd hT x))
    (hf : ∀ z, (P 0).radius.val z = γ * a.δ)
    (hs : ∀ i, (P (i+1)).radius =
      radius (P i) v i hα h1 hd hT hL hγ hγ' hlog hb (h i))
    (x : a.space) (i : ℕ) (t : Icc (0:ℝ) (b^40)) :
    (P i).radius.val (x,t) =
      γ * physicalWidth (fun k => (P k).frame v k hα h1 hd hT x) a.δ t i := by
  cases i with
  | zero => exact hf (x,t)
  | succ i =>
    rw [hs i]
    exact physical (P i) v i hα h1 hd hT hL hγ hγ' hlog hb (h i) (P := P) rfl x t

include hM hL in
/-- The same terminal length supplies the stretch coordinate of the map. -/
theorem stretch_bounds (x : a.space) :
    p.stretch v j hα h1 hd hT x ∈ Icc (exp (c * a.L j)) (exp (C * a.L j)) := by
  rw [hL]
  exact (hM x).grow

end Gsqg.AssignedRadius

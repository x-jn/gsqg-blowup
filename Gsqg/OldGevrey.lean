module

public import Gsqg.OldStrips
public import Gsqg.StripGevrey

@[expose] public section

/-!
# The older-strip part of the Gevrey estimate in ou:V0

Removing the exact affine part gives two powers of the physical radius at
order zero and one power at order one. Higher derivatives fall entirely on
the velocity. The constants in the factorials depend only on the analytic
estimate from ou:old, independently of the width and of the cutoff scale.
-/

noncomputable section

open Filter Set Metric Real
open scoped ContDiff Topology
namespace Gsqg.OldGevrey
open OldStrips MovingFrame StripRegions StripGevrey StripSource StripSpace
open Compactness (box fieldBounds)

variable {X : Type*} [TopologicalSpace X] {p : X} {N : Rect X}
  {α C d D r R H δ η K : ℝ} {V : Point → Point} {M : Mat} {x : Point}

theorem inverse_bound (N : Rect X) (p : X) : ‖N.inverse p‖ ≤ 2/N.δ p := by
  have hδ := N.pos p
  refine (N.inverse p).opNorm_le_bound (by positivity) ?_
  intro z
  have h := (N.forward_norm p (N.inverse p z)).1
  rw [N.forward_inverse] at h
  rw [div_mul_eq_mul_div, le_div_iff₀' hδ]
  exact h

theorem affine_high (hs : ContDiff ℝ ∞ V) (M : Mat) (n : ℕ) :
    ‖iteratedFDeriv ℝ (n+2) (V - ⇑M) x‖ = ‖iteratedFDeriv ℝ (n+2) V x‖ := by
  have h0 : ‖iteratedFDeriv ℝ (n+2) M x‖ = 0 := by
    rw [show n+2=n+1+1 from rfl, ← norm_iteratedFDeriv_fderiv,
      show fderiv ℝ M = fun _ => M from funext fun _ => M.hasFDerivAt.fderiv,
      iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
  rw [iteratedFDeriv_sub_apply ((hs.of_le (by simp)).contDiffAt)
    M.contDiff.contDiffAt,norm_eq_zero.mp h0,sub_zero]

/-- Cost of the two low derivative orders and the factor passing from
the maximum norm to Euclidean length. -/
def cost (C : ℝ) := 64 * analytic C 1 + 2

def base (C : ℝ) := 2 * max 1 C

theorem cost_ge (hC : 0 < C) : 2 ≤ cost C := by
  unfold cost
  exact le_add_of_nonneg_left (by unfold analytic; positivity)

theorem base_ge (C : ℝ) : 1 ≤ base C := by
  unfold base
  linarith [le_max_left 1 C]

theorem factor_ge (C : ℝ) (n : ℕ) :
    1 ≤ base C ^ (n+1) * (n.factorial : ℝ)^2 :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (base_ge C))
    (one_le_pow₀ (by exact_mod_cast Nat.factorial_pos n))

theorem order_bound (hC : 0 < C) (hH : 0 < H) (hR : 1 ≤ R)
    (hr : 0 < r) (hδ : 0 < δ) (hd : 0 < d) (hdR : d ≤ R) (hfit : 4*δ*R ≤ r)
    (hx : ‖x‖ ≤ 4*δ*R) (hs : ContDiff ℝ ∞ V)
    (hh : ∀ n : ℕ, ‖iteratedFDeriv ℝ (n+1) V x‖ ≤ analytic C n * H * (r^n)⁻¹)
    (h₀ : ‖V x - M x‖ ≤ analytic C 1 * H / r * ‖x‖^2)
    (h₁ : ‖fderiv ℝ V x - M‖ ≤ analytic C 1 * H / r * ‖x‖) (n : ℕ) :
    2 * (2/δ * (‖iteratedFDeriv ℝ n (V - ⇑M) x‖ * (2*δ)^n)) * d^n ≤
      cost C * (H * (δ/r) * R^2) * (base C ^ (n+1) * (n.factorial : ℝ)^2) := by
  have hA : 0 ≤ analytic C 1 := by unfold analytic; positivity
  have hR' : 0 < R := zero_lt_one.trans_le hR
  have hK : 64 * analytic C 1 ≤ cost C := le_add_of_nonneg_right (by norm_num)
  have hc := (show (0:ℝ) ≤ 2 by norm_num).trans (cost_ge hC)
  have hB := zero_lt_one.trans_le (base_ge C)
  have hlow (m : ℕ) : 64 * analytic C 1 * (H * (δ/r) * R^2) ≤
      cost C * (H * (δ/r) * R^2) * (base C ^ (m+1) * (m.factorial : ℝ)^2) :=
    (mul_le_mul_of_nonneg_right hK (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) (factor_ge _ _))
  match n with
  | 0 =>
    rw [norm_iteratedFDeriv_zero, Pi.sub_apply, pow_zero, pow_zero]
    apply le_trans _ (hlow 0)
    calc
      _ ≤ 2 * (2/δ * (analytic C 1 * H / r * (4*δ*R)^2 * 1)) * 1 := by
        have he := h₀.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hx 2) (by positivity))
        gcongr
      _ = _ := by field_simp; ring
  | 1 =>
    rw [norm_iteratedFDeriv_one, fderiv_sub (hs.differentiable (by simp) x)
      M.differentiableAt, M.hasFDerivAt.fderiv, pow_one, pow_one]
    apply le_trans _ (hlow 1)
    calc
      _ ≤ 2 * (2/δ * (analytic C 1 * H / r * (4*δ*R) * (2*δ))) * R := by
        have he := h₁.trans (mul_le_mul_of_nonneg_left hx (by positivity))
        gcongr
      _ = 32 * analytic C 1 * (H*(δ/r)*R^2) := by field_simp; ring
      _ ≤ _ := by gcongr; norm_num
  | n+2 =>
    rw [affine_high hs]
    have hsmall : δ / r * d ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hr]
      linarith [mul_le_mul_of_nonneg_left hdR hδ.le, mul_pos hδ hR']
    have hsmall' := pow_le_one₀ (show 0 ≤ δ / r * d by positivity) hsmall (n := n)
    have hfac : ((n+2).factorial : ℝ) ≤ ((n+2).factorial : ℝ)^2 :=
      le_self_pow₀ (by exact_mod_cast Nat.factorial_pos _) (by norm_num)
    have hmain : 2*C ≤ base C := mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
    calc
      _ ≤ 2 * (2/δ * (analytic C (n+1) * H * (r^(n+1))⁻¹ * (2*δ)^(n+2))) * d^(n+2) := by
        have h := hh (n+1)
        gcongr
      _ = 2 * (H * (δ/r) * d^2) *
          ((2*C)^(n+2+1) * (↑(n+2).factorial:ℝ)) * (δ/r*d)^n := by
        unfold analytic
        simp only [pow_add,mul_pow,div_pow]
        field_simp
      _ ≤ 2 * (H * (δ/r) * d^2) *
          ((2*C)^(n+2+1) * (↑(n+2).factorial:ℝ)) :=
        mul_le_of_le_one_right (by positivity) hsmall'
      _ ≤ _ := by
        have hco := cost_ge hC
        gcongr

/-- Estimate every mixed derivative after subtracting the true first
derivative and moving to the new strip coordinates. -/
theorem rescaled_bound (N : Rect X) (p : X) (hC : 0 < C) (hH : 0 < H) (hR : 1 ≤ R)
    (hr : 0 < r) (hd : 0 < d) (hdR : d ≤ R) (hfit : 4*N.δ p*R ≤ r)
    (hs : ContDiff ℝ ∞ V)
    (hh : ∀ x : Point, ‖x‖ ≤ r →
      (∀ n : ℕ, ‖iteratedFDeriv ℝ (n+1) V x‖ ≤ analytic C n * H * (r^n)⁻¹) ∧
      ‖fderiv ℝ V x - M‖ ≤ analytic C 1 * H / r * ‖x‖ ∧
      ‖V x - M x‖ ≤ analytic C 1 * H / r * ‖x‖^2)
    (he : cost C * (H * (N.δ p / r) * R^2) ≤ η * D ^ (-α/2))
    (w : List (Fin 2)) (hx : x ∈ Compactness.box R) :
    Kernel.radius (MixedDeriv.jet w (N.inverse p ∘ (V - ⇑M) ∘ N.forward p) x) ≤
      η * fieldBounds α D (base C) d w.length := by
  have hδ := N.pos p
  have hsmall : ‖N.forward p x‖ ≤ 4*N.δ p*R := by
    refine (N.forward_norm p x).2.trans ?_
    rw [show 4*N.δ p*R = 2*N.δ p * (2*R) by ring]
    exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) (by positivity)
  obtain ⟨hhh,h₁,h₀⟩ := hh _ (hsmall.trans hfit)
  have hdiff : ContDiff ℝ ∞ (V - ⇑M) := hs.sub M.contDiff
  have hcomp := (N.inverse p).contDiff.comp (hdiff.comp (N.forward p).contDiff)
    (n := ∞)
  refine (jet_radius hcomp.contDiffAt w).trans ?_
  have hder := comp_bound (z := x) isOpen_univ hdiff.contDiffOn
    (N.forward p) (N.inverse p) (mem_univ _) w.length
  have hder' := hder.trans (mul_le_mul (inverse_bound _ _)
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (forward_bound N p) w.length)
      (norm_nonneg _)) (by positivity) (by positivity))
  rw [fieldBounds, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hder' (by norm_num : (0:ℝ) ≤ 2))
    (pow_nonneg hd.le _)).trans ?_
  refine (order_bound hC hH hR hr hδ hd hdR hfit hsmall hs hhh h₀ h₁ w.length).trans ?_
  rw [← mul_assoc η, ← mul_assoc η, mul_assoc (η * _) (_ ^ _) (_ ^ _)]
  exact mul_le_mul_of_nonneg_right he (by have := base_ge C; positivity)

theorem scalar_scale {l : ℝ} (h1 : α < 1) (hη : 0 < η)
    (hD : 1 ≤ D) (hu : D ≤ outer l) (hDR : D ≤ R) (hR' : R ≤ outer l * outer l)
    (hH : 0 < H) (hH' : H ≤ outer l) (hk : K ≤ η * outer l) (h4 : 4 ≤ outer l)
    (hδ : 0 < δ) (hr : 0 < r) (hw : δ ≤ exp (-(9/10)*√l) * r) :
    4 * δ * R ≤ r ∧ K * (H*(δ/r)*R^2) ≤ η * D ^ (-α/2) := by
  have hs := sqrt_nonneg l
  have h₀ : 0 < outer l := exp_pos _
  have hD' : 0 < D := zero_lt_one.trans_le hD
  have hθ := (div_le_iff₀ hr).mpr hw
  have hRpos : 0 < R := hD'.trans_le hDR
  constructor
  · calc
      _ ≤ outer l * (exp (-(9/10)*√l) * r) * (outer l * outer l) := by gcongr
      _ = exp (√l/10 + -(9/10)*√l + (√l/10 + √l/10)) * r := by
        rw [outer,exp_add,exp_add,exp_add]; ring
      _ ≤ r := mul_le_of_le_one_left hr.le (Real.exp_le_one_iff.mpr (by linarith))
  · calc
      _ ≤ η * outer l * (outer l * exp (-(9/10)*√l) * (outer l * outer l)^2) := by gcongr
      _ = η * exp (6*(√l/10)+ -(9/10)*√l) := by
        rw [outer,exp_add,show (6:ℝ)=(6:ℕ) by norm_num,Real.exp_natCast_mul]
        ring
      _ ≤ η * (outer l)⁻¹ := by
        rw [outer,← Real.exp_neg]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hη.le
      _ ≤ _ := mul_le_mul_of_nonneg_left ((inv_anti₀ hD' hu).trans (by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hD (by linarith))) hη.le

theorem uniform_scale (hα : 0 < α) (h1 : α < 1) (hη : 0 < η) :
    ∀ᶠ b : ℝ in atTop, ∀ j : ℕ,
    let l := Scales.L b j
    let R := Widths.Rb α l
    let D := Scales.D α b j
    1 ≤ R ∧ D ≤ R ∧ ∀ δ r : ℝ, 0 < δ → 0 < r → δ ≤ exp (-(9/10)*√l) * r →
      4 * δ * R ≤ r ∧
      K * (Scales.H b j * (δ/r) * R^2) ≤ η * D ^ (-α/2) := by
  have he := Scales.all_strips (Scales.Q_subpower (N := 2002)
    (show (0:ℝ) < 1/10 by norm_num) (show (0:ℝ) < 1/2 by norm_num))
  have ht : Tendsto outer atTop atTop := Real.tendsto_exp_atTop.comp
    (Real.tendsto_sqrt_atTop.atTop_div_const (by norm_num : (0:ℝ)<10))
  filter_upwards [threshold 0, he,
    Scales.all_strips (ht.eventually_ge_atTop (max 4 (K/η)))]
    with b hb hq hd j
  intro l R D
  have hs := sqrt_nonneg l
  have h₀ : 0 < outer l := exp_pos _
  have hD : 1 ≤ D := Real.one_le_exp (by positivity)
  have hD' : 0 < D := zero_lt_one.trans_le hD
  have hu : D ≤ outer l := Real.exp_le_exp.mpr
    (by
      change α/100 * √l ≤ √l/10
      linarith [mul_le_mul_of_nonneg_right (by linarith : α/100 ≤ 1/10) hs])
  have hR : R = D * Scales.Q b (j+1)^1000 := rfl
  have hDR : D ≤ R := by
    rw [hR]
    exact le_mul_of_one_le_right hD'.le (one_le_pow₀ (Scales.one_le_Q b _))
  have hq' : Scales.Q b (j+1)^2002 ≤ outer l := by
    rw [outer,sqrt_eq_rpow,← Real.rpow_natCast,Scales.Q,Scales.L_succ,
      show (↑(2002:ℕ) : ℝ) = 2002 by norm_num,show l ^ (1/2 : ℝ) / 10 =
      1 / 10 * l ^ (1/2 : ℝ) by ring]
    exact hq j
  have hR' : R ≤ outer l * outer l := by
    rw [hR]
    exact mul_le_mul hu ((pow_le_pow_right₀ (Scales.one_le_Q _ _)
      (by norm_num : 1000 ≤ 2002)).trans hq') (pow_nonneg (Scales.Q_pos _ _).le _) h₀.le
  have hk : K ≤ η * outer l :=
    (div_le_iff₀' hη).mp ((le_max_right _ _).trans (hd j))
  have h4 : 4 ≤ outer l := (le_max_left _ _).trans (hd j)
  refine ⟨hD.trans hDR,hDR,?_⟩
  intro δ r hδ hr hw
  have hH' : Scales.H b j ≤ outer l := (hb j).2.2.1.trans
    ((pow_le_pow_right₀ (Scales.one_le_Q _ _) (by norm_num : 2 ≤ 2002)).trans hq')
  exact scalar_scale h1 hη hD hu hDR hR' (Scales.H_pos b j) hH' hk h4 hδ hr hw


/-- Estimate (ou:Vgoal) for the full normalized older-strip field on the whole
closed box. The Gevrey constant precedes η, the threshold and the family. -/
theorem old_goal {A : ℝ} (hα : 0 < α) (h1 : α < 1) (hA : 0 ≤ A) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ η : ℝ, 0 < η → ∀ᶠ b : ℝ in atTop,
    ∀ {a : Parameters} {T : ℝ}, a.α = α → a.L 0 = b →
      StripData.Conclusions a → ∀ {v : Family a T} {p : a.space × Icc 0 T}
      {j : ℕ} {R : ℕ → ℝ}, Prefix v p j R A →
      ∀ N : Rect (a.space × Icc 0 T),
      N.δ p ≤ exp (-(9/10)*√(Scales.L b j)) * R j →
      ∀ M : a.space × Icc 0 T → Mat,
      M p = fderiv ℝ (Synthesis.velocity a.α (v.centeredSum j p)) 0 →
      ∀ d : ℝ, 0 < d → d ≤ Scales.D α b j →
      ∀ w : List (Fin 2), ∀ x ∈ Compactness.box (Widths.Rb α (Scales.L b j)),
        Kernel.radius (MixedDeriv.jet w (oldTerm v j M N p) x) ≤
          η * fieldBounds α (Scales.D α b j) B d w.length := by
  obtain ⟨C,hC,he⟩ := estimates hα h1 hA
  refine ⟨base C,base_ge C,?_⟩
  intro η hη
  filter_upwards [uniform_scale (K := cost C) hα h1 hη,eventually_gt_atTop 0,
    Real.tendsto_log_atTop.eventually_ge_atTop 8] with b hs hb hlog
  intro a T ha hL h v p j R hp N hw M hm d hd hdD w x hx
  subst α
  rw [← HeatVelocity.velocity_eq_synthesis hα h1 (centered_smooth v j p)] at hm
  obtain ⟨hR,hDR,hnum⟩ := hs j
  obtain ⟨hfit,hcost⟩ := hnum _ _ (N.pos p) (hp.positive j le_rfl) hw
  refine rescaled_bound (M := M p) N p hC (Scales.H_pos b j) hR
    (hp.positive j le_rfl) hd (hdD.trans hDR) hfit
    (prefix_smooth v p hα h1 h j) ?_ hcost w hx
  intro y hy
  have hh := he (a := a) rfl h (hL.symm ▸ hlog) (hL.symm ▸ hb) hp hy
  rw [hL] at hh
  rw [hm]
  exact ⟨hh.1,hh.2.2.1,hh.2.2.2⟩

/-- The choice η = 1/3 together with the required smoothness in (ou:V0). -/
theorem old_third {A : ℝ} (hα : 0 < α) (h1 : α < 1) (hA : 0 ≤ A) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ b : ℝ in atTop,
    ∀ {a : Parameters} {T : ℝ}, a.α = α → a.L 0 = b →
      StripData.Conclusions a → ∀ {v : Family a T} {p : a.space × Icc 0 T}
      {j : ℕ} {R : ℕ → ℝ}, Prefix v p j R A →
      ∀ N : Rect (a.space × Icc 0 T),
      N.δ p ≤ exp (-(9/10)*√(Scales.L b j)) * R j →
      ∀ M : a.space × Icc 0 T → Mat,
      M p = fderiv ℝ (Synthesis.velocity a.α (v.centeredSum j p)) 0 →
      ∀ d : ℝ, 0 < d → d ≤ Scales.D α b j →
      Third α (Scales.D α b j) B d (Widths.Rb α (Scales.L b j))
        (oldTerm v j M N p) := by
  obtain ⟨B,hB,ho⟩ := old_goal hα h1 hA
  refine ⟨B,hB,?_⟩
  filter_upwards [ho (1/3) (by norm_num)] with b hh
  intro a T ha hL h v p j R hp N hw M hm d hd hdD
  refine ⟨?_,hh ha hL h hp N hw M hm d hd hdD⟩
  have hvs := prefix_smooth v p (ha.symm ▸ hα) (ha.symm ▸ h1) h j
  have hc : ContDiff ℝ ∞ (oldTerm v j M N p) :=
    (N.inverse p).contDiff.comp ((hvs.sub (M p).contDiff).comp (N.forward p).contDiff)
  exact fun _ _ => hc.contDiffAt

end Gsqg.OldGevrey

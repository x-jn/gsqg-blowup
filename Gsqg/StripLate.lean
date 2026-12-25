module

public import Gsqg.StripFraction
public import Gsqg.Spread
public import Gsqg.Widths

@[expose] public section

/-!
# The later-strip estimate in Lemma 6.20

Outside N, the weighted mass is bounded by an explicit whole-plane integral.
Inside N one uses the exact area and derivatives of the analytic remainder.
No derivative falls on a transported scalar or on a moving indicator.
-/

noncomputable section
open Set Filter Metric Real Module MeasureTheory
open scoped Topology ContDiff

namespace Gsqg.StripLate
open StripRegions (Rect)
open StripEstimate StripGevrey StripFraction MixedDeriv MovingFrame

variable {α C A D d R γ B : ℝ} {ρ : ℝ → ℝ} {f : Field}
variable {X : Type*} [TopologicalSpace X]

section Mass

theorem weight_major (hα : 0 < α) (hd : 0 < d) (x : Point) :
    weight α d x ≤ Spread.shell α d d x + Spread.tail α d x := by
  have hr := Kernel.norm_le_radius x
  have he : -2-α ≤ 0 := by linarith
  by_cases h : ‖x‖ ≤ d
  · have hx : x ∈ Spread.rectangle d d := by
      rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at h
      exact ⟨abs_le.mp (h.1.trans (by linarith)),abs_le.mp h.2⟩
    refine le_trans ?_ (le_add_of_nonneg_right (Spread.tail_nonneg _ _ _))
    rw [Spread.shell,indicator_of_mem hx]
    exact Real.rpow_le_rpow_of_nonpos hd
      (le_add_of_nonneg_right ((norm_nonneg _).trans hr)) he
  · have hx : ‖x‖ ∈ Ioi d := lt_of_not_ge h
    refine le_trans ?_ (le_add_of_nonneg_left (Spread.shell_NN hd.le _ _ _))
    rw [Spread.tail,indicator_of_mem hx]
    exact Real.rpow_le_rpow_of_nonpos (hd.trans hx)
      (hr.trans (le_add_of_nonneg_left hd.le)) he

theorem mass_le (N : Rect X) (p : X) (s : Set Point) (hα : 0 < α) (hd : 0 < d)
    (hB : 0 ≤ B) (hf : ∀ y, ‖f y‖ ≤ B) (x : Point) :
    mass N p s f α d x ≤ B * ((8 + 8/α) * d^(-α)) := by
  obtain ⟨hi,hI⟩ := Spread.shell_mass α hd hd.le
  obtain ⟨hj,hJ⟩ := Spread.tail_mass hα hd
  let K := Spread.shell α d d + Spread.tail α d
  have hk : Integrable K := hi.add hj
  have kn (y) : 0 ≤ K y := add_nonneg (Spread.shell_NN hd.le _ _ _) (Spread.tail_nonneg _ _ _)
  have hPlane : (volume : Measure Point).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  have hh := (hk.comp_sub_left x).const_mul B
  have hb (y : Point) : ‖‖f (N.forward p y)‖ * weight α d (x-y)‖ ≤ B * K (x-y) := by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg _) (weight_nonneg _ hd _))]
    exact mul_le_mul (hf _) (weight_major hα hd _) (weight_nonneg _ hd _) hB
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hh.integrableOn (.of_forall hb)).trans
    ((setIntegral_le_integral hh (.of_forall (fun y => mul_nonneg hB (kn (x-y))))).trans_eq ?_)
  rw [integral_const_mul,integral_sub_left_eq_self]
  simp only [K,Pi.add_apply]
  rw [integral_add hi hj,hI,hJ,← Real.rpow_add_one hd.ne',show -1-α+1 = -α by ring]
  ring

end Mass

section Interior
variable (N : Rect X) (p : X)

theorem region_area (hr : 0 ≤ R) (hg : 0 ≤ γ) :
    volume.real (StripSource.region γ R) = 16*R*γ := by
  have h : StripSource.region γ R = Spread.rectangle R (2*γ) := by
    ext y
    simp [Spread.rectangle,StripSource.region,abs_le,Prod.le_def,and_assoc,and_left_comm,and_comm]
  rw [h,Spread.rectangle_mass hr (by positivity)]
  ring

theorem region_subset (hN : N.r p = 2*R ∧ N.s p = 2*γ) :
    N.forward p ⁻¹' (cell ∩ N.region p) ⊆ StripSource.region γ R := by
  intro x hx
  have hy := (N.mem_iff p _).mp hx.2
  rw [N.inverse_forward,hN.1,hN.2] at hy
  exact hy

theorem interior_kernel (hα : 0 < α) (h1 : α < 1) :
    ContDiffOn ℝ ∞ (regularScaled N p α) (N.forward p ⁻¹' HeatRegularity.box) :=
  (transpose (N.e p)).contDiff.comp_contDiffOn
    ((HeatAnalytic.regular_smooth hα h1).comp (N.forward p).contDiff.contDiffOn (fun _ h => h))

theorem interior_smooth (hα : 0 < α) (h1 : α < 1) (hf : ContDiff ℝ ∞ f)
    {x : Point} (hx : ‖N.forward p x‖ < π/2) :
    ContDiffAt ℝ ∞ (interiorTerm N p f α) x :=
  (scaled_convolution_smooth N p (s := cell ∩ N.region p) inter_subset_left hf
    (interior_kernel N p hα h1) hx).const_smul (N.δ p)

theorem interior_word (hα : 0 < α) (h1 : α < 1) (hf : ContDiff ℝ ∞ f)
    {x : Point} (hx : ‖N.forward p x‖ < π/2) (w : List (Fin 2)) :
    jet w (interiorTerm N p f α) x =
    N.δ p • ∫ y in N.forward p ⁻¹' (cell ∩ N.region p),
      f (N.forward p y) • jet w (regularScaled N p α) (x-y) := by
  rw [interiorTerm,jet_smul,Pi.smul_apply]
  exact congrArg (fun z : Point => N.δ p • z)
    (scaled_word N p inter_subset_left hf (interior_kernel N p hα h1) hx w)

end Interior


theorem interior_bound (hα : 0 < α) (h1 : α < 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ {X : Type*} [TopologicalSpace X] (N : Rect X) (p : X)
      {R γ B : ℝ}, 0 ≤ R → 0 ≤ γ → 0 ≤ B → (N.r p = 2*R ∧ N.s p = 2*γ) →
      ∀ {f : Field}, ContDiff ℝ ∞ f → (∀ y, ‖f y‖ ≤ B) →
      ∀ x : Point, ‖N.forward p x‖ < π/2 → ∀ w : List (Fin 2),
      Kernel.radius (jet w (interiorTerm N p f α) x) ≤
        2 * B * N.δ p * (16*R*γ) * A^(w.length+1) * w.length.factorial * N.δ p^w.length := by
  obtain ⟨A,hA,ha⟩ := HeatAnalytic.kernel_bounds hα h1
  refine ⟨2*A,by positivity,?_⟩
  intro X _ N p R γ B hr hg hB hN f hf hb x hx w
  have hδ := N.pos p
  let L := (2*A)^(w.length+1) * w.length.factorial * N.δ p^w.length
  have hL : 0 ≤ L := by unfold L;positivity
  let S := N.forward p ⁻¹' (cell ∩ N.region p)
  have hsub : S ⊆ StripSource.region γ R := region_subset N p hN
  have hm := (StripSource.region_compact γ R).measure_lt_top (μ := volume)
  have hv : volume.real S ≤ 16*R*γ :=
    (measureReal_mono hsub hm.ne).trans_eq (region_area hr hg)
  have hu (y : Point) (hy : y ∈ S) :
      ‖f (N.forward p y) • jet w (regularScaled N p α) (x-y)‖ ≤ B * L := by
    have hu := displacement N p hx (y := y) hy.1
    have hs := (interior_kernel N p hα h1).contDiffAt
      ((isOpen_ball.preimage (N.forward p).continuous).mem_nhds (HeatRegularity.box_mem hu))
    have hd := comp_bound isOpen_ball (HeatAnalytic.regular_smooth hα h1)
      (N.forward p) (transpose (N.e p)) (HeatRegularity.box_mem hu) w.length
    have he := (jet_bound hs w).trans hd
    rw [norm_smul]
    refine mul_le_mul (hb _) (he.trans ?_) (norm_nonneg _) hB
    refine (mul_le_mul (HeatCutoff.transpose_norm (N.unit p))
      (mul_le_mul (ha _ hu w.length).1 (pow_le_pow_left₀ (norm_nonneg _) (forward_bound N p) _)
        (by positivity) (by positivity)) (by positivity) (by norm_num)).trans_eq ?_
    unfold L
    rw [mul_pow,mul_pow]
    ring
  have hj := (norm_setIntegral_le_of_norm_le_const ((measure_mono hsub).trans_lt hm) hu).trans
    (mul_le_mul_of_nonneg_left hv (mul_nonneg hB hL))
  rw [interior_word N p hα h1 hf hx w]
  refine (Kernel.radius_le _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj hδ.le)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  unfold L
  ring

private theorem interior_coefficient {δ η : ℝ} (hd : 0 < d) (hδ : 0 < δ)
    (hs : δ*d ≤ 1) (hA : 0 < A) (hD : 0 < D) (hη : 0 ≤ η)
    (hb : B ≤ η * D^(-α/2)) (n : ℕ) :
    B * A^(n+1) * n.factorial * δ^n ≤ η * Compactness.fieldBounds α D A d n := by
  unfold Compactness.fieldBounds
  rw [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < d^n),mul_assoc _ (δ^n),← mul_pow,
    ← mul_assoc,← mul_assoc]
  have hfac : (n.factorial : ℝ) ≤ (n.factorial:ℝ)^2 := by
    have ht : (1:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
    nlinarith
  refine (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ A^(n+1))) (by positivity))
    (pow_le_one₀ (by positivity) hs) (by positivity) (by positivity)).trans ?_
  rw [mul_one]
  gcongr

section FixedScales

/-- The constant accounts for the two spatial integrals, the gradient
recovery at order zero and the area of N. -/
def loss (α A γ : ℝ) := 2 * (8 + 8/α) * (1 + 8*A) + 32 * γ

theorem loss_pos (hα : 0 < α) (hA : 0 < A) (hg : 0 ≤ γ) :
    0 < loss α A γ := by unfold loss;positivity

private theorem small_outside {δ : ℝ} (hα : 0 < α) (hA : 0 < A)
    (hg : 0 ≤ γ) (hδ : 0 < δ) (hd : 1 ≤ d) (hr : d ≤ R) (hb : 0 ≤ B) :
    (1+8*R*A/d) * (2 * (δ^(-α) * d * (B * ((8 + 8/α) * d^(-α))))) ≤
      loss α A γ * R * (δ^(-α)*B) := by
  have hd' : 0 < d := one_pos.trans_le hd
  have hr' := hd'.trans_le hr
  have he : d^(-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hd (neg_nonpos.mpr hα.le)
  calc
    _ = 2 * (8 + 8/α) * (d + 8*R*A) * (δ^(-α)*B) * d^(-α) := by field_simp
    _ ≤ 2 * (8 + 8/α) * (R + 8*R*A) * (δ^(-α)*B) * 1 := by gcongr
    _ = 2 * (8 + 8/α) * (1 + 8*A) * R * (δ^(-α)*B) := by ring
    _ ≤ _ := by
      unfold loss
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by positivity)) hr'.le) (by positivity)

private theorem small_inside {δ : ℝ} (hα : 0 < α) (hA : 0 < A)
    (hg : 0 ≤ γ) (hδ : 0 < δ) (hs : δ*d ≤ 1)
    (hd : 1 ≤ d) (hr : d ≤ R) (hb : 0 ≤ B) :
    2*B*δ*(16*R*γ) ≤ loss α A γ * R * (δ^(-α)*B) := by
  have hr' : 0 < R := one_pos.trans_le (hd.trans hr)
  have hδ' := (le_mul_of_one_le_right hδ.le hd).trans hs
  have h : δ ≤ δ^(-α) :=
    hδ'.trans (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ' (neg_nonpos.mpr hα.le))
  calc
    _ = 32*γ*R*(δ*B) := by ring
    _ ≤ _ := by
      unfold loss
      exact mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hr'.le)
        (mul_le_mul_of_nonneg_right h hb) (by positivity) (by positivity)

open StripSpace StripSource
variable {c : ℝ}

/-- An explicit criterion for the late term with an arbitrary even
advected tail. The geometric and smallness checks do not depend on the
derivative order. -/
theorem late_criterion (hα : 0 < α) (h1 : α < 1) (hc : HeatCutoff.Cutoff ρ C)
    (hρ : ∀ x, ρ (-x) = ρ x) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {X : Type*} [TopologicalSpace X] (N : Rect X) (p : X)
      {R D d γ B : ℝ}, 0 < D → 1 ≤ d → d ≤ R → 0 ≤ γ → 0 ≤ B →
      N.δ p*d ≤ 1 → 2*N.δ p*(2*R) < π/2 → (N.r p = 2*R ∧ N.s p = 2*γ) →
      loss α A γ * R * (N.δ p^(-α)*B) ≤ (1/6) * D^(-α/2) →
      ∀ {f : Field}, ContDiff ℝ ∞ f → (∀ y, f (-y) = f y) → (∀ y, ‖f y‖ ≤ B) →
      Third α D A d R (packet N p (cell \ N.region p) f α ρ d 1 + interiorTerm N p f α) := by
  obtain ⟨A,hA,ha⟩ := packet_fraction hα h1 hc hρ
  obtain ⟨J,hJ,hj⟩ := interior_bound hα h1
  let L := max 1 (max A J)
  have hL : 1 ≤ L := le_max_left _ _
  have hLA : A ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hLJ : J ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨L,hL,?_⟩
  intro X _ N p R D d γ B hD hd hr hg hB hs hsm hN hl f hf he hb
  have hδ := N.pos p
  have hd' : 0 < d := one_pos.trans_le hd
  have hr' := hd'.trans_le hr
  have hL' : 0 < L := hA.trans_le hLA
  have hx (x : Point) (hz : x ∈ Compactness.box R) : ‖N.forward p x‖ < π/2 :=
    ((N.forward_norm p x).2.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz)
      (mul_nonneg (by norm_num) hδ.le))).trans_lt hsm
  apply add_sixths hr'
  · apply Fraction.mono hd' hD hA.le (by norm_num) hLA
    apply ha N p sdiff_subset (measurableSet_Icc.diff (N.compact p).measurableSet)
      (fun y => by simp only [Set.mem_sdiff,StripTrace.cell_even,N.symm])
      hf he hr' hD hd' (by norm_num) hs hsm
    intro x _
    rw [abs_one,one_mul]
    have hu := mass_le N p (cell \ N.region p) hα hd' hB hb x
    have hm := mass_nonneg N p (cell \ N.region p) f α hd' x
    refine le_trans ?_ ((small_outside hα hL' hg hδ hd hr hB).trans hl)
    gcongr
  · apply Fraction.mono hd' hD hJ.le (by norm_num) hLJ
    refine ⟨fun x hz => interior_smooth N p hα h1 hf (hx x hz),?_⟩
    intro w x hz
    exact (hj N p hr'.le hg hB hN hf hb x (hx x hz) w).trans
      (interior_coefficient hd' hδ hs hJ hD (by norm_num)
        ((small_inside hα hL' hg hδ hs hd hr hB).trans hl) _)

end FixedScales


section Eventual
set_option maxRecDepth 4096
variable {c : ℝ}

theorem small_all (hα : 0 < α) (h1 : α < 1) (hc : 0 < c) (hA : 0 < A)
    (hg : 0 ≤ γ) (H : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ δ : ℝ, exp (-2*H*l) ≤ δ →
      loss α A γ * Widths.Rb α l * (δ^(-α)*(2 * exp (-c * l^(5/4:ℝ)))) ≤
        (1/6) * (exp (α/100*√l))^(-α/2) := by
  have hL := loss_pos hα hA hg
  have hz : Tendsto (fun l : ℝ => loss α A γ * exp (-(c/2/2)*l)) atTop (𝓝 0) := by
    have he := tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_const_mul_atTop_of_pos (show 0 < c/2/2 by positivity)).mpr tendsto_id)
    simpa only [Function.comp_apply,id_eq,neg_mul,mul_zero] using he.const_mul (loss α A γ)
  filter_upwards [hz.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/6)),
    Widths.later_source hα hc H,Widths.support_bound h1.le,
    Widths.derivative_decay 2 (half_pos hc),eventually_ge_atTop 1] with l hL' hδ hr hh hl
  intro δ hδ'
  generalize hrad : Widths.Rb α l = r at hr ⊢
  let E := exp (α/100*√l)
  let t := 2 * exp (-c * l^(5/4:ℝ))
  have hw := Widths.w_pos l
  have hδp := (exp_pos _).trans_le hδ'
  have hp : 0 < E := exp_pos _
  have he : E^(α/2) ≤ 1 / Widths.w l := by
    rw [show E = exp (α/100*√l) from rfl,← Real.exp_mul,one_div,Widths.w,
      ← Real.exp_neg,neg_neg,exp_le_exp]
    rw [mul_right_comm]
    exact mul_le_of_le_one_left (sqrt_nonneg l) (by nlinarith)
  have hR : r ≤ 1 / Widths.w l :=
    (le_div_iff₀ hw).mpr (hr.trans (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sqrt_nonneg _))))
  have hu : δ^(-α)*t ≤ exp (-(c/2)*l) :=
    (hδ δ t hδ' le_rfl).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (Real.self_le_rpow_of_one_le hl (by norm_num))
        (by linarith)))
  rw [neg_div, Real.rpow_neg hp.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc
    _ ≤ loss α A γ * (1 / Widths.w l) * exp (-(c/2)*l) * (1 / Widths.w l) := by
      change loss α A γ * r * (δ^(-α)*t) * E^(α/2) ≤ _
      have ht : 0 < t := by unfold t;positivity
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hR hL.le) hu
        (by positivity) (by positivity)) he (Real.rpow_nonneg hp.le _) (by positivity)
    _ = loss α A γ * (exp (-(c/2)*l) / Widths.w l^2) := by ring
    _ ≤ loss α A γ * exp (-(c/2/2)*l) := mul_le_mul_of_nonneg_left hh hL.le
    _ ≤ _ := le_of_lt hL'

open StripSpace StripSource

/-- The contribution of the transported tail satisfies `ou:Vgoal` with
η = 1/3. The threshold is chosen before the strip and the time slice. -/
theorem late_third (hα : 0 < α) (h1 : α < 1) (hc : 0 < c)
    (hρ : HeatCutoff.Cutoff ρ C) (he : ∀ x, ρ (-x) = ρ x) (hg : 0 ≤ γ) (H : ℝ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ b : ℝ in atTop, ∀ {a : Parameters} {T : ℝ},
      a.α = α → a.c = c → a.L = Scales.L b → StripData.Conclusions a →
      ∀ (v : Family a T) (j : ℕ) (N : Rect (a.space × Icc 0 T)) (p : a.space × Icc 0 T),
      let l := Scales.L b j
      ∀ R : ℝ, R = Widths.Rb α l →
      exp (-2*H*l) ≤ N.δ p → 2*N.δ p*(2*R) < π/2 → (N.r p = 2*R ∧ N.s p = 2*γ) →
      ∀ d : ℝ, 1 ≤ d → d ≤ R → N.δ p*d ≤ 1 →
      Third α (Scales.D α b j) A d R (lateTerm v j N ρ d p) := by
  obtain ⟨A,hA,ha⟩ := late_criterion hα h1 hρ he
  refine ⟨A,hA,?_⟩
  filter_upwards [Scales.all_strips (small_all hα h1 hc (one_pos.trans_le hA) hg H)]
    with b hsmall
  intro a T haα hac haL h v j N p l R hR hlo hsm hN d hd hr hδ
  rw [late_eq,haα]
  have hB (y) : ‖v.tail (j+1) p y‖ ≤ 2 * exp (-c * l^(5/4:ℝ)) := by
    have hy := v.tail_range h (j+1) p y
    rw [Real.norm_eq_abs,abs_of_nonneg hy.1]
    simpa only [hac,haL,Scales.L_succ] using hy.2
  have hb' : 0 < Scales.D α b j := exp_pos _
  have hsmall' := hsmall j (N.δ p) hlo
  have hα' : a.α ≤ 1 := haα.le.trans h1.le
  refine ha N p (R := R) (D := Scales.D α b j) (d := d) (γ := γ)
    (B := 2 * exp (-c * l^(5/4:ℝ))) (f := v.tail (j+1) p)
    hb' hd hr hg (by positivity) hδ ?_ hN ?_
    (StripRemainder.tail_smooth v (j+1) h p).1 (v.tail_even hα' (j+1) p) hB
  · exact hsm
  · rw [hR]
    exact hsmall'

end Eventual

end Gsqg.StripLate

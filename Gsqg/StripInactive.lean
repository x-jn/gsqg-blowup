module

public import Gsqg.OldGevrey
public import Gsqg.StripSelf
public import Gsqg.StripLate

@[expose] public section

/-!
# Inactivity of the exterior-field projection in Lemma 6.20

The prefix supplies a plateau for the exclusion, and (M1) supplies the
lower bound on the width needed for the very small late contribution.
The three Gevrey constants are chosen before the other strip constants.
-/

noncomputable section

open Set Filter Real
open scoped ContDiff Topology

namespace Gsqg.StripInactive
open StripRegions (Rect)
open StripSpace StripSpace.Parameters StripSource StripRemainder StripGevrey StripProjection
open MovingFrame

variable {α C γ A CM c CH b : ℝ} {ρ : ℝ → ℝ}

/-- Both separations needed to compare the old exclusion to the test box and
the plateau of the preceding strip. -/
theorem separations {l : ℝ} (h1 : α < 1) (h : 100 ≤ √l) :
    2 * (exp (α/100*√l) * exp (α/100*√l)) < exp (10/100*√l) ∧
    2 * exp (-(9/10)*√l) * (exp (10/100*√l) * exp (10/100*√l)) ≤ 1 := by
  have ht : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  constructor
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ht (by positivity)) ?_
    rw [← exp_add,← exp_add,exp_lt_exp]
    nlinarith [sqrt_nonneg l]
  · refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ht (exp_pos _).le) (by positivity)) ?_
    rw [← exp_add,← exp_add,← exp_add,exp_le_one_iff]
    linarith

set_option maxRecDepth 12000 in
/-- Uniformly for all strips, even if the exponent in the definition of d
is chosen after the Gevrey constants. -/
theorem sizing (hα : 0 < α) (h1 : α < 1) (hCM : 0 ≤ CM) :
    ∀ᶠ b : ℝ in atTop, ∀ j : ℕ,
      let q := Scales.Q b (j+1)
      let D := Scales.D α b j
      let U := Scales.D 10 b j
      ∀ R d : ℝ, R = Widths.Rb α (Scales.L b j) → d = D/(100*q^CM) →
      1 ≤ d ∧ d ≤ D ∧ D ≤ R ∧ 2*R < U ∧
      2 * exp (-(9/10)*√(Scales.L b j)) * (U*q^4) ≤ 1 := by
  filter_upwards [Scales.Q_le_D hα one_pos (1+CM), Scales.Q_le_D hα one_pos 1000,
    Scales.Q_le_D (show (0:ℝ) < 10 by norm_num) one_pos 4, Scales.transport_scales 100,
    Scales.all_strips (Real.tendsto_sqrt_atTop.eventually_ge_atTop 100)]
    with b hM hR hU hQ hl j q D U R d hR' hd
  have hq : 1 ≤ q := Scales.one_le_Q _ _
  have hq' : 100 ≤ q := (hQ j).2.2.2.trans (Real.rpow_le_self_of_one_le hq (by norm_num))
  have hD : 0 < D := exp_pos _
  have hstar : 0 < U := exp_pos _
  have hp : 1 ≤ 100 * q^CM := one_le_mul_of_one_le_of_one_le (by norm_num)
    (Real.one_le_rpow hq hCM)
  specialize hM j
  specialize hR j
  specialize hU j
  rw [Real.rpow_add (Scales.Q_pos _ _),Real.rpow_one,Real.rpow_one] at hM
  rw [show (1000:ℝ) = ↑(1000:ℕ) by norm_num,Real.rpow_natCast,Real.rpow_one] at hR
  rw [show (4:ℝ) = ↑(4:ℕ) by norm_num,Real.rpow_natCast,Real.rpow_one] at hU
  obtain ⟨hsmall,hfit⟩ := separations h1 (hl j)
  change R = D*q^1000 at hR'
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [hd,one_le_div (zero_lt_one.trans_le hp)]
    exact (mul_le_mul_of_nonneg_right hq' (Real.rpow_nonneg (zero_le_one.trans hq) _)).trans hM
  · rw [hd]
    exact div_le_self hD.le hp
  · rw [hR']
    exact le_mul_of_one_le_right hD.le (one_le_pow₀ hq)
  · have hpow : q^1000 ≤ D := hR
    have hsq : D * q^1000 ≤ D * D := mul_le_mul_of_nonneg_left hpow hD.le
    have hrq : R ≤ D * D := hR'.le.trans hsq
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hrq (by norm_num)) hsmall
  · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU hstar.le)
      (by positivity)).trans hfit

variable {a : Parameters} {T : ℝ} {v : Family a T} {p : a.space × Icc 0 T} {j : ℕ}

/-- The old exclusion sees only values on the old plateau. In particular it
lies strictly inside the central cell, as does the smaller test box. -/
theorem exclusion {r : ℕ → ℝ} {U R d q ε : ℝ} (hp : OldStrips.Prefix v p j r A)
    (O N : Rect (a.space × Icc 0 T)) (hδ : O.δ p = N.δ p)
    (hw : N.δ p ≤ ε * r j) (hr : O.r p ≤ U*q^4) (hs : O.s p = U)
    (hu : U ≤ O.r p) (hR : 2*R < U) (hd : d ≤ R) (hR0 : 0 < R)
    (he : 2*ε*(U*q^4) ≤ 1) :
    2*N.δ p*U ≤ π/2 ∧ 2*N.δ p*(2*R) < π/2 ∧ N.δ p*d ≤ 1 ∧
    ∀ y ∈ cell ∩ O.region p, v.centeredSum j p y = 0 := by
  have h0 := hp.positive j le_rfl
  have hn := N.pos p
  have hu0 : 0 < U := (by positivity : 0 < 2*R).trans hR
  have hro : 2*N.δ p * O.r p ≤ r j := calc
    _ ≤ 2*(ε*r j)*(U*q^4) := mul_le_mul (mul_le_mul_of_nonneg_left hw (by norm_num))
      hr (hu0.le.trans hu) (by linarith)
    _ = 2*ε*(U*q^4)*r j := by ring
    _ ≤ _ := mul_le_of_le_one_left h0.le he
  have hso := (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*N.δ p)).trans hro
  have hsmall := lt_of_le_of_lt hso (hp.small j le_rfl)
  have ht := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hR.le
    (by positivity : 0 ≤ 2*N.δ p)) hsmall
  refine ⟨hsmall.le,ht,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left hd hn.le).trans (by linarith [Real.pi_lt_four])
  · have hz := OldStrips.centered_zero v p (j := j) h0
      (fun i hi y hy => hp.plateau i hi y (hy.trans_le
        (mul_le_mul_of_nonneg_left (hp.nested i hi) (by norm_num)))) O
      (by rw [hδ]; exact hro) (by rw [hδ,hs]; exact hso)
    exact fun y hy => hz y hy.2

/-- The terminal growth upper bound of (M1) suffices for the required
lower bound on the width. -/
theorem width_floor {x : a.space} {M : ℝ → Mat} {F : Frame T M}
    (h : SpreadPhysical.Hypotheses v x F j b CH A) (hC : 1 ≤ CH)
    (hb : 4 ≤ b) (hl : 8 ≤ log b) (hL : a.L = Scales.L b)
    (hg : F.g T ≤ exp (CH*Scales.L b j)) (t : Icc (0:ℝ) T) :
    exp (-2*CH*Scales.L b j) ≤ F.δ (a.width j) t := by
  have hp := Scales.p_bound hl (by linarith) j
  have h₁ := (h.growth 0 ⟨le_rfl,t.property.1.trans t.property.2⟩ t t.property).trans
    (mul_le_mul_of_nonneg_right hp (F.positive _ t.property).le)
  rw [F.g_zero] at h₁
  have h₂ := (h.growth _ t.property T ⟨t.property.2,le_rfl⟩).trans
    (mul_le_mul_of_nonneg_right hp (F.positive _ ⟨t.property.1.trans t.property.2,le_rfl⟩).le)
  rw [Frame.δ,Parameters.width,hL]
  exact (Widths.width_bounds hC (hb.trans (Scales.initial_le_L (by linarith) j))
    (by linarith) h₂ hg).1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
/-- Lemma 6.20. Given the induction inputs of the spreading estimate and
the terminal growth bound, the actual raw field at each time belongs to
the prescribed class and agrees with the field returned by the projection.
The lower threshold for the class constant depends on the kernel and the
fixed old-strip bound A. In the application A depends only on α and γ. -/
theorem inactive (hα : 0 < α) (h1 : α < 1) (hρ : HeatCutoff.Cutoff ρ C)
    (he : ∀ x, ρ (-x) = ρ x) (hg : 0 ≤ γ) (hA : 0 ≤ A) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ {CM c CH : ℝ}, 0 ≤ CM → 0 < c → 1 ≤ CH →
    ∀ᶠ b : ℝ in atTop, ∀ {CV : ℝ}, C₀ ≤ CV →
    ∀ {a : Parameters}, a.α = α → a.c = c → a.L = Scales.L b → StripData.Conclusions a →
    ∀ {v : Family a (b^40)} {x : a.space} {M : ℝ → Mat} {F : Frame (b^40) M} {j : ℕ},
    SpreadPhysical.Hypotheses v x F j b CH A → F.g (b^40) ≤ exp (CH*Scales.L b j) →
    ∀ t : Icc (0:ℝ) (b^40),
    let p := (x,t)
    let q := Scales.Q b (j+1)
    let D := Scales.D α b j
    let U := Scales.D 10 b j
    ∀ R d : ℝ, R = Widths.Rb α (Scales.L b j) → d = D/(100*q^CM) →
    ∀ (M' : C(a.space × Icc 0 (b^40),Mat)) (δ : C(a.space × Icc 0 (b^40),ℝ))
      (e : C(a.space × Icc 0 (b^40),Point))
      (hδ : ∀ z, 0 < δ z) (hu : ∀ z, dot (e z) (e z) = 1)
      (B : C(a.space × Icc 0 (b^40),ℝ)),
    M' p = M t → δ p = F.δ (a.width j) t → e p = F.e t → B p ∈ Icc 1 (q^4) →
    let O := StripRegions.older δ e hδ hu δ.continuous e.continuous B B.continuous U
    let N := StripRegions.later δ e hδ hu δ.continuous e.continuous R γ
    ∀ hF : StripExterior.Regular R (raw v j M' O N ρ d),
      ∀ V : C(a.space × Icc 0 (b^40),Class a.α D CV d R), Realizes hF V →
      Admissible a.α D CV d R (raw v j M' O N ρ d p) ∧
        EqOn (coord (V p) []) (raw v j M' O N ρ d p) (Compactness.box R) := by
  obtain ⟨Co,hCo,ho⟩ := OldGevrey.old_third hα h1 hA
  obtain ⟨Cs,hCs,hs⟩ := StripSelf.self_at_scales hα h1 hρ he
  obtain ⟨Cl,hCl,hl⟩ := StripLate.late_criterion hα h1 hρ he
  refine ⟨max Co (max Cs Cl),hCo.trans (le_max_left _ _),?_⟩
  intro CM c CH hCM hc hCH
  filter_upwards [ho, hs hCM hc (zero_le_one.trans hCH) hA (show (0:ℝ) < 1/3 by norm_num),
    Scales.all_strips (StripLate.small_all hα h1 hc (one_pos.trans_le hCl) hg CH),
    sizing hα h1 hCM, eventually_ge_atTop 4,Real.tendsto_log_atTop.eventually_ge_atTop 8]
    with b ho' hs' hl' hsize hb hlog
  intro CV hCV a haα hac haL h v x M F j hsp htop t p q D U R d hR hd
    M' δ e hδ hu B hm hw ha hB O N hF V hv
  subst α c
  have hD : 0 < D := exp_pos _
  have hU : 0 < U := exp_pos _
  have hδN : N.δ p = F.δ (a.width j) t := hw
  have hfn : N.forward p = F.A (a.width j) t := by
    change δ p • rotation (e p) = _
    rw [hw,ha]
    rfl
  obtain ⟨r,hp,hr⟩ := hsp.older t
  have hw' := hδN.le.trans hr
  obtain ⟨hd1,hdD,hDR,hRU,hfit⟩ := hsize j R d hR hd
  have hd0 : 0 < d := one_pos.trans_le hd1
  have hR0 := hD.trans_le hDR
  have huO : U ≤ O.r p := le_mul_of_one_le_right hU.le hB.1
  have hrO : O.r p ≤ U*q^4 := mul_le_mul_of_nonneg_left hB.2 hU.le
  obtain ⟨hsmall,hsm,hδd,hzero⟩ :=
    exclusion hp O N rfl hw' hrO rfl huO hRU (hdD.trans hDR) hR0 hfit
  have hvo : Third a.α D CV d R (oldTerm v j M' N p) := by
    rw [hR]
    apply Third.mono hD hd0 (zero_le_one.trans hCo) ((le_max_left _ _).trans hCV)
    exact ho' rfl (by rw [haL]; rfl) h hp N hw' M' (hm.trans (hsp.identified t)) d hd0 hdD
  have hvs : Third a.α D CV d R (selfTerm v j N ρ d p) := by
    apply Third.mono hD hd0 hCs.le ((le_max_left _ _).trans ((le_max_right _ _).trans hCV))
    rw [hR,hd]
    exact (hs' rfl rfl haL h hsp t N hδN hfn).third
  have hvl : Third a.α D CV d R (lateTerm v j N ρ d p) := by
    apply Third.mono hD hd0 (zero_le_one.trans hCl)
      ((le_max_right _ _).trans ((le_max_right _ _).trans hCV))
    have hlo := width_floor hsp hCH hb hlog haL htop t
    rw [← hδN] at hlo
    rw [StripEstimate.late_eq]
    refine hl N p (R := R) (D := D) (d := d) (γ := γ)
      (B := 2 * exp (-a.c * (Scales.L b j)^(5/4:ℝ))) (f := v.tail (j+1) p)
      hD hd1 (hdD.trans hDR) hg (by positivity) hδd hsm ⟨rfl,rfl⟩ ?_
      (tail_smooth v (j+1) h p).1 (v.tail_even h1.le (j+1) p) ?_
    · rw [hR]
      exact hl' j (N.δ p) hlo
    · intro y
      have hy := v.tail_range h (j+1) p y
      rw [Real.norm_eq_abs,abs_of_nonneg hy.1]
      simpa only [haL,Scales.L_succ] using hy.2
  have htr : traceless (M' p) := hm.symm ▸ F.trace t t.property
  have had : Admissible a.α D CV d R (raw v j M' O N ρ d p) := by
    apply StripTrace.raw_admissible v j M' O N d p hα h1 h hρ he htr rfl hRU
      ⟨huO,le_rfl⟩ hsmall
    exact three_terms hR0 (hF.smooth p) hvo hvs hvl
      (fun z _ => congrFun (raw_terms v j M' O N p ρ d rfl hzero) z)
  exact ⟨had,hv.inactive p had⟩

end Gsqg.StripInactive

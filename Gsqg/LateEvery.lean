module

public import Gsqg.StripInactive

@[expose] public section

/-!
# The later-strip estimate for every positive budget

In the fixed-scale estimate the parameter D controls only the size of the
right hand side. Renormalizing this parameter treats both the exterior
packet and the interior remainder simultaneously. The physical cutoff,
rectangle and advected field stay fixed. The smallness threshold, unlike
the Gevrey constant, can depend on the requested fraction.
-/

noncomputable section

open Real Set Filter
open scoped Topology ContDiff

namespace Gsqg.LateEvery
set_option maxRecDepth 12000
open StripRegions (Rect)
open StripSpace StripSource StripEstimate StripGevrey StripFraction MovingFrame

variable {α C γ η A c : ℝ} {ρ : ℝ → ℝ}

private theorem normalize {D : ℝ} (hα : 0 < α) (hη : 0 < η) (hD : 0 < D) :
    ∃ D' : ℝ, 0 < D' ∧ D' ^ (-α / 2) = 3 * η * D ^ (-α / 2) := by
  let B := 3 * η * D ^ (-α / 2)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B ^ (-α / 2)⁻¹, by positivity, ?_⟩
  rw [← Real.rpow_mul hB.le, inv_mul_cancel₀ (by linarith : -α / 2 ≠ 0), Real.rpow_one]

/-- Arbitrary smallness for the sum of both convolutions, using the
same constant as the fixed one-third estimate. -/
theorem criterion (hα : 0 < α) (h1 : α < 1) (hc : HeatCutoff.Cutoff ρ C)
    (he : ∀ x, ρ (-x) = ρ x) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {X : Type*} [TopologicalSpace X] (N : Rect X) (p : X)
      {R D d γ B η : ℝ}, 0 < η → 0 < D → 1 ≤ d → d ≤ R → 0 ≤ γ → 0 ≤ B →
      N.δ p*d ≤ 1 → 2*N.δ p*(2*R) < π/2 → (N.r p = 2*R ∧ N.s p = 2*γ) →
      StripLate.loss α A γ * R * (N.δ p^(-α)*B) ≤ (η/2) * D^(-α/2) →
      ∀ {f : Field}, ContDiff ℝ ∞ f → (∀ y, f (-y) = f y) → (∀ y, ‖f y‖ ≤ B) →
      Fraction η α D A d R
        (packet N p (cell \ N.region p) f α ρ d 1 + interiorTerm N p f α) := by
  obtain ⟨A,hA,ha⟩ := StripLate.late_criterion hα h1 hc he
  refine ⟨A,hA,?_⟩
  intro X _ N p R D d γ B η hη hD hd hr hg hB hs hsm hN hl f hf he' hb
  obtain ⟨D',hD',heq⟩ := normalize hα hη hD
  have hl' : StripLate.loss α A γ * R * (N.δ p^(-α)*B) ≤ (1/6) * D'^(-α/2) := by
    rw [heq]
    exact hl.trans_eq (by ring)
  have ht := ha N p hD' hd hr hg hB hs hsm hN hl' hf he' hb
  refine ⟨ht.smooth, ?_⟩
  intro w x hx
  refine (ht.bound w x hx).trans_eq ?_
  rw [Compactness.fieldBounds, Compactness.fieldBounds, heq]
  ring

/-- The scalar estimate can absorb any fixed multiplier. Only the loss
constant of the numerical estimate is enlarged, never the physical region. -/
theorem small_all (hα : 0 < α) (h1 : α < 1) (hc : 0 < c) (hA : 0 < A)
    (hg : 0 ≤ γ) (H : ℝ) (hη : 0 < η) :
    ∀ᶠ l : ℝ in atTop, ∀ δ : ℝ, exp (-2*H*l) ≤ δ →
      StripLate.loss α A γ * Widths.Rb α l * (δ^(-α)*(2 * exp (-c * l^(5/4:ℝ)))) ≤
        (η/2) * (exp (α/100*√l))^(-α/2) := by
  have hL := StripLate.loss_pos hα hA hg
  let γ' := (StripLate.loss α A γ / (3*η)) / 32
  have hg' : 0 ≤ γ' := by unfold γ'; positivity
  have hle : StripLate.loss α A γ ≤ 3 * η * StripLate.loss α A γ' := by
    have h : 32 * γ' ≤ StripLate.loss α A γ' := le_add_of_nonneg_left (by positivity)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 3*η))
    unfold γ'
    exact le_of_eq (by field_simp)
  filter_upwards [StripLate.small_all hα h1 hc hA hg' H] with l hl
  intro δ hd
  have hδ := (exp_pos _).trans_le hd
  have hr : 0 < Widths.Rb α l := by unfold Widths.Rb; positivity
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hr.le)
    (by positivity : 0 ≤ δ^(-α)*(2 * exp (-c * l^(5/4:ℝ))))).trans ?_
  rw [mul_assoc (3*η), mul_assoc (3*η)]
  exact (mul_le_mul_of_nonneg_left (hl δ hd) (by positivity : 0 ≤ 3*η)).trans_eq (by ring)

/-- The strip family bound with the full quantifier order in (ou:Vgoal).
In particular the constant is chosen before the decay and stretch rates. -/
theorem late_fraction (hα : 0 < α) (h1 : α < 1) (hρ : HeatCutoff.Cutoff ρ C)
    (he : ∀ x, ρ (-x) = ρ x) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {c γ H η : ℝ}, 0 < c → 0 ≤ γ → 0 < η →
    ∀ᶠ b : ℝ in atTop, ∀ {a : Parameters} {T : ℝ},
      a.α = α → a.c = c → a.L = Scales.L b → StripData.Conclusions a →
      ∀ (v : Family a T) (j : ℕ) (N : Rect (a.space × Icc 0 T)) (p : a.space × Icc 0 T),
      let l := Scales.L b j
      ∀ R : ℝ, R = Widths.Rb α l →
      exp (-2*H*l) ≤ N.δ p → 2*N.δ p*(2*R) < π/2 → (N.r p = 2*R ∧ N.s p = 2*γ) →
      ∀ d : ℝ, 1 ≤ d → d ≤ R → N.δ p*d ≤ 1 →
      Fraction η α (Scales.D α b j) A d R (lateTerm v j N ρ d p) := by
  obtain ⟨A,hA,ha⟩ := criterion hα h1 hρ he
  refine ⟨A,hA,?_⟩
  intro c γ H η hc hg hη
  filter_upwards [Scales.all_strips (small_all hα h1 hc (one_pos.trans_le hA) hg H hη)]
    with b hsmall
  intro a T haα hac haL h v j N p l R hR hlo hsm hN d hd hr hδ
  rw [late_eq,haα]
  have hB (y) : ‖v.tail (j+1) p y‖ ≤ 2 * exp (-c * l^(5/4:ℝ)) := by
    have hy := v.tail_range h (j+1) p y
    rw [Real.norm_eq_abs,abs_of_nonneg hy.1]
    simpa only [hac,haL,Scales.L_succ] using hy.2
  have hα' := haα.le.trans h1.le
  refine ha N p (R := R) (D := Scales.D α b j) (d := d) (γ := γ)
    (B := 2 * exp (-c * l^(5/4:ℝ))) (f := v.tail (j+1) p)
    hη (exp_pos _) hd hr hg (by positivity) hδ hsm hN ?_
    (StripRemainder.tail_smooth v (j+1) h p).1 (v.tail_even hα' (j+1) p) hB
  rw [hR]
  exact hsmall j (N.δ p) hlo

/-- The actual later-strip field in Lemma 6.20. The width floor and
the period-cell and cutoff conditions follow from the preceding induction
hypotheses and the terminal growth bound in (M1). -/
theorem late_at_scales (hα : 0 < α) (h1 : α < 1) (hρ : HeatCutoff.Cutoff ρ C)
    (he : ∀ x, ρ (-x) = ρ x) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {CM c CH γ η : ℝ}, 0 ≤ CM → 0 < c → 1 ≤ CH → 0 ≤ γ → 0 < η →
    ∀ᶠ b : ℝ in atTop, ∀ {a : Parameters},
      a.α = α → a.c = c → a.L = Scales.L b → StripData.Conclusions a →
      ∀ {v : Family a (b^40)} {x : a.space} {M : ℝ → Mat} {F : Frame (b^40) M}
        {j : ℕ} {Aold : ℝ},
      SpreadPhysical.Hypotheses v x F j b CH Aold → F.g (b^40) ≤ exp (CH*Scales.L b j) →
      ∀ (t : Icc (0:ℝ) (b^40)) (N : Rect (a.space × Icc 0 (b^40))),
      let q := Scales.Q b (j+1)
      let D := Scales.D α b j
      let R := D*q^1000
      let d := D/(100*q^CM)
      N.δ (x,t) = F.δ (a.width j) t → N.r (x,t) = 2*R → N.s (x,t) = 2*γ →
      Fraction η α D A d R (lateTerm v j N ρ d (x,t)) := by
  obtain ⟨A,hA,ha⟩ := late_fraction hα h1 hρ he
  refine ⟨A,hA,?_⟩
  intro CM c CH γ η hCM hc hCH hg hη
  filter_upwards [ha (H := CH) hc hg hη, StripInactive.sizing hα h1 hCM,
    eventually_ge_atTop 4, Real.tendsto_log_atTop.eventually_ge_atTop 8]
    with b hl hsize hb hlog
  intro a haα hac haL h v x M F j Aold hsp htop t N q D R d hδ hR hγ
  have hlo := StripInactive.width_floor hsp hCH hb hlog haL htop t
  rw [← hδ] at hlo
  obtain ⟨hd1,hdD,hDR,hRU,hfit⟩ := hsize j R d rfl rfl
  obtain ⟨r,hp,hr⟩ := hsp.older t
  let U := Scales.D 10 b j
  let O := StripRegions.older N.δ N.e N.pos N.unit N.width_cont N.axis_cont
    (fun _ => q^4) continuous_const U
  have hu : U ≤ O.r (x,t) := le_mul_of_one_le_right (exp_pos _).le
    (one_le_pow₀ (Scales.one_le_Q _ _))
  have hr' : 0 < R := (one_pos.trans_le hd1).trans_le (hdD.trans hDR)
  obtain ⟨_,hsm,hδd,_⟩ := StripInactive.exclusion hp O N rfl (hδ.le.trans hr)
    le_rfl rfl hu hRU (hdD.trans hDR) hr' hfit
  exact hl haα hac haL h v j N (x,t) R rfl hlo hsm ⟨hR,hγ⟩ d hd1 (hdD.trans hDR) hδd

end Gsqg.LateEvery

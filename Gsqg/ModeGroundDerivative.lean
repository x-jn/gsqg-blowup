module

public import Gsqg.ModeDerivative

@[expose] public section

/-!
# The positive ground-state quotient in Lemma 2.6(ii)

On all of Ω the denominator U_B−m is separated from zero by 2d(1+B).
The same row and product estimates as for the coupled system now give
the remaining uniform Cⁿ bounds. The order-independent cutoff precedes
the choice of the front, while the derivative constants follow it.
-/

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace Gsqg.ModeGroundDerivative

open Weighted WeightedBlock ModeSmooth ModeScale ModeDerivative

variable (F : Front) {α d c C δ x : ℝ} {r : Regime} {v : H F} {g : ℝ → ℝ}

structure Ground (r : Regime) (v : H F) : Prop where
  unit : ‖v‖ = 1
  nonnegative : Nonnegative F v
  eigen : D F (physical r) v = (m F (physical r) : ℂ) • v

structure Representative (r : Regime) (d : ℝ) (v : H F) (g : ℝ → ℝ) : Prop where
  represents : Represents F v g
  smooth : ∀ x ∈ plus F, ContDiffAt ℝ ∞ g x
  close : ∀ x ∈ plus F, |g x - 1| ≤ 1/2
  separated : ∀ x ∈ plus F, 2*d*(1+r.B) ≤ (U F (physical r)).value x - m F (physical r)
  equation : ∀ x ∈ plus F,
    (U F (physical r)).value x * g x =
      R F (physical r).G 1 v x + m F (physical r) * g x

/-- The smooth local representative agrees on the closed interval with
the continuous quotient in Lemma 2.4(iii). -/
theorem representative (hb : Bounds F (physical r) d c C δ)
    (hm : m F (physical r) < 2*d*(1+r.B)) (hs : 8*δ ≤ d)
    (hv : Ground F r v) :
    ∃ g, Representative F r d v g := by
  have hsep (x : ℝ) (hx : x ∈ plus F) : m F (physical r) < (U F (physical r)).value x :=
    sub_pos.mp (FrozenQuotient.denom_pos F r hb hm hx)
  obtain ⟨g,hg,hd⟩ := ground_smooth F r hv.eigen
    (hv.nonnegative.mono fun _ hx => hx.2) hsep
  have hc : ContinuousOn g (plus F) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hq := FrozenQuotient.representative F r hb hm v hv.nonnegative hv.eigen
  have he := ModeSmooth.unique F hg hq hc (FrozenQuotient.continuous_Q F r hb.hd v).continuousOn
  refine ⟨g,hg,hd,?_,fun _ hx => FrozenQuotient.denom_lower F r hb hm hx,?_⟩
  · intro x hx
    rw [he hx]
    exact (FrozenQuotient.Q_bound F r hb hm v hv.unit hv.nonnegative hv.eigen hx).trans
      ((div_le_iff₀ hb.hd).mpr (by linarith))
  · intro x hx
    rw [he hx]
    have hh := FrozenQuotient.Q_eq F r hb hm v hx
    unfold FrozenQuotient.denom FrozenQuotient.X at hh
    unfold R
    linarith only [hh]

/-- The n-th derivative of the equation, including both endpoints. -/
theorem derivative_eq (h : Representative F r d v g) (n : ℕ) (hx : x ∈ plus F) :
    iteratedDeriv (n+1) ((U F (physical r)).value * g) x =
      iteratedDeriv (n+1) (R F (physical r).G 1 v) x +
        m F (physical r) * iteratedDeriv (n+1) g x := by
  let P := physical r
  have hu : ContDiffAt ℝ (n+1 : ℕ) (U F P).value x :=
    ((U_smooth F r).of_le (by simp)).contDiffAt
  have hg : ContDiffAt ℝ (n+1 : ℕ) g x := (h.smooth x hx).of_le (by simp)
  have hr := R_gain F r (n := n) h.represents
    (fun y hy => (h.smooth y hy).of_le (by simp)) r.hk.le 1
  have he : EqOn ((U F P).value * g) (fun y => R F P.G 1 v y + m F P * g y) (plus F) :=
    fun _ hy => h.equation _ hy
  have lhs : ContDiffAt ℝ (n+1 : ℕ) ((U F P).value * g) x := hu.mul hg
  have hj := jet_eq F hx lhs (hr.contDiffAt.add (contDiffAt_const.mul hg)) he
  rw [iteratedDeriv_fun_add hr.contDiffAt (contDiffAt_const.mul hg),
    iteratedDeriv_const_mul_field] at hj
  exact hj

theorem bound (ha : 0 < α) (h1 : α < 1) (hd : 0 < d) (n : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ r : Regime, r.α = α → ∀ v : H F, ∀ g : ℝ → ℝ,
      Representative F r d v g → ∀ j ≤ n, ∀ x ∈ plus F, |iteratedDeriv j g x| ≤ L := by
  induction n with
  | zero =>
    refine ⟨2,by norm_num,?_⟩
    intro r _ v g hg j hj x hx
    obtain rfl := Nat.eq_zero_of_le_zero hj
    rw [iteratedDeriv_zero,abs_le]
    constructor <;> linarith only [abs_le.mp (hg.close x hx)]
  | succ n ih =>
    obtain ⟨L,hL,hl⟩ := ih
    obtain ⟨E,hE,he⟩ := residual_bound F ha h1 n
    refine ⟨max L (E*L / (2*d)),lt_max_of_lt_left hL,?_⟩
    intro r hr v g hg j hj x hx
    have h₀ := hl r hr v g hg
    rcases Nat.eq_or_lt_of_le hj with rfl|hj
    · have h₁ := he r hr 1 (by norm_num) v g hg.represents hg.smooth L hL.le h₀ x hx
      dsimp only at h₁
      rw [derivative_eq F hg n hx] at h₁
      have hu := hg.separated x hx
      have hm : 0 < 1+r.B := by linarith [r.hB]
      have hp := (mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) hd) hm).trans_le hu
      have h₂ : ((U F (physical r)).value x - m F (physical r)) * |iteratedDeriv (n+1) g x| ≤
          E * (1+r.B) * L := by
        conv_lhs => lhs; rw [← abs_of_pos hp]
        rw [← abs_mul]
        exact le_trans (le_of_eq (by congr 1; ring)) h₁
      have h₃ := (mul_le_mul_of_nonneg_right hu (abs_nonneg _)).trans h₂
      refine le_trans ?_ (le_max_right _ _)
      rw [le_div_iff₀ (by positivity)]
      apply (mul_le_mul_iff_right₀ hm).mp
      linarith only [h₃]
    · exact (h₀ j (Nat.le_of_lt_succ hj) x hx).trans (le_max_left _ _)

/-- Lemma 2.6(ii), ground-state assertion. The same smooth quotient
serves for all derivatives and the same constants serve on all of Ω. -/
theorem uniform (ha : 0 < α) (h1 : α < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ F : Front, F.ε ≤ ε → ∃ L : ℕ → ℝ, (∀ n, 0 < L n) ∧
      ∀ r : Regime, r.α = α → m F (physical r) < 2*d₀ α*(1+r.B) →
      (∃! v, Ground F r v) ∧ ∀ v, Ground F r v →
        ∃ g, Representative F r (d₀ α) v g ∧
          ∀ n, ∀ j ≤ n, ∀ x ∈ plus F, |iteratedDeriv j g x| ≤ L n := by
  obtain ⟨c,C,k,M,_,_,_,_,hu⟩ := uniform_control ha h1
  have hd := d₀_pos ha h1
  obtain ⟨ε,hε,_,he⟩ := choose_thickness h1 (show 0 < d₀ α / 8 by positivity)
  refine ⟨ε,hε,?_⟩
  intro F hf
  have hδ := he F.ε ⟨F.small.1,hf⟩
  have hs : 8*error α F.ε ≤ d₀ α := by linarith
  choose L hL hl using bound F ha h1 hd
  refine ⟨L,hL,?_⟩
  intro r hr hm
  have hb := (hu F (by linarith) r hr).bounds
  have hg := hm.trans (mul_lt_mul_of_pos_right (show 2*d₀ α < 3*d₀ α by linarith)
    (by linarith [r.hB]))
  constructor
  · obtain ⟨v,hn,hv,_,hE⟩ := FrozenGround.ground F r hb hm hs
    refine ⟨v,⟨hn,hv,hE⟩,?_⟩
    intro w hw
    exact FrozenGround.nonnegative_unique F r hb hg w v hw.unit hn hw.nonnegative hv hw.eigen hE
  · intro v hv
    obtain ⟨g,hg⟩ := representative F hb hm hs hv
    exact ⟨g,hg,fun n => hl n r hr v g hg⟩

end Gsqg.ModeGroundDerivative

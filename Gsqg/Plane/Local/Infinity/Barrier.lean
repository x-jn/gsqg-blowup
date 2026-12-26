module

public import Gsqg.Plane.Local.Infinity.Velocity
public import Gsqg.Plane.Local.Infinity.Trajectory

/-!
# An expanding exterior gradient barrier

The speed and amplitude of any closed solution are bounded by its
initial datum. The constants below are fixed before selecting the
closed existence interval.
-/

@[expose] public section
noncomputable section
open Set Filter

namespace Gsqg.Plane.Local.Infinity

variable {α S T t : ℝ} {f : Data} {θ : ScalarPath} {u : VectorPath}

def expansion (α : ℝ) (f : Data) : ℝ := coefficient α (datumSize α f) + 1

def start (α : ℝ) (f : Data) : ℝ :=
  SchwartzMap.seminorm ℝ 2 1 f + datumSize α f +
    coefficient α (datumSize α f) * modulus (datumSize α f) + 1

theorem expansion_pos (ha : 0 < α) (hb : α < 1) (f : Data) :
    0 < expansion α f :=
  add_pos_of_nonneg_of_pos (coefficient_nonneg ha hb (datumSize_nonneg ha hb f)) one_pos

theorem start_bound (ha : 0 < α) (hb : α < 1) (f : Data) :
    0 ≤ start α f ∧ SchwartzMap.seminorm ℝ 2 1 f ≤ start α f := by
  have hm := datumSize_nonneg ha hb f
  have hc := coefficient_nonneg ha hb hm
  have hd : 0 ≤ modulus (datumSize α f) := by unfold modulus; positivity
  have h₀ := apply_nonneg (SchwartzMap.seminorm ℝ 2 1) f
  unfold start
  constructor <;> linarith only [h₀,hm,mul_nonneg hc hd]

theorem barrier (ha : 0 < α) (hb : α < 1) (h : Solves α f S θ u) :
    ∀ t ∈ Icc 0 S, ∀ x, score (expansion α f) (start α f) θ t x < 1 := by
  have hA := (expansion_pos ha hb f).le
  obtain ⟨hR,h₀⟩ := start_bound ha hb f
  have hinit : SchwartzMap.seminorm ℝ 2 1 (θ 0) ≤ start α f := by rwa [h.initial]
  intro t ht x
  by_contra! hn
  obtain ⟨s,hs,y,hw,he,hm⟩ := first_contact hA hR h.decay hinit ⟨t,ht,x,hn⟩
  have hl := contact_lower ha hb h hA hs hw he hm
  have hd := contact_deformation ha hb h hA (show s ∈ Icc 0 S from ⟨hs.1.le,hs.2⟩)
    hw (hm s (right_mem_Icc.mpr hs.1.le))
  have hineq := hl.trans (add_le_add le_rfl hd)
  have hpos := mul_nonneg (coefficient_nonneg ha hb (datumSize_nonneg ha hb f)) hR
  have h₁ := apply_nonneg (SchwartzMap.seminorm ℝ 2 1) f
  unfold expansion at hineq hw
  have hr : start α f = SchwartzMap.seminorm ℝ 2 1 f + datumSize α f +
      coefficient α (datumSize α f) * modulus (datumSize α f) + 1 := rfl
  linarith only [hineq,hpos,h₁,hr,hw]

def radius (α T B : ℝ) (f : Data) : ℝ :=
  (start α f + B) * Real.exp (expansion α f * T)

theorem tail (ha : 0 < α) (hb : α < 1) (h : Solves α f S θ u)
    (ht : t ∈ Icc 0 S) (htT : t ≤ T) {B : ℝ} (hB : 0 < B) {x : E}
    (hx : radius α T B f ≤ ‖x‖) : B * ‖fderiv ℝ (θ t) x‖ < 1 := by
  have hA := expansion_pos ha hb f
  have hR := (start_bound ha hb f).1
  have hm : B ≤ weight (expansion α f) (start α f) t x := by
    rw [weight,le_sub_iff_add_le,add_comm,neg_mul,Real.exp_neg,inv_mul_eq_div,
      le_div_iff₀ (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htT hA.le))
      (add_nonneg hR hB.le)).trans hx
  exact (mul_le_mul_of_nonneg_right hm (norm_nonneg _)).trans_lt (barrier ha hb h t ht x)

end Gsqg.Plane.Local.Infinity

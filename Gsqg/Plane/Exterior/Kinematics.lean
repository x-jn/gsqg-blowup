module

public import Gsqg.Plane.Exterior.Coordinates
public import Gsqg.Plane.Exterior.Trajectories
public import Gsqg.Plane.Exterior.Interface
public import Gsqg.Plane.Core.Motion

/-!
# Quantitative propagation of the exterior Lipschitz constants

This argument uses inverse distances. It needs no uniform bound on high
derivatives, or on the distortion of pairs in the interior of the core.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace Gsqg.Plane.Exterior
open Local

/-- Pull a datum along the inverse flow and return to Euclidean variables. -/
def carried (g : Data) (Ψ : Velocity) (t : ℝ) (y : E) : ℝ :=
  g (L (Ψ t (L.symm y)))

/-- Subtract the plateau only in the centered formula for the field. -/
def shifted (g : Data) (Ψ : Velocity) (t : ℝ) (y : E) : ℝ :=
  carried g Ψ t y - g 0

/-- Initial bounds on one component, including the radius and the choices
of positive constants that enter the interpolation estimate. -/
structure Size (R m l : ℝ) (g : Data) : Prop where
  mpos : 0 < m
  lpos : 0 < l
  plateau : ∀ z : E, ‖z‖ ≤ 5 * R → g z = g 0
  bound : ∀ z : E, |g z - g 0| ≤ m
  deriv : ∀ z : E, ‖fderiv ℝ (g : E → ℝ) z‖ ≤ l

def Slope (g : Data) (Ψ : Velocity) (t l : ℝ) : Prop :=
  ∀ x y, ‖shifted g Ψ t x - shifted g Ψ t y‖ ≤ l * ‖x-y‖

variable {α R ε m l T D s t : ℝ} {g : Data} {v Φ Ψ : Velocity}

theorem Ready.size (hg : Ready α R ε g) :
    ∃ m l, Size R m l g ∧ m ^ (1-α) * l ^ α ≤ ε := by
  obtain ⟨m,l,hm,hl,hb,hd,hε⟩ := hg.small
  exact ⟨m,l,⟨hm,hl,hg.plateau,hb,hd⟩,hε⟩

theorem Size.bound_shifted (hg : Size R m l g) (Ψ : Velocity) (t : ℝ) (x : E) :
    ‖shifted g Ψ t x‖ ≤ m := by
  rw [Real.norm_eq_abs]
  exact hg.bound _

theorem Size.lipschitz (hg : Size R m l g) (x y : E) :
    ‖g x - g y‖ ≤ l * ‖x-y‖ := by
  exact (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
    (fun p _ => ((g.smooth 1).differentiable (by simp)) p)
    (fun p _ => hg.deriv p) (mem_univ y) (mem_univ x)

theorem carried_smooth (h : Core.Motion T v Φ Ψ) (ht : t ∈ Icc 0 T) (g : Data) :
    ContDiff ℝ ∞ (carried g Ψ t) := by
  have hΨ : ContDiff ℝ ∞ (Ψ t) :=
    h.backward.comp_contDiff ((contDiff_const (c := t)).prodMk contDiff_id)
      (fun _ => ⟨ht, trivial⟩)
  exact (g.smooth _).comp (L.contDiff.comp (hΨ.comp L.symm.contDiff))

theorem measurable_shifted (h : Core.Motion T v Φ Ψ) (ht : t ∈ Icc 0 T) (g : Data) :
    Measurable (shifted g Ψ t) :=
  (carried_smooth h ht g).continuous.measurable.sub measurable_const

theorem path_endpoint (h : Core.Motion T v Φ Ψ) (ht : t ∈ Icc 0 T) (x : E) :
    Φ t (Ψ t (L.symm x)) = L.symm x := h.right t ht _

theorem path_restrict (h : Core.Motion T v Φ Ψ) (ht : t ∈ Icc 0 T) (x : Point) :
    Transport.Trajectory t v (fun r => Φ r x) :=
  fun r hr => (h.trajectory x r (Icc_subset_Icc_right ht.2 hr)).mono
    (Icc_subset_Icc_right ht.2)

theorem carried_initial (h : Core.Motion T v Φ Ψ) (g : Data) (x : E) :
    carried g Ψ 0 x = g x := by
  have h0 : Ψ 0 = id := by
    funext y
    simpa only [h.initial, id_eq] using h.left 0 (left_mem_Icc.mpr h.positive.le) y
  rw [carried, h0, id_eq, L.apply_symm_apply]

theorem Slope.initial (hg : Size R m l g) (h : Core.Motion T v Φ Ψ) :
    Slope g Ψ 0 (4 * l) := by
  intro x y
  rw [shifted, shifted, sub_sub_sub_cancel_right, carried_initial h, carried_initial h]
  exact (hg.lipschitz _ _).trans (mul_le_mul_of_nonneg_right
    (by linarith [hg.lpos]) (norm_nonneg _))

theorem Slope.short (h : Core.Motion T v Φ Ψ) (hD : 0 ≤ D)
    (hLip : ∀ r ∈ Icc 0 T, ∀ x y, ‖v r x - v r y‖ ≤ D * ‖x-y‖)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (hst : s ≤ t) (hsmall : D * (t-s) ≤ 1/128)
    (hl : 0 < l) (hg : Slope g Ψ s (4*l)) :
    Slope g Ψ t (16*l) := by
  intro x y
  let a := Ψ t (L.symm x)
  let b := Ψ t (L.symm y)
  have hi : ‖Φ s a - Φ s b‖ ≤ 2 * ‖x-y‖ := by
    have he := short_inverse hD (h.trajectory a) (h.trajectory b) hLip hs ht hst hsmall
    dsimp only [a,b] at he
    rw [h.right t ht, h.right t ht, ← map_sub] at he
    exact he.trans (mul_le_mul_of_nonneg_left (norm_L_symm _) zero_le_two)
  have hb := hg (L (Φ s a)) (L (Φ s b))
  simp only [shifted, carried, L.symm_apply_apply, h.left s hs a, h.left s hs b, ← map_sub] at hb
  refine hb.trans ?_
  have hi' := (norm_L_upper _).trans (mul_le_mul_of_nonneg_left hi zero_le_two)
  exact (mul_le_mul_of_nonneg_left hi' (by positivity : 0 ≤ 4*l)).trans_eq (by ring)

/-- Every particle carrying a nonzero shifted scalar starts well outside
the origin in the product norm. -/
theorem Size.outside (hg : Size R m l g) {z : Point} (hz : g (L z) ≠ g 0) :
    5 * R / 2 ≤ ‖z‖ := by
  have he : 5 * R < ‖L z‖ := lt_of_not_ge fun hn => hz (hg.plateau _ hn)
  linarith only [he,norm_L_upper z]

theorem Size.improved (hg : Size R m l g) (h : Core.Motion T v Φ Ψ)
    (hr : 0 < R) (hD : 0 ≤ D) (ht : t ∈ Icc 0 T)
    (hsmall : D*t ≤ 1/128)
    (hv : ∀ r ∈ Icc 0 t, ∀ z, ‖v r z‖ ≤ D * (R + ‖z‖))
    (hLip : ∀ r ∈ Icc 0 t, ∀ x y, R ≤ ‖x‖ → R ≤ ‖y‖ →
      ‖v r x - v r y‖ ≤ D * ‖x-y‖) :
    Slope g Ψ t (4 * l) := by
  have aux (x y : E) (hx : g (L (Ψ t (L.symm x))) ≠ g 0) :
      ‖shifted g Ψ t x - shifted g Ψ t y‖ ≤ 4*l*‖x-y‖ := by
    let a := Ψ t (L.symm x)
    let b := Ψ t (L.symm y)
    have hx' : 5 * R / 2 ≤ ‖Φ 0 a‖ := by
      rw [h.initial,id_eq]
      exact hg.outside hx
    have hi := trajectory_inverse hr hD ht.1 hsmall hv
      (path_restrict h ht a) (path_restrict h ht b) hLip hx'
    rw [h.initial, id_eq, id_eq] at hi
    have hi' : ‖a - b‖ ≤ 2 * ‖x-y‖ := by
      dsimp only [a,b] at hi
      rw [h.right t ht,h.right t ht,← map_sub] at hi
      exact hi.trans (mul_le_mul_of_nonneg_left (norm_L_symm _) zero_le_two)
    rw [shifted, shifted, sub_sub_sub_cancel_right]
    refine (hg.lipschitz (L a) (L b)).trans ?_
    rw [← map_sub]
    have hh := (norm_L_upper _).trans (mul_le_mul_of_nonneg_left hi' zero_le_two)
    exact (mul_le_mul_of_nonneg_left hh hg.lpos.le).trans_eq (by ring)
  intro x y
  by_cases hx : g (L (Ψ t (L.symm x))) = g 0
  · by_cases hy : g (L (Ψ t (L.symm y))) = g 0
    · have hl := hg.lpos
      simp only [shifted, carried, hx, hy, sub_self, norm_zero]
      positivity
    · rw [norm_sub_rev,norm_sub_rev x y]
      exact aux y x hy
  · exact aux x y hx

end Gsqg.Plane.Exterior

module

public import Gsqg.Plane.Exterior.Kinematics
public import Gsqg.Plane.Exterior.TimeMeasure

/-!
# Confinement and the relative displacement between two observation times
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace Gsqg.Plane.Exterior
open Local

variable {R m l T D s t : ℝ} {g f : Data} {v Φ Ψ : Velocity}

/-- Euclidean transport from time `s` to time `t`. -/
def between (Φ Ψ : Velocity) (t s : ℝ) : E → E :=
  L ∘ (Φ t ∘ Ψ s) ∘ L.symm

theorem between_preserving (h : Core.Motion T v Φ Ψ)
    (hb : MeasurePreserving (Ψ s)) (ht : t ∈ Icc 0 T) :
    MeasurePreserving (between Φ Ψ t s) :=
  measurePreserving_conj ((h.preserving t ht).comp hb)

theorem shifted_between (h : Core.Motion T v Φ Ψ) (ht : t ∈ Icc 0 T)
    (g : Data) (s : ℝ) (y : E) :
    shifted g Ψ t (between Φ Ψ t s y) = shifted g Ψ s y := by
  simp only [shifted, carried, between, Function.comp_apply, L.symm_apply_apply, h.left t ht (Ψ s (L.symm y))]

theorem core_confined (h : Core.Motion T v Φ Ψ) (hr : 0 < R) (hD : 0 ≤ D)
    (ht : t ∈ Icc 0 T) (hsmall : D*t ≤ 1/128)
    (hv : ∀ r ∈ Icc 0 t, ∀ z, ‖v r z‖ ≤ D * (R + ‖z‖))
    (hs : ∀ x : E, f x ≠ 0 → ‖x‖ ≤ R / 8) (y : E) (hy : carried f Ψ t y ≠ 0) :
    ‖L.symm y‖ ≤ R / 2 := by
  let a := Ψ t (L.symm y)
  have he : ‖Φ 0 a‖ ≤ R / 8 := by
    rw [h.initial,id_eq]
    exact (norm_L_lower a).trans (hs (L a) hy)
  have hi := trajectory_inner hr hD ht.1 hsmall hv (path_restrict h ht a)
    (right_mem_Icc.mpr ht.1) he
  simpa only [a,h.right t ht (L.symm y)] using hi

theorem Size.separated (hg : Size R m l g) (h : Core.Motion T v Φ Ψ)
    (hr : 0 < R) (hD : 0 ≤ D) (ht : t ∈ Icc 0 T) (hsmall : D*T ≤ 1/128)
    (hv : ∀ r ∈ Icc 0 T, ∀ z, ‖v r z‖ ≤ D * (R + ‖z‖))
    {y : E} (hy : shifted g Ψ t y ≠ 0) :
    R ≤ ‖L.symm y‖ := by
  let a := Ψ t (L.symm y)
  have he : 2 * R ≤ ‖Φ 0 a‖ := by
    rw [h.initial, id_eq]
    have ho : 5 * R / 2 ≤ ‖a‖ := hg.outside (sub_ne_zero.mp hy)
    linarith
  have hi := trajectory_outer hr hD h.positive.le hsmall hv (h.trajectory a) ht he
  simpa only [a,h.right t ht (L.symm y)] using hi

theorem Size.inner_zero (hg : Size R m l g) (h : Core.Motion T v Φ Ψ)
    (hr : 8 < R) (hD : 0 ≤ D) (ht : t ∈ Icc 0 T) (hsmall : D*T ≤ 1/128)
    (hv : ∀ r ∈ Icc 0 T, ∀ z, ‖v r z‖ ≤ D * (R + ‖z‖))
    (y : E) (hy : ‖y‖ ≤ 8) :
    shifted g Ψ t y = 0 := by
  by_contra hne
  exact (not_le.mpr hr) ((hg.separated h (by linarith) hD ht hsmall hv hne).trans
    ((norm_L_symm y).trans hy))

theorem Size.displacement (hg : Size R m l g) (h : Core.Motion T v Φ Ψ)
    (hr : 0 < R) (hD : 0 ≤ D) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (hsmall : D*T ≤ 1/128)
    (hv : ∀ r ∈ Icc 0 T, ∀ z, ‖v r z‖ ≤ D * (R + ‖z‖))
    (y : E) (hy : shifted g Ψ s y ≠ 0) :
    ‖between Φ Ψ t s y - y‖ ≤ 8*D*|t-s| * ‖y‖ := by
  let a := Ψ s (L.symm y)
  have he : Φ s a = L.symm y := h.right s hs _
  have hx := hg.separated h hr hD hs hsmall hv hy
  have hb := trajectory_displacement hr hD h.positive.le hsmall hv (h.trajectory a) ht hs
  rw [he] at hb
  have hq : between Φ Ψ t s y - y = L (Φ t a - L.symm y) := by
    rw [map_sub, L.apply_symm_apply]
    rfl
  rw [hq]
  refine (norm_L_upper _).trans ((mul_le_mul_of_nonneg_left hb zero_le_two).trans ?_)
  have hi := mul_le_mul_of_nonneg_right
    (show R + ‖L.symm y‖ ≤ 2 * ‖y‖ by linarith [norm_L_symm y])
    (show 0 ≤ D * |t-s| by positivity)
  linarith only [hi]

theorem relative_step (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (hD : 0 ≤ D) (hsmall : D*T ≤ 1/128) :
    8*D*|t-s| ≤ 1/2 := by
  have hd : |t-s| ≤ T := abs_le.mpr ⟨by linarith [hs.2,ht.1], by linarith [hs.1,ht.2]⟩
  linarith only [mul_le_mul_of_nonneg_left hd hD,hsmall]

theorem Slope.major (h : Slope g Ψ t l) (hb : ∀ y, ‖shifted g Ψ t y‖ ≤ m)
    (hz : ∀ y, ‖y‖ ≤ 8 → shifted g Ψ t y = 0) (y : E) :
    ‖shifted g Ψ t y‖ ≤ min m (l * ‖y‖) := by
  refine le_min (hb _) ?_
  simpa only [hz 0 (by simp), sub_zero] using h y 0

end Gsqg.Plane.Exterior

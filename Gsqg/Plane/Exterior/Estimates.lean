module

public import Gsqg.Plane.Exterior.Bootstrap
public import Gsqg.Plane.Exterior.Observation
public import Gsqg.Plane.Exterior.Parameters

/-!
# The total exterior velocity and its derivatives

Each observation is estimated with the two amplitude and slope pairs
kept separate. No uniformity of the raw amplitudes or slopes is needed.
-/

@[expose] public section
noncomputable section

open Set
open scoped ContDiff

namespace Gsqg.Plane.Exterior
open Local

variable {α R ε m l n k T D B C η t s : ℝ} {f g j : Data} {v Φ Ψ : Velocity}

theorem Inputs.field_bound (a : Inputs α R ε f g j m l n k)
    (ha : 0 < α) (hu : α < 1) (w : Tolerance α R ε D T η B)
    (h : Dynamics α T f g j v Φ Ψ) (t : ℝ) (ht : t ∈ Icc 0 T) (z : Point) :
    ‖exterior α g j Ψ t z‖ ≤ η * ‖z‖ :=
  (a.field_le ha hu h.flow ht ((a.slopes ha hu w.toWindow h t ht).relax a.first.lpos
    a.second.lpos) z).trans (mul_le_mul_of_nonneg_right w.field (norm_nonneg _))

theorem Inputs.field_deriv (a : Inputs α R ε f g j m l n k)
    (ha : 0 < α) (hu : α < 1) (w : Window α R ε D T)
    (h : Dynamics α T f g j v Φ Ψ) (t : ℝ) (ht : t ∈ Icc 0 T) :
    fderiv ℝ (exterior α g j Ψ t) 0 =
      fderiv ℝ (inc α (shifted g Ψ t)) 0 + fderiv ℝ (inc α (shifted j Ψ t)) 0 := by
  obtain ⟨sg,sj⟩ := a.slopes ha hu w h t ht
  obtain ⟨zg,zj⟩ := a.vacuum ha hu w h t ht
  have hl := a.first.lpos
  have hk := a.second.lpos
  exact fderiv_add
    (inc_diff_zero ha hu a.first.mpos (by positivity : 0 < 4*l)
      (measurable_shifted h.flow ht g) (sg.major (a.first.bound_shifted Ψ t) zg) zg)
    (inc_diff_zero ha hu a.second.mpos (by positivity : 0 < 4*k)
      (measurable_shifted h.flow ht j) (sj.major (a.second.bound_shifted Ψ t) zj) zj)

theorem Inputs.rate (a : Inputs α R ε f g j m l n k)
    (ha : 0 < α) (hu : α < 1) (hB : TemporalEstimate α B)
    (w : Tolerance α R ε D T η B) (h : Dynamics α T f g j v Φ Ψ)
    (t : ℝ) (ht : t ∈ Icc 0 T) (s : ℝ) (hs : s ∈ Icc 0 T) :
    ‖fderiv ℝ (exterior α g j Ψ t) 0 - fderiv ℝ (exterior α g j Ψ s) 0‖ ≤
      η * |t-s| := by
  have st := (a.slopes ha hu w.toWindow h t ht).relax a.first.lpos a.second.lpos
  have ss := (a.slopes ha hu w.toWindow h s hs).relax a.first.lpos a.second.lpos
  have hdr := a.drift ha hu w.toWindow h
  have h₁ := hB w.toWindow h.flow h.backward_mp a.first a.small₁ hdr ht hs st.1 ss.1
  have h₂ := hB w.toWindow h.flow h.backward_mp a.second a.small₂ hdr ht hs st.2 ss.2
  rw [a.field_deriv ha hu w.toWindow h t ht, a.field_deriv ha hu w.toWindow h s hs,
    add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right w.temporal (abs_nonneg (t-s)))

theorem Inputs.analytic (a : Inputs α R ε f g j m l n k)
    (ha : 0 < α) (hu : α < 1) (hC : 1 ≤ C) (hA : SpatialEstimate α C)
    (w : Tolerance α R ε D T η B) (h : Dynamics α T f g j v Φ Ψ)
    (t : ℝ) (ht : t ∈ Icc 0 T) (i : ℕ) (hi : 0 < i) (z : Point) (hz : ‖z‖ ≤ 2) :
    ‖iteratedFDeriv ℝ i (exterior α g j Ψ t) z‖ ≤ C^(i+1) * i.factorial * η := by
  have st := (a.slopes ha hu w.toWindow h t ht).relax a.first.lpos a.second.lpos
  have hdr := a.drift ha hu w.toWindow h
  obtain ⟨hg,h₁⟩ := hA w.toWindow h.flow a.first a.small₁ hdr ht st.1 z hz
  obtain ⟨hj,h₂⟩ := hA w.toWindow h.flow a.second a.small₂ hdr ht st.2 z hz
  have hi' : (i : WithTop ℕ∞) ≤ ∞ := by simp
  rw [exterior, iteratedFDeriv_add_apply (hg.of_le hi') (hj.of_le hi')]
  refine (norm_add_le _ _).trans ((add_le_add (h₁ i hi) (h₂ i hi)).trans ?_)
  have hc := zero_lt_one.trans_le hC
  refine le_trans ?_ (mul_le_mul_of_nonneg_left w.spatial
    (by positivity : 0 ≤ C^(i+1) * (i.factorial : ℝ)))
  exact le_of_eq (by ring)

end Gsqg.Plane.Exterior

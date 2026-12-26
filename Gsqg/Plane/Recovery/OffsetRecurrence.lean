module

public import Gsqg.Plane.Recovery.OffsetBarrier
public import Gsqg.Plane.Recovery.OffsetGrowth
public import Gsqg.Plane.Recovery.OffsetPath

/-!
# Comparison on successive moving boxes

Both error bounds hold pointwise at every time, including at the center.
The proof passes from a majorant on one layer to the explicit exponential
majorant on the next layer. It does not need a measurable selection of
maximizing points.
-/

@[expose] public section
noncomputable section
open Set Real MeasureTheory
namespace Gsqg.Plane.Recovery.Offset.Data
open MovingFrame FrameComparison CenterCell

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

variable {S α : ℝ} {M : ℝ → Mat} {u : Velocity} {h : Motion α S u} {F : Frame S M}
  (d : Data h F)

def A (i : ℕ) := barrier S d.D d.E d.Λ i

theorem A_nonneg (i : ℕ) (r : ℝ) : 0 ≤ d.A i r :=
  barrier.nonneg h.positive.le d.geometry.size.le

theorem A_cont (i : ℕ) : Continuous (d.A i) :=
  barrier.continuous _ _ _ _ _

theorem step (i : ℕ) (t : Icc 0 S) :
    (1+t.val) * ((1+2*d.D)*exp (-2*d.E)) +
      d.Λ * (∫ r in (0:ℝ)..t.val, d.A i r) ≤ d.A (i+1) t :=
  barrier.step d.geometry.size.le d.Λ_nonneg t.property i

theorem mass_unit {z : Point} (hz : |z.2| ≤ 2*d.D) (r : ℝ) :
    (1+|z.2|) * (d.ε*d.p (d.label r z)) ≤ 1 :=
  (mul_le_mul (add_le_add le_rfl hz) (mul_le_of_le_one_right d.eps (d.p_unit _).2)
    (mul_nonneg d.eps (d.p_unit _).1) (by linarith [d.extent])).trans d.eps_small

theorem base : d.OnLayer 0 (d.A 0) := by
  intro r hr z hz
  have hv := (d.layer_mono (Nat.zero_le _) hr hz).2
  have ha : 1+2*d.D ≤ d.A 0 r :=
    barrier.base h.positive.le d.geometry.size.le (zero_le_one.trans d.geometry.depth)
      d.Λ_nonneg hr.1
  constructor
  · have he := d.error_unit ⟨r,hr⟩ z hr
    simp only [error,Z,Motion.terminal h F d.geometry.width] at he
    exact ((mul_le_of_le_one_right (by positivity) he).trans (add_le_add le_rfl hv)).trans ha
  · exact fun _ => (d.mass_unit hv r).trans ((by linarith [d.extent] : 1 ≤ 1+2*d.D).trans ha)

theorem along {i : ℕ} (hi : i < ⌈d.E⌉₊) (ha : d.OnLayer i (d.A i))
    (t : Icc 0 S) {z : Point} (hz : z ∈ layer F d.Q d.D d.E (i+1) t)
    {r : ℝ} (hr : r ∈ Icc 0 t.val) :
    Motion.X h F d.w t z r ∈ layer F d.Q d.D d.E i r ∧
    Motion.X h F d.w t z r ∈ box (aspect F d.Q r) (2*d.D) ∧
    ‖d.Z t z r‖ ≤ d.R/2 ∧
    ‖d.diff r (Motion.X h F d.w t z r)‖ ≤ d.c*d.A i r := by
  have hs : r ∈ Icc 0 S := ⟨hr.1,hr.2.trans t.property.2⟩
  have hn (y : Point) (hy : ‖y - Motion.X h F d.w t z r‖ ≤ d.size) :=
    (Motion.neighborhood h d.geometry t hi hz hr hy).1
  have hy := hn (Motion.X h F d.w t z r)
    (by rw [sub_self,norm_zero]; exact d.geometry.gap_pos.le)
  exact ⟨hy,d.layer_mono hi.le hs hy,d.layer_shift hi.le hs hy,
    d.difference hi.le ha hs (d.A_nonneg i r) hn⟩

theorem scalar_step {i : ℕ} (hi : i < ⌈d.E⌉₊) (ha : d.OnLayer i (d.A i))
    (t : Icc 0 S) {z : Point} (hz : z ∈ layer F d.Q d.D d.E (i+1) t) :
    (1+|z.2|) * |d.q (d.label t z) - d.W t (z+d.a t)| ≤ d.A (i+1) t := by
  have hsub : Icc (0:ℝ) t.val ⊆ Icc 0 S := Icc_subset_Icc_right t.property.2
  have hv := fun {r : ℝ} (hr : r ∈ Icc 0 t.val) => d.along hi ha t hz hr
  have hd (r : ℝ) (hr : r ∈ Ioo 0 t.val) := d.error_deriv t z
    (r := r) ⟨hr.1,hr.2.trans_le t.property.2⟩ (hv (Ioo_subset_Icc_self hr)).2.2.1
  have he : (1+|d.Y t z t|)*|d.error t z t| ≤ d.A (i+1) t := by
    refine le_trans (weighted_growth t.property.1 (exp_pos _).le d.weight d.cost
      d.gain (d.A_cont i) ((d.path_cont t z).snd.mono hsub)
      ((d.error_cont t z).mono hsub) (fun _ hr => d.verticalSpeed_deriv t z hr)
      (fun _ hr => (hd _ hr).1) ?_ ?_ ?_ ?_ ?_ ?_ ?_) (d.step i t)
    · exact fun _ hr => (hv hr).2.1.2
    · intro r hr
      obtain ⟨_,_,hZ,hg⟩ := hv (Ioo_subset_Icc_self hr)
      exact (d.verticalSpeed_global (hsub (Ioo_subset_Icc_self hr)) t z hZ).trans
        (add_le_add le_rfl hg)
    · intro r hr
      exact d.along_bound ha t z (hsub (Ioo_subset_Icc_self hr))
        (hv (Ioo_subset_Icc_self hr)).1
    · exact fun _ hr => d.error_unit t z (hsub (Ioo_subset_Icc_self hr))
    · intro r hr
      exact (hd r hr).2.1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (hv (Ioo_subset_Icc_self hr)).2.2.2 (zero_le_one.trans d.weight)))
    · exact fun _ hr => (hd _ hr).2.2
    · exact d.initial_error t z (hv (left_mem_Icc.mpr t.property.1)).2.1
  simpa only [Y,error,Z,Motion.terminal h F d.geometry.width] using he

theorem young_step {i : ℕ} (hi : i < ⌈d.E⌉₊) (ha : d.OnLayer i (d.A i))
    (t : Icc 0 S) {z : Point} (hz : z ∈ layer F d.Q d.D d.E (i+1) t)
    (hy : 3*d.γ/2 ≤ |z.2|) :
    (1+|z.2|) * (d.ε*d.p (d.label t z)) ≤ d.A (i+1) t := by
  by_cases hp : d.p (d.label t z) = 0
  · rw [hp,mul_zero,mul_zero]
    exact d.A_nonneg _ _
  have hsub : Icc (0:ℝ) t.val ⊆ Icc 0 S := Icc_subset_Icc_right t.property.2
  have hcost : 1 ≤ d.Λ * (∫ r in (0:ℝ)..t.val, d.A i r) := by
    refine escape_cost t.property.1 d.gap d.cost d.escape
      ((d.path_cont t z).snd.mono hsub) (fun _ hr => d.verticalSpeed_deriv t z hr)
      (d.verticalSpeed_int t z) (d.b_int_to t) (fun _ hr => d.b_nonneg (hsub hr))
      (d.b_bound t) (d.A_cont i) (fun _ _ => d.A_nonneg _ _) ?_ (d.initial_tail t z hp) ?_
    · intro r hr hY
      obtain ⟨_,_,hZ,hg⟩ := d.along hi ha t hz hr
      exact (d.verticalSpeed_inside (hsub hr) t z hZ hY).trans (add_le_add le_rfl hg)
    · simpa only [Y,Motion.terminal h F d.geometry.width] using hy
  refine (d.mass_unit (d.layer_mono hi t.property hz).2 t).trans (hcost.trans ?_)
  refine le_trans (le_add_of_nonneg_left ?_) (d.step i t)
  have ht := t.property.1
  have hd := d.geometry.size
  positivity

theorem comparison (i : ℕ) (hi : i ≤ ⌈d.E⌉₊) : d.OnLayer i (d.A i) := by
  induction i with
  | zero => exact d.base
  | succ i ih =>
    have hi' : i < ⌈d.E⌉₊ := hi
    have ha := ih hi'.le
    intro r hr z hz
    exact ⟨d.scalar_step hi' ha ⟨r,hr⟩ hz,d.young_step hi' ha ⟨r,hr⟩ hz⟩

theorem final (t : Icc 0 S) : d.A ⌈d.E⌉₊ t ≤ exp (-d.E/2) :=
  barrier.final_bound d.Λ_nonneg d.horizon d.prefactor t.property.2

/-- The strip comparison in the whole square used for matrix recovery. -/
theorem final_error (t : Icc 0 S) (z : Point) (hz : ‖z‖ ≤ d.D) :
    |d.q (d.label t z) - d.W t (z+d.a t)| ≤ exp (-d.E/2) := by
  have he := (d.comparison _ le_rfl _ t.property z (d.inner_mem le_rfl t.property hz)).1
  exact (le_mul_of_one_le_left (abs_nonneg _) (le_add_of_nonneg_right (abs_nonneg _))).trans
    (he.trans (d.final t))

/-- The center evaluation is controlled by the same pointwise bound
on the same terminal layer. -/
theorem final_difference {r : ℝ} (hr : r ∈ Icc 0 S)
    {z : Point} (hz : z ∈ box (aspect F d.Q r) (d.D/2)) :
    ‖d.diff r z‖ ≤ d.c*exp (-d.E/2) := by
  have hn (y : Point) (hy : ‖y-z‖ ≤ d.size) : y ∈ layer F d.Q d.D d.E ⌈d.E⌉₊ r :=
    neighbor_mem (d.geometry.lower hr) hz hy
      (by linarith only [d.size_bound,(d.radius_bound le_rfl).1])
  exact (d.difference le_rfl (d.comparison _ le_rfl) hr (d.A_nonneg _ _) hn).trans
    (mul_le_mul_of_nonneg_left (d.final ⟨r,hr⟩) d.cost)

end Gsqg.Plane.Recovery.Offset.Data

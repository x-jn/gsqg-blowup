module

public import Gsqg.Plane.Exterior.Physical
public import Gsqg.Plane.Exterior.Slope
public import Gsqg.Plane.Exterior.Confinement

/-!
# Separation for every smooth trial

Lipschitz control on a short subsequent interval follows from the smooth
velocity of the individual trial. The improvement over the entire elapsed
interval uses only the data on the core and on each exterior component.
This keeps the final constants uniform even when the number of short
intervals is unbounded over a family.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace Gsqg.Plane.Exterior
open Local

variable {α R ε m l n k T D s t : ℝ} {f g j : Data} {v Φ Ψ : Velocity}

def PairSlope (g j : Data) (Ψ : Velocity) (t l k : ℝ) : Prop :=
  Slope g Ψ t l ∧ Slope j Ψ t k

theorem Slope.mono {l' : ℝ} (hg : Slope g Ψ t l) (hh : l ≤ l') :
    Slope g Ψ t l' :=
  fun x y => (hg x y).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))

theorem PairSlope.relax (h : PairSlope g j Ψ t (4*l) (4*k)) (hl : 0 < l) (hk : 0 < k) :
    PairSlope g j Ψ t (16*l) (16*k) :=
  ⟨h.1.mono (by linarith),h.2.mono (by linarith)⟩

theorem Inputs.field_lip (a : Inputs α R ε f g j m l n k)
    (ha : 0 < α) (hu : α < 1) (h : Core.Motion T v Φ Ψ)
    (ht : t ∈ Icc 0 T) (hL : PairSlope g j Ψ t (16*l) (16*k)) (x y : Point) :
    ‖exterior α g j Ψ t x - exterior α g j Ψ t y‖ ≤ 2 * unitSlope α * ε * ‖x-y‖ := by
  have h₁ := a.first.inc_lip ha hu h ht a.small₁ hL.1 x y
  have h₂ := a.second.inc_lip ha hu h ht a.small₂ hL.2 x y
  rw [exterior, Pi.add_apply, Pi.add_apply, add_sub_add_comm]
  exact ((norm_add_le _ _).trans (add_le_add h₁ h₂)).trans_eq (by ring)

theorem Inputs.field_le (a : Inputs α R ε f g j m l n k)
    (ha : 0 < α) (hu : α < 1) (h : Core.Motion T v Φ Ψ)
    (ht : t ∈ Icc 0 T) (hL : PairSlope g j Ψ t (16*l) (16*k)) (x : Point) :
    ‖exterior α g j Ψ t x‖ ≤ 2 * unitSlope α * ε * ‖x‖ := by
  have h0 : exterior α g j Ψ t 0 = 0 := by simp [exterior]
  simpa only [h0,sub_zero] using a.field_lip ha hu h ht hL x 0

theorem Inputs.growth (a : Inputs α R ε f g j m l n k)
    (ha : 0 < α) (hu : α < 1) (w : Window α R ε D T)
    (h : Dynamics α T f g j v Φ Ψ)
    (ht : t ∈ Icc 0 T) (hL : PairSlope g j Ψ t (16*l) (16*k)) (x : Point) :
    ‖v t x‖ ≤ D * (R + ‖x‖) := by
  have hr := w.radius
  have he := a.field_le ha hu h.flow ht hL x
  have hb := core_growth ha hu hr (carried_smooth h.flow ht f).continuous.measurable
    (fun y => a.core (L (Ψ t (L.symm y)))) x
  rw [h.split t ht, Pi.add_apply]
  refine (norm_add_le _ _).trans ((add_le_add hb he).trans ?_)
  have hu₀ := mul_nonneg (mul_nonneg zero_le_two (unitSlope_nonneg ha hu)) w.tolerance.le
  have hi := mul_le_mul_of_nonneg_right w.growth (add_nonneg hr.le (norm_nonneg x))
  linarith only [hi,mul_nonneg hu₀ hr.le]

theorem Window.restrict (w : Window α R ε D T) (ht : t ∈ Icc 0 T) :
    D * t ≤ 1/128 :=
  (mul_le_mul_of_nonneg_left ht.2 w.positive.le).trans w.small

theorem Inputs.improve (a : Inputs α R ε f g j m l n k)
    (ha : 0 < α) (hu : α < 1) (w : Window α R ε D T)
    (h : Dynamics α T f g j v Φ Ψ) (ht : t ∈ Icc 0 T)
    (hL : ∀ r ∈ Icc 0 t, PairSlope g j Ψ r (16*l) (16*k)) :
    PairSlope g j Ψ t (4*l) (4*k) := by
  have hi : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hv (r) (hr : r ∈ Icc 0 t) := a.growth ha hu w h (hi hr) (hL r hr)
  have hl (r) (hr : r ∈ Icc 0 t) (x y : Point) (hx : R ≤ ‖x‖) (hy : R ≤ ‖y‖) :
      ‖v r x - v r y‖ ≤ D * ‖x-y‖ := by
    have hk := core_confined h.flow w.radius w.positive.le (hi hr) (w.restrict (hi hr))
      (fun s hs => hv s (Icc_subset_Icc_right hr.2 hs)) a.support
    have hb := core_far ha hu w.radius (carried_smooth h.flow (hi hr) f).continuous.measurable
      (fun z => a.core (L (Ψ r (L.symm z)))) hk x y hx hy
    have he := a.field_lip ha hu h.flow (hi hr) (hL r hr) x y
    rw [h.split r (hi hr), Pi.add_apply, Pi.add_apply, add_sub_add_comm]
    refine ((norm_add_le _ _).trans (add_le_add hb he)).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right w.exterior (norm_nonneg _)
  exact ⟨a.first.improved h.flow w.radius w.positive.le ht (w.restrict ht) hv hl,
    a.second.improved h.flow w.radius w.positive.le ht (w.restrict ht) hv hl⟩

/-- Pass from an improvement on an initial interval to a bound on the
closed slab. The short-step length need only be positive for this solution. -/
theorem Inputs.slopes (a : Inputs α R ε f g j m l n k)
    (ha : 0 < α) (hu : α < 1) (w : Window α R ε D T)
    (h : Dynamics α T f g j v Φ Ψ) (t : ℝ) (ht : t ∈ Icc 0 T) :
    PairSlope g j Ψ t (4*l) (4*k) := by
  obtain ⟨M,hM,hLip⟩ := h.lipschitz
  let δ := (1:ℝ) / (128 * (M+1))
  have hδ : 0 < δ := by unfold δ; positivity
  have hsmall : M * δ ≤ 1/128 := by
    unfold δ
    field_simp
    linarith
  have step (s r : ℝ) (hs : s ∈ Icc 0 T) (hr : r ∈ Icc 0 T)
      (hsr : s ≤ r) (hgap : r - s ≤ δ)
      (hgood : PairSlope g j Ψ s (4*l) (4*k)) :
      PairSlope g j Ψ r (16*l) (16*k) := by
    have hb := (mul_le_mul_of_nonneg_left hgap hM).trans hsmall
    exact ⟨Slope.short h.flow hM hLip hs hr hsr hb a.first.lpos hgood.1,
      Slope.short h.flow hM hLip hs hr hsr hb a.second.lpos hgood.2⟩
  have aux (i : ℕ) (r : ℝ) (hr : r ∈ Icc 0 T) (hb : r ≤ (i:ℝ)*δ) :
      PairSlope g j Ψ r (4*l) (4*k) := by
    induction i generalizing r with
    | zero =>
      have he : r = 0 := by simpa using le_antisymm (by simpa using hb : r ≤ 0) hr.1
      rw [he]
      exact ⟨Slope.initial a.first h.flow, Slope.initial a.second h.flow⟩
    | succ i ih =>
      refine a.improve ha hu w h hr (fun u hu' => ?_)
      let s := min u ((i:ℝ)*δ)
      have hu0 : u ∈ Icc 0 T := Icc_subset_Icc_right hr.2 hu'
      have hs : s ∈ Icc 0 T :=
        ⟨le_min hu'.1 (by positivity), (min_le_left _ _).trans hu0.2⟩
      have hgap : u - s ≤ δ := by
        rw [Nat.cast_succ, add_mul, one_mul] at hb
        rw [sub_le_iff_le_add', ← sub_le_iff_le_add]
        exact le_min (sub_le_self _ hδ.le) (by linarith only [hu'.2,hb])
      exact step s u hs hu0 (min_le_left _ _) hgap (ih s hs (min_le_right _ _))
  obtain ⟨i,hi⟩ := exists_nat_gt (t / δ)
  exact aux i t ht ((div_lt_iff₀ hδ).mp hi).le

theorem Inputs.drift (a : Inputs α R ε f g j m l n k)
    (ha : 0 < α) (hu : α < 1) (w : Window α R ε D T)
    (h : Dynamics α T f g j v Φ Ψ) (t : ℝ) (ht : t ∈ Icc 0 T) (x : Point) :
    ‖v t x‖ ≤ D * (R + ‖x‖) :=
  a.growth ha hu w h ht ((a.slopes ha hu w h t ht).relax a.first.lpos a.second.lpos) x

theorem Inputs.confined (a : Inputs α R ε f g j m l n k)
    (ha : 0 < α) (hu : α < 1) (w : Window α R ε D T)
    (h : Dynamics α T f g j v Φ Ψ) (t : ℝ) (ht : t ∈ Icc 0 T) (x : Point)
    (hx : R/2 < ‖x‖) : (pull f ∘ Ψ t) x = 0 := by
  have he := core_confined h.flow w.radius w.positive.le ht (w.restrict ht)
    (fun r hr => a.drift ha hu w h r (Icc_subset_Icc_right ht.2 hr)) a.support (L x)
  rw [L.symm_apply_apply] at he
  by_contra hn
  exact (not_le.mpr hx) (he (by simpa only [carried, L.symm_apply_apply, Function.comp_apply, pull, ne_eq] using hn))

theorem Inputs.vacuum (a : Inputs α R ε f g j m l n k)
    (ha : 0 < α) (hu : α < 1) (w : Window α R ε D T)
    (h : Dynamics α T f g j v Φ Ψ) (t : ℝ) (ht : t ∈ Icc 0 T) :
    (∀ y, ‖y‖ ≤ 8 → shifted g Ψ t y = 0) ∧ (∀ y, ‖y‖ ≤ 8 → shifted j Ψ t y = 0) :=
  ⟨a.first.inner_zero h.flow w.large w.positive.le ht w.small (a.drift ha hu w h),
    a.second.inner_zero h.flow w.large w.positive.le ht w.small (a.drift ha hu w h)⟩

end Gsqg.Plane.Exterior

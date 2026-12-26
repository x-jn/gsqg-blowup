module

public import Gsqg.Plane.Torus.Basic
public import Gsqg.Plane.Torus.BootstrapFar

/-!
# Separation from every periodic copy of the core

Translate both trajectories by the same lattice vector. A particle
carrying exterior data starts far from every lattice point. If the other
particle starts near some lattice point, their initial separation controls
both displacements measured from that point. Otherwise both stay outside
all cores and the off-support Lipschitz estimate applies along the pair.

As in the planar argument, the global Lipschitz constant of an individual
solution determines only the number of short intervals in the bootstrap.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace Gsqg.Plane.Torus
open Local Exterior

variable {α R ε m l n k T D s t δ : ℝ} {f : Data} {p g j : E → ℝ}
  {v Φ Ψ : Velocity} {X Y : ℝ → Point}

private def Distant (δ r : ℝ) (x : Point) : Prop :=
  ∀ i, r ≤ ‖x - period δ i‖

private theorem shifted_path (hX : Transport.Trajectory t v X)
    (hp : ∀ r ∈ Icc 0 t, ∀ z i, v r (z + period δ i) = v r z) (i : Mode) :
    Transport.Trajectory t v (fun r => X r - period δ i) := by
  intro r hr
  have he := hp r hr (X r - period δ i) i
  rw [sub_add_cancel] at he
  change HasDerivWithinAt (fun u => X u - period δ i)
    (v r (X r - period δ i)) (Icc 0 t) r
  rw [← he]
  exact (hX r hr).sub_const (period δ i)

private theorem inverse_along (hD : 0 ≤ D) (ht : 0 ≤ t) (hsmall : D * t ≤ 1 / 128)
    (hX : Transport.Trajectory t v X) (hY : Transport.Trajectory t v Y)
    (hLip : ∀ r ∈ Icc 0 t, ‖v r (X r) - v r (Y r)‖ ≤ D * ‖X r - Y r‖) :
    ‖X 0 - Y 0‖ ≤ 2 * ‖X t - Y t‖ := by
  let d := fun r => X r - Y r
  let w := fun r => v r (X r) - v r (Y r)
  have hd : ∀ r ∈ Icc 0 t, HasDerivWithinAt d (w r) (Icc 0 t) r :=
    fun r hr => (hX r hr).sub (hY r hr)
  obtain ⟨a,ha,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc 0 t).Nonempty from ⟨0,left_mem_Icc.mpr ht⟩)
    (HasDerivWithinAt.continuousOn hd).norm
  have hbound (r : ℝ) (hr : r ∈ Icc 0 t) : ‖w r‖ ≤ D * ‖d a‖ :=
    (hLip r hr).trans (mul_le_mul_of_nonneg_left (hmax hr) hD)
  have hm : ‖d a - d t‖ ≤ D * ‖d a‖ * |a-t| := by
    rw [← Real.norm_eq_abs]
    exact (convex_Icc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le hd hbound
      (right_mem_Icc.mpr ht) ha
  have hs : D * |a - t| ≤ 1 / 128 := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ha.2)]
    exact (mul_le_mul_of_nonneg_left (sub_le_self _ ha.1) hD).trans hsmall
  have hz : ‖d 0‖ ≤ ‖d a‖ := hmax (left_mem_Icc.mpr ht)
  refine hz.trans ?_
  change ‖d a‖ ≤ 2 * ‖d t‖
  linarith only [hm,norm_sub_norm_le (d a) (d t),norm_nonneg (d a),
    mul_le_mul_of_nonneg_right hs (norm_nonneg (d a))]

private theorem periodic_inverse (hr : 0 < R) (hD : 0 ≤ D) (ht : 0 ≤ t)
    (hsmall : D * t ≤ 1 / 128)
    (hv : ∀ r ∈ Icc 0 t, ∀ z, ‖v r z‖ ≤ D * (R + ‖z‖))
    (hp : ∀ r ∈ Icc 0 t, ∀ z i, v r (z + period δ i) = v r z)
    (hX : Transport.Trajectory t v X) (hY : Transport.Trajectory t v Y)
    (hLip : ∀ r ∈ Icc 0 t, ∀ x y, Distant δ R x → Distant δ R y →
      ‖v r x - v r y‖ ≤ D * ‖x-y‖) (hx : Distant δ (5 * R / 2) (X 0)) :
    ‖X 0 - Y 0‖ ≤ 2 * ‖X t - Y t‖ := by
  by_cases hy : Distant δ (2 * R) (Y 0)
  · refine inverse_along hD ht hsmall hX hY (fun r h => hLip r h _ _ ?_ ?_)
    · exact fun i => trajectory_outer hr hD ht hsmall hv (shifted_path hX hp i) h
        (show 2 * R ≤ ‖X 0 - period δ i‖ by linarith only [hr,hx i])
    · exact fun i => trajectory_outer hr hD ht hsmall hv (shifted_path hY hp i) h (hy i)
  unfold Distant at hy
  push Not at hy
  obtain ⟨i,hi⟩ := hy
  have change_path {Z : ℝ → Point} (hZ : Transport.Trajectory t v Z) :
      ‖Z t - Z 0‖ ≤ (R + ‖Z 0 - period δ i‖) / 64 := by
    have hd := trajectory_displacement hr hD ht hsmall hv (shifted_path hZ hp i)
      (right_mem_Icc.mpr ht) (left_mem_Icc.mpr ht)
    simp only [sub_sub_sub_cancel_right, sub_zero, abs_of_nonneg ht] at hd
    linarith only [hd,mul_le_mul_of_nonneg_right hsmall
      (add_nonneg hr.le (norm_nonneg (Z 0 - period δ i)))]
  have hd := norm_sub_norm_le (X 0 - Y 0) (X t - Y t)
  rw [norm_sub_rev (X 0 - Y 0), sub_sub_sub_comm] at hd
  have h := hd.trans (norm_sub_le (X t - X 0) (Y t - Y 0))
  have hsep := norm_sub_norm_le (X 0 - period δ i) (Y 0 - period δ i)
  rw [sub_sub_sub_cancel_right] at hsep
  linarith only [change_path hX,change_path hY,hsep,h,hx i,hi,hr]

private theorem carried_measurable (h : Core.Motion T v Φ Ψ) (ht : t ∈ Icc 0 T)
    (hg : Continuous g) : Measurable (carry g Ψ t) := by
  have hΨ : ContDiff ℝ ∞ (Ψ t) :=
    h.backward.comp_contDiff ((contDiff_const (c := t)).prodMk contDiff_id)
      (fun _ => ⟨ht, trivial⟩)
  exact (hg.comp (L.continuous.comp (hΨ.continuous.comp L.symm.continuous))).measurable

private theorem carries_zero (h : Core.Motion T v Φ Ψ) (g : E → ℝ) (x : E) :
    carry g Ψ 0 x = g x := by
  have h0 : Ψ 0 = id := by
    funext y
    simpa only [h.initial, id_eq] using h.left 0 (left_mem_Icc.mpr h.positive.le) y
  rw [carry, h0, id_eq, L.apply_symm_apply]

private theorem slope_initial (hg : Component δ R m l g) (h : Core.Motion T v Φ Ψ) :
    BoundSlope g Ψ 0 (4 * l) := by
  intro x y
  rw [carries_zero h, carries_zero h]
  exact (hg.lip _ _).trans (mul_le_mul_of_nonneg_right
    (by linarith [hg.lpos]) (norm_nonneg _))

private theorem slope_short (h : Core.Motion T v Φ Ψ) (hD : 0 ≤ D)
    (hLip : ∀ r ∈ Icc 0 T, ∀ x y, ‖v r x - v r y‖ ≤ D * ‖x-y‖)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (hst : s ≤ t) (hsmall : D * (t-s) ≤ 1/128)
    (hl : 0 < l) (hg : BoundSlope g Ψ s (4*l)) :
    BoundSlope g Ψ t (16*l) := by
  intro x y
  let a := Ψ t (L.symm x)
  let b := Ψ t (L.symm y)
  have hi : ‖Φ s a - Φ s b‖ ≤ 2 * ‖x-y‖ := by
    have he := short_inverse hD (h.trajectory a) (h.trajectory b) hLip hs ht hst hsmall
    dsimp only [a,b] at he
    rw [h.right t ht, h.right t ht, ← map_sub] at he
    exact he.trans (mul_le_mul_of_nonneg_left (norm_L_symm _) zero_le_two)
  have hb := hg (L (Φ s a)) (L (Φ s b))
  simp only [carry, L.symm_apply_apply, h.left s hs a, h.left s hs b, ← map_sub] at hb
  refine hb.trans ?_
  have hi' := (norm_L_upper _).trans (mul_le_mul_of_nonneg_left hi zero_le_two)
  exact (mul_le_mul_of_nonneg_left hi' (by positivity : 0 ≤ 4*l)).trans_eq (by ring)

private theorem distant_of_nonzero (hg : Component δ R m l g)
    {z : Point} (hz : g (L z) ≠ 0) : Distant δ (5 * R / 2) z := by
  intro i
  have he : 5 * R < ‖L (z - period δ i)‖ := by
    by_contra! hh
    apply hz
    have eq := hg.periodic (L (z - period δ i)) i
    rw [← map_add, sub_add_cancel] at eq
    exact eq.trans (hg.plateau _ hh)
  linarith only [he,norm_L_upper (z - period δ i)]

private theorem slope_improved (hg : Component δ R m l g) (h : Core.Motion T v Φ Ψ)
    (hr : 0 < R) (hD : 0 ≤ D) (ht : t ∈ Icc 0 T)
    (hsmall : D*t ≤ 1/128)
    (hv : ∀ r ∈ Icc 0 t, ∀ z, ‖v r z‖ ≤ D * (R + ‖z‖))
    (hp : ∀ r ∈ Icc 0 t, ∀ z i, v r (z + period δ i) = v r z)
    (hLip : ∀ r ∈ Icc 0 t, ∀ x y, Distant δ R x → Distant δ R y →
      ‖v r x - v r y‖ ≤ D * ‖x-y‖) :
    BoundSlope g Ψ t (4 * l) := by
  have aux (x y : E) (hx : carry g Ψ t x ≠ 0) :
      ‖carry g Ψ t x - carry g Ψ t y‖ ≤ 4*l*‖x-y‖ := by
    let a := Ψ t (L.symm x)
    let b := Ψ t (L.symm y)
    have hx' : Distant δ (5 * R / 2) (Φ 0 a) := by
      rw [h.initial,id_eq]
      exact distant_of_nonzero hg hx
    have hi := periodic_inverse hr hD ht.1 hsmall hv hp
      (path_restrict h ht a) (path_restrict h ht b) hLip hx'
    rw [h.initial, id_eq, id_eq] at hi
    have hi' : ‖a - b‖ ≤ 2 * ‖x-y‖ := by
      dsimp only [a,b] at hi
      rw [h.right t ht,h.right t ht,← map_sub] at hi
      exact hi.trans (mul_le_mul_of_nonneg_left (norm_L_symm _) zero_le_two)
    refine (hg.lip (L a) (L b)).trans ?_
    rw [← map_sub]
    have hh := (norm_L_upper _).trans (mul_le_mul_of_nonneg_left hi' zero_le_two)
    exact (mul_le_mul_of_nonneg_left hh hg.lpos.le).trans_eq (by ring)
  intro x y
  by_cases hx : carry g Ψ t x = 0
  · by_cases hy : carry g Ψ t y = 0
    · have hl := hg.lpos
      simp only [hx, hy, sub_self, norm_zero]
      positivity
    · rw [norm_sub_rev,norm_sub_rev x y]
      exact aux y x hy
  · exact aux x y hx

theorem component_increment_lip (hg : Component δ R m l g) (ha : 0 < α) (hu : α < 1)
    (hb : m^(1-α)*l^α ≤ ε) (hp : BoundSlope g Ψ t (16*l)) (x y : Point) :
    ‖increment α g Ψ t x - increment α g Ψ t y‖ ≤ unitSlope α * ε * ‖x-y‖ := by
  have hl : 0 < 16*l := mul_pos (by norm_num) hg.lpos
  have hc : LipschitzWith ⟨16*l,hl.le⟩ (carry g Ψ t) := lipschitzWith_iff_norm_sub_le.mpr hp
  have bound : ∀ z, ‖carry g Ψ t z‖ ≤ m := fun z => hg.bound _
  refine (velocity_slope ha hu hc.continuous.measurable bound hl.le hp x y).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have he := mul_le_mul_of_nonneg_left (enlarge_slope hg.lpos hb)
    (mul_nonneg zero_le_two (gradientConstant_nonneg ha hu))
  simpa only [unitSlope, mul_assoc] using he

private def Both (g j : E → ℝ) (Ψ : Velocity) (t l k : ℝ) : Prop :=
  BoundSlope g Ψ t l ∧ BoundSlope j Ψ t k

private theorem pair_lip (a : Initial α δ R ε f p g j m l n k)
    (ha : 0 < α) (hu : α < 1) (hL : Both g j Ψ t (16*l) (16*k)) (x y : Point) :
    ‖(increment α g Ψ t + increment α j Ψ t) x - (increment α g Ψ t + increment α j Ψ t) y‖
      ≤ 2 * unitSlope α * ε * ‖x-y‖ := by
  have h₁ := component_increment_lip a.first ha hu a.small₁ hL.1 x y
  have h₂ := component_increment_lip a.second ha hu a.small₂ hL.2 x y
  rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
  exact ((norm_add_le _ _).trans (add_le_add h₁ h₂)).trans_eq (by ring)

private theorem growth (a : Initial α δ R ε f p g j m l n k)
    (ha : 0 < α) (hu : α < 1) (w : Window α R ε D T)
    (h : Evolution α δ T p g j v Φ Ψ) (ht : t ∈ Icc 0 T)
    (hL : Both g j Ψ t (16*l) (16*k)) (x : Point) :
    ‖v t x‖ ≤ D * (R + ‖x‖) := by
  have hr := w.radius
  have hzero : (increment α g Ψ t + increment α j Ψ t) 0 = 0 := by simp [increment]
  have he := pair_lip a ha hu hL x 0
  rw [hzero, sub_zero, sub_zero] at he
  have hb := core_growth ha hu hr (carried_measurable h.flow ht a.continuous)
    (fun y => a.bound (L (Ψ t (L.symm y)))) x
  rw [h.split t ht, Pi.add_apply]
  refine (norm_add_le _ _).trans ((add_le_add hb he).trans ?_)
  have hu₀ := mul_nonneg (mul_nonneg zero_le_two (unitSlope_nonneg ha hu)) w.tolerance.le
  have hi := mul_le_mul_of_nonneg_right w.growth (add_nonneg hr.le (norm_nonneg x))
  linarith only [hi,mul_nonneg hu₀ hr.le]

private theorem copies_inner (a : Initial α δ R ε f p g j m l n k)
    (w : Window α R ε D T) (h : Evolution α δ T p g j v Φ Ψ) (ht : t ∈ Icc 0 T)
    (hv : ∀ u ∈ Icc 0 t, ∀ z, ‖v u z‖ ≤ D * (R + ‖z‖))
    (y : E) (hy : carry p Ψ t y ≠ 0) :
    ∃ i, ‖L.symm y - period δ i‖ ≤ R/2 := by
  let b := Ψ t (L.symm y)
  obtain ⟨i,hi⟩ := a.copies (L b) hy
  rw [L.symm_apply_apply] at hi
  have hp (u) (hu : u ∈ Icc 0 t) := h.periodic u (Icc_subset_Icc_right ht.2 hu)
  have hb := shifted_path (path_restrict h.flow ht b) hp i
  have h0 : ‖Φ 0 b - period δ i‖ ≤ R/8 := by rw [h.flow.initial,id_eq]; exact hi
  have he := trajectory_inner w.radius w.positive.le ht.1 (w.restrict ht)
    hv hb (right_mem_Icc.mpr ht.1) h0
  exact ⟨i, by simpa only [b,h.flow.right t ht (L.symm y)] using he⟩

private theorem improve (a : Initial α δ R ε f p g j m l n k)
    (ha : 0 < α) (hu : α < 1) (w : Window α R ε D T)
    (h : Evolution α δ T p g j v Φ Ψ) (ht : t ∈ Icc 0 T)
    (hL : ∀ r ∈ Icc 0 t, Both g j Ψ r (16*l) (16*k)) :
    Both g j Ψ t (4*l) (4*k) := by
  have hi : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hv (r) (hr : r ∈ Icc 0 t) := growth a ha hu w h (hi hr) (hL r hr)
  have hp (r) (hr : r ∈ Icc 0 t) := h.periodic r (hi hr)
  have hl (r) (hr : r ∈ Icc 0 t) (x y : Point) (hx : Distant δ R x) (hy : Distant δ R y) :
      ‖v r x - v r y‖ ≤ D * ‖x-y‖ := by
    have hs (z : E) (hz : carry p Ψ r z ≠ 0) :
        R/2 ≤ ‖x - L.symm z‖ ∧ R/2 ≤ ‖y - L.symm z‖ := by
      obtain ⟨i,hz'⟩ := copies_inner a w h (hi hr)
        (fun s h' => hv s (Icc_subset_Icc_right hr.2 h')) z hz
      have dist' (u : Point) (hu : Distant δ R u) : R/2 ≤ ‖u - L.symm z‖ := by
        have he := norm_sub_norm_le (u - period δ i) (L.symm z - period δ i)
        rw [sub_sub_sub_cancel_right] at he
        linarith only [he,hz',hu i]
      exact ⟨dist' x hx,dist' y hy⟩
    have hb := core_separated ha hu w.radius (carried_measurable h.flow (hi hr) a.continuous)
      (fun z => a.bound (L (Ψ r (L.symm z)))) x y hs
    have he := pair_lip a ha hu (hL r hr) x y
    rw [h.split r (hi hr)]
    let W := increment α g Ψ r + increment α j Ψ r
    change ‖increment α p Ψ r x + W x - (increment α p Ψ r y + W y)‖ ≤ _
    rw [add_sub_add_comm]
    refine ((norm_add_le _ _).trans (add_le_add hb he)).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right w.exterior (norm_nonneg _)
  exact ⟨slope_improved a.first h.flow w.radius w.positive.le ht (w.restrict ht) hv hp hl,
    slope_improved a.second h.flow w.radius w.positive.le ht (w.restrict ht) hv hp hl⟩

private theorem slopes (a : Initial α δ R ε f p g j m l n k)
    (ha : 0 < α) (hu : α < 1) (w : Window α R ε D T)
    (h : Evolution α δ T p g j v Φ Ψ) (t : ℝ) (ht : t ∈ Icc 0 T) :
    Both g j Ψ t (4*l) (4*k) := by
  obtain ⟨M,hM,hLip⟩ := h.lipschitz
  let d := (1:ℝ) / (128 * (M+1))
  have hd : 0 < d := by unfold d; positivity
  have hsmall : M * d ≤ 1/128 := by
    unfold d
    field_simp
    linarith
  have step (s r : ℝ) (hs : s ∈ Icc 0 T) (hr : r ∈ Icc 0 T)
      (hsr : s ≤ r) (hgap : r - s ≤ d)
      (hgood : Both g j Ψ s (4*l) (4*k)) :
      Both g j Ψ r (16*l) (16*k) := by
    have hb := (mul_le_mul_of_nonneg_left hgap hM).trans hsmall
    exact ⟨slope_short h.flow hM hLip hs hr hsr hb a.first.lpos hgood.1,
      slope_short h.flow hM hLip hs hr hsr hb a.second.lpos hgood.2⟩
  have aux (i : ℕ) (r : ℝ) (hr : r ∈ Icc 0 T) (hb : r ≤ (i:ℝ)*d) :
      Both g j Ψ r (4*l) (4*k) := by
    induction i generalizing r with
    | zero =>
      have he : r = 0 := by simpa using le_antisymm (by simpa using hb : r ≤ 0) hr.1
      rw [he]
      exact ⟨slope_initial a.first h.flow, slope_initial a.second h.flow⟩
    | succ i ih =>
      refine improve a ha hu w h hr (fun u hu' => ?_)
      let s := min u ((i:ℝ)*d)
      have hu0 : u ∈ Icc 0 T := Icc_subset_Icc_right hr.2 hu'
      have hs : s ∈ Icc 0 T :=
        ⟨le_min hu'.1 (by positivity), (min_le_left _ _).trans hu0.2⟩
      have hgap : u - s ≤ d := by
        rw [Nat.cast_succ, add_mul, one_mul] at hb
        rw [sub_le_iff_le_add', ← sub_le_iff_le_add]
        exact le_min (sub_le_self _ hd.le) (by linarith only [hu'.2,hb])
      exact step s u hs hu0 (min_le_left _ _) hgap (ih s hs (min_le_right _ _))
  obtain ⟨i,hi⟩ := exists_nat_gt (t / d)
  exact aux i t ht ((div_lt_iff₀ hd).mp hi).le

/-- Uniform drift and transported exterior slopes, independent of the
distance between the periodic copies. -/
theorem bootstrap (ha : 0 < α) (hu : α < 1) (w : Window α R ε D T)
    (a : Initial α δ R ε f p g j m l n k) (h : Evolution α δ T p g j v Φ Ψ) :
    Bounds R D T l k g j v Ψ := by
  have hs (t) (ht : t ∈ Icc 0 T) : Both g j Ψ t (16*l) (16*k) := by
    obtain ⟨h₁,h₂⟩ := slopes a ha hu w h t ht
    exact ⟨fun x y => (h₁ x y).trans (mul_le_mul_of_nonneg_right
      (by linarith only [a.first.lpos]) (norm_nonneg _)),
      fun x y => (h₂ x y).trans (mul_le_mul_of_nonneg_right
        (by linarith only [a.second.lpos]) (norm_nonneg _))⟩
  exact ⟨fun t ht => growth a ha hu w h ht (hs t ht), fun t ht => (hs t ht).1,
    fun t ht => (hs t ht).2⟩

end Gsqg.Plane.Torus

module

public import Gsqg.Plane.Torus.Basic
public import Gsqg.Plane.Exterior.Observation

/-!
# Anchored estimates for the exterior and the other copies
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Real ENNReal ContDiff Topology

namespace Gsqg.Plane.Torus

open Local Exterior

variable {α δ R ε m l n k T D B C η t s : ℝ} {f : Data} {p g j a : E → ℝ}
  {v Φ Ψ : Velocity}

theorem controls (ha : 0 < α) (hη : 0 < η) (r B : ℝ) :
    ∃ R ε D : ℝ, 0 < R ∧ 0 < ε ∧ 24*r ≤ R ∧ Control α R ε D T η B := by
  obtain ⟨R₁,ε,D,_,he,hw⟩ := choose_parameters (T := T) ha (half_pos hη) r B
  have hlim (a : ℝ) : Tendsto (fun r : ℝ => a * r^(-α)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop ha).const_mul a
  obtain ⟨R,hR,h₀,h₁⟩ := ((eventually_ge_atTop R₁).and
    (((hlim 4).eventually_lt_const (mul_pos (loss_pos α) he)).and
      ((hlim (2 * farCoefficient α + 16 * incrementConstant α)).eventually_lt_const
        (half_pos hη)))).exists
  obtain ⟨hr,w⟩ := hw R hR
  have hp := w.radius
  refine ⟨R,ε,D,hp,he,hr,w,?_,h₁.le⟩
  rw [Real.div_rpow (by norm_num) hp.le, ← mul_div_assoc, ← Real.rpow_add (by norm_num),
    sub_add_cancel, Real.rpow_one, div_eq_mul_inv, ← Real.rpow_neg hp.le]
  exact h₀.le

theorem measurable_carry (h : Core.Motion T v Φ Ψ) (ht : t ∈ Icc 0 T)
    (hg : Continuous g) : Measurable (carry g Ψ t) := by
  have hΨ : ContDiff ℝ ∞ (Ψ t) :=
    h.backward.comp_contDiff ((contDiff_const (c := t)).prodMk contDiff_id)
      (fun _ => ⟨ht, trivial⟩)
  exact (hg.comp (L.continuous.comp (hΨ.continuous.comp L.symm.continuous))).measurable

theorem separated (h : Core.Motion T v Φ Ψ) (w : Window α R ε D T)
    (hv : ∀ r ∈ Icc 0 T, ∀ z, ‖v r z‖ ≤ D * (R + ‖z‖))
    (hz : ∀ y, ‖y‖ ≤ 5*R → a y = 0)
    (ht : t ∈ Icc 0 T) {y : E} (hy : carry a Ψ t y ≠ 0) : R ≤ ‖L.symm y‖ := by
  let z := Ψ t (L.symm y)
  have he : 2 * R ≤ ‖Φ 0 z‖ := by
    rw [h.initial,id_eq]
    have ho : 5 * R < ‖L z‖ := lt_of_not_ge fun hn => hy (hz _ hn)
    linarith only [ho,norm_L_upper z,w.radius]
  have hi := trajectory_outer w.radius w.positive.le h.positive.le w.small hv (h.trajectory z) ht he
  simpa only [z,h.right t ht (L.symm y)] using hi

/-- The weight for the distant copies comes from their vacuum radius,
without any bound on the gradients within those copies. -/
structure Piece (α R ε T m l : ℝ) (a : E → ℝ) (Ψ : Velocity) : Prop where
  mpos : 0 < m
  lpos : 0 < l
  small : m^(1-α) * l^α ≤ loss α * ε
  measurable : ∀ t ∈ Icc 0 T, Measurable (carry a Ψ t)
  major : ∀ t ∈ Icc 0 T, ∀ y, ‖carry a Ψ t y‖ ≤ min m (l * ‖y‖)
  apart : ∀ t ∈ Icc 0 T, ∀ {y}, carry a Ψ t y ≠ 0 → R ≤ ‖L.symm y‖

theorem Piece.zero (b : Piece α R ε T m l a Ψ) (hr : 8 < R)
    (ht : t ∈ Icc 0 T) (y : E) (hy : ‖y‖ ≤ 8) : carry a Ψ t y = 0 := by
  by_contra hn
  exact (not_le.mpr hr) ((b.apart t ht hn).trans ((norm_L_symm y).trans hy))

theorem Piece.diff (b : Piece α R ε T m l a Ψ) (ha : 0 < α) (hu : α < 1)
    (hr : 8 < R) (ht : t ∈ Icc 0 T) :
    DifferentiableAt ℝ (increment α a Ψ t) 0 :=
  inc_diff_zero ha hu b.mpos b.lpos (b.measurable t ht) (b.major t ht) (b.zero hr ht)

theorem cts_component (q : Component δ R m l g) : Continuous g := by
  have h : LipschitzWith ⟨l,q.lpos.le⟩ g := lipschitzWith_iff_norm_sub_le.mpr q.lip
  exact h.continuous

theorem component_piece (w : Window α R ε D T) (h : Core.Motion T v Φ Ψ)
    (hv : ∀ r ∈ Icc 0 T, ∀ z, ‖v r z‖ ≤ D * (R + ‖z‖))
    (q : Component δ R m l g) (hq : m^(1-α) * l^α ≤ ε)
    (hg : ∀ t ∈ Icc 0 T, BoundSlope g Ψ t (16*l)) : Piece α R ε T m (16*l) g Ψ := by
  refine ⟨q.mpos, mul_pos (by norm_num) q.lpos, enlarge_slope q.lpos hq,
    fun _ ht => measurable_carry h ht (cts_component q), ?_,
    fun _ ht _ hy => separated h w hv q.plateau ht hy⟩
  intro t ht y
  have hz : carry g Ψ t 0 = 0 := by
    by_contra hn
    have hh := separated h w hv q.plateau ht hn
    rw [map_zero,norm_zero] at hh
    exact (not_le.mpr w.radius) hh
  refine le_min (q.bound _) ?_
  simpa only [hz,sub_zero] using hg t ht y 0

theorem Initial.rest_bound (a : Initial α δ R ε f p g j m l n k) (y : E) :
    ‖(p - (f : E → ℝ)) y‖ ≤ 4 :=
  (norm_sub_le _ _).trans ((add_le_add (a.bound y) (a.core y)).trans (by norm_num))

theorem Initial.pieces (a : Initial α δ R ε f p g j m l n k)
    (w : Control α R ε D T η B) (h : Evolution α δ T p g j v Φ Ψ)
    (b : Bounds R D T l k g j v Ψ) :
    Piece α R ε T 4 (4/R) (p - (f : E → ℝ)) Ψ ∧
    Piece α R ε T m (16*l) g Ψ ∧ Piece α R ε T n (16*k) j Ψ := by
  have hr := w.radius
  have hz (y : E) (hy : ‖y‖ ≤ 5 * R) :
      (p - (f : E → ℝ)) y = 0 := sub_eq_zero.mpr (a.copy y hy)
  refine ⟨⟨by norm_num, by positivity, w.image, fun _ ht =>
    measurable_carry h.flow ht (a.continuous.sub f.continuous), ?_,
    fun _ ht _ hy => separated h.flow w.toWindow b.drift hz ht hy⟩,
    component_piece w.toWindow h.flow b.drift a.first a.small₁ b.first,
    component_piece w.toWindow h.flow b.drift a.second a.small₂ b.second⟩
  intro t ht y
  have hh : ‖carry (p - (f : E → ℝ)) Ψ t y‖ ≤ 4 := a.rest_bound _
  refine le_min hh ?_
  by_cases he : carry (p - (f : E → ℝ)) Ψ t y = 0
  · rw [he,norm_zero]
    positivity
  have hi := (separated h.flow w.toWindow b.drift hz ht he).trans (norm_L_symm y)
  refine hh.trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hr]
  exact mul_le_mul_of_nonneg_left hi (by norm_num)

def SpaceBound (α C : ℝ) : Prop :=
  ∀ {R ε T m l : ℝ} {a : E → ℝ} {Ψ : Velocity},
    8 < R → 0 < ε → Piece α R ε T m l a Ψ → ∀ {t}, t ∈ Icc 0 T →
    ∀ z : Point, ‖z‖ ≤ 2 →
      ContDiffAt ℝ ∞ (increment α a Ψ t) z ∧
      ∀ n : ℕ, 0 < n →
        ‖iteratedFDeriv ℝ n (increment α a Ψ t) z‖ ≤
          C^(n+1) * n.factorial * (loss α * ε)

theorem space_bound (ha : 0 < α) (hu : α < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ SpaceBound α C := by
  obtain ⟨A,hA,hk⟩ := exists_interior_bound ha hu
  refine ⟨2*A, by linarith, ?_⟩
  intro R ε T m l a Ψ hr hε b t ht z hz
  have hp := b.lpos
  have hzero := b.zero hr ht
  have hbound := b.major t ht
  have hmeas := b.measurable t ht
  have hz' : ‖L z‖ ≤ 4 := by linarith only [hz,norm_L_upper z]
  refine ⟨inChart_smooth (interior_smooth ha hu b.mpos hp hmeas hbound hzero hz'),?_⟩
  intro n hn
  have he := hk b.mpos hp hmeas hbound hzero n hn (L z) hz'
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  refine (inChart_iterated _ _ _).trans
    ((mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (2:ℝ)^n)).trans ?_)
  rw [mul_pow]
  have hsmall := b.small
  have hpow : (2:ℝ)^n ≤ 2^(n+1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
  calc
    _ ≤ A^(n+1) * n.factorial * (loss α * ε) * 2^n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall (by positivity)) (by positivity)
    _ ≤ A^(n+1) * n.factorial * (loss α * ε) * 2^(n+1) :=
      mul_le_mul_of_nonneg_left hpow (by have := loss_pos α; positivity)
    _ = _ := by ring

theorem Piece.displacement (b : Piece α R ε T m l a Ψ) (h : Core.Motion T v Φ Ψ)
    (hr : 0 < R) (hD : 0 ≤ D) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (hsmall : D*T ≤ 1/128)
    (hv : ∀ r ∈ Icc 0 T, ∀ z, ‖v r z‖ ≤ D * (R + ‖z‖))
    (y : E) (hy : carry a Ψ s y ≠ 0) :
    ‖between Φ Ψ t s y - y‖ ≤ 8*D*|t-s| * ‖y‖ := by
  let a := Ψ s (L.symm y)
  have he : Φ s a = L.symm y := h.right s hs _
  have hx := b.apart s hs hy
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

def TimeBound (α B : ℝ) : Prop :=
  ∀ {R ε T D m l : ℝ} {v Φ Ψ : Velocity} {a : E → ℝ},
    Window α R ε D T → Core.Motion T v Φ Ψ →
    (∀ r ∈ Icc 0 T, MeasurePreserving (Ψ r)) →
    Piece α R ε T m l a Ψ →
    (∀ r ∈ Icc 0 T, ∀ z, ‖v r z‖ ≤ D * (R + ‖z‖)) →
    ∀ {t s}, t ∈ Icc 0 T → s ∈ Icc 0 T →
        ‖fderiv ℝ (increment α a Ψ t) 0 - fderiv ℝ (increment α a Ψ s) 0‖ ≤
        8 * B * D * loss α * ε * |t-s|

theorem time_bound (ha : 0 < α) (hu : α < 1) :
    ∃ B : ℝ, 1 ≤ B ∧ TimeBound α B := by
  obtain ⟨B,hB,hc⟩ := exists_chart_slope_bound ha hu
  refine ⟨B,hB,?_⟩
  intro R ε T D m l v Φ Ψ a w h hp b hv t s ht hs
  have hd (y : E) : carry a Ψ t (between Φ Ψ t s y) = carry a Ψ s y := by
    simp only [carry, between, Function.comp_apply, L.symm_apply_apply, h.left t ht (Ψ s (L.symm y))]
  have hD := w.positive
  have hδ : 0 ≤ 8*D*|t-s| := by positivity
  have hb : 0 < B := zero_lt_one.trans_le hB
  refine (hc b.mpos b.lpos hδ (relative_step hs ht hD.le w.small)
    (b.measurable s hs) (b.measurable t ht) (b.major s hs) (b.major t ht)
    (b.zero w.large hs) (b.zero w.large ht)
    (between_preserving h (hp s hs) ht) hd
    (b.displacement h w.radius hD.le hs ht w.small hv)).trans ?_
  exact (mul_le_mul_of_nonneg_left b.small
    (mul_nonneg hb.le hδ)).trans_eq (by ring)

end Gsqg.Plane.Torus

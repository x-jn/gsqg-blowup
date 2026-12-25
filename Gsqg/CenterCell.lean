module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Comparison in a central period cell

Coordinates in this module are pairs of real numbers. We distinguish the original
planar strip from its periodic lift. Lemma 6.21 (`ou:C3`) uses only the central cell.
The frame estimates below use the precise rectangles of `ou:Bstar`.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Gsqg.CenterCell

/-- The comparison rectangle at the time for which the aspect factor equals `B`. -/
def box (B r : ℝ) : Set (ℝ × ℝ) := {z | |z.1| ≤ r * B ∧ |z.2| ≤ r}

/-- The scaled point at which the torus returns to its origin. -/
def replica (w : ℝ) : ℝ × ℝ := (0, 2 * Real.pi / w)

/-- The estimate fails at the vertical replica if Y is unrestricted. Only vertical
periodicity, the plateau at the origin, and the exterior value of `W` are used. -/
theorem replica_error {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1)
    (q W : ℝ × ℝ → ℝ) (hper : Function.Periodic (fun y => q (0,y)) (2 * Real.pi))
    (hq : q (0,0) = 1) (hW : ∀ z : ℝ × ℝ, 5/4 ≤ |z.2| → W z = 0) :
    |q (w • replica w) - W (replica w)| = 1 := by
  have hscale : w • replica w = ((0:ℝ), 2 * Real.pi) := by
    ext <;> simp [replica, mul_div_cancel₀ _ hw.ne']
  have hq' : q (0, 2 * Real.pi) = 1 := by simpa [hq] using hper 0
  have hge : 5 / 4 ≤ |(replica w).2| := by
    apply le_trans _ (le_abs_self _)
    change 5 / 4 ≤ 2 * Real.pi / w
    rw [le_div_iff₀ hw]
    linarith [Real.two_le_pi]
  rw [hscale, hq', hW _ hge, sub_zero, abs_one]

/-- Thus no positive `M` gives the claimed exponential error on the entire band. -/
theorem no_vertical_band_estimate {w R M : ℝ} (hw : 0 < w) (hw' : w ≤ 1)
    (hR : 0 ≤ R) (hM : 0 < M) (q W : ℝ × ℝ → ℝ)
    (hper : Function.Periodic (fun y => q (0,y)) (2 * Real.pi))
    (hq : q (0,0) = 1) (hW : ∀ z : ℝ × ℝ, 5/4 ≤ |z.2| → W z = 0) :
    ¬ ∀ z : ℝ × ℝ, |z.1| ≤ R/2 → |q (w • z) - W z| ≤ Real.exp (-2 * M) := by
  intro h
  have bad := h (replica w) (by simpa [replica] using div_nonneg hR (by norm_num : (0:ℝ) ≤ 2))
  rw [replica_error hw hw' q W hper hq hW] at bad
  exact (Real.exp_lt_one_iff.mpr (by linarith : -2 * M < 0)).not_ge bad

theorem box_mono {B r s : ℝ} (hB : 0 ≤ B) (hrs : r ≤ s) : box B r ⊆ box B s :=
  fun _ hz => ⟨hz.1.trans (mul_le_mul_of_nonneg_right hrs hB), hz.2.trans hrs⟩

/-- `ou:nbhd`. Enlargement by a square of radius `d` costs at most `d`
in the normalized radius, even for a large aspect factor. -/
theorem neighbor_mem {B r s d : ℝ} {z z' : ℝ × ℝ} (hB : 1 ≤ B)
    (hz : z ∈ box B r) (hd : ‖z' - z‖ ≤ d) (hrs : r + d ≤ s) : z' ∈ box B s := by
  have hd' := (norm_nonneg _).trans hd
  have h1 : |z'.1 - z.1| ≤ d := (norm_fst_le _).trans hd
  have h2 : |z'.2 - z.2| ≤ d := (norm_snd_le _).trans hd
  constructor
  · calc
      |z'.1| ≤ |z'.1 - z.1| + |z.1| := (sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ _))
      _ ≤ d + r * B := add_le_add h1 hz.1
      _ ≤ s * B := by nlinarith [mul_le_mul_of_nonneg_right hrs (by linarith : 0 ≤ B)]
  · calc
      |z'.2| ≤ |z'.2 - z.2| + |z.2| := (sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ _))
      _ ≤ d + r := add_le_add h2 hz.2
      _ ≤ s := by linarith

/-- Size of all relevant lifted coordinates in `ou:C3`. -/
theorem box_sup_bound {B D Q : ℝ} (hB : 1 ≤ B) (hQ : B ≤ Q ^ 4)
    {z : ℝ × ℝ} (hz : z ∈ box B (2 * D)) : ‖z‖ ≤ 2 * D * Q ^ 4 := by
  have hD := (abs_nonneg _).trans hz.2
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff]
  exact ⟨hz.1.trans (mul_le_mul_of_nonneg_left hQ hD),
    hz.2.trans (le_mul_of_one_le_right hD (hB.trans hQ))⟩

/-- Initial comparison on the central rectangle in `ou:C3`. `q` is the periodic lift, `q₀`
is the compactly supported planar datum in (S3). Only equality inside the open
central cell is required. -/
theorem initial_error {B D Q R w M : ℝ} (hB : 1 ≤ B) (hQ : B ≤ Q ^ 4)
    (hR : 2 * D * Q ^ 4 ≤ R / 2) (hw : 0 < w) (hcell : w * R < Real.pi)
    (q q₀ W : ℝ × ℝ → ℝ)
    (heq : ∀ x : ℝ × ℝ, ‖x‖ < Real.pi → q x = q₀ x)
    (hS3 : ∀ x : ℝ × ℝ, |x.1| ≤ R / 2 * w →
      |q₀ x - W (w⁻¹ • x)| ≤ Real.exp (-2 * M))
    {z : ℝ × ℝ} (hz : z ∈ box B (2 * D)) :
    |q (w • z) - W z| ≤ Real.exp (-2 * M) := by
  have hzR := (box_sup_bound hB hQ hz).trans hR
  have hR' : ‖z‖ ≤ R := by linarith [norm_nonneg z]
  have hx : ‖w • z‖ < Real.pi := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hw]
    exact (mul_le_mul_of_nonneg_left hR' hw.le).trans_lt hcell
  have hx' : |(w • z).1| ≤ R / 2 * w := by
    change |w * z.1| ≤ _
    rw [abs_mul, abs_of_pos hw, mul_comm]
    exact mul_le_mul_of_nonneg_right ((norm_fst_le z).trans hzR) hw.le
  rw [heq _ hx]
  simpa only [inv_smul_smul₀ hw.ne'] using hS3 (w • z) hx'

/-- Exact scaled area for determinant-one frames `O` in `ou:strip`. -/
theorem area_box {B r : ℝ} (hB : 0 ≤ B) (hr : 0 ≤ r) (δ : ℝ)
    (O : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (hO : LinearMap.det O = 1) :
    volume ((δ • O) '' box B r) = ENNReal.ofReal (4 * δ ^ 2 * r ^ 2 * B) := by
  have hset : box B r = Icc (-(r * B)) (r * B) ×ˢ Icc (-r) r := by
    ext x
    simp only [box, mem_ofPred_eq, mem_prod, mem_Icc, abs_le]
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  rw [Measure.addHaar_image_linearMap, LinearMap.det_smul, hO,
    Module.finrank_prod, Module.finrank_self, hset, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  norm_num [abs_of_nonneg (sq_nonneg δ)]
  rw [← ENNReal.ofReal_mul (by nlinarith : 0 ≤ r * B + r * B),
    ← ENNReal.ofReal_mul (sq_nonneg δ)]
  congr 1
  ring


/-- The physical area bound on the full rectangle in §6:814.
In application `w = exp (-sqrt l)` and `δ = w/g`, with `g ≥ 1/2`. -/
theorem physical_area {B D Q w δ : ℝ} (hB : 1 ≤ B) (hQ : B ≤ Q ^ 4)
    (hD : 0 ≤ D) (hδ : 0 ≤ δ) (hδ' : δ ≤ 2 * w)
    (O : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (hO : LinearMap.det O = 1) :
    volume ((δ • O) '' box B (2 * D)) ≤ ENNReal.ofReal (64 * w ^ 2 * D ^ 2 * Q ^ 4) := by
  have hB' : 0 ≤ B := by linarith
  rw [area_box hB' (by positivity) _ _ hO]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ 4 * (2 * w) ^ 2 * (2 * D) ^ 2 * Q ^ 4 := by gcongr
    _ = _ := by ring

/-- A continuous quantity cannot leave the large rectangle going backwards
if every suffix contained in the large rectangle has a better bound at its start. -/
private theorem suffix_bound {t small large : ℝ} {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc 0 t)) (ht : f t < large) (hlt : small < large)
    (hi : ∀ a ∈ Icc 0 t, (∀ u ∈ Icc a t, f u ≤ large) → f a ≤ small) :
    ∀ a ∈ Icc 0 t, f a ≤ small := by
  have hall : ∀ u ∈ Icc 0 t, f u ≤ large := by
    intro u hu
    by_contra! hbad
    let S := Icc 0 t ∩ f ⁻¹' ({large} : Set ℝ)
    have hS : IsCompact S := isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
    have cross : ∀ v ∈ Icc 0 t, large < f v → ∃ r ∈ S, v ≤ r := by
      intro v hv hfv
      have sub : Icc v t ⊆ Icc 0 t := Icc_subset_Icc_left hv.1
      obtain ⟨r, hr, he⟩ := intermediate_value_Icc' hv.2 (hc.mono sub)
        (show large ∈ Icc (f t) (f v) from ⟨ht.le, hfv.le⟩)
      exact ⟨r, ⟨sub hr, he⟩, hr.1⟩
    obtain ⟨r, hr, _⟩ := cross u hu hbad
    obtain ⟨a, ha, hlast⟩ := hS.exists_isGreatest ⟨r, hr⟩
    have hfa : f a = large := ha.2
    have hgood : ∀ v ∈ Icc a t, f v ≤ large := by
      intro v hv
      by_contra! hfv
      obtain ⟨r', hr', hvr⟩ := cross v ⟨ha.1.1.trans hv.1, hv.2⟩ hfv
      have hva := le_antisymm (hvr.trans (hlast hr')) hv.1
      exact hfv.ne (hva ▸ hfa).symm
    exact (hi a ha.1 hgood).not_gt (hfa ▸ hlt)
  exact fun a ha => hi a ha fun v hv => hall v ⟨ha.1.trans hv.1, hv.2⟩

/-- The horizontal coordinate can only increase in magnitude above the
barrier. Use a maximum of the square, allowing the maximum at the left endpoint. -/
private theorem backward_barrier {a t ξ : ℝ} {m m' : ℝ → ℝ} (hat : a ≤ t)
    (hξ : 0 ≤ ξ) (hend : |m t| ≤ ξ)
    (hm : ∀ u ∈ Icc a t, HasDerivWithinAt m (m' u) (Icc a t) u)
    (hpos : ∀ u ∈ Icc a t, ξ < |m u| → 0 < m u * m' u) : |m a| ≤ ξ := by
  by_contra! hbad
  let f := fun u => m u * m u
  have hd : ∀ u ∈ Icc a t,
      HasDerivWithinAt f (m' u * m u + m u * m' u) (Icc a t) u :=
    fun u hu => (hm u hu).mul (hm u hu)
  obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hat)
    (show ContinuousOn f (Icc a t) from fun u hu => (hd u hu).continuousWithinAt)
  have hc' : ξ < |m c| := by
    have hle : m a * m a ≤ m c * m c := hmax (left_mem_Icc.2 hat)
    by_contra! he
    nlinarith [sq_abs (m a), sq_abs (m c), abs_nonneg (m c)]
  have hct : c < t := lt_of_le_of_ne hc.2 (by rintro rfl; exact hc'.not_ge hend)
  have hcone : t - c ∈ posTangentConeAt (Icc a t) c :=
    sub_mem_posTangentConeAt_of_segment_subset
      (by rw [segment_eq_Icc hc.2]; exact Icc_subset_Icc_left hc.1)
  have hnonpos : (t - c) * (m' c * m c + m c * m' c) ≤ 0 := by
    simpa only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
      smul_eq_mul] using! hmax.isLocalMaxOn.hasFDerivWithinAt_nonpos (hd c hc) hcone
  exact hnonpos.not_gt (mul_pos (sub_pos.mpr hct) (by linarith [hpos c hc hc']))


private theorem outward {m y b v B c ξ : ℝ} (hB : 0 < B) (hξ : 0 ≤ ξ)
    (hy : |y| ≤ 2 * ξ) (hv : |v| ≤ ξ) (hc : 2 * |b| + 1 ≤ c)
    (hm : ξ < |m|) : 0 < m * ((b * y + v + c * m) / B) := by
  have hcp : 0 < c := by linarith [abs_nonneg b]
  have he : |b * y + v| < c * |m| := by
    calc
      _ ≤ |b| * |y| + |v| := by rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ |b| * (2 * ξ) + ξ := by gcongr
      _ ≤ c * ξ := by nlinarith
      _ < c * |m| := by gcongr
  rw [← mul_div_assoc]
  apply div_pos _ hB
  rcases le_total 0 m with hp | hn
  · rw [abs_of_nonneg hp] at he hm
    exact mul_pos (hξ.trans_lt hm) (by linarith [(abs_lt.mp he).1])
  · rw [abs_of_nonpos hn] at he hm
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith [(abs_lt.mp he).2])

private theorem vertical_control {a t T κ : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (ht : t ≤ T) (hT : 0 < T) (hκ : 0 ≤ κ) {Y v : ℝ → ℝ}
    (hY : ∀ u ∈ Icc a t, HasDerivWithinAt Y (v u) (Icc a t) u)
    (hv : ∀ u ∈ Icc a t, T * |v u| ≤ κ) : |Y a - Y t| ≤ κ := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (C := κ / T) hY
    (fun u hu => by
      rw [Real.norm_eq_abs, le_div_iff₀ hT, mul_comm]
      exact hv u (Ico_subset_Icc_self hu)) t (right_mem_Icc.2 hat)
  rw [Real.norm_eq_abs, abs_sub_comm] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (by linarith : t - a ≤ T)
    (div_nonneg hκ hT.le)).trans_eq (div_mul_cancel₀ κ hT.ne'))

/-- Backward inclusion and vertical displacement in `ou:traj`, with the
numerical margins used by `ou:C3`. `V₁, V₂` here are the two components of
the residual velocity evaluated along the trajectory. Only their values
inside the larger rectangle are controlled. The bound on `b` uses the
slightly stronger margin `2|b| + 1 ≤ Q³`, available since `Hₚ ≤ Q^(16/9)`.
The hypotheses include the actual frame and aspect-factor ODEs. -/
theorem trajectory {t T ξ κ Q : ℝ} (ht : t ≤ T) (hT : 1 ≤ T)
    (hκ : 0 ≤ κ) (hκξ : κ < ξ)
    (X Y B χ b V₁ V₂ : ℝ → ℝ)
    (hB : ∀ u ∈ Icc 0 t, 1 ≤ B u)
    (hb : ∀ u ∈ Icc 0 t, 2 * |b u| + 1 ≤ Q ^ 3)
    (dB : ∀ u ∈ Icc 0 t, HasDerivWithinAt B (2 * χ u * B u - Q ^ 3) (Icc 0 t) u)
    (dX : ∀ u ∈ Icc 0 t,
      HasDerivWithinAt X (2 * χ u * X u + b u * Y u + V₁ u) (Icc 0 t) u)
    (dY : ∀ u ∈ Icc 0 t, HasDerivWithinAt Y (V₂ u) (Icc 0 t) u)
    (hV : ∀ u ∈ Icc 0 t, (X u, Y u) ∈ box (B u) (2 * ξ) →
      T * |V₁ u| ≤ κ ∧ T * |V₂ u| ≤ κ)
    (hend : (X t, Y t) ∈ box (B t) ξ) :
    ∀ a ∈ Icc 0 t, (X a, Y a) ∈ box (B a) (ξ + κ) ∧ |Y a - Y t| ≤ κ := by
  intro a ha
  have ht0 := ha.1.trans ha.2
  have hξ : 0 < ξ := hκ.trans_lt hκξ
  have hB' : ∀ u ∈ Icc 0 t, 0 < B u := fun u hu => lt_of_lt_of_le zero_lt_one (hB u hu)
  let m := fun u => X u / B u
  let m' := fun u => (b u * Y u + V₁ u + Q ^ 3 * m u) / B u
  have dm : ∀ u ∈ Icc 0 t, HasDerivWithinAt m (m' u) (Icc 0 t) u := by
    intro u hu
    have hn := (hB' u hu).ne'
    convert (dX u hu).fun_div (dB u hu) hn using 1
    dsimp [m', m]
    field_simp
    ring
  let f := fun u => max |m u| |Y u|
  have hbox : ∀ u ∈ Icc 0 t, ∀ r, (X u, Y u) ∈ box (B u) r ↔ f u ≤ r := by
    intro u hu r
    change (|X u| ≤ r * B u ∧ |Y u| ≤ r) ↔ max |X u / B u| |Y u| ≤ r
    rw [max_le_iff, abs_div, abs_of_pos (hB' u hu), div_le_iff₀ (hB' u hu)]
  have hft : f t ≤ ξ := (hbox t (right_mem_Icc.2 ht0) ξ).mp hend
  have hfc : ContinuousOn f (Icc 0 t) :=
    fun u hu => (dm u hu).continuousWithinAt.abs.sup (dY u hu).continuousWithinAt.abs
  have vertical : ∀ v ∈ Icc 0 t, (∀ u ∈ Icc v t, f u ≤ 2 * ξ) → |Y v - Y t| ≤ κ := by
    intro v hv hs
    have sub : Icc v t ⊆ Icc 0 t := Icc_subset_Icc_left hv.1
    refine vertical_control hv.1 hv.2 ht (by linarith) hκ
      (fun u hu => (dY u (sub hu)).mono sub) ?_
    exact fun u hu => (hV u (sub hu) ((hbox u (sub hu) _).mpr (hs u hu))).2
  have hsmall : ∀ v ∈ Icc 0 t, f v ≤ ξ + κ := by
    refine suffix_bound hfc (by linarith : f t < 2 * ξ) (by linarith) ?_
    intro v hv hs
    have sub : Icc v t ⊆ Icc 0 t := Icc_subset_Icc_left hv.1
    have hzt : |m t| ≤ ξ ∧ |Y t| ≤ ξ := max_le_iff.mp hft
    have hm : |m v| ≤ ξ := by
      refine backward_barrier hv.2 hξ.le hzt.1 (fun u hu => (dm u (sub hu)).mono sub) ?_
      intro u hu hmu
      have hvel := (hV u (sub hu) ((hbox u (sub hu) _).mpr (hs u hu))).1
      have hv₁ : |V₁ u| ≤ ξ := ((le_mul_of_one_le_left (abs_nonneg _) hT).trans hvel).trans hκξ.le
      exact outward (hB' u (sub hu)) hξ.le (max_le_iff.mp (hs u hu)).2 hv₁
        (hb u (sub hu)) hmu
    exact max_le_iff.mpr ⟨by linarith,
      by linarith [abs_sub_abs_le_abs_sub (Y v) (Y t), vertical v hv hs, hzt.2]⟩
  refine ⟨(hbox a ha _).mpr (hsmall a ha), vertical a ha ?_⟩
  exact fun u hu => (hsmall u ⟨ha.1.trans hu.1, hu.2⟩).trans (by linarith)


/-- The radii in `ou:C3`, indexed from the outside in. -/
def radius (D : ℝ) (n i : ℕ) := 2 * D - i * (D / n)

theorem radius_bounds {D : ℝ} {n i : ℕ} (hD : 0 < D) (hn : 0 < n) (hi : i ≤ n) :
    D ≤ radius D n i ∧ radius D n i ≤ 2 * D := by
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have hmul := mul_le_mul_of_nonneg_right (show (i:ℝ) ≤ n by exact_mod_cast hi)
    (show 0 ≤ D / n by positivity)
  rw [mul_div_cancel₀ _ hnr.ne'] at hmul
  unfold radius
  constructor
  · linarith
  · exact sub_le_self _ (by positivity)

/-- The original choice of `κ` and `d` leaves enough room between consecutive
layers. Here `M = Q^C_M` and `n = ⌈M⌉₊`. No asymptotic notation is needed. -/
theorem spacing {Q D M α : ℝ} (hQ : 3 ≤ Q) (hD : 0 < D) (hM : 1 ≤ M)
    (hα : 0 ≤ α) (hscale : M * Q ^ 10 ≤ D ^ α) :
    Q ^ 8 * (2 * D) ^ (1 - α) + D / (100 * M) ≤ D / ⌈M⌉₊ := by
  have hM' : 0 < M := by linarith
  have hQ' : 0 < Q := by linarith
  have hden : (0:ℝ) < ⌈M⌉₊ := hM'.trans_le (Nat.le_ceil M)
  have hup : (⌈M⌉₊:ℝ) ≤ 2 * M := by linarith [Nat.ceil_lt_add_one hM'.le]
  have hlow : 8 * M * Q ^ 8 ≤ (2 * D) ^ α := by
    calc
      _ ≤ Q ^ 2 * M * Q ^ 8 := by
        have : (8:ℝ) ≤ Q ^ 2 := by nlinarith
        gcongr
      _ = M * Q ^ 10 := by ring
      _ ≤ D ^ α := hscale
      _ ≤ (2 * D) ^ α := Real.rpow_le_rpow hD.le (by linarith) hα
  have hk : Q ^ 8 * (2 * D) ^ (1 - α) ≤ D / (4 * M) := by
    rw [Real.rpow_sub (by positivity : 0 < 2 * D), Real.rpow_one, ← mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ = D * (8 * M * Q ^ 8) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow hD.le
  have hd : D / (100 * M) ≤ D / (4 * M) :=
    div_le_div_of_nonneg_left hD.le (by positivity) (by linarith)
  calc
    _ ≤ D / (4 * M) + D / (4 * M) := add_le_add hk hd
    _ = D / (2 * M) := by ring
    _ ≤ _ := div_le_div_of_nonneg_left hD.le hden hup

/-- The reverse trajectory gains `κ` in radius. Its kernel neighborhood
fits in the preceding layer and hence in the initial comparison rectangle. -/
theorem previous_layer {D B κ d : ℝ} {n i : ℕ} {z z' : ℝ × ℝ}
    (hB : 1 ≤ B) (hD : 0 < D) (hi : i < n) (hs : κ + d ≤ D / n)
    (hz : z ∈ box B (radius D n (i + 1) + κ)) (hd : ‖z' - z‖ ≤ d) :
    z' ∈ box B (radius D n i) ∧ z' ∈ box B (2 * D) := by
  have hprev : z' ∈ box B (radius D n i) := by
    refine neighbor_mem hB hz hd ?_
    unfold radius
    push_cast
    linarith
  exact ⟨hprev, box_mono (by linarith) (radius_bounds hD (by omega) hi.le).2 hprev⟩

/-- The margin in `trajectory` follows from (M1), the frame estimate on the
shear, and the actual power in `ou:H`, with `1 + 4 C_H ≤ Q`. -/
theorem shear_margin {Q C Hₚ b : ℝ} (hQ : 1 ≤ Q) (hC : 0 ≤ C)
    (hlarge : 1 + 4 * C ≤ Q) (hH : Hₚ ≤ Q ^ (16 / 9 : ℝ)) (hb : |b| ≤ 2 * C * Hₚ) :
    2 * |b| + 1 ≤ Q ^ 3 := by
  have hp : Hₚ ≤ Q ^ 2 := by
    rw [← Real.rpow_two]
    exact hH.trans (Real.rpow_le_rpow_of_exponent_le hQ (by norm_num))
  have hmul := mul_le_mul_of_nonneg_left hp hC
  nlinarith [mul_le_mul_of_nonneg_right hlarge (sq_nonneg Q)]

/-- Converting the two weighted mass estimates in `ou:C3` to the coordinate
measure needed by the interpolation estimate in `ou:end`, Step 1. -/
theorem unscaled_mass {δ C l M e : ℝ}
    (hδ : Real.exp (-2 * C * l) ≤ δ) (he : δ ^ 2 * e ≤ Real.exp (-M)) :
    e ≤ Real.exp (4 * C * l - M) := by
  have hδ' : 0 < δ := (Real.exp_pos _).trans_le hδ
  apply le_of_mul_le_mul_left _ (pow_pos hδ' 2)
  calc
    _ ≤ Real.exp (-M) := he
    _ = Real.exp (-2 * C * l) ^ 2 * Real.exp (4 * C * l - M) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := by gcongr

/-- Power-law estimate in `ou:Gsmall`, with the prefactor `P` absorbing both
convolution constants and the rate `ν ≤ 2H`. -/
theorem velocity_error {δ C l M e α P : ℝ}
    (hδ : Real.exp (-2 * C * l) ≤ δ) (he : δ ^ 2 * e ≤ Real.exp (-M))
    (he0 : 0 ≤ e) (hα : α ≤ 1)
    (hP : P ≤ Real.exp ((1 - α) * M / 12)) (hl : 24 * C * l ≤ M) :
    P * e ^ ((1 - α) / 2) ≤ Real.exp (-(1 - α) / 3 * M) := by
  calc
    _ ≤ Real.exp ((1 - α) * M / 12) * (Real.exp (4 * C * l - M)) ^ ((1 - α) / 2) :=
      mul_le_mul hP (Real.rpow_le_rpow he0 (unscaled_mass hδ he) (by linarith))
        (by positivity) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_mul, ← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_right hl (by linarith : 0 ≤ 1 - α)]

/-- The derivative contribution in `ou:end`, Step 3. Here the larger
prefactor absorbs `γ^(-2-α)`. -/
theorem derivative_error {δ C l M e P : ℝ}
    (hδ : Real.exp (-2 * C * l) ≤ δ) (he : δ ^ 2 * e ≤ Real.exp (-M))
    (he0 : 0 ≤ e) (hP : P ≤ Real.exp (M / 3)) (hl : 24 * C * l ≤ M) :
    P * e ≤ Real.exp (-M / 2) := by
  calc
    _ ≤ Real.exp (M / 3) * Real.exp (4 * C * l - M) :=
      mul_le_mul hP (unscaled_mass hδ he) he0 (Real.exp_pos _).le
    _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith


/-- Absorb a fixed multiple of `H` into the exponential in `velocity_error`.
The sufficient threshold depends on α and on the fixed constant `c`, as
allowed in the scale selection. The same argument with α set to zero
also pays the prefactor in `derivative_error`. -/
theorem absorb_prefactor {Q c H M α : ℝ} (hQ : 1 ≤ Q) (hc : c ≤ Q)
    (hH : 0 ≤ H) (hHQ : H ≤ Q ^ (25 / 9 : ℝ)) (hM : Q ^ 6 ≤ M)
    (hα : α ≤ 1) (hlarge : 12 ≤ (1 - α) * Q ^ 2) :
    c * H ≤ Real.exp ((1 - α) * M / 12) := by
  have hQ' := zero_lt_one.trans_le hQ
  have hH' : H ≤ Q ^ 3 := by
    have h := hHQ.trans (Real.rpow_le_rpow_of_exponent_le hQ
      (show (25/9:ℝ) ≤ (↑(3:ℕ) : ℝ) by norm_num))
    rwa [Real.rpow_natCast] at h
  calc
    _ ≤ Q * Q ^ 3 := mul_le_mul hc hH' hH hQ'.le
    _ ≤ (1 - α) * M / 12 := by
      have h₁ := mul_le_mul_of_nonneg_right hlarge (by positivity : 0 ≤ Q ^ 4)
      have h₂ := mul_le_mul_of_nonneg_left hM (by linarith : 0 ≤ 1 - α)
      linarith
    _ ≤ _ := by linarith [Real.add_one_le_exp ((1 - α) * M / 12)]

/-- A compactly supported convolution at a point of the inner rectangle
is unchanged if the data are restricted to the outer rectangle. -/
theorem truncate_kernel {B r s d : ℝ} {z : ℝ × ℝ} (hB : 1 ≤ B)
    (hz : z ∈ box B r) (hrs : r + d ≤ s)
    {E : Type*} [Zero E] [SMulZeroClass ℝ E] (k : ℝ × ℝ → E)
    (hk : ∀ x, d < ‖x‖ → k x = 0) (f : ℝ × ℝ → ℝ) (y : ℝ × ℝ) :
    f y • k (z - y) = (box B s).indicator f y • k (z - y) := by
  by_cases h : ‖z - y‖ ≤ d
  · rw [Set.indicator_of_mem (neighbor_mem hB hz (by rwa [norm_sub_rev]) hrs)]
  · simp [hk _ (lt_of_not_ge h)]

public theorem det_frame {δ : ℝ} {O : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)}
    (hO : LinearMap.det O = 1) : LinearMap.det (δ • O) = δ ^ 2 := by
  rw [LinearMap.det_smul, hO, Module.finrank_prod, Module.finrank_self]
  norm_num

/-- Map from strip to physical coordinates at one fixed time. -/
def frame {δ : ℝ} {O : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)}
    (hδ : 0 < δ) (hO : LinearMap.det O = 1) : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
  ((δ • O).equivOfDetNeZero (by rw [det_frame hO]; positivity)).toContinuousLinearEquiv
    |>.toHomeomorph.toMeasurableEquiv

/-- Formula `dz = δ² dζ` for the frame used in `ou:C3`. -/
theorem frame_measure {δ : ℝ} {O : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)}
    (hδ : 0 < δ) (hO : LinearMap.det O = 1) :
    MeasurePreserving (frame hδ hO) (ENNReal.ofReal (δ ^ 2) • volume) volume := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  refine ⟨(frame hδ hO).measurable, ?_⟩
  rw [(frame hδ hO).map_apply_eq_iff_map_symm_apply_eq]
  ext s hs
  rw [Measure.map_apply (frame hδ hO).symm.measurable hs,
    ← (frame hδ hO).image_eq_preimage_symm, smul_apply]
  change ENNReal.ofReal (δ ^ 2) * volume s = volume ((δ • O) '' s)
  rw [Measure.addHaar_image_linearMap, det_frame hO, abs_of_nonneg (sq_nonneg δ)]

/-- Transport of the weighted integral from time `t` back to `u` along the
physical area-preserving flow `Φ`. The only geometric input besides the
frame equations is inclusion of the inverse image in the larger rectangle.
The integrand is arbitrary and nonnegative, so no integrability assumption
is needed here. -/
theorem transport_bound {δt δu : ℝ} {Ot Ou : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)}
    (ht : 0 < δt) (hOt : LinearMap.det Ot = 1)
    (hu : 0 < δu) (hOu : LinearMap.det Ou = 1)
    (Φ : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ)) (hΦ : MeasurePreserving Φ volume volume)
    (s S : Set (ℝ × ℝ))
    (hincl : MapsTo (fun z => (frame hu hOu).symm (Φ (frame ht hOt z))) s S)
    (f : ℝ × ℝ → ENNReal) :
    ENNReal.ofReal (δt ^ 2) * (∫⁻ z in s, f ((frame hu hOu).symm (Φ (frame ht hOt z)))) ≤
    ENNReal.ofReal (δu ^ 2) * (∫⁻ z in S, f z) := by
  let ψ := ((frame ht hOt).trans Φ).trans (frame hu hOu).symm
  have hψ : MeasurePreserving ψ (ENNReal.ofReal (δt ^ 2) • volume)
      (ENNReal.ofReal (δu ^ 2) • volume) :=
    ((frame_measure ht hOt).trans hΦ).trans ((frame_measure hu hOu).symm _)
  have h := hψ.setLIntegral_comp_emb ψ.measurableEmbedding f s
  have hsub : ψ '' s ⊆ S := hincl.image_subset
  have h' := h.trans_le (lintegral_mono_set hsub)
  rw [setLIntegral_smul_measure, setLIntegral_smul_measure] at h'
  exact h'


/-- The central comparison never needs the full length of the strip. -/
theorem radius_fits {D Q : ℝ} (hD : 0 ≤ D) (hQ : 2 ≤ Q) :
    2 * D * Q ^ 4 ≤ D * Q ^ 1000 / 2 := by
  have hQ' : 1 ≤ Q := by linarith
  have hpow : 4 * Q ^ 4 ≤ Q ^ 1000 := by
    calc
      _ ≤ Q ^ 2 * Q ^ 4 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = Q ^ 6 := by ring
      _ ≤ _ := pow_le_pow_right₀ hQ' (by norm_num)
  linarith [mul_le_mul_of_nonneg_left hpow hD]

/-- The area factor including the full time interval, §6:812–814. The
hypothesis on `Q^6` is the comparison of scales with subpower `1/2`. -/
theorem area_budget {Q T α l : ℝ} (hQ : 128 ≤ Q) (hT : T ≤ Q)
    (hα : α ≤ 1) (hsmall : Q ^ 6 ≤ Real.exp (Real.sqrt l)) :
    (1 + T) * (64 * Real.exp (-Real.sqrt l) ^ 2 *
      Real.exp (α / 100 * Real.sqrt l) ^ 2 * Q ^ 4) ≤ 1 := by
  have hQ' : 0 < Q := by linarith
  have hl := Real.sqrt_nonneg l
  have hrate : Real.exp (-Real.sqrt l) ^ 2 *
      Real.exp (α / 100 * Real.sqrt l) ^ 2 ≤ Real.exp (-Real.sqrt l) := by
    rw [sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    nlinarith
  have hfac : (1 + T) * 64 * Q ^ 4 ≤ Q ^ 6 := by
    calc
      _ ≤ Q ^ 2 * Q ^ 4 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = _ := by ring
  calc
    _ = ((1 + T) * 64 * Q ^ 4) *
        (Real.exp (-Real.sqrt l) ^ 2 * Real.exp (α / 100 * Real.sqrt l) ^ 2) := by ring
    _ ≤ Real.exp (Real.sqrt l) * Real.exp (-Real.sqrt l) :=
      mul_le_mul (hfac.trans hsmall) hrate (by positivity) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- Joint form of the initial estimate and inclusion for the whole
kernel neighborhood of a backward trajectory at time zero. The trajectory
premise is the output of `trajectory`, with the radius of layer `i+1`. -/
theorem initial_layer {Q D M α B w R : ℝ} {i : ℕ} (hQ : 3 ≤ Q)
    (hD : 0 < D) (hM : 1 ≤ M) (hα : 0 ≤ α) (hscale : M * Q ^ 10 ≤ D ^ α)
    (hi : i < ⌈M⌉₊) (hB : 1 ≤ B) (hB' : B ≤ Q ^ 4)
    (hR : R = D * Q ^ 1000) (hw : 0 < w) (hcell : w * R < Real.pi)
    (q q₀ W : ℝ × ℝ → ℝ)
    (heq : ∀ x : ℝ × ℝ, ‖x‖ < Real.pi → q x = q₀ x)
    (hS3 : ∀ x : ℝ × ℝ, |x.1| ≤ R / 2 * w →
      |q₀ x - W (w⁻¹ • x)| ≤ Real.exp (-2 * M))
    {z : ℝ × ℝ} (hz : z ∈ box B
      (radius D ⌈M⌉₊ (i + 1) + Q ^ 8 * (2 * D) ^ (1 - α))) :
    |q (w • z) - W z| ≤ Real.exp (-2 * M) ∧
    ∀ z' : ℝ × ℝ, ‖z' - z‖ ≤ D / (100 * M) → z' ∈ box B (radius D ⌈M⌉₊ i) := by
  have hs := spacing hQ hD hM hα hscale
  have hself : ‖z - z‖ ≤ D / (100 * M) := by
    have hMp : 0 < M := zero_lt_one.trans_le hM
    rw [sub_self, norm_zero]
    positivity
  have hfits : 2 * D * Q ^ 4 ≤ R / 2 := by
    rw [hR]
    exact radius_fits hD.le ((show (2:ℝ) ≤ 3 by norm_num).trans hQ)
  exact ⟨initial_error (M := M) (R := R) hB hB' hfits hw hcell q q₀ W heq hS3
    (previous_layer hB hD hi hs hz hself).2,
    fun _ hd => (previous_layer hB hD hi hs hz hd).1⟩

/-- Real-valued form of `transport_bound` for the spatial flux in
`ou:L1`. The enlarged integral is finite by the explicit hypothesis
`hfi`, and integrability of the pullback follows by inclusion. -/
theorem real_transport_bound {δt δu : ℝ} {Ot Ou : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)}
    (ht : 0 < δt) (hOt : LinearMap.det Ot = 1)
    (hu : 0 < δu) (hOu : LinearMap.det Ou = 1)
    (Φ : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ)) (hΦ : MeasurePreserving Φ volume volume)
    (s S : Set (ℝ × ℝ))
    (hincl : MapsTo (fun z => (frame hu hOu).symm (Φ (frame ht hOt z))) s S)
    (f : ℝ × ℝ → ℝ) (hf : ∀ z, 0 ≤ f z) (hfi : IntegrableOn f S) :
    IntegrableOn (fun z => f ((frame hu hOu).symm (Φ (frame ht hOt z)))) s
      (ENNReal.ofReal (δt ^ 2) • volume) ∧
    δt ^ 2 * (∫ z in s, f ((frame hu hOu).symm (Φ (frame ht hOt z)))) ≤
    δu ^ 2 * (∫ z in S, f z) := by
  let ψ := ((frame ht hOt).trans Φ).trans (frame hu hOu).symm
  have hψ : MeasurePreserving ψ (ENNReal.ofReal (δt ^ 2) • volume)
      (ENNReal.ofReal (δu ^ 2) • volume) :=
    ((frame_measure ht hOt).trans hΦ).trans ((frame_measure hu hOu).symm _)
  have hsub : ψ '' s ⊆ S := hincl.image_subset
  have hi : IntegrableOn f S (ENNReal.ofReal (δu ^ 2) • volume) := by
    rw [IntegrableOn, Measure.restrict_smul]
    exact hfi.integrable.smul_measure ENNReal.ofReal_ne_top
  refine ⟨(hψ.integrableOn_image ψ.measurableEmbedding).mp (hi.mono_set hsub), ?_⟩
  have h := (hψ.setIntegral_image_emb ψ.measurableEmbedding f s).symm.trans_le
    (setIntegral_mono_set hi (ae_of_all _ hf) (Eventually.of_forall hsub))
  rw [Measure.restrict_smul, Measure.restrict_smul, integral_smul_measure,
    integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg δt),
    ENNReal.toReal_ofReal (sq_nonneg δu), smul_eq_mul, smul_eq_mul] at h
  exact h

/-- Both terms of `ou:G` have weighted mass at most `exp (-M)`.
A shared comparison absorbs the two kernel constants and the bound
`ν ≤ 2H`, giving the exact exponential rate of `ou:Gsmall`. -/
theorem combined_error {δ C l M e₁ e₂ α c ν Q H : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v₁ v₂ : E)
    (hδ : Real.exp (-2 * C * l) ≤ δ)
    (he₁ : δ ^ 2 * e₁ ≤ Real.exp (-M)) (he₂ : δ ^ 2 * e₂ ≤ Real.exp (-M))
    (hn₁ : 0 ≤ e₁) (hn₂ : 0 ≤ e₂) (hα : α ≤ 1)
    (hv₁ : ‖v₁‖ ≤ c * e₁ ^ ((1 - α) / 2)) (hv₂ : ‖v₂‖ ≤ c * e₂ ^ ((1 - α) / 2))
    (hν : 0 ≤ ν) (hν' : ν ≤ 2 * H)
    (hQ : 1 ≤ Q) (hcQ : 4 * c ≤ Q) (hHQ : H ≤ Q ^ (25 / 9 : ℝ)) (hM : Q ^ 6 ≤ M)
    (hlarge : 12 ≤ (1 - α) * Q ^ 2) (hl : 24 * C * l ≤ M) :
    ‖ν • v₁ + ν • v₂‖ ≤ Real.exp (-(1 - α) / 3 * M) := by
  have hP := absorb_prefactor hQ hcQ (by linarith : 0 ≤ H) hHQ hM hα hlarge
  have h₁ := velocity_error hδ he₁ hn₁ hα hP hl
  have h₂ := velocity_error hδ he₂ hn₂ hα hP hl
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hν]
  have a := mul_le_mul hν' hv₁ (norm_nonneg _) (by linarith)
  have b := mul_le_mul hν' hv₂ (norm_nonneg _) (by linarith)
  linarith only [a, b, h₁, h₂]

end Gsqg.CenterCell

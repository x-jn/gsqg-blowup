module

public import Gsqg.Plane.Core.History
public import Gsqg.LaterStretch

/-!
# Separation of recovered plateaux

The first wave is measured after the common spatial normalization. Its
radius is γ/σ and its height is σ^(-α). The two powers of σ cancel
exactly in the first cost estimate. Each later radius is γ times the
actual, time-dependent width determined by the preceding frame.
-/

@[expose] public section
noncomputable section

open Set Filter Real

namespace Gsqg.Plane.Core

open MovingFrame

/-- Two consequences of the same width estimate, for the unit disk of
the external field and for the preceding physical plateau. -/
structure WidthScale (γ b : ℝ) : Prop where
  positive : 0 < γ
  small : γ ≤ 1
  base : 0 < b
  log : 8 ≤ Real.log b
  unit : ∀ n : ℕ, ∀ g : ℝ, 1/2 ≤ g →
    Widths.w (Scales.L b n) / g ≤ exp (-(9/10) * √(Scales.L b n)) * γ
  relative : ∀ n : ℕ, ∀ g p : ℝ, 1/2 ≤ g → 0 < p → p / 2 ≤ g →
    Widths.w (Scales.L b (n+1)) / g ≤ exp (-(9/10) * √(Scales.L b (n+1))) *
      (γ * (Widths.w (Scales.L b n) / p))

namespace WidthScale

variable {a : StripSpace.Parameters} {q : Field} {σ γ b c C τ : ℝ} {Ψ : Velocity}
  {M N : ℝ → Mat} {F : Frame (b^40) M} {G : Frame (b^40) N}
  {s s' : ℝ → ℝ} {n : ℕ} {x : a.enlarge.space} {r : ℕ → ℝ → ℝ}

/-- A single lower threshold works for every later strip. In particular
the threshold is independent of σ, which can still be reduced afterwards. -/
theorem eventually (hγ : 0 < γ) (hγ' : γ ≤ 1/16) :
    ∀ᶠ b : ℝ in atTop, WidthScale γ b := by
  have hu : γ ≤ 1 := by linarith
  filter_upwards [Scales.all_strips (Widths.width_step hγ hu zero_lt_one 0),
    eventually_gt_atTop 0, Real.tendsto_log_atTop.eventually_ge_atTop 8] with b hw hb hl
  refine ⟨hγ,hu,hb,hl,?_,?_⟩
  · intro n g hg
    have h := (hw n g 1 hg (.inl ⟨1,1,zero_lt_one,by simp,le_rfl,by norm_num⟩)).1
    rwa [mul_one] at h
  · intro n g p hg hp hp'
    exact (hw (n+1) g _ hg (.inr ⟨_,p,Scales.L_pos hb n,Scales.L_succ b n,
      hp,by linarith,rfl⟩)).1

private theorem lengths (hw : WidthScale γ b)
    (hm : LaterStretch.Member c C τ (Scales.L b n) (Scales.H b n) (Scales.p b n) F s)
    {t : ℝ} (ht : t ∈ Icc 0 (b^40)) :
    1/2 ≤ F.g t ∧ F.g t ≤ 2 * F.g (b^40) := by
  have hp := Scales.p_bound hw.log hw.base n
  have h₀ := (hm.ratio 0 t le_rfl ht.1 ht.2).trans
    (mul_le_mul_of_nonneg_right hp (F.positive t ht).le)
  rw [F.g_zero] at h₀
  exact ⟨by linarith, (hm.ratio t (b^40) ht.1 ht.2 le_rfl).trans
    (mul_le_mul_of_nonneg_right hp (F.positive _ ⟨ht.1.trans ht.2,le_rfl⟩).le)⟩

/-- The normalized first wave pays exactly one factor γ^(-α). -/
theorem first (hw : WidthScale γ b) (hL : a.L = Scales.L b) (hσ : 0 < σ) (hσ' : σ ≤ 1)
    (x : a.enlarge.space)
    (hm : LaterStretch.Member c C τ (Scales.L b 0) (Scales.H b 0) (Scales.p b 0) F s)
    (hp : ∀ t ∈ Icc 0 (b^40), ∀ z : Point, Kernel.radius z ≤ 2*(γ/σ) →
      q (σ • Ψ t z) = 1) :
    ∃ r, Separated a q σ γ b x Ψ 0 r F := by
  have hr := div_pos hw.positive hσ
  refine ⟨fun _ _ => γ/σ,⟨fun _ _ _ _ => hr,fun _ _ _ _ => le_rfl,?_,?_⟩,?_⟩
  · intro i hi t _
    obtain rfl := Nat.eq_zero_of_le_zero hi
    rw [height,← Real.mul_rpow hσ.le hr.le,show σ * (γ/σ) = γ by field_simp,
      Scales.H_zero,mul_one]
    linarith [Real.rpow_pos_of_pos hw.positive (-a.α)]
  · intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    exact hp
  · intro t ht
    have hmin : γ ≤ min 1 (γ/σ) := le_min hw.small ((le_div_iff₀ hσ).mpr
      (mul_le_of_le_one_right hw.positive.le hσ'))
    rw [Frame.δ,StripSpace.Parameters.width,hL]
    exact (div_le_iff₀ (hw.positive.trans_le hmin)).mpr
      ((hw.unit 0 _ (hw.lengths hm ht).1).trans
        (mul_le_mul_of_nonneg_left hmin (exp_pos _).le))

/-- Exact rate at a trial where only the current amplitude has been fixed. -/
theorem image_rate (hL : a.L = Scales.L b)
    (ham : a.amplitude x.val (n+1) = StripMap.imageAmplitude a n (F.g (b^40)))
    {t : ℝ} (ht : t ∈ Icc 0 (b^40)) :
    a.amplitude x.val (n+1) * (F.δ (a.width n) t) ^ (-a.α) =
      Scales.H b (n+1) * (F.g t / F.g (b^40)) ^ a.α := by
  rw [ham,StripMap.imageAmplitude,Frame.δ,StripSpace.Parameters.width,hL]
  exact Widths.amplitude_identity (F.positive _ ht) (F.positive _ ⟨ht.1.trans ht.2,le_rfl⟩)

/-- The same upper cost bound is inherited by every newly recovered strip. -/
theorem cost (hw : WidthScale γ b) (ha : Box a) (hL : a.L = Scales.L b)
    (hm : LaterStretch.Member c C τ (Scales.L b n) (Scales.H b n) (Scales.p b n) F s)
    (ham : a.amplitude x.val (n+1) = StripMap.imageAmplitude a n (F.g (b^40)))
    {t : ℝ} (ht : t ∈ Icc 0 (b^40)) :
    a.amplitude x.val (n+1) * (γ * F.δ (a.width n) t) ^ (-a.α) ≤
      2 * γ ^ (-a.α) * Scales.H b (n+1) := by
  have hδ := F.δ_pos (w := a.width n) (exp_pos _) ht
  have hr := (Widths.rate_bounds ha.αpos.le ha.αlt.le (Scales.H_pos b (n+1))
    (F.positive t ht) (hw.lengths hm ht).2).2
  rw [Real.mul_rpow hw.positive.le hδ.le,mul_left_comm,image_rate hL ham ht]
  exact (mul_le_mul_of_nonneg_left hr (Real.rpow_pos_of_pos hw.positive (-a.α)).le).trans_eq
    (by ring)

/-- The new radius does not exceed the smallest old one. -/
theorem nested (hw : WidthScale γ b) (hs : Separated a q σ γ b x Ψ n r F)
    {t : ℝ} (ht : t ∈ Icc 0 (b^40)) : γ * F.δ (a.width n) t ≤ r n t := by
  have hr := lt_min zero_lt_one (hs.pos n le_rfl t ht)
  have hm := (div_le_iff₀ hr).mp (hs.gap t ht)
  exact (mul_le_of_le_one_left (F.δ_pos (exp_pos _) ht).le hw.small).trans
    (hm.trans ((mul_le_of_le_one_left hr.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sqrt_nonneg _)))).trans (min_le_right _ _)))

/-- The width after the new frame is small both on the analytic disk and
relative to the radius just assigned by the old frame. -/
theorem next_gap (hw : WidthScale γ b) (hL : a.L = Scales.L b)
    (hm' : LaterStretch.Member c C τ (Scales.L b (n+1)) (Scales.H b (n+1)) (Scales.p b (n+1)) G s')
    (hfg : ∀ t ∈ Icc 0 (b^40), F.g t / 2 ≤ G.g t)
    (t : ℝ) (ht : t ∈ Icc 0 (b^40)) :
    G.δ (a.width (n+1)) t / min 1 (γ * F.δ (a.width n) t) ≤
      exp (-(9/10) * √(Scales.L b (n+1))) := by
  have hr := mul_pos hw.positive (F.δ_pos (w := a.width n) (exp_pos _) ht)
  have hg := (hw.lengths hm' ht).1
  rw [div_le_iff₀ (lt_min zero_lt_one hr),mul_min_of_nonneg _ _ (exp_pos _).le,mul_one,
    Frame.δ,Frame.δ,StripSpace.Parameters.width,StripSpace.Parameters.width,hL]
  exact le_min ((hw.unit (n+1) _ hg).trans (mul_le_of_le_one_right (exp_pos _).le hw.small))
    (hw.relative n _ _ hg (F.positive _ ht) (hfg t ht))

/-- The current plateau is available before estimating the new matrix.
Only the previous frame and the recovered packet enter this update. -/
theorem append (hw : WidthScale γ b) (ha : Box a) (hL : a.L = Scales.L b)
    (hm : LaterStretch.Member c C τ (Scales.L b n) (Scales.H b n) (Scales.p b n) F s)
    (hs : Separated a q σ γ b x Ψ n r F)
    (ham : a.amplitude x.val (n+1) = StripMap.imageAmplitude a n (F.g (b^40)))
    (hp : ∀ t ∈ Icc 0 (b^40), ∀ z : Point,
      Kernel.radius z ≤ 2*(γ * F.δ (a.width n) t) → packet a x n (Ψ t z) = 1) :
    Plateaux a q σ γ b x Ψ (n+1)
      (Function.update r (n+1) (fun t => γ * F.δ (a.width n) t)) := by
  let r' := Function.update r (n+1) (fun t => γ * F.δ (a.width n) t)
  have old (i : ℕ) (hi : i < n+1) : r' i = r i := Function.update_of_ne hi.ne _ _
  have new : r' (n+1) = fun t => γ * F.δ (a.width n) t := Function.update_self _ _ _
  change Plateaux a q σ γ b x Ψ (n+1) r'
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi t ht
    rcases lt_or_eq_of_le hi with hi | rfl
    · rw [old _ hi]
      exact hs.pos i (Nat.lt_succ_iff.mp hi) t ht
    · rw [new]
      exact mul_pos hw.positive (F.δ_pos (exp_pos _) ht)
  · intro i hi t ht
    rcases lt_or_eq_of_le hi with hi | rfl
    · rw [old _ hi,new]
      exact (hw.nested hs ht).trans (hs.ordered i (Nat.lt_succ_iff.mp hi) t ht)
    · exact le_rfl
  · intro i hi t ht
    rcases lt_or_eq_of_le hi with hi | rfl
    · rw [old _ hi]
      exact hs.cost i (Nat.lt_succ_iff.mp hi) t ht
    · rw [new,height]
      exact hw.cost ha hL hm ham ht
  · intro i hi
    rcases lt_or_eq_of_le hi with hi | rfl
    · rw [old _ hi]
      exact hs.plateau i (Nat.lt_succ_iff.mp hi)
    · rw [new]
      exact hp

/-- After the matrix estimate, the new frame supplies the next gap. -/
theorem succ (hw : WidthScale γ b) (ha : Box a) (hL : a.L = Scales.L b)
    (hm : LaterStretch.Member c C τ (Scales.L b n) (Scales.H b n) (Scales.p b n) F s)
    (hs : Separated a q σ γ b x Ψ n r F)
    (ham : a.amplitude x.val (n+1) = StripMap.imageAmplitude a n (F.g (b^40)))
    (hp : ∀ t ∈ Icc 0 (b^40), ∀ z : Point,
      Kernel.radius z ≤ 2*(γ * F.δ (a.width n) t) → packet a x n (Ψ t z) = 1)
    (hm' : LaterStretch.Member c C τ (Scales.L b (n+1)) (Scales.H b (n+1)) (Scales.p b (n+1)) G s')
    (hfg : ∀ t ∈ Icc 0 (b^40), F.g t / 2 ≤ G.g t) :
    ∃ r', Separated a q σ γ b x Ψ (n+1) r' G := by
  refine ⟨_,hw.append ha hL hm hs ham hp,?_⟩
  rw [Function.update_self]
  exact hw.next_gap hL hm' hfg

end WidthScale

end Gsqg.Plane.Core

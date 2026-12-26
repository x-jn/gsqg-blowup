module

public import Gsqg.Plane.Core.General.History

/-!
# Plateau radii in the material frame

The first normalized radius is γ/σ. The amplitude and the physical
width of each later packet are measured in the preceding frame.
The resulting bounds are uniform over all material offsets.
-/

@[expose] public section
noncomputable section

open Set Real

namespace Gsqg.Plane.Core.General.Separated

open MovingFrame

variable {p : Plan} {a : StripSpace.Parameters} {q : Field} {σ : ℝ} {Ψ : Velocity}
  {M N : ℝ → Mat} {F : Frame p.T M} {G : Frame p.T N}
  {s s' : ℝ → ℝ} {n : ℕ} {x : Space p a} {r : ℕ → ℝ → ℝ}

/-- The rescaling cancels in the first cost estimate. -/
theorem first (hr : p.Ready a) (hσ : 0 < σ) (hu : σ ≤ 1) (x : Space p a)
    (hm : LaterStretch.Member p.c p.C p.τ (Scales.L p.b 0) (Scales.H p.b 0)
      (Scales.p p.b 0) F s)
    (hp : ∀ t ∈ p.I, ∀ z : Point, Kernel.radius z ≤ 2*(p.γ/σ) →
      q (σ • Ψ t z) = 1) :
    ∃ r, Separated q σ x Ψ 0 r F := by
  have h := div_pos hr.widths.positive hσ
  refine ⟨fun _ _ => p.γ/σ,⟨fun _ _ _ _ => h,fun _ _ _ _ => le_rfl,?_,?_⟩,?_⟩
  · intro i hi t _
    obtain rfl := Nat.eq_zero_of_le_zero hi
    rw [height,← Real.mul_rpow hσ.le h.le,show σ * (p.γ/σ) = p.γ by field_simp,
      Scales.H_zero,mul_one]
    linarith [Real.rpow_pos_of_pos hr.widths.positive (-a.α)]
  · intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    exact hp
  · intro t ht
    have hmin : p.γ ≤ min 1 (p.γ/σ) := le_min hr.widths.small ((le_div_iff₀ hσ).mpr
      (mul_le_of_le_one_right hr.widths.positive.le hu))
    have h₀ := (hm.ratio 0 t le_rfl ht.1 ht.2).trans
      (mul_le_mul_of_nonneg_right (hr.p_bound 0) (F.positive t ht).le)
    rw [F.g_zero] at h₀
    rw [Frame.δ,StripSpace.Parameters.width,hr.scale]
    exact (div_le_iff₀ (hr.widths.positive.trans_le hmin)).mpr
      ((hr.widths.unit 0 (F.g t) (by linarith)).trans
        (mul_le_mul_of_nonneg_left hmin (exp_pos _).le))

/-- Exact rate once the current amplitude is fixed. -/
theorem image_rate (hr : p.Ready a)
    (ham : amplitude x n = StripMap.imageAmplitude a n (F.g p.T))
    {t : ℝ} (ht : t ∈ p.I) :
    amplitude x n * (F.δ (a.width n) t) ^ (-a.α) =
      Scales.H p.b (n+1) * (F.g t / F.g p.T) ^ a.α := by
  rw [ham,StripMap.imageAmplitude,Frame.δ,StripSpace.Parameters.width,hr.scale]
  exact Widths.amplitude_identity (F.positive _ ht) (F.positive _ ⟨ht.1.trans ht.2,le_rfl⟩)

/-- Cost of the newly recovered packet. -/
theorem new_cost (hr : p.Ready a)
    (hm : LaterStretch.Member p.c p.C p.τ (Scales.L p.b n) (Scales.H p.b n)
      (Scales.p p.b n) F s)
    (ham : amplitude x n = StripMap.imageAmplitude a n (F.g p.T))
    {t : ℝ} (ht : t ∈ p.I) :
    amplitude x n * (p.γ * F.δ (a.width n) t) ^ (-a.α) ≤
      2 * p.γ ^ (-a.α) * Scales.H p.b (n+1) := by
  have hδ := F.δ_pos (w := a.width n) (exp_pos _) ht
  have hg := (hm.ratio t p.T ht.1 ht.2 le_rfl).trans
    (mul_le_mul_of_nonneg_right (hr.p_bound n) (F.positive p.T ⟨hr.time.le,le_rfl⟩).le)
  have hb := (Widths.rate_bounds hr.box.αpos.le hr.box.αlt.le (Scales.H_pos p.b (n+1))
    (F.positive t ht) hg).2
  rw [Real.mul_rpow hr.widths.positive.le hδ.le,mul_left_comm,image_rate hr ham ht]
  exact (mul_le_mul_of_nonneg_left hb (Real.rpow_pos_of_pos hr.widths.positive (-a.α)).le).trans_eq
    (by ring)

/-- The new radius lies inside the smallest previous one. -/
theorem nested (hr : p.Ready a) (hs : Separated q σ x Ψ n r F)
    {t : ℝ} (ht : t ∈ p.I) : p.γ * F.δ (a.width n) t ≤ r n t := by
  have hp := lt_min zero_lt_one (hs.pos n le_rfl t ht)
  have hm := (div_le_iff₀ hp).mp (hs.gap t ht)
  exact (mul_le_of_le_one_left (F.δ_pos (exp_pos _) ht).le hr.widths.small).trans
    (hm.trans ((mul_le_of_le_one_left hp.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sqrt_nonneg _)))).trans (min_le_right _ _)))

/-- Before estimating the new matrix, only the previous frame and the
recovered packet are needed to append its plateau. -/
theorem append (hr : p.Ready a)
    (hm : LaterStretch.Member p.c p.C p.τ (Scales.L p.b n) (Scales.H p.b n)
      (Scales.p p.b n) F s)
    (hs : Separated q σ x Ψ n r F)
    (ham : amplitude x n = StripMap.imageAmplitude a n (F.g p.T))
    (hp : ∀ t ∈ p.I, ∀ z : Point,
      Kernel.radius z ≤ 2*(p.γ * F.δ (a.width n) t) → packet x n (Ψ t z) = 1) :
    Plateaux q σ x Ψ (n+1)
      (Function.update r (n+1) (fun t => p.γ * F.δ (a.width n) t)) := by
  let r' := Function.update r (n+1) (fun t => p.γ * F.δ (a.width n) t)
  have old (i : ℕ) (hi : i < n+1) : r' i = r i := Function.update_of_ne hi.ne _ _
  have new : r' (n+1) = fun t => p.γ * F.δ (a.width n) t := Function.update_self _ _ _
  change Plateaux q σ x Ψ (n+1) r'
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi t ht
    rcases lt_or_eq_of_le hi with hi | rfl
    · rw [old _ hi]
      exact hs.pos i (Nat.lt_succ_iff.mp hi) t ht
    · rw [new]
      exact mul_pos hr.widths.positive (F.δ_pos (exp_pos _) ht)
  · intro i hi t ht
    rcases lt_or_eq_of_le hi with hi | rfl
    · rw [old _ hi,new]
      exact (nested hr hs ht).trans (hs.ordered i (Nat.lt_succ_iff.mp hi) t ht)
    · exact le_rfl
  · intro i hi t ht
    rcases lt_or_eq_of_le hi with hi | rfl
    · rw [old _ hi]
      exact hs.cost i (Nat.lt_succ_iff.mp hi) t ht
    · rw [new,height]
      exact new_cost hr hm ham ht
  · intro i hi
    rcases lt_or_eq_of_le hi with hi | rfl
    · rw [old _ hi]
      exact hs.plateau i (Nat.lt_succ_iff.mp hi)
    · rw [new]
      exact hp

/-- After the matrix estimate, the next gap follows from the two frames. -/
theorem succ (hr : p.Ready a)
    (hm : LaterStretch.Member p.c p.C p.τ (Scales.L p.b n) (Scales.H p.b n)
      (Scales.p p.b n) F s)
    (hs : Separated q σ x Ψ n r F)
    (ham : amplitude x n = StripMap.imageAmplitude a n (F.g p.T))
    (hp : ∀ t ∈ p.I, ∀ z : Point,
      Kernel.radius z ≤ 2*(p.γ * F.δ (a.width n) t) → packet x n (Ψ t z) = 1)
    (hm' : LaterStretch.Member p.c p.C p.τ (Scales.L p.b (n+1)) (Scales.H p.b (n+1))
      (Scales.p p.b (n+1)) G s')
    (hfg : ∀ t ∈ p.I, F.g t / 2 ≤ G.g t) :
    ∃ r', Separated q σ x Ψ (n+1) r' G := by
  refine ⟨_,append hr hm hs ham hp,?_⟩
  rw [Function.update_self]
  exact hr.widths.next_gap hr.scale hm' hfg

end Gsqg.Plane.Core.General.Separated

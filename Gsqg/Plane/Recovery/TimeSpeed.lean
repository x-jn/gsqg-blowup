module

public import Gsqg.Plane.Recovery.TimeSplit
public import Gsqg.Plane.Recovery.TimeScale
public import Gsqg.Plane.Recovery.OldStrip

/-!
# Velocity seen by each recovered wave

For wave i, sum the global linear increment estimates through i. Treat all
higher indices together by their Hölder increment and the amplitude bound
at i. This yields a rate proportional to Hᵢ even when many further waves
have already been recovered.
-/

@[expose] public section
noncomputable section

namespace Gsqg.Plane.Recovery.Time

open Set Core Scales
open scoped ContDiff

private theorem spatial {α : ℝ} (ha : 0 < α) (hu : α < 1) :
    ∃ D : ℝ, 0 < D ∧
      (∀ {f : Field} {r : ℝ}, 0 < r → ContDiff ℝ ∞ f → HasCompactSupport f →
        (∀ z, f z ∈ Icc (0 : ℝ) 1) → (∀ z, Kernel.radius z < 2*r → f z = 1) →
        ∀ z, ‖Local.K α f z - Local.K α f 0‖ ≤ D * r ^ (-α) * ‖z‖) ∧
      (∀ {f : Field} {r m : ℝ}, 0 < r → 0 ≤ m → Continuous f → HasCompactSupport f →
        (∀ z, |f z| ≤ m) → ∀ z, r ≤ Kernel.radius z →
        ‖Local.K α f z - Local.K α f 0‖ ≤ D * (m * r ^ (-α)) * ‖z‖) := by
  obtain ⟨C,hC,hinc⟩ := K_holder ha hu
  obtain ⟨A,_,hA⟩ := Old.single_bound ha hu
  refine ⟨max (OldStrips.analytic A 0) (C * (1/2 : ℝ) ^ (-α)),
    lt_of_lt_of_le (by positivity : 0 < C * (1/2 : ℝ) ^ (-α)) (le_max_right _ _), ?_, ?_⟩
  · intro f r hr hs hc hb hp
    refine wave_increment ha hr hC.le (Terminal.K_smooth ha hu hs hc) ?_ ?_
    · intro x hx
      simpa only [pow_zero, inv_one, mul_one] using
        hA hr hs.continuous hc hb hp hx 0
    · intro x
      have h (z : Point) : |f z| ≤ 1 := by
        rw [abs_of_nonneg (hb z).1]
        exact (hb z).2
      simpa only [mul_one] using hinc hs.continuous hc h x
  · intro f r m hr hm hf hc hb z hz
    calc
      _ ≤ C * m * ‖z‖ ^ (1-α) := hinc hf hc hb z
      _ ≤ C * m * ((1/2 : ℝ) ^ (-α) * r ^ (-α) * ‖z‖) :=
        mul_le_mul_of_nonneg_left (holder_linear ha hr hz) (mul_nonneg hC.le hm)
      _ = C * (1/2 : ℝ) ^ (-α) * (m * r ^ (-α)) * ‖z‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_right _ _) (by positivity)) (norm_nonneg _)

private theorem odd_zero {w : Point → Point} (h : ∀ z, w (-z) = -w z) : w 0 = 0 := by
  have he := h 0
  rw [neg_zero] at he
  exact Prod.ext (eq_zero_of_neg_eq (congrArg Prod.fst he.symm))
    (eq_zero_of_neg_eq (congrArg Prod.snd he.symm))

/-- The speed needed for the time estimate on wave i is uniform in the
number and geometry of the subsequent waves. -/
theorem speed {α γ : ℝ} (ha : 0 < α) (hu : α < 1) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {a : StripSpace.Parameters} {R σ b c η : ℝ} {q : Field} {x : a.enlarge.space}
      {Φ Ψ u V : Velocity} {n : ℕ} {r : ℕ → ℝ → ℝ},
      a.α = α → Box a → Seed R q → 0 < σ → σ ≤ 1 → 0 < b → 8 ≤ Real.log b → η ≤ 1 →
      Flow (b^40) u Φ Ψ → Background c η (b^40) V →
      (∀ t ∈ Icc 0 (b^40), u t = Local.K a.α ((scaledSeed a.α σ q + rest a x 0) ∘ Ψ t) + V t) →
      Plateaux a q σ γ b x Ψ n r →
      ∀ i ≤ n, ∀ t ∈ Icc 0 (b^40), ∀ z, r i t ≤ Kernel.radius z →
        ‖u t z‖ ≤ C * H b i * ‖z‖ := by
  obtain ⟨D, hD, hwave, htail⟩ := spatial ha hu
  refine ⟨3 * (D * (2 * γ ^ (-α))) + 1, by positivity, ?_⟩
  intro a R σ b c η q x Φ Ψ u V n r hα h hq hσ hσ' hb hlog hη flow bg law hp i hi t ht z hz
  subst α
  let K := D * (2 * γ ^ (-a.α))
  let U (j : ℕ) := Local.K a.α (wave a q σ x j ∘ Ψ t)
  let P := ∑ j ∈ Finset.range (i+1), height a σ x j • U j
  let T := Local.K a.α (rest a x i ∘ Ψ t)
  have hk : 0 < K := by unfold K; positivity
  have hcost (j : ℕ) (hj : j ≤ n) :
      D * (height a σ x j * r j t ^ (-a.α)) * ‖z‖ ≤ K * ‖z‖ * H b j := by
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hp.cost j hj t ht) hD.le) (norm_nonneg z)).trans_eq ?_
    unfold K
    ring
  have hterm (j : ℕ) (hj : j ≤ i) :
      ‖height a σ x j • (U j z - U j 0)‖ ≤ K * ‖z‖ * H b j ^ 1 := by
    have hj' := hj.trans hi
    obtain ⟨hs,hc⟩ := flow.transported ht (h.wave_smooth hq σ x j) (h.wave_compact hq hσ x j)
    have huj := hwave (hp.pos j hj' t ht) hs hc (fun y => h.wave_range hq σ x j (Ψ t y))
      (fun y hy => hp.plateau j hj' t ht y hy.le) z
    have hm := h.height_pos hσ x j
    rw [norm_smul, Real.norm_of_nonneg hm.le, pow_one]
    refine (mul_le_mul_of_nonneg_left huj hm.le).trans (le_trans ?_ (hcost j hj'))
    exact le_of_eq (by ring)
  have hP : ‖P z - P 0‖ ≤ 2 * (K * ‖z‖) * H b i := by
    have he : P z - P 0 =
        ∑ j ∈ Finset.range (i+1), height a σ x j • (U j z - U j 0) := by
      unfold P
      rw [Finset.sum_apply, Finset.sum_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ =>
        (smul_sub (height a σ x j) (U j z) (U j 0)).symm
    rw [he]
    simpa only [pow_one] using
      scale_sum (g := fun j => height a σ x j • (U j z - U j 0)) hb hlog
        (k := 1) le_rfl (mul_nonneg hk.le (norm_nonneg z)) hterm
  have hT : ‖T z - T 0‖ ≤ K * ‖z‖ * H b i := by
    obtain ⟨hs,hc⟩ := flow.transported ht (h.rest_smooth x i) (h.rest_compact x i)
    have hm (y : Point) : |rest a x i (Ψ t y)| ≤ height a σ x i := by
      rw [abs_of_nonneg (h.rest_unit x i _).1]
      exact h.rest_le_height hσ hσ' x i _
    exact (htail (hp.pos i hi t ht) (h.height_pos hσ x i).le hs.continuous hc
      hm z hz).trans (hcost i hi)
  have hV : ‖V t z‖ ≤ H b i * ‖z‖ := (bg.small t ht z).trans
    (mul_le_mul_of_nonneg_right (hη.trans (one_le_H _ _)) (norm_nonneg z))
  have hl : u t = P + T + V t := decomposition h hq hσ x i flow ht (law t ht)
  have he : u t z = (P z - P 0) + (T z - T 0) + V t z := by
    calc
      u t z = u t z - u t 0 := by rw [odd_zero (flow.odd t ht), sub_zero]
      _ = _ := by
        rw [hl]
        simp only [Pi.add_apply, odd_zero (bg.odd t ht)]
        abel
  rw [he]
  calc
    _ ≤ (‖P z - P 0‖ + ‖T z - T 0‖) + ‖V t z‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (2 * (K * ‖z‖) * H b i + K * ‖z‖ * H b i) + H b i * ‖z‖ :=
      add_le_add (add_le_add hP hT) hV
    _ = _ := by unfold K; ring

end Gsqg.Plane.Recovery.Time

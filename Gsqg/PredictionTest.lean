module

public import Gsqg.PredictionRate
public import Gsqg.TorusAnnuli
public import Gsqg.ProjectedFrame
public import Gsqg.ComparisonDerivative

@[expose] public section

/-!
# Successive physical predictions and the projection test

Match the matrix from the moving coordinates to the actual entries of
the successor in the outer map. The old matrix is identified with the
velocity derivative by its own induction hypothesis. The frequency factor
uses the amplitude at the same datum and the old stretch at terminal time.
-/

noncomputable section
namespace Gsqg.PredictionTest
open Set Filter Real MovingFrame StripMatrix StripSpace StripSource
open scoped NNReal

variable {a : Parameters} {T : ℝ}
  (p : Outer.Prediction a T) (v : Family a T) (j : ℕ)
  (hα : 0 < a.α) (h1 : a.α < 1) (hd : StripData.Conclusions a) (hT : 0 ≤ T)
  (H : ℝ) (A : C(a.space × Icc 0 T,Mat)) (hA : ∀ z, traceless (A z))
  (r : Radius a T) (t₀ : Icc 0 T) (ρ L : ℝ≥0) (x : a.space)

theorem entry_eq (U : ℝ → Mat) (hU : ∀ t : Icc 0 T, U t = A (x,t))
    (i k : Fin 2) (t : Icc 0 T) :
    let F := p.frame v j hα h1 hd hT x
    (p.successor v j hα h1 hd hT H A hA r t₀ ρ L).predicted x i k t =
      entry (PredictionRate.predicted F (TimeChange.speed a.α H T F.g) U t) i k := by
  dsimp only [PredictionRate.predicted]
  rw [p.coefficient_on v j hα h1 hd x t,hU t]
  rfl

/-- Transfer the final-window estimate from Step 6 of Lemma 6.8.
Only this step discards the factor `L⁻⁷⁸`. -/
theorem predicted_rate {B D : ℝ} (hB : 0 ≤ B) (hD : 1 ≤ D)
    (U : ℝ → Mat) (hU : ∀ t : Icc 0 T, U t = A (x,t))
    (h : let F := p.frame v j hα h1 hd hT x
         let Q := PredictionRate.predicted F (TimeChange.speed a.α H T F.g) U
         ∀ s ∈ Icc t₀.val T, ∀ t ∈ Icc t₀.val T,
           ‖Q s-Q t‖ ≤ B*H^2*(D⁻¹)^78*|s-t|) (i k : Fin 2) :
    LipschitzOnWith (B*H^2).toNNReal
      ((p.successor v j hα h1 hd hT H A hA r t₀ ρ L).predicted x i k) (Ici t₀) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  rw [dist_eq_norm,entry_eq p v j hα h1 hd hT H A hA r t₀ ρ L x U hU i k s,
    entry_eq p v j hα h1 hd hT H A hA r t₀ ρ L x U hU i k t]
  refine (TorusRateTest.entry_le _ _ i k).trans
    ((h s ⟨hs,s.property.2⟩ t ⟨ht,t.property.2⟩).trans ?_)
  change B*H^2*(D⁻¹)^78*|s.val-t.val| ≤ (↑((B*H^2).toNNReal):ℝ) * dist s.val t.val
  rw [Real.dist_eq,Real.coe_toNNReal _ (by positivity)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (inv_nonneg.mpr (by linarith)) (inv_le_one_of_one_le₀ hD))) (abs_nonneg _)

/-- The amplitude prescribed by the self-map gives exactly the moving
frequency of the predicted matrix at every physical time. -/
theorem frequency_eq
    (ha : a.amplitude x (j+1) = StripMap.imageAmplitude a j (p.stretch v j hα h1 hd hT x))
    (t : Icc 0 T) :
    let F := p.frame v j hα h1 hd hT x
    a.amplitude x (j+1) * (F.δ (a.width j) t)^(-a.α) =
      TimeChange.speed a.α (Scales.H (a.L 0) (j+1)) T F.g t := by
  rw [ha]
  exact Widths.amplitude_identity (l := a.L j)
    ((p.frame v j hα h1 hd hT x).positive _ t.property)
    (p.stretch_pos v j hα h1 hd hT x)

theorem physical_entry
    (hp : p.Tests v j hα h1 hd x)
    (ha : a.amplitude x (j+1) = StripMap.imageAmplitude a j (p.stretch v j hα h1 hd hT x))
    (i k : Fin 2) (t : Icc 0 T) :
    let F := p.frame v j hα h1 hd hT x
    (p.successor v j hα h1 hd hT (Scales.H (a.L 0) (j+1)) A hA r t₀ ρ L).predicted x i k t =
      entry (ComparisonDerivative.predicted
        (fderiv ℝ (Synthesis.velocity a.α (v.centeredSum j (x,t))) 0)
        (F.e t) (a.amplitude x (j+1) * (F.δ (a.width j) t)^(-a.α)) (A (x,t))) i k := by
  have hM : p.coefficient v j hα h1 hd x t =
      fderiv ℝ (Synthesis.velocity a.α (v.centeredSum j (x,t))) 0 := by
    rw [p.coefficient_on]
    exact p.actual v j hα h1 hd x hp t
  dsimp only [ComparisonDerivative.predicted]
  rw [← hM,p.coefficient_on,frequency_eq p v j hα h1 hd hT x ha t]
  rfl

set_option maxRecDepth 4096 in
/-- Apply the two physical estimates of Lemmas 6.8 and 6.22 to the same
successor of the true outer map. The constants precede the previous
strip scale, the entire family of solutions and the index. -/
theorem successor_tests {α γ B : ℝ} (hα : 0 < α) (h1 : α < 1)
    (hγ : 0 < γ) (hB : 0 ≤ B) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ {a : Parameters} {T : ℝ} (he : a.α = α)
      (hd : StripData.Conclusions a), 8 ≤ log (a.L 0) → 0 < a.L 0 →
      ∀ (p : Outer.Prediction a T) (v : Family a T) (j : ℕ) (hT : 0 ≤ T)
        (A : C(a.space × Icc 0 T,Mat)) (hA : ∀ z, traceless (A z))
        (r : Radius a T) (t₀ : Icc 0 T) (ρ L : ℝ≥0) (x : a.space)
        (U : ℝ → Mat) (δ : Icc 0 T → ℕ → ℝ),
      let h₀ : 0 < a.α := he ▸ hα
      let h₁ : a.α < 1 := he ▸ h1
      let F := p.frame v j h₀ h₁ hd hT x
      let H := Scales.H (a.L 0) (j+1)
      let Q := PredictionRate.predicted F (TimeChange.speed a.α H T F.g) U
      p.Tests v j h₀ h₁ hd x →
      a.amplitude x (j+1) = StripMap.imageAmplitude a j (p.stretch v j h₀ h₁ hd hT x) →
      (∀ t : Icc 0 T, U t = A (x,t)) →
      (∀ t, γ * δ t (j+1) = r.val (x,t)) →
      (∀ t i, i ≤ j+1 → 0 < δ t i) → (∀ t, γ * δ t 0 < π/2) →
      (∀ t i, i < j+1 → δ t (i+1) ≤ δ t i) →
      (∀ t i, i ≤ j+1 → a.amplitude x i * (δ t i)^(-a.α) ≤ 2 * Scales.H (a.L 0) i) →
      (∀ t i, i ≤ j+1 → ∀ z, Kernel.radius z < 2*(γ*δ t i) → v.strip i (x,t) z = 1) →
      H^2 * ℓ ^ (5/4 : ℝ) ≤ L →
      (1/2:ℝ) * exp (-((ℓ ^ (5/4 : ℝ)) ^ (1/10 : ℝ))) ≤ ρ →
      (∀ s ∈ Icc t₀.val T, ∀ t ∈ Icc t₀.val T,
        ‖Q s-Q t‖ ≤ B*H^2*((ℓ ^ (5/4 : ℝ))⁻¹)^78*|s-t|) →
      (∀ i k t, |entry (StripMatrix.matrix v (j+1) r (x,t)) i k -
        entry (ComparisonDerivative.predicted
          (fderiv ℝ (Synthesis.velocity a.α (v.centeredSum j (x,t))) 0)
          (F.e t) (a.amplitude x (j+1) * (F.δ (a.width j) t)^(-a.α))
          (A (x,t))) i k| ≤ 2 * exp (-(α^2 / 200) * ℓ ^ (1/2 : ℝ))) →
      (p.successor v j h₀ h₁ hd hT H A hA r t₀ ρ L).Tests v (j+1) h₀ h₁ hd x := by
  filter_upwards [TorusAnnuli.eventually_tests hα h1 hγ hB,eventually_ge_atTop (1:ℝ)]
    with ℓ hb hℓ
  intro a T he hd hlarge hpos p v j hT A hA r t₀ ρ L x U δ h₀ h₁ F H Q hp ha hU
    hR hw hπ hmono hν hplat hlip htol hdiff hamp
  refine hb he hd hlarge hpos (p.successor v j h₀ h₁ hd hT H A hA r t₀ ρ L) δ hR hw hπ
    hmono hν hplat hlip htol ?_ ?_
  · exact predicted_rate p v j h₀ h₁ hd hT H A hA r t₀ ρ L x hB
      (Real.one_le_rpow hℓ (by norm_num : (0:ℝ) ≤ 5/4)) U hU hdiff
  · intro i k t
    rw [physical_entry p v j h₀ h₁ hd hT A hA r t₀ ρ L x hp ha i k t]
    exact hamp i k t

end Gsqg.PredictionTest

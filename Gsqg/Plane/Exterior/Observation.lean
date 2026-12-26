module

public import Gsqg.Plane.Exterior.Confinement
public import Gsqg.Plane.Exterior.TimeChart
public import Gsqg.Plane.Exterior.Slope

/-!
# Bounds for the observed field from one exterior component

The constants are chosen before the trial family. The temporal estimate uses
the map between two actual observation times, including the time faces.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace Gsqg.Plane.Exterior
open Local

variable {α R ε T m l D t : ℝ} {v Φ Ψ : Velocity} {g : Data}

/-- Spatial derivative estimates for a single transported component. -/
def SpatialEstimate (α C : ℝ) : Prop :=
  ∀ {R ε T D m l : ℝ} {v Φ Ψ : Velocity} {g : Data},
    Window α R ε D T → Core.Motion T v Φ Ψ → Size R m l g → m^(1-α)*l^α ≤ ε →
    (∀ r ∈ Icc 0 T, ∀ z, ‖v r z‖ ≤ D * (R + ‖z‖)) →
    ∀ {t}, t ∈ Icc 0 T → Slope g Ψ t (16*l) →
    ∀ z : Point, ‖z‖ ≤ 2 →
      ContDiffAt ℝ ∞ (inc α (shifted g Ψ t)) z ∧
      ∀ n : ℕ, 0 < n →
        ‖iteratedFDeriv ℝ n (inc α (shifted g Ψ t)) z‖ ≤
          C^(n+1) * n.factorial * (loss α * ε)

theorem exists_spatial (ha : 0 < α) (hu : α < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ SpatialEstimate α C := by
  obtain ⟨A,hA,hk⟩ := exists_interior_bound ha hu
  refine ⟨2*A, by linarith, ?_⟩
  intro R ε T D m l v Φ Ψ g w h hg hm hv t ht hl z hz
  have hp : 0 < 16*l := mul_pos (by norm_num) hg.lpos
  have hzero := hg.inner_zero h w.large w.positive.le ht w.small hv
  have hbound := hl.major (hg.bound_shifted Ψ t) hzero
  have hmeas := measurable_shifted h ht g
  have hz' : ‖L z‖ ≤ 4 := by linarith only [hz,norm_L_upper z]
  refine ⟨inChart_smooth (interior_smooth ha hu hg.mpos hp hmeas hbound hzero hz'),?_⟩
  intro n hn
  have he := hk hg.mpos hp hmeas hbound hzero n hn (L z) hz'
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  refine (inChart_iterated _ _ _).trans
    ((mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (2:ℝ)^n)).trans ?_)
  rw [mul_pow]
  have hsmall := enlarge_slope hg.lpos hm
  have hpow : (2:ℝ)^n ≤ 2^(n+1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
  calc
    _ ≤ A^(n+1) * n.factorial * (loss α * ε) * 2^n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall (by positivity)) (by positivity)
    _ ≤ A^(n+1) * n.factorial * (loss α * ε) * 2^(n+1) :=
      mul_le_mul_of_nonneg_left hpow (by have := loss_pos α; have := w.tolerance; positivity)
    _ = _ := by ring

/-- Variation of the actual matrix at the trajectory. -/
def TemporalEstimate (α B : ℝ) : Prop :=
  ∀ {R ε T D m l : ℝ} {v Φ Ψ : Velocity} {g : Data},
    Window α R ε D T → Core.Motion T v Φ Ψ →
    (∀ r ∈ Icc 0 T, MeasurePreserving (Ψ r)) →
    Size R m l g → m^(1-α)*l^α ≤ ε →
    (∀ r ∈ Icc 0 T, ∀ z, ‖v r z‖ ≤ D * (R + ‖z‖)) →
    ∀ {t s}, t ∈ Icc 0 T → s ∈ Icc 0 T →
      Slope g Ψ t (16*l) → Slope g Ψ s (16*l) →
      ‖fderiv ℝ (inc α (shifted g Ψ t)) 0 - fderiv ℝ (inc α (shifted g Ψ s)) 0‖ ≤
        8 * B * D * loss α * ε * |t-s|

theorem exists_temporal (ha : 0 < α) (hu : α < 1) :
    ∃ B : ℝ, 1 ≤ B ∧ TemporalEstimate α B := by
  obtain ⟨B,hB,hc⟩ := exists_chart_slope_bound ha hu
  refine ⟨B,hB,?_⟩
  intro R ε T D m l v Φ Ψ g w h hp hg hm hv t s ht hs hlt hls
  have hl : 0 < 16*l := mul_pos (by norm_num) hg.lpos
  have hzt := hg.inner_zero h w.large w.positive.le ht w.small hv
  have hzs := hg.inner_zero h w.large w.positive.le hs w.small hv
  have hbt := hlt.major (hg.bound_shifted Ψ t) hzt
  have hbs := hls.major (hg.bound_shifted Ψ s) hzs
  have hD := w.positive
  have hδ : 0 ≤ 8*D*|t-s| := by positivity
  have hb : 0 < B := zero_lt_one.trans_le hB
  refine (hc hg.mpos hl hδ (relative_step hs ht hD.le w.small)
    (measurable_shifted h hs g) (measurable_shifted h ht g) hbs hbt hzs hzt
    (between_preserving h (hp s hs) ht) (shifted_between h ht g s)
    (hg.displacement h w.radius hD.le hs ht w.small hv)).trans ?_
  exact (mul_le_mul_of_nonneg_left (enlarge_slope hg.lpos hm)
    (mul_nonneg hb.le hδ)).trans_eq (by ring)

end Gsqg.Plane.Exterior

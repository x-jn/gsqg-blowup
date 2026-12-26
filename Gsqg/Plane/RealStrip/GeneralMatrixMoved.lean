module

public import Gsqg.Plane.RealStrip.GeneralMatrixMovedCore
public import Gsqg.Plane.RealStrip.SampleKernel

@[expose] public section

/-!
# Uniform S4 at every allowed moving point

The constants for the terminal interval are chosen before the pre-wave
bounds and independently of all four data paths and of the offset.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.GeneralMatrixMoved

open Set Filter

theorem uniform {α : ℝ} (hα : 0 < α) (h1 : α < 1) {cA CA : ℝ}
    (hc : 0 < cA) (hC : cA ≤ CA) :
    ∃ cB CB : ℝ, 0 < cB ∧ cB ≤ cA ∧ CA ≤ CB ∧
    ∀ C : ℕ → ℝ, ∃ D : ℕ → ℝ, (∀ n, C n ≤ D n) ∧
    ∀ᶠ l in atTop, ∀ {P : Weighted.Front} {d T S f : ℝ} {ν : ℝ → ℝ} {W : Path},
      0 < d → GeneralMatrix.Result P α d l T S f cA CA C ν W →
      ∀ a : Offset T l, Sampled P α d l T S f cB CB D ν W a := by
  obtain ⟨D,hD,hs⟩ := Sample.spatial hα h1
  obtain ⟨J,_,hm⟩ := Sample.moving hα h1
  obtain ⟨K,hK,h⟩ := rapid
  refine ⟨cA/2,max (2*CA) (J*(CA+1)),by positivity,by linarith,
    le_trans (by linarith : CA ≤ 2*CA) (le_max_left _ _),?_⟩
  intro C
  refine ⟨fun n => C n + D * K n,
    fun n => le_add_of_nonneg_right (mul_pos hD (hK n)).le,?_⟩
  filter_upwards [small_eventually hc hD] with l hl
  intro P d T S f ν W hd hW a
  exact shift hW a hd hc hC hD hs hm hl (h l hl.scale)

end Gsqg.Plane.RealStrip.GeneralMatrixMoved

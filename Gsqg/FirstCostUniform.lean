module

public import Gsqg.FirstActualBundle

@[expose] public section

/-!
# Fixed-scale bounds in Proposition 5.13(iii)

Use the entire permitted support band for the solver. For each scale,
choose its exponential rate from a finite list, taking the smallest
available rate. Every prescribed positive decay rate eventually dominates
the selected one. Thus the sequence of initial jet bounds is chosen
before both exterior parameters.
-/

noncomputable section
open Set Filter
open scoped Gsqg.GraphFront Topology

namespace Gsqg

open FirstRemainder (Scale)
open ExteriorRescaling (CellSource)

/-- The same problem accepts all faster decays and all narrower support bands. -/
theorem FirstNonlinear.Parameters.Allowed.mono
    {s : Scale} {q : C(s.I,CellSource)} {γ γ' c₁ c₂ : ℝ}
    (h : FirstNonlinear.Parameters.Allowed s.L s.l γ c₁ s.m q)
    (hg : γ ≤ γ') (hc : c₂ ≤ c₁) :
    FirstNonlinear.Parameters.Allowed s.L s.l γ' c₂ s.m q := by
  have hd : 0 ≤ s.l / s.m := div_nonneg s.weight.le (Nat.cast_nonneg _)
  refine ⟨h.continuous,h.symmetric,fun t => ?_⟩
  filter_upwards [h.control t] with z hz
  exact ⟨hz.1.trans (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right hc s.pos.le))),
    fun hne => (hz.2 hne).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hg (by norm_num)) hd)⟩

namespace FirstCostUniform

open Weighted (Front)
open CriticalBand (Thin)
open CriticalWindow (critical)
open FirstSolved (Bundle)
open FirstTowerRate (Branch)
open WaveAssembly (seed)
open WaveCone (Frozen)
open WaveHigh (Series)
open StripWave (mu)

set_option maxRecDepth 9000
set_option maxHeartbeats 1400000

/-- The predicate may include the full construction, with its prescribed
frequency, grid and all the bounds on the same witness. No monotonicity of
the threshold or of the resulting costs is needed. -/
theorem diagonal {P : ℝ → ℝ → (ℕ → ℝ) → Prop}
    (h : ∀ c > (0:ℝ), ∀ᶠ L in atTop, ∃ B, P c L B) :
    ∃ cost : ℝ → ℕ → ℝ, ∀ c₁ > (0:ℝ), ∀ᶠ L in atTop,
      ∃ c₂ > (0:ℝ), c₂ ≤ c₁ ∧ P c₂ L (cost L) := by
  classical
  let r (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  let good (L : ℝ) (n : ℕ) := ∃ B, P (r n) L B
  let index (L : ℝ) := Nat.findGreatest (good L) ⌊L⌋₊
  let cost (L : ℝ) : ℕ → ℝ := if hL : good L (index L) then hL.choose else 0
  refine ⟨cost,fun c₁ hc => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hc
  filter_upwards [h (r n) (hr n), eventually_ge_atTop (n:ℝ)] with L hg hL
  have hfloor : n ≤ ⌊L⌋₊ := Nat.le_floor hL
  have hsel : good L (index L) := Nat.findGreatest_spec (P := good L) hfloor hg
  have hi : n ≤ index L := Nat.le_findGreatest (P := good L) hfloor hg
  refine ⟨r (index L),hr _,le_trans ?_ hn.le,?_⟩
  · exact one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (by exact_mod_cast hi : (n:ℝ) ≤ index L) _)
  · simp only [cost,dite_eq_left hsel]
    exact hsel.choose_spec

variable {α : ℝ}

/-- A single jet bound for each scale and order, chosen before the
requested exponential rate. The actual support can be narrowed by
`FirstNonlinear.Parameters.Allowed.mono`. -/
theorem uniform (ha : 0 < α) (h1 : α < 1) :
    ∃ ε > 0, ∃ Z > 0, ∀ F : Front, ∀ hf : Thin α F, F.ε ≤ ε →
    ∃ he : F.ε ≤ 1/10, ∃ C > 0, ∃ U > 0, ∃ D > 0,
    ∀ a c A, ∀ R : Branch ha h1 hf a c A, ∃ cost : ℝ → ℕ → ℝ,
    ∀ c₁ > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∃ c₂ > (0:ℝ), c₂ ≤ c₁ ∧
      ∃ s : Scale, s.L = L ∧ s.l = R.frequency (mu L) ∧
        s.m = FirstScale.waveCount α L ∧
        s.l ∈ Icc (3/4 * critical ha h1 hf 0) (critical ha h1 hf 0) ∧
        WeightedBlock.m F (Dispersion.input ha h1 le_rfl s.l) < 0 ∧
        WaveSpectrum.rate F ha h1 s.l = s.μ ∧
        ∃ k g z, ∃ v : Frozen F ha h1 s.l s.μ k g z,
          ∃ V : Series F he ha h1 s.l s.μ s.weight.le (seed v 0),
            ∃ r : Bundle s ha h1 hf he C Z U D (1/16) c₂ V, r.cost = cost L := by
  obtain ⟨ε,hε,Z,hZ,h⟩ := FirstActualBundle.uniform ha h1
  refine ⟨ε,hε,Z,hZ,?_⟩
  intro F hf hF
  obtain ⟨he,C,hC,U,hU,D,hD,hb⟩ := h F hf hF
  refine ⟨he,C,hC,U,hU,D,hD,?_⟩
  intro a c A R
  let P := fun c₂ L cost =>
    ∃ s : Scale, s.L = L ∧ s.l = R.frequency (mu L) ∧
      s.m = FirstScale.waveCount α L ∧
      s.l ∈ Icc (3/4 * critical ha h1 hf 0) (critical ha h1 hf 0) ∧
      WeightedBlock.m F (Dispersion.input ha h1 le_rfl s.l) < 0 ∧
      WaveSpectrum.rate F ha h1 s.l = s.μ ∧
      ∃ k g z, ∃ v : Frozen F ha h1 s.l s.μ k g z,
        ∃ V : Series F he ha h1 s.l s.μ s.weight.le (seed v 0),
          ∃ r : Bundle s ha h1 hf he C Z U D (1/16) c₂ V, r.cost = cost
  apply diagonal (P := P)
  intro c₂ hc₂
  filter_upwards [hb a c A R c₂ hc₂] with L hL
  obtain ⟨s,hs,hl,hm,hi,hn,hr,k,g,z,v,hv⟩ := hL
  obtain ⟨V,⟨r⟩⟩ := hv (1/16) le_rfl
  exact ⟨r.cost,s,hs,hl,hm,hi,hn,hr,k,g,z,v,V,r,rfl⟩

end FirstCostUniform
end Gsqg

module

public import Gsqg.EvolutionBudget
public import Gsqg.EvolutionDifference
public import Gsqg.EvolutionDuhamel

@[expose] public section

/-!
# The three physical estimates of Lemma 4.4

The coefficient of the source estimate and the coefficient of the
perturbation are chosen before the front and before choosing scales.
The interval for the difference estimate is twice as long as the interval
for integration. The proof uses the monotonicity clause in (Λ1) and
(Λ2), so there is no need to differentiate the time-dependent coefficients.
-/

noncomputable section
open Set Filter

namespace Gsqg.EvolutionComparison

open Weighted WeightedBlock WeightedConjugacy WeightedGroup
open CriticalBand CriticalWindow Dispersion SpectralBounds
open EvolutionFrozen GraphEnergy

variable {α Z M k L l T h Q τ c ε μ c₀ B : ℝ}
variable {F : Front} {P : Data} {A : ℝ → Pair F →L[ℝ] Pair F}

/-- The three estimates for the same operator. The strict comparison
h < κτ is used in `solution`; equality therefore uses the forward formula. -/
structure Bounds (F : Front) (P : Data) (τ Q h T c ε : ℝ)
    (A : ℝ → Pair F →L[ℝ] Pair F) : Prop where
  coeff : 0 ≤ c
  duration : 3*T ≤ c
  cap : c ≤ Q
  err : 0 ≤ ε
  small : c*ε ≤ 1/4
  unstable : h < P.κ * τ → RealPair F P τ (modes F P)
  frozen : ∀ r₀ > 0, ∀ N ≥ 0, ∀ G : ℝ → Pair F, Source P.κ h r₀ T N G →
    ∀ t ∈ Icc (-T) 0,
      ‖solution F P (modes F P) τ h T G t‖ ≤ c/4*N*radius h r₀ t
  diff : ∀ t ∈ Icc (-(2*T)) 0, ∀ v : Pair F,
    starNorm P.κ ((A t - (block F P).restrictScalars ℝ) v) ≤ ε * ‖v‖
  group : P.κ * τ ≤ h → ∀ t ∈ Icc 0 T, ‖S F P t‖ ≤ Q * Real.exp (h*t)

theorem Bounds.late (w : Bounds F P τ Q h T c ε A) (hT : 0 ≤ T) :
    ∀ t ∈ Icc (-T) 0, ∀ v : Pair F,
      starNorm P.κ ((A t - (block F P).restrictScalars ℝ) v) ≤ ε * ‖v‖ :=
  fun t ht => w.diff t ⟨by linarith only [hT,ht.1],ht.2⟩

theorem Bounds.terminal {r₀ N : ℝ} {G : ℝ → Pair F}
    (w : Bounds F P τ Q h T c ε A) (hτ : h < P.κ * τ) (hh : 0 ≤ h)
    (hG : Source P.κ h r₀ T N G) (hT : 0 ≤ T) :
    WeightedProjection.proj F (modes F P) τ (solution F P (modes F P) τ h T G 0) = 0 :=
  solution_terminal hτ hh (w.unstable hτ) hG hT

/-- The two budgets in (ev:ck) dominate three times the length of J. -/
theorem duration_le (hZ : 0 < Z) (hl : 0 < l) (hz : 3 ≤ Z*l) (hL : 1 ≤ L)
    (hμ : 0 < μ) (hμ' : μ ≤ 1) (hc : c₀ ≤ 1) (k : ℝ) :
    3 * (c₀*L/(l*μ)) ≤ budget Z k μ L := by
  have hp := zero_lt_one.trans_le hL
  calc
    _ ≤ 3 * (L/(l*μ)) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_of_le_one_left hp.le hc) (by positivity)) (by norm_num)
    _ ≤ Z * L / μ := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hμ]
      linarith only [mul_le_mul_of_nonneg_right hz (mul_pos hp hμ).le]
    _ ≤ _ := by
      unfold budget
      split
      · exact div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left (le_self_pow₀ hL (by norm_num)) hZ.le) (by positivity)
          (by rw [sq]; exact mul_le_of_le_one_right hμ.le hμ')
      · have hs : √μ ≤ 1 := (Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using hμ'⟩)
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_of_le_one_right hμ.le hs)

theorem budget_scale (hZ : 0 < Z) :
    ∀ᶠ L : ℝ in atTop, ∀ k : ℝ, budget Z k (L^40)⁻¹ L ≤ scaleQ L := by
  filter_upwards [eventually_ge_atTop Z,eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 83)] with L hZ' hL hl
  intro k
  have hp := zero_lt_one.trans_le hL
  calc
    _ ≤ Z * L^82 := budget_cap hZ hL k
    _ ≤ L * L^82 := mul_le_mul_of_nonneg_right hZ' (by positivity)
    _ = L^83 := by ring
    _ ≤ scaleQ L := by
      rw [scaleQ, ← Real.log_le_log_iff (by positivity) (Real.exp_pos _),
        Real.log_pow, Real.log_exp]
      push_cast
      nlinarith

variable (ha : 0 < α) (h1 : α < 1) (ht : Thin α F)

/-- A strict crossing implies a genuine mode of the same physical block. -/
theorem strict_mode {x : ℝ} (hb : 0 ≤ B) (hh : 0 ≤ h) :
    let P := input ha h1 hb x
    let τ := branchRate ha h1 ht hb x
    h < P.κ * τ → RealPair F P τ (modes F P) := by
  intro P τ hτ
  have hpos : 0 < τ := pos_of_mul_pos_right (hh.trans_lt hτ) P.hk.le
  have hx : x ∈ Ioo 0 (critical ha h1 ht B) := by
    by_contra hx'
    have hz : τ = 0 := ite_eq_right hx'
    exact hpos.ne' hz
  have he : τ = √(square F P) := ite_eq_left hx
  obtain ⟨_,_,_,_,hu⟩ := uniform_bounds ha h1
  have hn := (critical_spec ha h1 ht hb).left x hx
  rw [he]
  exact (front_root (hu F (ht.small ha h1) (regime ha h1 hb x) rfl) hn).2.2.2

/-- Uniform statement at a single scale. The comparison shear may vary
independently in [0,b(0)], even if b(0) is zero. -/
def AtScale (Z M L l : ℝ) : Prop :=
  let μ := (L^40)⁻¹
  ∀ k ∈ Ioc 0 (7/2:ℝ), ∀ c₀ ∈ Ioc 0 (1:ℝ),
    let T := c₀*L/(l*μ)
    ∀ lam b : ℝ → ℝ, lam 0 = l →
      AntitoneOn lam (Icc (-(2*T)) 0) →
      (∀ t ∈ Icc (-(2*T)) 0, 0 ≤ b t) →
      (∀ t ∈ Icc (-(2*T)) 0, |lam t - l| + b t ≤ shearCap L) →
      ∀ B, ∀ hB : B ∈ Icc 0 (b 0),
        Bounds F (input ha h1 hB.1 (l*k)) (branchRate ha h1 ht hB.1 (l*k))
          (scaleQ L) (l*μ) T (budget Z k μ L) (M * shearCap L)
          (fun t => generator F ha h1 (lam t*k) (b t))

/-- Part (i), and part (iii) on the forward side, for any comparison
shear up to Q^(-1/2). This includes the first strip. -/
theorem AtScale.constant {ha : 0 < α} {h1 : α < 1} {ht : Thin α F}
    (w : AtScale ha h1 ht Z M L l) (hk : k ∈ Ioc 0 (7/2))
    (hc : c₀ ∈ Ioc 0 1) (hb : 0 ≤ B) (hb' : B ≤ shearCap L) :
    let μ := (L^40)⁻¹
    let T := c₀*L/(l*μ)
    Bounds F (input ha h1 hb (l*k)) (branchRate ha h1 ht hb (l*k))
      (scaleQ L) (l*μ) T (budget Z k μ L) (M * shearCap L)
      (fun _ => generator F ha h1 (l*k) B) :=
  w k hk c₀ hc (fun _ => l) (fun _ => B) rfl
    (fun _ _ _ _ _ => le_rfl) (fun _ _ => hb)
    (fun _ _ => by simpa using hb') B ⟨hb,le_rfl⟩

/-- Lemma (ev:frozen), with the actual spectral selector of Lemma 2.11.
Z and M are independent of the front thickness and of all time scales.
In part (iii) the exponent of Q is 1, uniformly all the way down to k > 0. -/
theorem physical :
    ∃ e > 0, e ≤ 1/4 ∧ ∃ Z > 0, ∃ M > 0,
      ∀ F : Front, ∀ ht : Thin α F, F.ε ≤ e →
        ∀ κ₂ c C, ∀ D : RateData α κ₂ (critical ha h1 ht 0) c C
          (branchRate ha h1 ht (le_refl 0)),
          ∀ᶠ L : ℝ in atTop, AtScale ha h1 ht Z M L (D.frequency ((L^40)⁻¹)) := by
  obtain ⟨e,he,he',Z,hZ,h⟩ := physical_frozen_uniform ha h1
  obtain ⟨a,hap,ha'⟩ := WeightedStable.threshold_floor ha h1
  obtain ⟨R,hR,hhigh⟩ := high_scale ha h1
  let d := 3/4*a
  have hd : 0 < d := by unfold d; positivity
  let M := EvolutionDifference.cost α ((R+1)*(7/2)) / min 1 d
  have hM : 0 < M := EvolutionDifference.interval_cost_pos h1 hd hR.le
  refine ⟨e,he,he',Z,hZ,M,hM,?_⟩
  intro F ht hF κ₂ c C D
  have hlow := ha' F ht 0 ⟨le_rfl,zero_le_one⟩
  have hhigh' := critical_le ha h1 ht (le_refl 0) hR (hhigh R le_rfl)
  filter_upwards [h F ht hF κ₂ c C D, D.scaled_frequency, eventually_ge_atTop (1:ℝ),
    budget_scale hZ, budget_small hZ hM.le] with L hw hf hL hcap hsmall
  let μ := (L^40)⁻¹
  let l := D.frequency μ
  have hl : l ∈ Icc d R :=
    ⟨(mul_le_mul_of_nonneg_left hlow (by norm_num : (0:ℝ) ≤ 3/4)).trans hf.2.2.1,
      hf.2.2.2.1.le.trans hhigh'⟩
  have hl' : 0 < l := hd.trans_le hl.1
  have hμ : 0 < μ := by have := hf.1; unfold μ; positivity
  have hμ' : μ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL)
  dsimp only [AtScale]
  intro k hk c₀ hc
  let T := c₀*L/(l*μ)
  have hT : 0 ≤ 2*T := by have := hc.1; have := hf.1; unfold T; positivity
  have hz : 0 ∈ Icc (-(2*T)) (0:ℝ) := ⟨neg_nonpos.mpr hT,le_rfl⟩
  intro lam b hlam hm hb hs B hB
  have hcap' : B ≤ shearCap L := hB.2.trans (by simpa [hlam] using hs 0 hz)
  obtain ⟨hi,hg⟩ := hw.2 B hB.1 hcap' k hk c₀ hc
  have hx := mul_pos hl' hk.1
  have hκ : (input ha h1 hB.1 (l*k)).κ = l*k := ite_eq_left hx
  refine ⟨(budget_pos hZ hf.1 hμ k).le, duration_le hZ hl' hw.1 hL hμ hμ' hc.2 k,
    hcap k, mul_nonneg hM.le (by unfold shearCap; positivity), hsmall k,
    strict_mode ha h1 ht hB.1 (mul_pos hl' hμ).le, ?_, ?_, ?_⟩
  · intro r₀ hr N hN G hG
    rw [hκ] at hG
    exact hi r₀ hr N hN G hG
  · have hl₀ : lam 0 ∈ Icc d R := hlam.symm ▸ hl
    have hdiff := EvolutionDifference.interval_block F ha h1 hT hk hd hl₀
      (shearCap_le L) hb (fun _ hu => hm hu hz hu.2)
      (fun t hu => by rw [hlam]; exact hs t hu) hB
    rw [hlam] at hdiff
    exact hdiff
  · intro hle
    rw [hκ] at hle
    exact hg hle

/-- Existence version with both the front and the rate data constructed. -/
theorem realized :
    ∃ Z > 0, ∃ M > 0, ∃ F : Front, ∃ ht : Thin α F,
      ∃ κ₂ c C, ∃ D : RateData α κ₂ (critical ha h1 ht 0) c C
        (branchRate ha h1 ht (le_refl 0)),
        ∀ᶠ L : ℝ in atTop, AtScale ha h1 ht Z M L (D.frequency ((L^40)⁻¹)) := by
  obtain ⟨_,he,_,Z,hZ,M,hM,h⟩ := physical ha h1
  obtain ⟨F,ht,hF,κ₂,c,C,D⟩ := physical_inputs ha h1 he
  exact ⟨Z,hZ,M,hM,F,ht,κ₂,c,C,D,h F ht hF κ₂ c C D⟩

end Gsqg.EvolutionComparison

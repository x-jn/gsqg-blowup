module

public import Gsqg.GeneratorLipschitz

@[expose] public section

/-!
# The odd and even contributions to the source norm in (ev:star)

The inverse frozen frequency in the first coordinate cancels against
the moving frequency. The second coordinate retains a full power of k
when k is small. Both graph norms below use the two bands.
-/

noncomputable section
open MeasureTheory Set Filter
open Gsqg.Weighted (Front W Pair H μ ν energy energy_formula weighted_norm mulProfile)
open Gsqg.WeightedConjugacy (change)
open Gsqg.EvolutionFrozen (starNorm scaleQ shearCap)

namespace Gsqg.GeneratorStar

variable {F : Front} {k l A lam : ℝ}

theorem operator (hk : k ∈ Ioc 0 (7/2)) (hl : 0 < l) (hA : l ≤ A)
    (ht : 0 ≤ lam) (hu : lam ≤ 2*l) (X : Pair F) :
    starNorm (l*k) ((Complex.I * (↑(lam*k) : ℂ)) • X) ≤
      (7*A+2) * (‖X.fst‖ + min 1 k * ‖X.snd‖) := by
  have hA' := hl.trans_le hA
  have hk' := hk.1
  have hb : lam*k ≤ 7*A :=
    calc
      lam*k ≤ 2*A*(7/2) :=
        mul_le_mul (hu.trans (by linarith)) hk.2 hk'.le (by positivity)
      _ = 7*A := by ring
  have ho : (1 + (l*k)⁻¹) * (lam*k) ≤ 7*A+2 := by
    rw [add_mul,one_mul,← div_eq_inv_mul]
    exact add_le_add hb ((div_le_iff₀ (by positivity)).mpr
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hu hk'.le))
  have he : lam*k ≤ (7*A+2)*min 1 k := by
    rcases le_total 1 k with h|h
    · rw [min_eq_left h,mul_one]
      exact hb.trans (by linarith)
    rw [min_eq_right h]
    exact mul_le_mul_of_nonneg_right (by linarith) hk'.le
  let z : ℂ := Complex.I * (↑(lam*k) : ℂ)
  change (1 + (l*k)⁻¹) * ‖z • X.fst‖ + ‖z • X.snd‖ ≤ _
  have hz : ‖z‖ = lam*k := by
    unfold z
    rw [
      norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  rw [norm_smul,norm_smul,hz,← mul_assoc,mul_add (7*A+2),← mul_assoc (7*A+2)]
  exact add_le_add (mul_le_mul_of_nonneg_right ho (norm_nonneg _))
    (mul_le_mul_of_nonneg_right he (norm_nonneg _))

def odd (N : W F) (y : ℝ) := (N y - N (-y))/2
def even (N : W F) (y : ℝ) := (N y + N (-y))/2

/-- Full weighted graph norm in the convention of (ev:graphf). -/
def size (F : Front) (g : ℝ → ℂ) :=
  Real.sqrt (∫ y, ‖mulProfile F g y‖^2 ∂ν F)

theorem raw_parts (N : W F) :
    let X := (change F).symm N
    MemLp (mulProfile F (odd N)) 2 (ν F) ∧ MemLp (mulProfile F (even N)) 2 (ν F) ∧
    size F (odd N) = Real.sqrt 2 * ‖X.fst‖ ∧
    size F (even N) = Real.sqrt 2 * ‖X.snd‖ := by
  intro X
  let P : Pair F := WithLp.toLp 2 (X.fst,0)
  let R : Pair F := WithLp.toLp 2 (0,X.snd)
  have ho : ∀ᵐ y ∂ν F, energy F P y = odd N y := by
    rw [Weighted.ae_split]
    constructor
    · filter_upwards [(energy_formula F P).1,GeneratorLipschitz.coordinates F N,
        Lp.coeFn_zero ℂ 2 (μ F),Weighted.ae_pos F] with y hy hx hz hp
      have hn := Complex.ofReal_ne_zero.mpr hp.2.ne'
      rw [hy]
      change (X.fst y + (0:H F) y)/_ = _
      rw [hz,Pi.zero_apply,add_zero,hx.1]
      exact mul_div_cancel_left₀ _ hn
    · filter_upwards [(energy_formula F P).2,GeneratorLipschitz.coordinates F N,
        Lp.coeFn_zero ℂ 2 (μ F),Weighted.ae_pos F] with y hy hx hz hp
      have hn := Complex.ofReal_ne_zero.mpr hp.2.ne'
      rw [hy]
      change ((0:H F) y - X.fst y)/_ = _
      rw [hz,Pi.zero_apply,zero_sub,hx.1,neg_div,mul_div_cancel_left₀ _ hn,odd,neg_neg]
      ring
  have he : ∀ᵐ y ∂ν F, energy F R y = even N y := by
    rw [Weighted.ae_split]
    constructor
    · filter_upwards [(energy_formula F R).1,GeneratorLipschitz.coordinates F N,
        Lp.coeFn_zero ℂ 2 (μ F),Weighted.ae_pos F] with y hy hx hz hp
      have hn := Complex.ofReal_ne_zero.mpr hp.2.ne'
      rw [hy]
      change ((0:H F) y + X.snd y)/_ = _
      rw [hz,Pi.zero_apply,zero_add,hx.2]
      exact mul_div_cancel_left₀ _ hn
    · filter_upwards [(energy_formula F R).2,GeneratorLipschitz.coordinates F N,
        Lp.coeFn_zero ℂ 2 (μ F),Weighted.ae_pos F] with y hy hx hz hp
      have hn := Complex.ofReal_ne_zero.mpr hp.2.ne'
      rw [hy]
      change (X.snd y - (0:H F) y)/_ = _
      rw [hz,Pi.zero_apply,sub_zero,hx.2,mul_div_cancel_left₀ _ hn,even,neg_neg,add_comm]
  have hm {g : ℝ → ℂ} {Z : Pair F} (h : ∀ᵐ y ∂ν F, energy F Z y = g y) :
      MemLp (mulProfile F g) 2 (ν F) := by
    apply ((Weighted.weighted_mem_iff F (Lp.stronglyMeasurable (energy F Z)).measurable).mp
      (Lp.memLp (energy F Z))).ae_eq
    filter_upwards [h] with y hy
    simp only [mulProfile,hy]
  refine ⟨hm ho,hm he,?_⟩
  have hs {g : ℝ → ℂ} {Z : Pair F} (h : ∀ᵐ y ∂ν F, energy F Z y = g y) :
      size F g = Real.sqrt 2 * ‖Z‖ := by
    rw [← Weighted.energy_norm,← Real.sqrt_sq (norm_nonneg (energy F Z)),
      weighted_norm,size]
    apply congrArg Real.sqrt
    apply integral_congr_ae
    filter_upwards [h] with y hy
    simp only [mulProfile,hy]
  rw [hs ho,hs he]
  have hP : ‖P‖ = ‖X.fst‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),WithLp.prod_norm_sq_eq_of_L2]
    simp [P]
  have hR : ‖R‖ = ‖X.snd‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),WithLp.prod_norm_sq_eq_of_L2]
    simp [R]
  exact ⟨congrArg _ hP,congrArg _ hR⟩

theorem parts (N : W F) :
    let X := (change F).symm N
    size F (odd N) = Real.sqrt 2 * ‖X.fst‖ ∧
    size F (even N) = Real.sqrt 2 * ‖X.snd‖ :=
  (raw_parts N).2.2

theorem source (hk : k ∈ Ioc 0 (7/2)) (hl : 0 < l) (hA : l ≤ A)
    (ht : 0 ≤ lam) (hu : lam ≤ 2*l) (N : W F) :
    starNorm (l*k) ((Complex.I * (↑(lam*k) : ℂ)) • (change F).symm N) ≤
      (7*A+2) * (size F (odd N) + min 1 k * size F (even N)) := by
  have hA' := hl.trans_le hA
  have hk' := hk.1
  have he : 1 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  rw [(parts N).1,(parts N).2]
  exact (operator hk hl hA ht hu _).trans (mul_le_mul_of_nonneg_left
    (add_le_add (le_mul_of_one_le_left (norm_nonneg _) he)
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (norm_nonneg _) he)
        (by positivity))) (by positivity))

open EvolutionPhysical (Slab)
open CriticalBand CriticalWindow Dispersion SpectralBounds EvolutionFrozen

/-- The upper constant precedes the width, the branch, the scale, the slab
and the source. No lower cutoff for k enters the estimate. -/
theorem physical {α : ℝ} (ha : 0 < α) (h1 : α < 1) :
    ∃ C > 0, ∀ F : Front, ∀ ht : Thin α F,
      ∀ κ₂ c D, ∀ r : RateData α κ₂ (critical ha h1 ht 0) c D
        (branchRate ha h1 ht (le_refl 0)),
      ∀ᶠ L : ℝ in atTop, let l := r.frequency ((L^40)⁻¹)
        ∀ a T Λ, ∀ lam B : ℝ → ℝ, Slab a T (scaleQ L) Λ l lam B →
        ∀ t ∈ Icc (-T) 0, ∀ k ∈ Ioc 0 (7/2 : ℝ), ∀ N : W F,
          starNorm (l*k) ((Complex.I * (↑(lam t*k) : ℂ)) • (change F).symm N) ≤
            C * (size F (odd N) + min 1 k * size F (even N)) := by
  obtain ⟨d,hd,hfloor⟩ := WeightedStable.threshold_floor ha h1
  obtain ⟨A,hA,hhigh⟩ := high_scale ha h1
  refine ⟨7*A+2,by positivity,?_⟩
  intro F ht κ₂ c D r
  have hlo := hfloor F ht 0 ⟨le_rfl,zero_le_one⟩
  have hhi := critical_le ha h1 ht (le_refl 0) hA (hhigh A le_rfl)
  have hcap : ∀ᶠ L : ℝ in atTop, shearCap L ≤ 3/4*d :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/2)).comp EvolutionPhysical.tendsto_scale).eventually
      (ge_mem_nhds (show 0 < 3/4*d by positivity))
  filter_upwards [r.scaled_frequency,hcap] with L hf hc
  intro l a T Λ lam B w t hst k hk N
  have hl : 3/4*d ≤ l :=
    (mul_le_mul_of_nonneg_left hlo (by norm_num : (0:ℝ) ≤ 3/4)).trans hf.2.2.1
  have hu : l ≤ A := hf.2.2.2.1.le.trans hhi
  have hsl := w.join_late hst
  have hst' : t ∈ Icc a 0 := ⟨w.start.le.trans hsl.1,hsl.2⟩
  have hb := w.nonnegative t hst'
  have ht' := w.late t hsl
  have he : |lam t-l| ≤ l :=
    (le_add_of_nonneg_right hb).trans (ht'.trans (hc.trans hl))
  exact source hk w.frequency hu (by linarith [(abs_le.mp he).1])
    (by linarith [(abs_le.mp he).2]) N

end Gsqg.GeneratorStar

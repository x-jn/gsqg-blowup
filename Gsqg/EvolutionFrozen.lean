module

public import Gsqg.WeightedGroup
public import Gsqg.CriticalWindow

@[expose] public section

/-!
# Frozen comparison on the final interval in Lemma 4.4

The star norm is asymmetric. Multiplying the first component estimate
by the frozen frequency removes the apparent loss at zero in the
growing and decaying projections. The other loss is determined by the
distance to the critical frequency.
-/

noncomputable section
open MeasureTheory Set Filter

namespace Gsqg.EvolutionFrozen

open Weighted WeightedBlock WeightedProjection ModeScale
open Dispersion CriticalBand

variable {F : Front} {P : Data} {p : H F × H F}
variable {α B κ R H₀ k μ l w d c C τ u D₁ D₂ : ℝ}

def starNorm (κ : ℝ) (G : Pair F) : ℝ := (1 + κ⁻¹) * ‖G.fst‖ + ‖G.snd‖

lemma norm_le_components (G : Pair F) : ‖G‖ ≤ ‖G.fst‖ + ‖G.snd‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  nlinarith only [mul_nonneg (norm_nonneg G.fst) (norm_nonneg G.snd)]

theorem norm_le_starNorm (hk : 0 < κ) (G : Pair F) : ‖G‖ ≤ starNorm κ G := by
  apply (norm_le_components G).trans
  exact add_le_add_left (le_mul_of_one_le_left (norm_nonneg _)
    (le_add_of_nonneg_right (inv_nonneg.mpr hk.le))) _

theorem starNorm_nonneg (hk : 0 < κ) (G : Pair F) : 0 ≤ starNorm κ G :=
  (norm_nonneg _).trans (norm_le_starNorm hk G)

/-- Estimate both projections using the two components of Lemma 2.8(v). -/
theorem proj_components (hp : ProjectionBounds F P p τ c C) (hu : |u| = τ) (G : Pair F) :
    ‖proj F p u G‖ ≤ cost c C / 2 *
      (‖G.fst‖ + Real.sqrt (θ P / |m F P|) * ‖G.snd‖ +
        (Real.sqrt (|m F P| / θ P) * ‖G.fst‖ + ‖G.snd‖)) := by
  let A := ((P.κ:ℂ)⁻¹) • G.fst
  let B := ((P.κ:ℂ)⁻¹) • G.snd
  have hk := P.hk
  have he : forcing F P.κ A B = G := by
    unfold forcing A B
    rw [smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hk.ne'),
      smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hk.ne')]
    rfl
  have h := hp.forced u hu A B
  dsimp only at h
  rw [he] at h
  obtain ⟨he',h₁,h₂⟩ := h
  have h₂' : ‖(proj F p u G).snd‖ = ‖coeff F p u G • ((τ : ℂ) • p.2)‖ := by
    rw [he']
    change ‖coeff F p u G • (Complex.I * (u:ℂ)) • p.2‖ = _
    rw [norm_smul,norm_smul,norm_smul,norm_smul,norm_mul,Complex.norm_I,one_mul,
      Complex.norm_real,Real.norm_eq_abs,hu,Complex.norm_real,← hu,Real.norm_eq_abs,abs_abs]
  refine (norm_le_components _).trans ?_
  rw [h₂']
  have h₁' : (proj F p u G).fst = coeff F p u G • p.1 := by rw [he']; rfl
  rw [h₁']
  apply (add_le_add h₁ h₂).trans
  unfold A B
  simp only [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hk.le]
  apply le_of_eq
  field_simp

/-- Two scalar estimates suffice for the star norm of the projector.
The weight w will be μ or √μ. -/
theorem proj_star (hp : ProjectionBounds F P p τ c C) (hu : |u| = τ)
    (hc : 0 < c) (hC : 0 < C) (hw : 0 < w) (hw1 : w ≤ 1)
    (h₁ : P.κ ^ 2 * |m F P| ≤ D₁ * θ P)
    (h₂ : w ^ 2 * θ P ≤ D₂ * |m F P|) (hm : m F P < 0) (G : Pair F) :
    w * ‖proj F p u G‖ ≤ cost c C / 2 * (1 + √D₁ + √D₂) * starNorm P.κ G := by
  have hk := P.hk
  have ht := θ_pos P
  have hn := abs_pos.mpr hm.ne
  have h₁' := Real.sqrt_le_sqrt ((div_le_iff₀ ht).mpr h₁)
  have h₂' := Real.sqrt_le_sqrt ((div_le_iff₀ hn).mpr h₂)
  rw [mul_div_assoc, Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hk.le] at h₁'
  rw [mul_div_assoc, Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hw.le] at h₂'
  have hA : P.κ⁻¹ * ‖G.fst‖ ≤ starNorm P.κ G := by
    unfold starNorm
    linarith only [norm_nonneg G.fst, norm_nonneg G.snd]
  have hB : ‖G.snd‖ ≤ starNorm P.κ G :=
    le_add_of_nonneg_left (by positivity)
  have hD : ‖G.fst‖ + ‖G.snd‖ ≤ starNorm P.κ G :=
    add_le_add_left (le_mul_of_one_le_left (norm_nonneg _)
      (le_add_of_nonneg_right (inv_nonneg.mpr hk.le))) _
  have ha : w * (√(|m F P| / θ P) * ‖G.fst‖) ≤ √D₁ * starNorm P.κ G := by
    refine (mul_le_of_le_one_left (by positivity) hw1).trans ?_
    have hq := mul_le_mul h₁' hA (by positivity) (Real.sqrt_nonneg _)
    rw [mul_mul_mul_comm, mul_inv_cancel₀ hk.ne', one_mul] at hq
    exact hq
  have hb := mul_le_mul h₂' hB (norm_nonneg _) (Real.sqrt_nonneg _)
  apply (mul_le_mul_of_nonneg_left (proj_components hp hu G) hw.le).trans
  rw [mul_left_comm, mul_assoc (cost c C / 2)]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (cost_pos hc hC).le zero_le_two)
  linarith only [ha,hb,(mul_le_of_le_one_left
    (add_nonneg (norm_nonneg G.fst) (norm_nonneg G.snd)) hw1).trans hD]

def weight (k μ : ℝ) := if |k-1| ≤ μ then μ else √μ

lemma weight_pos (hμ : 0 < μ) (k : ℝ) : 0 < weight k μ := by
  unfold weight
  split <;> positivity

lemma weight_le (hμ : μ ≤ 1) (k : ℝ) : weight k μ ≤ 1 := by
  unfold weight
  split
  · exact hμ
  · simpa using Real.sqrt_le_sqrt hμ

lemma theta_upper (hB : P.B ≤ 1) : θ P ≤ 2 := by
  unfold θ low
  linarith only [hB,min_le_left (1:ℝ) (P.κ ^ (1 + P.α))]

/-- The low-frequency power cancels against the lower bound for ϑ. -/
theorem first_factor {ha : 0 < α} {h1 : α < 1} {hb : 0 ≤ B}
    (H : Crossing F ha h1 hb H₀) (hr : H₀ ≤ R) (hx : κ ∈ Ioo 0 H₀) :
    let P := input ha h1 hb κ
    P.κ ^ 2 * |m F P| ≤ (upper α * cap α R) * θ P := by
  intro P
  have hk : P.κ = κ := ite_eq_left hx.1
  have ht : θ P = B + min 1 (κ ^ (1+α)) := by rw [θ,low,hk]; rfl
  have hb' := ((H.bottom hr).scale κ hx).2
  have hp := hx.1
  have hq : |m F P| ≤ upper α * κ ^ (-(1-α)) :=
    hb'.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.rpow_nonneg hp.le _)
      (sub_le_self _ (div_nonneg hp.le H.pos.le))) (upper_pos h1).le)
  have hcomp := (div_le_iff₀ (cap_pos α R)).mp
    (compare_weight ha hb (show κ ∈ Ioo 0 R from ⟨hp,hx.2.trans_le hr⟩)).1
  rw [hk,ht]
  calc
    _ ≤ κ ^ 2 * (upper α * κ ^ (-(1-α))) := mul_le_mul_of_nonneg_left hq (sq_nonneg _)
    _ = upper α * κ ^ (1+α) := by
      rw [mul_left_comm, show (1+α) = (2:ℝ) + (-(1-α)) by ring, Real.rpow_add hp, Real.rpow_two]
    _ ≤ upper α * ((B + min 1 (κ ^ (1+α))) * cap α R) :=
      mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left hb).trans hcomp) (upper_pos h1).le
    _ = _ := by ring

/-- In the split branch the strict rate inequality controls the projection
even if the frequency is much smaller than one. -/
theorem split_factor (ht : Unstable F P d c C τ) (hk : k ∈ Ioc 0 (7/2))
    (hk' : P.κ = l*k) (hl : 0 < l) (hμ : 0 < μ) (hC : 0 < C)
    (hB : P.B ≤ 1) (hs : l * μ < P.κ * τ) :
    μ^2 * θ P ≤ 98 * C * |m F P| := by
  rw [hk',mul_assoc] at hs
  have h := (mul_lt_mul_iff_right₀ hl).mp hs
  have hθ := θ_pos P
  have hb := theta_upper hB
  calc
    _ ≤ (k*τ)^2 * θ P :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hμ.le h.le 2) hθ.le
    _ ≤ (7/2:ℝ)^2 * (2*C*|m F P| * θ P) * θ P := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (pow_le_pow_left₀ hk.1.le hk.2 2) ht.upper (sq_nonneg _) (by norm_num)) hθ.le
    _ = (49/2:ℝ) * C * |m F P| * (θ P)^2 := by ring
    _ ≤ 49/2 * C * |m F P| * 2^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hθ.le hb 2) (by positivity)
    _ = _ := by ring

/-- Away from the resonance window one has 1 - κ/κc ≥ μ/2. -/
theorem separated (hl : 0 < l) (hμ' : μ ≤ 1)
    (hw : l * (1-μ/2) ≤ H₀ ∧ H₀ ≤ l * (1+μ)) (hx : l*k < H₀)
    (hfar : μ < |k-1|) : μ/2 ≤ 1 - (l*k)/H₀ := by
  have hH : 0 < H₀ := lt_of_lt_of_le (mul_pos hl (by linarith)) hw.1
  have hk : k < 1-μ := by
    rcases lt_abs.mp hfar with h|h
    · linarith [(mul_lt_mul_iff_right₀ hl).mp (hx.trans_le hw.2)]
    · linarith
  have he : l*k ≤ (1-μ/2) * H₀ := calc
    _ ≤ l*(1-μ) := mul_le_mul_of_nonneg_left hk.le hl.le
    _ ≤ (1-μ/2) * (l*(1-μ/2)) := by nlinarith only [mul_nonneg hl.le (sq_nonneg μ)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hw.1 (by linarith)
  linarith [(div_le_iff₀ hH).mpr he]

def farCost (α R : ℝ) := 4 / ((lower α R * (1-α)) * R^(α-1))

theorem farCost_pos (h1 : α < 1) (hR : 0 < R) : 0 < farCost α R := by
  have h := lower_pos h1 R
  have := sub_pos.mpr h1
  unfold farCost
  positivity

theorem far_factor {ha : 0 < α} {h1 : α < 1} {hb : 0 ≤ B}
    (H : Crossing F ha h1 hb H₀) (hr : H₀ ≤ R) (hx : l*k ∈ Ioo 0 H₀)
    (hl : 0 < l) (hμ : 0 < μ) (hμ' : μ ≤ 1) (hB : B ≤ 1)
    (hw : l * (1-μ/2) ≤ H₀ ∧ H₀ ≤ l * (1+μ)) (hfar : μ < |k-1|) :
    let P := input ha h1 hb (l*k)
    μ * θ P ≤ farCost α R * |m F P| := by
  intro P
  have hR := H.pos.trans_le hr
  have ha' := mul_pos (lower_pos h1 R) (sub_pos.mpr h1)
  have hp := Real.rpow_pos_of_pos hR (α-1)
  have hm := ((H.bottom hr).scale (l*k) hx).1
  rw [show -(1-α) = α-1 by ring] at hm
  have hm' : lower α R * (1-α) * (R^(α-1) * (μ/2)) ≤ |m F P| :=
    (mul_le_mul_of_nonneg_left (mul_le_mul
      (Real.rpow_le_rpow_of_nonpos hx.1 (hx.2.le.trans hr) (sub_nonpos.mpr h1.le))
      (separated hl hμ' hw hx.2 hfar) (by positivity)
      (Real.rpow_nonneg hx.1.le _)) ha'.le).trans hm
  calc
    _ ≤ μ * 2 := mul_le_mul_of_nonneg_left (theta_upper (P := P) hB) hμ.le
    _ = farCost α R * (lower α R * (1-α) * (R^(α-1) * (μ/2))) := by
      unfold farCost
      have := lower_pos h1 R
      have := sub_pos.mpr h1
      field_simp
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hm' (farCost_pos h1 hR).le

def modeBound (α R c C : ℝ) :=
  cost c C / 2 * (1 + √(upper α * cap α R) + √(max (98*C) (farCost α R)))

lemma modeBound_pos (hc : 0 < c) (hC : 0 < C) (α R : ℝ) :
    0 < modeBound α R c C := by
  have := cost_pos hc hC
  unfold modeBound
  positivity

theorem physical_projector {ha : 0 < α} {h1 : α < 1} {hb : 0 ≤ B}
    (H : Crossing F ha h1 hb H₀) (hr : H₀ ≤ R) (hx : l*k ∈ Ioo 0 H₀)
    (hl : 0 < l) (hμ : 0 < μ) (hμ' : μ ≤ 1) (hB : B ≤ 1)
    (hw : l * (1-μ/2) ≤ H₀ ∧ H₀ ≤ l * (1+μ))
    (hk : k ∈ Ioc 0 (7/2)) (hc : 0 < c) (hC : 0 < C)
    (ht : Unstable F (input ha h1 hb (l*k)) d c C τ)
    (hp : ProjectionBounds F (input ha h1 hb (l*k)) p τ c C)
    (hs : l * μ < l*k*τ ∨ μ < |k-1|) (hu : |u| = τ) (G : Pair F) :
    weight k μ * ‖proj F p u G‖ ≤ modeBound α R c C * starNorm (l*k) G := by
  let P := input ha h1 hb (l*k)
  have he : P.κ = l*k := ite_eq_left hx.1
  have h₂ : weight k μ ^ 2 * θ P ≤ max (98*C) (farCost α R) * |m F P| := by
    unfold weight
    split
    · rename_i h
      have hs' : l * μ < P.κ * τ := he.symm ▸ hs.resolve_right (not_lt.mpr h)
      exact (split_factor ht hk he hl hμ hC hB hs').trans
        (mul_le_mul_of_nonneg_right (le_max_left ..) (abs_nonneg _))
    · rename_i h
      rw [Real.sq_sqrt hμ.le]
      exact (far_factor H hr hx hl hμ hμ' hB hw (lt_of_not_ge h)).trans
        (mul_le_mul_of_nonneg_right (le_max_right ..) (abs_nonneg _))
  have h := proj_star hp hu hc hC (weight_pos hμ k) (weight_le hμ' k)
    (first_factor H hr hx) h₂ (H.left _ hx) G
  rw [← he]
  exact h

open WeightedGroup

variable {T s h r₀ N M A : ℝ} {G : ℝ → Pair F}

def radius (h r₀ t : ℝ) := r₀ * Real.exp (h*t)

/-- A bound by N in the essential weighted star norm. The source is
strongly measurable on J, with no choice of point values on null sets. -/
structure Source (κ h r₀ T N : ℝ) (G : ℝ → Pair F) : Prop where
  meas : AEStronglyMeasurable G (volume.restrict (Icc (-T) 0))
  bound : ∀ᵐ u, u ∈ Icc (-T) 0 → starNorm κ (G u) ≤ N * radius h r₀ u

theorem radius_pos (hr : 0 < r₀) (h t : ℝ) : 0 < radius h r₀ t :=
  mul_pos hr (Real.exp_pos _)

lemma exp_compare (hr : 0 < r₀) {u v : ℝ} (he : v * (s-u) ≤ h * (s-u)) :
    Real.exp (v * (s-u)) * radius h r₀ u ≤ radius h r₀ s := by
  rw [radius, radius, mul_left_comm, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hr.le

def backward (F : Front) (P : Data) (p : H F × H F) (τ : ℝ) (G : ℝ → Pair F) (s : ℝ) :=
  ∫ u in s..0, S F P (s-u) (proj F p τ (G u))

def forward (F : Front) (P : Data) (T : ℝ)
    (A : Pair F →L[ℂ] Pair F) (G : ℝ → Pair F) (s : ℝ) :=
  ∫ u in -T..s, S F P (s-u) (A (G u))

def splitSolution (F : Front) (P : Data) (p : H F × H F) (τ T : ℝ)
    (G : ℝ → Pair F) (s : ℝ) :=
  forward F P T (1 - proj F p τ) G s - backward F P p τ G s

theorem backward_bound (hp : RealPair F P τ p) (hh : h < P.κ * τ)
    (hproj : ∀ X, ‖proj F p τ X‖ ≤ M * starNorm P.κ X)
    (hG : Source P.κ h r₀ T N G) (hN : 0 ≤ N) (hM : 0 ≤ M) (hr : 0 < r₀)
    (hs : s ∈ Icc (-T) 0) :
    ‖backward F P p τ G s‖ ≤ M * N * radius h r₀ s * |0-s| := by
  apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
  filter_upwards [hG.bound] with u hu
  intro hu'
  have hu₀ : u ∈ Icc s 0 := uIcc_of_le hs.2 ▸ uIoc_subset_uIcc hu'
  have hu₁ := hu ⟨hs.1.trans hu₀.1,hu₀.2⟩
  rw [proj_evolve F P hp, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hq := exp_compare hr (mul_le_mul_of_nonpos_right hh.le (sub_nonpos.mpr hu₀.1))
  refine (mul_le_mul_of_nonneg_left ((hproj _).trans (mul_le_mul_of_nonneg_left hu₁ hM))
    (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc M, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hq (mul_nonneg hM hN)

/-- Integrability is proved for the physical operator exponential before
any Duhamel bound is used. -/
theorem Source.integrable (hG : Source P.κ h r₀ T N G)
    (s : ℝ) (L : Pair F →L[ℂ] Pair F) :
    IntegrableOn (fun u => S F P (s-u) (L (G u))) (Icc (-T) 0) := by
  let _ := NormedAlgebra.restrictScalars ℚ ℝ (Pair F →L[ℂ] Pair F)
  have hS : Continuous (fun u : ℝ => S F P (s-u)) :=
    NormedSpace.exp_continuous.comp
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).smul continuous_const)
  have hr : Continuous (radius h r₀) :=
    continuous_const.mul (continuous_const.mul continuous_id).rexp
  have hmaj : IntegrableOn
      (fun u => ‖S F P (s-u)‖ * (‖L‖ * (N * radius h r₀ u))) (Icc (-T) 0) :=
    (hS.norm.mul (continuous_const.mul (continuous_const.mul hr))).integrableOn_Icc
  have hc : Continuous (fun t : ℝ × Pair F => S F P (s-t.1) (L t.2)) :=
    (hS.comp continuous_fst).clm_apply (L.continuous.comp continuous_snd)
  refine hmaj.mono' (hc.comp_aestronglyMeasurable₂
    (g := fun t X => S F P (s-t) (L X)) continuous_id.aestronglyMeasurable hG.meas) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc,
    ae_restrict_of_ae hG.bound] with u hu h
  refine ((S F P (s-u)).le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))) (norm_nonneg _))
  exact (norm_le_starNorm P.hk _).trans (h hu)

theorem forward_bound (hG : Source P.κ h r₀ T N G) (hN : 0 ≤ N)
    (hA : 0 ≤ A) (hr : 0 < r₀) (hs : s ∈ Icc (-T) 0)
    (L : Pair F →L[ℂ] Pair F)
    (hL : ∀ t ∈ Icc 0 T, ∀ X, ‖S F P t (L X)‖ ≤
      A * Real.exp (h*t) * starNorm P.κ X) :
    ‖forward F P T L G s‖ ≤ A * N * radius h r₀ s * |s - -T| := by
  apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
  filter_upwards [hG.bound] with u hu
  intro hu'
  have hu₀ : u ∈ Icc (-T) s := uIcc_of_le hs.1 ▸ uIoc_subset_uIcc hu'
  have hu₁ := hu ⟨hu₀.1,hu₀.2.trans hs.2⟩
  have ht : s-u ∈ Icc 0 T := ⟨sub_nonneg.mpr hu₀.2, by linarith only [hu₀.1,hs.2]⟩
  refine (hL _ ht _).trans ((mul_le_mul_of_nonneg_left hu₁ (by positivity)).trans ?_)
  rw [mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left (exp_compare hr le_rfl) (mul_nonneg hA hN)

lemma forward_split_growth (hp : RealPair F P τ p) (ht : 0 < τ)
    (hh : 0 ≤ h) (hg : Growth F P p τ A)
    (hproj : ∀ X, ‖proj F p (-τ) X‖ ≤ M * starNorm P.κ X)
    (ht' : 0 ≤ s) (hM : 0 ≤ M) (hA : 0 ≤ A) (X : Pair F) :
    ‖S F P s ((1 - proj F p τ) X)‖ ≤ (A+M) * Real.exp (h*s) * starNorm P.κ X := by
  change ‖(S F P s ∘L (1 - proj F p τ)) X‖ ≤ _
  rw [one_sided_formula F P hp]
  change ‖(S F P s ∘L projZero F p τ) X +
    (Real.exp (-(P.κ*τ*s)) : ℂ) • proj F p (-τ) X‖ ≤ _
  have hq := (S F P s ∘L projZero F p τ).le_of_opNorm_le (hg.remainder s) X
  have h₁ := hq.trans (mul_le_mul_of_nonneg_left (norm_le_starNorm P.hk X) hA)
  have h₂ : ‖(Real.exp (-(P.κ*τ*s)) : ℂ) • proj F p (-τ) X‖ ≤ M * starNorm P.κ X := by
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg (mul_pos P.hk ht).le ht')))).trans (hproj X)
  refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
    (Real.one_le_exp_iff.mpr (mul_nonneg hh ht'))) (starNorm_nonneg P.hk _)

/-- Direct comparison of the forward and backward pieces. Their lengths
add to T, with no loss at either endpoint. -/
theorem split_bound (hp : RealPair F P τ p) (ht : 0 < τ)
    (hh : 0 ≤ h) (hstrict : h < P.κ * τ) (hg : Growth F P p τ A)
    (hproj : ∀ v, |v| = τ → ∀ X, ‖proj F p v X‖ ≤ M * starNorm P.κ X)
    (hG : Source P.κ h r₀ T N G) (hN : 0 ≤ N) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hr : 0 < r₀) (hs : s ∈ Icc (-T) 0) :
    ‖splitSolution F P p τ T G s‖ ≤ (A+M) * N * radius h r₀ s * T := by
  have hb := backward_bound hp hstrict (hproj τ (abs_of_pos ht)) hG hN hM hr hs
  have hf := forward_bound hG hN (add_nonneg hA hM) hr hs (1 - proj F p τ)
    (fun _ h => forward_split_growth hp ht hh hg
      (hproj (-τ) (by rw [abs_neg, abs_of_pos ht])) h.1 hM hA)
  refine (norm_sub_le _ _).trans ((add_le_add hf hb).trans ?_)
  rw [abs_of_nonneg (sub_nonneg.mpr hs.1), abs_of_nonneg (sub_nonneg.mpr hs.2)]
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg hA hN) (radius_pos hr h s).le)
    (sub_nonneg.mpr hs.2)]

/-- The actual final value is annihilated by the growing projection. -/
theorem split_terminal (hp : RealPair F P τ p) (ht : 0 < τ)
    (hG : Source P.κ h r₀ T N G) (hT : 0 ≤ T) :
    proj F p τ (splitSolution F P p τ T G 0) = 0 := by
  have hI := (hG.integrable 0 (1 - proj F p τ)).mono_set Ioc_subset_Icc_self
  rw [splitSolution, backward, intervalIntegral.integral_same, sub_zero, forward,
    intervalIntegral.integral_of_le (neg_nonpos.mpr hT),
    ← (proj F p τ).integral_comp_comm hI]
  have hz (u : ℝ) :
      proj F p τ (S F P (0-u) ((1-proj F p τ) (G u))) = 0 := by
    rw [S_comm F P _ (proj_comm F P hp)]
    change S F P _ (proj F p τ (G u - proj F p τ (G u))) = _
    rw [map_sub, (projections F P hp ht.ne' (G u)).1,sub_self,map_zero]
  simp only [hz,integral_zero]


variable {L b : ℝ}

/-- The two sizes of the coefficient in (ev:ck), writing μ^(-3/2)
as 1/(μ √μ). -/
def budget (b k μ L : ℝ) :=
  if |k-1| ≤ μ then b * L^2 / μ^2 else b * L / (μ * √μ)

theorem budget_bound (hA : 0 ≤ A) (hM : 0 ≤ M) (hb : 0 < b)
    (hμ : 0 < μ) (hμ' : μ ≤ 1) (hL : 1 ≤ L) (hT : 0 ≤ T)
    (hT' : T * (b*μ) ≤ L) (k : ℝ) :
    (A + M / weight k μ) * T ≤ budget (4*(A+M)/b) k μ L / 4 := by
  have hw := weight_pos hμ k
  have hc : A + M / weight k μ ≤ (A+M) / weight k μ := by
    rw [add_div]
    exact add_le_add_left (le_div_iff₀ hw |>.mpr
      (mul_le_of_le_one_right hA (weight_le hμ' k))) _
  have ht := (le_div_iff₀ (mul_pos hb hμ)).mpr hT'
  apply (mul_le_mul hc ht hT (by positivity)).trans
  unfold budget weight
  split
  · apply le_trans (b := (A+M) / μ * (L^2 / (b*μ)))
    · exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (le_self_pow₀ hL (by norm_num)) (by positivity)) (by positivity)
    · exact le_of_eq (by field_simp)
  · exact le_of_eq (by field_simp)

theorem scaled_split (hp : RealPair F P τ p) (ht : 0 < τ)
    (hh : 0 ≤ h) (hstrict : h < P.κ * τ) (hg : Growth F P p τ A)
    (hproj : ∀ v, |v| = τ → ∀ X, weight k μ * ‖proj F p v X‖ ≤ M * starNorm P.κ X)
    (hG : Source P.κ h r₀ T N G) (hN : 0 ≤ N) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hr : 0 < r₀) (hs : s ∈ Icc (-T) 0)
    (hb : 0 < b) (hμ : 0 < μ) (hμ' : μ ≤ 1) (hL : 1 ≤ L)
    (hT : T * (b*μ) ≤ L) :
    ‖splitSolution F P p τ T G s‖ ≤
      budget (4*(A+M)/b) k μ L / 4 * N * radius h r₀ s := by
  have hw := weight_pos hμ k
  have hp' : ∀ v, |v| = τ → ∀ X, ‖proj F p v X‖ ≤ M / weight k μ * starNorm P.κ X := by
    intro v hv X
    rw [div_mul_eq_mul_div,le_div_iff₀ hw,mul_comm]
    exact hproj v hv X
  refine (split_bound hp ht hh hstrict hg hp' hG hN (by positivity) hA hr hs).trans ?_
  have ht' : 0 ≤ T := by linarith only [hs.1,hs.2]
  have hi := budget_bound hA hM hb hμ hμ' hL ht' hT k
  rw [mul_right_comm _ _ T, mul_right_comm _ N T]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi hN) (radius_pos hr h s).le

/-- Strictly greater than h is the only case with a terminal condition. -/
def solution (F : Front) (P : Data) (p : H F × H F) (τ h T : ℝ)
    (G : ℝ → Pair F) :=
  if h < P.κ * τ then splitSolution F P p τ T G else forward F P T 1 G

theorem at_equality (he : h = P.κ * τ) (p : H F × H F) (T : ℝ) (G : ℝ → Pair F) :
    solution F P p τ h T G = forward F P T 1 G := by
  rw [solution,ite_eq_right (not_lt.mpr he.ge)]

theorem unsplit (hh : P.κ * τ ≤ h)
    (hG : Source P.κ h r₀ T N G) (hN : 0 ≤ N) (hA : 0 ≤ A) (hr : 0 < r₀)
    (hs : s ∈ Icc (-T) 0) (p : H F × H F)
    (hL : ∀ t ∈ Icc 0 T, ∀ X, ‖S F P t X‖ ≤ A * Real.exp (h*t) * starNorm P.κ X) :
    ‖solution F P p τ h T G s‖ ≤ A * T * N * radius h r₀ s := by
  rw [solution, ite_eq_right (not_lt.mpr hh)]
  have hb := forward_bound hG hN hA hr hs 1 hL
  rw [abs_of_nonneg (sub_nonneg.mpr hs.1)] at hb
  refine hb.trans ?_
  rw [mul_right_comm A T N, mul_right_comm _ T]
  exact mul_le_mul_of_nonneg_left (by linarith only [hs.2])
    (mul_nonneg (mul_nonneg hA hN) (radius_pos hr h s).le)

/-- When no split is made we propagate the growing mode forwards,
including equality of the two rates. -/
theorem forward_weak (hp : RealPair F P τ p) (ht : 0 < τ)
    (hh : P.κ * τ ≤ h) (hg : Growth F P p τ A)
    (hproj : ∀ v, |v| = τ → ∀ X, ‖proj F p v X‖ ≤ M * starNorm P.κ X)
    (ht' : 0 ≤ s) (hM : 0 ≤ M) (hA : 0 ≤ A) (X : Pair F) :
    ‖S F P s X‖ ≤ (A+2*M) * Real.exp (h*s) * starNorm P.κ X := by
  have hf := forward_split_growth hp ht ((mul_pos P.hk ht).le.trans hh) hg
    (hproj (-τ) (by rw [abs_neg,abs_of_pos ht])) ht' hM hA X
  have hp' : ‖S F P s (proj F p τ X)‖ ≤ M * Real.exp (h*s) * starNorm P.κ X := by
    rw [proj_evolve F P hp, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      mul_comm M, mul_assoc (Real.exp (h*s))]
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hh ht'))
      (hproj τ (abs_of_pos ht) X) (norm_nonneg _) (Real.exp_pos _).le
  have he : S F P s X = S F P s ((1 - proj F p τ) X) + S F P s (proj F p τ X) := by
    change S F P s X = S F P s (X - proj F p τ X) + S F P s (proj F p τ X)
    rw [map_sub,sub_add_cancel]
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add hf hp').trans (le_of_eq (by ring)))

/-- Even in the coalescing regime the linear-in-time loss has a
bounded coefficient. -/
theorem short_factor {ha : 0 < α} {h1 : α < 1} {hb : 0 ≤ B}
    (H : Crossing F ha h1 hb H₀) (hr : H₀ ≤ R) (hx : κ ∈ Ioo 0 H₀) (hB : B ≤ 1) :
    let P := input ha h1 hb κ
    P.κ * (|m F P| + θ P) ≤ upper α * R^α + 2*R := by
  intro P
  have hk : P.κ = κ := ite_eq_left hx.1
  have hq : |m F P| ≤ upper α * κ ^ (-(1-α)) :=
    ((H.bottom hr).scale κ hx).2.trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (Real.rpow_nonneg hx.1.le _)
        (sub_le_self _ (div_nonneg hx.1.le H.pos.le))) (upper_pos h1).le)
  have hu := hx.2.le.trans hr
  rw [hk,mul_add]
  apply add_le_add
  · calc
      _ ≤ κ * (upper α * κ ^ (-(1-α))) := mul_le_mul_of_nonneg_left hq hx.1.le
      _ = upper α * κ ^ α := by
        rw [mul_left_comm, show -(1-α) = α-1 by ring, Real.rpow_sub_one hx.1.ne',
          mul_div_cancel₀ _ hx.1.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1.le hu ha.le) (upper_pos h1).le
  · rw [mul_comm 2]
    exact mul_le_mul hu (theta_upper hB) (θ_pos P).le (hx.1.le.trans hu)

theorem forward_short (hh : P.κ * τ ≤ h) (hg : Growth F P p τ A)
    (hA : 0 ≤ A) (hs : s ∈ Icc 0 T) (hD : P.κ * (|m F P| + θ P) ≤ D₁) (X : Pair F) :
    ‖S F P s X‖ ≤ A * (1+D₁*T) * Real.exp (h*s) * starNorm P.κ X := by
  have h := (S F P s).le_of_opNorm_le (hg.full s) X
  rw [abs_of_nonneg hs.1] at h
  apply h.trans
  have hl : loss F P s ≤ D₁*T := by
    refine (min_le_left ..).trans ?_
    rw [abs_of_nonneg hs.1]
    have h₀ := mul_nonneg P.hk.le (add_nonneg (abs_nonneg (m F P)) (θ_pos P).le)
    exact mul_le_mul hD hs.2 hs.1 (h₀.trans hD)
  rw [mul_right_comm A (1+D₁*T)]
  exact mul_le_mul (mul_le_mul
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hh hs.1)) hA)
    (add_le_add_right hl _) (add_nonneg zero_le_one (loss_nonneg F P _)) (by positivity))
    (norm_le_starNorm P.hk X) (norm_nonneg _)
    (mul_nonneg (by positivity) (add_nonneg zero_le_one ((loss_nonneg F P _).trans hl)))

def shortCost (b A D : ℝ) := A * (1 + D/b)

theorem short_scale (hA : 0 ≤ A) (hD : 0 ≤ D₁) (hb : 0 < b)
    (hμ : 0 < μ) (hμ' : μ ≤ 1) (hL : 1 ≤ L) (hT : T * (b*μ) ≤ L) :
    A * (1+D₁*T) ≤ shortCost b A D₁ * (L/μ) := by
  rw [shortCost, mul_assoc, add_mul, one_mul]
  apply mul_le_mul_of_nonneg_left _ hA
  refine add_le_add ((one_le_div hμ).mpr (hμ'.trans hL)) ?_
  have ht := (le_div_iff₀ (mul_pos hb hμ)).mpr hT
  exact (mul_le_mul_of_nonneg_left ht hD).trans (le_of_eq (by field_simp))

end Gsqg.EvolutionFrozen

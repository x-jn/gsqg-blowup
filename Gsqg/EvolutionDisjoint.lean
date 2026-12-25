module

public import Gsqg.GrowthShift
public import Gsqg.GraphEndpoint

@[expose] public section

/-!
# The strict selection test of §4

The physical growth rate vanishes at both ends of the unstable band.
The squared growth controls the distance to the upper edge even when
the shear is positive. Its factor of frequency at the lower edge also
excludes all modes below the cutoff. The constants precede the choice
of front and the time dependent coefficients.
-/

noncomputable section
open Set Filter
namespace Gsqg.EvolutionDisjoint

open Weighted WeightedBlock CriticalBand CriticalWindow Dispersion
open GrowthShift (growth)

variable {F : Front} {α B c C R x K : ℝ}
variable {ha : 0 < α} {h1 : α < 1} {hb : 0 ≤ B}

/-- Simultaneous control by distance to the left and right endpoints. -/
theorem edge (H : GrowthShift.Control ha h1 c C R) (h : Thin α F) (hb : 0 ≤ B)
    (hx : 0 < x) (hl : x < critical ha h1 h B) :
    growth ha h1 h hb x ^ 2 ≤
      (2*C * upper α * R^α) * (1+B) * min x (critical ha h1 h B - x) := by
  let P := input ha h1 hb x
  let L := critical ha h1 h B
  have hL : 0 < L := hx.trans hl
  have hk : P.κ = x := ite_eq_left hx
  have hθ : θ P ≤ 1+B := by
    rw [θ,low,hk]
    change B + min 1 (x^(1+α)) ≤ 1+B
    linarith only [min_le_left (1:ℝ) (x^(1+α))]
  have ht := θ_pos P
  have hu := upper_pos h1
  have hC := H.large
  have hR := H.radius
  have hr : L ≤ R := ((critical_decreases ha h1 h).antitoneOn
    (mem_Ici.mpr (le_refl 0)) (mem_Ici.mpr hb) hb).trans (H.band F h)
  have hw := (((critical_spec ha h1 h hb).bottom hr).scale x ⟨hx,hl⟩).2
  rw [show -(1-α) = α-1 by ring] at hw
  have hd : 0 < 1-x/L := sub_pos.mpr ((div_lt_one hL).mpr hl)
  have he : x*(1-x/L) ≤ min x (L-x) := by
    refine le_min (mul_le_of_le_one_right hx.le (sub_le_self _ (div_nonneg hx.le hL.le))) ?_
    calc
      _ ≤ L*(1-x/L) := mul_le_mul_of_nonneg_right hl.le hd.le
      _ = L-x := by field_simp
  have hp : x^2 * x^(α-1) = x^α * x := by
    rw [← GrowthShift.Control.power_identity hx,add_comm (1:ℝ),Real.rpow_add hx,Real.rpow_one]
  have hxR := Real.rpow_le_rpow hx.le (hl.le.trans hr) ha.le
  rw [GrowthShift.growth_sq]
  calc
    _ ≤ x^2 * (2*C * |m F P| * θ P) :=
      mul_le_mul_of_nonneg_left (H.strength h hb hx hl).2.2 (sq_nonneg _)
    _ ≤ x^2 * (2*C * (upper α * (x^(α-1) * (1-x/L))) * (1+B)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hw (by positivity))
        hθ ht.le (by positivity)) (sq_nonneg _)
    _ = (2*C * upper α * x^α) * (1+B) * (x*(1-x/L)) := by
      rw [← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc]
      linear_combination 2*C*upper α*(1-x/L)*(1+B)*hp
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hxR (by positivity)) (by positivity)) he (by positivity)
        (by positivity)


variable {μ B₀ Be lf le k t : ℝ} {h : Thin α F}

/-- The strict test implies that the final frequency lies inside the
unstable branch. Equality in the test is not included. -/
theorem inside (hB₀ : 0 ≤ B₀) (hm : 0 ≤ μ) (hf : 3/4 * critical ha h1 h 0 ≤ lf)
    (hu : lf*μ < growth ha h1 h hB₀ (lf*k)) :
    0 < lf ∧ lf*k < critical ha h1 h B₀ ∧ k < 7/2 := by
  have hf' := (mul_pos (by norm_num : (0:ℝ) < 3/4) (critical_spec ha h1 h (le_refl 0)).pos).trans_le hf
  have hx : lf*k < critical ha h1 h B₀ := by
    by_contra! hle
    have he : growth ha h1 h hB₀ (lf*k) = 0 := Band.growth_right hle
    exact (mul_nonneg hf'.le hm).not_gt (hu.trans_eq he)
  have hd := ((critical_decreases ha h1 h).antitoneOn (mem_Ici.mpr (le_refl 0))
    (mem_Ici.mpr hB₀) hB₀)
  refine ⟨hf',hx,(mul_lt_mul_iff_right₀ hf').mp ?_⟩
  linarith only [hf',hf,hx,hd]

/-- The early and final endpoint estimates are uniform over nonnegative
shears. The factor 1+B₀ from the weight is absorbed by the displacement
error, without assuming B₀ vanishes. -/
theorem physical (ha : 0 < α) (h1 : α < 1) :
    ∃ C > 0, ∀ F, ∀ h : Thin α F, ∀ μ B₀ Be lf le k : ℝ, ∀ hB₀ : 0 ≤ B₀,
      0 ≤ μ → B₀ ≤ Be → 3/4 * critical ha h1 h 0 ≤ lf →
      C * (|le-lf| + Be) ≤ μ^2 → k ∈ Ioc 0 (7/2) →
      lf*μ < Band.growth (critical ha h1 h B₀) (physicalSquare ha h1 hB₀ F) (lf*k) →
      le*k < critical ha h1 h Be := by
  obtain ⟨c,C,R,H⟩ := GrowthShift.control ha h1
  obtain ⟨N,hN⟩ := critical_lipschitz ha h1
  obtain ⟨r,hr,hr'⟩ := GrowthShift.Control.critical_lower ha h1
  have hC := H.large
  have hR := H.radius
  have hU := upper_pos h1
  let M := 2*C * upper α * R^α
  have hM : 0 < M := by unfold M; positivity
  refine ⟨M * (N+7/2+R) / (3/4*r)^2,by positivity,?_⟩
  intro F h μ B₀ Be lf le k hB₀ hm hB hf hsmall hk hu
  have he := hB₀.trans hB
  obtain ⟨hf',hx,_⟩ := inside hB₀ hm hf hu
  have hx' := mul_pos hf' hk.1
  have hd := (critical_decreases ha h1 h).antitoneOn (mem_Ici.mpr (le_refl 0))
    (mem_Ici.mpr hB₀) hB₀
  have hK := hd.trans (H.band F h)
  have hdist := (hN F h).dist_le_mul _ (mem_Ici.mpr hB₀) _ (mem_Ici.mpr he)
  rw [Real.dist_eq, Real.dist_eq, abs_sub_comm B₀ Be, abs_of_nonneg (sub_nonneg.mpr hB)] at hdist
  have hgap := (le_abs_self _).trans hdist
  have heq := edge H h hB₀ hx' hx
  have hlim := heq.trans (mul_le_mul_of_nonneg_left (min_le_right ..)
    (by positivity : 0 ≤ M*(1+B₀)))
  by_contra! hh
  let δ := critical ha h1 h B₀ - lf*k
  have hδ : δ ≤ R := (sub_le_self _ hx'.le).trans hK
  have hδ' : δ ≤ (N+7/2) * (|le-lf| + Be) := by
    have hle := mul_le_mul (le_abs_self (le-lf)) hk.2 hk.1.le (abs_nonneg _)
    unfold δ
    linarith only [hle,hh,hgap,he,mul_nonneg N.coe_nonneg (abs_nonneg (le-lf)),
      mul_nonneg N.coe_nonneg hB₀]
  have hv : (1+B₀) * δ ≤ (N+7/2+R) * (|le-lf|+Be) := by
    have hw := mul_le_mul hB hδ (sub_pos.mpr hx).le he
    linarith only [hw,hδ',mul_nonneg hR.le (abs_nonneg (le-lf))]
  have hw : growth ha h1 h hB₀ (lf*k)^2 ≤ M * (N+7/2+R) * (|le-lf|+Be) := by
    rw [mul_assoc]
    refine hlim.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hv hM.le
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < (3/4*r)^2)] at hsmall
  have hr₀ : 3/4*r ≤ lf := by linarith only [hr' F h,hf]
  have hr₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr₀ 2) (sq_nonneg μ)
  have hr₂ : (lf*μ)^2 < growth ha h1 h hB₀ (lf*k)^2 :=
    (sq_lt_sq₀ (mul_nonneg hf'.le hm) (GrowthShift.growth_nonneg ha h1 h hB₀ hx')).mpr hu
  linarith only [hw,hsmall,hr₁,hr₂]


/-- At the paper's scales the Λ2 bound absorbs every fixed constant. -/
theorem at_scale (ha : 0 < α) (h1 : α < 1) :
    ∀ᶠ L : ℝ in atTop, ∀ F, ∀ h : Thin α F, ∀ B₀ Be lf le k : ℝ, ∀ hB₀ : 0 ≤ B₀,
      B₀ ≤ Be → 3/4 * critical ha h1 h 0 ≤ lf →
      |le-lf| + Be ≤ Real.exp (Real.log L ^ 2) ^ (-(1/2) : ℝ) → 0 < k →
      lf*(L^40)⁻¹ < Band.growth (critical ha h1 h B₀) (physicalSquare ha h1 hB₀ F) (lf*k) →
      le*k < critical ha h1 h Be := by
  obtain ⟨C,hC,hp⟩ := physical ha h1
  filter_upwards [eventually_gt_atTop 0, Band.shift_scale hC (le_refl 0)] with L hL hshift
  intro F h B₀ Be lf le k hB₀ hB hf hnear hk hu
  have hm : 0 ≤ (L^40)⁻¹ := by positivity
  have hk' := (inside hB₀ hm hf hu).2.2
  rw [add_zero, one_mul,lt_div_iff₀ hC,mul_comm] at hshift
  exact hp F h _ _ _ _ _ _ hB₀ hm hB hf
    ((mul_le_mul_of_nonneg_left hnear hC.le).trans hshift.le) ⟨hk,hk'.le⟩ hu

/-- Direct statement for the actual time-dependent coefficient box and
the selector used to produce the terminal graph. -/
theorem parameters (ha : 0 < α) (h1 : α < 1) :
    ∀ᶠ L : ℝ in atTop, ∀ F, ∀ h : Thin α F, ∀ a b s δ M : ℝ,
      ∀ c : GraphContinuity.Coeff δ M a b, ∀ hs : s ∈ Icc a b,
      ∀ k₁ lf le k : ℝ, c.B b ≤ c.B s → 3/4 * critical ha h1 h 0 ≤ lf →
      |le-lf| + c.B s ≤ Real.exp (Real.log L ^ 2) ^ (-(1/2) : ℝ) → 0 < k →
      let D := GraphEndpoint.parameters F ha h1 h c hs k₁ (L^40)⁻¹ lf le
      D.h < D.σ k → D.stretchE*k < D.κe := by
  filter_upwards [at_scale ha h1] with L ht
  intro F h a b s δ M c hs k₁ lf le k hB hf hnear hk
  exact ht F h (c.B b) (c.B s) lf le k (c.nonnegativeB b
    (right_mem_Icc.mpr (hs.1.trans hs.2))) hB hf hnear hk

/-- Small modes cannot be split. It suffices that C₁ ≥ 1/2, which follows
already from either lower bound on C₁ in Proposition 4.5. -/
theorem cutoff (ha : 0 < α) (h1 : α < 1) :
    ∀ᶠ L : ℝ in atTop, ∀ F, ∀ h : Thin α F, ∀ B₀ lf k C₁ : ℝ, ∀ hB₀ : 0 ≤ B₀,
      B₀ ≤ 1 → 3/4 * critical ha h1 h 0 ≤ lf → 0 < k → 1/2 ≤ C₁ →
      lf*(L^40)⁻¹ < Band.growth (critical ha h1 h B₀) (physicalSquare ha h1 hB₀ F) (lf*k) →
      k ∈ Ioo (Real.exp (Real.log L ^ 2) ^ (-C₁)) (7/2) := by
  obtain ⟨c,C,R,H⟩ := GrowthShift.control ha h1
  obtain ⟨r,hr,hr'⟩ := GrowthShift.Control.critical_lower ha h1
  have hC := H.large
  have hR := H.radius
  have hU := upper_pos h1
  let M := 2*C * upper α * R^α
  have hM : 0 < M := by unfold M; positivity
  have hs : 0 < 2*M / (3/4*r) := by positivity
  filter_upwards [eventually_gt_atTop 0,Band.shift_scale hs (le_refl 0)] with L hL hshift
  intro F h B₀ lf k C₁ hB₀ hB hf hk hCut hu
  have hm : 0 < (L^40)⁻¹ := by positivity
  obtain ⟨hf',hx,hk'⟩ := inside hB₀ hm.le hf hu
  refine ⟨?_,hk'⟩
  by_contra! hle
  have hk₁ := hle.trans (Real.rpow_le_rpow_of_exponent_le (Real.one_le_exp
    (sq_nonneg (Real.log L))) (neg_le_neg hCut))
  rw [add_zero,one_mul,lt_div_iff₀ hs,← mul_div_assoc,div_lt_iff₀ (by positivity : 0 < 3/4*r)]
    at hshift
  have hscale : 2*M*k ≤ lf*((L^40)⁻¹)^2 := by
    have hr₀ : 3/4*r ≤ lf := by linarith only [hr' F h,hf]
    linarith only [hshift,mul_le_mul_of_nonneg_left hk₁ (show 0 ≤ 2*M by positivity),
      mul_le_mul_of_nonneg_right hr₀ (sq_nonneg ((L^40)⁻¹))]
  have hx' := mul_pos hf' hk
  have heq := edge H h hB₀ hx' hx
  have hlim : growth ha h1 h hB₀ (lf*k)^2 ≤ M*2*(lf*k) := by
    refine heq.trans ((mul_le_mul_of_nonneg_left (min_le_left ..)
      (by positivity : 0 ≤ M*(1+B₀))).trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hM.le) hx'.le
  have hr₂ : (lf*(L^40)⁻¹)^2 < growth ha h1 h hB₀ (lf*k)^2 :=
    (sq_lt_sq₀ (mul_pos hf' hm).le (GrowthShift.growth_nonneg ha h1 h hB₀ hx')).mpr hu
  linarith only [hr₂,hlim,mul_le_mul_of_nonneg_left hscale hf'.le]


/-- Both assertions immediately following (ev:U), with λ_f the selected
frequency of 2.11 and with the early and final shears taken on the same
path. The lower bound on λ_f is supplied by 2.11. -/
theorem selected_sets (ha : 0 < α) (h1 : α < 1) (h : Thin α F)
    {κ₂ : ℝ} {τ : ℝ → ℝ}
    (W : SpectralBounds.RateData α κ₂ (critical ha h1 h 0) c C τ) :
    ∀ᶠ L : ℝ in atTop, ∀ a b s : ℝ, ∀ d : ℕ, ∀ κ B : ℝ → ℝ,
      ∀ H : EvolutionGrowth.Regime α (Real.exp (Real.log L ^ 2)) a b d κ B,
      ∀ hs : s ∈ Icc a b, ∀ le C₁ : ℝ, 1/2 ≤ C₁ →
      let lf := W.frequency ((L^40)⁻¹)
      |le-lf| + B s ≤ Real.exp (Real.log L ^ 2) ^ (-(1/2) : ℝ) →
      let D := GraphEndpoint.parameters F ha h1 h (GraphEndpoint.coefficients H) hs
        (Real.exp (Real.log L ^ 2) ^ (-C₁)) (L^40)⁻¹ lf le
      let U := {k | 0 < k ∧ D.h < D.σ k}
      let P := {k | 0 < k ∧ D.κe ≤ D.stretchE * k}
      U ⊆ Ioo D.k₁ (7/2) ∧ U ∩ P = ∅ := by
  filter_upwards [W.scaled_frequency,parameters ha h1,cutoff ha h1] with L hw hp hk
  intro a b s d κ B H hs le C₁ hC₁ lf hnear D U P
  have hf := hw.2.2.1
  have hb := right_mem_Icc.mpr H.ab
  have hB := H.antiB hs hb hs.2
  have hB' : B b ≤ 1 := hB.trans ((le_add_of_nonneg_left (abs_nonneg _)).trans
    (hnear.trans (Real.rpow_le_one_of_one_le_of_nonpos (Real.one_le_exp (sq_nonneg _))
      (by norm_num))))
  constructor
  · intro k hu
    exact hk F h (B b) lf k C₁ (H.B_nonneg b hb) hB' hf hu.1 hC₁ hu.2
  · apply eq_empty_iff_forall_notMem.mpr
    intro k hkp
    exact (hp F h a b s _ _ (GraphEndpoint.coefficients H) hs D.k₁ lf le k hB hf hnear
      hkp.1.1 hkp.1.2).not_ge hkp.2.2

end Gsqg.EvolutionDisjoint

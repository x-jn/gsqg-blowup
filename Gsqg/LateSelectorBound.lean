module

public import Gsqg.LateSelection

@[expose] public section

/-!
# Local majorants for the moving selector, §5.11 Step 3

At fixed scales we may pay for every analytic weight on bounded
frequency intervals. The scalar source is only charged with
min(1,|k|), including at arbitrarily small nonzero frequencies.
The constants do not involve the joining time or the coefficient paths.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Gsqg.GraphFront
namespace Gsqg.LateSelectorBound

open Weighted (Front)
open LateSpace (Params J en bot)
open LateSelection (Problem Scale Regular Source)
open LateContraction (readPath)
open StripLinearLow (Raw tiny second slot)
open StripLinearSplit (SourceJets val)
open Mixed (mixed)

set_option maxRecDepth 4500
set_option maxHeartbeats 600000

variable {F : Front} {p : Params} {S : Problem F p} {Z C A b c₀ k : ℝ}

def size (k : ℝ) (V : LateSpace.Path F p) (z : C(p.I,ℂ)) :=
  ‖V‖ + min 1 |k| * ‖z‖

theorem size_nonneg (k : ℝ) (V : LateSpace.Path F p) (z : C(p.I,ℂ)) : 0 ≤ size k V z := by
  unfold size
  positivity

def factor (S : Problem F p) (j : ℝ) :=
  1 + ‖en F‖ + p.Q^S.Λ * (1+j)

def input (S : Problem F p) (j : ℝ) :=
  Real.exp (p.R * j) * factor S j / min p.ω (p.ω^2)

theorem floor_pos (p : Params) : 0 < min p.ω (p.ω^2) :=
  lt_min p.w.omega (pow_pos p.w.omega _)

theorem factor_one (S : Problem F p) {j : ℝ} (hj : 0 ≤ j) :
    1 ≤ factor S j :=
  le_add_of_le_of_nonneg (le_add_of_nonneg_right (norm_nonneg (en F)))
    (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans p.w.large) _) (by positivity))

theorem input_nonneg (S : Problem F p) {j : ℝ} (hj : 0 ≤ j) :
    0 ≤ input S j :=
  div_nonneg (mul_nonneg (Real.exp_pos _).le (zero_le_one.trans (factor_one S hj)))
    (floor_pos p).le

theorem input_mono (S : Problem F p) {i j : ℝ} (hi : 0 ≤ i) (hij : i ≤ j) :
    input S i ≤ input S j := by
  have hR := (p.radius p.a p.ha).1.trans (p.radius p.a p.ha).2
  apply div_le_div_of_nonneg_right _ (floor_pos p).le
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hij hR))
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl hij)
      (Real.rpow_nonneg (zero_le_one.trans p.w.large) _)))
    (zero_le_one.trans (factor_one S hi)) (Real.exp_pos _).le

/-- A single scalar comparison covers both time windows and both jets. -/
theorem weighted (S : Problem F p) {t x y M : ℝ}
    (ht : t ∈ p.I) (hx : x ≤ factor S |k| * y) (hy : 0 ≤ y)
    (hM : min p.ω (p.ω^2) ≤ M) :
    Real.exp (p.ρ t * |k|) * x ≤ M * (input S |k| * y) := by
  calc
    _ ≤ Real.exp (p.ρ t * |k|) * (factor S |k| * y) :=
      mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le
    _ ≤ Real.exp (p.R * |k|) * (factor S |k| * y) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (p.radius t ht).2 (abs_nonneg _)))
        (mul_nonneg (zero_le_one.trans (factor_one S (abs_nonneg k))) hy)
    _ = min p.ω (p.ω^2) * (input S |k| * y) := by
      rw [input,← mul_assoc (min p.ω _),mul_div_cancel₀ _ (floor_pos p).ne', mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hM (mul_nonneg (input_nonneg S (abs_nonneg k)) hy)

theorem second_floor (p : Params) (t : ℝ) :
    min p.ω (p.ω^2) ≤ second p.T p.h p.r₀ p.ω (tiny p.L) t :=
  (min_le_right _ _).trans (le_add_of_le_of_nonneg
    (pow_le_pow_left₀ p.w.omega.le (p.w.low t) 2)
    (mul_nonneg (Real.exp_pos _).le (p.w.omega.le.trans (p.w.low t))))

theorem slot_floor (hμ : p.μ = (p.L^40)⁻¹) (i : ℕ) (t : ℝ) :
    min p.ω (p.ω^2) ≤
      second p.T p.h p.r₀ p.ω (tiny p.L) t * slot p.Q p.μ p.T p.h p.r₀ p.n₇ i t := by
  have hs : 1 ≤ slot p.Q p.μ p.T p.h p.r₀ p.n₇ i t := by
    have hm : p.μ ≤ 1 := hμ.trans_le (inv_le_one_of_one_le₀ (one_le_pow₀ p.hL))
    refine le_add_of_le_of_nonneg (one_le_inv₀ (pow_pos p.w.pos _) |>.mpr
      (pow_le_one₀ p.w.pos.le hm)) ?_
    exact div_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans p.w.large) _)
      (EvolutionFrozen.radius_pos p.w.amp _ _).le) (EvolutionFrozen.radius_pos p.w.amp _ _).le
  exact (second_floor p t).trans
    (le_mul_of_one_le_right ((floor_pos p).le.trans (second_floor p t)) hs)

theorem stretch (S : Problem F p) {t : ℝ} (ht : t ∈ Icc p.a 0) (k : ℝ) :
    S.lam t * |k| ≤ factor S |k| * min 1 |k| := by
  have hl : S.lam t ≤ p.Q^S.Λ :=
    (le_add_of_nonneg_right (S.sl.nonnegative t ht)).trans
      (EvolutionSelected.upper S.sl.start_neg S.sl.lip.choose_spec.continuousOn
        S.sl.lipB.choose_spec.continuousOn S.sl.derivative t ht)
  refine (mul_le_mul_of_nonneg_right hl (abs_nonneg _)).trans ?_
  have hp : 0 ≤ p.Q^S.Λ := Real.rpow_nonneg (zero_le_one.trans p.w.large) _
  rcases le_total 1 |k| with h|h
  · rw [min_eq_left h,mul_one]
    exact le_add_of_nonneg_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hp)
  rw [min_eq_right h]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_of_le (by positivity)
    (le_mul_of_one_le_right hp (le_add_of_nonneg_right (abs_nonneg _)))) (abs_nonneg _)

theorem clamp_cont (p : Params) : Continuous p.clamp :=
  (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _

theorem path_data (S : Problem F p) (hμ : p.μ = (p.L^40)⁻¹)
    (k : ℝ) (V : LateSpace.Path F p) (z : C(p.I,ℂ)) :
    let G := input S |k| * size k V z
    Raw p.Q p.μ p.a p.T p.h p.r₀ p.ω (tiny p.L) |k| G G S.lam p.ρ
        (V ∘ p.clamp) (z ∘ p.clamp) ∧
    SourceJets p.Q p.μ p.T p.h p.r₀ p.ω (tiny p.L) |k| G G p.n₇ p.ρ
        (V ∘ p.clamp) (z ∘ p.clamp) := by
  intro G
  have hg : 0 ≤ G := mul_nonneg (input_nonneg S (abs_nonneg k)) (size_nonneg k V z)
  have hv := size_nonneg k V z
  have hh := factor_one S (abs_nonneg k)
  have hp := le_min zero_le_one (abs_nonneg k)
  have hc (t : ℝ) : min 1 |k| * ‖(z ∘ p.clamp) t‖ ≤
      factor S |k| * (min 1 |k| * ‖z‖) :=
    (mul_le_mul_of_nonneg_left (z.norm_coe_le_norm _) hp).trans
      (le_mul_of_one_le_left (mul_nonneg hp (norm_nonneg _)) hh)
  have hy (t : ℝ) (i : Fin 2) : val i ((V ∘ p.clamp) t) ≤ factor S |k| * ‖V‖ :=
    ((VerticalJet.norm_coord_le _ _ _ _).trans (V.norm_coe_le_norm _)).trans
      (le_mul_of_one_le_left (norm_nonneg _) hh)
  have ht' {t : ℝ} (ht : t ∈ Icc (-p.T) 0) : t ∈ p.I :=
    ⟨(p.ha.1.trans S.sl.join.1).trans ht.1,ht.2⟩
  have hj : SourceJets p.Q p.μ p.T p.h p.r₀ p.ω (tiny p.L) |k| G G p.n₇ p.ρ
      (V ∘ p.clamp) (z ∘ p.clamp) := by
    refine ⟨hg,hg,fun t ht => weighted S (ht' ht) ?_ hv (slot_floor hμ 0 _),
      fun t ht => weighted S (ht' ht) ?_ hv (slot_floor hμ 1 _)⟩
    · rw [size,mul_add]
      exact add_le_add (hy _ _) (hc _)
    rw [size,mul_add]
    exact le_add_of_le_of_nonneg (hy _ _) (by
      exact mul_nonneg (zero_le_one.trans hh) (mul_nonneg hp (norm_nonneg _)))
  refine ⟨hj.toRaw hg hg (V.continuous.comp (clamp_cont p)).aestronglyMeasurable
    (z.continuous.comp (clamp_cont p)).aestronglyMeasurable ?_ ?_,hj⟩
  · intro t ht
    have hm : t ∈ Icc p.a 0 := ⟨ht.1,ht.2.trans S.sl.join.2⟩
    refine weighted S ⟨p.ha.1.trans hm.1,hm.2⟩ ?_ hv (min_le_left _ _)
    rw [size,mul_add,← mul_assoc (factor S |k|) (min 1 |k|)]
    exact add_le_add ((V.norm_coe_le_norm _).trans (le_mul_of_one_le_left (norm_nonneg _) hh))
      (mul_le_mul (stretch S hm k) (z.norm_coe_le_norm _) (norm_nonneg _)
        (mul_nonneg (zero_le_one.trans hh) hp))
  intro t ht
  refine weighted S (ht' ht) ?_ hv (second_floor p _)
  rw [size,mul_add,← LateSpace.en_norm]
  have hu : ‖en F‖ ≤ factor S |k| :=
    le_add_of_le_of_nonneg (le_add_of_nonneg_left zero_le_one)
      (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans p.w.large) _) (by positivity))
  exact add_le_add (((en F).le_opNorm _).trans
    (mul_le_mul hu (V.norm_coe_le_norm _) (norm_nonneg _) (zero_le_one.trans hh))) (hc _)

open StripLinearNorm (Bounds slots discount loss constant)
open LateSelection.Scale (price powerCost)
open StripLinearHigh (coeff)

def gain (S : Problem F p) (Z C A b : ℝ) :=
  7 * constant (coeff A C) Z (price S A b) b * (3 + p.Q^(powerCost S))

/-- This constant only uses fixed scales and front data. The variable
time, shear and stretch paths do not enter the definition. -/
def K (S : Problem F p) (Z C A b : ℝ) (j : ℕ) :=
  bot p * (1+j) * gain S Z C A b * input S j

variable (d : Scale S Z C A b c₀)
include d

theorem gain_nonneg : 0 ≤ gain S Z C A b := by
  have hc := zero_le_one.trans (StripLinearNorm.constant_one (coeff A C) Z (price S A b) d.low)
  have hq := zero_le_one.trans p.w.large
  unfold gain
  positivity

theorem K_nonneg (j : ℕ) : 0 ≤ K S Z C A b j :=
  mul_nonneg (mul_nonneg (mul_nonneg (LateSpace.bot_pos p).le (by positivity))
    (gain_nonneg d)) (input_nonneg S (by positivity))

theorem slot_bound {G : ℝ → ℝ} {u : ℝ → LateSpace.Path F p}
    (hu : Bounds p.Q p.μ p.L p.a p.T p.h p.r₀ p.ω (coeff A C)
      Z (price S A b) (powerCost S) p.n₇ p.ρ (readPath u) G G G G) :
    ∀ᵐ k ∂mixed, k ≠ 0 →
      slots p.Q p.μ p.a p.T p.h p.r₀ p.ω p.n₇ p.ρ (readPath u k) p.L k ≤
        gain S Z C A b * G k := by
  filter_upwards [hu.estimates] with k hk
  intro hn
  obtain ⟨hg,_,_,_,he,hj⟩ := hk hn
  obtain ⟨hx,hy⟩ := StripLinearNorm.nonneg_slots (zero_lt_one.trans_le p.w.large)
    p.w.pos p.w.amp p.w.omega p.a p.T p.h |k| p.n₇ p.ρ (readPath u k)
  have hT : p.T = c₀*p.L/(S.l*p.μ) := by rw [d.duration,d.stretch]
  have hm := StripLinearNorm.pointwise (C := coeff A C) (D := price S A b)
    (z := StripLinearSplit.fi p.Q p.μ p.a p.T p.h p.r₀ p.ω |k| p.n₇ 1 p.ρ (readPath u k))
    p.hL d.low d.lower d.time d.rate p.w.large (powerCost S) |k| hx hy hg hg hg hg
  dsimp only at hm
  rw [← d.mu,← hT,← d.initial] at hm
  refine (hm he hj.1 hj.2).trans ?_
  have hD : loss p.L p.μ |k| ≤ 1 := by
    unfold loss
    split
    · exact inv_le_one_of_one_le₀ p.hL
    exact inv_le_one_of_one_le₀ (one_le_pow₀ p.hL)
  have hL : (p.L^37)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ p.hL)
  have hc := zero_le_one.trans (StripLinearNorm.constant_one (coeff A C) Z (price S A b) d.low)
  rw [gain,mul_assoc (7*_)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (add_le_add (add_le_add (mul_le_of_le_one_left hg hD)
    (mul_le_of_le_one_left (add_nonneg hg hg) hL)) le_rfl).trans_eq (by ring)

variable {f : Source F} {V : ℝ → LateSpace.Path F p} {z : ℝ → C(p.I,ℂ)}

/-- No integrability of the exponentially inflated frequency envelope
is needed here. It is only used at the frequency being estimated. -/
theorem bound (hl : Regular p f)
    (h : ∀ᵐ k ∂mixed, k ≠ 0 → ∀ r : p.I,
      f k (max p.a r) = V k r + GraphDuhamel.constant F (z k r)) (j : ℕ) :
    ∀ᵐ k ∂mixed.restrict (Icc (-(j:ℝ)) j),
      ‖S.result f k‖ ≤ K S Z C A b j * (‖V k‖ + min 1 |k| * ‖z k‖) := by
  let G := fun k => if k = 0 then 0 else input S |k| * size k (V k) (z k)
  have hG : G 0 = 0 := ite_eq_left rfl
  have hB := d.resolved (v := G) (v₀ := G) (v₁ := G) (w := G) (S.zero f)
    ⟨hG,hG,hG,hG⟩ (V := fun k => V k ∘ p.clamp) (z := fun k => z k ∘ p.clamp)
    (N := f) (by
      filter_upwards with k
      intro hk
      simp only [G,ite_eq_right hk]
      exact path_data S d.mu k (V k) (z k)) (by
      filter_upwards [h] with k hk
      intro hn
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have he : max p.a (p.clamp t : ℝ) = t := by
        change max p.a (max p.a (min t 0)) = t
        rw [min_eq_left ht.2,max_eq_right ht.1,max_eq_right ht.1]
      simpa only [he,Function.comp_apply] using hk hn (p.clamp t))
    hl.integrable hl.real (Eventually.of_forall fun _ _ => fun _ _ => rfl)
  filter_upwards [ae_restrict_of_ae (slot_bound d hB),ae_restrict_mem measurableSet_Icc] with k hu hk
  have hk' := abs_le.mpr hk
  have hs := size_nonneg k (V k) (z k)
  change _ ≤ _ * size k (V k) (z k)
  by_cases hn : k = 0
  · rw [hn,S.zero,norm_zero]
    exact mul_nonneg (K_nonneg d j) (size_nonneg _ _ _)
  have hx : ∀ t : p.I, S.result f k t = readPath (S.result f) k (max p.a t) := by
    intro t
    rw [readPath,p.clamp_max,S.extend]
  have hm : ‖S.result f k‖ ≤ ‖LateSpace.encode k (S.result f k)‖ := by
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t => ?_
    refine le_trans ?_ ((LateSpace.encode k (S.result f k)).norm_coe_le_norm t)
    change _ ≤ ‖p.factor k t • S.result f k t‖
    rw [norm_smul,Real.norm_of_nonneg (p.factor_pos _ _).le]
    exact le_mul_of_one_le_left (norm_nonneg _) (p.factor_one _ _)
  refine (hm.trans (LateSpace.density.lower k _)).trans ?_
  rw [LateSpace.density_encode _ _ _ hx,← mul_assoc]
  refine (mul_le_mul_of_nonneg_left (hu hn) (mul_nonneg (LateSpace.bot_pos p).le
    (by positivity))).trans ?_
  simp only [G,ite_eq_right hn]
  rw [K,← mul_assoc (bot p * (1 + |k|)) (gain S Z C A b),← mul_assoc (_ * gain S Z C A b) (input S |k|)]
  have hb := (LateSpace.bot_pos p).le
  have hg := gain_nonneg d
  have hi := input_nonneg S (abs_nonneg k)
  refine mul_le_mul_of_nonneg_right ?_ hs
  refine mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hk') hb) hg)
    (input_mono S (abs_nonneg k) hk') hi ?_
  positivity

omit d in
/-- Uniformity across distinct extended time intervals and coefficient
paths. No statement about their rates of convergence is required. -/
theorem K_congr {p' : Params} {S' : Problem F p'}
    (hq : p.Q = p'.Q) (hm : p.μ = p'.μ) (hr : p.r₀ = p'.r₀) (hw : p.ω = p'.ω)
    (hR : p.R = p'.R) (h₆ : p.n₆ = p'.n₆) (h₇ : p.n₇ = p'.n₇)
    (hα : S.α = S'.α) (hΛ : S.Λ = S'.Λ) :
    K S Z C A b = K S' Z C A b := by
  funext j
  simp only [K,bot,Params.ceiling,gain,input,factor,price,powerCost,hq,hm,hr,hw,hR,h₆,h₇,hα,hΛ]

end Gsqg.LateSelectorBound

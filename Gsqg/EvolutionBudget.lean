module

public import Gsqg.EvolutionFrozen
public import Gsqg.WeightedStable

@[expose] public section

/-!
# Uniform constants for the frozen comparison

Parts (i) and (iii) of Lemma 4.4. The upper bound on the frequency gap
keeps the two thresholds inside the small resonance window. Its lower
bound absorbs the shear displacement. Both estimates are for the
physical upper root in Lemma 2.11.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace Gsqg.EvolutionFrozen

open Weighted WeightedBlock WeightedProjection WeightedGroup ModeScale
open CriticalBand CriticalWindow Dispersion

variable {F : Front} {P : Data} {p : H F × H F}
variable {b l k μ T L B κ₀ H₀ R α c C d Z A M τ h U D₁ r₀ N : ℝ}
variable {G : ℝ → Pair F}

/-- Finite-scale comparisons used in the proof, including both critical
frequencies κ₀ and H₀ = κc(B). -/
structure Window (κ₀ H₀ R b l k μ T L B : ℝ) : Prop where
  large : 1 ≤ L
  lower : 0 < b
  small : b ≤ 1
  frequency : b ≤ l
  shift : l ≤ H₀
  cutoff : H₀ ≤ κ₀
  cap : κ₀ ≤ R
  gap : κ₀ - l ≤ b*μ/2
  band : k ∈ Ioc 0 (7/2)
  shear : B ≤ 1
  pos : 0 < μ
  unit : μ ≤ 1
  duration : 0 ≤ T
  time : T * (b*μ) ≤ L

section Window
variable (W : Window κ₀ H₀ R b l k μ T L B)
include W

lemma Window.l_pos : 0 < l := W.lower.trans_le W.frequency
lemma Window.x_pos : 0 < l*k := mul_pos W.l_pos W.band.1
lemma Window.r_pos : 0 < R := W.l_pos.trans_le ((W.shift.trans W.cutoff).trans W.cap)
lemma Window.x_cap : l*k ≤ 7/2 * R := by
  rw [mul_comm l]
  exact mul_le_mul W.band.2 ((W.shift.trans W.cutoff).trans W.cap) W.l_pos.le (by norm_num)

lemma Window.sides : l * (1-μ/2) ≤ H₀ ∧ H₀ ≤ l * (1+μ) := by
  have hle := mul_le_mul_of_nonneg_right W.frequency W.pos.le
  have hp := mul_pos W.lower W.pos
  constructor <;> linarith only [hle,hp,W.gap,W.shift,W.cutoff]

lemma Window.far (hκ : H₀ ≤ l*k) (hfar : μ < |k-1|) :
    κ₀ + b/2*μ ≤ l*k := by
  have hkk := (mul_le_mul_iff_right₀ W.l_pos).mp
    (show l*1 ≤ l*k by rw [mul_one]; exact W.shift.trans hκ)
  rw [abs_of_nonneg (sub_nonneg.mpr hkk)] at hfar
  linarith only [mul_le_mul_of_nonneg_left hfar.le W.l_pos.le,
    mul_le_mul_of_nonneg_right W.frequency W.pos.le, W.gap]

end Window

/-- The pointwise form of the weighted estimate, for arbitrary upper
bound N of the essential source norm. -/
def IntegralBound (F : Front) (P : Data) (p : H F × H F) (τ h T k μ L Z : ℝ) : Prop :=
  ∀ r₀ > 0, ∀ N ≥ 0, ∀ G : ℝ → Pair F, Source P.κ h r₀ T N G →
    ∀ s ∈ Icc (-T) 0, ‖solution F P p τ h T G s‖ ≤ budget Z k μ L / 4 * N * radius h r₀ s

def GroupBound (F : Front) (P : Data) (τ h T μ L U : ℝ) : Prop :=
  P.κ * τ ≤ h → ∀ t ∈ Icc 0 T, ‖S F P t‖ ≤ U * (L/μ) * Real.exp (h*t)

lemma budget_mono {Z' : ℝ} (hle : Z ≤ Z') (hL : 1 ≤ L) (hμ : 0 < μ) (k : ℝ) :
    budget Z k μ L ≤ budget Z' k μ L := by
  have := zero_lt_one.trans_le hL
  unfold budget
  split <;> gcongr

lemma IntegralBound.mono {Z' : ℝ}
    (hi : IntegralBound F P p τ h T k μ L Z) (hle : Z ≤ Z') (hL : 1 ≤ L) (hμ : 0 < μ) :
    IntegralBound F P p τ h T k μ L Z' := by
  intro r₀ hr N hN G hG s hs
  exact (hi r₀ hr N hN G hG s hs).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (budget_mono hle hL hμ k)
      (by norm_num)) hN) (radius_pos hr h s).le)

lemma GroupBound.mono {U' : ℝ}
    (hg : GroupBound F P τ h T μ L U) (hle : U ≤ U') (hL : 1 ≤ L) (hμ : 0 < μ) :
    GroupBound F P τ h T μ L U' := by
  intro hh t ht
  exact (hg hh t ht).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hle (div_nonneg (zero_le_one.trans hL) hμ.le))
      (Real.exp_pos _).le)

section Integral
variable (W : Window κ₀ H₀ R b l k μ T L B)
include W

theorem integral_near (hg : GroupBound F P τ h T μ L U)
    (hU : 0 ≤ U) (hh : P.κ * τ ≤ h) (hn : |k-1| ≤ μ) (p : H F × H F) :
    IntegralBound F P p τ h T k μ L (4*U/b) := by
  intro r₀ hr N hN G hG s hs
  have hb := W.lower
  have hμ := W.pos
  have hL := zero_lt_one.trans_le W.large
  have hu := unsplit hh hG hN (show 0 ≤ U * (L/μ) by positivity) hr hs p
    (fun t ht X => ((S F P t).le_of_opNorm_le (hg hh t ht) X).trans
      (mul_le_mul_of_nonneg_left (norm_le_starNorm P.hk X) (by positivity)))
  refine hu.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ hN) (radius_pos hr h s).le)
  rw [budget,ite_eq_left hn]
  apply (mul_le_mul_of_nonneg_left
    ((le_div_iff₀ (mul_pos hb hμ)).mpr W.time) (by positivity)).trans
  exact le_of_eq (by field_simp)

theorem integral_weak (hh : P.κ * τ ≤ h) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hL : ∀ t ∈ Icc 0 T, ∀ X, ‖S F P t X‖ ≤
      (A + M / weight k μ) * Real.exp (h*t) * starNorm P.κ X) (p : H F × H F) :
    IntegralBound F P p τ h T k μ L (4*(A+M)/b) := by
  intro r₀ hr N hN G hG s hs
  have hw := weight_pos W.pos k
  have hu := unsplit hh hG hN (by positivity) hr hs p hL
  exact hu.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (budget_bound hA hM W.lower W.pos W.unit W.large
      W.duration W.time k) hN) (radius_pos hr h s).le)

theorem integral_split (hp : RealPair F P τ p) (ht : 0 < τ)
    (hh : 0 ≤ h) (hstrict : h < P.κ * τ) (hg : Growth F P p τ A)
    (hproj : ∀ v, |v| = τ → ∀ X, weight k μ * ‖proj F p v X‖ ≤ M * starNorm P.κ X)
    (hM : 0 ≤ M) (hA : 0 ≤ A) :
    IntegralBound F P p τ h T k μ L (4*(A+M)/b) := by
  intro r₀ hr N hN G hG s hs
  rw [solution, ite_eq_left hstrict]
  exact scaled_split hp ht hh hstrict hg hproj hG hN hM hA hr hs W.lower W.pos W.unit
    W.large W.time

end Integral
def unstableFlat (b A M D : ℝ) := max (4*(A+2*M)/b) (4*shortCost b A D/b)
def stableFlat (b A M R : ℝ) := max (4*(0 + M/√(b/2))/b) (4*shortCost b A (7*R)/b)

lemma short_pos (hb : 0 < b) (hA : 0 < A) (hD : 0 ≤ D₁) :
    0 < shortCost b A D₁ := by
  unfold shortCost
  positivity

section Branch
variable (W : Window κ₀ H₀ R b l k μ T L B)
include W

theorem unstable_branch (hp : RealPair F P τ p) (ht : 0 < τ)
    (hh : 0 ≤ h) (hg : Growth F P p τ A) (hA : 0 < A) (hM : 0 < M)
    (hproj : h < P.κ * τ ∨ μ < |k-1| →
      ∀ v, |v| = τ → ∀ X, weight k μ * ‖proj F p v X‖ ≤ M * starNorm P.κ X)
    (hD : P.κ * (|m F P| + θ P) ≤ D₁) :
    IntegralBound F P p τ h T k μ L (unstableFlat b A M D₁) ∧
    GroupBound F P τ h T μ L (shortCost b A D₁) := by
  have hd := (mul_nonneg P.hk.le (add_nonneg (abs_nonneg _) (θ_pos P).le)).trans hD
  have hg' : GroupBound F P τ h T μ L (shortCost b A D₁) := by
    intro hle t htime
    apply (hg.full t).trans
    rw [abs_of_nonneg htime.1, mul_right_comm]
    have hl : loss F P t ≤ D₁*T := by
      refine (min_le_left ..).trans ?_
      rw [abs_of_nonneg htime.1]
      exact mul_le_mul hD htime.2 htime.1 hd
    refine mul_le_mul ?_ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle htime.1))
      (Real.exp_pos _).le (mul_nonneg (short_pos W.lower hA hd).le
        (div_nonneg (zero_le_one.trans W.large) W.pos.le))
    exact (mul_le_mul_of_nonneg_left (add_le_add_right hl _) hA.le).trans
      (short_scale hA.le hd W.lower W.pos W.unit W.large W.time)
  refine ⟨?_,hg'⟩
  rcases lt_or_ge h (P.κ*τ) with hs|hs
  · apply (integral_split W hp ht hh hs hg (hproj (.inl hs)) hM.le hA.le).mono
      _ W.large W.pos
    refine le_trans ?_ (le_max_left ..)
    exact div_le_div_of_nonneg_right (by linarith) W.lower.le
  rcases le_or_gt |k-1| μ with hn|hn
  · exact (integral_near W hg' (short_pos W.lower hA hd).le hs hn p).mono
      (le_max_right ..) W.large W.pos
  have hw := weight_pos W.pos k
  have hq : ∀ v, |v| = τ → ∀ X, ‖proj F p v X‖ ≤ M / weight k μ * starNorm P.κ X := by
    intro v hv X
    rw [div_mul_eq_mul_div,le_div_iff₀ hw,mul_comm]
    exact hproj (.inr hn) v hv X
  apply IntegralBound.mono (Z := 4*(A+2*M)/b) _ (le_max_left ..) W.large W.pos
  apply integral_weak W hs hA.le (mul_nonneg zero_le_two hM.le) _ p
  intro t htime X
  rw [mul_div_assoc]
  exact forward_weak hp ht hs hg hq htime.1 (by positivity) hA.le X

theorem stable_branch (hA : 0 < A) (hM : 0 < M) (hh : 0 ≤ h)
    (hκ : H₀ ≤ l*k) (h₀ : τ = 0)
    (hg : ∀ t, ‖S F P t‖ ≤ A * (1 + l*k*(1+B)*|t|))
    (hf : ∀ δ ∈ Ioc (0:ℝ) 1, κ₀ + δ ≤ l*k →
      ∀ t, ‖S F P t‖ ≤ M / √δ) (p : H F × H F) :
    IntegralBound F P p τ h T k μ L (stableFlat b A M R) ∧
    GroupBound F P τ h T μ L (shortCost b A (7*R)) := by
  have hd := W.r_pos
  have hd₁ : 0 ≤ 7*R := by positivity
  have hb := W.lower
  have hμ := W.pos
  have hg' : GroupBound F P τ h T μ L (shortCost b A (7*R)) := by
    intro _ t htime
    apply (hg t).trans
    rw [abs_of_nonneg htime.1]
    have hs : l*k*(1+B) ≤ 7*R := by
      have h := mul_le_mul_of_nonneg_left (add_le_add_right W.shear 1) W.x_pos.le
      linarith only [h,W.x_cap]
    have hl : l*k*(1+B)*t ≤ 7*R*T := mul_le_mul hs htime.2 htime.1 hd₁
    have hq := short_scale hA.le hd₁ W.lower W.pos W.unit W.large W.time
    refine ((mul_le_mul_of_nonneg_left (add_le_add_right hl _) hA.le).trans hq).trans
      (le_mul_of_one_le_right ?_ (Real.one_le_exp_iff.mpr (mul_nonneg hh htime.1)))
    exact mul_nonneg (short_pos hb hA hd₁).le
      (div_nonneg (zero_le_one.trans W.large) hμ.le)
  have hs : P.κ * τ ≤ h := by rwa [h₀,mul_zero]
  refine ⟨?_,hg'⟩
  rcases le_or_gt |k-1| μ with hn|hn
  · exact (integral_near W hg' (short_pos hb hA hd₁).le hs hn p).mono
      (le_max_right ..) W.large W.pos
  have hδ : b/2 * μ ∈ Ioc (0:ℝ) 1 := ⟨by positivity,
    (mul_le_of_le_one_right (by positivity) W.unit).trans (by linarith [W.small])⟩
  apply IntegralBound.mono (Z := 4*(0+M/√(b/2))/b) _ (le_max_left ..) W.large W.pos
  apply integral_weak W hs le_rfl (by positivity) _ p
  intro t htime X
  have hu := hf _ hδ (W.far hκ hn) t
  rw [Real.sqrt_mul (by positivity), ← div_div] at hu
  rw [zero_add,weight,ite_eq_right (not_le.mpr hn)]
  exact ((S F P t).le_opNorm X).trans (mul_le_mul
    (hu.trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp_iff.mpr (mul_nonneg hh htime.1)))) (norm_le_starNorm P.hk X)
    (norm_nonneg _) (by positivity))

end Branch

open SpectralBounds

def shearCap (L : ℝ) := Real.exp (Real.log L ^ 2) ^ (-(1/2) : ℝ)
def frequencyMin (K : ℝ) := min 1 (3/4*K)
def scaleQ (L : ℝ) := Real.exp (Real.log L ^ 2)

lemma frequencyMin_pos (hK : 0 < κ₀) : 0 < frequencyMin κ₀ :=
  lt_min zero_lt_one (by positivity)

lemma shearCap_le (L : ℝ) : shearCap L ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (Real.one_le_exp (sq_nonneg _)) (by norm_num)

/-- The lower bound μ²/C on the gap ensures λf is below κc(B);
the upper bound μ²/c puts κ₀ at most b μ/2 above λf. -/
theorem selected_window {κ₂ : ℝ} {φ : ℝ → ℝ} (ha : 0 < α) (h1 : α < 1)
    (ht : Thin α F) (D : RateData α κ₂ (critical ha h1 ht 0) c C φ)
    (hR : critical ha h1 ht 0 ≤ R) (hb : 0 < b) (hb' : b ≤ frequencyMin (critical ha h1 ht 0)) :
    ∀ᶠ L : ℝ in atTop,
      let μ := (L^40)⁻¹
      let l := D.frequency μ
      ∀ B ∈ Icc 0 (shearCap L), ∀ k ∈ Ioc 0 (7/2 : ℝ), ∀ c₀ ∈ Ioc 0 (1:ℝ),
        Window (critical ha h1 ht 0) (critical ha h1 ht B) R b l k μ (c₀*L/(l*μ)) L B := by
  let K := critical ha h1 ht 0
  obtain ⟨M,hM⟩ := critical_lipschitz ha h1
  have hlim : Tendsto (fun L : ℝ => (L^40)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop (by norm_num : (40:ℕ) ≠ 0)).inv_tendsto_atTop
  filter_upwards [eventually_ge_atTop 1, hlim.eventually (gt_mem_nhds D.muBound_pos),
    hlim.eventually (gt_mem_nhds (half_pos (mul_pos hb D.c_pos))),
    Band.shift_scale D.C_pos M.coe_nonneg] with L hL hsmall hgap hshift
  intro μ l B hB k hk c₀ hc₀
  have hL' := zero_lt_one.trans_le hL
  have hp : 0 < μ := by unfold μ; positivity
  have hm : μ ≤ 1 := hsmall.le.trans (min_le_left ..)
  obtain ⟨_,hlo,hhi,h₁,h₂,_⟩ := D.frequency_bounds hp hsmall.le
  have hl : b ≤ l := (hb'.trans (min_le_right ..)).trans hlo
  have hl' := hb.trans_le hl
  have he : critical ha h1 ht B ≤ K :=
    (critical_decreases ha h1 ht).antitoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hB.1) hB.1
  have hdist := (hM F ht).dist_le_mul B (mem_Ici.mpr hB.1) 0 (mem_Ici.mpr le_rfl)
  rw [Real.dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg hB.1,
    abs_of_nonpos (sub_nonpos.mpr he)] at hdist
  have hv : K - critical ha h1 ht B ≤ (1+(M:ℝ)) * shearCap L := by
    refine le_trans ?_ (mul_le_mul (le_add_of_nonneg_left zero_le_one)
      hB.2 hB.1 (by positivity))
    exact (by unfold K; linarith only [hdist])
  have hs : l ≤ critical ha h1 ht B := by
    have hq : K - critical ha h1 ht B < μ^2 / C := hv.trans_lt hshift
    change μ^2/C ≤ K - l at h₁
    linarith only [h₁,hq]
  have hd : K - l ≤ b*μ/2 := by
    apply h₂.trans
    rw [div_le_iff₀ D.c_pos]
    have hgap' : μ ≤ b*c/2 := hgap.le
    linarith only [mul_le_mul_of_nonneg_left hgap' hp.le]
  have hc := hc₀.1
  refine ⟨hL,hb,hb'.trans (min_le_left ..),hl,hs,he,hR,hd,hk,hB.2.trans (shearCap_le L),
    hp,hm,by positivity,?_⟩
  calc
    _ ≤ c₀*L/(l*μ) * (l*μ) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hl hp.le) (by positivity)
    _ = c₀*L := div_mul_cancel₀ _ (mul_pos hl' hp).ne'
    _ ≤ L := mul_le_of_le_one_left hL'.le hc₀.2

/-- The factor in part (iii) is polynomial in L even without a
lower cutoff for k. It is eventually bounded by Q itself. -/
theorem group_scale (U : ℝ) :
    ∀ᶠ L : ℝ in atTop, U * (L / (L^40)⁻¹) ≤ scaleQ L := by
  filter_upwards [eventually_ge_atTop U,eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 42)] with L hU hL hl
  have hp := zero_lt_one.trans_le hL
  calc
    _ ≤ L * (L / (L^40)⁻¹) := mul_le_mul_of_nonneg_right hU (by positivity)
    _ = L^42 := by rw [div_inv_eq_mul]; ring
    _ ≤ scaleQ L := by
      rw [scaleQ, ← Real.log_le_log_iff (by positivity) (Real.exp_pos _),
        Real.log_pow, Real.log_exp]
      push_cast
      nlinarith

section Physical
variable (ha : 0 < α) (h1 : α < 1)

def branchRate (ht : Thin α F) (hb : 0 ≤ B) (x : ℝ) :=
  Band.rate (critical ha h1 ht B) (physicalSquare ha h1 hb F) x

/-- The constants are fixed before k, μ, L, the duration and the data.
The two clauses share the same physical group and critical endpoint. -/
def Uniform (ht : Thin α F) (R b Z U : ℝ) : Prop :=
  ∀ B, ∀ hb : 0 ≤ B, ∀ l k μ T L,
    Window (critical ha h1 ht 0) (critical ha h1 ht B) R b l k μ T L B →
    let P := input ha h1 hb (l*k)
    let τ := branchRate ha h1 ht hb (l*k)
    IntegralBound F P (modes F P) τ (l*μ) T k μ L Z ∧
      GroupBound F P τ (l*μ) T μ L U

theorem uniform :
    ∃ ε > 0, ε ≤ 1/4 ∧ ∃ b > 0, ∃ R, ∃ Z > 0, ∃ U > 0,
      ∀ F : Front, ∀ ht : Thin α F, F.ε ≤ ε →
        b ≤ frequencyMin (critical ha h1 ht 0) ∧ critical ha h1 ht 0 ≤ R ∧
        Uniform ha h1 ht R b Z U := by
  obtain ⟨c,C,j,J,hc,hC,hj,_,hctrl⟩ := uniform_control ha h1
  obtain ⟨ε,hε,hε',he⟩ := choose_thickness h1
    (threshold_pos (d₀_pos ha h1) hc hC j J)
  obtain ⟨R,hR,hhigh⟩ := high_scale ha h1
  obtain ⟨A',hA',hs⟩ := WeightedStable.uniform_stable ha h1
  obtain ⟨M',hM',hh⟩ := WeightedStable.uniform_high ha h1
  let A := 1+groupCost (d₀ α) c C j
  let M := modeBound α R c C
  let D₁ := upper α * R^α + 2*R
  have hA : 0 < A := by
    have hc' := cost_pos hc hC
    have hm : 0 < modeCost c C := hc'.trans_le (le_max_right ..)
    unfold A groupCost stableCost
    positivity
  have hM : 0 < M := modeBound_pos hc hC α R
  have hd : 0 < D₁ := by
    have := upper_pos h1
    unfold D₁
    positivity
  obtain ⟨x,hx,hfloor⟩ := WeightedStable.threshold_floor ha h1
  let b := frequencyMin x
  have hb : 0 < b := frequencyMin_pos hx
  let Z := max (unstableFlat b A M D₁) (stableFlat b A' M' R)
  let U := max (shortCost b A D₁) (shortCost b A' (7*R))
  have hZ : 0 < Z := lt_max_of_lt_left (lt_max_of_lt_left (by positivity))
  have hU : 0 < U := lt_max_of_lt_left (short_pos hb hA hd.le)
  refine ⟨ε,hε,hε',b,hb,R,Z,hZ,U,hU,?_⟩
  intro F ht hF
  have he' := he _ ⟨F.small.1,hF⟩
  refine ⟨min_le_min le_rfl (mul_le_mul_of_nonneg_left
    (hfloor F ht 0 (left_mem_Icc.mpr zero_le_one)) (by norm_num)),
    critical_le ha h1 ht (le_refl 0) hR (hhigh R le_rfl),?_⟩
  intro B hB l k μ T L W P τ
  have hκ : P.κ = l*k := ite_eq_left W.x_pos
  have H := critical_spec ha h1 ht hB
  have hr := W.cutoff.trans W.cap
  have hp := mul_pos W.l_pos W.pos
  rcases lt_or_ge (l*k) (critical ha h1 ht B) with hx|hx
  · have hx' : l*k ∈ Ioo 0 (critical ha h1 ht B) := ⟨W.x_pos,hx⟩
    have heτ : τ = √(square F P) := ite_eq_left hx'
    rw [heτ]
    have hm : m F P < 0 := H.left _ hx'
    have hc' : Control F P (d₀ α) c C (error α F.ε) j J :=
      hctrl F (ht.small ha h1) (regime ha h1 hB (l*k)) rfl
    obtain ⟨_,_,hu,hp'⟩ := front_root hc'.bounds hm
    have he'' := hc'.estimates he' hm hu hp'
    have hgroup : Growth F P (modes F P) (√(square F P)) A :=
      group_estimates F P hc' hm hu hp' he''
    have hproj := bounds_of_control hc' he' hm hu hp'
    have hw : P.κ * (|m F P| + θ P) ≤ D₁ := short_factor H hr hx' W.shear
    have hpr : l*μ < P.κ * √(square F P) ∨ μ < |k-1| →
        ∀ v, |v| = √(square F P) → ∀ X,
        weight k μ * ‖proj F (modes F P) v X‖ ≤ M * starNorm P.κ X := by
      rw [hκ]
      exact fun h _ hv => physical_projector H hr hx' W.l_pos W.pos W.unit
        W.shear W.sides W.band hc hC hu hproj h hv
    obtain ⟨hi,hg⟩ := unstable_branch W hp' hu.positive hp.le hgroup hA hM hpr hw
    exact ⟨hi.mono (le_max_left ..) W.large W.pos, hg.mono (le_max_left ..) W.large W.pos⟩
  · have hz : τ = 0 := ite_eq_right (fun hm => hx.not_gt hm.2)
    have hg := (hs F ht B hB _ hx).2.1
    have hf : ∀ δ ∈ Ioc (0:ℝ) 1, critical ha h1 ht 0 + δ ≤ l*k →
        ∀ t, ‖S F P t‖ ≤ M' / √δ :=
      fun δ hδ hlt => hh F ht δ hδ _ hlt B hB
    obtain ⟨hi,hg'⟩ := stable_branch W hA' hM' hp.le hx hz hg hf (modes F P)
    exact ⟨hi.mono (le_max_right ..) W.large W.pos, hg'.mono (le_max_right ..) W.large W.pos⟩

end Physical
theorem budget_pos (hZ : 0 < Z) (hL : 0 < L) (hμ : 0 < μ) (k : ℝ) :
    0 < budget Z k μ L := by
  unfold budget
  split <;> positivity

theorem budget_cap (hZ : 0 < Z) (hL : 1 ≤ L) (k : ℝ) :
    budget Z k (L^40)⁻¹ L ≤ Z * L^82 := by
  have h₀ := zero_lt_one.trans_le hL
  have hμ : 0 < (L^40)⁻¹ := by positivity
  have hm : (L^40)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL)
  have hs : (L^40)⁻¹ ≤ √((L^40)⁻¹) := by
    exact Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_of_le_one_right hμ.le hm)
  have he : Z*L^2 / ((L^40)⁻¹)^2 = Z*L^82 := by
    rw [inv_pow,div_inv_eq_mul]
    ring
  unfold budget
  split
  · exact he.le
  · apply le_trans _ he.le
    rw [sq ((L^40)⁻¹)]
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left (le_self_pow₀ hL (by norm_num)) hZ.le)
      (by positivity) (mul_le_mul_of_nonneg_left hs hμ.le)

/-- The perturbation size in the comparison on J, uniformly in k. -/
theorem budget_small (hZ : 0 < Z) (hM : 0 ≤ M) :
    ∀ᶠ L : ℝ in atTop, ∀ k : ℝ,
      budget Z k (L^40)⁻¹ L * (M * shearCap L) ≤ 1/4 := by
  filter_upwards [eventually_ge_atTop (4*Z*M),eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 166)] with L hm hL hl
  intro k
  have h₀ := zero_lt_one.trans_le hL
  have hk := Real.exp_pos (Real.log L ^ 2)
  have hu : L^83 ≤ Real.exp (Real.log L ^ 2) ^ (1/2:ℝ) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow,
      Real.log_rpow hk, Real.log_exp]
    push_cast
    nlinarith
  rw [shearCap,Real.rpow_neg hk.le,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  calc
    _ ≤ Z * L^82 * M := mul_le_mul_of_nonneg_right (budget_cap hZ hL k) hM
    _ = 1/4 * ((4*Z*M)*L^82) := by ring
    _ ≤ 1/4 * (L*L^82) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hm (by positivity)) (by norm_num)
    _ ≤ _ := by rw [show L*L^82 = L^83 by ring]; gcongr

section Conclusion
variable (ha : 0 < α) (h1 : α < 1)

/-- Lemma 4.4(i),(iii) for the actual kernel and the upper root of 2.11.
The constant Z is chosen before the scales, the shear and the frequency.
The operator bound in (iii) has no need of the lower cutoff k₁. -/
theorem physical_frozen_uniform :
    ∃ ε > 0, ε ≤ 1/4 ∧ ∃ Z > 0, ∀ F : Front, ∀ ht : Thin α F, F.ε ≤ ε →
      ∀ κ₂ c C, ∀ D : RateData α κ₂ (critical ha h1 ht 0) c C
        (branchRate ha h1 ht (le_refl 0)),
      ∀ᶠ L : ℝ in atTop,
        let μ := (L^40)⁻¹
        let l := D.frequency μ
        3 ≤ Z*l ∧
        ∀ B, ∀ hb : 0 ≤ B, B ≤ shearCap L → ∀ k ∈ Ioc 0 (7/2 : ℝ),
        ∀ c₀ ∈ Ioc 0 (1:ℝ),
          let T := c₀*L/(l*μ)
          let P := input ha h1 hb (l*k)
          let τ := branchRate ha h1 ht hb (l*k)
          (∀ r₀ > 0, ∀ N ≥ 0, ∀ G : ℝ → Pair F, Source (l*k) (l*μ) r₀ T N G →
            ∀ s ∈ Icc (-T) 0,
              ‖solution F P (modes F P) τ (l*μ) T G s‖ ≤
                budget Z k μ L / 4 * N * radius (l*μ) r₀ s) ∧
          (l*k*τ ≤ l*μ → ∀ t ∈ Icc 0 T, ‖S F P t‖ ≤ scaleQ L * Real.exp (l*μ*t)) := by
  obtain ⟨ε,hε,hε',b,hbp,R,Z,hZ,U,_,h⟩ := uniform ha h1
  let Z' := max Z (3/b)
  have hZ' : 0 < Z' := hZ.trans_le (le_max_left ..)
  refine ⟨ε,hε,hε',Z',hZ',?_⟩
  intro F ht hF κ₂ c C D
  obtain ⟨hb,hR,hU⟩ := h F ht hF
  filter_upwards [selected_window ha h1 ht D hR hbp hb, group_scale U,
    D.scaled_frequency] with L hw hg hf
  intro μ l
  have hl : b ≤ l := (hb.trans (min_le_right ..)).trans hf.2.2.1
  refine ⟨((div_le_iff₀ hbp).mp (show 3/b ≤ Z' from le_max_right ..)).trans
    (mul_le_mul_of_nonneg_left hl hZ'.le),?_⟩
  intro B hb hB k hk c₀ hc₀ T P τ
  have W := hw B ⟨hb,hB⟩ k hk c₀ hc₀
  have hκ : P.κ = l*k := ite_eq_left W.x_pos
  obtain ⟨hi,hg'⟩ := hU B hb l k μ T L W
  constructor
  · intro r₀ hr N hN G hG s hs
    rw [← hκ] at hG
    exact (hi.mono (show Z ≤ Z' from le_max_left ..) W.large W.pos) r₀ hr N hN G hG s hs
  · intro hle t ht'
    rw [← hκ] at hle
    exact (hg' hle t ht').trans (mul_le_mul_of_nonneg_right hg (Real.exp_pos _).le)

/-- Version with constants specialized to a fixed front. -/
theorem physical_frozen :
    ∃ ε > 0, ε ≤ 1/4 ∧ ∀ F : Front, ∀ ht : Thin α F, F.ε ≤ ε →
      ∃ Z > 0, ∀ κ₂ c C, ∀ D : RateData α κ₂ (critical ha h1 ht 0) c C
        (branchRate ha h1 ht (le_refl 0)),
      ∀ᶠ L : ℝ in atTop,
        let μ := (L^40)⁻¹
        let l := D.frequency μ
        3 ≤ Z*l ∧
        ∀ B, ∀ hb : 0 ≤ B, B ≤ shearCap L → ∀ k ∈ Ioc 0 (7/2 : ℝ),
        ∀ c₀ ∈ Ioc 0 (1:ℝ),
          let T := c₀*L/(l*μ)
          let P := input ha h1 hb (l*k)
          let τ := branchRate ha h1 ht hb (l*k)
          (∀ r₀ > 0, ∀ N ≥ 0, ∀ G : ℝ → Pair F, Source (l*k) (l*μ) r₀ T N G →
            ∀ s ∈ Icc (-T) 0,
              ‖solution F P (modes F P) τ (l*μ) T G s‖ ≤
                budget Z k μ L / 4 * N * radius (l*μ) r₀ s) ∧
          (l*k*τ ≤ l*μ → ∀ t ∈ Icc 0 T, ‖S F P t‖ ≤ scaleQ L * Real.exp (l*μ*t)) := by
  obtain ⟨ε,hε,hε',Z,hZ,h⟩ := physical_frozen_uniform ha h1
  exact ⟨ε,hε,hε',fun F ht hF => ⟨Z,hZ,h F ht hF⟩⟩

/-- Nonemptiness of both inputs to the final statement. -/
theorem physical_inputs {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Front, ∃ ht : Thin α F, F.ε ≤ ε ∧
      ∃ κ₂ c C, RateData α κ₂ (critical ha h1 ht 0) c C
        (branchRate ha h1 ht (le_refl 0)) := by
  obtain ⟨e,he,he',ht⟩ := choose_thickness h1 (div_pos (d₀_pos ha h1) (by norm_num : (0:ℝ) < 8))
  obtain ⟨F,hF⟩ := front_exists (min e ε) (lt_min he hε) ((min_le_left ..).trans he')
  have hthin : Thin α F := by
    have hx := ht F.ε ⟨F.small.1,hF.trans_le (min_le_left ..)⟩
    unfold Thin
    linarith only [hx]
  have H := critical_spec ha h1 hthin (le_refl 0)
  exact ⟨F,hthin,hF.trans_le (min_le_right ..),
    (H.bottom le_rfl).selectors (hthin.small ha h1)⟩

end Conclusion
end Gsqg.EvolutionFrozen

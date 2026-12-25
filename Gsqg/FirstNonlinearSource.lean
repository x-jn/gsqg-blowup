module

public import Gsqg.FirstNonlinearAssembly
public import Gsqg.FirstParity

@[expose] public section

/-! # First-strip source estimates on represented nonlinear jets
Transfer from synthesized time slices to every particular coefficient
on the first grid. All powers are independent of the grid interval. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Gsqg.GraphFront
namespace Gsqg.FirstNonlinear
open Mixed (first)
open FirstAnalyticMajorant (size peak)
open VerticalJet (Jet component coord)
open GraphLinearJet (space)
open GraphLinear (Data tau energyConstant)
open GraphRemainder (polynomial residualTerm changes envelopeInput kernelCost)
open StarProduct (synth)
open Weighted (Front both)
open FirstSourceControl (Times R)
open FirstMass (Family Admissible nm)

set_option maxRecDepth 3600
set_option maxHeartbeats 750000

variable {I : Type*} {N : ℕ} {r : I → ℝ} {E : Set ℝ} [CompactSpace E]
    {L l B D : ℝ} {F : Front} {P : Data E}

abbrev Coeff (hN : 0 < N) (P : Data E) := space (first N hN) P.L E

structure Represents (hN : 0 < N) (P : Data E)
    (w u v : I → Coeff hN P) (G : I → ℝ → Jet E 1) : Prop where
  integrable : ∀ s, Integrable (G s) (first N hN)
  series : ∀ s t (y : E), HasSum (fun q => residualTerm P (w s) (u s) (v s) q t y)
    (component E 1 0 (synth (first N hN) (G s) t) y)

theorem Represents.grid {hN : 0 < N} {w u v : I → Coeff hN P}
    {G H : I → ℝ → Jet E 1} (hg : Represents hN P w u v G) (hh : Represents hN P w u v H) :
    ∀ s (j : ℤ), G s ((j:ℝ)/N) = H s ((j:ℝ)/N) := by
  intro s
  have hloc : VerticalJet.LocalPieces E := by
    rw [P.shape,ModeLeibniz.profile,Set.union_comm]
    unfold ModeLeibniz.plus ModeLeibniz.minus
    exact VerticalJet.localPieces_two_intervals (by linarith [P.signed.small.2])
  have huniq : UniqueDiffOn ℝ E := by rw [P.shape]; exact ModeLeibniz.unique P.signed.small.1
  have he := BackgroundRemainder.jet_unique (FirstNonlinearT.first_measure hN) hloc huniq
    (hg.integrable s) (hh.integrable s) (fun t y => (hg.series s t y).unique (hh.series s t y))
  exact Mixed.ae_atoms_iff.mp he

theorem jets_congr {G H : I → ℝ → Jet E 1}
    (h : ∀ s (j : ℤ), G s ((j:ℝ)/N) = H s ((j:ℝ)/N)) : jets N r G = jets N r H := by
  unfold jets size peak
  refine tsum_congr fun j => iSup_congr fun t => ?_
  simp only [h]

theorem energy_congr {G H : I → ℝ → Jet E 1}
    (h : ∀ s (j : ℤ), G s ((j:ℝ)/N) = H s ((j:ℝ)/N)) : energy P N r G = energy P N r H := by
  unfold energy size peak tau
  refine tsum_congr fun j => iSup_congr fun t => ?_
  simp only [h]

theorem input_small (hL : 1 ≤ L) {x : Family F} {u : Vector L F} (hx : Admissible L l N x)
    (he : ∀ t (j : ℤ), u t ((j:ℝ)/N) = x j t) :
    jets N (R L l) u ≤ ENNReal.ofReal (L^128)⁻¹ := by
  have hp := zero_lt_one.trans_le hL
  refine (input hL hx.cont he l).1.trans ((mul_le_mul_right hx.ball _).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

theorem input_diff (hL : 1 ≤ L) {x y : Family F} {u v : Vector L F}
    (hx : Admissible L l N x) (hy : Admissible L l N y)
    (he : ∀ t (j : ℤ), u t ((j:ℝ)/N) = x j t)
    (hf : ∀ t (j : ℤ), v t ((j:ℝ)/N) = y j t)
    {P : Data (both F)} (hp : P.p = Weighted.p F) :
    jets N (R L l) (u-v) ≤ ENNReal.ofReal (L^122)*nm L l N (x-y) ∧
    energy P N (R L l) (u-v) ≤ ENNReal.ofReal ((L^73)⁻¹)*nm L l N (x-y) := by
  rw [energy_eq hp]
  exact input hL (x := x-y) (u := u-v) (fun j => (hx.cont j).sub (hy.cont j))
    (by intro t j; simp only [Pi.sub_apply,he,hf]) l

theorem threshold (hD : 1 ≤ D) (hB : 0 ≤ B) (hL : 1 ≤ L)
    (hlarge : 32 * D * (B+2) ≤ L) :
    ENNReal.ofReal D * (ENNReal.ofReal (B * (L^78)⁻¹) + ENNReal.ofReal (L^128)⁻¹ +
      ENNReal.ofReal (L^128)⁻¹) ≤ 1/32 := by
  have hp := zero_lt_one.trans_le hL
  have hd := zero_lt_one.trans_le hD
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul hd.le]
  have hu : (L^78)⁻¹ ≤ L⁻¹ := inv_anti₀ hp (le_self_pow₀ hL (by norm_num))
  have hv : (L^128)⁻¹ ≤ L⁻¹ := inv_anti₀ hp (le_self_pow₀ hL (by norm_num))
  have h : D * (B * (L^78)⁻¹ + (L^128)⁻¹ + (L^128)⁻¹) ≤ 1/32 := by
    refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left hu hB) hv) hv) hd.le).trans ?_
    field_simp
    linarith
  refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
  rw [ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_one,ENNReal.ofReal_ofNat]

def quadCost (P : Data E) (D : ℝ) :=
  2 * (convCost D (2 * energyConstant P * polynomial 3) +
    convCost D (kernelCost P * polynomial 4))

theorem quadCost_lt (P : Data E) (D : ℝ) : quadCost P D < ⊤ := by
  have hk : kernelCost P < ⊤ := KernelSeries.factor_finite _ _ _
  have hp := GraphRemainder.polynomial_lt 3
  have hq := GraphRemainder.polynomial_lt 4
  unfold quadCost convCost energyConstant
  finiteness

theorem cutoffCost_lt (P : Data E) (D : ℝ) :
    convCost D (KernelJetCutoff.fullCost P 1 * polynomial 4) < ⊤ := by
  have hq := GraphRemainder.polynomial_lt 4
  unfold convCost KernelJetCutoff.fullCost KernelJetCutoff.cost
  finiteness

/-- The residual at the actual wave and time-dependent radius. -/
theorem Represents.quadratic_bound {P : Data (both F)} {hN : 0 < N}
    {w u v : Times L → Coeff hN P} {G : Vector L F}
    (hg : Represents hN P w u v G) (hp : P.p = Weighted.p F)
    (hD : 1 ≤ D) (hB : 0 ≤ B) (hL : 1 ≤ L)
    (hu : P.L ≤ D) (hl : 1 ≤ D*P.L) (hr : ∀ t, 0 ≤ R L l t)
    (hlarge : 32 * D * (B+2) ≤ L)
    (hw : jets N (R L l) (fun t => (w t).val) ≤ ENNReal.ofReal (B*(L^78)⁻¹))
    {x y : Family F} (hx : Admissible L l N x) (hy : Admissible L l N y)
    (he : ∀ t (j : ℤ), (u t).val ((j:ℝ)/N) = x j t)
    (hf : ∀ t (j : ℤ), (v t).val ((j:ℝ)/N) = y j t) :
    energy P N (R L l) G ≤ quadCost P D * ENNReal.ofReal (L^201)⁻¹ * nm L l N (x-y) ∧
    jets N (R L l) G ≤ quadCost P D * ENNReal.ofReal (L^6)⁻¹ * nm L l N (x-y) := by
  have hpos := zero_lt_one.trans_le hL
  have hu' := input_small hL hx (u := fun t => (u t).val) he
  have hv' := input_small hL hy (u := fun t => (v t).val) hf
  obtain ⟨hj,hen⟩ := input_diff hL hx hy (u := fun t => (u t).val) (v := fun t => (v t).val)
    he hf hp
  obtain ⟨H,hi,hs,hE,hJ⟩ := quadratic hN hr P hD hu hl w u v
    ((mul_le_mul_right (add_le_add (add_le_add hw hu') hv') _).trans (threshold hD hB hL hlarge))
  have hh : Represents hN P w u v H := ⟨hi,hs⟩
  rw [energy_congr (hg.grid hh),jets_congr (hg.grid hh)]
  have ha := add_le_add hu' hv'
  constructor
  · refine (energy_power hpos hE ha le_rfl hen).trans ?_
    exact mul_le_mul_left (mul_le_mul_left (mul_le_mul_right le_self_add (2:ℝ≥0∞)) _) _
  · refine (jet_power hpos hJ ha le_rfl hj).trans ?_
    exact mul_le_mul_left (mul_le_mul_left (mul_le_mul_right le_add_self (2:ℝ≥0∞)) _) _

theorem Represents.cutoff {hN : 0 < N}
    {w : I → Coeff hN P} {G H : I → ℝ → Jet E 1}
    (hg : Represents hN P 0 w 0 G)
    (hh : Represents hN (KernelCutoff.fullData P) 0 w 0 H)
    (hD : 1 ≤ D) (hB : 0 ≤ B) (hL : 1 ≤ L)
    (hu : P.L ≤ D) (hl : 1 ≤ D*P.L) (hr : ∀ t, 0 ≤ r t)
    (hlarge : 32 * D * (B+2) ≤ L)
    (hw : jets N r (fun t => (w t).val) ≤ ENNReal.ofReal (B*(L^78)⁻¹))
    {d : ℝ} {χ : ℝ → ℝ} (hd : 8 ≤ d)
    (hc : Measurable χ) (hcb : ∀ t, χ t ∈ Icc (0:ℝ) 1)
    (hc0 : ∀ t, |t| ≤ 1/2 → χ t = 1) (hP : P.χ = fun t => χ (t/d))
    {C : ℝ} (hC : 0 ≤ C)
    (hK : convCost D (KernelJetCutoff.fullCost P 1 * polynomial 4) ≤ ENNReal.ofReal C)
    (hsmall : C*B^2*d^(-1-P.α) ≤ (L^320)⁻¹) :
    jets N r (G-H) ≤ ENNReal.ofReal (L^476)⁻¹ := by
  have h := threshold hD hB hL hlarge
  obtain ⟨U,V,ui,vi,us,vs,hj⟩ := FirstNonlinear.cutoff hN hr P hD hu hl hd hc hcb hc0 hP w
    ((mul_le_mul_right ((hw.trans le_self_add).trans le_self_add) _).trans h)
  have hU : Represents hN P 0 w 0 U := ⟨ui,us⟩
  have hV : Represents hN (KernelCutoff.fullData P) 0 w 0 V := ⟨vi,vs⟩
  have e : ∀ s (j : ℤ), (G-H) s ((j:ℝ)/N) = (U-V) s ((j:ℝ)/N) := by
    intro s j
    simp only [Pi.sub_apply,hg.grid hU,hh.grid hV]
  rw [jets_congr e]
  exact hj.trans (cutoff_power hL _ P hw hC hB (by linarith : 0 < d) hK hsmall)

/-- Shrinking the physical period by a fixed factor in the cutoff
does not affect the required decay. -/
theorem cut_large {C α : ℝ} (ha : 0 < α) (h₁ : α < 1) (hC : 0 ≤ C) (A B : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ l ∈ Ioc 0 A,
      let p := 2*Real.pi / (l/(FirstScale.waveCount α L:ℝ))
      C*B^2*(p/8)^(-1-α) ≤ (L^320)⁻¹ := by
  filter_upwards [eventually_ge_atTop (1:ℝ), FirstNonlinearCut.cost ha h₁
    (show 0 ≤ C*B^2/(8:ℝ)^(-1-α) by positivity) A] with L hL hs
  intro l hl p
  have hp : 0 ≤ p := by unfold p; have := hl.1; positivity
  rw [Real.div_rpow hp (by norm_num),show ∀ a b c : ℝ, a*(b/c) = a/c*b by
    intros; ring]
  have hpos := zero_lt_one.trans_le hL
  exact (hs l hl).2.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hL (by norm_num)))

open FirstMass (factor)
open KernelJetCutoff (fullCost)

def cutoffCost (D : ℝ) (P : Data E) :=
  (convCost D (fullCost P 1 * polynomial 4)).toReal

theorem cutoffCost_bound (D : ℝ) (P : Data E) :
    convCost D (fullCost P 1 * polynomial 4) ≤ ENNReal.ofReal (cutoffCost D P) :=
  (ENNReal.ofReal_toReal (cutoffCost_lt P D).ne).ge

/-- Simultaneous thresholds for the residual, zero image and
contraction bounds. -/
theorem uniform_rates (P : Data E) (B D A C Z M : ℝ) {a : ℝ≥0∞} (ha : a < ⊤) :
    ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ 32 * D * (B+2) ≤ L ∧
      4*factor C Z M*35 ≤ ENNReal.ofReal L ∧
      4*factor C Z M*(a+5*quadCost P D+25) ≤ ENNReal.ofReal L ∧
      ∀ l ∈ Ioc 0 A,
        let p := 2*Real.pi / (l/(FirstScale.waveCount P.α L:ℝ))
        cutoffCost D P*B^2*(p/8)^(-1-P.α) ≤ (L^320)⁻¹ := by
  have hq := quadCost_lt P D
  have hf : factor C Z M < ⊤ := ENNReal.ofReal_lt_top
  have hk : a+5*quadCost P D+25 < ⊤ := by finiteness
  filter_upwards [eventual hf hk,eventually_ge_atTop (32 * D * (B+2)),
    cut_large P.small P.upper (show 0 ≤ cutoffCost D P from ENNReal.toReal_nonneg) A B]
    with L hs hlarge hcut
  exact ⟨hs.1,hlarge,hs.2.1,hs.2.2,hcut⟩

end Gsqg.FirstNonlinear

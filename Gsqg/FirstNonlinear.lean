module

public import Gsqg.KernelJetCutoff
public import Gsqg.SourceMajorant
public import Gsqg.FirstMass
public import Gsqg.FirstAnalyticMajorant

@[expose] public section

/-!
# Time-uniform first-strip bounds for the nonlinear source

Use the same analytic radius on the two distinguished inputs and on
each factor of the enveloping series. Atomic support permits arbitrary
time suprema on the lattice, including discontinuous choices off the grid.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
open Gsqg.Mixed (first)
open Gsqg.FirstAnalyticMajorant (size peak)
open Gsqg.Wiener (joint analytic horizontal envelope bracket sandwich)
open Gsqg.SourceMajorant (Scaled)
open Gsqg.GraphFrequency (StripMeasure)
open Gsqg.VerticalJet (Jet component coord)
open Gsqg.GraphLinearJet (space)
open Gsqg.GraphLinear (Data tau)
open Gsqg.GraphRemainder (polynomial residualTerm changes envelopeInput kernelCost)
open Gsqg.KernelSeries (density)
open Gsqg.StarProduct (synth)

namespace Gsqg.FirstNonlinear
set_option maxRecDepth 3600
set_option maxHeartbeats 750000

variable {I : Type*} {N : ℕ} {r : I → ℝ} {E : Set ℝ} [CompactSpace E]
    {f g u v : I → ℝ → ℝ≥0∞} {K : ℝ≥0∞}

def plain (N : ℕ) (r : I → ℝ) (f : I → ℝ → ℝ≥0∞) :=
  ∑' j : ℤ, ⨆ t, analytic (r t) ((j:ℝ)/N) * f t ((j:ℝ)/N)

theorem atomic (hN : 0 < N) (f : ℝ → ℝ≥0∞) : AEMeasurable f (first N hN) := by
  unfold first Mixed.atoms
  exact aemeasurable_sum_measure_iff.mpr fun _ => aemeasurable_dirac

theorem plain_bound (hN : 0 < N)
    (hf : ∀ t, Measurable (f t)) :
    ∃ M, (∀ t, Scaled (first N hN) (r t) (f t) 1 M) ∧
      bracket (first N hN) 0 M = plain N r f := by
  let H := fun k => ⨆ t, analytic (r t) k * f t k
  have h := atomic hN H
  refine ⟨h.mk H,fun t => ⟨hf t,h.measurable_mk,?_⟩,?_⟩
  · filter_upwards [h.ae_eq_mk] with k hk
    rw [one_smul,← hk]
    exact le_iSup (fun s => analytic (r s) k * f s k) t
  rw [Wiener.bracket_eq h.measurable_mk]
  simp only [analytic,zero_mul,Real.exp_zero,ENNReal.ofReal_one,mul_one]
  rw [← lintegral_congr_ae h.ae_eq_mk]
  simp only [first,Mixed.atoms,lintegral_sum_measure,lintegral_dirac,Mixed.firstGrid_apply]
  rfl

theorem same_time (hN : 0 < N) (hf : ∀ t, Measurable (f t)) (t : I) :
    bracket (first N hN) (r t) (f t) ≤ plain N r f := by
  rw [Wiener.bracket_eq (hf t)]
  simp only [first,Mixed.atoms,lintegral_sum_measure,lintegral_dirac,Mixed.firstGrid_apply]
  refine tsum_le_tsum fun j => ?_
  rw [mul_comm]
  exact le_iSup (fun s => analytic (r s) ((j:ℝ)/N) * f s ((j:ℝ)/N)) t


theorem plain_add (N : ℕ) (r : I → ℝ) (u v : I → ℝ → ℝ≥0∞) :
    plain N r (fun t => u t + v t) ≤ plain N r u + plain N r v := by
  unfold plain
  rw [← tsum_add]
  refine tsum_le_tsum fun j => iSup_le fun t => ?_
  simp only [Pi.add_apply,mul_add]
  exact add_le_add (le_iSup (fun s => analytic (r s) ((j:ℝ)/N)*u s ((j:ℝ)/N)) t)
    (le_iSup (fun s => analytic (r s) ((j:ℝ)/N)*v s ((j:ℝ)/N)) t)

theorem plain_sandwich (hN : 0 < N) (hr : ∀ t, 0 ≤ r t)
    (hu : ∀ t, Measurable (u t)) (hg : ∀ t, Measurable (g t)) (hv : ∀ t, Measurable (v t))
    (hs : plain N r g ≤ 1/32)
    (h : ∀ t, ∀ᵐ k ∂first N hN,
      f t k ≤ K * sandwich (first N hN) (u t) (envelope (first N hN) (g t)) (v t) k) :
    plain N r f ≤ K * (2 * plain N r u * plain N r v) := by
  obtain ⟨U,hU,hu'⟩ := plain_bound (r := r) hN hu
  obtain ⟨M,hM,hm'⟩ := plain_bound (r := r) hN hg
  obtain ⟨V,hV,hv'⟩ := plain_bound (r := r) hN hv
  have hm : StripMeasure (first N hN) := Or.inr ⟨N,hN,rfl⟩
  rw [← hu',← hv']
  refine le_trans ?_ (mul_le_mul_right (Wiener.bracket_sandwich (GraphCoupling.conv hm)
    (GraphCoupling.zero hm) le_rfl (hm'.trans_le hs) U V) K)

  rw [Wiener.bracket_eq (Wiener.measurable_sandwich _ _ _ _)]
  simp only [analytic,zero_mul,Real.exp_zero,ENNReal.ofReal_one,mul_one]
  simp only [first,Mixed.atoms,lintegral_sum_measure,lintegral_dirac,Mixed.firstGrid_apply]
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun j => iSup_le fun t => ?_
  have ht := (hU t).three ((hM t).series hm (hr t)) (hV t) hm (hr t)
  have hi := Mixed.ae_atoms_iff.mp ht.bound j
  simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,one_mul,Mixed.firstGrid_apply] at hi
  refine (mul_le_mul_right (Mixed.ae_atoms_iff.mp (h t) j) _).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_right hi K


variable {L D : ℝ}

def moment (L : ℝ) (g : I → ℝ → ℝ≥0∞) (t : I) (k : ℝ) :=
  g t k * (1 + horizontal L k)

theorem size_le (hL : 0 ≤ L) (hD : 1 ≤ D) (h : 1 ≤ D*L) :
    size N r f ≤ ENNReal.ofReal D * plain N r (moment L f) := by
  unfold size peak plain
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun j => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_mono fun t => ?_
  let k := (j:ℝ)/N
  have hd := zero_le_one.trans hD
  have hconv : 1+horizontal 1 k ≤ ENNReal.ofReal D * (1+horizontal L k) := by
    rw [horizontal,horizontal,one_mul,← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (by norm_num) (by positivity),
      ← ENNReal.ofReal_add (by norm_num) (by positivity),← ENNReal.ofReal_mul hd]
    exact ENNReal.ofReal_le_ofReal (by nlinarith only [hD,mul_le_mul_of_nonneg_right h (abs_nonneg k)])
  rw [joint,pow_one,moment]
  refine (mul_le_mul_left (mul_le_mul_right hconv _) _).trans_eq ?_
  ac_rfl

theorem plain_le (hL : 0 ≤ L) (hD : 1 ≤ D) (h : L ≤ D) :
    plain N r (moment L f) ≤ ENNReal.ofReal D * size N r f := by
  unfold size peak plain
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun j => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_mono fun t => ?_
  let k := (j:ℝ)/N
  have hd := zero_le_one.trans hD
  have hconv : 1+horizontal L k ≤ ENNReal.ofReal D * (1+horizontal 1 k) := by
    rw [horizontal,horizontal,one_mul,← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (by norm_num) (by positivity),
      ← ENNReal.ofReal_add (by norm_num) (by positivity),← ENNReal.ofReal_mul hd]
    exact ENNReal.ofReal_le_ofReal (by nlinarith only [hD,mul_le_mul_of_nonneg_right h (abs_nonneg k)])
  rw [joint,pow_one,moment]
  refine (mul_le_mul_right (mul_le_mul_right hconv _) _).trans_eq ?_
  ac_rfl


def jets (N : ℕ) (r : I → ℝ) (x : I → ℝ → Jet E 1) :=
  size N r (fun t k => ‖x t k‖ₑ)

def energy (P : Data E) (N : ℕ) (r : I → ℝ) (x : I → ℝ → Jet E 1) :=
  size N r (fun t => tau P (x t))

theorem jets_plain (hL : 0 ≤ L) (hD : 1 ≤ D) (hl : L ≤ D) (x : I → ℝ → Jet E 1) :
    plain N r (fun t => density L (x t)) ≤ ENNReal.ofReal D * jets N r x :=
  plain_le (f := fun t k => ‖x t k‖ₑ) hL hD hl

theorem plain_jets (hL : 0 ≤ L) (hD : 1 ≤ D) (hl : 1 ≤ D*L) (x : I → ℝ → Jet E 1) :
    jets N r x ≤ ENNReal.ofReal D * plain N r (fun t => density L (x t)) :=
  size_le (f := fun t k => ‖x t k‖ₑ) hL hD hl

def convCost (D : ℝ) (C : ℝ≥0∞) := 2 * C * (ENNReal.ofReal D)^3

theorem product {a b d z A B C : ℝ≥0∞}
    (ha : a ≤ d*A) (hb : b ≤ d*B) (hz : z ≤ C * (2*a*b)) :
    d*z ≤ 2*C*d^3*(A*B) := by
  refine (mul_le_mul_right (hz.trans (mul_le_mul_right
    (mul_le_mul' (mul_le_mul_right ha 2) hb) _)) d).trans_eq ?_
  ring


open Gsqg.AnalyticGraph (mass)
open Gsqg.KernelCutoff (fullData)

theorem actual_size (hN : 0 < N) (hr : ∀ t, 0 ≤ r t) (x : I → ℝ → Jet E 1)
    (t : I) (L : ℝ) :
    mass (first N hN) 1 0 L (x t) ≤ plain N r (fun s => density L (x s)) := by
  simp only [mass,first,Mixed.atoms,lintegral_sum_measure,lintegral_dirac,Mixed.firstGrid_apply]
  refine tsum_le_tsum fun j => le_trans ?_ (le_iSup (fun s =>
    analytic (r s) ((j:ℝ)/N)*density L (x s) ((j:ℝ)/N)) t)
  rw [joint,pow_one,density,mul_left_comm]
  refine mul_le_mul_left ?_ _
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (hr t) (abs_nonneg _)))

variable {d : ℝ} {χ : ℝ → ℝ}

theorem cutoff (hN : 0 < N) (hr : ∀ t, 0 ≤ r t)
    (P : Data E) (hD : 1 ≤ D) (hu : P.L ≤ D) (hl : 1 ≤ D*P.L)
    (hd : 8 ≤ d) (hc : Measurable χ) (hcb : ∀ t, χ t ∈ Icc (0:ℝ) 1)
    (hc0 : ∀ t, |t| ≤ 1/2 → χ t = 1) (hP : P.χ = fun t => χ (t/d))
    (x : I → space (first N hN) P.L E)
    (hs : ENNReal.ofReal D * jets N r (fun t => (x t).val) ≤ 1/32) :
    ∃ U V : I → ℝ → Jet E 1,
      (∀ s, Integrable (U s) (first N hN)) ∧ (∀ s, Integrable (V s) (first N hN)) ∧
      (∀ s t (y : E), HasSum (fun q => residualTerm P 0 (x s) 0 q t y)
        (component E 1 0 (synth (first N hN) (U s) t) y)) ∧
      (∀ s t (y : E), HasSum (fun q => residualTerm (fullData P) 0 (x s) 0 q t y)
        (component E 1 0 (synth (first N hN) (V s) t) y)) ∧
      jets N r (U-V) ≤ convCost D (KernelJetCutoff.fullCost P d * polynomial 4) *
        (jets N r (fun t => (x t).val) * jets N r (fun t => (x t).val)) := by

  let μ := first N hN
  let X := fun t => (x t).val
  let U := fun t => density P.L (X t)
  have hm : StripMeasure μ := Or.inr ⟨N,hN,rfl⟩
  have hh := jets_plain (N := N) (r := r) P.scale hD hu X
  have hx (s : I) : mass μ 1 0 P.L (X s) ≤ 1/32 :=
    (actual_size hN hr X s P.L).trans (hh.trans hs)
  have hz : ‖(0 : Jet E 1)‖ₑ = 0 := by rw [← ofReal_norm,norm_zero,ENNReal.ofReal_zero]
  have hzero : mass μ 1 0 P.L (0 : space μ P.L E).val = 0 := by simp [hz,mass]
  have hz' : density P.L (0 : space μ P.L E).val = 0 := by
    funext k
    simp [density,hz]
  choose A B hA hB ha hb he using fun s =>
    KernelJetCutoff.represented_remainder P (0 : space μ P.L E) (x s)
      hm hd hc hcb hc0 hP (by rw [hzero,zero_add]; exact hx s)
  refine ⟨A,B,fun s => (hA s).integrable le_rfl,fun s => (hB s).integrable le_rfl,
    ha,hb,(plain_jets P.scale hD hl _).trans ?_⟩
  have hU (s : I) : Measurable (U s) := KernelSeries.measurable_density (x s).property.1 P.L
  refine product hh hh (plain_sandwich hN hr hU hU hU (hh.trans hs) ?_)
  intro t
  filter_upwards [he t] with k hk
  simpa only [Pi.sub_apply,hz',zero_add] using hk.2.2


section Input
open Weighted (Front both)
open GraphBounds (weightedNorm)
open GraphFront (phi)
open FirstLinearSplit (fv_nonneg fi_nonneg value_bound energy_bound)
open FirstAnalytic (rho)
open FirstMass (Family nm p)
open scoped Gsqg.GraphFront

variable {F : Front} {l k : ℝ} {x : ℝ → Jet (both F) 1}

private theorem slot (hL : 1 ≤ L) (l : ℝ) (hk : 0 ≤ k)
    (hx : ContinuousOn x (Icc (-(L^40)) 0))
    (t : Icc (-(L^40)) (0:ℝ)) :
    let a := (1+k) * Real.exp (rho l (L^40) t*k)
    a * ‖x t‖ ≤ L^122 * FirstMass.size L l k x ∧
    a * weightedNorm (phi F) (x t) ≤ (L^73)⁻¹ * FirstMass.size L l k x := by
  intro a
  have hp := zero_lt_one.trans_le hL
  let T := L^40
  let μ := T⁻¹
  let r₀ := (L^78)⁻¹
  let ω := StripLinearNorm.discount L μ k
  let X := FirstAnalytic.fv l T k r₀ x
  let Y := FirstLinearSplit.fi l T k r₀ μ 0 x
  let Z := FirstLinearSplit.fi l T k r₀ μ 1 x
  have ht : 0 < T := pow_pos hp _
  have hμ : 0 < μ := inv_pos.mpr ht
  have hr : 0 < r₀ := inv_pos.mpr (pow_pos hp _)
  have hX : 0 ≤ X := fv_nonneg ht.le hx hr l k
  have hY : 0 ≤ Y := fi_nonneg ht.le hx hr hμ l k 0
  have hZ : 0 ≤ Z := fi_nonneg ht.le hx hr hμ l k 1
  have hw : (L^5)⁻¹ ≤ ω := by
    unfold ω StripLinearNorm.discount
    split
    · exact le_rfl
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hL)
  have hω : 0 ≤ ω := (inv_nonneg.mpr (pow_nonneg hp.le _)).trans hw

  have es : FirstMass.size L l k x = (1+k) * (ω*X + Y + Z) := rfl
  have h₀ : r₀ * (μ^3)⁻¹ = L^42 := by unfold μ T r₀; field_simp
  have h₁ : r₀ * (μ^5)⁻¹ = L^122 := by unfold μ T r₀; field_simp
  have h₂ : r₀ = (L^73)⁻¹ * (L^5)⁻¹ := by unfold r₀; field_simp
  have h₃ : 0 ≤ 1+k := by positivity
  rw [es]
  constructor
  · unfold a
    rw [mul_assoc,mul_left_comm (L^122),VerticalJet.norm_eq_sum,Fin.sum_univ_two,mul_add]
    refine mul_le_mul_of_nonneg_left ?_ h₃
    have hsum := add_le_add (value_bound hx hr hμ l k 0 t.property)
      (value_bound hx hr hμ l k 1 t.property)
    refine hsum.trans ?_
    change r₀*(μ^3)⁻¹*Y+r₀*(μ^5)⁻¹*Z ≤ _
    rw [h₀,h₁,mul_add (L^122)]
    exact add_le_add (mul_le_mul (pow_le_pow_right₀ hL (by norm_num))
      (le_add_of_nonneg_left (mul_nonneg hω hX)) hY (by positivity)) le_rfl
  · unfold a
    rw [mul_assoc,mul_left_comm ((L^73)⁻¹)]
    refine mul_le_mul_of_nonneg_left ((energy_bound hx hr l k t.property).trans ?_) h₃
    change r₀*X ≤ _
    rw [h₂,mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg
      (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right hw hX) hY) hZ) (by positivity)

private theorem joint_first (r k : ℝ) : joint 1 r 1 k =
    ENNReal.ofReal ((1+|k|)*Real.exp (r*|k|)) := by
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add (by positivity) (abs_nonneg _)]
  simp only [joint,horizontal,analytic,one_mul,pow_one,ENNReal.ofReal_one]
  exact mul_comm _ _

theorem input (hL : 1 ≤ L) {x : Family F}
    {u : Icc (-(L^40)) (0:ℝ) → ℝ → Jet (both F) 1}
    (hc : ∀ j, ContinuousOn (x j) (Icc (-(L^40)) 0))
    (he : ∀ t (j : ℤ), u t ((j:ℝ)/N) = x j t) (l : ℝ) :
    let r := fun t : Icc (-(L^40)) (0:ℝ) => rho l (L^40) t
    jets N r u ≤ ENNReal.ofReal (L^122)*nm L l N x ∧
    size N r (fun t k => ENNReal.ofReal (weightedNorm (phi F) (u t k))) ≤
      ENNReal.ofReal ((L^73)⁻¹)*nm L l N x := by
  intro r
  have hp := zero_lt_one.trans_le hL
  constructor
  · rw [nm,← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun j => iSup_le fun t => ?_
    dsimp only
    rw [joint_first,he t j,← ofReal_norm,← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (slot hL l (abs_nonneg _) (hc j) t).1
  · rw [nm,← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun j => iSup_le fun t => ?_
    dsimp only
    rw [joint_first,he t j,← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (slot hL l (abs_nonneg _) (hc j) t).2

end Input


section Powers
private theorem mono4 {a b c d e f : ℝ≥0∞} (ha : a ≤ d) (hb : b ≤ e) (hc : c ≤ f) :
    a * (b*c) ≤ d * (e*f) := mul_le_mul' ha (mul_le_mul' hb hc)

theorem energy_power {C d x y z p : ℝ≥0∞} (hL : 0 < L)
    (hz : z ≤ C * (p * y)) (hu : p ≤ x+x)
    (hx : x ≤ ENNReal.ofReal (L^128)⁻¹)
    (hy : y ≤ ENNReal.ofReal (L^73)⁻¹*d) :
    z ≤ (2*C)*ENNReal.ofReal (L^201)⁻¹*d := by
  refine hz.trans ((mono4 le_rfl (hu.trans (add_le_add hx hx)) hy).trans_eq ?_)
  rw [← two_mul,show L^201 = L^128*L^73 by rw [← pow_add],mul_inv,
    ENNReal.ofReal_mul (by positivity)]
  ac_rfl

theorem jet_power {C d x y z p : ℝ≥0∞} (hL : 0 < L)
    (hz : z ≤ C * (p * y)) (hu : p ≤ x+x)
    (hx : x ≤ ENNReal.ofReal (L^128)⁻¹)
    (hy : y ≤ ENNReal.ofReal (L^122)*d) :
    z ≤ (2*C)*ENNReal.ofReal (L^6)⁻¹*d := by
  refine hz.trans ((mono4 le_rfl (hu.trans (add_le_add hx hx)) hy).trans_eq ?_)
  have he : ENNReal.ofReal (L^6)⁻¹ = ENNReal.ofReal (L^128)⁻¹*ENNReal.ofReal (L^122) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  rw [← two_mul,he]
  ac_rfl

end Powers

end Gsqg.FirstNonlinear

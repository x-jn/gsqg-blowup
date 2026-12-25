module

public import Gsqg.PeriodicReal
public import Gsqg.PeriodicCompression
public import Gsqg.PeriodicSplit
public import Gsqg.PeriodicHigh
public import Gsqg.PeriodicVariation

@[expose] public section

/-!
# The actual low plane and its dual coordinates

No spectral projection is differentiated. The positive cross pairing
of the two real vectors gives exact coordinates on the resonant plane.
-/

noncomputable section

open Gsqg.Weighted Gsqg.PeriodicReal Gsqg.PeriodicCompression Gsqg.PeriodicSplit
open Gsqg.WeightedBlock (Data K D)
open Gsqg.FrozenParam (shear)
open scoped InnerProductSpace Topology

namespace Gsqg.PeriodicModes

variable {F : Front} {W : Data} {ρ : ℝ} {x y : real F}

structure Mode (W : Data) (ρ : ℝ) (x y : real F) : Prop where
  positive : 0 < ρ
  dx : D F W x = ρ • (y : H F)
  ky : K F W y = ρ • (x : H F)
  pairing : 0 < ⟪(y : H F),(x : H F)⟫_ℝ
  gap : ⟪(y : H F),shear F y⟫_ℝ < ⟪(x : H F),shear F x⟫_ℝ

private theorem symmetric {L : H F →L[ℂ] H F} (h : IsSelfAdjoint L)
    (r s : H F) : ⟪r,L s⟫_ℝ = ⟪L r,s⟫_ℝ := by
  have hr (x y : H F) : ⟪x,y⟫_ℝ = (⟪x,y⟫_ℂ).re :=
    (real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two x y).trans
      (re_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two
        (𝕜 := ℂ) x y).symm
  rw [hr,hr]
  exact congrArg Complex.re ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp h) r s).symm

variable (h : Mode W ρ x y)
include h

theorem Mode.pair : Pairing (A F W) (W.κ*ρ) (u F x) (v F y) (p F x y) (q F x y) := by
  constructor
  · apply Prod.ext <;> apply Subtype.ext
    · rw [A_fst]
      change W.κ • -(K F W 0) = (W.κ*ρ) • (0 : H F)
      simp
    · rw [A_snd]
      change W.κ • D F W x = (W.κ*ρ) • (y : H F)
      rw [h.dx,smul_smul]
  · apply Prod.ext <;> apply Subtype.ext
    · rw [A_fst]
      change W.κ • -(K F W y) = -((W.κ*ρ) • (x : H F))
      rw [h.ky,smul_neg,smul_smul]
    · rw [A_snd]
      change W.κ • D F W 0 = -((W.κ*ρ) • (0 : H F))
      simp
  · intro z
    rw [p_apply,A_fst,q_apply,real_inner_smul_right,inner_neg_right,
      symmetric (WeightedBlock.K_sa F W),h.ky,real_inner_smul_left]
    ring
  · intro z
    rw [q_apply,A_snd,p_apply,real_inner_smul_right,
      symmetric (WeightedBlock.D_sa F W),h.dx,real_inner_smul_left]
    ring

theorem Mode.double (hg : ‖(U F W ρ-1)*(1-P F x y)‖ < 1) :
    Double (U F W ρ) (u F x) (v F y) (p F x y) (q F x y) := by
  have hw : 0 < W.κ * ρ := mul_pos W.hk h.positive
  let T := Real.pi / (W.κ * ρ)
  have hT : W.κ * ρ * T = Real.pi := mul_div_cancel₀ _ hw.ne'
  have hr : U F W ρ (u F x) = -u F x ∧ U F W ρ (v F y) = -v F y := by
    have ht := h.pair.right T
    rw [hT,Real.cos_pi,Real.sin_pi,zero_smul,zero_smul,add_zero,sub_zero,
      neg_smul,neg_smul,one_smul,one_smul] at ht
    exact ht
  have hl (z : E F) :
      p F x y (U F W ρ z) = -p F x y z ∧ q F x y (U F W ρ z) = -q F x y z := by
    have ht := h.pair.left T z
    rw [hT,Real.cos_pi,Real.sin_pi,zero_mul,zero_mul,sub_zero,zero_add,
      neg_one_mul,neg_one_mul] at ht
    exact ht
  refine ⟨?_,?_,?_,?_,hr.1,hr.2,fun z => (hl z).1,fun z => (hl z).2,?_⟩
  · rw [p_apply]
    exact inv_mul_cancel₀ h.pairing.ne'
  · simp [v]
  · simp [u]
  · rw [q_apply]
    change (⟪(y : H F),(x : H F)⟫_ℝ)⁻¹ * ⟪(x : H F),(y : H F)⟫_ℝ = 1
    rw [real_inner_comm (y : H F) (x : H F)]
    exact inv_mul_cancel₀ h.pairing.ne'
  · have hp : U F W ρ * P F x y = -P F x y := by
      apply ContinuousLinearMap.ext
      intro z
      change U F W ρ (p F x y z • u F x + q F x y z • v F y) =
        -(p F x y z • u F x + q F x y z • v F y)
      rw [map_add,map_smul,map_smul,hr.1,hr.2,smul_neg,smul_neg]
      abel
    exact PeriodicHigh.unit hp hg

theorem Mode.compression :
    let T := Real.pi / (W.κ * ρ)
    let L := variation (A F W) (B F W.κ) (W.κ * ρ) T
    ∃ c : ℝ, 0 < c ∧ p F x y (L (u F x)) = 0 ∧ q F x y (L (v F y)) = 0 ∧
      p F x y (L (v F y)) = -c ∧ q F x y (L (u F x)) = -c := by
  intro T L
  let l := ⟪(y : H F),(x : H F)⟫_ℝ
  let β := l⁻¹ * (W.κ * ⟪(y : H F),shear F y⟫_ℝ)
  let γ := l⁻¹ * (W.κ * ⟪(x : H F),shear F x⟫_ℝ)
  have hw := mul_pos W.hk h.positive
  have hT : W.κ * ρ * T = Real.pi := mul_div_cancel₀ _ hw.ne'
  have ht : 0 < T := div_pos Real.pi_pos hw
  have hg : β < γ := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h.gap W.hk)
    (inv_pos.mpr h.pairing)
  refine ⟨(γ-β)*T/4,div_pos (mul_pos (sub_pos.mpr hg) ht) (by norm_num),?_⟩
  apply h.pair.compress (β := β) (γ := γ) hw hT
  · simp [u]
  · simp [v]
  · rw [p_apply,B_fst,real_inner_smul_right,inner_neg_right,mul_neg,mul_neg]
    rfl
  · rw [q_apply,B_snd,real_inner_smul_right]
    rfl

/-- The actual period is selected at shear 1 using the actual low
frequency. The modulation size can then be arbitrarily small. -/
theorem Mode.multiplier (hg : ‖(U F W ρ-1)*(1-P F x y)‖ < 1) :
    let ω := W.κ * ρ
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ X : ℝ → E F →L[ℝ] E F, X 0 = 1 ∧
      (∀ t, HasDerivAt X
        ((A F W + (δ * Real.cos (2*ω*t)) • B F W.κ) * X t) t) ∧
      ∃ r : ℝ, r < -1 ∧ ∃ z : E F, z ≠ 0 ∧ X (Real.pi / ω) z = r • z := by
  intro ω
  have hw : 0 < ω := mul_pos W.hk h.positive
  obtain ⟨M,hm,hd,hz,he⟩ := PeriodicVariation.resonance (A F W) (B F W.κ) hw
  simp_rw [hz] at he
  have hD : Double (M 0 (Real.pi / ω)) (u F x) (v F y) (p F x y) (q F x y) := by
    rw [hz]
    exact h.double hg
  obtain ⟨c,hc,h₁,h₂,h₃,h₄⟩ := h.compression
  have hs := PeriodicSplit.split (fun δ => M δ (Real.pi / ω)) hD he hc h₁ h₂ h₃ h₄
  filter_upwards [hs] with δ hδ
  exact ⟨M δ,hm δ,hd δ,hδ⟩

end Gsqg.PeriodicModes

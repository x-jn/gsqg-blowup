module

public import Gsqg.PeriodicModes
public import Gsqg.PeriodicLowModePhysical
public import Gsqg.PeriodicHighActual
public import Gsqg.PeriodicBandLimitReal

@[expose] public section

/-!
# Parametric resonance outside Lemma 4.1

The order of the choices is important. The frequency depends only on α.
The thickness threshold is also uniform. Each actual profile determines
a period before any sufficiently small positive amplitude is allowed.
All frozen flows obey a common bound, yet an actual solution of the
nonautonomous block equation grows exponentially.
-/

noncomputable section

open Filter
open scoped Topology ContDiff InnerProductSpace
open Gsqg.Weighted (Front H Pair profile)
open Gsqg.Dispersion (input)
open Gsqg.PeriodicResonance (Tuning tune V)
open Gsqg.PeriodicReal (E R A B U P)
open Gsqg.PeriodicBandLimitReal (embed)
open Gsqg.WeightedConjugacy (block)
open Gsqg.WeightedGroup (S)

namespace Gsqg.PeriodicExample

variable {α κ w δ : ℝ}

def modulation (w δ t : ℝ) := 1 + δ * Real.cos (2*w*t)

theorem deviation (w t : ℝ) (hδ : 0 < δ) :
    |modulation w δ t - 1| ≤ δ := by
  rw [modulation,add_sub_cancel_left,abs_mul,abs_of_pos hδ]
  exact mul_le_of_le_one_right hδ.le (Real.abs_cos_le_one _)

theorem periodic (hw : 0 < w) (δ : ℝ) :
    Function.Periodic (modulation w δ) (Real.pi / w) := by
  intro t
  have h : 2*w*(t+Real.pi/w) = 2*w*t+2*Real.pi := by field_simp
  rw [modulation,modulation,h,Real.cos_add_two_pi]

theorem nonmonotone (hw : 0 < w) (hδ : 0 < δ) :
    ¬ Monotone (modulation w δ) ∧ ¬ Antitone (modulation w δ) := by
  let T := Real.pi / w
  have ht : 0 < T := div_pos Real.pi_pos hw
  have h₀ : modulation w δ 0 = 1+δ := by simp [modulation]
  have hh : modulation w δ (T/2) = 1-δ := by
    rw [modulation,show 2*w*(T/2) = Real.pi by unfold T; field_simp,Real.cos_pi]
    ring
  have he : modulation w δ T = 1+δ := by
    simpa only [zero_add,h₀] using periodic hw δ 0
  constructor
  · intro hm
    have := hm (show (0:ℝ) ≤ T/2 by positivity)
    linarith
  · intro hm
    have := hm (show T/2 ≤ T by linarith)
    linarith

structure Resonance (F : Front) (ha : 0 < α) (h1 : α < 1) (κ C w δ : ℝ) : Prop where
  frequency : 0 < κ
  period : 0 < Real.pi / w
  amplitude : 0 < δ
  smooth : ContDiff ℝ ∞ (modulation w δ)
  repeats : Function.Periodic (modulation w δ) (Real.pi / w)
  outside : ¬ Monotone (modulation w δ) ∧ ¬ Antitone (modulation w δ)
  close : ∀ t, |modulation w δ t - 1| ≤ δ
  positive : ∀ t, 0 < modulation w δ t
  frozen : ∀ t s : ℝ, ‖S F (input ha h1 (positive t).le κ) s‖ ≤ C
  growing : ∃ X : ℝ → Pair F, X 0 ≠ 0 ∧
    (∀ t, HasDerivAt X (block F (input ha h1 (positive t).le κ) (X t)) t) ∧
    (∃ ξ : ℝ, ξ < -1 ∧ ∀ t : ℝ, X (t + Real.pi/w) = ξ • X t) ∧
    ∃ γ a b : ℝ, 0 < γ ∧ 0 < a ∧ 0 < b ∧ ∀ t : ℝ, 0 ≤ t →
      a * Real.exp (γ*t) ≤ ‖X t‖ ∧ ‖X t‖ ≤ b * Real.exp (γ*t)

theorem from_multiplier (F : Front) (ha : 0 < α) (h1 : α < 1)
    {C : ℝ} (hk : 0 < κ) (hw : 0 < w) (hδ : 0 < δ)
    (hp : ∀ t, 0 < modulation w δ t)
    (hs : ∀ t s : ℝ, ‖S F (input ha h1 (hp t).le κ) s‖ ≤ C)
    {X : ℝ → E F →L[ℝ] E F} {ξ : ℝ} {z : E F}
    (h₀ : X 0 = 1)
    (hd : ∀ t, HasDerivAt X
      ((A F (input ha h1 zero_le_one κ) + (δ * Real.cos (2*w*t)) • B F κ) * X t) t)
    (hξ : ξ < -1) (hz : z ≠ 0) (he : X (Real.pi/w) z = ξ • z) :
    Resonance F ha h1 κ C w δ := by
  have hx : 1 < |ξ| := by rw [abs_of_neg (by linarith : ξ < 0)]; linarith
  refine ⟨hk,div_pos Real.pi_pos hw,hδ,?_,periodic hw δ,nonmonotone hw hδ,
    fun t => deviation w t hδ,hp,hs,fun t => embed F (X t z),?_,?_,?_,?_⟩
  · unfold modulation
    fun_prop
  · change embed F (X 0 z) ≠ 0
    rw [h₀,one_apply_eq_self]
    intro ho
    exact hz ((PeriodicBandLimitReal.injective F) (ho.trans (map_zero (embed F)).symm))
  · intro t
    exact PeriodicBandLimitReal.equation_cos F ha h1 hk (hp t).le (hd t) z
  · refine ⟨ξ,hξ,fun t => ?_⟩
    change embed F (X (t + Real.pi / w) z) = ξ • embed F (X t z)
    rw [PeriodicVariation.step hw h₀ hd t,mul_apply_eq_comp,he,map_smul,map_smul]
  · obtain ⟨γ,a,b,hγ,ha',hb,hbound⟩ := PeriodicVariation.all_times hw h₀ hd hx hz he
    refine ⟨γ,a,2*b,hγ,ha',by positivity,fun t ht => ?_⟩
    obtain ⟨hl,hu⟩ := hbound t ht
    refine ⟨hl.trans (PeriodicBandLimitReal.norm_lower F _),?_⟩
    rw [mul_assoc]
    exact (PeriodicBandLimitReal.norm_upper F _).trans (mul_le_mul_of_nonneg_left hu
      zero_le_two)

theorem tuned (ha : 0 < α) (h1 : α < 1) (ht : Tuning α κ) {η : ℝ} (hη : 0 < η) :
    ∃ C > (0:ℝ), ∃ ε > (0:ℝ), ∀ F : Front, F.ε ≤ ε →
      ∃ ρ > (0:ℝ), |ρ - V α / 2| ≤ η ∧
        (∃ x : H F, PeriodicLowMode.Separated F (input ha h1 zero_le_one κ)
          (V α ^ 2) ρ η x) ∧
        ∀ᶠ δ : ℝ in 𝓝[>] 0, Resonance F ha h1 κ C (κ*ρ) δ := by
  obtain ⟨m,hm,M,hM,r,hr,ε₁,h₁,stable⟩ := PeriodicBandLimitStable.uniform ha h1 ht
  obtain ⟨c,hc,ε₂,h₂,high⟩ := PeriodicHighActual.uniform ha h1 ht
  obtain ⟨ε₃,h₃,physical⟩ := PeriodicLowMode.physical ha h1 ht (lt_min hc hη)
  refine ⟨Real.sqrt (M/m),by positivity,min ε₁ (min ε₂ ε₃),
    lt_min h₁ (lt_min h₂ h₃),?_⟩
  intro F hF
  obtain ⟨hs,he⟩ := le_min_iff.mp hF
  obtain ⟨he₂,he₃⟩ := le_min_iff.mp he
  obtain ⟨ρ,x,y,hρ,hx,hy,hd,hk,hV,_,hc₁,hc₂,hp,hg,hsep⟩ := physical F he₃
  let W := input ha h1 zero_le_one κ
  let x' := R F x hx
  let y' := R F y hy
  have hg' := (high F he₂ ρ x' y' (hV.trans (min_le_left ..))
    (hc₁.trans (min_le_left ..)) (hc₂.trans (min_le_left ..))).2
  have hm' : PeriodicModes.Mode W ρ x' y' := by
    refine ⟨hρ,?_,?_,hp,hg⟩
    · rw [← RCLike.ofReal_eq_complex_ofReal,← RCLike.real_smul_eq_coe_smul] at hd
      exact hd
    · rw [← RCLike.ofReal_eq_complex_ofReal,← RCLike.real_smul_eq_coe_smul] at hk
      exact hk
  have hmulti := hm'.multiplier hg'
  have hw : W.κ = κ := ite_eq_left ht.hz
  dsimp only at hmulti
  rw [hw] at hmulti
  refine ⟨ρ,hρ,hV.trans (min_le_right ..),⟨x,?_,hsep.simple⟩,?_⟩
  · obtain ⟨e,hle,hi,hh⟩ := hsep.close
    exact ⟨e,hle.trans (min_le_right ..),hi,hh⟩
  filter_upwards [hmulti,Ioo_mem_nhdsGT (lt_min hr zero_lt_one)] with δ hu hδ
  obtain ⟨X,hX,hdX,ξ,hξ,z,hz,heig⟩ := hu
  have hp' (t : ℝ) : 0 < modulation (κ*ρ) δ t := by
    have hlo := (abs_le.mp (deviation (κ*ρ) t hδ.1)).1
    linarith [(lt_min_iff.mp hδ.2).2]
  apply from_multiplier F ha h1 ht.hz (mul_pos ht.hz hρ) hδ.1 hp' _ hX hdX hξ hz heig
  intro t s
  exact (stable F hs _ ((deviation _ _ hδ.1).trans (le_min_iff.mp hδ.2.le).1)
    (hp' t).le).stable s

/-- The auxiliary example after Lemma 4.1, for every exponent in the open
range and every sufficiently thin admissible profile. -/
theorem resonance (ha : 0 < α) (h1 : α < 1) :
    ∃ κ > (0:ℝ), ∃ C > (0:ℝ), ∃ ε > (0:ℝ), ∀ F : Front, F.ε ≤ ε →
      ∃ w > (0:ℝ), ∀ᶠ δ : ℝ in 𝓝[>] 0, Resonance F ha h1 κ C w δ := by
  obtain ⟨κ,ht⟩ := tune ha h1
  obtain ⟨C,hC,ε,hε,hh⟩ := tuned ha h1 ht zero_lt_one
  refine ⟨κ,ht.hz,C,hC,ε,hε,fun F hF => ?_⟩
  obtain ⟨ρ,hρ,_,_,h⟩ := hh F hF
  exact ⟨κ*ρ,mul_pos ht.hz hρ,h⟩

/-- Neither the thickness condition nor the positive amplitude condition
is vacuous. Both parameters may be required to be arbitrarily small. -/
theorem witness (ha : 0 < α) (h1 : α < 1) {η : ℝ} (he : 0 < η) :
    ∃ (F : Front) (κ C w δ : ℝ), F.ε < η ∧ δ < η ∧ Resonance F ha h1 κ C w δ := by
  obtain ⟨κ,_,C,_,ε,hε,hh⟩ := resonance ha h1
  let e := min ε (min (η/2) (1/4))
  obtain ⟨F,hF⟩ := Weighted.front_exists e (by unfold e; positivity)
    ((min_le_right ..).trans (min_le_right ..))
  obtain ⟨w,_,hw⟩ := hh F (hF.le.trans (min_le_left ..))
  obtain ⟨δ,hδ,hu⟩ := (hw.and (Ioo_mem_nhdsGT he)).exists
  have hf : F.ε ≤ η/2 := hF.le.trans ((min_le_right ..).trans (min_le_left ..))
  exact ⟨F,κ,C,w,δ,by linarith,hu.2,hδ⟩

end Gsqg.PeriodicExample

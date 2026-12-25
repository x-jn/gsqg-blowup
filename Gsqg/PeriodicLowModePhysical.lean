module

public import Gsqg.PeriodicLowModeActual
public import Gsqg.PeriodicLowModeGap

@[expose] public section

/-!
# Identification of the periodic mode with the isolated simple eigenvalue

The same oscillator used in the variation of the monodromy is tied to
the isolated eigenline of the positive square-root sandwich. The spectral
statement is uniform over all sufficiently narrow admissible profiles.
-/

noncomputable section
open scoped InnerProductSpace ComplexOrder
namespace Gsqg.PeriodicLowMode

open Weighted (Front H profile unit)
open WeightedBlock (Data D K IsReal Hblock)
open PeriodicResonance (V d b a Tuning)
open FrozenParam (shear)

variable {F : Front} {P : Data} {m t c e ρ α κ : ℝ} {x y : H F}

theorem pair_equation (hx : D F P x = (ρ:ℂ) • y) (hy : K F P y = (ρ:ℂ) • x) :
    K F P (D F P x) = ((ρ^2:ℝ):ℂ) • x := by
  rw [hx,map_smul,hy,smul_smul,Complex.ofReal_pow,sq]

theorem spectrum_of_pair (hne : x ≠ 0) (hx : D F P x = (ρ:ℂ) • y)
    (hy : K F P y = (ρ:ℂ) • x) :
    ((ρ^2:ℝ):ℂ) ∈ spectrum ℂ (K F P ∘L D F P) := by
  rw [spectrum.mem_iff,Algebra.algebraMap_eq_smul_one]
  intro hu
  apply hne
  apply (ContinuousLinearMap.isUnit_iff_bijective.mp hu).1
  rw [map_zero]
  change ((ρ^2:ℝ):ℂ) • x - K F P (D F P x) = 0
  rw [pair_equation hx hy,sub_self]

/-- Separation includes the rest of the spectrum, not only point spectrum.
The low eigenline has no nontrivial generalized eigenvectors. -/
structure Separated (F : Front) (P : Data) (m ρ c : ℝ) (x : H F) : Prop where
  close : ∃ δ : ℝ, δ ≤ c ∧ δ < m-ρ^2 ∧
    ∀ z ∈ spectrum ℂ (Hblock F P), z = ((ρ^2:ℝ):ℂ) ∨ ‖z-m‖ ≤ δ
  simple : ∃ v : H F, v ≠ 0 ∧ ⟪profile F,x⟫_ℂ • root (K F P) v = x ∧
    Hblock F P v = ((ρ^2:ℝ):ℂ) • v ∧
    ∀ y : H F, ∀ a : ℂ, Hblock F P y = ((ρ^2:ℝ):ℂ) • y + a • v →
      a = 0 ∧ y = ⟪profile F,root (K F P) y⟫_ℂ • v

theorem identify (hK : 0 ≤ K F P) (hk : IsUnit (K F P))
    (he : 0 < e) (hg : 16*e ≤ m-t) (hc : 3*e ≤ c)
    (hR : ∀ z, ‖error F P m t z‖ ≤ e * ‖z‖)
    (hne : x ≠ 0) (hx : D F P x = (ρ:ℂ) • y) (hy : K F P y = (ρ:ℂ) • x)
    (hr : |ρ^2-t| ≤ e) : Separated F P m ρ c x := by
  obtain ⟨r,w,hw⟩ := eigen (by linarith : 0 < m-t) he hg hR
  have hrw : ρ^2 = r := by
    rcases isolated hw he hg hR (spectrum_of_pair hne hx hy) with h|h
    · exact Complex.ofReal_injective h
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h
    linarith [(abs_le.mp h).1,(abs_le.mp hr).2]
  subst r
  obtain ⟨hsep,hbulk,v,hv,hroot,hv',hs⟩ := low_spectrum hw he hg hR hK hk
  have hxw := (simple hw he hg hR x 0 (by rw [zero_smul,add_zero];exact pair_equation hx hy)).2
  exact ⟨⟨3*e,hc,hsep,hbulk⟩,⟨v,hv,by rw [hroot];exact hxw.symm,hv',hs⟩⟩

theorem squared (ht : Tuning α κ) (hf : |ρ-V α/2| ≤ min 1 (e/(V α+1)))
    (hp : 0 < ρ) : |ρ^2-d α κ*b α κ| ≤ e := by
  have hu := ht.hV
  have hq : d α κ*b α κ = (V α/2)^2 := by rw [ht.he]; ring
  have hf' := hf.trans (min_le_left ..)
  have hs : ρ+V α/2 ≤ V α + 1 := by linarith [(abs_le.mp hf').2]
  rw [hq,show ρ^2-(V α/2)^2 = (ρ-V α/2)*(ρ+V α/2) by ring,abs_mul,
    abs_of_pos (by positivity : 0 < ρ+V α/2)]
  exact (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans
    ((le_div_iff₀ (by positivity : 0 < V α+1)).mp (hf.trans (min_le_right ..)))

theorem physical (ha : 0 < α) (h1 : α < 1) (ht : Tuning α κ) (hc : 0 < c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ F : Front, F.ε ≤ ε →
      let P := Dispersion.input ha h1 zero_le_one κ
      ∃ (ρ : ℝ) (x y : H F), 0 < ρ ∧ IsReal F x ∧ IsReal F y ∧
        D F P x = (ρ:ℂ) • y ∧ K F P y = (ρ:ℂ) • x ∧ |ρ-V α/2| ≤ c ∧
        |ρ^2-V α^2/4| ≤ c ∧ ‖x-profile F‖ ≤ c ∧ ‖y-(a α κ:ℂ) • profile F‖ ≤ c ∧
        0 < ⟪y,x⟫_ℝ ∧ ⟪y,shear F y⟫_ℝ < ⟪x,shear F x⟫_ℝ ∧
        Separated F P (V α^2) ρ c x := by
  have hu := ht.hV
  have hg : 0 < V α^2-d α κ*b α κ := by rw [ht.he]; nlinarith
  let e := min (c/3) ((V α^2-d α κ*b α κ)/16)
  have he : 0 < e := by unfold e; positivity
  have hed : 3*e ≤ c := by linarith [show e ≤ c/3 from min_le_left ..]
  have hgap : 16*e ≤ V α^2-d α κ*b α κ := by
    linarith [show e ≤ (V α^2-d α κ*b α κ)/16 from min_le_right ..]
  let f := min 1 (e/(V α+1))
  have hf : 0 < f := by unfold f; positivity
  have hfc : f ≤ c := (min_le_right ..).trans <|
    (div_le_self he.le (by linarith : 1 ≤ V α+1)).trans (by linarith)
  obtain ⟨ε₁,hε₁,hA⟩ := actual_signs ha h1 ht hf
  obtain ⟨_,_,hb⟩ := PeriodicBandLimit.product ha h1 ht.hz
  obtain ⟨ε₂,hε₂,hB⟩ := hb e he
  obtain ⟨ε₃,hε₃,_,hC⟩ := WeightedBlock.admissible_thickness ha h1
  obtain ⟨_,_,_,_,hU⟩ := WeightedBlock.uniform_bounds ha h1
  refine ⟨min ε₁ (min ε₂ ε₃),by positivity,?_⟩
  intro F hF P
  obtain ⟨ρ,x,y,hρ,hrx,hry,hx,hy,hv,hx',hy',hxy,hs⟩ := hA F (hF.trans (min_le_left ..))
  have hF' := hF.trans (min_le_right ..)
  have hr := squared ht hv hρ
  have hsquare : |ρ^2-V α^2/4| ≤ c := by rw [← ht.he]; exact hr.trans (by linarith)
  refine ⟨ρ,x,y,hρ,hrx,hry,hx,hy,hv.trans hfc,hsquare,hx'.trans hfc,hy'.trans hfc,hxy,hs,?_⟩
  have her := hC F.ε ⟨F.small.1,hF'.trans (min_le_right ..)⟩
  have hbound := hU F her (Dispersion.regime ha h1 zero_le_one κ) rfl
  have hne : x ≠ 0 := by intro hn; simp [hn] at hxy
  have hR := (hB F (hF'.trans (min_le_left ..))).2.2
  refine identify (WeightedBlock.K_nonneg F P hbound) (WeightedBlock.K_unit F P hbound)
    he hgap hed ?_ hne hx hy hr
  intro z
  rw [error_apply]
  simpa only [RCLike.real_smul_eq_coe_smul (K := ℂ),RCLike.ofReal_eq_complex_ofReal] using hR z

end Gsqg.PeriodicLowMode

module

public import Gsqg.GraphEnergy
public import Gsqg.EvolutionFrozen
public import Gsqg.FrozenDirichlet

@[expose] public section

/-!
# Perturbing the physical generator in the star norm

Lemma (ev:frozen)(ii). In the odd kernel the heat integrals for the
frequency derivative have the same leading term. Removing it before
estimating gives a bound of order κ^α. The even kernel requires only
the weaker bound on each of its two differentiated terms.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped InnerProductSpace BoundedContinuousFunction

namespace Gsqg.EvolutionDifference

variable {α κ v w R x y B B' ε : ℝ}

section Heat

open FrozenKernel

/-- Cancellation in the frequency derivative on the whole square of
the positive front. The integration extends through the diagonal. -/
theorem laplace_drop (h1 : α < 1) (hk : 0 < κ) (hv : 0 ≤ v) (hvw : v ≤ w) (hw : w ≤ 3) :
    |laplaceMap (s α + 1) (κ^2) v - laplaceMap (s α + 1) (κ^2) w| ≤
      3 * ∫ t in Ioi 0, density α κ 0 t := by
  have hp : 0 < s α + 1 := add_pos (s_pos h1) zero_lt_one
  have hr := sq_pos_of_pos hk
  rw [abs_of_nonneg (sub_nonneg.mpr (laplaceMap_antitone hp hr (mem_Ici.mpr hv)
    (mem_Ici.mpr (hv.trans hvw)) hvw)), laplaceMap_apply hp hr, laplaceMap_apply hp hr,
    ← integral_sub (laplaceMap_int hp hr v) (laplaceMap_int hp hr w), ← integral_const_mul]
  refine setIntegral_mono_on ((laplaceMap_int hp hr v).sub (laplaceMap_int hp hr w))
    ((density_int h1 hk 0).const_mul _) measurableSet_Ioi ?_
  intro t ht
  have htp : 0 < t := ht
  have hd : t * (D v t - D w t) ≤ 3 := by
    have h₁ : D v t - D w t ≤ w^2/4/t := by
      have h₂ : -(w^2/4/t) + 1 ≤ D w t := Real.add_one_le_exp _
      linarith [D_le_one htp v]
    have h₂ := (le_div_iff₀ htp).mp h₁
    nlinarith [sq_le_sq' (show -3 ≤ w by linarith) hw]
  rw [← mul_sub, density, D_zero, mul_one, F, add_sub_cancel_right,
    Real.rpow_sub_one htp.ne']
  have he := mul_le_mul_of_nonneg_left hd
    (show 0 ≤ t ^ s α / t * Real.exp (-(κ^2*t)) by positivity)
  field_simp at he ⊢
  linarith only [he]

theorem minus_frequency (h1 : α < 1) (hk : 0 < κ) (hv : 0 ≤ v) (hvw : v ≤ w) (hw : w ≤ 3) :
    |FrozenParam.slope α κ v - FrozenParam.slope α κ w| ≤ 6 * g α * κ ^ α := by
  have hA := A_pos h1
  rw [FrozenParam.slope_apply h1 hk, FrozenParam.slope_apply h1 hk,
    (G_frequency_deriv h1 hk v).deriv, (G_frequency_deriv h1 hk w).deriv, neg_neg, neg_neg,
    ← mul_sub, abs_mul, abs_of_pos (show 0 < 2*κ*A α by positivity)]
  apply (mul_le_mul_of_nonneg_left (laplace_drop h1 hk hv hvw hw) (by positivity)).trans_eq
  calc
    _ = 6 * κ * G α κ 0 := by rw [G_eq hk]; ring
    _ = _ := by rw [G_zero h1 hk, Real.rpow_sub_one hk.ne']; field_simp

theorem slope_even (h1 : α < 1) (hk : 0 < κ) (v : ℝ) :
    FrozenParam.slope α κ |v| = FrozenParam.slope α κ v := by
  rw [FrozenParam.slope_apply h1 hk, FrozenParam.slope_apply h1 hk]
  simp_rw [G_abs]

theorem plus_frequency (h1 : α < 1) (hk : 0 < κ) (v w : ℝ) :
    |FrozenParam.slope α κ v + FrozenParam.slope α κ w| ≤
      2 * frequencyConstant α 0 * κ ^ (α-2) := by
  rw [FrozenParam.slope_apply h1 hk, FrozenParam.slope_apply h1 hk]
  obtain ⟨hv,hv'⟩ := G_frequency_upper h1 hk v
  obtain ⟨hw,hw'⟩ := G_frequency_upper h1 hk w
  rw [abs_of_pos (add_pos hv hw)]
  linarith

end Heat

open Weighted WeightedBlock FrozenParam

variable (F : Front) (ha : 0 < α) (h1 : α < 1)

include h1 in
theorem minus_op (hk : 0 < κ) :
    ‖Dispersion.kernelMap F (-1) (slope α κ)‖ ≤ 6 * FrozenKernel.g α * κ ^ α := by
  have hg := FrozenKernel.g_pos h1
  rw [Dispersion.kernelMap_apply]
  refine FrozenProjection.op_bound F _ (by positivity) ?_
  intro a hax b hbx
  obtain ⟨h₁,h₂,h₃⟩ := separation F hax hbx
  simp only [Dispersion.liftKernel, Complex.norm_real, Real.norm_eq_abs,
    neg_one_mul, ← sub_eq_add_neg]
  rw [← slope_even h1 hk (a-b)]
  exact minus_frequency h1 hk (abs_nonneg _) (by linarith) (by linarith)

include h1 in
theorem plus_op (hk : 0 < κ) :
    ‖Dispersion.kernelMap F 1 (slope α κ)‖ ≤ 2 * FrozenKernel.frequencyConstant α 0 * κ ^ (α-2) := by
  have hg := FrozenKernel.frequencyConstant_pos h1 0
  rw [Dispersion.kernelMap_apply]
  refine FrozenProjection.op_bound F _ (by positivity) ?_
  intro a _ b _
  simp only [Dispersion.liftKernel, Complex.norm_real, Real.norm_eq_abs, one_mul]
  exact plus_frequency h1 hk _ _

theorem shear_norm : ‖shear F‖ ≤ 5/4 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  have h (z : ℝ) (hz : z ∈ plus F) : |(coordinate F).value z - 0| ≤ 5/4 := by
    rw [sub_zero]
    exact (coordinate F).bound z hz
  simpa [shear] using mult_oscillation F _ h f

theorem shear_change (s κ B B' : ℝ) :
    ‖family F ha h1 s (κ,B) - family F ha h1 s (κ,B')‖ ≤ 5/4 * |B-B'| := by
  have he : B • shear F - B' • shear F = (B-B') • shear F := by
    apply ContinuousLinearMap.ext
    intro f
    change B • shear F f - B' • shear F f = (B-B') • shear F f
    rw [sub_smul]
  simp only [family, sub_sub_sub_cancel_right, add_sub_add_left_eq_sub, he]
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (shear_norm F) (abs_nonneg _)

theorem family_change (s : ℝ) (hx : 0 < x) (hxy : x ≤ y) (B B' : ℝ) {C : ℝ}
    (hs : ∀ z ∈ Icc x y, ‖Dispersion.kernelMap F s (slope α z)‖ ≤ C) :
    ‖family F ha h1 s (y,B) - family F ha h1 s (x,B')‖ ≤
      C * (y-x) + 5/4 * |B-B'| := by
  let f := fun z => family F ha h1 s (z,B)
  have hD (z : ℝ) (hz : z ∈ Icc x y) :
      HasDerivAt f (Dispersion.kernelMap F s (slope α z)) z :=
    family_deriv_freq F ha h1 s B (hx.trans_le hz.1)
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f)
    (fun z hz => (hD z hz).hasDerivWithinAt) hs
    (convex_Icc x y) (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy)
  rw [Real.norm_of_nonneg (sub_nonneg.mpr hxy)] at he
  exact (norm_sub_le_norm_sub_add_norm_sub _ (f x) _).trans (add_le_add he
    (shear_change F ha h1 s x B B'))

theorem K_change (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ R) (B B' : ℝ) :
    ‖family F ha h1 (-1) (y,B) - family F ha h1 (-1) (x,B')‖ ≤
      6 * FrozenKernel.g α * R^α * (y-x) + 5/4 * |B-B'| := by
  apply family_change F ha h1 (-1) hx hxy
  intro z hz
  have hz₀ := hx.trans_le hz.1
  exact (minus_op F h1 hz₀).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hz₀.le (hz.2.trans hy) ha.le)
    (mul_nonneg (by norm_num) (FrozenKernel.g_pos h1).le))

theorem D_change (hx : 0 < x) (hxy : x ≤ y) (B B' : ℝ) :
    ‖family F ha h1 1 (y,B) - family F ha h1 1 (x,B')‖ ≤
      2 * FrozenKernel.frequencyConstant α 0 * x^(α-2) * (y-x) + 5/4 * |B-B'| := by
  apply family_change F ha h1 1 hx hxy
  intro z hz
  exact (plus_op F h1 (hx.trans_le hz.1)).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hx hz.1 (by linarith))
    (mul_nonneg zero_le_two (FrozenKernel.frequencyConstant_pos h1 _).le))

def base (α : ℝ) := 5/4 + 2 * |D₀ α|

theorem base_pos (α : ℝ) : 0 < base α := by unfold base; positivity

theorem K_norm (hy : 0 < y) (hb : 0 ≤ B) (hb₁ : B ≤ 1) :
    ‖family F ha h1 (-1) (y,B)‖ ≤ base α := by
  let r : Regime := ⟨α,y,B,ha,h1,hy,hb⟩
  have ht : ‖T F (physical r) (-1)‖ ≤ |D₀ α| := by
    apply FrozenProjection.op_bound F _ (abs_nonneg _)
    intro a ha b hb
    have h := minus_bounds F r r.hk.le ha hb
    change ‖((M (physicalKernel r r.hk.le) (-1) a b) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_of_nonneg h.1]
    exact (h.2.trans (base_bounds F r ha hb).2).trans (le_abs_self _)
  have he : family F ha h1 (-1) (y,B) = K F (physical r) := family_physical F r (-1)
  rw [he]
  refine (norm_sub_le (mult F (U F (physical r))) (T F (physical r) (-1))).trans
    ((add_le_add (FrozenProjection.U_norm F r) ht).trans ?_)
  change 5/4 * B + D₀ α + |D₀ α| ≤ _
  unfold base
  linarith [le_abs_self (D₀ α)]

theorem D_norm (hx : 0 < x) (hxy : x ≤ y) (hb : 0 ≤ B) (hb₁ : B ≤ 1) :
    ‖family F ha h1 1 (y,B)‖ ≤ base α + 2 * FrozenKernel.g α * x ^ (α-1) := by
  let r : Regime := ⟨α,y,B,ha,h1,hx.trans_le hxy,hb⟩
  have he : family F ha h1 1 (y,B) = D F (physical r) := family_physical F r 1
  rw [he]
  apply (FrozenProjection.D_norm F r).trans
  change 5/4 * B + D₀ α + 2 * (FrozenKernel.g α * y ^ (α-1)) ≤ _
  rw [← mul_assoc]
  apply add_le_add
  · unfold base
    linarith [le_abs_self (D₀ α), abs_nonneg (D₀ α)]
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx hxy (by linarith))
      (mul_nonneg zero_le_two (FrozenKernel.g_pos h1).le)

theorem component (hx : 0 < x) (hxy : x ≤ y) (A B : H F →L[ℂ] H F) (u : H F) :
    ‖(-Complex.I * (y:ℂ)) • A u - (-Complex.I * (x:ℂ)) • B u‖ ≤
      ((y-x) * ‖A‖ + x * ‖A-B‖) * ‖u‖ := by
  have he : (-Complex.I * (y:ℂ)) • A u - (-Complex.I * (x:ℂ)) • B u =
      (-Complex.I * ((y-x : ℝ):ℂ)) • A u + (-Complex.I * (x:ℂ)) • (A-B) u := by
    change _ = _ + (-Complex.I * (x:ℂ)) • (A u - B u)
    rw [Complex.ofReal_sub, mul_sub, sub_smul, smul_sub]
    abel
  rw [he]
  apply (norm_add_le _ _).trans
  simp only [norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg hx.le, Real.norm_of_nonneg (sub_nonneg.mpr hxy)]
  rw [add_mul, mul_assoc, mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (A.le_opNorm u) (sub_nonneg.mpr hxy))
    (mul_le_mul_of_nonneg_left ((A-B).le_opNorm u) hx.le)

def first (α R : ℝ) :=
  (R+1) * (base α + 6 * FrozenKernel.g α * R^α * R + 5/4)

def second (α R : ℝ) :=
  R * base α + 2 * FrozenKernel.g α * R^α +
    2 * FrozenKernel.frequencyConstant α 0 * R^α + R * (5/4)

def cost (α R : ℝ) := first α R + second α R

include h1 in
theorem cost_pos (hr : 0 < R) : 0 < cost α R := by
  have := base_pos α
  have := FrozenKernel.g_pos h1
  have := FrozenKernel.frequencyConstant_pos h1 0
  unfold cost first second
  positivity

theorem first_bound (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ R) (hb : 0 ≤ B) (hb₁ : B ≤ 1)
    (hε : 0 ≤ ε) (hf : y-x ≤ x*ε) (hB : |B-B'| ≤ ε) :
    let A := family F ha h1 (-1) (y,B)
    let A' := family F ha h1 (-1) (x,B')
    (1+x⁻¹) * ((y-x)*‖A‖ + x*‖A-A'‖) ≤ first α R * ε := by
  intro A A'
  have hr := hx.trans_le (hxy.trans hy)
  have hg := FrozenKernel.g_pos h1
  have h₀ := base_pos α
  have hK : ‖A‖ ≤ base α := K_norm F ha h1 (hx.trans_le hxy) hb hb₁
  have he : y-x ≤ R*ε := hf.trans (mul_le_mul_of_nonneg_right (hxy.trans hy) hε)
  have hd : ‖A-A'‖ ≤ 6*FrozenKernel.g α * R^α * (R*ε) + 5/4 * ε :=
    (K_change F ha h1 hx hxy hy B B').trans (add_le_add
      (mul_le_mul_of_nonneg_left he (by positivity)) (mul_le_mul_of_nonneg_left hB (by norm_num)))
  apply (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul hf hK (norm_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_left hd hx.le)) (by positivity : 0 ≤ 1+x⁻¹)).trans
  calc
    _ = (x+1) * ((base α + 6 * FrozenKernel.g α * R^α * R + 5/4) * ε) := by field_simp; ring
    _ ≤ _ := by
      rw [first, mul_assoc (R+1) _ ε]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem second_bound (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ R) (hb : 0 ≤ B) (hb₁ : B ≤ 1)
    (hε : 0 ≤ ε) (hf : y-x ≤ x*ε) (hB : |B-B'| ≤ ε) :
    let A := family F ha h1 1 (y,B)
    let A' := family F ha h1 1 (x,B')
    (y-x)*‖A‖ + x*‖A-A'‖ ≤ second α R * ε := by
  intro A A'
  have hxr := hxy.trans hy
  have hr := hx.trans_le hxr
  have hg := FrozenKernel.g_pos h1
  have hc := FrozenKernel.frequencyConstant_pos h1 0
  have h₀ := base_pos α
  have hK : ‖A‖ ≤ base α + 2 * FrozenKernel.g α * x^(α-1) :=
    D_norm F ha h1 hx hxy hb hb₁
  have hd : ‖A-A'‖ ≤ 2*FrozenKernel.frequencyConstant α 0 * x^(α-2) * (x*ε) + 5/4 * ε :=
    (D_change F ha h1 hx hxy B B').trans (add_le_add
      (mul_le_mul_of_nonneg_left hf (by positivity)) (mul_le_mul_of_nonneg_left hB (by norm_num)))
  apply (add_le_add (mul_le_mul hf hK (norm_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_left hd hx.le)).trans
  calc
    _ = second α x * ε := by
      rw [second, Real.rpow_sub_one hx.ne', Real.rpow_sub hx, Real.rpow_two]
      field_simp
      ring
    _ ≤ _ := by
      have hp := Real.rpow_le_rpow hx.le hxr ha.le
      apply mul_le_mul_of_nonneg_right _ hε
      unfold second
      exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hxr h₀.le)
        (mul_le_mul_of_nonneg_left hp (by positivity))) (mul_le_mul_of_nonneg_left hp (by positivity)))
        (mul_le_mul_of_nonneg_right hxr (by norm_num))

open EvolutionFrozen GraphEnergy WeightedConjugacy

/-- Pointwise operator bound, with a *relative* frequency variation and
an absolute shear variation. Neither the constants nor the perturbation
size depend on a positive lower cutoff on x. -/
theorem pointwise (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ R) (hb : 0 ≤ B) (hb' : 0 ≤ B')
    (hb₁ : B ≤ 1) (hε : 0 ≤ ε) (hf : y-x ≤ x*ε) (hB : |B-B'| ≤ ε) (v : Pair F) :
    starNorm x ((generator F ha h1 y B - generator F ha h1 x B') v) ≤
      cost α R * ε * ‖v‖ := by
  let r : Regime := ⟨α,y,B,ha,h1,hx.trans_le hxy,hb⟩
  let r' : Regime := ⟨α,x,B',ha,h1,hx,hb'⟩
  have hgen (r : Regime) (u : Pair F) :
      generator F r.hα r.h1 r.κ r.B u = WithLp.toLp 2
        ((-Complex.I * (r.κ:ℂ)) • family F r.hα r.h1 (-1) (r.κ,r.B) u.snd,
         (-Complex.I * (r.κ:ℂ)) • family F r.hα r.h1 1 (r.κ,r.B) u.fst) := by
    rw [generator_apply F r.hα r.h1 r.hk r.hB, family_physical, family_physical]
    rfl
  have hQ : ‖v.snd‖ ≤ ‖v‖ := by apply WithLp.norm_snd_le
  have hP : ‖v.fst‖ ≤ ‖v‖ := by apply WithLp.norm_fst_le
  let L (s : ℝ) := (y-x) * ‖family F ha h1 s (y,B)‖ +
    x * ‖family F ha h1 s (y,B) - family F ha h1 s (x,B')‖
  have hL (s : ℝ) : 0 ≤ L s := by
    unfold L
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hxy) (norm_nonneg _)) (by positivity)
  have hc (s : ℝ) (u : H F) (hu : ‖u‖ ≤ ‖v‖) :=
    (component F hx hxy (family F ha h1 s (y,B)) (family F ha h1 s (x,B')) u).trans
      (mul_le_mul_of_nonneg_left hu (hL s))
  change starNorm x (generator F r.hα r.h1 r.κ r.B v - generator F r'.hα r'.h1 r'.κ r'.B v) ≤ _
  rw [hgen r, hgen r', starNorm]
  apply (add_le_add (mul_le_mul_of_nonneg_left (hc (-1) v.snd hQ)
    (by positivity : 0 ≤ 1+x⁻¹)) (hc 1 v.fst hP)).trans
  change (1+x⁻¹) * (L (-1)*‖v‖) + L 1*‖v‖ ≤ _
  have hfst : (1+x⁻¹)*L (-1) ≤ first α R * ε := first_bound F ha h1 hx hxy hy hb hb₁ hε hf hB
  have hsnd : L 1 ≤ second α R * ε := second_bound F ha h1 hx hxy hy hb hb₁ hε hf hB
  have ht := mul_le_mul_of_nonneg_right (add_le_add hfst hsnd) (norm_nonneg v)
  rw [← mul_assoc (1+x⁻¹) (L (-1)) ‖v‖, ← add_mul _ (L 1) ‖v‖,
    cost, add_mul (first α R) (second α R) ε]
  exact ht

theorem generator_input (hx : 0 < x) (hb : 0 ≤ B) (v : Pair F) :
    generator F ha h1 x B v = block F (Dispersion.input ha h1 hb x) v := by
  rw [generator_apply F ha h1 hx hb]
  have hi : Dispersion.input ha h1 hb x = physical ⟨α,x,B,ha,h1,hx,hb⟩ := by
    unfold Dispersion.input
    congr 1
    simp [Dispersion.regime, hx]
  rw [hi]

theorem pointwise_block (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ R) (hb : 0 ≤ B) (hb' : 0 ≤ B')
    (hb₁ : B ≤ 1) (hε : 0 ≤ ε) (hf : y-x ≤ x*ε) (hB : |B-B'| ≤ ε) (v : Pair F) :
    starNorm x ((block F (Dispersion.input ha h1 hb y) -
      block F (Dispersion.input ha h1 hb' x)) v) ≤ cost α R * ε * ‖v‖ := by
  have h := pointwise F ha h1 hx hxy hy hb hb' hb₁ hε hf hB v
  change starNorm x (generator F ha h1 y B v - generator F ha h1 x B' v) ≤ _ at h
  rw [generator_input F ha h1 (hx.trans_le hxy) hb, generator_input F ha h1 hx hb'] at h
  exact h

variable {k c C T : ℝ} {lam b : ℝ → ℝ}

/-- Part (ii) of Lemma (ev:frozen). This permits every comparison shear
between 0 and the terminal shear. Set ε = Q^(−1/2) and T = 2S in (Λ2). -/
theorem interval_shear (hT : 0 ≤ T) (hk : k ∈ Ioc 0 (7/2)) (hc : 0 < c)
    (hl : lam 0 ∈ Icc c C) (he : ε ≤ 1) (hb : ∀ t ∈ Icc (-T) 0, 0 ≤ b t)
    (hm : ∀ t ∈ Icc (-T) 0, lam 0 ≤ lam t)
    (hs : ∀ t ∈ Icc (-T) 0, |lam t - lam 0| + b t ≤ ε) (hB' : B' ∈ Icc 0 (b 0)) :
    ∀ t ∈ Icc (-T) 0, ∀ v : Pair F,
      starNorm (lam 0*k)
        ((generator F ha h1 (lam t*k) (b t) - generator F ha h1 (lam 0*k) B') v) ≤
      cost α ((C+1)*(7/2)) / min 1 c * ε * ‖v‖ := by
  intro t ht v
  have hz : 0 ∈ Icc (-T) (0:ℝ) := ⟨neg_nonpos.mpr hT, le_rfl⟩
  have h₀ : b 0 ≤ ε := by simpa using hs 0 hz
  have he' : 0 ≤ ε := (hb 0 hz).trans h₀
  have hbt : b t ≤ ε := (le_add_of_nonneg_left (abs_nonneg _)).trans (hs t ht)
  have hlam : lam t - lam 0 ≤ ε := by linarith [hs t ht, hb t ht, le_abs_self (lam t - lam 0)]
  have hl₀ := hc.trans_le hl.1
  have hk₀ := hk.1
  have hl' : lam t ≤ C+1 := by linarith [hl.2]
  have hm' := hm t ht
  have hd : 0 < min 1 c := lt_min zero_lt_one hc
  have hδ : ε ≤ ε/min 1 c :=
    (le_div_iff₀ hd).mpr (mul_le_of_le_one_right he' (min_le_left _ _))
  have hff : lam t*k - lam 0*k ≤ lam 0*k * (ε/min 1 c) := by
    have heff : lam t - lam 0 ≤ lam 0 * (ε/min 1 c) := by
      rw [← mul_div_assoc, le_div_iff₀ hd]
      exact (mul_le_mul hlam ((min_le_right _ _).trans hl.1) hd.le he').trans_eq (mul_comm ε _)
    rw [← sub_mul, mul_right_comm (lam 0) k]
    exact mul_le_mul_of_nonneg_right heff hk₀.le
  have hbb : |b t-B'| ≤ ε := abs_le.mpr
    ⟨by linarith [hb t ht, hB'.2], by linarith [hB'.1]⟩
  have hu := pointwise F ha h1 (mul_pos hl₀ hk₀)
    (mul_le_mul_of_nonneg_right hm' hk₀.le)
    (mul_le_mul hl' hk.2 hk₀.le (by linarith))
    (hb t ht) hB'.1 (hbt.trans he) (he'.trans hδ) hff (hbb.trans hδ) v
  exact hu.trans_eq (by ring)

theorem interval (hT : 0 ≤ T) (hk : k ∈ Ioc 0 (7/2)) (hc : 0 < c)
    (hl : lam 0 ∈ Icc c C) (he : ε ≤ 1) (hb : ∀ t ∈ Icc (-T) 0, 0 ≤ b t)
    (hm : ∀ t ∈ Icc (-T) 0, lam 0 ≤ lam t)
    (hs : ∀ t ∈ Icc (-T) 0, |lam t - lam 0| + b t ≤ ε) :
    ∀ t ∈ Icc (-T) 0, ∀ v : Pair F,
      starNorm (lam 0*k)
        ((generator F ha h1 (lam t*k) (b t) - generator F ha h1 (lam 0*k) (b 0)) v) ≤
      cost α ((C+1)*(7/2)) / min 1 c * ε * ‖v‖ :=
  interval_shear F ha h1 hT hk hc hl he hb hm hs
    ⟨hb 0 ⟨neg_nonpos.mpr hT, le_rfl⟩, le_rfl⟩

/-- The scale used in (Λ2), with arbitrary final comparison shear. -/
theorem interval_Q {Q : ℝ} (hQ : 1 ≤ Q) (hT : 0 ≤ T) (hk : k ∈ Ioc 0 (7/2))
    (hc : 0 < c) (hl : lam 0 ∈ Icc c C) (hb : ∀ t ∈ Icc (-T) 0, 0 ≤ b t)
    (hm : AntitoneOn lam (Icc (-T) 0))
    (hs : ∀ t ∈ Icc (-T) 0, |lam t - lam 0| + b t ≤ Q^(-1/2:ℝ))
    (hB' : B' ∈ Icc 0 (b 0)) :
    ∀ t ∈ Icc (-T) 0, ∀ v : Pair F,
      starNorm (lam 0*k)
        ((generator F ha h1 (lam t*k) (b t) - generator F ha h1 (lam 0*k) B') v) ≤
      cost α ((C+1)*(7/2)) / min 1 c * Q^(-1/2:ℝ) * ‖v‖ :=
  interval_shear F ha h1 hT hk hc hl
    (Real.rpow_le_one_of_one_le_of_nonpos hQ (by norm_num)) hb
    (fun _ ht => hm ht ⟨neg_nonpos.mpr hT, le_rfl⟩ ht.2) hs hB'

/-- The comparison in the scalar-restricted form used by the perturbation
argument. Here P is the actual frozen block on the positive branch. -/
theorem interval_block (hT : 0 ≤ T) (hk : k ∈ Ioc 0 (7/2)) (hc : 0 < c)
    (hl : lam 0 ∈ Icc c C) (he : ε ≤ 1) (hb : ∀ t ∈ Icc (-T) 0, 0 ≤ b t)
    (hm : ∀ t ∈ Icc (-T) 0, lam 0 ≤ lam t)
    (hs : ∀ t ∈ Icc (-T) 0, |lam t - lam 0| + b t ≤ ε) (hB' : B' ∈ Icc 0 (b 0)) :
    let P := Dispersion.input ha h1 hB'.1 (lam 0*k)
    ∀ t ∈ Icc (-T) 0, ∀ v : Pair F,
      starNorm P.κ ((generator F ha h1 (lam t*k) (b t) - (block F P).restrictScalars ℝ) v) ≤
      cost α ((C+1)*(7/2)) / min 1 c * ε * ‖v‖ := by
  intro P t ht v
  have hx := mul_pos (hc.trans_le hl.1) hk.1
  have hk' : P.κ = lam 0*k := by
    change (if 0 < lam 0*k then lam 0*k else 1) = _
    exact ite_eq_left hx
  rw [hk']
  have h := interval_shear F ha h1 hT hk hc hl he hb hm hs hB' t ht v
  change starNorm _ (generator F ha h1 (lam t*k) (b t) v -
    generator F ha h1 (lam 0*k) B' v) ≤ _ at h
  rw [generator_input F ha h1 hx hB'.1] at h
  exact h

include h1 in
theorem interval_cost_pos (hc : 0 < c) (hC : 0 ≤ C) :
    0 < cost α ((C+1)*(7/2)) / min 1 c :=
  div_pos (cost_pos h1 (by positivity)) (lt_min zero_lt_one hc)

end Gsqg.EvolutionDifference

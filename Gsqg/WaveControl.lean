module

public import Gsqg.WeightedSmall
public import Gsqg.EvolutionPhysical
public import Gsqg.GraphDuhamel
public import Gsqg.UniformSelection

@[expose] public section

/-!
# The backward test solution at the fundamental frequency

For Proposition 4.6, a lower bound for the frozen solution on the
entire interval follows directly by projecting onto the decaying
eigenspace. This avoids a separate short-time estimate.
-/

noncomputable section
open Set MeasureTheory Filter NormedSpace
open scoped InnerProductSpace
namespace Gsqg.WaveControl

set_option maxHeartbeats 700000

section Backward

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A : ℝ → E →L[ℝ] E} {G : E →L[ℝ] E} {a b h K δ : ℝ} {Y : ℝ → E} {y : E}

/-- The constant group, in the two-time notation of the graph estimates. -/
theorem exponential (G : E →L[ℝ] E) (a b : ℝ) :
    GraphAC.Propagator (fun _ => G) a b (fun t s => exp ((t-s) • G)) := by
  refine ⟨continuousOn_const, fun s _ => ?_, fun s _ t _ => ?_⟩
  · simp; rfl
  · have he := (hasDerivAt_exp_smul_const' G (t-s)).scomp t ((hasDerivAt_id' t).sub_const s)
    simpa only [one_smul, Function.comp_def] using!
      (he.hasDerivWithinAt (s := Icc a b))

/-- The exponential weight is exactly multiplicative on a backward triangle.
Consequently the smallness condition only costs one factor of the duration. -/
theorem backward (hab : a ≤ b) (hA : ContinuousOn A (Icc a b))
    (hY : GraphExistence.Solves A 0 a b b y Y) (hy : ‖y‖ = 1)
    (hK : 1 ≤ K) (hδ : 0 ≤ δ)
    (upper : ∀ t ≤ 0, ∀ z, ‖exp (t • G) z‖ ≤ K * Real.exp (h*(-t)) * ‖z‖)
    (lower : ∀ t ≤ 0, Real.exp (h*(-t)) ≤ K * ‖exp (t • G) y‖)
    (err : ∀ r ∈ Icc a b, ∀ z, ‖(A r - G) z‖ ≤ δ * ‖z‖)
    (small : 4*K^3*δ*(b-a) ≤ 1) :
    ∀ t ∈ Icc a b,
      Real.exp (h*(b-t)) ≤ 2*K*‖Y t‖ ∧ ‖Y t‖ ≤ 2*K*Real.exp (h*(b-t)) := by
  have hkp := zero_lt_one.trans_le hK
  have hc : ContinuousOn Y (Icc a b) := by
    simpa only [uIcc_of_le hab] using hY.1.continuousOn
  let g r := (A r - G) (Y r)
  have hi : IntervalIntegrable g volume a b :=
    ((hA.sub continuousOn_const).clm_apply hc).intervalIntegrable_of_Icc hab
  have hz : GraphExistence.Solves (fun _ => G) g a b b y Y := by
    refine ⟨hY.1,hY.2.1,?_⟩
    filter_upwards [hY.2.2] with r hr hr'
    exact (hr hr').congr_deriv (by simp [g])
  let W (t : ℝ) := Real.exp (h*(b-t))
  have hw (t : ℝ) : 0 < W t := Real.exp_pos _
  obtain ⟨m,hm,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab)
    (hc.norm.div (by unfold W; fun_prop : ContinuousOn W (Icc a b)) (fun t _ => (hw t).ne'))
  let M := ‖Y m‖ / W m
  have hM : 0 ≤ M := div_nonneg (norm_nonneg _) (hw m).le
  have hYM (r : ℝ) (hr : r ∈ Icc a b) : ‖Y r‖ ≤ M * W r :=
    (div_le_iff₀ (hw r)).mp (hmax hr)
  have error (t : ℝ) (ht : t ∈ Icc a b) :
      ‖Y t - exp ((t-b) • G) y‖ ≤ K*δ*(b-a)*M * W t := by
    have hd := GraphDuhamel.duhamel (exponential G a b) (right_mem_Icc.mpr hab) ht hi hz
    rw [hd,add_sub_cancel_left]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := K*δ*M*W t) ?_).trans ?_
    · intro r hr
      have hr := uIoc_subset_uIcc hr
      rw [uIcc_comm,uIcc_of_le ht.2] at hr
      have hr' : r ∈ Icc a b := ⟨ht.1.trans hr.1,hr.2⟩
      have he : Real.exp (h*(-(t-r))) * W r = W t := by
        unfold W
        rw [← Real.exp_add]
        ring_nf
      calc
        _ ≤ K * Real.exp (h*(-(t-r))) * ‖g r‖ := upper _ (sub_nonpos.mpr hr.1) _
        _ ≤ K * Real.exp (h*(-(t-r))) * (δ * (M * W r)) :=
          mul_le_mul_of_nonneg_left ((err r hr' _).trans
            (mul_le_mul_of_nonneg_left (hYM r hr') hδ)) (by positivity)
        _ = K*δ*M*W t := by rw [← he]; ring
    · rw [abs_of_nonpos (sub_nonpos.mpr ht.2),neg_sub]
      have := hw t
      linarith only [mul_le_mul_of_nonneg_left (sub_le_sub_left ht.1 b)
        (show 0 ≤ K*δ*M*W t by positivity)]
  have hke : K*δ*(b-a) ≤ 1/2 := by
    have h₁ : K ≤ K^3 := by simpa using pow_le_pow_right₀ hK (show 1 ≤ (3:ℕ) by decide)
    have h₂ := mul_le_mul_of_nonneg_right h₁ (mul_nonneg hδ (sub_nonneg.mpr hab))
    linarith only [h₂,small]
  have hM' : M ≤ 2*K := by
    have hu := upper (m-b) (sub_nonpos.mpr hm.2) y
    rw [hy,mul_one,neg_sub] at hu
    have ht : ‖Y m‖ ≤ K*δ*(b-a)*M*W m + K*W m :=
      (norm_le_norm_sub_add _ _).trans (add_le_add (error m hm) hu)
    have hd : M ≤ K*δ*(b-a)*M + K := by
      apply (div_le_iff₀ (hw m)).mpr
      rwa [add_mul]
    linarith only [hd,mul_le_mul_of_nonneg_right hke hM]
  intro t ht
  refine ⟨?_,(hYM t ht).trans (mul_le_mul_of_nonneg_right hM' (hw t).le)⟩
  have hl := lower (t-b) (sub_nonpos.mpr ht.2)
  rw [neg_sub] at hl
  have hn : W t ≤ K * (K*δ*(b-a)*M * W t + ‖Y t‖) := by
    apply hl.trans
    apply mul_le_mul_of_nonneg_left _ hkp.le
    apply (norm_le_norm_sub_add _ (Y t)).trans
    rw [norm_sub_rev]
    exact add_le_add (error t ht) le_rfl
  have he : K*(K*δ*(b-a)*M) ≤ 1/2 := by
    have hs := mul_le_mul_of_nonneg_left hM'
      (mul_nonneg hkp.le (mul_nonneg (mul_nonneg hkp.le hδ) (sub_nonneg.mpr hab)))
    linarith only [small,hs]
  change W t ≤ _
  linarith only [hn,mul_le_mul_of_nonneg_right he (hw t).le]

end Backward

open Weighted WeightedBlock WeightedGroup WeightedProjection ModeScale
open WeightedConjugacy (block)
open ModeGroundDerivative (Ground)
open CriticalBand (Thin)
open CriticalWindow (critical critical_spec)
open Dispersion (input modes square)
open EvolutionFrozen (scaleQ shearCap)
open GraphEnergy (generator)

variable {F : Front} {P : Data} {p : H F × H F} {v : H F}
variable {α τ K M c C N δ x : ℝ}

def vertical (v : H F) : Pair F := WithLp.toLp 2 (0,Complex.I • v)

theorem vertical_norm (hv : ‖v‖ = 1) : ‖vertical v‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖(0 : H F)‖^2 + ‖Complex.I • v‖^2 = _
  simp [norm_smul,hv]

/-- Quantitative data used both by the backward estimate and the forward cone. -/
structure Control (F : Front) (P : Data) (p : H F × H F) (τ K : ℝ) : Prop where
  large : 1 ≤ K
  positive : 0 < τ
  mode : RealPair F P τ p
  group : ∃ N > 0, Growth F P p τ N ∧ N + ‖proj F p (-τ)‖ ≤ K
  functional : ‖coeff F p τ‖ ≤ K
  vector : ‖eigenmode F p τ Complex.I‖ ≤ K
  upper : ∀ t ≤ 0, ∀ z, ‖S F P t z‖ ≤ K * Real.exp (P.κ*τ*(-t)) * ‖z‖
  lower : ∀ v : H F, ‖v‖ = 1 → 1/2 ≤ amp F v →
    ∀ t ≤ 0, Real.exp (P.κ*τ*(-t)) ≤ K * ‖S F P t (vertical v)‖

/-- A Hilbert-space overlap estimate. Neither vector is evaluated at the
edge of the support, and the two operators may have different parameters. -/
theorem overlap (hs : Sizes F P p c C x δ) (he : x*δ ≤ 1/4)
    (hv : ‖v‖ = 1) (ha : 1/2 ≤ amp F v) :
    amp F p.1 / 4 ≤ ‖⟪p.1,v⟫_ℂ‖ := by
  have hd := norm_inner_le_norm (𝕜 := ℂ) (Coercivity.cut (profile F) p.1) v
  rw [hv,mul_one] at hd
  have hw := hd.trans hs.residual
  rw [Coercivity.cut_apply,inner_sub_left,inner_smul_left,hs.first,Complex.conj_ofReal,
    norm_sub_rev] at hw
  have hx := (Complex.re_le_norm _).trans hw
  rw [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hx
  change amp F p.1 * amp F v - _ ≤ _ at hx
  linarith only [hx, mul_le_mul_of_nonneg_right he hs.pos.le,
    mul_le_mul_of_nonneg_left ha hs.pos.le, Complex.re_le_norm ⟪p.1,v⟫_ℂ]

lemma coeff_bound (p : H F × H F) (ht : 0 < τ) :
    ‖coeff F p τ‖ ≤ ‖eigenmode F p τ Complex.I‖ / (2*τ) := by
  have he : ‖probe F p τ‖ = ‖eigenmode F p τ Complex.I‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [probe_sq,eigenmode_sq Complex.norm_I]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  change ‖(2 * (τ : ℂ))⁻¹ * ⟪probe F p τ,z⟫_ℂ‖ ≤ _
  rw [norm_mul,norm_inv,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.le,
    show ‖(2:ℂ)‖ = 2 by norm_num,div_eq_inv_mul, mul_assoc,← he]
  exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by positivity)

lemma projection_norm (p : H F × H F) (ht : 0 < τ) :
    ‖proj F p (-τ)‖ = ‖eigenmode F p τ Complex.I‖^2 / (2*τ) := by
  rw [proj_norm,eigenmode_sq Complex.norm_I,neg_sq,abs_neg,abs_of_pos ht]

lemma projection_vertical (p : H F × H F) (ht : 0 < τ) (v : H F) :
    ‖proj F p (-τ) (vertical v)‖ =
      ‖⟪p.1,v⟫_ℂ‖ / (2*τ) * ‖eigenmode F p τ Complex.I‖ := by
  have he : ‖eigenmode F p (-τ) Complex.I‖ = ‖eigenmode F p τ Complex.I‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [eigenmode_sq Complex.norm_I,eigenmode_sq Complex.norm_I,neg_sq]
  rw [proj_apply,norm_smul,he,coeff_apply,norm_div,norm_mul,
    show ‖(2 : ℂ)‖ = 2 by norm_num,Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_pos ht]
  change ‖((-τ:ℝ):ℂ) * ⟪p.2,(0 : H F)⟫_ℂ - Complex.I * ⟪p.1,Complex.I • v⟫_ℂ‖ / _ * _ = _
  simp [inner_smul_right]

/-- The same direction controls both short and long times. The norm loss is
the ratio of the mode norm to the overlap, with no negative power of τ. -/
lemma lower_frozen (hp : RealPair F P τ p) (ht : 0 < τ)
    (ho : 0 < ‖⟪p.1,v⟫_ℂ‖) (hk : ‖eigenmode F p τ Complex.I‖ ≤ K * ‖⟪p.1,v⟫_ℂ‖)
    (t : ℝ) : Real.exp (P.κ*τ*(-t)) ≤ K * ‖S F P t (vertical v)‖ := by
  have hn : 0 < ‖eigenmode F p τ Complex.I‖ := by
    have hw : 0 < ‖p.1‖ := pos_of_mul_pos_left
      (ho.trans_le (norm_inner_le_norm _ _)) (norm_nonneg _)
    have hx := sq_pos_of_pos hw
    have hr : 0 < ‖eigenmode F p τ Complex.I‖^2 := by
      rw [eigenmode_sq Complex.norm_I]
      positivity
    exact lt_of_le_of_ne (norm_nonneg _) (fun h => by rw [← h] at hr; norm_num at hr)
  have h := (proj F p (-τ)).le_opNorm (S F P t (vertical v))
  have hm := negative_pair F P hp
  rw [S_comm F P _ (proj_comm F P hm),proj_evolve F P hm,norm_smul,
    Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
    projection_vertical p ht,projection_norm p ht,mul_neg,neg_mul,← mul_neg] at h
  apply (mul_le_mul_iff_left₀ (show 0 < ‖⟪p.1,v⟫_ℂ‖ / (2*τ) * ‖eigenmode F p τ Complex.I‖
    by positivity)).mp
  refine h.trans ?_
  have hv := mul_le_mul_of_nonneg_right hk
    (show 0 ≤ ‖eigenmode F p τ Complex.I‖ * ‖S F P t (vertical v)‖ / (2*τ) by positivity)
  convert hv using 1 <;> ring

lemma upper_frozen (hp : RealPair F P τ p) (ht : 0 < τ)
    (hg : Growth F P p τ N) (hN : 0 < N) (hk : N + 2*‖proj F p (-τ)‖ ≤ K)
    (t : ℝ) (ht' : t ≤ 0) (z : Pair F) :
    ‖S F P t z‖ ≤ K * Real.exp (P.κ*τ*(-t)) * ‖z‖ := by
  have h := hg.backward (-t)
  have he : ‖proj F p τ‖ = ‖proj F p (-τ)‖ := by
    rw [proj_norm, proj_norm, abs_neg, neg_sq]
  rw [neg_neg,he] at h
  have h₁ := mul_nonneg (mul_pos P.hk ht).le (neg_nonneg.mpr ht')
  have h₂ := mul_le_of_le_one_left (norm_nonneg (proj F p (-τ)))
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h₁))
  have h₃ := h.trans (add_le_add le_rfl h₂)
  have h₄ := (S F P t ∘L (1 - proj F p (-τ))).le_of_opNorm_le h₃ z
  change ‖S F P t (z - proj F p (-τ) z)‖ ≤ _ at h₄
  rw [map_sub] at h₄
  have h₅ : ‖S F P t (proj F p (-τ) z)‖ ≤
      Real.exp (P.κ*τ*(-t)) * (‖proj F p (-τ)‖ * ‖z‖) := by
    rw [proj_evolve F P (negative_pair F P hp),norm_smul,Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le,mul_neg,neg_mul,← mul_neg]
    exact mul_le_mul_of_nonneg_left ((proj F p (-τ)).le_opNorm z) (Real.exp_pos _).le
  apply (norm_le_norm_sub_add _ _).trans
  apply (add_le_add h₄ h₅).trans
  have h₆ := le_mul_of_one_le_right (show 0 ≤ N + ‖proj F p (-τ)‖ by positivity)
    (Real.one_le_exp h₁)
  have h₇ := mul_le_mul_of_nonneg_right hk (Real.exp_pos (P.κ*τ*(-t))).le
  linarith only [mul_le_mul_of_nonneg_right h₆ (norm_nonneg z),
    mul_le_mul_of_nonneg_right h₇ (norm_nonneg z)]

def factor (N M m₀ : ℝ) := 1 + N + M + M^2 + M/m₀

theorem build_control {m₀ : ℝ} (hp : RealPair F P τ p) (ht : τ ∈ Ioc (0:ℝ) 1)
    (hg : Growth F P p τ N) (hN : 0 < N) (hm : 0 < m₀)
    (hv : ‖eigenmode F p τ Complex.I‖ ≤ M)
    (ho : ∀ v : H F, ‖v‖ = 1 → 1/2 ≤ amp F v → m₀ ≤ ‖⟪p.1,v⟫_ℂ‖) :
    Control F P p τ (factor N M m₀ / τ) := by
  have hp' := ht.1
  have hM := (norm_nonneg _).trans hv
  have hM' := div_nonneg hM hm.le
  let K := factor N M m₀ / τ
  have hK : factor N M m₀ ≤ K := by
    apply (le_div_iff₀ hp').mpr
    exact mul_le_of_le_one_right (by unfold factor; positivity) ht.2
  have hk : N + 2*‖proj F p (-τ)‖ ≤ K := by
    rw [projection_norm p hp']
    change _ ≤ factor N M m₀ / τ
    rw [le_div_iff₀ hp',add_mul,show 2 * (‖eigenmode F p τ Complex.I‖^2 / (2*τ)) * τ =
        ‖eigenmode F p τ Complex.I‖^2 by field_simp]
    unfold factor
    linarith only [hM,hM',pow_le_pow_left₀ (norm_nonneg _) hv 2,
      mul_le_of_le_one_right hN.le ht.2]
  have hlarge : 1 ≤ K := by
    apply le_trans _ hK
    unfold factor
    linarith only [hM, hM', hN, sq_nonneg M]
  refine ⟨hlarge,hp',hp,⟨N,hN,hg,?_⟩,?_,?_,upper_frozen hp hp' hg hN hk,?_⟩
  · exact le_trans (by linarith only [norm_nonneg (proj F p (-τ))]) hk
  · apply (coeff_bound p hp').trans
    rw [show ‖eigenmode F p τ Complex.I‖ / (2*τ) =
        (‖eigenmode F p τ Complex.I‖/2) / τ by ring,div_le_div_iff_of_pos_right hp']
    unfold factor
    linarith only [hv,hM,hM',hN,sq_nonneg M]
  · apply hv.trans (le_trans _ hK)
    unfold factor
    linarith only [hN,hM',sq_nonneg M]
  · intro v hy hy' t _
    have ho' := ho v hy hy'
    refine lower_frozen hp hp' (hm.trans_le ho') (hv.trans ?_) t
    have hκ : M / m₀ ≤ K := by
      apply le_trans _ hK
      unfold factor
      linarith only [hN,hM,sq_nonneg M]
    exact ((div_le_iff₀ hm).mp hκ).trans
      (mul_le_mul_of_nonneg_left ho' (zero_le_one.trans hlarge))

lemma ground_overlap {r : Regime} (hf : Thin r.α F) (hm : m F (physical r) < 0)
    (hv : Ground F r v) : 1/2 ≤ amp F v := by
  obtain ⟨_,_,_,_,hu⟩ := uniform_bounds r.hα r.h1
  have hb := hu F (hf.small r.hα r.h1) r rfl
  have hd := hb.hd
  have := r.hB
  have ha := FrozenGround.overlap_error F r hb (hm.trans (by positivity)) v
    hv.unit hv.nonnegative hv.eigen
  have he : 2*error r.α F.ε / d₀ r.α ≤ 1/2 := (div_le_iff₀ hd).mpr
    (by unfold Thin at hf; linarith only [hf,hd])
  unfold amp
  linarith only [(abs_le.mp (ha.trans he)).1]

theorem Control.step_two {a T Q : ℝ} {r : Regime}
    {A : ℝ → Pair F →L[ℝ] Pair F} {Y : ℝ → Pair F}
    (h : Control F P p τ K) (hA : ContinuousOn A (Icc a 0))
    (hY : GraphExistence.Solves A 0 a 0 (-T) (vertical v) Y)
    (hf : Thin r.α F) (hm : m F (physical r) < 0) (hv : Ground F r v)
    (ha : a ≤ -(2*T)) (hT : 0 ≤ T) (hd : 0 ≤ δ)
    (herr : ∀ t ∈ Icc (-(2*T)) 0, ∀ z, ‖(A t - (block F P).restrictScalars ℝ) z‖ ≤ δ * ‖z‖)
    (hsmall : 4*K^3*δ*T ≤ 1) (hl : 2*K ≤ Q) :
    ∀ t ∈ Icc (-(2*T)) (-T), Real.exp (P.κ*τ*(-T-t)) ≤ Q * ‖Y t‖ ∧
      ‖Y t‖ ≤ Q * Real.exp (P.κ*τ*(-T-t)) := by
  have hT' := neg_nonpos.mpr hT
  have hsub : Icc (-(2*T)) (-T) ⊆ Icc a 0 := Icc_subset_Icc ha hT'
  have hY' : GraphExistence.Solves A 0 (-(2*T)) (-T) (-T) (vertical v) Y := by
    refine ⟨hY.1.mono (uIcc_subset_uIcc (Icc_subset_uIcc (show -(2*T) ∈ Icc a 0 from
      ⟨ha,by linarith⟩)) (Icc_subset_uIcc (show -T ∈ Icc a 0 from
      ⟨by linarith,hT'⟩))), hY.2.1,?_⟩
    filter_upwards [hY.2.2] with t ht hu using ht (hsub hu)
  have hu := h.upper
  have hd' := h.lower v hv.unit (ground_overlap hf hm hv)
  simp_rw [S_apply] at hu hd'
  have hsmall' : 4*K^3*δ*(-T - -(2*T)) ≤ 1 := by rwa [show -T - -(2*T) = T by ring]
  have hh := backward (G := (block F P).restrictScalars ℝ) (by linarith : -(2*T) ≤ -T)
    (hA.mono hsub) hY' (vertical_norm hv.unit) h.large hd hu hd'
    (fun t ht => herr t ⟨ht.1,ht.2.trans hT'⟩) hsmall'
  intro t ht
  obtain ⟨h₁,h₂⟩ := hh t ht
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _)),
    h₂.trans (mul_le_mul_of_nonneg_right hl (Real.exp_pos _).le)⟩

theorem mode_bounds {β : ℝ} (hs : Sizes F P p c C x δ)
    (he : x*δ ≤ 1/4) (ht : τ ∈ Ioc (0:ℝ) 1)
    (hb : 0 < β) (hθ : β ≤ θ P) (hθ' : θ P ≤ 1) :
    ‖eigenmode F p τ Complex.I‖ ≤ 2*√C + (1/√c)/√β ∧
    ∀ v : H F, ‖v‖ = 1 → 1/2 ≤ amp F v → (√c / 2 * √β) / 4 ≤ ‖⟪p.1,v⟫_ℂ‖ := by
  have hβ := Real.sqrt_pos.mpr hb
  constructor
  · apply (WeightedSmall.norm_pair_le _).trans
    change ‖p.1‖ + ‖(Complex.I * (τ : ℂ)) • p.2‖ ≤ _
    rw [norm_smul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_of_nonneg ht.1.le]
    apply add_le_add
    · have hu : √(θ P) ≤ 1 := by simpa using Real.sqrt_le_sqrt hθ'
      exact hs.width.2.trans (mul_le_mul_of_nonneg_left
        (hs.upper.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) hu)) zero_le_two)
    · apply (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans
      apply (le_div_iff₀ hβ).mpr
      exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hθ) (norm_nonneg _)).trans hs.height.2
  · intro v hv ha
    exact le_trans (div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hθ) (by positivity : 0 ≤ √c / 2)).trans
        hs.lower) (by norm_num)) (overlap hs he hv ha)

/-- A single thickness and a single growth constant, valid for every admissible
fundamental frequency bounded below by c, independently of the front. -/
theorem uniform (ha : 0 < α) (h1 : α < 1) (hc : 0 < c) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ F : Front, F.ε ≤ ε → ∀ hf : Thin α F,
      ∀ f ∈ Ico c (critical ha h1 hf 0), ∀ τ ∈ Ioc (0:ℝ) 1,
      Band.rate (critical ha h1 hf 0) (Dispersion.physicalSquare ha h1 le_rfl F) f = τ →
      let P := input ha h1 le_rfl f
      Control F P (modes F P) τ (C/τ) := by
  obtain ⟨a,b,k,L,ha',hb,_,_,hu⟩ := ModeScale.uniform_control ha h1
  have hd := d₀_pos ha h1
  have hx := X_pos hd a b k L
  obtain ⟨ε,hε,_,he⟩ := choose_thickness h1 (lt_min (threshold_pos hd ha' hb k L)
    (show 0 < 1/4 / X (d₀ α) a b k L by positivity))
  let β := WeightedSmall.weightFloor α c
  have hβ : 0 < β := WeightedSmall.weightFloor_pos α hc
  let N := 1 + groupCost (d₀ α) a b k
  have hN : 0 < N := by
    have hcost := WeightedProjection.cost_pos ha' hb
    have hmc : 0 < modeCost a b := hcost.trans_le (le_max_right _ _)
    unfold N groupCost stableCost
    positivity
  let M := 2*√b + (1/√a)/√β
  let m₀ := (√a / 2 * √β) / 4
  have hm₀ : 0 < m₀ := by unfold m₀; positivity
  refine ⟨ε, factor N M m₀, hε, by unfold factor M; positivity, ?_⟩
  intro F hF hf f hlf τ ht hr P
  have hfp := hc.trans_le hlf.1
  have hfi : f ∈ Ioo 0 (critical ha h1 hf 0) := ⟨hfp,hlf.2⟩
  have hm : m F P < 0 := (critical_spec ha h1 hf le_rfl).left f hfi
  have hs := hu F (hf.small ha h1) (Dispersion.regime ha h1 le_rfl f) rfl
  have he' := he F.ε ⟨F.small.1,hF⟩
  have hδ := he'.trans (min_le_left _ _)
  have hδ' : X (d₀ α) a b k L * error α F.ε ≤ 1/4 :=
    (le_div_iff₀' hx).mp (he'.trans (min_le_right _ _))
  obtain ⟨_,_,ht',hp⟩ := Dispersion.front_root hs.bounds hm
  have heq : √(square F P) = τ := by
    rw [Band.rate,ite_eq_left hfi] at hr
    exact hr
  change √(square F (physical (Dispersion.regime ha h1 le_rfl f))) = τ at heq
  rw [heq] at ht' hp
  have hθ : θ P = min 1 (f^(1+α)) := by
    have hk : P.κ = f := ite_eq_left hfp
    rw [θ,low,hk]
    exact zero_add _
  have hfloor : β ≤ θ P := by
    rw [hθ]
    exact min_le_min le_rfl (Real.rpow_le_rpow hc.le hlf.1 (by positivity))
  have htop : θ P ≤ 1 := hθ.trans_le (min_le_left _ _)
  obtain ⟨hv,ho⟩ := mode_bounds (hs.sizes hδ ht.1 hp) hδ' ht hβ hfloor htop
  exact build_control hp ht
    (group_estimates F P hs hm ht' hp (hs.estimates hδ hm ht' hp)) hN hm₀ hv ho

/-- Absorb the duration and all three comparison losses at once. -/
theorem eventual_small {d : ℝ} (hC : 0 < C) (hc : 0 < c) (hd : 0 ≤ d) :
    ∀ᶠ L : ℝ in atTop, ∀ f ≥ c, ∀ c₀ ∈ Ioc (0:ℝ) 1,
      let K := C*L^40
      let T := c₀*L/(f*(L^40)⁻¹)
      4*K^3*(d*shearCap L)*T ≤ 1 ∧ 2*K ≤ scaleQ L := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (4*C^3*d/c),
    Real.tendsto_log_atTop.eventually_ge_atTop 324, EvolutionFrozen.group_scale (2*C)]
    with L hL hM hlog hQ
  intro f hf c₀ h₀ K T
  have hL' := zero_lt_one.trans_le hL
  have hf' := hc.trans_le hf
  have hcap : L^162 * shearCap L ≤ 1 := by
    rw [← Real.log_le_log_iff (by unfold shearCap; positivity) zero_lt_one,
      Real.log_one,Real.log_mul (by positivity) (by unfold shearCap; positivity),
      Real.log_pow,shearCap,Real.log_rpow (Real.exp_pos _),Real.log_exp]
    push_cast
    nlinarith
  constructor
  · have ht : T ≤ L^41/c := by
      refine le_trans (b := L/(c*(L^40)⁻¹)) (div_le_div₀ hL'.le
        (mul_le_of_le_one_left hL'.le h₀.2) (by positivity)
        (mul_le_mul_of_nonneg_right hf (by positivity))) ?_
      field_simp
      exact le_of_eq (by ring)
    calc
      _ ≤ 4*K^3*(d*shearCap L)*(L^41/c) :=
        mul_le_mul_of_nonneg_left ht (by unfold K shearCap; positivity)
      _ = (4*C^3*d/c) * (L^161*shearCap L) := by unfold K; ring
      _ ≤ L * (L^161*shearCap L) :=
        mul_le_mul_of_nonneg_right hM (by unfold shearCap; positivity)
      _ = L^162 * shearCap L := by ring
      _ ≤ 1 := hcap
  · apply le_trans _ hQ
    rw [div_inv_eq_mul]
    unfold K
    linarith only [le_mul_of_one_le_left (by positivity : 0 ≤ 2*C*L^40) hL]

open scoped Topology

/-- Strict tests imply the claim about *closures* in (ev:wave). At frequency
one the physical rate is nonnegative, and its square is continuous. -/
theorem first_mode {D : Exceptional.Parameters} {b : ℝ} (h : Exceptional.Spectral D b)
    (hc : 1 < b) (hpos : 0 ≤ D.σ 1) :
    (1 : ℝ) ∉ closure {k | 0 < k ∧ D.h < D.σ k} ∪
      closure {k | 0 < k ∧ D.κe ≤ D.stretchE*k} ∧ D.branch 1 = .terminalEarly := by
  have hcont := h.continuous.continuousAt (Icc_mem_nhds zero_lt_one hc)
  have hlt : D.σ 1 ^ 2 < D.h ^ 2 := pow_lt_pow_left₀ h.at_one hpos (by norm_num)
  have hu : ∀ᶠ k in 𝓝 (1 : ℝ), D.σ k ^ 2 < D.h ^ 2 := hcont (gt_mem_nhds hlt)
  have hp : ∀ᶠ k in 𝓝 (1 : ℝ), D.stretchE*k < D.κe :=
    (continuousAt_const.mul continuousAt_id) (gt_mem_nhds (by simpa using h.before_crossing :
      D.stretchE * (1:ℝ) < D.κe))
  refine ⟨not_or.mpr ⟨?_,?_⟩, h.first_branch⟩
  · rw [mem_closure_iff_frequently,not_frequently]
    filter_upwards [hu] with k hk hmem
    exact hk.not_ge (pow_le_pow_left₀ h.growth.le hmem.2.le 2)
  · rw [mem_closure_iff_frequently,not_frequently]
    filter_upwards [hp] with k hk hmem
    exact hk.not_ge hmem.2

end Gsqg.WaveControl

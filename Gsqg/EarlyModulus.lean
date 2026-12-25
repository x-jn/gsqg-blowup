module

public import Gsqg.EarlyTensor

@[expose] public section

/-!
# A small coefficient in the modulus of the early velocity

For the top derivatives of Lemma 5.10 one must control differences before
the input is known to be Lipschitz. Compactness in L¹ of the kernel family
allows a finite choice of smooth approximants. The smooth part costs a
fixed multiple of displacement, the remainder an arbitrarily small
multiple of the modulus of the input at that same displacement.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped Convolution ContDiff
namespace Gsqg.EarlyModulus
open EarlyKernel EarlyTensor

local instance planeHaar : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  infer_instance

variable {S K M ε : ℝ}
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (L : Point →L[ℝ] E →L[ℝ] F)
    {k : Icc (0:ℝ) S → Point → Point} {g : Domain S → E}

private theorem smooth_lipschitz {j : Point → Point} (hj : HasCompactSupport j)
    (hd : ContDiff ℝ 1 j) (hc : Continuous g) (hg : ∀ p, ‖g p‖ ≤ K)
    (t : Icc (0:ℝ) S) (x y : Point) :
    ‖(j ⋆[L, volume] (fun a => g (t,a))) x - (j ⋆[L, volume] (fun a => g (t,a))) y‖ ≤
      (‖L‖ * K * ∫ z, ‖fderiv ℝ j z‖) * ‖x-y‖ := by
  have ht : Continuous (fun a => g (t,a)) := hc.comp (continuous_const.prodMk continuous_id)
  have hdj := hj.hasFDerivAt_convolution_left L hd
    (ht.locallyIntegrable (μ := volume))
  apply (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun a _ => (hdj a).hasFDerivWithinAt) _ (mem_univ y) (mem_univ x)
  intro a _
  have hi : Integrable (fderiv ℝ j) :=
    (hd.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hj.fderiv ℝ)
  rw [MeasureTheory.convolution_def, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hi.norm.const_mul (‖L‖ * K))
  refine Eventually.of_forall fun z => ?_
  have hK := (norm_nonneg _).trans (hg (t,a))
  have hLn := norm_nonneg L
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  rw [mul_right_comm ‖L‖ K, mul_right_comm (‖L‖ * ‖fderiv ℝ j z‖), mul_assoc ‖L‖]
  exact (L.le_opNorm₂ (fderiv ℝ j z u) (g (t,a-z))).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left ((fderiv ℝ j z).le_opNorm u) hLn)
      (hg _) (norm_nonneg _) (by positivity))

private theorem residual {j : Point → Point} (hj : Integrable j)
    (hk : GoodKernel M k) (hc : Continuous g) (hg : ∀ p, ‖g p‖ ≤ K)
    (t : Icc (0:ℝ) S) (x y : Point) {B : ℝ}
    (hB : ∀ z, ‖g (t,x-z) - g (t,y-z)‖ ≤ B) :
    ‖(conv L k g (t,x) - conv L k g (t,y)) -
      ((j ⋆[L, volume] (fun a => g (t,a))) x - (j ⋆[L, volume] (fun a => g (t,a))) y)‖ ≤
      ‖L‖ * dist ((hk.integrable t).toL1 (k t)) (hj.toL1 j) * B := by
  have he : dist ((hk.integrable t).toL1 (k t)) (hj.toL1 j) = ∫ z, ‖k t z - j z‖ := by
    rw [L1.dist_eq_integral_dist]
    apply integral_congr_ae
    filter_upwards [(hk.integrable t).coeFn_toL1, hj.coeFn_toL1] with z hz hz'
    rw [hz,hz',dist_eq_norm]
  have h₁ := conv_integrable L (hk.integrable t) hc hg (t,x)
  have h₂ := conv_integrable L (hk.integrable t) hc hg (t,y)
  have h₃ := conv_integrable L hj hc hg (t,x)
  have h₄ := conv_integrable L hj hc hg (t,y)
  simp only [conv,MeasureTheory.convolution_def]
  rw [← integral_sub h₁ h₂,← integral_sub h₃ h₄,← integral_sub (h₁.sub' h₂) (h₃.sub' h₄),
    he, ← integral_const_mul, ← integral_mul_const]
  apply norm_integral_le_of_norm_le ((((hk.integrable t).sub hj).norm.const_mul ‖L‖).mul_const B)
  refine Eventually.of_forall fun z => ?_
  rw [← map_sub,← map_sub]
  change ‖(L (k t z) - L (j z)) (g (t,x-z) - g (t,y-z))‖ ≤ _
  rw [← map_sub]
  exact (L.le_opNorm₂ _ _).trans
    (mul_le_mul_of_nonneg_left (hB z) (mul_nonneg (norm_nonneg L) (norm_nonneg _)))

/-- A single bound for the first derivatives of the approximants at all
times. Compactness is used on the closed time interval. -/
theorem smooth_family (hk : GoodKernel M k) (hε : 0 < ε) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t, ∃ (j : Point → Point) (hj : Integrable j),
      HasCompactSupport j ∧ ContDiff ℝ 1 j ∧ (∫ z, ‖fderiv ℝ j z‖) ≤ R ∧
      dist ((hk.integrable t).toL1 (k t)) (hj.toL1 j) < ε := by
  let l := fun t => (hk.integrable t).toL1 (k t)
  have dense : Dense {u : Point →₁[volume] Point |
      ∃ j, u =ᵐ[volume] j ∧ HasCompactSupport j ∧ ContDiff ℝ ∞ j} :=
    Lp.dense_hasCompactSupport_contDiff (by simp)
  have happrox (s : Icc (0:ℝ) S) :
      ∃ (j : Point → Point) (hj : Integrable j),
        HasCompactSupport j ∧ ContDiff ℝ 1 j ∧ dist (l s) (hj.toL1 j) < ε := by
    obtain ⟨u,hu,j,he,hj,hd⟩ := Metric.dense_iff.mp dense (l s) ε hε
    have hi : Integrable j := hd.continuous.integrable_of_hasCompactSupport hj
    have hEq : u = hi.toL1 j := Lp.ext (he.trans hi.coeFn_toL1.symm)
    refine ⟨j,hi,hj,hd.of_le (by simp),?_⟩
    rw [← hEq,dist_comm]
    exact Metric.mem_ball.mp hu
  choose j hi hj hd hm using happrox
  let U := fun s => {t | dist (l t) ((hi s).toL1 (j s)) < ε}
  have hU (s) : U s ∈ 𝓝 s :=
    (hk.cont.dist continuous_const).continuousAt.eventually (gt_mem_nhds (hm s))
  obtain ⟨I,hI⟩ := CompactSpace.elim_nhds_subcover U hU
  let A := fun s => ∫ z, ‖fderiv ℝ (j s) z‖
  have hA (s) : 0 ≤ A s := integral_nonneg fun _ => norm_nonneg _
  refine ⟨∑ s ∈ I, A s, Finset.sum_nonneg fun s _ => hA s, ?_⟩
  intro t
  have ht : t ∈ ⋃ s ∈ I, U s := by rw [hI]; trivial
  obtain ⟨s,hs,hst⟩ := mem_iUnion₂.mp ht
  exact ⟨j s,hi s,hj s,hd s,Finset.single_le_sum (fun i _ => hA i) hs,hst⟩

/-- A uniform modulus estimate with a constant chosen independently of
the time, the radius, the proposed input modulus and the particular
continuous input within the given bound. -/
theorem conv_modulus_uniform (hk : GoodKernel M k) (K : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : Domain S → E, Continuous g → (∀ p, ‖g p‖ ≤ K) →
      ∀ t d B, 0 ≤ B →
        (∀ x y, ‖x-y‖ ≤ 2*d → ‖g (t,x) - g (t,y)‖ ≤ B) →
        ∀ x y, ‖x-y‖ ≤ 2*d →
          ‖conv L k g (t,x) - conv L k g (t,y)‖ ≤ C*d + ε*B := by
  have hLn := norm_nonneg L
  let δ := ε / (‖L‖+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hsmall : ‖L‖ * δ ≤ ε := by
    have he : δ * (‖L‖+1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨R,hR,hs⟩ := smooth_family hk hδ
  refine ⟨‖L‖ * |K| * R * 2, by positivity, ?_⟩
  intro g hc hg t d B hB hxy x y hdist
  obtain ⟨j,hi,hj,hd,hjR,hm⟩ := hs t
  have hK := (norm_nonneg _).trans (hg (t,x))
  let J := fun a => (j ⋆[L, volume] (fun u => g (t,u))) a
  have h₁ : ‖J x - J y‖ ≤ ‖L‖ * |K| * R * 2 * d := by
    rw [abs_of_nonneg hK,mul_assoc (‖L‖ * K * R)]
    exact (smooth_lipschitz L hj hd hc hg t x y).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hjR (by positivity))
        hdist (norm_nonneg _) (by positivity))
  have h₂ : ‖(conv L k g (t,x) - conv L k g (t,y)) - (J x - J y)‖ ≤ ε * B := by
    have hb (z : Point) : ‖g (t,x-z) - g (t,y-z)‖ ≤ B :=
      hxy _ _ (by rwa [sub_sub_sub_cancel_right])
    exact (residual L hi hk hc hg t x y hb).trans
      (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hm.le hLn).trans hsmall) hB)
  exact (norm_le_norm_add_norm_sub' _ (J x - J y)).trans (add_le_add h₁ h₂)

theorem conv_modulus (hk : GoodKernel M k) (hc : Continuous g)
    (hg : ∀ p, ‖g p‖ ≤ K) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t d B, 0 ≤ B →
      (∀ x y, ‖x-y‖ ≤ 2*d → ‖g (t,x) - g (t,y)‖ ≤ B) →
      ∀ x y, ‖x-y‖ ≤ 2*d →
        ‖conv L k g (t,x) - conv L k g (t,y)‖ ≤ C*d + ε*B := by
  obtain ⟨C,hC,h⟩ := conv_modulus_uniform L hk K hε
  exact ⟨C,hC,h g hc hg⟩


end Gsqg.EarlyModulus

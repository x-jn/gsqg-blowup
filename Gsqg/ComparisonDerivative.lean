module

public import Gsqg.ComparisonSmall
public import Gsqg.StripMatrix
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-!
# Differentiating the new strip error at zero in ou:end, Step 3

The plateau proved in Step 2 separates the integration variables from
the singularity. This allows a classical first derivative under the
integral, with the very same L¹ error estimated in ou:C3.
-/

noncomputable section
namespace Gsqg.ComparisonDerivative

open MeasureTheory Filter Set Metric Gsqg.MovingFrame Gsqg.FrameComparison
  Gsqg.CenterCell Gsqg.FlowRecurrence Gsqg.ComparisonFlux Gsqg.ComparisonSmall
open scoped Real ContDiff Topology

local instance planeHaar : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  infer_instance

variable {α γ B D K r : ℝ} {k : Point → Point}

theorem separated {p : Field} (hp : ∀ y, ‖y‖ ≤ 2*γ → p y = 0)
    {x y : Point} (hx : x ∈ ball (0:Point) γ) (hy : p y ≠ 0) :
    γ < ‖x-y‖ := by
  have h₁ := lt_of_not_ge (mt (hp y) hy)
  have h₂ := norm_sub_norm_le y x
  rw [norm_sub_rev] at h₂
  linarith only [h₁,h₂,mem_ball_zero_iff.mp hx]

/-- A planar convolution with a vanishing core. The bound at x=0 holds
without needing any derivatives of the scalar. -/
theorem kernel_derivative (hα : 0 < α) (hγ : 0 < γ)
    (hB : 1 ≤ B) (hD : 0 < D) (hr : r ≤ D/2)
    (hK : 0 ≤ K) (hkm : Measurable k) (hki : Integrable k)
    (hks : ∀ z, r < ‖z‖ → k z = 0)
    (hkd : DifferentiableOn ℝ k ({0}ᶜ : Set Point))
    (hkb : ∀ z, z ≠ 0 → ‖fderiv ℝ k z‖ ≤ K * Kernel.radius z ^ (-2 - α))
    {p : Field} (hpm : Measurable p) (hpb : ∀ y, ‖p y‖ ≤ 1)
    (hp : ∀ y, ‖y‖ ≤ 2*γ → p y = 0) :
    HasFDerivAt (Kernel.convolve k p)
      (∫ y in box B D, p y • fderiv ℝ k (0-y)) 0 ∧
    ‖fderiv ℝ (Kernel.convolve k p) 0‖ ≤ (K * γ ^ (-2-α)) *
      (∫ y in box B D, ‖p y‖) := by
  let R := box B D
  let V := fun x y : Point => p y • k (x-y)
  let dV := fun x y : Point => p y • fderiv ℝ k (x-y)
  let A := K * γ ^ (-2-α)
  have hi : IntegrableOn p R :=
    (integrableOn_const (C := (1:ℝ)) (compact_box _ _).measure_lt_top.ne).mono'
      hpm.aestronglyMeasurable (ae_of_all _ hpb)
  have hi' : Integrable (fun y => A * ‖p y‖) (volume.restrict R) :=
    hi.integrable.norm.const_mul _
  have hbd (y x : Point) (hx : x ∈ ball (0:Point) γ) : ‖dV x y‖ ≤ A * ‖p y‖ := by
    by_cases hy : p y = 0
    · simp [dV,hy]
    have hg := separated hp hx hy
    have hn : x-y ≠ 0 := norm_pos_iff.mp (hγ.trans hg)
    rw [show dV x y = p y • fderiv ℝ k (x-y) from rfl,norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_right ((hkb _ hn).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hγ (hg.le.trans (Kernel.norm_le_radius _))
        (by linarith)) hK)) (norm_nonneg _)
  have hd (y x : Point) (hx : x ∈ ball (0:Point) γ) :
      HasFDerivAt (fun z => V z y) (dV x y) x := by
    by_cases hy : p y = 0
    · simpa [V,dV,hy] using hasFDerivAt_const (𝕜 := ℝ) (0:Point) x
    have hn : x-y ≠ 0 := norm_pos_iff.mp (hγ.trans (separated hp hx hy))
    have hh := (hkd _ hn).differentiableAt (isOpen_compl_singleton.mem_nhds hn)
    have he := (hh.hasFDerivAt.comp (f := fun z => z-y) x
      (hasFDerivAt_sub_const y)).const_smul (p y)
    rw [ContinuousLinearMap.comp_id] at he
    exact he
  have hcon : HasFDerivAt (fun x => ∫ y in R, V x y) (∫ y in R, dV 0 y) 0 := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := V) (F' := dV)
      (ball_mem_nhds (0:Point) hγ) ?_ ?_ ?_ (ae_of_all _ hbd) hi' (ae_of_all _ hd)
    · exact Eventually.of_forall fun _ => hpm.aestronglyMeasurable.smul
        (hkm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    · exact (hki.comp_sub_left 0).restrict.bdd_smul 1 hpm.aestronglyMeasurable (ae_of_all _ hpb)
    · exact hpm.aestronglyMeasurable.smul
        ((measurable_fderiv ℝ k).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  have heq : Kernel.convolve k p =ᶠ[𝓝 0] fun x => ∫ y in R, V x y := by
    filter_upwards [ball_mem_nhds (0:Point) (by positivity : 0 < D/2)] with x hx
    have hnx := (mem_ball_zero_iff.mp hx).le
    have hx' : x ∈ box B (D/2) :=
      ⟨(norm_fst_le x).trans (hnx.trans (le_mul_of_one_le_right (by positivity) hB)),
        (norm_snd_le x).trans hnx⟩
    exact convolve_eq_on x hB hx' (by linarith) hks p
  have hder := hcon.congr_of_eventuallyEq heq
  refine ⟨hder,?_⟩
  rw [hder.fderiv,← integral_const_mul]
  exact norm_integral_le_of_norm_le hi' (ae_of_all _ fun y => hbd y 0 (mem_ball_self hγ))

variable {S : ℝ} {M : ℝ → Mat} {f : Field} {θ : Path} {u : Velocity}
  {F : Frame S M} {h : Solves α f S θ u}
  {d : Data h F} {ν : ℝ → ℝ}

structure Regular (d : Data h F) (k : Point → Point) (ν : ℝ → ℝ) (K : ℝ) : Prop
    extends Split d k ν K where
  smooth : DifferentiableOn ℝ k ({0}ᶜ : Set Point)
  gradient : ∀ z, z ≠ 0 → ‖fderiv ℝ k z‖ ≤ K * Kernel.radius z ^ (-2 - α)

namespace Regular

variable (s : Regular d k ν K)
include s

theorem signed_derivative (t : Icc 0 S)
    (hp : ∀ y : Point, ‖y‖ ≤ 2*d.γ → d.q (d.label t y) = 1)
    (hW : ∀ y : Point, |y.2| ≤ 3/4 → d.W t y = 1) :
    HasFDerivAt (Kernel.convolve k (signed d t))
      (∫ y in box (aspect F d.Q t) d.D, signed d t y • fderiv ℝ k (0-y)) 0 ∧
    ‖fderiv ℝ (Kernel.convolve k (signed d t)) 0‖ ≤ K * d.γ ^ (-2-α) *
      (∫ y in box (aspect F d.Q t) d.D, ‖signed d t y‖) := by
  refine kernel_derivative s.pos d.gap (d.geometry.lower t.property) d.geometry.size
    (scale_gap d) s.K_nonneg s.measurable s.int s.support s.smooth s.gradient
    ((d.q_cont.comp (continuousOn_univ.mp (d.label_cont.uncurry_left t.val t.property))).sub
      (continuousOn_univ.mp (d.W_cont.uncurry_left t.val t.property))).measurable
    (fun y => by rw [Real.norm_eq_abs]; exact (d.error_unit t t.property y).2) ?_
  intro y hy
  have hyv : |y.2| ≤ 3/4 := (norm_snd_le y).trans (by linarith [d.gap_small])
  rw [signed,hp _ hy,hW _ hyv,sub_self]

theorem error_bound (t : Icc 0 S)
    (hp : ∀ y : Point, ‖y‖ ≤ 2*d.γ → d.q (d.label t y) = 1)
    (hW : ∀ y : Point, |y.2| ≤ 3/4 → d.W t y = 1)
    {C : ℝ} (hδ : Real.exp (-2*C*d.l) ≤ F.δ d.w t)
    (hlarge : 2 * (K * d.γ ^ (-2-α)) ≤ d.Q) (hl : 24 * C * d.l ≤ d.E) :
    ‖ν t • fderiv ℝ (Kernel.convolve k (signed d t)) 0‖ ≤ Real.exp (-d.E / 2) := by
  let A := K * d.γ ^ (-2-α)
  have hA : 0 ≤ A := mul_nonneg s.K_nonneg (Real.rpow_nonneg d.gap.le _)
  have hP : 2*A*d.H ≤ Real.exp (d.E/3) := by
    have hq : 12 ≤ (1-(0:ℝ)) * d.Q ^ 2 := by nlinarith [d.large]
    have hb := absorb_prefactor (by linarith [d.large]) hlarge d.H_nonneg d.H_bound
      (depth d) zero_le_one hq
    exact hb.trans (Real.exp_le_exp.mpr (by linarith [d.geometry.depth]))
  have he := derivative_error hδ (masses s.toSplit t).1
    (integral_nonneg fun _ => norm_nonneg _) hP hl
  have hν := s.amplitude _ t.property
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hν.1]
  refine (mul_le_mul hν.2 (s.signed_derivative t hp hW).2 (norm_nonneg _)
    (by linarith [d.H_nonneg])).trans ?_
  exact (le_of_eq (by unfold A; ring)).trans he

end Regular

/-- One constant works for the flux estimate and its derivative counterpart
at every cutoff scale. -/
theorem regular_of_cutoff (hα : 0 < α) (hα' : α < 1) (c : ℝ)
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 2 ρ) (hs : ∀ r, 1 < |r| → ρ r = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ {S : ℝ} {M : ℝ → Mat} {f : Field} {θ : Path} {u : Velocity}
      {F : Frame S M} {h : Solves α f S θ u} (d : Data h F) (ν : ℝ → ℝ),
      2 * stripConst α K ≤ d.C →
      (∀ r ∈ Icc 0 S, ν r ∈ Icc (0:ℝ) (2*d.H)) →
      (∀ r ∈ Icc 0 S, ∀ x ∈ box (aspect F d.Q r) (2*d.D),
        d.V r x = ν r • Kernel.convolve (cutoff d c ρ) (signed d r) x +
          (ν r * d.ε) • Kernel.convolve (cutoff d c ρ) (outside d r) x) →
      Regular d (cutoff d c ρ) ν K := by
  obtain ⟨K,hK,hb⟩ := Kernel.velocity_bounds α c hρ hs
  refine ⟨K,hK,?_⟩
  intro S M f θ u F h d ν hC hν he
  have hp := inv_pos.mpr d.geometry.gap_pos
  refine ⟨⟨hα,hα',hK.le,hC,Kernel.velocity_measurable α c hρ _,
    Kernel.velocity_integrable α c hα hα' hρ hs hp,fun z hz => (hb _ hp.le z hz).1,
    ?_,hν,he⟩,(Kernel.velocity_contDiffOn α c hρ _).differentiableOn (by simp),
    fun z hz => (hb _ hp.le z hz).2⟩
  intro z hz
  exact (Kernel.velocity_support α c hs _ z
    ((one_lt_inv_mul₀ d.geometry.gap_pos).mpr hz)).eq_of_nhds

theorem velocity_sub (s : Split d k ν K) (t : Icc 0 S) (x : Point) :
    Kernel.convolve k (fun y => d.q (d.label t y)) x =
      Kernel.convolve k (signed d t) x + Kernel.convolve k (d.W t) x := by
  let q := fun y => d.q (d.label t y)
  have hq : Integrable (fun y => q y • k (x-y)) :=
    (s.int.comp_sub_left x).bdd_smul 1
      (d.q_cont.comp (continuousOn_univ.mp (d.label_cont.uncurry_left t.val t.property))).aestronglyMeasurable
      (ae_of_all _ (fun y => by
        rw [Real.norm_eq_abs,Function.comp_apply,abs_of_nonneg (d.q_unit _).1]; exact (d.q_unit _).2))
  have hw : Integrable (fun y => d.W t y • k (x-y)) :=
    (s.int.comp_sub_left x).bdd_smul 1
      (continuousOn_univ.mp (d.W_cont.uncurry_left t.val t.property)).aestronglyMeasurable
      (ae_of_all _ (fun y => by
        rw [Real.norm_eq_abs,abs_of_nonneg (d.W_unit _ t.property _).1]
        exact (d.W_unit _ t.property _).2))
  rw [Kernel.convolve_eq,Kernel.convolve_eq,Kernel.convolve_eq,← sub_eq_iff_eq_add,
    ← integral_sub hq hw]
  simp only [signed,sub_smul,q]

/-- The first factor is the old exact matrix, the second the new
physical derivative before changing coordinates. -/
def raw (Mp : Mat) (a : ℝ) (Uq : Point → Point) : Mat :=
  Mp + a • fderiv ℝ Uq 0

def predicted (Mp : Mat) (e : Point) (ν : ℝ) (A : Mat) : Mat :=
  Mp + ν • (rotation e).comp (A.comp (transpose e))

theorem matrix_difference (s : Regular d k ν K) (t : Icc 0 S)
    (hp : ∀ y : Point, ‖y‖ ≤ 2*d.γ → d.q (d.label t y) = 1)
    (hW : ∀ y : Point, |y.2| ≤ 3/4 → d.W t y = 1)
    (Mp : Mat) (a : ℝ) (Uq Vself : Point → Point)
    (hu : DifferentiableAt ℝ Uq 0) (hv : DifferentiableAt ℝ Vself 0)
    (hkW : DifferentiableAt ℝ (Kernel.convolve k (d.W t)) 0)
    (hsplit : (fun z => F.B d.w t (a • Uq (F.A d.w t z))) =ᶠ[𝓝 0]
      fun z => Vself z + ν t • Kernel.convolve k (fun y => d.q (d.label t y)) z) :
    raw Mp a Uq - predicted Mp (F.e t) (ν t) (fderiv ℝ (Kernel.convolve k (d.W t)) 0) =
      (F.O t).comp ((fderiv ℝ Vself 0 +
        ν t • fderiv ℝ (Kernel.convolve k (signed d t)) 0).comp (transpose (F.e t))) := by
  have hu' : HasFDerivAt Uq (fderiv ℝ Uq 0) (F.A d.w t 0) := by
    rw [map_zero]
    exact hu.hasFDerivAt
  have h₁ := (F.B d.w t).hasFDerivAt.comp (0:Point)
    ((hu'.comp 0 (F.A d.w t).hasFDerivAt).const_smul a)
  have hdiff := (s.signed_derivative t hp hW).1.differentiableAt
  have h₂ := hv.hasFDerivAt.add
    ((hdiff.hasFDerivAt.add hkW.hasFDerivAt).const_smul (ν t))
  have h₃ : (fun z => Vself z + ν t •
      (Kernel.convolve k (signed d t) z + Kernel.convolve k (d.W t) z)) =ᶠ[𝓝 0]
      (fun z => F.B d.w t (a • Uq (F.A d.w t z))) := by
    filter_upwards [hsplit] with z hz
    rw [← velocity_sub s.toSplit,hz]
  have hd := (h₁.congr_of_eventuallyEq h₃).unique h₂
  apply ContinuousLinearMap.ext
  intro x
  have he := congrArg (fun L : Mat => F.A d.w t (L (transpose (F.e t) x))) hd
  simp only [ContinuousLinearMap.comp_apply,smul_apply,
    add_apply,F.A_B d.geometry.width t.property] at he
  have hδ := F.δ_pos d.geometry.width t.property
  have hi : F.A d.w t (transpose (F.e t) x) = F.δ d.w t • x := by
    change F.δ d.w t • rotation (F.e t) (transpose (F.e t) x) = _
    rw [rotation_transpose (F.unit _ t.property)]
  rw [hi,map_smul,smul_comm] at he
  change F.δ d.w t • _ = F.δ d.w t • F.O t _ at he
  have he' := congrArg (fun z : Point => (F.δ d.w t)⁻¹ • z) he
  simp only [inv_smul_smul₀ hδ.ne'] at he'
  simp only [raw,predicted,sub_apply,add_apply,
    smul_apply,ContinuousLinearMap.comp_apply,add_sub_add_left_eq_sub]
  rw [he',smul_add,← add_assoc,map_add (F.O t) (_ + _),map_smul,Frame.O,add_sub_cancel_right]

theorem rotation_bound {e : Point} (he : dot e e = 1) (y : Point) :
    ‖rotation e y‖ ≤ 2 * ‖y‖ := by
  have hr := radius_transpose he (rotation e y)
  rw [transpose_rotation he] at hr
  exact (Kernel.norm_le_radius _).trans (hr.symm.trans_le (Kernel.radius_le _))

theorem entry_bound {e : Point} (he : dot e e = 1) (L : Mat) (i j : Fin 2) :
    |StripMatrix.entry ((rotation e).comp (L.comp (transpose e))) i j| ≤ 2 * ‖L‖ := by
  let v : Point := Module.Basis.finTwoProd ℝ j
  have hv : Kernel.radius v = 1 := by
    fin_cases j <;> simp [v,Kernel.radius]
  have ht : ‖transpose e v‖ ≤ 1 :=
    (Kernel.norm_le_radius _).trans_eq ((radius_transpose he v).trans hv)
  have hx : ‖rotation e (L (transpose e v))‖ ≤ 2 * ‖L‖ :=
    (rotation_bound he _).trans (mul_le_mul_of_nonneg_left
      ((L.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) ht)) (by norm_num))
  unfold StripMatrix.entry
  split
  · exact (norm_fst_le _).trans hx
  · exact (norm_snd_le _).trans hx

theorem error_scale {C : ℝ} (d : Data h F)
    (hC : 1 ≤ C) (hl₀ : 1 ≤ d.l) (hl : 24 * C * d.l ≤ d.E)
    (hα : 0 < α) : Real.exp (-d.E/2) ≤ d.D ^ (-α/2) / 2 := by
  have hs : Real.sqrt d.l ≤ d.l := by
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ d.l)]
  have hα₁ : α^2 ≤ 1 := by nlinarith [d.exponent]
  have hα₂ := (mul_le_mul_of_nonneg_right hα₁ (Real.sqrt_nonneg d.l)).trans
    (one_mul _ |>.trans_le hs)
  have hbig := mul_le_mul_of_nonneg_right hC (by linarith : 0 ≤ d.l)
  rw [d.D_eq,← Real.exp_mul,le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  refine (mul_le_mul_of_nonneg_left Real.exp_one_gt_two.le (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [hα₂,hbig,hl,hl₀]

/-- Entrywise error estimate before the time Lipschitz test for the
projection. The norm of the strip derivative uses the maximum norm on
points. We reserve a factor two for the rotation when comparing entries. -/
theorem matrix_bound (s : Regular d k ν K) (t : Icc 0 S)
    (hp : ∀ y : Point, ‖y‖ ≤ 2*d.γ → d.q (d.label t y) = 1)
    (hW : ∀ y : Point, |y.2| ≤ 3/4 → d.W t y = 1)
    (Mp : Mat) (a : ℝ) (Uq Vself : Point → Point)
    (hu : DifferentiableAt ℝ Uq 0) (hv : DifferentiableAt ℝ Vself 0)
    (hkW : DifferentiableAt ℝ (Kernel.convolve k (d.W t)) 0)
    (hsplit : (fun z => F.B d.w t (a • Uq (F.A d.w t z))) =ᶠ[𝓝 0]
      fun z => Vself z + ν t • Kernel.convolve k (fun y => d.q (d.label t y)) z)
    {C : ℝ} (hC : 1 ≤ C) (hl₀ : 1 ≤ d.l) (hl : 24 * C * d.l ≤ d.E)
    (hδ : Real.exp (-2*C*d.l) ≤ F.δ d.w t)
    (hlarge : 2 * (K * d.γ ^ (-2-α)) ≤ d.Q)
    (hself : ‖fderiv ℝ Vself 0‖ ≤ d.D ^ (-α/2) / 2)
    (i j : Fin 2) :
    |StripMatrix.entry (raw Mp a Uq -
      predicted Mp (F.e t) (ν t) (fderiv ℝ (Kernel.convolve k (d.W t)) 0)) i j| ≤
      2 * d.D ^ (-α/2) := by
  have he := (s.error_bound t hp hW hδ hlarge hl).trans (error_scale d hC hl₀ hl s.pos)
  rw [matrix_difference s t hp hW Mp a Uq Vself hu hv hkW hsplit]
  refine (entry_bound (F.unit _ t.property) _ i j).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (norm_add_le _ _).trans ((add_le_add hself he).trans_eq (by ring))

/-- The constant core of W also supplies differentiability of K_d W.
Only the original plateau and the value bounds in (S1) are needed. -/
theorem profile_differentiable (s : Regular d k ν K) (t : Icc 0 S)
    (hW : ∀ y : Point, |y.2| ≤ 3/4 → d.W t y = 1) :
    DifferentiableAt ℝ (Kernel.convolve k (d.W t)) 0 := by
  let p : Field := fun y => d.W t y - 1
  have hm := (continuousOn_univ.mp (d.W_cont.uncurry_left t.val t.property)).measurable
  have hp : Measurable p := hm.sub measurable_const
  have hb (y : Point) : ‖p y‖ ≤ 1 := by
    obtain ⟨h₀,h₁⟩ := d.W_unit t t.property y
    rw [Real.norm_eq_abs,abs_le]
    unfold p
    constructor <;> linarith
  have hz (y : Point) (hy : ‖y‖ ≤ 2*d.γ) : p y = 0 :=
    sub_eq_zero.mpr (hW _ ((norm_snd_le y).trans (by linarith [d.gap_small])))
  have hd := (kernel_derivative s.pos d.gap (d.geometry.lower t.property) d.geometry.size
    (scale_gap d) s.K_nonneg s.measurable s.int s.support s.smooth s.gradient hp hb hz).1
  have he : Kernel.convolve k (d.W t) = fun x => Kernel.convolve k p x + ∫ z, k z := by
    funext x
    have hi : Integrable (fun z => p (x-z) • k z) :=
      s.int.bdd_smul 1 (hp.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
        (ae_of_all _ fun z => hb _)
    unfold Kernel.convolve
    rw [← integral_add hi s.int]
    apply integral_congr_ae
    filter_upwards with z
    simp only [p,sub_smul,one_smul,sub_add_cancel]
  rw [he]
  exact hd.differentiableAt.add (differentiableAt_const _)

/-- Absorb the fixed constant from the n=1 estimate in ou:Vgoal into
the inverse cutoff width. -/
theorem self_bound (d : Data h F) (Vself : Point → Point) {A : ℝ}
    (hD : 4*A ≤ d.D / (100*d.E))
    (hb : ∀ j : Fin 2, ‖fderiv ℝ Vself 0 (Module.Basis.finTwoProd ℝ j)‖ ≤
      A * d.D ^ (-α/2) / (d.D / (100*d.E))) :
    ‖fderiv ℝ Vself 0‖ ≤ d.D ^ (-α/2) / 2 := by
  let L := fderiv ℝ Vself 0
  let R := d.D ^ (-α/2) / 4
  have h₀ := Real.rpow_nonneg d.geometry.size.le (-α/2)
  have he (j : Fin 2) : ‖L (Module.Basis.finTwoProd ℝ j)‖ ≤ R := by
    refine (hb j).trans ((div_le_iff₀ d.geometry.gap_pos).mpr ?_)
    unfold R
    linarith only [mul_le_mul_of_nonneg_right hD h₀]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hv : L v = v.1 • L (Module.Basis.finTwoProd ℝ 0) +
      v.2 • L (Module.Basis.finTwoProd ℝ 1) := by
    rw [← map_smul L,← map_smul L,← map_add]
    congr 1
    ext <;> simp
  change ‖L v‖ ≤ _
  rw [hv]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul]
  exact (add_le_add (mul_le_mul (norm_fst_le v) (he 0) (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul (norm_snd_le v) (he 1) (norm_nonneg _) (norm_nonneg _))).trans_eq
      (by unfold R; ring)

/-- The scale used in `Projection.eventually_inactive`. -/
theorem cap_eq (d : Data h F) :
    2 * d.D ^ (-α/2) = 2 * Real.exp (-(α^2 / 200) * d.l ^ (1/2 : ℝ)) := by
  rw [d.D_eq,← Real.exp_mul,Real.sqrt_eq_rpow]
  congr 2
  ring

/-- Amplitude test in precisely the entry coordinates and exponential
scale used by the matrix retraction. The plateau of the true strip is
obtained by trajectory comparison, not a hypothesis of this estimate. -/
theorem amplitude (s : Regular d k ν K) (t : Icc 0 S)
    (Mp : Mat) (a : ℝ) (Uq Vself : Point → Point)
    (hu : DifferentiableAt ℝ Uq 0) (hv : DifferentiableAt ℝ Vself 0)
    (hsplit : (fun z => F.B d.w t (a • Uq (F.A d.w t z))) =ᶠ[𝓝 0]
      fun z => Vself z + ν t • Kernel.convolve k (fun y => d.q (d.label t y)) z)
    (hp : ∀ y : Point, |y.1| ≤ d.D * d.Q ^ 1000 / 2 * d.w → |y.2| ≤ 3/4*d.w → d.q₀ y = 1)
    (hW : ∀ y : Point, |y.2| ≤ 3/4 → d.W t y = 1)
    {C : ℝ} (hC : 1 ≤ C) (hl₀ : 1 ≤ d.l) (hl : 24 * C * d.l ≤ d.E)
    (hδ : ∀ r ∈ Icc 0 S, Real.exp (-2*C*d.l) ≤ F.δ d.w r)
    (hlarge : 2 * (K * d.γ ^ (-2-α)) ≤ d.Q)
    (hc : 4 * coefficient α K ≤ d.Q) (hq : 12 ≤ (1-α) * d.Q ^ 2)
    (he : S * Real.exp (-(1-α)/3*d.E) ≤ d.γ/4)
    {A : ℝ} (hD : 4*A ≤ d.D / (100*d.E))
    (hb : ∀ j : Fin 2, ‖fderiv ℝ Vself 0 (Module.Basis.finTwoProd ℝ j)‖ ≤
      A * d.D ^ (-α/2) / (d.D / (100*d.E)))
    (i j : Fin 2) :
    |StripMatrix.entry (raw Mp a Uq) i j -
      StripMatrix.entry (predicted Mp (F.e t) (ν t) (fderiv ℝ (Kernel.convolve k (d.W t)) 0)) i j| ≤
      2 * Real.exp (-(α^2 / 200) * d.l ^ (1/2 : ℝ)) := by
  have hD₀ : 1 ≤ d.D := by
    rw [d.D_eq]
    have ha := s.pos
    exact Real.one_le_exp (by positivity)
  have htrue (y : Point) (hy : ‖y‖ ≤ 2*d.γ) : d.q (d.label t y) = 1 :=
    plateau s.toSplit hδ hc hq hl he hD₀ hp t hy
  have heq (L R : Mat) :
      StripMatrix.entry L i j - StripMatrix.entry R i j = StripMatrix.entry (L-R) i j := by
    unfold StripMatrix.entry
    split <;> rfl
  rw [heq,← cap_eq d]
  exact matrix_bound s t htrue hW Mp a Uq Vself hu hv (profile_differentiable s t hW) hsplit
    hC hl₀ hl (hδ t t.property) hlarge (self_bound d Vself hD hb) i j

end Gsqg.ComparisonDerivative

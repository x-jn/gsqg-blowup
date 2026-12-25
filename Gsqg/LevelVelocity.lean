module

public import Gsqg.TimeChange
public import Gsqg.GraphFront
public import Gsqg.GraphIncrement
public import Gsqg.LevelGraph
public import Gsqg.MatrixContinuity
public import Gsqg.Kernel
public import Gsqg.CauchyKernel
public import Gsqg.GevreyBump
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-!
# The singular velocity in the level-set transport equation

Lemma 5.3 uses the potential to differentiate the equation along a graph.
Lemmas 5.10 and 5.11 and the outer argument use convolution with its
rotated gradient. We pass between these conventions by Fubini along
coordinate lines. In each direction only one line meets the singularity.
The profile need not decay horizontally or have globally bounded derivatives.
-/

noncomputable section

namespace Gsqg.LevelVelocity

open MeasureTheory Set Filter MatrixContinuity
open scoped ContDiff Topology

variable {F G f : Plane → ℝ}

/-- There is no point mass in the first distributional derivatives in
this setting. On almost every line parallel to each coordinate axis we
can use the ordinary one-dimensional fundamental theorem of calculus. -/
theorem integral_turn_zero (hF : Integrable F) (hD : Integrable (rotatedGradient F))
    (hd : ∀ q : Plane, q ≠ 0 → DifferentiableAt ℝ F q) :
    (∫ q, rotatedGradient F q) = 0 := by
  have hn : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
  have h₁ : Integrable (fun q : Plane ↦ -((rotatedGradient F q).1)) := hD.fst.neg
  have h₂ : Integrable (fun q : Plane ↦ (rotatedGradient F q).2) := hD.snd
  have h₁' : (∫ q, -((rotatedGradient F q).1)) = 0 := by
    rw [Measure.volume_eq_prod ℝ ℝ] at hF h₁ ⊢
    rw [integral_prod _ h₁]
    apply integral_eq_zero_of_ae
    filter_upwards [hn,hF.prod_right_ae,h₁.prod_right_ae] with x hx hi hj
    refine integral_eq_zero_of_hasDerivAt_of_integrable (fun y ↦ ?_) hj hi
    have h := (hd (x,y) (fun h ↦ hx (congrArg Prod.fst h))).hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))
    change HasDerivAt _ (- -fderiv ℝ F (x,y) (0,1)) y
    rwa [neg_neg]
  have h₂' : (∫ q, (rotatedGradient F q).2) = 0 := by
    rw [Measure.volume_eq_prod ℝ ℝ] at hF h₂ ⊢
    rw [integral_prod_symm _ h₂]
    apply integral_eq_zero_of_ae
    filter_upwards [hn,hF.prod_left_ae,h₂.prod_left_ae] with y hy hi hj
    refine integral_eq_zero_of_hasDerivAt_of_integrable (fun x ↦ ?_) hj hi
    exact (hd (x,y) (fun h ↦ hy (congrArg Prod.snd h))).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))
  rw [integral_neg, neg_eq_zero] at h₁'
  apply Prod.ext
  · exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm hD).symm.trans h₁'
  · exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm hD).symm.trans h₂'

/-- Only the values of the profile on a translate of the kernel support
are used. -/
theorem smul_left {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {k : Plane → V} (hk : Integrable k) (hc : HasCompactSupport k)
    (hf : Continuous f) (z : Plane) :
    Integrable (fun q ↦ f (z-q) • k q) := by
  have h := hf.comp (continuous_const (y := z) |>.sub continuous_id)
  obtain ⟨C,hC⟩ := hc.isCompact.exists_bound_of_continuousOn h.continuousOn
  refine (hk.norm.const_mul C).mono (h.aestronglyMeasurable.smul hk.aestronglyMeasurable)
    (Eventually.of_forall fun q ↦ ?_)
  by_cases hq : q ∈ tsupport k
  · exact (norm_smul_le _ _).trans ((mul_le_mul_of_nonneg_right (hC _ hq)
      (norm_nonneg _)).trans (le_abs_self _))
  · simp [image_eq_zero_of_notMem_tsupport hq]

theorem smul_right {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : Plane → V} (hG : Integrable G) (hc : HasCompactSupport G)
    (hg : Continuous g) (z : Plane) :
    Integrable (fun q ↦ G q • g (z-q)) := by
  have h := hg.comp (continuous_const (y := z) |>.sub continuous_id)
  obtain ⟨C,hC⟩ := hc.isCompact.exists_bound_of_continuousOn h.continuousOn
  refine (hG.norm.mul_const C).mono (hG.aestronglyMeasurable.smul h.aestronglyMeasurable)
    (Eventually.of_forall fun q ↦ ?_)
  by_cases hq : q ∈ tsupport G
  · exact (norm_smul_le _ _).trans ((mul_le_mul_of_nonneg_left (hC _ hq)
      (norm_nonneg _)).trans (le_abs_self _))
  · simp [image_eq_zero_of_notMem_tsupport hq]

theorem product_derivative {q z : Plane} (hg : DifferentiableAt ℝ G q)
    (hf : DifferentiableAt ℝ f (z-q)) :
    HasFDerivAt (fun r ↦ G r * f (z-r))
      (f (z-q) • fderiv ℝ G q - G q • fderiv ℝ f (z-q)) q := by
  have h : HasFDerivAt (fun r ↦ f (z-r)) (-fderiv ℝ f (z-q)) q := by
    simpa using! hf.hasFDerivAt.comp q ((hasFDerivAt_const z q).sub (hasFDerivAt_id q))
  simpa [sub_eq_add_neg,add_comm] using! hg.hasFDerivAt.mul h

/-- Transfer both derivatives at once. The sign from differentiating
'f(z-q)' cancels the sign from integration by parts. -/
theorem transfer (hG : Integrable G) (hc : HasCompactSupport G)
    (hd : ∀ q : Plane, q ≠ 0 → DifferentiableAt ℝ G q)
    (hk : Integrable (rotatedGradient G)) (hf : ContDiff ℝ 1 f) (z : Plane) :
    (∫ q, G q • rotatedGradient f (z-q)) = Kernel.convolve (rotatedGradient G) f z := by
  have h₁ := smul_left hk ((hc.fderiv ℝ).comp_left (g := turn) (map_zero _)) hf.continuous z
  have h₂ := smul_right (g := rotatedGradient f) hG hc (turn.continuous.comp (hf.continuous_fderiv one_ne_zero)) z
  let F : Plane → ℝ := fun q ↦ G q * f (z-q)
  have hi : Integrable F := smul_right hG hc hf.continuous z
  have he : rotatedGradient F =ᵐ[volume]
      fun q ↦ f (z-q) • rotatedGradient G q - G q • rotatedGradient f (z-q) := by
    filter_upwards [show ∀ᵐ q : Plane, q ≠ 0 by simp [ae_iff]] with q hq
    have h := product_derivative (hd q hq) (hf.differentiable one_ne_zero (z-q))
    simp only [F,rotatedGradient,h.fderiv,map_sub,map_smul]
  have hj : Integrable (rotatedGradient F) := (h₁.sub h₂).congr he.symm
  have h := integral_turn_zero hi hj (fun q hq ↦
    (product_derivative (hd q hq) (hf.differentiable one_ne_zero (z-q))).differentiableAt)
  rw [integral_congr_ae he,integral_sub h₁ h₂,sub_eq_zero] at h
  exact h.symm

variable {I : Set ℝ} {w : LevelGraph.Point → ℝ} {t : ℝ}

/-- At fixed time use the genuine physical coordinates. -/
def slice (w : LevelGraph.Point → ℝ) (t : ℝ) (x : Plane) : ℝ := w ((t,x.1),x.2)

theorem slice_smooth (hw : ContDiffOn ℝ 1 w (LevelGraph.cylinder I)) (ht : t ∈ I) :
    ContDiff ℝ 1 (slice w t) :=
  contDiffOn_univ.mp <| hw.comp ((contDiffOn_const.prodMk contDiffOn_fst).prodMk contDiffOn_snd)
    (fun _ _ ↦ ⟨⟨ht,trivial⟩,trivial⟩)

/-- Equality of the velocity from the scalar potential and the actual
convolution, before specializing to the product cutoff. -/
theorem velocity_eq (hG : Integrable G) (hc : HasCompactSupport G)
    (hd : ∀ q : Plane, q ≠ 0 → DifferentiableAt ℝ G q)
    (hk : Integrable (rotatedGradient G)) (hw : ContDiffOn ℝ 1 w (LevelGraph.cylinder I))
    (ht : t ∈ I) :
    rotatedGradient (LevelGraph.potential G w t) =
      Kernel.convolve (rotatedGradient G) (slice w t) := by
  funext z
  have hf := slice_smooth hw ht
  have hi := smul_right hG hc (hf.continuous_fderiv one_ne_zero) z
  have h := LevelGraph.potential_derivative hG hc hw ht z (smul_right hG hc hf.continuous z)
  change turn (fderiv ℝ (LevelGraph.potential G w t) z) = _
  rw [h.fderiv]
  change turn (∫ q, G q • fderiv ℝ (slice w t) (z-q)) = _
  rw [← turn.integral_comp_comm hi]
  simp only [map_smul]
  exact transfer hG hc hd hk hf z

/-- The S4 convention changes the integration variable from the
displacement to the source point. -/
theorem convolve_eq (k : Plane → Plane) (f : Plane → ℝ) :
    Kernel.convolve k f = MatrixContinuity.velocity k f := by
  funext z
  have h := integral_sub_left_eq_self (fun q ↦ f q • k (z-q)) volume z
  simp only [sub_sub_cancel] at h
  exact h

variable {ρ : ℝ → ℝ} {α c d : ℝ}

/-- The same normalization and reciprocal length as the outer equation. -/
theorem kernel_eq (ρ : ℝ → ℝ) (c α d : ℝ) :
    potential ρ c α d = Kernel.potential α c ρ d⁻¹ := by
  funext z
  unfold potential scaledPotential Kernel.potential Kernel.radius
  simp only [Real.sqrt_eq_rpow,← Real.rpow_mul (add_nonneg (sq_nonneg z.1) (sq_nonneg z.2))]
  rw [show (1/2:ℝ) * -α = -α / 2 by ring,mul_comm d⁻¹ z.1,mul_comm d⁻¹ z.2]
  simp only [mul_assoc]

/-- Agreement with the kernel in the nonlinear graph operator of §3. -/
theorem graph_kernel_eq (ρ : ℝ → ℝ) (c α d r v : ℝ) :
    potential ρ c α d (r,v) = CauchyKernel.cutoff ρ d α c r v := by
  simp only [potential,scaledPotential,CauchyKernel.cutoff,CauchyKernel.potential,div_eq_mul_inv]

theorem compact (hs : ∀ x, 1 ≤ |x| → ρ x = 0) (hd : 0 < d) :
    HasCompactSupport (potential ρ c α d) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 d)
  intro z hz
  rw [mem_closedBall_zero_iff]
  exact le_of_not_gt (fun h ↦ hz (potential_vanish hs hd z h))

/-- Absolute convergence for the potential itself. Both the cutoff and
the Euclidean norm are retained in the definition. -/
theorem integrable (hρ : ContDiff ℝ 2 ρ) (hs : ∀ x, 1 ≤ |x| → ρ x = 0)
    (hα : 0 < α) (ha : α < 1) (hd : 0 < d) (c : ℝ) :
    Integrable (potential ρ c α d) := by
  let D := fun z : Plane ↦ ρ (z.1 * d⁻¹) * ρ (z.2 * d⁻¹) * c
  have hD : Continuous D := by have := hρ.continuous; unfold D; fun_prop
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:Plane) d).exists_bound_of_continuousOn
    hD.continuousOn
  have hm := measurable_of_continuousOn_compl_singleton 0
    (potential_smooth (c := c) (α := α) (d := d) hρ).continuousOn
  have hi := Kernel.near_integrable (α := α-1) (by linarith) (d+1)
  refine (hi.norm.const_mul C).mono hm.aestronglyMeasurable (Eventually.of_forall ?_)
  intro z
  by_cases hz : ‖z‖ ≤ d
  · have hb := hC z (mem_closedBall_zero_iff.mpr hz)
    rw [kernel_eq]
    change ‖ρ (d⁻¹*z.1) * ρ (d⁻¹*z.2) * c * Kernel.radius z ^ (-α)‖ ≤ _
    rw [mul_comm d⁻¹ z.1,mul_comm d⁻¹ z.2,norm_mul]
    refine le_trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _)) ?_
    apply le_trans _ (le_abs_self _)
    refine mul_le_mul_of_nonneg_left ?_ ((norm_nonneg _).trans hb)
    rw [Kernel.near,indicator_of_mem (mem_ball_zero_iff.mpr (by linarith : ‖z‖ < d+1)),
      show -1 - (α-1) = -α by ring,
      Real.norm_of_nonneg (Real.rpow_nonneg (show 0 ≤ Kernel.radius z from Real.sqrt_nonneg _) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    by_cases h : z = 0
    · simp [h,Kernel.radius]
    exact Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr h) (Kernel.norm_le_radius z) (by linarith)
  · rw [potential_vanish hs hd z (lt_of_not_ge hz),norm_zero]
    exact norm_nonneg _

/-- The common finite-cutoff kernel of §§3, 5 and 6 with the normalization
coming from the heat kernel. -/
def Gd (ρ : ℝ → ℝ) (α d : ℝ) := potential ρ (HeatKernel.coefficient α) α d

/-- The velocity written exactly as in the outer convolution estimates. -/
def Kd (ρ : ℝ → ℝ) (α d : ℝ) (f : Plane → ℝ) :=
  Kernel.convolve (Kernel.velocity (Kernel.potential α (HeatKernel.coefficient α) ρ d⁻¹)) f

theorem Gd_eq (ρ : ℝ → ℝ) (α d r v : ℝ) :
    Gd ρ α d (r,v) = CauchyKernel.cutoff ρ d α (HeatKernel.coefficient α) r v :=
  graph_kernel_eq _ _ _ _ _ _

theorem Kd_eq (ρ : ℝ → ℝ) (α d : ℝ) (f : Plane → ℝ) :
    Kd ρ α d f = Kernel.convolve (rotatedGradient (Gd ρ α d)) f := by
  rw [Gd,kernel_eq]
  rfl

theorem Kd_matrix (ρ : ℝ → ℝ) (α d : ℝ) (f : Plane → ℝ) :
    Kd ρ α d f = MatrixContinuity.velocity (rotatedGradient (Gd ρ α d)) f :=
  (Kd_eq _ _ _ _).trans (convolve_eq _ _)

variable {C : ℝ}

theorem Gd_integrable (hρ : HeatCutoff.Cutoff ρ C) (hα : 0 < α) (ha : α < 1)
    (hd : 0 < d) : Integrable (Gd ρ α d) :=
  integrable (hρ.smooth.of_le (by simp)) hρ.support hα ha hd _

theorem Kd_integrable (hρ : HeatCutoff.Cutoff ρ C) (ha : α < 1) (hd : 0 < d) :
    Integrable (rotatedGradient (Gd ρ α d)) := by
  obtain ⟨_,_,hk⟩ := potential_cutoff (hρ.smooth.of_le (by simp)) hρ.support
    (HeatKernel.coefficient α) α
  exact (hk d hd).integrable ha

theorem Kd_gradient (hρ : HeatCutoff.Cutoff ρ C) (hα : 0 < α) (ha : α < 1) (hd : 0 < d)
    (hw : ContDiffOn ℝ 1 w (LevelGraph.cylinder I)) (ht : t ∈ I) :
    rotatedGradient (LevelGraph.potential (Gd ρ α d) w t) =
       Kd ρ α d (slice w t) := by
  rw [Kd_eq]
  apply velocity_eq (Gd_integrable hρ hα ha hd) (compact hρ.support hd) _
    (Kd_integrable hρ ha hd) hw ht
  intro q hq
  exact ((potential_smooth (hρ.smooth.of_le (by simp))).contDiffAt
    (isOpen_compl_singleton.mem_nhds hq)).differentiableAt (by norm_num)

/-- Differential operator in the physical variables. V represents
an arbitrary extension of the exterior velocity away from the active bands. -/
def transport (I : Set ℝ) (w : LevelGraph.Point → ℝ) (χ β : ℝ)
    (V : Plane) (t X Y : ℝ) : ℝ :=
  derivWithin (fun s ↦ w ((s,X),Y)) I t +
  (2*χ*X + β*Y + V.1) * deriv (fun x ↦ w ((t,x),Y)) X +
  V.2 * deriv (fun y ↦ w ((t,X),y)) Y

theorem transport_differential (hw : ContDiffOn ℝ 1 w (LevelGraph.cylinder I))
    (hi : UniqueDiffOn ℝ I) (ht : t ∈ I) (χ β : ℝ) (V : Plane) (X Y : ℝ) :
    transport I w χ β V t X Y =
      fderivWithin ℝ w (LevelGraph.cylinder I) ((t,X),Y) ((1,2*χ*X + β*Y + V.1),V.2) := by
  let L := fderivWithin ℝ w (LevelGraph.cylinder I) ((t,X),Y)
  have h := (hw.differentiableOn one_ne_zero ((t,X),Y)
    ⟨⟨ht,trivial⟩,trivial⟩).hasFDerivWithinAt
  have ht' : HasDerivWithinAt (fun s ↦ w ((s,X),Y)) (L ((1,0),0)) I t :=
    h.comp_hasDerivWithinAt (t := LevelGraph.cylinder I) t
      ((((hasDerivAt_id' t).prodMk (hasDerivAt_const t X)).prodMk
        (hasDerivAt_const t Y)).hasDerivWithinAt) (fun _ h ↦ ⟨⟨h,trivial⟩,trivial⟩)
  have hx : HasDerivAt (fun x ↦ w ((t,x),Y)) (L ((0,1),0)) X :=
    h.comp_hasDerivAt (t := LevelGraph.cylinder I) X
      (((hasDerivAt_const X t).prodMk (hasDerivAt_id' X)).prodMk (hasDerivAt_const X Y))
      (Eventually.of_forall (fun _ ↦ ⟨⟨ht,trivial⟩,trivial⟩))
  have hy : HasDerivAt (fun y ↦ w ((t,X),y)) (L ((0,0),1)) Y :=
    h.comp_hasDerivAt (t := LevelGraph.cylinder I) Y
      ((hasDerivAt_const Y (t,X)).prodMk (hasDerivAt_id' Y))
      (Eventually.of_forall (fun _ ↦ ⟨⟨ht,trivial⟩,trivial⟩))
  have he : (((1,2*χ*X + β*Y + V.1),V.2) : LevelGraph.Point) =
      ((1,2*χ*X + β*Y + V.1),0) + V.2 • (((0,0),1) : LevelGraph.Point) := by simp
  rw [transport,ht'.derivWithin (hi _ ht),hx.deriv,hy.deriv,he,map_add,map_smul,
    smul_eq_mul,LevelGraph.split_graph _ (2*χ*X + β*Y + V.1)]

theorem direction_eq (hρ : HeatCutoff.Cutoff ρ C) (hα : 0 < α) (ha : α < 1) (hd : 0 < d)
    (hw : ContDiffOn ℝ 1 w (LevelGraph.cylinder I)) (ht : t ∈ I)
    (ν χ β : ℝ) (Ψ : Plane → ℝ) (X Y : ℝ) :
    let U := ν • Kd ρ α d (slice w t) (X,Y) + rotatedGradient Ψ (X,Y)
    ((1,2*χ*X + β*Y + U.1),U.2) =
      LevelGraph.material (Gd ρ α d) w ν χ β Ψ t X Y := by
  rw [← Kd_gradient hρ hα ha hd hw ht]
  intro U
  let D := fderiv ℝ (LevelGraph.potential (Gd ρ α d) w t) (X,Y)
  let E := fderiv ℝ Ψ (X,Y)
  change ((1,2*χ*X + β*Y + (ν • turn D + turn E).1),(ν • turn D + turn E).2) =
    LevelGraph.direction χ β X Y (ν • D + E)
  rw [← map_smul,← map_add]
  exact congrArg (fun a ↦ ((1,a),turn (ν • D + E) |>.2))
    (sub_eq_add_neg (2*χ*X + β*Y) ((ν • D + E) (0,1))).symm

variable {e : ℝ} {p lam : ℝ → ℝ} {Z : LevelGraph.Point → ℝ}

/-- Lemma 5.3 in the form used for the slow and late intervals. The
choice of exterior field outside the open transition bands is immaterial,
so this covers both the zero extension and the smooth cutoff in 5.10. -/
theorem level {Ψ : ℝ → Plane → ℝ} {ν χ β : ℝ → ℝ}
    (hρ : HeatCutoff.Cutoff ρ C) (hα : 0 < α) (ha : α < 1) (hd : 0 < d)
    (A : LevelGraph.Admissible e I p Z)
    (hi : UniqueDiffOn ℝ I) (hclosed : IsClosed I)
    (hl : ContDiffOn ℝ 1 lam I)
    (hl' : ∀ t ∈ I, HasDerivWithinAt lam (-2*χ t*lam t) I t)
    (hl0 : ∀ t ∈ I, lam t ≠ 0)
    (hΨ : ∀ t ∈ I, ∀ X Y : ℝ, 3 / 4 < |Y| → |Y| < 5 / 4 →
      DifferentiableAt ℝ (Ψ t) (X,Y))
    (hlev : ∀ t ∈ I, ∀ x, ∀ y ∈ LevelGraph.bands e, HasDerivWithinAt (fun s ↦ Z ((s,x),y))
      (lam t * deriv (LevelGraph.bracket (Gd ρ α d) p lam Z (ν t) (β t) (Ψ t) t y) x) I t) :
    let W := LevelGraph.W p lam Z
    ContDiffOn ℝ 1 W (LevelGraph.cylinder I) ∧
    ∀ t ∈ I, ∀ X Y : ℝ, ∀ V : Plane,
      (3/4 < |Y| → |Y| < 5/4 → V = rotatedGradient (Ψ t) (X,Y)) →
      transport I W (χ t) (β t) (ν t • Kd ρ α d (slice W t) (X,Y) + V) t X Y = 0 := by
  intro W
  obtain ⟨hw,hm⟩ := LevelGraph.level (ν := ν) (β := β) A hi hclosed hl hl' hl0
    (Gd_integrable hρ hα ha hd) (compact hρ.support hd) hΨ hlev
  refine ⟨hw,?_⟩
  intro t ht X Y V hv
  unfold W
  rw [transport_differential hw hi ht]
  by_cases hy : 3/4 < |Y| ∧ |Y| < 5/4
  · rw [hv hy.1 hy.2,direction_eq hρ hα ha hd hw ht]
    exact hm t ht X Y
  · rw [A.outside hi hl ht hy]
    rfl

/-- (S4), continuity and trace of the actual convolution matrix in the
same variables used by the transport equation. -/
theorem matrix (hρ : HeatCutoff.Cutoff ρ C) (ha : α < 1) (hd : 0 < d)
    (hw : ContinuousOn w (LevelGraph.cylinder I))
    (hb : ∀ t ∈ I, ∀ X Y : ℝ, w ((t,X),Y) ∈ Icc (0:ℝ) 1)
    (hp : ∀ t ∈ I, ∀ X Y : ℝ, |Y| ≤ 17/20 → w ((t,X),Y) = 1) :
    let A := fun t : I ↦ fderiv ℝ (Kd ρ α d (slice w t)) 0
    Continuous A ∧ ∀ t, trace2 (A t) = 0 := by
  have hc : Continuous (Function.uncurry fun t : I ↦ slice w t) :=
    hw.comp_continuous (f := fun v : I × Plane ↦ ((v.1.val,v.2.1),v.2.2))
      (by fun_prop) (fun v ↦ ⟨⟨v.1.property,trivial⟩,trivial⟩)
  simp only [Kd_matrix]
  exact strip_gradient (hρ.smooth.of_le (by simp)) hρ.support (HeatKernel.coefficient α)
    ha hd hc (fun t z ↦ hb _ t.property z.1 z.2) (fun t z ↦ hp _ t.property z.1 z.2)

section Synthesis

open Compactness VerticalJet AnalyticGraph StarProduct GraphIncrement
open scoped ENNReal

theorem domain_eq (e : ℝ) : domain e = LevelGraph.bands e := union_comm _ _

/-- Read the vertical derivative from the actual first jet. The two-band
relative derivative includes both left and right endpoints. -/
theorem jet_deriv (he : 0 < e) (he' : e ≤ 1/10) (u : Jet (domain e) 1)
    {y : ℝ} (hy : y ∈ LevelGraph.bands e) :
    ∃ D : ℝ, HasDerivWithinAt (fun s ↦ (profile u s).re) D (LevelGraph.bands e) y ∧
      ‖D‖ ≤ ‖u‖ := by
  rw [← domain_eq e] at hy ⊢
  let v := coord (domain e) 1 (0 : Fin 1).succ u
  have hd : HasDerivWithinAt (profile u) (rep v y) (domain e) y :=
    VerticalJet.deriv (domain e) 1 (domain_geometry he he').1 u 0 y hy
  refine ⟨(rep v y).re,Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt y hd,?_⟩
  rw [Real.norm_eq_abs,rep_of_mem _ hy]
  exact (Complex.abs_re_le_norm _).trans (norm_coordCLM_le _ _ _ ⟨y,hy⟩ u)

/-- From the precise §3 (1,1) norm to both numerical bounds in the
level-set lemma. No pointwise derivative bound is assumed. -/
theorem of_mass {μ : Measure ℝ} {f : ℝ → ℝ → Jet (domain e) 1}
    (he : 0 < e) (he' : e ≤ 1/10) (hc : Continuous p)
    (ho : ∀ y, p (-y) = -p y)
    (hs : ∀ y, y ∉ interior (LevelGraph.plus e) ∪ interior (LevelGraph.minus e) → p y = 0)
    (hz : ContDiffOn ℝ 1 Z (LevelGraph.shape I (LevelGraph.bands e)))
    (hm : ∀ t ∈ I, AEStronglyMeasurable (f t) μ)
    (hb : ∀ t ∈ I, mass μ 1 0 (lam t) (f t) ≤ ENNReal.ofReal (1/32))
    (hZ : ∀ t ∈ I, ∀ x, ∀ y ∈ LevelGraph.bands e,
      Z ((t,x),y) = (profile (synth μ (f t) x) y).re) :
    LevelGraph.Admissible e I p Z := by
  have bound (t : ℝ) (ht : t ∈ I) (x : ℝ) : ‖synth μ (f t) x‖ ≤ 1/32 := by
    have hg : IsGraph μ 1 0 (lam t) (f t) :=
      ⟨hm t ht,(hb t ht).trans_lt ENNReal.ofReal_lt_top⟩
    refine (hg.synth_bound le_rfl x).trans ?_
    simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb t ht)
  refine ⟨he,he',hc,ho,hs,hz,?_,?_⟩
  · rintro ⟨⟨t,x⟩,y⟩ h
    rw [hZ t h.1.1 x y h.2]
    exact (Complex.abs_re_le_norm _).trans ((norm_profile _
      (show y ∈ domain e by rw [domain_eq]; exact h.2)).trans (bound t h.1.1 x))
  · rintro ⟨⟨t,x⟩,y⟩ h
    obtain ⟨D,hD,hbD⟩ := jet_deriv he he' (synth μ (f t) x) h.2
    have hD' : HasDerivWithinAt (fun s ↦ Z ((t,x),s)) D (LevelGraph.bands e) y :=
      hD.congr (hZ t h.1.1 x) (hZ t h.1.1 x y h.2)
    have hd := (hz.differentiableOn one_ne_zero _ h).hasFDerivWithinAt.comp_hasDerivWithinAt
      (s := LevelGraph.bands e) y
      (((hasDerivAt_const y (t,x)).prodMk (hasDerivAt_id' y)).hasDerivWithinAt)
      (fun _ hu ↦ ⟨h.1,hu⟩)
    have hu := LevelGraph.unique_bands he y h.2
    change ‖fderivWithin ℝ Z (LevelGraph.shape I (LevelGraph.bands e)) ((t,x),y) (0,1)‖ ≤ _
    rw [← hd.derivWithin hu]
    change ‖derivWithin (fun s ↦ Z ((t,x),s)) (LevelGraph.bands e) y‖ ≤ _
    rw [hD'.derivWithin hu]
    exact hbD.trans (bound t h.1.1 x)

end Synthesis

section Front

variable (B : Weighted.Front)

/-- Equality of the front domains used in the spectral problem and the
level-set construction. -/
theorem both_eq : Weighted.both B = LevelGraph.bands B.ε := by
  rw [GraphFront.both_eq,← domain_eq]
  simp only [VerticalJet.domain,show -(1+B.ε) = -1-B.ε by ring,
    show -(1-B.ε) = -1+B.ε by ring]

theorem smooth_p : ContDiff ℝ ∞ (Weighted.p B) :=
  Complex.reCLM.contDiff.comp (GraphFront.smooth_signed B)

theorem support_p (y : ℝ)
    (hy : y ∉ interior (LevelGraph.plus B.ε) ∪ interior (LevelGraph.minus B.ε)) :
    Weighted.p B y = 0 := by
  have h : EqOn (Weighted.p B) (fun _ ↦ 0) (LevelGraph.bands B.ε)ᶜ := by
    intro z hz
    have ho : z ∉ Weighted.both B := by rw [both_eq]; exact hz
    simp [Weighted.p,GraphFront.phi_out B ho]
  have hc := h.closure (smooth_p B).continuous continuous_const
  have hd : Disjoint (closure (LevelGraph.plus B.ε)) (closure (LevelGraph.minus B.ε)) := by
    rw [LevelGraph.plus,LevelGraph.minus,isClosed_Icc.closure_eq,isClosed_Icc.closure_eq]
    refine Set.disjoint_left.mpr ?_
    intro z hz hz'
    linarith [hz.1,hz'.2,B.small.2]
  rw [closure_compl,LevelGraph.bands,interior_union_of_disjoint_closure hd] at hc
  exact hc hy

theorem positive_p (y : ℝ) (hy : y ∈ LevelGraph.plus B.ε) : Weighted.p B y = B.φ y ^ 2 := by
  rw [Weighted.p,Real.sign_of_pos ((Weighted.left_pos B).trans_le hy.1),one_mul]

theorem mass_p : (∫ y in LevelGraph.plus B.ε, Weighted.p B y) = 1 :=
  (setIntegral_congr_fun (show MeasurableSet (LevelGraph.plus B.ε) from measurableSet_Icc)
    (fun y hy ↦ positive_p B y hy)).trans B.mass

open VerticalJet AnalyticGraph StarProduct GraphIncrement

/-- Assemble the §2 signed front, the §3 weighted graph norm and the
common §6 cutoff. This applies to the slow graph, the late mixed graph and
the first strip by changing only the frequency measure and the interval. -/
theorem front_level {μ : Measure ℝ} {f : ℝ → ℝ → Jet (domain B.ε) 1}
    {Ψ : ℝ → Plane → ℝ} {ν χ β : ℝ → ℝ}
    (hα : 0 < α) (ha : α < 1) (hd : 0 < d) (he : B.ε ≤ 1/10)
    (hi : UniqueDiffOn ℝ I) (hclosed : IsClosed I)
    (hl : ContDiffOn ℝ 1 lam I)
    (hl' : ∀ t ∈ I, HasDerivWithinAt lam (-2*χ t*lam t) I t)
    (hl0 : ∀ t ∈ I, lam t ≠ 0)
    (hz : ContDiffOn ℝ 1 Z (LevelGraph.shape I (LevelGraph.bands B.ε)))
    (hm : ∀ t ∈ I, AEStronglyMeasurable (f t) μ)
    (hb : ∀ t ∈ I, mass μ 1 0 (lam t) (f t) ≤ ENNReal.ofReal (1/32))
    (hZ : ∀ t ∈ I, ∀ x, ∀ y ∈ LevelGraph.bands B.ε,
      Z ((t,x),y) = (profile (synth μ (f t) x) y).re)
    (ho : ∀ t ∈ I, ∀ x, ∀ y ∈ LevelGraph.bands B.ε, Z ((t,-x),-y) = -Z ((t,x),y))
    (hΨ : ∀ t ∈ I, ∀ X Y : ℝ, 3 / 4 < |Y| → |Y| < 5 / 4 →
      DifferentiableAt ℝ (Ψ t) (X,Y))
    (hlev : ∀ t ∈ I, ∀ x, ∀ y ∈ LevelGraph.bands B.ε,
      HasDerivWithinAt (fun s ↦ Z ((s,x),y))
        (lam t * deriv (LevelGraph.bracket (Gd GevreyBump.ρ α d)
          (Weighted.p B) lam Z (ν t) (β t) (Ψ t) t y) x) I t) :
    let W := LevelGraph.W (Weighted.p B) lam Z
    let A := fun t : I ↦ fderiv ℝ (Kd GevreyBump.ρ α d (slice W t)) 0
    ContDiffOn ℝ 1 W (LevelGraph.cylinder I) ∧
    (∀ t ∈ I, ∀ X Y : ℝ, W ((t,-X),-Y) = W ((t,X),Y) ∧
      W ((t,X),Y) ∈ Icc (0:ℝ) 1 ∧ (|Y| ≤ 86/100 → W ((t,X),Y) = 1) ∧
      (114/100 ≤ |Y| → W ((t,X),Y) = 0)) ∧
    (∀ t ∈ I, ∀ X Y : ℝ, ∀ V : Plane,
      (3/4 < |Y| → |Y| < 5/4 → V = rotatedGradient (Ψ t) (X,Y)) →
      transport I W (χ t) (β t) (ν t • Kd GevreyBump.ρ α d (slice W t) (X,Y) + V) t X Y = 0)
      ∧ Continuous A ∧ ∀ t, trace2 (A t) = 0 := by
  intro W A
  have hg := of_mass B.small.1 he (smooth_p B).continuous (Weighted.p_odd B)
    (support_p B) hz hm hb hZ
  obtain ⟨hw,ht⟩ := level (ν := ν) (β := β) GevreyBump.cutoff hα ha hd hg
    hi hclosed hl hl' hl0 hΨ hlev
  have hp (t : ℝ) (ht : t ∈ I) (X Y : ℝ) :=
    hg.W_bounds (lam := lam) hi ht X Y (ho t ht)
      (fun y hy ↦ (positive_p B y hy).symm ▸ sq_nonneg _) (mass_p B)
  refine ⟨hw,fun t h X Y ↦ ⟨hg.W_even hi h X Y (ho t h),hp t h X Y⟩,ht,?_⟩
  exact matrix GevreyBump.cutoff ha hd hw.continuousOn (fun t h X Y ↦ (hp t h X Y).1)
    (fun t h X Y hy ↦ (hp t h X Y).2.1 (by linarith))

end Front

section Frequency

open TimeChange MovingFrame

/-- Discharge the three scale hypotheses in the actual frame of Lemma 5.2.
The subinterval can start either at zero or at the late joining time. -/
theorem frequency {T l : ℝ} {M : ℝ → Mat} (F : Frame T M) (hM : ContinuousOn M (Icc 0 T))
    (hT : 0 < T) (hl : 0 < l) (hs : I ⊆ Icc 0 T) :
    ContDiffOn ℝ 1 (freq l T F.g) I ∧
    (∀ t ∈ I, HasDerivWithinAt (freq l T F.g)
      (-2*longitudinal F t * freq l T F.g t) I t) ∧
    ∀ t ∈ I, 0 < freq l T F.g t := by
  have hd (t) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt (freq l T F.g) (-2*longitudinal F t * freq l T F.g t) (Icc 0 T) t :=
    freq_derivative (χ := longitudinal F) l T (F.positive t ht) (F.dg t ht)
  refine ⟨?_,fun t ht ↦ (hd t (hs ht)).mono hs,
    fun t ht ↦ freq_pos hl (F.positive T ⟨hT.le,le_rfl⟩) (F.positive _ (hs ht))⟩
  have he : ContinuousOn F.e (Icc 0 T) := fun t ht ↦ (F.de _ ht).continuousWithinAt
  have hc : ContinuousOn (longitudinal F) (Icc 0 T) :=
    (he.fst.mul (hM.clm_apply he).fst).add (he.snd.mul (hM.clm_apply he).snd)
  have hf : ContinuousOn (freq l T F.g) (Icc 0 T) :=
    fun t ht ↦ (hd t ht).continuousWithinAt
  have h' : ContinuousOn (fun t ↦ -2*longitudinal F t * freq l T F.g t) (Icc 0 T) :=
    (continuousOn_const.mul hc).mul hf
  apply ContDiffOn.mono _ hs
  rw [← zero_add (1 : ℕ∞ω),
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (uniqueDiffOn_Icc hT)]
  exact ⟨by simp, _,contDiffOn_zero.mpr
    ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.comp_continuousOn h'),
    fun t ht ↦ (hd t ht).hasFDerivWithinAt⟩

end Frequency

section Gradient

open VerticalJet AnalyticGraph StarProduct GraphIncrement
open scoped NNReal ENNReal

theorem horizontal {μ : Measure ℝ} {f : ℝ → Jet (domain e) 1}
    (hm : AEStronglyMeasurable f μ) (hb : mass μ 1 0 (lam t) f ≤ ENNReal.ofReal (1/32))
    (hl : 0 ≤ lam t)
    (hZ : ∀ x, ∀ y ∈ LevelGraph.bands e, Z ((t,x),y) = (profile (synth μ f x) y).re)
    (X U y : ℝ) (hy : y ∈ LevelGraph.bands e) :
    ‖Z ((t,lam t * X),y) - Z ((t,lam t * U),y)‖ ≤ 1/32 * ‖X-U‖ := by
  have hg : IsGraph μ (0+1) 0 (lam t) f :=
    ⟨hm,hb.trans_lt ENNReal.ofReal_lt_top⟩
  have hu := hg.horizontal_increment le_rfl hl (lam t * X) (X-U)
  rw [show lam t * X - lam t * (X-U) = lam t * U by ring] at hu
  rw [hZ _ _ hy,hZ _ _ hy,Real.norm_eq_abs,← Complex.sub_re]
  have hy' : y ∈ domain e := by rwa [domain_eq]
  refine ((Complex.abs_re_le_norm _).trans ((norm_profile_sub _ _ hy').trans hu)).trans ?_
  rw [Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right
    (by simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top hb) (abs_nonneg _)

/-- The physical inverse of a single band has Lipschitz constant at
most 2. Neither a large horizontal scale nor a narrow band causes a loss. -/
theorem component_lip {a b : ℝ} (A : LevelGraph.Component I Z p a b)
    (hi : UniqueDiffOn ℝ I) (hl : ContDiffOn ℝ 1 lam I) (ht : t ∈ I)
    (hZ : ∀ X U y, y ∈ Icc a b →
      ‖Z ((t,lam t * X),y) - Z ((t,lam t * U),y)‖ ≤ 1/32 * ‖X-U‖)
    {P : ℝ≥0} (hp : ∀ y, ‖p y‖ ≤ P) :
    LipschitzWith (2*P) (slice (LevelGraph.W p lam Z) t) := by
  let B := LevelGraph.physicalBand hi A.width hl A.smooth
    (by norm_num : (1/32 : ℝ≥0) < 1) A.vertical
  let R := fun z : Plane ↦ ((t,z.1),z.2)
  have hm (z) : R z ∈ LevelGraph.cylinder I := ⟨⟨ht,trivial⟩,trivial⟩
  have he (z) : slice (LevelGraph.W p lam Z) t z = LevelGraph.tail p (B.invY (R z)) :=
    B.levels_eq (hm z) (fun y hy ↦ A.supp y (fun h ↦ hy (interior_subset h)))
  have htail : LipschitzWith P (LevelGraph.tail p) := by
    have hd := LevelGraph.tail_deriv A.int A.cont
    refine lipschitzWith_of_nnNorm_deriv_le (fun _ ↦ (hd _).differentiableAt) ?_
    intro y
    rw [(hd y).deriv,nnNorm_neg]
    exact hp y
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [he,he]
  refine (htail.dist_le_mul _ _).trans ?_
  have h := (B.contract (hm y)).dist_le_of_fixedPoint (B.invY (R x))
    (y := B.invY (R y)) (B.fixed (hm y))
  have h₁ : dist (B.invY (R x)) (B.extH (R y,B.invY (R x))) ≤ 33/32 * dist x y := by
    let v := B.clip (B.invY (R x))
    have hf : x.2 - Z ((t,lam t*x.1),v) = B.invY (R x) := B.fixed (hm x)
    change dist (B.invY (R x)) (y.2 - Z ((t,lam t*y.1),v)) ≤ _
    rw [← hf,dist_eq_norm,dist_eq_norm,sub_sub_sub_comm]
    apply (norm_sub_le _ _).trans
    have h₁ : ‖x.1-y.1‖ ≤ ‖x-y‖ := norm_fst_le (x-y)
    have h₂ : ‖x.2-y.2‖ ≤ ‖x-y‖ := norm_snd_le (x-y)
    linarith [hZ x.1 y.1 v (B.clip_mem _)]
  have h₂ : dist (B.invY (R x)) (B.invY (R y)) ≤ 2 * dist x y := by
    change _ ≤ _ / (1-((1/32 : ℝ≥0):ℝ)) at h
    norm_num at h
    linarith [dist_nonneg (x := x) (y := y)]
  simp only [NNReal.coe_mul,NNReal.coe_ofNat]
  exact (mul_le_mul_of_nonneg_left h₂ P.coe_nonneg).trans_eq (by ring)

theorem W_lip (A : LevelGraph.Admissible e I p Z)
    (hi : UniqueDiffOn ℝ I) (hl : ContDiffOn ℝ 1 lam I) (ht : t ∈ I)
    (hZ : ∀ X U y, y ∈ LevelGraph.bands e →
      ‖Z ((t,lam t * X),y) - Z ((t,lam t * U),y)‖ ≤ 1/32 * ‖X-U‖)
    {P : ℝ≥0} (hp : ∀ y, ‖p y‖ ≤ P) :
    LipschitzWith (4*P) (slice (LevelGraph.W p lam Z) t) := by
  have hpart (J : Set ℝ) (y : ℝ) : ‖J.indicator p y‖ ≤ P := by
    by_cases hy : y ∈ J
    · rw [indicator_of_mem hy]; exact hp y
    · rw [indicator_of_notMem hy,norm_zero]; exact P.coe_nonneg
  have h₁ := component_lip (A.pos_component hi) hi hl ht
    (fun x u y hy ↦ hZ x u y (Or.inl hy)) (hpart _)
  have h₂ := component_lip (A.neg_component hi) hi hl ht
    (fun x u y hy ↦ hZ x u y (Or.inr hy)) (hpart _)
  have he : slice (LevelGraph.W p lam Z) t =
      slice (LevelGraph.W ((LevelGraph.plus e).indicator p) lam Z) t +
      slice (LevelGraph.W ((LevelGraph.minus e).indicator p) lam Z) t := by
    funext z
    exact A.W_split lam (show ((t,z.1),z.2) ∈ LevelGraph.cylinder I from ⟨⟨ht,trivial⟩,trivial⟩)
  rw [he,show (4:ℝ≥0)*P = 2*P+2*P by ring]
  exact h₁.add h₂

/-- The bound depends only on the front. -/
theorem front_bound (B : Weighted.Front) : ∃ P : ℝ≥0, ∀ y, ‖Weighted.p B y‖ ≤ P := by
  obtain ⟨C,hC⟩ := (GraphFront.both_compact B).exists_bound_of_continuousOn
    (smooth_p B).continuous.continuousOn
  refine ⟨C.toNNReal,fun y ↦ ?_⟩
  by_cases hy : y ∈ Weighted.both B
  · exact (hC y hy).trans (Real.le_coe_toNNReal C)
  · simp [Weighted.p,GraphFront.phi_out B hy]

/-- (S1) on the graph interval. A single threshold in Q works for
every admissible scale, time, frequency measure and graph with this front. -/
theorem front_gradient (B : Weighted.Front) (he : B.ε ≤ 1/10) :
    ∃ Q₀ : ℝ, ∀ Q ≥ Q₀, ∀ {I : Set ℝ} {lam : ℝ → ℝ} {Z : LevelGraph.Point → ℝ}
    {μ : Measure ℝ} {f : ℝ → ℝ → Jet (domain B.ε) 1},
    UniqueDiffOn ℝ I → ContDiffOn ℝ 1 lam I → (∀ t ∈ I, 0 ≤ lam t) →
    ContDiffOn ℝ 1 Z (LevelGraph.shape I (LevelGraph.bands B.ε)) →
    (∀ t ∈ I, AEStronglyMeasurable (f t) μ) →
    (∀ t ∈ I, mass μ 1 0 (lam t) (f t) ≤ ENNReal.ofReal (1/32)) →
    (∀ t ∈ I, ∀ x, ∀ y ∈ LevelGraph.bands B.ε,
      Z ((t,x),y) = (profile (synth μ (f t) x) y).re) →
    ∀ t ∈ I, ∀ z : Plane,
      ‖fderiv ℝ (slice (LevelGraph.W (Weighted.p B) lam Z) t) z‖ ≤ Q := by
  obtain ⟨P,hP⟩ := front_bound B
  refine ⟨((4*P : ℝ≥0) : ℝ),?_⟩
  intro Q hQ I lam Z μ f hi hl hl' hz hm hb hZ t ht z
  have A := of_mass B.small.1 he (smooth_p B).continuous (Weighted.p_odd B)
    (support_p B) hz hm hb hZ
  exact (norm_fderiv_le_of_lipschitz ℝ
    (W_lip A hi hl ht (horizontal (hm t ht) (hb t ht) (hl' t ht) (hZ t ht)) hP)).trans hQ

end Gradient
end Gsqg.LevelVelocity

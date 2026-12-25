module

public import Gsqg.EarlyKernel
public import Gsqg.Kernel
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

/-!
# The time-dependent kernel after the early change of coordinates

In the local construction of Lemma 5.10 the transformed velocity has an L¹
kernel even though it is spatially singular. At a fixed cutoff we give a
single integrable majorant, independent of time, and apply dominated
convergence to the distance between two kernels.
-/

noncomputable section
open Set MeasureTheory Filter Topology Metric
namespace Gsqg.ScaledKernel

open EarlyKernel

abbrev Time (S : ℝ) := Icc (0:ℝ) S
abbrev Mat := Point →L[ℝ] Point

local instance planeHaar : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  infer_instance

variable {S α c d : ℝ} {ρ : ℝ → ℝ}

/-- A joint integrable majorant and almost everywhere continuity in the time
variable imply continuity with values in L¹. -/
theorem goodKernel_of_dominated {k : Time S → Point → Point}
    {b : Point → ℝ} (hb : Integrable b)
    (hm : ∀ t, AEStronglyMeasurable (k t) volume)
    (hbound : ∀ t, ∀ᵐ z, ‖k t z‖ ≤ b z)
    (hc : ∀ᵐ z, Continuous (fun t => k t z)) :
    GoodKernel (∫ z, b z) k := by
  have hi : ∀ t, Integrable (k t) := fun t => hb.mono' (hm t) (hbound t)
  refine ⟨hi, fun t => integral_mono_ae (hi t).norm hb (hbound t), ?_⟩
  rw [continuous_iff_continuous_dist]
  have hd : Continuous (fun p : Time S × Time S =>
      ∫ z, dist (k p.1 z) (k p.2 z)) := by
    apply continuous_of_dominated (bound := fun z => b z + b z)
    · exact fun p => (hm p.1).dist (hm p.2)
    · intro p
      filter_upwards [hbound p.1, hbound p.2] with z h₁ h₂
      rw [Real.norm_of_nonneg dist_nonneg]
      exact (dist_le_norm_add_norm _ _).trans (add_le_add h₁ h₂)
    · exact hb.add hb
    · filter_upwards [hc] with z hz
      exact (hz.comp continuous_fst).dist (hz.comp continuous_snd)
  apply hd.congr
  intro p
  rw [L1.dist_eq_integral_dist]
  apply integral_congr_ae
  filter_upwards [(hi p.1).coeFn_toL1,(hi p.2).coeFn_toL1] with z he₁ he₂
  rw [he₁,he₂]

/-- Here Q is the inverse of the change of coordinates P, while w
absorbs the factor ν / det P. -/
def transformed (P Q : Time S → Mat) (w : Time S → ℝ)
    (k : Point → Point) (t : Time S) (z : Point) : Point :=
  w t • P t (k (Q t z))

variable {P Q : Time S → Mat} {w : Time S → ℝ} {k : Point → Point}

theorem inverse_ne_zero (hinv : ∀ t z, P t (Q t z) = z)
    (t : Time S) {z : Point} (hz : z ≠ 0) : Q t z ≠ 0 := by
  intro h
  apply hz
  rw [← hinv t z,h,map_zero]

private theorem transformed_continuous (hP : Continuous P) (hQ : Continuous Q)
    (hw : Continuous w) (hinv : ∀ t z, P t (Q t z) = z)
    (hc : ContinuousOn k {0}ᶜ) {z : Point} (hz : z ≠ 0) :
    Continuous (fun t => transformed P Q w k t z) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hk : ContinuousAt k (Q t z) :=
    hc.continuousAt (isOpen_compl_singleton.mem_nhds (inverse_ne_zero hinv t hz))
  exact hw.continuousAt.smul (hP.continuousAt.clm_apply
    (hk.comp (f := fun u => Q u z) (hQ.continuousAt.clm_apply continuousAt_const)))

private theorem transformed_measurable (P Q : Time S → Mat) (w : Time S → ℝ)
    (hc : ContinuousOn k {0}ᶜ) (t : Time S) :
    AEStronglyMeasurable (transformed P Q w k t) volume := by
  have hk := measurable_of_continuousOn_compl_singleton 0 hc
  exact ((measurable_const (a := w t)).smul
    ((P t).continuous.measurable.comp (hk.comp (Q t).continuous.measurable))).aestronglyMeasurable

/-- A common compactly supported majorant at all times. The product norm
here measures the box in which the cutoff is supported. -/
theorem transformed_majorant {B C : ℝ} (hα : 0 < α)
    (hB : 0 < B) (hC : 0 ≤ C)
    (hP : ∀ t, ‖P t‖ ≤ B) (hw : ∀ t, ‖w t‖ ≤ B)
    (hinv : ∀ t z, P t (Q t z) = z)
    (hs : ∀ z, d < ‖z‖ → k z = 0)
    (hb : ∀ z, z ≠ 0 → ‖k z‖ ≤ C * ‖z‖ ^ (-1 - α))
    (t : Time S) {z : Point} (hz : z ≠ 0) :
    ‖transformed P Q w k t z‖ ≤
      (B * B * C / B ^ (-1 - α)) * Kernel.near α (B*d+1) z := by
  have hcomp : ‖z‖ ≤ B * ‖Q t z‖ := calc
    _ = ‖P t (Q t z)‖ := by rw [hinv]
    _ ≤ _ := ((P t).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hP t) (norm_nonneg _))
  by_cases hcut : d < ‖Q t z‖
  · rw [transformed, hs _ hcut, map_zero, smul_zero, norm_zero]
    exact mul_nonneg (by positivity) (Kernel.near_nonneg _ _ _)
  have hr : z ∈ ball 0 (B*d+1) := by
    apply mem_ball_zero_iff.mpr
    exact (hcomp.trans (mul_le_mul_of_nonneg_left (le_of_not_gt hcut) hB.le)).trans_lt
      (lt_add_one _)
  rw [Kernel.near, indicator_of_mem hr, transformed, norm_smul]
  have hQ : ‖z‖ / B ≤ ‖Q t z‖ := (div_le_iff₀' hB).mpr hcomp
  have hn := (hb _ (inverse_ne_zero hinv t hz)).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (div_pos (norm_pos_iff.mpr hz) hB) hQ
      (show -1 - α ≤ 0 by linarith)) hC)
  rw [Real.div_rpow (norm_nonneg _) hB.le] at hn
  apply (mul_le_mul (hw t) ((P t).le_opNorm _) (norm_nonneg _) hB.le).trans
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul (hP t) hn (norm_nonneg _) hB.le) hB.le).trans_eq
  ring

private theorem on_interval_bound {E : Type*} [NormedAddCommGroup E]
    {f : Time S → E} (hf : Continuous f) : ∃ B : ℝ, ∀ t, ‖f t‖ ≤ B := by
  let : CompactSpace (Time S) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨B, fun t => hB t (mem_univ _)⟩

theorem transformed_good (hα : 0 < α) (h1 : α < 1)
    (hP : Continuous P) (hQ : Continuous Q) (hw : Continuous w)
    (hinv : ∀ t z, P t (Q t z) = z)
    (hc : ContinuousOn k {0}ᶜ) (hs : ∀ z, d < ‖z‖ → k z = 0)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ z, z ≠ 0 → ‖k z‖ ≤ C * ‖z‖ ^ (-1 - α)) :
    ∃ M : ℝ, 1 ≤ M ∧ GoodKernel M (transformed P Q w k) := by
  obtain ⟨B₁,hB₁⟩ := on_interval_bound hP
  obtain ⟨B₂,hB₂⟩ := on_interval_bound hw
  let B := max 1 (max B₁ B₂)
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hBP : ∀ t, ‖P t‖ ≤ B :=
    fun t => (hB₁ t).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hBw : ∀ t, ‖w t‖ ≤ B :=
    fun t => (hB₂ t).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hne : ∀ᵐ z : Point, z ≠ 0 := by simp [ae_iff]
  have h := goodKernel_of_dominated
    ((Kernel.near_integrable h1 (B*d+1)).const_mul (B*B*C / B ^ (-1-α)))
    (transformed_measurable P Q w hc)
    (fun t => hne.mono fun _ hz =>
      transformed_majorant hα hB hC hBP hBw hinv hs hb t hz)
    (hne.mono fun _ hz => transformed_continuous hP hQ hw hinv hc hz)
  exact ⟨max 1 _, le_max_left _ _,
    h.integrable, fun t => (h.bound t).trans (le_max_right _ _), h.cont⟩

/-- Apply the preceding estimates to the gSQG kernel of Lemma 6.2,
using the reciprocal cutoff length of the Kernel module. -/
theorem gsqg_transformed_good (hα : 0 < α) (h1 : α < 1)
    (hd : 0 < d) (c : ℝ) (hρ : ContDiff ℝ 2 ρ) (hs : ∀ x, 1 < |x| → ρ x = 0)
    (hP : Continuous P) (hQ : Continuous Q) (hw : Continuous w)
    (hinv : ∀ t z, P t (Q t z) = z) :
    ∃ M : ℝ, 1 ≤ M ∧ GoodKernel M
      (transformed P Q w (Kernel.velocity (Kernel.potential α c ρ d⁻¹))) := by
  obtain ⟨C,hC,hb⟩ := Kernel.velocity_bounds α c hρ hs
  refine transformed_good (d := d) hα h1 hP hQ hw hinv
    (Kernel.velocity_contDiffOn α c hρ d⁻¹).continuousOn ?_ hC.le ?_
  · intro z hz
    exact (Kernel.velocity_support α c hs d⁻¹ z
      (by rw [← div_eq_inv_mul, one_lt_div hd]; exact hz)).eq_of_nhds
  · intro z hz
    exact (hb _ (inv_nonneg.mpr hd.le) z hz).1.trans
      (mul_le_mul_of_nonneg_left (Kernel.singular_le_maxNorm hα z) hC.le)

/-! ## Triangular frame in the early interval -/

/-- (X,Y) ↦ (aX + bY,Y), with a = λ and b = β in the manuscript. -/
def frame (a b : ℝ) : Mat :=
  a • (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((1,0):Point) +
  b • (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((1,0):Point) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((0,1):Point)

theorem frame_apply (a b : ℝ) (x : Point) : frame a b x = (a*x.1+b*x.2, x.2) := by
  change a • x.1 • ((1,0):Point) + b • x.2 • ((1,0):Point) + x.2 • ((0,1):Point) = _
  ext <;> simp

def reverseFrame (a b : ℝ) : Mat := frame a⁻¹ (-b/a)

theorem frame_reverse {a : ℝ} (ha : 0 < a) (b : ℝ) (x : Point) :
    frame a b (reverseFrame a b x) = x := by
  rw [reverseFrame, frame_apply,frame_apply]
  ext <;> simp
  field_simp
  ring

theorem reverse_frame {a : ℝ} (ha : 0 < a) (b : ℝ) (x : Point) :
    reverseFrame a b (frame a b x) = x := by
  rw [reverseFrame, frame_apply,frame_apply]
  ext <;> simp
  field_simp
  ring

theorem frame_det (a b : ℝ) : LinearMap.det (frame a b).toLinearMap = a := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Module.Basis.coe_finTwoProd_repr, frame_apply]

def frameEquiv {a : ℝ} (ha : 0 < a) (b : ℝ) : Point ≃L[ℝ] Point where
  toFun := frame a b
  invFun := reverseFrame a b
  left_inv := reverse_frame ha b
  right_inv := frame_reverse ha b
  map_add' := map_add _
  map_smul' := map_smul _
  continuous_toFun := (frame a b).continuous
  continuous_invFun := (reverseFrame a b).continuous

theorem frame_integral {a : ℝ} (ha : 0 < a) (b : ℝ) (F : Point → Point) :
    (∫ z, F (frame a b z)) = a⁻¹ • ∫ z, F z := by
  have hm : MeasurableEmbedding (frame a b).toLinearMap :=
    (frameEquiv ha b).toHomeomorph.measurableEmbedding
  have hdet : LinearMap.det (frame a b).toLinearMap ≠ 0 := by rw [frame_det]; exact ha.ne'
  change (∫ z, F ((frame a b).toLinearMap z)) = _
  rw [← hm.integral_map F, Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet,
    frame_det, abs_of_pos (inv_pos.mpr ha), integral_smul_measure,
    ENNReal.toReal_ofReal (inv_pos.mpr ha).le]

/-- The transported velocity kernel in the frame, with the Jacobian
factor determined by the change of variables in the Bochner integral. -/
def pushed (k : Point → Point) (a b ν : ℝ) (z : Point) : Point :=
  (ν/a) • frame a b (k (reverseFrame a b z))

theorem pushed_convolve {a : ℝ} (ha : 0 < a) (b ν : ℝ)
    (k : Point → Point) (v : Point → ℝ) (x : Point) :
    Kernel.convolve (pushed k a b ν) v (frame a b x) =
      ν • frame a b (Kernel.convolve k (fun z => v (frame a b z)) x) := by
  let F := fun z => v (frame a b x - z) • pushed k a b ν z
  let f := fun z => v (frame a b (x-z)) • k z
  have h : (∫ z, F (frame a b z)) = (ν/a) • frame a b (∫ z, f z) := by
    change _ = (ν/a) • frameEquiv ha b (∫ z, f z)
    rw [← (frameEquiv ha b).integral_comp_comm f, ← integral_smul]
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    change v (frame a b x - frame a b z) • pushed k a b ν (frame a b z) =
      (ν/a) • frame a b (f z)
    rw [pushed,reverse_frame ha,smul_comm,← map_smul,← map_sub]
  rw [frame_integral ha b F] at h
  have h' := congrArg (fun y : Point => a • y) h
  rw [smul_inv_smul₀ ha.ne', ← mul_smul, mul_div_cancel₀ _ ha.ne'] at h'
  exact h'

theorem frame_continuous {a b : Time S → ℝ} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun t => frame (a t) (b t)) :=
  ((ha.smul continuous_const).add (hb.smul continuous_const)).add continuous_const

/-- The kernel required in the early iteration for every continuous
positive horizontal factor, continuous shear and continuous time rate. -/
theorem early_kernel {a b ν : Time S → ℝ} (ha : Continuous a) (hp : ∀ t, 0 < a t)
    (hb : Continuous b) (hν : Continuous ν)
    (hα : 0 < α) (h1 : α < 1) (hd : 0 < d) (c : ℝ)
    (hρ : ContDiff ℝ 2 ρ) (hs : ∀ x, 1 < |x| → ρ x = 0) :
    ∃ M : ℝ, 1 ≤ M ∧ GoodKernel M
      (fun t => pushed (Kernel.velocity (Kernel.potential α c ρ d⁻¹)) (a t) (b t) (ν t)) := by
  have hne : ∀ t, a t ≠ 0 := fun t => (hp t).ne'
  have hQ : Continuous (fun t => reverseFrame (a t) (b t)) :=
    frame_continuous (ha.inv₀ hne) (hb.neg.div ha hne)
  exact gsqg_transformed_good hα h1 hd c hρ hs (frame_continuous ha hb) hQ
    (hν.div ha hne) (fun t => frame_reverse (hp t) (b t))

theorem increase_mass {K M : ℝ} {g : Time S → Point → Point}
    (hg : GoodKernel K g) (hle : K ≤ M) : GoodKernel M g :=
  ⟨hg.integrable, fun t => (hg.bound t).trans hle, hg.cont⟩

/-- The first component of the jet convolution agrees with the original
Bochner integral. The jet-valued integrand is itself integrable. -/
theorem jet_convolve {K M : ℝ} {g : Time S → Point → Point}
    (hg : GoodKernel K g) {v : Domain S → Jet ℝ} (hv : Good M v) (t : Time S) (x : Point) :
    (convolution g v (t,x)).1 = Kernel.convolve (g t) (fun y => (v (t,y)).1) x := by
  have h : Integrable (fun z => action (v (t,x-z)) (g t z)) := by
    apply Integrable.mono' ((hg.integrable t).norm.const_mul M)
    · exact continuous_action.comp_aestronglyMeasurable₂
        (hv.cont.comp (continuous_const.prodMk
          (continuous_const.sub continuous_id))).aestronglyMeasurable
        (hg.integrable t).aestronglyMeasurable
    · exact Eventually.of_forall fun z => (action_bound _ _).trans
        (mul_le_mul_of_nonneg_right (hv.bound _) (norm_nonneg _))
  exact ((ContinuousLinearMap.fst ℝ Point (Point →L[ℝ] Point)).integral_comp_comm h).symm

/-- At a Picard iterate the value component of U is indeed the physical
velocity multiplied by the moving frame. -/
theorem jet_velocity {K M : ℝ} {a b ν : Time S → ℝ}
    {g : Point → Point} (hp : ∀ t, 0 < a t)
    (hg : GoodKernel K (fun t => pushed g (a t) (b t) (ν t)))
    {v : Domain S → Jet ℝ} (hv : Good M v)
    {ext : Domain S → Jet Point} {V : Domain S → Point}
    (hext : ∀ t x, (ext (t,frame (a t) (b t) x)).1 = frame (a t) (b t) (V (t,x)))
    (t : Time S) (x : Point) :
    (U (fun s => pushed g (a s) (b s) (ν s)) ext v (t,frame (a t) (b t) x)).1 =
      frame (a t) (b t) (ν t • Kernel.convolve g
        (fun y => (v (t,frame (a t) (b t) y)).1) x + V (t,x)) := by
  rw [U, Prod.fst_add, jet_convolve hg hv, hext, pushed_convolve (hp t), map_add, map_smul]


/-! ## Jets in transformed coordinates -/

section Jets

variable {M B : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def preJet (Q : Time S → Mat) (u : Domain S → Jet E) (p : Domain S) : Jet E :=
  ((u (p.1,Q p.1 p.2)).1,(u (p.1,Q p.1 p.2)).2.comp (Q p.1))

def postJet (P : Time S → Mat) (u : Domain S → Jet Point) (p : Domain S) : Jet Point :=
  (P p.1 (u p).1,(P p.1).comp (u p).2)

/-- A time-dependent spatial substitution preserves the jet conditions,
with one power of the coordinate bound for each derivative. -/
theorem preJet_good (hM : 0 ≤ M) (hB : 1 ≤ B) (hq : Continuous Q) (hb : ∀ t, ‖Q t‖ ≤ B)
    {u : Domain S → Jet E} (hu : Good M u) : Good (M * B^2) (preJet Q u) := by
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hBB : B ≤ B^2 := by nlinarith
  have hMB := mul_le_mul_of_nonneg_left hBB hM
  have hc := hu.cont.comp (continuous_fst.prodMk ((hq.comp continuous_fst).clm_apply continuous_snd))
  apply Good.of_hasFDerivAt (by positivity)
  · exact hc.fst.prodMk (hc.snd.clm_comp (hq.comp continuous_fst))
  · intro p
    let U := u (p.1,Q p.1 p.2)
    have hU : ‖U‖ ≤ M := hu.bound _
    apply norm_prod_le_iff.mpr
    refine ⟨((norm_fst_le U).trans hU).trans ((le_mul_of_one_le_right hM hB).trans hMB), ?_⟩
    exact (U.2.opNorm_comp_le _).trans ((mul_le_mul ((norm_snd_le _).trans hU)
      (hb p.1) (norm_nonneg _) hM).trans hMB)
  · intro t x
    exact (hu.hasFDerivAt t (Q t x)).comp (f := Q t) x (Q t).hasFDerivAt
  · intro t x y
    let A := (u (t,Q t x)).2
    let D := (u (t,Q t y)).2
    have hs : ‖Q t x - Q t y‖ ≤ B * ‖x-y‖ := by
      rw [← map_sub]
      exact ((Q t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hb t) (norm_nonneg _))
    have hA : ‖A - D‖ ≤ M * (B * ‖x-y‖) :=
      (norm_snd_le _).trans ((hu.lip t (Q t x) (Q t y)).trans (mul_le_mul_of_nonneg_left hs hM))
    change ‖A.comp (Q t) - D.comp (Q t)‖ ≤ _
    rw [← ContinuousLinearMap.sub_comp]
    apply ((A-D).opNorm_comp_le _).trans
    exact (mul_le_mul hA (hb t) (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- The factor P on the output velocity costs only a single matrix norm. -/
theorem postJet_good (hM : 0 ≤ M) (hB : 1 ≤ B) (hp : Continuous P) (hb : ∀ t, ‖P t‖ ≤ B)
    {u : Domain S → Jet Point} (hu : Good M u) : Good (B * M) (postJet P u) := by
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  apply Good.of_hasFDerivAt (by positivity)
  · exact ((hp.comp continuous_fst).clm_apply hu.cont.fst).prodMk
      ((hp.comp continuous_fst).clm_comp hu.cont.snd)
  · intro p
    apply norm_prod_le_iff.mpr
    exact ⟨((P p.1).le_opNorm _).trans (mul_le_mul (hb p.1)
      ((norm_fst_le _).trans (hu.bound p)) (norm_nonneg _) hB₀),
      ((P p.1).opNorm_comp_le _).trans (mul_le_mul (hb p.1)
      ((norm_snd_le _).trans (hu.bound p)) (norm_nonneg _) hB₀)⟩
  · intro t x
    exact (P t).hasFDerivAt.comp x (hu.hasFDerivAt t x)
  · intro t x y
    change ‖(P t).comp (u (t,x)).2 - (P t).comp (u (t,y)).2‖ ≤ _
    rw [← ContinuousLinearMap.comp_sub, mul_assoc]
    exact ((P t).opNorm_comp_le _).trans (mul_le_mul (hb t)
      ((norm_snd_le _).trans (hu.lip t x y)) (norm_nonneg _) hB₀)

/-- The admissible bound on the transformed exterior field can depend
on the fixed scales, including the shear over the early interval. -/
theorem exterior_good {a b : Time S → ℝ} (ha : Continuous a) (hp : ∀ t, 0 < a t)
    (hb : Continuous b) (hM : 0 ≤ M)
    {u : Domain S → Jet Point} (hu : Good M u) :
    ∃ D : ℝ, 1 ≤ D ∧ Good D
      (postJet (fun t => frame (a t) (b t))
        (preJet (fun t => reverseFrame (a t) (b t)) u)) := by
  have hne : ∀ t, a t ≠ 0 := fun t => (hp t).ne'
  have hQ : Continuous (fun t => reverseFrame (a t) (b t)) :=
    frame_continuous (ha.inv₀ hne) (hb.neg.div ha hne)
  have hP := frame_continuous ha hb
  obtain ⟨B,hB⟩ := on_interval_bound hQ
  obtain ⟨A,hA⟩ := on_interval_bound hP
  have hu' := preJet_good hM (le_max_left 1 B) hQ (fun t => (hB t).trans (le_max_right _ _)) hu
  have hu'' := postJet_good (by positivity) (le_max_left 1 A) hP
    (fun t => (hA t).trans (le_max_right _ _)) hu'
  exact ⟨max 1 _, le_max_left _ _, hu''.mono (le_max_right _ _)⟩

/-- Terminal data are pulled back by the inverse frame at the terminal
time. This frame is constant during the initialization of each iteration. -/
theorem terminal_good (hM : 0 ≤ M) (a b : ℝ)
    {u : Point → Jet ℝ} (hu : Good (S := S) M (fun p => u p.2)) :
    ∃ D : ℝ, 1 ≤ D ∧ Good (S := S) D
      (fun p => ((u (reverseFrame a b p.2)).1,
        (u (reverseFrame a b p.2)).2.comp (reverseFrame a b))) := by
  have h := preJet_good hM (le_max_left 1 ‖reverseFrame a b‖)
    (continuous_const (y := reverseFrame a b)) (fun _ => le_max_right _ _) hu
  exact ⟨max 1 _,le_max_left _ _,h.mono (le_max_right _ _)⟩

end Jets

end Gsqg.ScaledKernel

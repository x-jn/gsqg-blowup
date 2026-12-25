module

public import Gsqg.FirstTransport
public import Gsqg.FirstSmooth
public import Gsqg.FirstPlateau
public import Gsqg.ExteriorRotation
public import Gsqg.EarlyBounds
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section

/-!
# Inputs for the first-strip smoothness bootstrap (Proposition 5.13, Step 5)

Work in the physical 2π-periodic coordinates. The kernel in the plane
convolution is zero outside one cell. The exterior velocity is obtained
by cutting off the *stream* in the vertical coordinate. Only the support
and L¹-continuity of the exterior source are needed for this operation.
No smoothness at positive times of the transported scalar is used.
-/

noncomputable section

namespace Gsqg.FirstSmoothInput

open Set Filter Real MeasureTheory Metric
open scoped Topology ContDiff
open EarlyKernel (Domain)
open EarlyTensor (BddJet BoundJet)
open HeatVelocity (kernel kernel_periodic)
open HeatPotential (potential potential_periodic)
open StripSpace (Parameters)
open StripSource (Family firstRegion)

variable {α a δ T γ : ℝ} {W : Path} {b : Parameters}

section Cell

/-- Plane kernel for the self-induced velocity, with the amplitude included. -/
def plane (α a : ℝ) : Point → Point := cell.indicator (fun z => a • kernel α z)

theorem plane_integrable (ha : 0 < α) (h1 : α < 1) (a : ℝ) : Integrable (plane α a) :=
  (integrable_indicator_iff (show MeasurableSet cell from measurableSet_Icc)).mpr
    (Integrable.smul a (HeatVelocity.kernel_integrable ha h1))

private theorem bounded {E : Type} [NormedAddCommGroup E] {f : Point → E}
    (hc : Continuous f) (hp : Periodic f) : ∃ C, ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact cell).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C,fun x => ?_⟩
  obtain ⟨z,hz,k,rfl⟩ := Quotient.exists_cell x
  rw [hp]
  exact hC z hz

/-- This formula applies to a continuous periodic W before any gain of
regularity. The integral is not normalized by the area of the cell. -/
theorem plane_velocity (ha : 0 < α) (h1 : α < 1) (a : ℝ) {f : Field}
    (hc : Continuous f) (hp : Periodic f) (x : Point) :
    Kernel.convolve (plane α a) f x = a • TorusKernel.velocity (kernel α) f x := by
  let F := fun y : Point => f (x+y) • kernel α (-y)
  obtain ⟨C,hC⟩ := bounded hc hp
  have hi : IntegrableOn F cell := by
    refine ((HeatVelocity.kernel_integrable ha h1).norm.const_mul C).mono' ?_ ?_
    · exact (hc.comp (continuous_const.add continuous_id)).aestronglyMeasurable.smul
        ((HeatVelocity.kernel_measurable ha h1).comp measurable_neg).aestronglyMeasurable
    · refine .of_forall fun y => ?_
      rw [show F y = _ from rfl, norm_smul, HeatVelocity.kernel_odd, norm_neg]
      exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  have hper : Periodic F := by
    intro y j
    simp only [F, ← add_assoc, hp _ j, HeatVelocity.kernel_odd, kernel_periodic α y j]
  have he : TorusKernel.velocity (kernel α) f x = ∫ y in cell, F y := by
    rw [← TorusConvolution.integral_sub_right hper hi x]
    apply integral_congr_ae
    exact .of_forall fun y => by simp only [F, add_sub_cancel, neg_sub]
  rw [he, ← integral_indicator (show MeasurableSet cell from measurableSet_Icc),
    ← integral_smul, Kernel.convolve, ← integral_neg_eq_self _ volume]
  apply integral_congr_ae
  refine .of_forall fun y => ?_
  simp only [plane, F, TorusKernel.cell_eq, indicator, mem_closedBall_zero_iff,
    norm_neg, sub_neg_eq_add]
  split
  · exact smul_comm _ _ _
  · simp

/-- Bounds on all curried spatial derivatives of a fixed smooth lift. -/
theorem initial {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point → E} (hf : ContDiff ℝ ∞ f) (hp : Periodic f) (T : ℝ) (n : ℕ) :
    ∃ B, BddJet n B (fun p : Domain T => f p.2) := by
  induction n generalizing E with
  | zero =>
    obtain ⟨B,hB⟩ := bounded hf.continuous hp
    exact ⟨B,hf.continuous.comp continuous_snd,fun p => hB p.2,by simp⟩
  | succ n ih =>
    obtain ⟨B,hB⟩ := bounded hf.continuous hp
    obtain ⟨D,hD⟩ := ih (hf.fderiv_right (m := ∞) (by simp)) (Quotient.periodic_fderiv hp)
    exact ⟨max B D, BoundJet.succ (hf.continuous.comp continuous_snd)
      (fun p => (hB p.2).trans (le_max_left _ _))
      (fun _ z => (hf.differentiable (by simp) z).hasFDerivAt)
      (EarlyBounds.jet_mono hD (le_max_right _ _))⟩

theorem smooth_initial {f : Field} (hf : SmoothPeriodic f) (T : ℝ) (n : ℕ) :
    ∃ B, BddJet n B (fun p : Domain T => f p.2) := initial hf.1 hf.2 T n

end Cell

section Cut

/-- A smooth bump on the vertical circle, made from cos Y. -/
def bump {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ π) : ContDiffBump (1:ℝ) :=
  ⟨1 - cos a,1 - cos b,sub_pos.mpr (by
    simpa only [cos_zero] using cos_lt_cos_of_nonneg_of_le_pi le_rfl (hab.le.trans hb) ha),
    sub_lt_sub_left (cos_lt_cos_of_nonneg_of_le_pi ha.le hb hab) _⟩

def window {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ π) (z : Point) :=
  bump ha hab hb (cos z.2)

variable {u v : ℝ} (hu : 0 < u) (huv : u < v) (hv : v ≤ π)

theorem window_smooth : ContDiff ℝ ∞ (window hu huv hv) :=
  (bump hu huv hv).contDiff.comp contDiff_snd.cos

theorem window_periodic : Periodic (window hu huv hv) := by
  intro z k
  change bump hu huv hv (cos (z.2 + 2*π*k.2)) = bump hu huv hv (cos z.2)
  rw [mul_comm (2*π), cos_add_int_mul_two_pi]

private theorem distance (z : Point) : dist (cos z.2) (1:ℝ) = 1 - cos |z.2| := by
  rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (cos_le_one _)), cos_abs]

theorem window_inner {z : Point} (hz : |z.2| ≤ u) : window hu huv hv z = 1 := by
  apply (bump hu huv hv).one_of_mem_closedBall
  rw [mem_closedBall,distance]
  exact sub_le_sub_left (cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (huv.le.trans hv) hz) _

theorem window_outer {z : Point} (hz : v ≤ |z.2|) (hp : |z.2| ≤ π) :
    window hu huv hv z = 0 := by
  apply (bump hu huv hv).zero_of_le_dist
  rw [distance]
  exact sub_le_sub_left (cos_le_cos_of_nonneg_of_le_pi (hu.le.trans huv.le) hp hz) _

variable (hd : 0 < δ) (hd' : δ ≤ 1)

include hd' in
public theorem scales :
    δ/4 ≤ π ∧ 4/5 * δ ≤ π ∧ 3/2 * δ ≤ π := by
  constructor
  · linarith [pi_gt_three]
  constructor <;> linarith [pi_gt_three]

/-- Physical version of χ₂, at the original vertical period. -/
def chi (z : Point) :=
  (1 - window (show 0 < δ/2 by positivity) (show δ/2 < 4/5*δ by linarith)
    (scales hd').2.1 z) *
    window (show 0 < 6/5*δ by positivity) (show 6/5*δ < 3/2*δ by linarith)
      (scales hd').2.2 z

theorem chi_smooth : ContDiff ℝ ∞ (chi hd hd') :=
  (contDiff_const.sub (window_smooth _ _ _)).mul (window_smooth _ _ _)

theorem chi_periodic : Periodic (chi hd hd') := by
  intro z k
  simp only [chi, window_periodic _ _ _ z k]

theorem chi_outer {z : Point} (h : |z.2| ≤ δ/2 ∨ (3/2*δ ≤ |z.2| ∧ |z.2| ≤ π)) :
    chi hd hd' z = 0 := by
  unfold chi
  rcases h with h|⟨h,h'⟩
  · rw [window_inner _ _ _ h, sub_self, zero_mul]
  · rw [window_outer _ _ _ h h', mul_zero]

theorem chi_inner {z : Point} (h : 4/5*δ ≤ |z.2|) (h' : |z.2| ≤ 6/5*δ) :
    chi hd hd' z = 1 := by
  unfold chi
  rw [window_outer _ _ _ h (by linarith [pi_gt_three]),window_inner _ _ _ h',sub_zero,one_mul]

theorem chi_even (z : Point) : chi hd hd' (-z) = chi hd hd' z := by
  simp only [chi, window, Prod.snd_neg, cos_neg]

/-- Regularize the Green function on a much smaller band. This auxiliary
cutoff is identically inactive wherever χ₂ contributes to the integral. -/
def safe (α : ℝ) (z : Point) :=
  (1 - window (show 0 < δ/8 by positivity) (show δ/8 < δ/4 by linarith)
    (scales hd').1 z) * potential α z

theorem safe_periodic (α : ℝ) : Periodic (safe hd hd' α) := by
  intro z k
  simp only [safe, window_periodic _ _ _ z k, potential_periodic α z k]

theorem safe_eq (α : ℝ) {z : Point} (hz : δ/4 ≤ |z.2|) (hp : |z.2| ≤ π) :
    safe hd hd' α z = potential α z := by
  rw [safe,window_outer _ _ _ hz hp,sub_zero,one_mul]

theorem safe_smooth (ha : 0 < α) (h1 : α < 1) : ContDiff ℝ ∞ (safe hd hd' α) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  obtain ⟨w,hw,k,rfl⟩ := Quotient.exists_cell z
  have hs : ContDiffAt ℝ ∞ (safe hd hd' α) w := by
    by_cases h : w = 0
    · subst w
      apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      have h0 : |(0:Point).2| < δ/8 := by simp; positivity
      filter_upwards [continuous_snd.abs.continuousAt.eventually (gt_mem_nhds h0)] with x hx
      rw [safe, window_inner _ _ _ (le_of_lt hx), sub_self, zero_mul]
    exact (contDiffAt_const.sub (window_smooth _ _ _).contDiffAt).mul
      (HeatPotentialBound.smooth ha h1 (HeatPotentialBound.cell_box hw) h)
  have he : safe hd hd' α = (safe hd hd' α) ∘ (fun y => y-lattice k) := by
    funext y
    simpa only [Function.comp_apply,sub_add_cancel] using safe_periodic hd hd' α (y-lattice k) k
  rw [he]
  exact (show ContDiffAt ℝ ∞ (safe hd hd' α) (w+lattice k-lattice k) by simpa using hs).comp _
    (f := fun y => y-lattice k) (contDiffAt_id.sub contDiffAt_const)

/-- Equality with the original weighted Green integrand on the whole lift. -/
theorem cutoff_eq (α : ℝ) (x y : Point) (hy : |y.2| ≤ δ/8) :
    chi hd hd' x * safe hd hd' α (x-y) = chi hd hd' x * potential α (x-y) := by
  obtain ⟨z,hz,k,rfl⟩ := Quotient.exists_cell x
  rw [chi_periodic, ← sub_add_eq_add_sub, safe_periodic, potential_periodic]
  have hz' : |z.2| ≤ π := abs_le.mpr ⟨hz.1.2,hz.2.2⟩
  by_cases h : chi hd hd' z = 0
  · rw [h,zero_mul,zero_mul]
  have hlo : δ/2 < |z.2| := lt_of_not_ge fun he => h (chi_outer hd hd' (.inl he))
  have hhi : |z.2| < 3/2 * δ :=
    lt_of_not_ge fun he => h (chi_outer hd hd' (.inr ⟨he,hz'⟩))
  rw [safe_eq hd hd' α (z := z-y)
    (by rw [Prod.snd_sub]; linarith [abs_sub_abs_le_abs_sub z.2 y.2])
    (by rw [Prod.snd_sub]; linarith [abs_sub z.2 y.2,pi_gt_three])]

end Cut

section Integration

open ExteriorRescaling (CellSource)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Point → Point → E} (hs : ContDiff ℝ ∞ (Function.uncurry H))
    (hp : ∀ y, Periodic (fun x => H x y))

/-- Every derivative is periodic in the first variable. The second variable
stays in the integration cell. -/
def left (H : Point → Point → E) (x y : Point) : Point →L[ℝ] E :=
  fderiv ℝ (fun z => H z y) x

include hs in
theorem smooth_left : ContDiff ℝ ∞ (Function.uncurry (left H)) := by
  have h : ContDiffOn ℝ (∞ + 1) (Function.uncurry H) (univ ×ˢ univ) :=
    (hs.of_le (by simp)).contDiffOn
  have h' := h.fderiv_left isOpen_univ (n := ∞)
  rw [univ_prod_univ,contDiffOn_univ] at h'
  exact h'

include hp in
theorem periodic_left (y : Point) : Periodic (fun x => left H x y) :=
  Quotient.periodic_fderiv (hp y)

include hs hp in
theorem kernel_bound : ∃ C : ℝ, ∀ x, ∀ y ∈ cell, ‖H x y‖ ≤ C := by
  have h : IsCompact cell := isCompact_Icc
  obtain ⟨C,hC⟩ := (h.prod h).exists_bound_of_continuousOn hs.continuous.continuousOn
  refine ⟨C,fun x y hy => ?_⟩
  obtain ⟨z,hz,k,rfl⟩ := Quotient.exists_cell x
  rw [show H (z+lattice k) y = _ from hp y z k]
  exact hC (z,y) ⟨hz,hy⟩

def avg (H : Point → Point → E) (θ : CellSource) (x : Point) :=
  ∫ y in cell, θ y • H x y

theorem integrable_source (θ : CellSource) : Integrable θ (volume.restrict cell) :=
  memLp_one_iff_integrable.mp (Lp.memLp θ)

include hs in
theorem integrand_meas (θ : CellSource) (x : Point) :
    AEStronglyMeasurable (fun y => θ y • H x y) (volume.restrict cell) :=
  (integrable_source θ).aestronglyMeasurable.smul
    (hs.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable

theorem major {C : ℝ} (hC : ∀ x, ∀ y ∈ cell, ‖H x y‖ ≤ C) (θ : CellSource) (x : Point) :
    ∀ᵐ y ∂volume.restrict cell, ‖θ y • H x y‖ ≤ ‖θ y‖ * C := by
  filter_upwards [ae_restrict_mem (show MeasurableSet cell from measurableSet_Icc)] with y hy
  exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (hC _ _ hy) (norm_nonneg _))

include hs hp in
theorem integrand_int (θ : CellSource) (x : Point) :
    IntegrableOn (fun y => θ y • H x y) cell := by
  obtain ⟨C,hC⟩ := kernel_bound hs hp
  exact ((integrable_source θ).norm.mul_const C).mono'
    (integrand_meas hs θ x) (major hC θ x)

include hs hp in
theorem avg_continuous (θ : CellSource) : Continuous (avg H θ) := by
  obtain ⟨C,hC⟩ := kernel_bound hs hp
  exact continuous_of_dominated (integrand_meas hs θ) (major hC θ)
    ((integrable_source θ).norm.mul_const C) (.of_forall fun y =>
      continuous_const.smul (hs.continuous.comp (continuous_id.prodMk continuous_const)))

include hs hp in
theorem avg_diff {C : ℝ} (hC : ∀ x, ∀ y ∈ cell, ‖H x y‖ ≤ C)
    (θ ψ : CellSource) (x : Point) :
    ‖avg H θ x - avg H ψ x‖ ≤ ‖θ-ψ‖ * C := by
  have he : avg H θ x - avg H ψ x = avg H (θ-ψ) x := by
    rw [avg,avg,avg,← integral_sub (integrand_int hs hp θ x) (integrand_int hs hp ψ x)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub θ ψ] with y hy
    rw [hy,Pi.sub_apply,sub_smul]
  rw [he,avg,L1.norm_eq_integral_norm,← integral_mul_const]
  exact norm_integral_le_of_norm_le ((integrable_source _).norm.mul_const C) (major hC _ _)

include hs hp in
theorem avg_joint (q : C(Icc (0:ℝ) T, CellSource)) :
    Continuous (fun p : Domain T => avg H (q p.1) p.2) := by
  obtain ⟨C,hC⟩ := kernel_bound hs hp
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have hz : Tendsto (fun z : Domain T => ‖q z.1 - q p.1‖ * C) (𝓝 p) (𝓝 0) := by
    simpa using! (((q.continuous.comp continuous_fst).sub (continuous_const (y := q p.1))).norm.mul
      (continuous_const (y := C))).tendsto p
  have ht : Tendsto (fun z : Domain T => avg H (q z.1) z.2 - avg H (q p.1) z.2)
      (𝓝 p) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
        (fun _ => norm_nonneg _) (fun _ => avg_diff hs hp hC _ _ _))
  simpa only [sub_add_cancel,zero_add,Function.comp_apply] using!
    ht.add (((avg_continuous hs hp (q p.1)).comp continuous_snd).tendsto p)

include hs hp in
theorem avg_deriv (θ : CellSource) (x : Point) :
    HasFDerivAt (avg H θ) (avg (left H) θ x) x := by
  obtain ⟨C,hC⟩ := kernel_bound (smooth_left hs) (periodic_left hp)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun z y => θ y • H z y) (F' := fun z y => θ y • left H z y)
    univ_mem (Eventually.of_forall (integrand_meas hs θ)) (integrand_int hs hp θ x)
    (integrand_meas (smooth_left hs) θ x) ?_ ((integrable_source θ).norm.mul_const C) ?_
  · filter_upwards [ae_restrict_mem (show MeasurableSet cell from measurableSet_Icc)] with y hy z _
    exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (hC _ _ hy) (norm_nonneg _))
  · refine .of_forall fun y z _ => ?_
    have hh : ContDiff ℝ ∞ (fun z => H z y) :=
      hs.comp (contDiff_id.prodMk contDiff_const)
    exact ((hh.differentiable (by simp) z).hasFDerivAt.const_smul (θ y))

include hs hp in
theorem avg_bounded (q : C(Icc (0:ℝ) T, CellSource)) :
    ∃ C, ∀ p : Domain T, ‖avg H (q p.1) p.2‖ ≤ C := by
  have hc := avg_joint hs hp q
  have hb : ∃ C, ∀ p : Domain T, ‖avg H (q p.1) p.2‖ ≤ C := by
    have h : IsCompact cell := isCompact_Icc
    obtain ⟨C,hC⟩ := (isCompact_univ.prod h).exists_bound_of_continuousOn hc.continuousOn
    refine ⟨C,fun ⟨t,x⟩ => ?_⟩
    obtain ⟨z,hz,k,rfl⟩ := Quotient.exists_cell x
    have he : avg H (q t) (z+lattice k) = avg H (q t) z :=
      integral_congr_ae (.of_forall fun y => congrArg (fun u => q t y • u) (hp y z k))
    exact he.symm ▸ hC (t,z) ⟨mem_univ _,hz⟩
  exact hb

include hs hp in
theorem avg_jet (q : C(Icc (0:ℝ) T, CellSource)) (n : ℕ) :
    ∃ B, BddJet n B (fun p : Domain T => avg H (q p.1) p.2) := by
  induction n generalizing E with
  | zero =>
    obtain ⟨C,hC⟩ := avg_bounded hs hp q
    exact ⟨C,avg_joint hs hp q,hC,by simp⟩
  | succ n ih =>
    obtain ⟨C,hC⟩ := avg_bounded hs hp q
    have hc := avg_joint hs hp q
    obtain ⟨D,hD⟩ := ih (smooth_left hs) (periodic_left hp)
    exact ⟨max C D, BoundJet.succ hc (fun p => (hC p).trans (le_max_left _ _))
      (fun t x => avg_deriv hs hp (q t) x) (EarlyBounds.jet_mono hD (le_max_right _ _))⟩

end Integration

section Stream
open ExteriorRescaling (CellSource)
open ExteriorRotation (convolution)
variable (hd : 0 < δ) (hd' : δ ≤ 1)

def mask (α : ℝ) (x y : Point) := chi hd hd' x * safe hd hd' α (x-y)

theorem mask_periodic (α : ℝ) (y : Point) : Periodic (fun z => mask hd hd' α z y) := by
  intro z k
  simp only [mask,chi_periodic hd hd' z k,← sub_add_eq_add_sub,safe_periodic hd hd' α (z-y) k]

theorem mask_smooth (ha : 0 < α) (h1 : α < 1) :
    ContDiff ℝ ∞ (Function.uncurry (mask hd hd' α)) :=
  ((chi_smooth hd hd').comp contDiff_fst).mul
    ((safe_smooth hd hd' ha h1).comp (contDiff_fst.sub contDiff_snd))

/-- The exact cut-off stream. The values of the raw stream inside the
rough source will never enter its derivatives. -/
def stream (α : ℝ) (θ : CellSource) (x : Point) :=
  chi hd hd' x * convolution α θ x

def Band (δ : ℝ) (θ : CellSource) : Prop :=
  ∀ᵐ y ∂volume.restrict cell, θ y ≠ 0 → |y.2| ≤ δ/8

theorem stream_eq (α : ℝ) {θ : CellSource} (hθ : Band δ θ) :
    stream hd hd' α θ = avg (mask hd hd' α) θ := by
  funext x
  rw [stream,ExteriorRotation.convolution,← integral_const_mul,avg]
  apply integral_congr_ae
  filter_upwards [hθ] with y hy
  by_cases he : θ y = 0
  · simp [he]
  rw [mask,cutoff_eq hd hd' α x y (hy he),smul_eq_mul]
  ring

def curl : (Point →L[ℝ] ℝ) →L[ℝ] Point :=
  (-(ContinuousLinearMap.apply ℝ ℝ (show Point from (0,1)))).prod
    (ContinuousLinearMap.apply ℝ ℝ (show Point from (1,0)))

def exterior (α : ℝ) (q : C(Icc (0:ℝ) T, CellSource)) (p : Domain T) :=
  Kernel.velocity (stream hd hd' α (q p.1)) p.2

theorem exterior_jet (ha : 0 < α) (h1 : α < 1)
    (q : C(Icc (0:ℝ) T, CellSource)) (hq : ∀ t, Band δ (q t)) (n : ℕ) :
    ∃ A, BddJet n A (exterior hd hd' α q) := by
  obtain ⟨B,hB⟩ := avg_jet (mask_smooth hd hd' ha h1) (mask_periodic hd hd' α) q (n+1)
  obtain ⟨A,_,hA⟩ := ((EarlyBounds.of_bounded (r := 1) hB.deriv).linear curl).bounded
  refine ⟨A,?_⟩
  have he : exterior hd hd' α q = fun p : Domain T =>
      curl (EarlyTensor.Dx (fun z : Domain T => avg (mask hd hd' α) (q z.1) z.2) p) := by
    funext p
    rw [exterior,stream_eq hd hd' α (hq p.1)]
    rfl
  rw [he]
  exact hA

theorem stream_periodic (α : ℝ) (θ : CellSource) :
    Periodic (stream hd hd' α θ) := by
  intro z k
  simp only [stream,ExteriorRotation.convolution,chi_periodic hd hd' z k,
    ← sub_add_eq_add_sub,potential_periodic α _ k]

theorem exterior_periodic (α : ℝ) (q : C(Icc (0:ℝ) T, CellSource)) (t : Icc (0:ℝ) T) :
    Periodic (fun z => exterior hd hd' α q (t,z)) := by
  intro z k
  simp only [exterior,Kernel.velocity,Quotient.periodic_fderiv (stream_periodic hd hd' α (q t)) z k]

/-- Recover the physical velocity at every point of the active bands.
Both estimates hold strictly inside the plateau of the vertical cutoff. -/
theorem exterior_eq (ha : 0 < α) (h1 : α < 1)
    (q : C(Icc (0:ℝ) T, CellSource)) (t : Icc (0:ℝ) T)
    (hq : Band δ (q t)) {B : ℝ} (hb : ∀ᵐ y ∂volume.restrict cell, ‖q t y‖ ≤ B)
    {z : Point} (hz : 17/20*δ ≤ |z.2| ∧ |z.2| ≤ 23/20*δ) :
    exterior hd hd' α q (t,z) = TorusKernel.velocity (kernel α) (q t) z := by
  have hl : 4/5*δ < |z.2| := by linarith [hz.1]
  have hu : |z.2| < 6/5*δ := by linarith [hz.2]
  have hm : z ∈ ExteriorRotation.away δ := ⟨by linarith,by linarith [pi_gt_three]⟩
  have hi : IntegrableOn (fun y => potential α (z-y) * q t y) cell := by
    refine (integrand_int (mask_smooth hd hd' ha h1) (mask_periodic hd hd' α) (q t) z).congr ?_
    filter_upwards [hq] with y hy
    by_cases he : q t y = 0
    · simp [he]
    rw [mask,cutoff_eq hd hd' α z y (hy he),chi_inner hd hd' hl.le hu.le,
      one_mul,smul_eq_mul,mul_comm]
  have he : stream hd hd' α (q t) =ᶠ[𝓝 z] ExteriorRotation.convolution α (q t) := by
    filter_upwards [continuous_snd.abs.continuousAt.eventually (lt_mem_nhds hl),
      continuous_snd.abs.continuousAt.eventually (gt_mem_nhds hu)] with w hw hw'
    rw [stream,chi_inner hd hd' (le_of_lt hw) (le_of_lt hw'),one_mul]
  have hr := (ExteriorRotation.convolution_derivative ha h1 hd' hm hb hq hi).congr_of_eventuallyEq he
  rw [exterior,Kernel.velocity,hr.fderiv]
  ext <;> simp [HeatCutoff.recover,HeatGradient.dot_apply]

/-- Periodicity transports the comparison through every vertical seam.
Away from the gradient support neither velocity enters the equation. -/
theorem acts_like (ha : 0 < α) (h1 : α < 1)
    (q : C(Icc (0:ℝ) T, CellSource)) (t : Icc (0:ℝ) T)
    (hq : Band δ (q t)) {B : ℝ} (hb : ∀ᵐ y ∂volume.restrict cell, ‖q t y‖ ≤ B)
    {f : Field} (hp : Periodic f)
    (hw : ∀ z ∈ cell, fderiv ℝ f z ≠ 0 → 17/20*δ ≤ |z.2| ∧ |z.2| ≤ 23/20*δ)
    (x : Point) :
    fderiv ℝ f x (exterior hd hd' α q (t,x)) =
      fderiv ℝ f x (TorusKernel.velocity (kernel α) (q t) x) := by
  obtain ⟨z,hz,k,rfl⟩ := Quotient.exists_cell x
  rw [Quotient.periodic_fderiv hp,
    show exterior hd hd' α q (t,z+lattice k) = exterior hd hd' α q (t,z) from
      exterior_periodic hd hd' α q t z k,
    HeatVelocity.velocity_periodic]
  by_cases hn : fderiv ℝ f z = 0
  · rw [hn]
    rfl
  rw [exterior_eq hd hd' ha h1 q t hq hb (hw z hz hn)]

include hd hd' in
/-- Step 5 with the genuine convolution equation on the whole torus.
The active derivative bands come from the level graph. -/
theorem smooth (ha : 0 < α) (h1 : α < 1) (hT : 0 ≤ T) {K B : ℝ}
    (q : C(Icc (0:ℝ) T, CellSource)) (hq : ∀ t, Band δ (q t))
    (hb : ∀ t, ∀ᵐ y ∂volume.restrict cell, ‖q t y‖ ≤ B)
    (hw : BddJet 1 K (fun p : Domain T => W p.1 p.2))
    (hp : ∀ t ∈ Icc 0 T, Periodic (W t))
    (hf : ContDiff ℝ ∞ (W 0))
    (hs : ∀ t ∈ Icc 0 T, ∀ z ∈ cell, fderiv ℝ (W t) z ≠ 0 →
      17/20*δ ≤ |z.2| ∧ |z.2| ≤ 23/20*δ)
    (he : ∀ t : Icc (0:ℝ) T, ∀ x, HasDerivWithinAt (fun r => W r x)
      (-(fderiv ℝ (W t) x (a • TorusKernel.velocity (kernel α) (W t) x +
        TorusKernel.velocity (kernel α) (q t) x))) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, SmoothPeriodic (W t) := by
  have hcut : ∀ t : Icc (0:ℝ) T, ∀ x, HasDerivWithinAt (fun r => W r x)
      (-(fderiv ℝ (W t) x (Kernel.convolve (plane α a) (W t) x +
        exterior hd hd' α q (t,x)))) (Icc 0 T) t := by
    intro t x
    have hc : Continuous (W t) := (hw.slice t).continuous
    rw [plane_velocity ha h1 a hc (hp t t.property),map_add,
      acts_like hd hd' ha h1 q t (hq t) (hb t) (hp t t.property) (hs t t.property) x,← map_add]
    exact he t x
  have h := FirstSmooth.smooth hT (plane_integrable ha h1 a)
    (exterior_jet hd hd' ha h1 q hq) hw (initial hf (hp 0 ⟨le_rfl,hT⟩) T) hcut
  exact fun t ht => ⟨h t ht, hp t ht⟩

end Stream

section Family

open StripSpace.Parameters

variable (v : Family b T) (x : b.space)

/-- Physical transport before regularity is recovered. Both velocities
are the true periodic convolutions, well defined for continuous W and a
bounded measurable first source. -/
def Transport (γ : ℝ) (W : Path) : Prop :=
  ∀ t : Icc (0:ℝ) T, ∀ z, HasDerivWithinAt (fun r => W r z)
    (-(fderiv ℝ (W t) z (b.amplitude x 0 • TorusKernel.velocity (kernel b.α) (W t) z +
      FirstPlateau.external v x γ t z))) (Icc 0 T) t

theorem family_smooth (ha : 0 < b.α) (h1 : b.α < 1) (hd : 0 < b.δ) (hd' : b.δ ≤ 1)
    (hg : γ ≤ 1/16) (hT : 0 ≤ T) {K B : ℝ}
    (hv : StripSource.Admissible (volume.restrict cell) (firstRegion γ b.δ) B
      (v.firstSource γ))
    (hw : BddJet 1 K (fun p : Domain T => W p.1 p.2))
    (hp : ∀ t ∈ Icc 0 T, Periodic (W t))
    (hf : ContDiff ℝ ∞ (W 0))
    (hs : ∀ t ∈ Icc 0 T, ∀ z ∈ cell, fderiv ℝ (W t) z ≠ 0 →
      17/20*b.δ ≤ |z.2| ∧ |z.2| ≤ 23/20*b.δ)
    (he : Transport v x γ W) :
    ∀ t ∈ Icc 0 T, SmoothPeriodic (W t) := by
  obtain ⟨Q,hQ⟩ := hv.continuous
  have hq (t : Icc (0:ℝ) T) : Band b.δ (Q x t) := by
    filter_upwards [hQ x t] with y hy hne
    have hm : y ∈ firstRegion γ b.δ := by
      by_contra hn
      exact hne (hy.trans (hv.outside (x,t) y hn))
    exact hm.2.trans (by linarith [mul_le_mul_of_nonneg_right hg hd.le])
  have hb (t : Icc (0:ℝ) T) : ∀ᵐ y ∂volume.restrict cell, ‖Q x t y‖ ≤ B := by
    filter_upwards [hQ x t] with y hy
    rw [hy,Real.norm_eq_abs]
    exact hv.bound _ _
  refine smooth (a := b.amplitude x 0) hd hd' ha h1 hT (Q x) hq hb hw hp hf hs ?_
  intro t z
  have hvel : TorusKernel.velocity (kernel b.α) (Q x t) z =
      FirstPlateau.external v x γ t z := by
    apply integral_congr_ae
    filter_upwards [hQ x t] with y hy
    rw [hy]
  rw [hvel]
  exact he t z

/-- Only after the smoothness step can the self-velocity be converted to
the Fourier synthesis appearing in FirstPlateau.FirstSolution. -/
theorem fourier_equation (ha : 0 < b.α) (h1 : b.α < 1)
    (hs : ∀ t ∈ Icc 0 T, SmoothPeriodic (W t)) (he : Transport v x γ W)
    (t : Icc (0:ℝ) T) (z : Point) :
    HasDerivWithinAt (fun r => W r z)
      (-(fderiv ℝ (W t) z (b.amplitude x 0 • Synthesis.velocity b.α (W t) z +
        FirstPlateau.external v x γ t z))) (Icc 0 T) t := by
  rw [← HeatVelocity.velocity_eq_synthesis ha h1 (hs t t.property)]
  exact he t z

/-- S₁(ii) stated for the physical convolution, before switching to
the Fourier representation. -/
def Vertical (γ : ℝ) (W : Path) : Prop :=
  ∃ g : ℝ → ℝ, IntervalIntegrable g volume 0 T ∧
    (∀ t ∈ Icc 0 T, ∀ z : Point, |z.2| ≤ b.δ / 2 →
      |(b.amplitude x 0 • TorusKernel.velocity (kernel b.α) (W t) z).2| ≤ g t) ∧
    (∫ t in (0:ℝ)..T, g t) ≤ γ * b.δ / 8

theorem shape_smooth (ha : 0 < b.α) (h1 : b.α < 1) (hd : 0 < b.δ) (hd' : b.δ ≤ 1)
    (hg : γ ≤ 1/16) (hT : 0 < T) {B : ℝ}
    (hv : StripSource.Admissible (volume.restrict cell) (firstRegion γ b.δ) B
      (v.firstSource γ))
    (hw : FirstTransport.Shape b.δ (Icc 0 T) W)
    (hf : ContDiff ℝ ∞ (W 0)) (he : Transport v x γ W) :
    ∀ t ∈ Icc 0 T, SmoothPeriodic (W t) := by
  obtain ⟨K,hK⟩ := FirstTransport.bddJet hT hw.reg hw.periodic
  exact family_smooth v x ha h1 hd hd' hg hT.le hv hK hw.periodic hf hw.active he

theorem solution (ha : 0 < b.α) (h1 : b.α < 1) (hd : 0 < b.δ) (hd' : b.δ ≤ 1)
    (hg : γ ≤ 1/16) (hT : 0 < T) {B : ℝ}
    (hv : StripSource.Admissible (volume.restrict cell) (firstRegion γ b.δ) B
      (v.firstSource γ))
    (hw : FirstTransport.Shape b.δ (Icc 0 T) W)
    (hf : ContDiff ℝ ∞ (W 0)) (he : Transport v x γ W) (hu : Vertical (T := T) x γ W) :
    FirstPlateau.FirstSolution v x γ W := by
  have hs := shape_smooth v x ha h1 hd hd' hg hT hv hw hf he
  refine ⟨hs,hw.reg.continuousOn,hw.one,fourier_equation v x ha h1 hs he,?_⟩
  obtain ⟨g,hg,hb,hi⟩ := hu
  refine ⟨g,hg,?_,hi⟩
  intro t ht z hz
  rw [← HeatVelocity.velocity_eq_synthesis ha h1 (hs t ht)]
  exact hb t ht z hz

open LevelVelocity (Gd Kd)
open GevreyBump (ρ)
open LevelGraph (bands)

/-- Feed the actual two torus convolutions into the periodic graph equation.
Only a velocity identity in the open transition bands is required. -/
theorem level_transport {B : Weighted.Front} {Ψ : Path} {l d : ℝ} {Z : LevelGraph.Point → ℝ}
    (ha : 0 < b.α) (h1 : b.α < 1) (hd : 0 < b.δ) (hd' : b.δ ≤ 1)
    (hT : 0 < T) (hl : 0 < l) (hd₀ : 0 < d)
    (A : LevelGraph.Admissible B.ε (Icc 0 T) (Weighted.p B) Z)
    (ho : ∀ t ∈ Icc 0 T, ∀ x, ∀ y ∈ bands B.ε, Z ((t,-x),-y) = -Z ((t,x),y))
    (hΨ : ∀ t ∈ Icc 0 T, ∀ X Y : ℝ, 3/4 < |Y| → |Y| < 5/4 → DifferentiableAt ℝ (Ψ t) (X,Y))
    (hlev : ∀ t ∈ Icc 0 T, ∀ x, ∀ y ∈ bands B.ε, HasDerivWithinAt (fun s => Z ((s,x),y))
      (l * deriv (LevelGraph.bracket (Gd ρ b.α d) (Weighted.p B)
        (fun _ => l) Z 1 0 (Ψ t) t y) x) (Icc 0 T) t)
    (hmatch : ∀ t : Icc (0:ℝ) T, ∀ z : Point, 3/4 < |z.2| → |z.2| < 5/4 →
      b.δ⁻¹ • (b.amplitude x 0 • TorusKernel.velocity (kernel b.α)
        (FirstTransport.first B l b.δ Z t) (b.δ • z) +
        FirstPlateau.external v x γ t (b.δ • z)) =
      Kd ρ b.α d (FirstTransport.plane B l Z t) z + MatrixContinuity.rotatedGradient (Ψ t) z) :
    Transport v x γ (FirstTransport.first B l b.δ Z) := by
  intro t z
  let V := fun y => b.amplitude x 0 • TorusKernel.velocity (kernel b.α)
    (FirstTransport.first B l b.δ Z t) y + FirstPlateau.external v x γ t y
  have hp : Periodic V := by
    intro y k
    simp only [V,FirstPlateau.external,HeatVelocity.velocity_periodic b.α _ y k]
  exact FirstTransport.level A (uniqueDiffOn_Icc hT) ho hd hd' ha h1 hd₀ hl isClosed_Icc
    hΨ hlev t.property V hp (hmatch t) z

end Family

end Gsqg.FirstSmoothInput

module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Gsqg.StripSource
public import Gsqg.MovingFrame
public import Gsqg.StripMap
public import Gsqg.Openness
public import Gsqg.LocalTheory
public import Mathlib.Topology.UniformSpace.UniformApproximation

@[expose] public section

/-!
# The true matrix and its retraction in `ou:map`

Use the first expression in `ou:Mo`, differentiating the actual periodic
velocity of the truncated partial sum. On a fixed strip, continuity of its
directional derivatives suffices by the Fourier commutation identity and the
operator bound. No smoothness of the singular kernel at zero is required.
-/

noncomputable section
open Set Filter Real Module
open scoped Topology ContDiff NNReal

namespace Gsqg.StripMatrix

open StripSpace StripSpace.Parameters StripSource MixedDeriv JetContinuity UniformDecay

section Initial

local instance : CompactSpace cell := isCompact_iff_compactSpace.mp isCompact_Icc

/-- Each word of coordinate derivatives is controlled by the corresponding
multilinear derivative in the chosen product norm. -/
theorem jet_le {f : Field} (hf : ContDiff ℝ ∞ f) (p : List (Fin 2)) (x : Point) :
    |jet p f x| ≤ ‖iteratedFDeriv ℝ p.length f x‖ := by
  induction p generalizing f with
  | nil => simp [norm_iteratedFDeriv_zero]
  | cons i p ih =>
    have he : ‖Basis.finTwoProd ℝ i‖ = 1 := by
      fin_cases i <;> simp [Prod.norm_def]
    have hd := norm_iteratedFDeriv_clm_apply_const (x := x) (c := Basis.finTwoProd ℝ i)
      ((hf.fderiv_right (m := ∞) (by simp)).contDiffAt)
      (by simp : (p.length : WithTop ℕ∞) ≤ ∞)
    rw [norm_iteratedFDeriv_fderiv, he, one_mul] at hd
    rw [jet_cons, ← jet_spatial hf]
    exact (ih ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)).trans hd

/-- Joint continuity of the initial jets discharges the Sobolev initial
convergence condition for every order of the smooth local theory. -/
theorem initial {X : Type*} [TopologicalSpace X] {F : X → Field}
    (hf : ∀ x, SmoothPeriodic (F x))
    (hc : ∀ k, Continuous fun p : X × Point => iteratedFDeriv ℝ k (F p.1) p.2)
    {x : X} {u : ℕ → X} (hu : Tendsto u atTop (𝓝 x)) :
    Initial (F ∘ u) (F x) := by
  have hs (i : ℕ) := SobolevEmbedding.smooth_sub (hf (u i)) (hf x)
  have ht (k : ℕ) (p : List (Fin 2)) :
      Tendsto (fun i => SobolevEmbedding.energy k (jet p (F (u i) - F x))) atTop (𝓝 0) := by
    induction k generalizing p with
    | zero =>
      let K : C(X × cell,Tensor p.length) :=
        ⟨fun y => iteratedFDeriv ℝ p.length (F y.1) y.2,
          (hc p.length).comp (continuous_fst.prodMk continuous_snd.subtypeVal)⟩
      have h := (K.curry.continuous.tendsto x).comp hu
      rw [ContinuousMap.tendsto_iff_tendstoUniformly, Metric.tendstoUniformly_iff] at h
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [h (√(ε/2)) (by positivity)] with i hi
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (SobolevEmbedding.energy_nonneg _ _)]
      have hB (z : Point) (hz : z ∈ cell) : |jet p (F (u i) - F x) z| ≤ √(ε/2) := by
        apply (jet_le (hs i).1 _ _).trans
        have hv := hi ⟨z,hz⟩
        rw [dist_comm, dist_eq_norm] at hv
        rw [iteratedFDeriv_sub_apply (((hf (u i)).1.of_le (by simp)).contDiffAt)
          (((hf x).1.of_le (by simp)).contDiffAt)]
        exact hv.le
      apply (JetEnergy.energy_zero_le (jet_smooth (hs i).1 p).continuous hB).trans_lt
      rw [Real.sq_sqrt (by positivity)]
      exact half_lt_self hε
    | succ k ih =>
      have h := ((ih p).add (ih (0::p))).add (ih (1::p))
      rw [add_zero,add_zero] at h
      exact h.congr' (Eventually.of_forall fun i =>
        (JetEnergy.energy_succ_jet (hs i) p k).symm)
  exact fun k => ht k []

end Initial

section Transport

open PicardEnergy
variable {a : Parameters} {T : ℝ} (v : Family a T)

set_option maxHeartbeats 600000 in
/-- At a moving parameter, position and physical time, the directional
derivative of a passive field converges. Both endpoints are included. -/
theorem passive_derivative {g : a.space → Field} {q : a.space → Path}
    (hα : 0 < a.α) (h1 : a.α < 1) (h : StripData.Conclusions a)
    (hg : ∀ x, SmoothPeriodic (g x))
    (hd : ∀ k, Continuous fun p : a.space × Point => iteratedFDeriv ℝ k (g p.1) p.2)
    (hk : ∀ x, Step a.α T (g x) (v.θ x) (q x) (v.u x)) (e : Point) :
    Continuous fun p : (a.space × Icc 0 T) × Point =>
      fderiv ℝ (q p.1.1 p.1.2) p.2 e := by
  let : TopologicalSpace.MetrizableSpace a.space := a.metrizable
  have hr (x) : Regular T (q x) := ⟨(hk x).positive,(hk x).smooth,(hk x).periodic⟩
  have hS (k : ℕ) :
      Continuous fun p : a.space × Point => iteratedFDeriv ℝ k (a.series univ p.1) p.2 := by
    obtain ⟨G,hG⟩ := h.continuous univ k
    exact ((G.continuous.comp continuous_fst).eval continuous_snd).congr fun p => hG p.1 p.2
  apply SeqContinuous.continuous
  intro p y hp
  let x := y.1.1
  let s : ℕ → a.space := fun i => (p i).1.1
  have hs : Tendsto s atTop (𝓝 x) := (continuous_fst.fst.tendsto y).comp hp
  have ha := initial (h.smooth univ) hS hs
  have hb := initial hg hd hs
  have ht := (Openness.continuous_dependence h1.le (HeatBound.operatorConstant_nonneg h1)
    (HeatBound.difference hα h1) (LocalTheory.local_theory hα h1)
    (v.solves x) (hk x) (fun i => v.solves (s i)) (fun i => hk (s i)) ha hb).2.2.2
  have ht' := ht.spatial (fun i => hr (s i)) (fun _ h' => (hr x).slice h') e
  have hd' : PicardLimit.Spatial T (fun i => spatial e (q (s i))) (spatial e (q x)) :=
    ⟨fun _ h' => ((hr x).spatial_reg e).slice h', ht'⟩
  let P : (a.space × Icc 0 T) × Point → ℝ × Point := fun z => (z.1.2,z.2)
  have hP : Continuous P := continuous_fst.snd.subtypeVal.prodMk continuous_snd
  have hm : Tendsto (P ∘ p) atTop (𝓝[Icc 0 T ×ˢ (univ : Set Point)] (P y)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(hP.tendsto y).comp hp, Eventually.of_forall fun i =>
      ⟨(p i).1.2.property, trivial⟩⟩
  exact hd'.uniform.tendsto_comp (((hr x).spatial_reg e).smooth.continuousOn (P y)
    ⟨y.1.2.property,trivial⟩) hm

theorem strip_smooth (j : ℕ) (p : a.space × Icc 0 T) : SmoothPeriodic (v.strip j p) := by
  obtain ⟨q,hq,_,_,he⟩ := v.passive p.1 ((a.stripBounds p.1.property).regular j)
  have hs := hq.slice p.2.property
  rw [he p.2] at hs
  exact hs

theorem strip_derivative (hα : 0 < a.α) (h1 : a.α < 1) (h : StripData.Conclusions a)
    (j : ℕ) (e : Point) :
    Continuous fun p : (a.space × Icc 0 T) × Point =>
      fderiv ℝ (v.strip j p.1) p.2 e := by
  let g (x : a.space) := profile x j
  have hg (x : a.space) : SmoothPeriodic (g x) := (a.stripBounds x.property).regular j
  choose q hq hq₀ hq' he using fun x => v.passive x (hg x)
  have hk (x) : Step a.α T (g x) (v.θ x) (q x) (v.u x) :=
    ⟨(hq x).positive,hq₀ x,fun _ ht => (Lifetime.slice (v.solves x) ht).1.continuous,
      (hq x).smooth,(v.solves x).velocitySmooth,(hq x).periodic,(v.solves x).velocityPeriodic,
      (v.solves x).law,hq' x⟩
  have hd (k : ℕ) : Continuous fun p : a.space × Point => iteratedFDeriv ℝ k (g p.1) p.2 := by
    simp only [g,a.component_derivatives]
    exact ((continuous_apply k).comp ((a.continuous_component j).comp continuous_fst)).eval
      continuous_snd
  apply (passive_derivative v hα h1 h hg hd hk e).congr
  intro p
  rw [he p.1.1 p.1.2]
  rfl


theorem centered_smooth (j : ℕ) (p : a.space × Icc 0 T) : SmoothPeriodic (v.centeredSum j p) := by
  constructor
  · exact ContDiff.sum fun i _ => contDiff_const.mul ((strip_smooth v i p).1.sub contDiff_const)
  · intro x k
    unfold Family.centeredSum
    exact Finset.sum_congr rfl fun i _ => by rw [(strip_smooth v i p).2 x k]

theorem centered_derivative (hα : 0 < a.α) (h1 : a.α < 1) (h : StripData.Conclusions a)
    (j : ℕ) (e : Point) :
    Continuous fun p : (a.space × Icc 0 T) × Point =>
      fderiv ℝ (v.centeredSum j p.1) p.2 e := by
  have hc : Continuous fun p : (a.space × Icc 0 T) × Point =>
      ∑ i ∈ Finset.range (j+1), a.amplitude p.1.1 i * fderiv ℝ (v.strip i p.1) p.2 e :=
    continuous_finsetSum _ fun i _ => ((a.continuous_amplitude i).comp continuous_fst.fst).mul
      (strip_derivative v hα h1 h i e)
  apply hc.congr
  intro p
  let f := fun i => fun z => a.amplitude p.1.1 i * (v.strip i p.1 z - 1)
  have hd (i : ℕ) (_ : i ∈ Finset.range (j+1)) : DifferentiableAt ℝ (f i) p.2 :=
    differentiableAt_const _ |>.mul
      (((strip_smooth v i p.1).1.differentiable (by simp) p.2).sub_const _)
  unfold Family.centeredSum
  rw [fderiv_fun_sum hd]
  refine Eq.trans ?_ (map_sum (ContinuousLinearMap.apply ℝ ℝ e)
    (fun i => fderiv ℝ (f i) p.2) (Finset.range (j+1))).symm
  apply Finset.sum_congr rfl
  intro i _
  unfold f
  rw [fderiv_const_mul (((strip_smooth v i p.1).1.differentiable (by simp) p.2).sub_const _),
    fderiv_sub_const]
  rfl

end Transport

section Cutoff

/-- Using the squared Euclidean radius makes the center smooth, even
though the norm used for estimates on Point is the maximum norm. -/
def cutoffProfile : ContDiffBump (0 : ℝ) := ⟨1/4,1, by norm_num, by norm_num⟩

def core (z : Point) := cutoffProfile (Transport.square z)

def coreScaled (r : ℝ) (z : Point) := core (r⁻¹ • z)

def mask (r : ℝ) (z : Point) := 1 - StripMap.periodize (coreScaled r) z

theorem core_smooth : ContDiff ℝ ∞ core :=
  cutoffProfile.contDiff.comp ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))

theorem scaled_smooth (r : ℝ) : ContDiff ℝ ∞ (coreScaled r) :=
  core_smooth.comp (contDiff_id.const_smul r⁻¹)

theorem square_scaled (r : ℝ) (z : Point) :
    Transport.square (r⁻¹ • z) = Transport.square z / r^2 := by
  simp only [Transport.square,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,div_eq_mul_inv,← inv_pow]
  ring

variable {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)

include hr in
theorem core_support (z : Point) (hz : coreScaled r z ≠ 0) : ‖z‖ ≤ r := by
  have h : Transport.square (r⁻¹ • z) < 1 := by
    by_contra! h
    apply hz
    apply cutoffProfile.zero_of_le_dist
    rw [dist_zero_right, Real.norm_eq_abs]
    exact h.trans (le_abs_self _)
  rw [square_scaled, div_lt_iff₀ (pow_pos hr 2), one_mul] at h
  nlinarith [(Transport.square_bounds z).1,norm_nonneg z]

include hr hr'

theorem mask_smooth : SmoothPeriodic (mask r) := by
  have hp := hr'.trans_lt (show (1:ℝ) < π by linarith [Real.pi_gt_three])
  exact ⟨contDiff_const.sub (StripMap.periodize_smooth hp (core_support hr) (scaled_smooth r)),
    fun z k => congrArg (1 - ·) (StripMap.periodize_periodic hp (core_support hr) z k)⟩

theorem mask_cell {z : Point} (hz : z ∈ cell) : mask r z = 1 - coreScaled r z := by
  have hp := hr'.trans_lt (show (1:ℝ) < π by linarith [Real.pi_gt_three])
  rw [mask, StripMap.periodize_cell hp (core_support hr) hz]

omit hr hr' in
theorem mask_range (z : Point) : mask r z ∈ Icc (0 : ℝ) 1 := by
  exact ⟨sub_nonneg.mpr cutoffProfile.le_one, sub_le_self _ cutoffProfile.nonneg⟩

theorem mask_zero {z : Point} (hz : z ∈ cell) (hs : Transport.square z ≤ (r/2)^2) :
    mask r z = 0 := by
  have h : Transport.square (r⁻¹ • z) ≤ 1/4 := by
    rw [square_scaled, div_le_iff₀ (pow_pos hr 2)]
    linarith
  have hn : 0 ≤ Transport.square (r⁻¹ • z) := (sq_nonneg _).trans (Transport.square_bounds _).1
  have he : coreScaled r z = 1 := by
    apply cutoffProfile.one_of_mem_closedBall
    rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hn]
    exact h
  rw [mask_cell hr hr' hz,he,sub_self]

theorem mask_one {z : Point} (hz : z ∈ cell) (hs : r^2 ≤ Transport.square z) :
    mask r z = 1 := by
  have he : coreScaled r z = 0 := by
    apply cutoffProfile.zero_of_le_dist
    rw [dist_zero_right,Real.norm_eq_abs]
    apply le_trans _ (le_abs_self _)
    change 1 ≤ Transport.square (r⁻¹ • z)
    rw [square_scaled, le_div_iff₀ (pow_pos hr 2),one_mul]
    exact hs
  rw [mask_cell hr hr' hz,he,sub_zero]

theorem mask_derivative {z : Point} (hz : z ∈ cell) (e : Point) :
    fderiv ℝ (mask r) z e = -fderiv ℝ core (r⁻¹ • z) (r⁻¹ • e) := by
  have hp := hr'.trans_lt (show (1:ℝ) < π by linarith [Real.pi_gt_three])
  have h₀ : lattice 0 = 0 := by simp [lattice]
  have h := StripMap.periodize_local hp (core_support hr)
    (show z - lattice 0 ∈ cell by rw [h₀,sub_zero];exact hz)
  simp only [h₀,sub_zero] at h
  have hd := ((core_smooth.differentiable (by simp) (r⁻¹ • z)).hasFDerivAt).comp z
    ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul r⁻¹)
  unfold mask
  rw [fderiv_const_sub,h.fderiv_eq]
  exact congrArg Neg.neg (congrArg (fun A : Point →L[ℝ] ℝ => A e) hd.fderiv)

end Cutoff


section Continuity

variable {X : Type*} [TopologicalSpace X] {r : X → ℝ} (hc : Continuous r)
    (hr : ∀ p, 0 < r p) (hr' : ∀ p, r p ≤ 1)

include hc hr hr' in
theorem mask_continuous : Continuous fun p : X × cell => mask (r p.1) p.2 := by
  have hd := hc.inv₀ fun p => (hr p).ne'
  have h : Continuous fun p : X × cell => 1 - core ((r p.1)⁻¹ • p.2.val) :=
    continuous_const.sub (core_smooth.continuous.comp
      ((hd.comp continuous_fst).smul continuous_snd.subtypeVal))
  exact h.congr fun p => (mask_cell (hr p.1) (hr' p.1) p.2.property).symm

include hc hr hr' in
theorem mask_derivative_continuous (e : Point) :
    Continuous fun p : X × cell => fderiv ℝ (mask (r p.1)) p.2 e := by
  have hd := hc.inv₀ fun p => (hr p).ne'
  have h : Continuous fun p : X × cell =>
      -fderiv ℝ core ((r p.1)⁻¹ • p.2.val) ((r p.1)⁻¹ • e) :=
    (((core_smooth.continuous_fderiv (by simp)).comp
      ((hd.comp continuous_fst).smul continuous_snd.subtypeVal)).clm_apply
        ((hd.comp continuous_fst).smul continuous_const)).neg
  exact h.congr fun p => (mask_derivative (hr p.1) (hr' p.1) p.2.property e).symm

open Synthesis

theorem velocity_at_origin {α : ℝ} (hα : 0 < α) (h1 : α < 1) {f : X → Field}
    (hf : ∀ x, SmoothPeriodic (f x)) (hd : Continuous fun p : X × cell => f p.1 p.2) :
    Continuous fun p => velocity α (f p) 0 := by
  let : CompactSpace cell := isCompact_iff_compactSpace.mp isCompact_Icc
  let F : C(X × cell, ℝ) := ⟨_,hd⟩
  have h2 : α ≤ 2 := by linarith
  rw [continuous_iff_continuousAt]
  intro p
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hlim := ((F.curry.continuous.tendsto p).dist (tendsto_const_nhds (x := F.curry p)))
    |>.const_mul (HeatBound.operatorConstant α)
  rw [dist_self,mul_zero] at hlim
  refine squeeze_zero (fun _ => dist_nonneg) (fun y => ?_) hlim
  rw [dist_eq_norm]
  refine HeatBound.difference hα h1 (hf y) (hf p)
    (velocity_smooth h2 (hf y)).continuous (velocity_smooth h2 (hf p)).continuous
    (velocity_periodic _ _) (velocity_periodic _ _) (velocity_law h2 (hf y))
    (velocity_law h2 (hf p)) _ ?_ 0 ?_
  · intro z hz
    rw [← Real.dist_eq]
    exact ContinuousMap.dist_apply_le_dist (f := F.curry y) (g := F.curry p) ⟨z,hz⟩
  · exact ⟨⟨neg_nonpos.mpr pi_pos.le,neg_nonpos.mpr pi_pos.le⟩,pi_pos.le,pi_pos.le⟩

theorem matrix_at_origin {α : ℝ} (hα : 0 < α) (h1 : α < 1) {f : X → Field}
    (hf : ∀ x, SmoothPeriodic (f x)) (e : Point)
    (hd : Continuous fun p : X × cell => fderiv ℝ (f p.1) p.2 e) :
    Continuous fun p => fderiv ℝ (velocity α (f p)) 0 e := by
  have h := velocity_at_origin hα h1
    (f := fun p z => fderiv ℝ (f p) z e) (fun p => Decay.smooth_periodic_deriv (hf p) e) hd
  exact h.congr fun p => (congrFun (Shear.velocity_differentiation (hf p) (by linarith) e) 0).symm

end Continuity

section Matrix

open Projection Synthesis

variable {a : Parameters} {T : ℝ} (v : Family a T)

/-- The cutoff radius of the assigned matrix may depend both on the
initial datum and on physical time. -/
structure Radius (a : Parameters) (T : ℝ) where
  val : a.space × Icc 0 T → ℝ
  continuous : Continuous val
  pos : ∀ p, 0 < val p
  upper : ∀ p, val p ≤ 1

variable (j : ℕ) (r : Radius a T)

def truncatedSum (p : a.space × Icc 0 T) : Field :=
  v.centeredSum j p * mask (r.val p)

theorem truncated_smooth (p : a.space × Icc 0 T) : SmoothPeriodic (truncatedSum v j r p) := by
  have hP := centered_smooth v j p
  have hm := mask_smooth (r.pos p) (r.upper p)
  refine ⟨hP.1.mul hm.1, ?_⟩
  intro z k
  simp only [truncatedSum,Pi.mul_apply,hP.2 z k,hm.2 z k]

theorem truncated_gradient (hα : 0 < a.α) (h1 : a.α < 1) (h : StripData.Conclusions a)
    (e : Point) : Continuous fun p : (a.space × Icc 0 T) × cell =>
      fderiv ℝ (truncatedSum v j r p.1) p.2 e := by
  let P : (a.space × Icc 0 T) × cell → (a.space × Icc 0 T) × Point :=
    fun p => (p.1,p.2)
  have hp : Continuous P := continuous_fst.prodMk continuous_snd.subtypeVal
  have hP := (v.continuous_centeredSum hα h1 h j).comp hp
  have hD := (centered_derivative v hα h1 h j e).comp hp
  have hm := mask_continuous r.continuous r.pos r.upper
  have hdm := mask_derivative_continuous r.continuous r.pos r.upper e
  apply ((hP.mul hdm).add (hm.mul hD)).congr
  intro p
  unfold truncatedSum
  rw [fderiv_mul ((centered_smooth v j p.1).1.differentiable (by simp) _)
    ((mask_smooth (r.pos p.1) (r.upper p.1)).1.differentiable (by simp) _)]
  rfl

/-- The derivative defining Mⱼᵒ. The columns are the coordinate
directions in the physical variables. -/
def matrix (p : a.space × Icc 0 T) : Point →L[ℝ] Point :=
  fderiv ℝ (velocity a.α (truncatedSum v j r p)) 0

def entry (A : Point →L[ℝ] Point) (i k : Fin 2) : ℝ :=
  if i = 0 then (A (Basis.finTwoProd ℝ k)).1 else (A (Basis.finTwoProd ℝ k)).2

theorem entry_continuous (hα : 0 < a.α) (h1 : a.α < 1) (h : StripData.Conclusions a)
    (i k : Fin 2) : Continuous fun p => entry (matrix v j r p) i k := by
  have hc := matrix_at_origin hα h1 (truncated_smooth v j r) _
    (truncated_gradient v j r hα h1 h (Basis.finTwoProd ℝ k))
  unfold entry
  split
  · exact hc.fst
  · exact hc.snd

theorem entry_trace (h1 : a.α < 1) (p : a.space × Icc 0 T) :
    entry (matrix v j r p) 1 1 = -entry (matrix v j r p) 0 0 := by
  let f := truncatedSum v j r p
  have hf : SmoothPeriodic f := truncated_smooth v j r p
  have h2 : a.α ≤ 2 := by linarith
  have hv := velocity_smooth h2 hf
  have he := congrFun (FourierDeriv.divergence_free (hv.of_le (by simp))
    (velocity_periodic _ _) (velocity_law h2 hf)) 0
  have hd := (hv.differentiable (by simp) 0).hasFDerivAt
  change fderiv ℝ (fun z => (velocity a.α f z).1) 0 (1,0) +
    fderiv ℝ (fun z => (velocity a.α f z).2) 0 (0,1) = 0 at he
  rw [hd.fst.fderiv,hd.snd.fderiv] at he
  simp only [entry, ite_eq_right (one_ne_zero : (1:Fin 2) ≠ 0),
    Basis.finTwoProd_zero,Basis.finTwoProd_one]
  exact eq_neg_of_add_eq_zero_right he

variable (hα : 0 < a.α) (h1 : a.α < 1) (h : StripData.Conclusions a)

def raw (x : a.space) : Paths (Icc 0 T) := fun i k =>
  (⟨_,entry_continuous v j r hα h1 h i k⟩ : C(a.space × Icc 0 T,ℝ)).curry x

theorem raw_continuous : Continuous (raw v j r hα h1 h) :=
  continuous_pi fun i => continuous_pi fun k =>
    (⟨_,entry_continuous v j r hα h1 h i k⟩ : C(a.space × Icc 0 T,ℝ)).curry.continuous

theorem raw_trace (x : a.space) : traceFree (raw v j r hα h1 h x) :=
  ContinuousMap.ext fun t => entry_trace v j r h1 (x,t)

/-- For any z in the central cell on the plateau of the first j+1 strips,
the matrix cutoff has no effect on Pⱼ. -/
theorem truncated_eq (p : a.space × Icc 0 T)
    (hp : ∀ z ∈ cell, Transport.square z < (r.val p)^2 →
      ∀ i ≤ j, v.strip i p z = 1) :
    truncatedSum v j r p = v.centeredSum j p := by
  funext z
  obtain ⟨y,hy,k,rfl⟩ := Quotient.exists_cell z
  rw [(truncated_smooth v j r p).2 y k,(centered_smooth v j p).2 y k]
  rw [truncatedSum,Pi.mul_apply]
  by_cases hsq : (r.val p)^2 ≤ Transport.square y
  · rw [mask_one (r.pos p) (r.upper p) hy hsq,mul_one]
  · have he : v.centeredSum j p y = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [hp y hy (lt_of_not_ge hsq) i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),
        sub_self,mul_zero]
    rw [he,zero_mul]

end Matrix

section Assignment

open Projection Synthesis

/-- Reconstruct the linear operator on the plane from its four entries. -/
def assemble (m : Fin 2 → Fin 2 → ℝ) : Point →L[ℝ] Point :=
  m 0 0 • (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (1,0) +
  m 0 1 • (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (1,0) +
  m 1 0 • (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (0,1) +
  m 1 1 • (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (0,1)

theorem assemble_apply (m : Fin 2 → Fin 2 → ℝ) (z : Point) :
    assemble m z = (m 0 0 * z.1 + m 0 1 * z.2, m 1 0 * z.1 + m 1 1 * z.2) := by
  ext <;> simp [assemble]

theorem assemble_entry (A : Point →L[ℝ] Point) : assemble (entry A) = A := by
  apply ContinuousLinearMap.ext
  intro z
  have he : A z = z.1 • A (1,0) + z.2 • A (0,1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  rw [he,assemble_apply]
  ext <;> simp [entry,Basis.finTwoProd_zero,Basis.finTwoProd_one,mul_comm]

theorem continuous_assemble : Continuous assemble := by
  unfold assemble
  fun_prop

variable {a : Parameters} {T : ℝ} (v : Family a T) (j : ℕ) (r : Radius a T)
  (hα : 0 < a.α) (h1 : a.α < 1) (h : StripData.Conclusions a)
  (t₀ : Icc 0 T) (ρ L : ℝ≥0) (M : C(a.space,Paths (Icc 0 T)))

/-- The assigned matrix in `ou:Mjdef`, with the predicted matrix
supplied by the preceding frame and the new strip output. -/
def assigned (x : a.space) : Paths (Icc 0 T) :=
  M x + matrixRetract t₀ ρ L (raw v j r hα h1 h x - M x)

theorem assigned_continuous : Continuous (assigned v j r hα h1 h t₀ ρ L M) :=
  M.continuous.add ((matrixRetract_continuous t₀ ρ L).comp
    ((raw_continuous v j r hα h1 h).sub M.continuous))

theorem assigned_trace (x : a.space) (hm : traceFree (M x)) :
    traceFree (assigned v j r hα h1 h t₀ ρ L M x) := by
  have he := matrixRetract_trace t₀ ρ L (raw v j r hα h1 h x - M x)
  unfold traceFree at *
  simp only [assigned,Pi.add_apply,hm,he,neg_add]

theorem assigned_error (x : a.space) (i k : Fin 2) :
    let R := assigned v j r hα h1 h t₀ ρ L M x - M x
    (∀ t, |R i k t| ≤ ρ) ∧ LipschitzOnWith L (R i k) (Ici t₀) := by
  simp only [assigned,add_sub_cancel_left]
  exact matrixRetract_bounds t₀ ρ L _ i k

def operator (N : Paths (Icc 0 T)) (t : Icc 0 T) : Point →L[ℝ] Point :=
  assemble fun i k => N i k t

theorem continuous_operator :
    Continuous (fun p : Paths (Icc 0 T) × Icc 0 T => operator p.1 p.2) := by
  apply continuous_assemble.comp
  refine continuous_pi fun i => continuous_pi fun k => ?_
  have hc : Continuous (fun p : Paths (Icc 0 T) × Icc 0 T => p.1 i k) := by fun_prop
  exact hc.eval continuous_snd

theorem operator_trace {N : Paths (Icc 0 T)} (hn : traceFree N) (t : Icc 0 T) :
    (operator N t (1,0)).1 + (operator N t (0,1)).2 = 0 := by
  simp [operator,assemble_apply,show N 1 1 = -N 0 0 from hn]

theorem operator_raw (x : a.space) (t : Icc 0 T) :
    operator (raw v j r hα h1 h x) t = matrix v j r (x,t) :=
  assemble_entry _

/-- Once the amplitude and both Lipschitz tests hold and the transported
strips have their plateau, the assigned linear operator is the actual
velocity derivative of Pⱼ without any cutoff. -/
theorem assigned_physical (x : a.space) (hm : traceFree (M x))
    (he : ∀ i k t, |raw v j r hα h1 h x i k t - M x i k t| ≤ ρ)
    (K₀ Kh : ℝ≥0) (hK : K₀ + Kh ≤ L)
    (hL₀ : ∀ i k, LipschitzOnWith K₀ (raw v j r hα h1 h x i k) (Ici t₀))
    (hLh : ∀ i k, LipschitzOnWith Kh (M x i k) (Ici t₀)) (t : Icc 0 T)
    (hp : ∀ z ∈ cell, Transport.square z < (r.val (x,t))^2 →
      ∀ i ≤ j, v.strip i (x,t) z = 1) :
    operator (assigned v j r hα h1 h t₀ ρ L M x) t =
      fderiv ℝ (velocity a.α (v.centeredSum j (x,t))) 0 := by
  rw [assigned,correction_inactive t₀ ρ L _ _ (raw_trace v j r hα h1 h x) hm he
    K₀ Kh hK hL₀ hLh,operator_raw,matrix,truncated_eq v j r (x,t) hp]

end Assignment


section Prediction

open Projection MovingFrame

variable {a : Parameters} {T : ℝ}

/-- Matrix-valued continuous functions and paths of their individual entries
give the same operator on each slice. -/
def encode (A : C(a.space × Icc 0 T, Mat)) : C(a.space,Paths (Icc 0 T)) := by
  have hc (i k : Fin 2) : Continuous fun p => entry (A p) i k := by
    unfold entry
    split
    · exact (A.continuous.clm_apply continuous_const).fst
    · exact (A.continuous.clm_apply continuous_const).snd
  let G (i k : Fin 2) : C(a.space × Icc 0 T,ℝ) := ⟨_,hc i k⟩
  exact ⟨fun x i k => (G i k).curry x,continuous_pi fun i => continuous_pi fun k =>
    (G i k).curry.continuous⟩

theorem encode_operator (A : C(a.space × Icc 0 T, Mat)) (x : a.space) (t : Icc 0 T) :
    operator (encode A x) t = A (x,t) := assemble_entry _

theorem encode_trace (A : C(a.space × Icc 0 T, Mat)) (hA : ∀ p, traceless (A p))
    (x : a.space) : traceFree (encode A x) := by
  apply ContinuousMap.ext
  intro t
  change entry (A (x,t)) 1 1 = -entry (A (x,t)) 0 0
  simp only [entry,ite_eq_right (one_ne_zero : (1:Fin 2) ≠ 0),
    Basis.finTwoProd_zero,Basis.finTwoProd_one]
  exact eq_neg_of_add_eq_zero_right (hA (x,t))

/-- The uncorrected prediction in `ou:Mjdef`. -/
def prediction (P A : C(a.space × Icc 0 T, Mat))
    (e : C(a.space × Icc 0 T, Point)) (ν : C(a.space × Icc 0 T, ℝ)) :
    C(a.space × Icc 0 T, Mat) where
  toFun p := P p + ν p • (rotation (e p)).comp ((A p).comp (transpose (e p)))
  continuous_toFun := P.continuous.add (ν.continuous.smul
    ((rotation.continuous.comp e.continuous).clm_comp
      (A.continuous.clm_comp (transpose.continuous.comp e.continuous))))

private theorem decompose (A : Mat) (z : Point) :
    A z = z.1 • A (1,0) + z.2 • A (0,1) := by
  rw [← map_smul,← map_smul,← map_add]
  congr 1
  ext <;> simp

theorem rotation_trace (A : Mat) (e : Point) :
    let B := (rotation e).comp (A.comp (transpose e))
    (B (1,0)).1 + (B (0,1)).2 = dot e e * ((A (1,0)).1 + (A (0,1)).2) := by
  dsimp only [ContinuousLinearMap.comp_apply]
  rw [rotation_apply,rotation_apply,decompose A (transpose e (1,0)),
    decompose A (transpose e (0,1)),transpose_apply,transpose_apply]
  simp only [dot,J_apply,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem prediction_trace (P A : C(a.space × Icc 0 T, Mat))
    (e : C(a.space × Icc 0 T, Point)) (ν : C(a.space × Icc 0 T, ℝ))
    (hP : ∀ p, traceless (P p)) (hA : ∀ p, traceless (A p)) (p : a.space × Icc 0 T) :
    traceless (prediction P A e ν p) := by
  have h := rotation_trace (A p) (e p)
  unfold traceless at *
  rw [hA p,mul_zero] at h
  let B := (rotation (e p)).comp ((A p).comp (transpose (e p)))
  change (B (1,0)).1 + (B (0,1)).2 = 0 at h
  change ((P p (1,0)).1 + ν p * (B (1,0)).1) +
    ((P p (0,1)).2 + ν p * (B (0,1)).2) = 0
  linarith only [hP p,congrArg (fun t => ν p * t) h]

end Prediction

end Gsqg.StripMatrix

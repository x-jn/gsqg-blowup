module

public import Gsqg.EarlyLate
public import Gsqg.Plane.RealStrip.EarlyUniform
public import Gsqg.Plane.RealStrip.ComparisonGeneral

@[expose] public section

/-!
# The late interval of the real transport solution

Both signs of the vertical label use the original inverse estimates.
Only the range, plateau and gradient fields of the late profile enter
the estimates of the time derivative.
-/

noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal
namespace Gsqg.Plane.RealStrip.EarlyLate
set_option maxRecDepth 8192

open LevelVelocity (slice)
open MovingFrame (Frame Mat)
open TimeChange (longitudinal transverse)
open EarlyHigher (Time)
open EarlyKernel (Domain)
open Gsqg.Plane.RealStrip.ComparisonGeneral (Scalar)
open Gsqg.Plane.RealStrip.ComparisonResidual (Profile)
open Gsqg.EarlyStability (Stitched)
open Gsqg.EarlyLate (joined Converges moved cost time_at)
open Gsqg.EarlyData (kernel initial matrix)
open Gsqg.Plane.RealStrip.EarlyUniform (Dependence)
open Gsqg.Plane.RealStrip.EarlyData (state)

variable {I : Set ℝ} {t e a : ℝ}

section Time
variable {T τ K Q R M d : ℝ} {A : ℝ → Mat} {F : Frame T A}
    {g : Point → Point} {ν : ℝ → ℝ} {U : Path} {V : Velocity}

theorem central_active (h : Profile I Q U) (ht : t ∈ I)
    (z : Point) (hz : fderiv ℝ (U t) z ≠ 0) : Gsqg.EarlyGraph.cutoff z = 1 := by
  apply Gsqg.EarlyGraph.cutoff_one z
  by_contra hn
  rcases not_and_or.mp (show ¬ ((7/10:ℝ) ≤ |z.2| ∧ |z.2| ≤ 13/10) from hn) with hL|hH
  · have hlt : |z.2| < 85/100 := by linarith
    have hh : U t =ᶠ[𝓝 z] fun _ => 1 := by
      filter_upwards [continuous_snd.abs.continuousAt.eventually (gt_mem_nhds hlt)] with y hy
      exact h.plateau _ ht y (le_of_lt hy)
    apply hz
    rw [hh.fderiv_eq]; simp
  · have hgt : 115/100 < |z.2| := by linarith
    have hh : U t =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [continuous_snd.abs.continuousAt.eventually (lt_mem_nhds hgt)] with y hy
      exact h.support _ ht y (le_of_lt hy)
    apply hz
    rw [hh.fderiv_eq]; simp

theorem convolve (hg : Gsqg.EarlyStability.KernelBound d M g)
    (h : Profile I Q U) (ht : t ∈ I) (z : Point) :
    ‖Kernel.convolve g (U t) z‖ ≤ M := by
  apply le_trans _ hg.mass
  apply norm_integral_le_of_norm_le hg.integrable.norm
  filter_upwards with y
  rw [norm_smul,Real.norm_of_nonneg (h.range _ ht _).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (h.range _ ht _).2

set_option maxHeartbeats 500000 in
theorem motion_norm (hg : Gsqg.EarlyStability.KernelBound d M g)
    (hw : Profile I Q U) (ht : t ∈ I) (z : Point) (hz : ‖z‖ ≤ R)
    (hν : |ν t| ≤ K) (hχ : |longitudinal F t| ≤ K) (hr : |transverse F t| ≤ K)
    (he : ‖V t z‖ ≤ K) :
    ‖Gsqg.ComparisonResidual.motion F g ν V U t z‖ ≤ K*M + K + 3*K*R := by
  have hK := (abs_nonneg _).trans hν
  have hd : ‖F.drift t z‖ ≤ 3*K*R :=
    Gsqg.EarlyFinal.drift_bound (χ := longitudinal F) (r := transverse F) hχ hr hz
  unfold Gsqg.ComparisonResidual.motion
  refine (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ?_ he))
    hd)
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul hν (convolve hg hw ht z) (norm_nonneg _) hK

set_option maxHeartbeats 500000 in
theorem time_derivative (hg : Gsqg.EarlyStability.KernelBound d M g)
    (hQ : 0 ≤ Q) (hK : 0 ≤ K)
    (h : Gsqg.ComparisonResidual.Solves I F g ν V U) (hw : Profile I Q U)
    (ht : t ∈ I) (z : Point) (hz : ‖z‖ ≤ R)
    (hν : |ν t| ≤ K) (hχ : |longitudinal F t| ≤ K) (hr : |transverse F t| ≤ K)
    (he : ‖Gsqg.EarlyGraph.cutoff z • V t z‖ ≤ K) :
    ∃ v, HasDerivWithinAt (fun r => U r z) v I t ∧ ‖v‖ ≤ cost Q K M R := by
  refine ⟨_,time_at h ht z,?_⟩
  rw [norm_neg]
  have hM := hg.nonneg
  have hR := (norm_nonneg _).trans hz
  by_cases hf : fderiv ℝ (U t) z = 0
  · rw [hf]; change ‖(0:ℝ)‖ ≤ _; rw [norm_zero]
    unfold cost; positivity
  rw [central_active hw ht z hf,one_smul] at he
  have h₁ := (Gsqg.StripMollify.derivative_le_twice_gradient (U t) z).trans
    (mul_le_mul_of_nonneg_left (hw.gradient t ht z) zero_le_two)
  unfold cost
  exact ((fderiv ℝ (U t) z).le_opNorm _).trans
    (mul_le_mul h₁ (motion_norm hg hw ht z hz hν hχ hr he) (norm_nonneg _) (by positivity))

end Time


section Sequence

variable {X₀ : Type*}
    {T M H α D C d R γ c₁ L f Q Q₀ B C₀ l c : ℝ}
    {F₀ : Weighted.Front}
    {A : X₀ → ℝ → Mat} {F : ∀ x, Frame T (A x)}
    {τ : X₀ → ℝ} {b₀ : X₀ → ℝ → ℝ} {m : ℕ}
    {q : X₀ × Time T → Class α D C d R} {θ : X₀ × Time T → ExteriorGaussian.Source}
    {ht : ∀ x, τ x ∈ Icc 0 T} {w : ∀ x, Domain (τ x) → ℝ}
    {G : X₀ → LevelGraph.Point → ℝ} {V : X₀ → Velocity} {x : X₀} {u : ℕ → X₀}

open ClockContinuity (vel)

structure Graphs (F₀ : Weighted.Front) (F : ∀ x, Frame T (A x)) (M H f Q : ℝ)
    (q : X₀ × Time T → Class α D C d R) (θ : X₀ × Time T → ExteriorGaussian.Source)
    (G : X₀ → LevelGraph.Point → ℝ) (w : ∀ x, Domain (τ x) → ℝ) (V : X₀ → Velocity) : Prop where
  time : ∀ x, 0 < τ x ∧ τ x < T
  mat : ∀ x, ContinuousOn (A x) (Icc 0 T)
  positive : 0 < f
  bound : 0 ≤ Q
  scalar : ∀ x, Scalar F₀ (F x) (τ x) α d f Q (vel α H F x) (G x) (V x)
  terminal : ∀ x, EarlyTransport.read (w x) (τ x) =
    slice (Gsqg.ComparisonGeneral.scalar F₀ (F x) f (G x)) (τ x)
  exterior : ∀ x, ∀ t : Time T, ∀ z, Gsqg.EarlyGraph.cutoff z • V x t z =
    EarlyData.exterior M q θ (x,t) z

namespace Graphs
variable (h : Graphs F₀ F M H f Q q θ G w V)
    (hs : EarlyData.Solved m l c B C₀ M H f GevreyBump.ρ F q θ ht w)
include h

theorem late {y : X₀} {r : ℝ} (hr : τ y ≤ r) :
    joined F₀ F f G w y r = slice (Gsqg.ComparisonGeneral.scalar F₀ (F y) f (G y)) r :=
  Gsqg.ComparisonResidual.after (h.terminal y) hr

include hs in
theorem stitched (y : X₀) :
    Stitched (state M H F q θ ht w y) T (joined F₀ F f G w y) := by
  refine ⟨ht y,fun t ht z => congrFun (Gsqg.ComparisonResidual.before _ _ ht.2) z,?_⟩
  intro t ht'
  rcases le_total t (τ y) with hj | hj
  · obtain ⟨_,_,_,hw⟩ := hs.solution y
    obtain ⟨_,hb⟩ := hw.bounded
    let u : Time (τ y) := ⟨t,ht'.1,hj⟩
    have he : joined F₀ F f G w y t = fun z => w y (u,z) :=
      Gsqg.ComparisonResidual.joined_before (w y) _ u
    rw [he]
    exact (hb.slice u).continuous
  · rw [h.late hj]
    exact (LevelVelocity.slice_smooth (h.scalar y).smooth ⟨hj,ht'.2⟩).continuous

include hs in
theorem plateau (y : X₀) : Gsqg.EarlyStability.Plateau T (joined F₀ F f G w y) := by
  intro t ht' z
  rcases le_total t (τ y) with hj | hj
  · obtain ⟨_,_,_,hw⟩ := hs.solution y
    let u : Time (τ y) := ⟨t,ht'.1,hj⟩
    have he : joined F₀ F f G w y t = fun z => w y (u,z) :=
      Gsqg.ComparisonResidual.joined_before (w y) _ u
    rw [he]
    exact ⟨(hw.profile u z).1,fun hy => (hw.profile u z).2.1 (by linarith)⟩
  · rw [h.late hj]
    exact ⟨(h.scalar y).profile.range _ ⟨hj,ht'.2⟩ z,
      fun hy => (h.scalar y).profile.plateau _ ⟨hj,ht'.2⟩ z (by linarith)⟩


open Gsqg.EarlyStability (view view_at Ball)
open TimeChange (freq)

set_option maxHeartbeats 600000 in
theorem overlap (hl : ClockContinuity.Limits α H f Q₀ F b₀ τ u x atTop)
    (hc : Converges τ T F₀.ε G x u) (r ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc (max (τ (u n)) (τ x)) T, ∀ z : Point, ‖z‖ ≤ r →
      dist (joined F₀ F f G w x t z) (joined F₀ F f G w (u n) t z) < ε := by
  obtain ⟨P,hp⟩ := LevelVelocity.front_bound F₀
  obtain ⟨δ,hd,hsmall⟩ := exists_pos_mul_lt hε (2*Q*|r| + 4*(P:ℝ))
  have hf (y : X₀) := LevelVelocity.frequency (F y) (h.mat y)
    ((h.time y).1.trans (h.time y).2) h.positive
    (show Icc (τ y) T ⊆ Icc 0 T from Icc_subset_Icc (h.time y).1.le le_rfl)
  filter_upwards [hc δ hd,Metric.tendstoUniformlyOn_iff.mp hl.physical_ratio _ hd]
    with n hn hr t ht z hz
  have ha : t ∈ Icc (τ x) T := ⟨(le_max_right _ _).trans ht.1,ht.2⟩
  have hb : t ∈ Icc (τ (u n)) T := ⟨(le_max_left _ _).trans ht.1,ht.2⟩
  have hs : dist 1 (freq f T (F (u n)).g t/freq f T (F x).g t) ≤ δ :=
    (hr _ ⟨(h.time x).1.le.trans ha.1,ha.2⟩).le
  have hz' : |z.1| ≤ |r| := ((norm_fst_le _).trans hz).trans (le_abs_self _)
  rw [h.late ha.1,h.late hb.1]
  refine (moved (X := z.1) (Y := z.2) (h.scalar x).admissible (h.scalar (u n)).admissible
    (uniqueDiffOn_Icc (h.time x).2) (uniqueDiffOn_Icc (h.time (u n)).2) (hf x).1
    (hf (u n)).1 ha hb hp (LevelVelocity.slice_smooth (h.scalar x).smooth ha)
    h.bound ((h.scalar x).profile.gradient _ ha) ((hf x).2.2 _ ha).ne' hd.le (hn t ht)).trans_lt ?_
  apply lt_of_le_of_lt _ hsmall
  have hQ := h.bound
  rw [add_mul,mul_assoc (2*Q) |r|]
  exact add_le_add (mul_le_mul_of_nonneg_left
    ((mul_le_mul hs hz' (abs_nonneg _) hd.le).trans_eq (mul_comm _ _))
    (by positivity)) le_rfl


variable [TopologicalSpace X₀] [FirstCountableTopology X₀]

set_option maxHeartbeats 600000 in
include hs in
theorem time_bound (hd : EarlyData.Data M γ c₁ L q θ)
    (hf : ClockContinuity.Fields α H f F) (hu : Tendsto u atTop (𝓝 x)) (r : ℝ) :
    ∃ C : ℝ≥0, LipschitzOnWith C (view r (h.stitched hs x)) (Icc (τ x) T) ∧
      ∀ n, LipschitzOnWith C (view r (h.stitched hs (u n))) (Icc (τ (u n)) T) := by
  let S := insert x (range u)
  have hS : IsCompact S := hu.isCompact_insert_range
  have hj : IsCompact (S ×ˢ (univ : Set (Time T))) := hS.prod isCompact_univ
  obtain ⟨K₁,h₁⟩ := hj.exists_bound_of_continuousOn hf.speed.continuousOn
  obtain ⟨K₂,h₂⟩ := hj.exists_bound_of_continuousOn hf.frame.chi.continuousOn
  obtain ⟨K₃,h₃⟩ := hj.exists_bound_of_continuousOn hf.frame.shear.continuousOn
  have he := hd.joint (p := fun i : (X₀ × Time T) × Point => i.1) (z := fun i => i.2)
    continuous_fst continuous_snd
  obtain ⟨K₄,h₄⟩ := (hj.prod (isCompact_closedBall (0:Point) r)).exists_bound_of_continuousOn
    he.continuousOn
  obtain ⟨B',hg⟩ := Gsqg.EarlyStability.kernel (κ := HeatKernel.coefficient α) hd.alpha hd.upper
    (GevreyBump.cutoff.smooth.of_le (by simp)) (fun y hy => GevreyBump.cutoff.support y hy.le)
    hd.cutoff
  let K := max 0 (max K₁ (max K₂ (max K₃ K₄)))
  have hK : 0 ≤ K := le_max_left _ _
  let C' := (cost Q K B' r).toNNReal
  have hb (y : X₀) (hy : y ∈ S) :
      LipschitzOnWith C' (view r (h.stitched hs y)) (Icc (τ y) T) := by
    have hw : Gsqg.ComparisonResidual.Solves (Icc (τ y) T) (F y) (kernel α d GevreyBump.ρ)
        (vel α H F y) (V y) (slice (Gsqg.ComparisonGeneral.scalar F₀ (F y) f (G y))) :=
      Gsqg.ComparisonResidual.late (uniqueDiffOn_Icc (h.time y).2) (h.scalar y).smooth
        (h.scalar y).equation
    have hs' : Icc (τ y) T ⊆ Icc 0 T := Icc_subset_Icc (h.time y).1.le le_rfl
    apply LipschitzOnWith.of_dist_le_mul
    intro t ht' s hs''
    refine (ContinuousMap.dist_le (mul_nonneg C'.coe_nonneg dist_nonneg)).mpr ?_
    intro z
    have hx (a) (ha : a ∈ Icc (τ y) T) :
        ∃ v, HasDerivWithinAt (fun b => slice (Gsqg.ComparisonGeneral.scalar F₀ (F y) f (G y)) b z.val)
          v (Icc (τ y) T) a ∧ ‖v‖ ≤ cost Q K B' r := by
      let p : X₀ × Time T := (y,⟨a,hs' ha⟩)
      have hp : p ∈ S ×ˢ univ := ⟨hy,trivial⟩
      apply time_derivative hg h.bound hK hw (h.scalar y).profile ha _
        (mem_closedBall_zero_iff.mp z.property)
      · exact (h₁ _ hp).trans (le_max_of_le_right (le_max_left _ _))
      · exact (h₂ _ hp).trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
      · exact (h₃ _ hp).trans
          (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
      · rw [show Gsqg.EarlyGraph.cutoff z.val • V y a z.val = _ from h.exterior y p.2 z.val]
        exact (h₄ (p,z.val) ⟨hp,z.property⟩).trans
          (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))))
    choose! v hv hv' using hx
    rw [view_at _ (hs' ht'),view_at _ (hs' hs''),h.late ht'.1,h.late hs''.1,
      dist_eq_norm,dist_eq_norm]
    exact ((convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hv hv' hs'' ht').trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _))
  exact ⟨C',hb x (mem_insert _ _),fun n => hb (u n) (mem_insert_of_mem _ (mem_range_self n))⟩


set_option maxHeartbeats 600000 in
include hs in
/-- For the actual late scalars, uniform convergence on moving
overlaps of the unscaled graphs suffices. No estimate on the
short gap between the two joining times is assumed. -/
theorem outputs (hd : EarlyData.Data M γ c₁ L q θ)
    (hc : ClockContinuity.Coefficients α H f Q₀ F b₀ τ)
    (hv : ∀ (u : ℕ → X₀) x, Tendsto u atTop (𝓝 x) → Converges τ T F₀.ε G x u)
    (hU : ∀ x, ContinuousOn (joined F₀ F f G w x).uncurry (Gsqg.ComparisonResidual.slab (Icc 0 T)))
    (he : 0 < e) (ha : 0 < a) :
    Dependence T (initial R e a w)
      (matrix α d GevreyBump.ρ T (joined F₀ F f G w)) (joined F₀ F f G w) := by
  apply EarlyUniform.continuous_outputs hd hs (GevreyBump.cutoff.smooth.of_le (by simp))
    GevreyBump.cutoff.support hc h.positive (h.plateau hs) (h.stitched hs) _ hU he ha
  intro u x hu
  exact ⟨h.time_bound hs hd hc.physical hu,
    h.overlap (hc.limits h.positive ht hu) (hv u x hu)⟩

end Graphs
end Sequence
end Gsqg.Plane.RealStrip.EarlyLate

module

public import Gsqg.Spec
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The early velocity operator

Lemma 5.10 in coordinates with the linear drift removed. A jet consists of
the value and the spatial derivative. The kernel acts on both using its
time-dependent L¹ representative on the full plane.
-/

noncomputable section
open Set MeasureTheory Filter Topology
namespace Gsqg.EarlyKernel

abbrev Domain (S : ℝ) := Icc (0 : ℝ) S × Point

abbrev Jet (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E × (Point →L[ℝ] E)

/-- Spatial C¹,¹ jets on the entire plane with joint continuity in time. -/
structure Good {S : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : ℝ) (u : Domain S → Jet E) : Prop where
  cont : Continuous u
  bound : ∀ p, ‖u p‖ ≤ K
  lip : ∀ t x y, ‖u (t,x) - u (t,y)‖ ≤ K * ‖x-y‖
  rem : ∀ t x y,
    ‖(u (t,x)).1 - (u (t,y)).1 - (u (t,y)).2 (x-y)‖ ≤ K * ‖x-y‖ ^ 2

variable {S : ℝ}

/-- Only continuity in the L¹ norm is required of the time-dependent
kernel. No pointwise regularity in time is assumed. -/
structure GoodKernel (M : ℝ) (k : Icc (0:ℝ) S → Point → Point) : Prop where
  integrable : ∀ t, Integrable (k t)
  bound : ∀ t, (∫ z, ‖k t z‖) ≤ M
  cont : Continuous (fun t => (integrable t).toL1 (k t))

def action (a : Jet ℝ) (b : Point) : Jet Point := (a.1 • b, a.2.smulRight b)

def convolution (k : Icc (0:ℝ) S → Point → Point)
    (v : Domain S → Jet ℝ) (p : Domain S) : Jet Point :=
  ∫ z, action (v (p.1,p.2-z)) (k p.1 z)

def U (k : Icc (0:ℝ) S → Point → Point) (ext : Domain S → Jet Point)
    (v : Domain S → Jet ℝ) (p : Domain S) : Jet Point :=
  convolution k v p + ext p


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {K M : ℝ}

/-- The quadratic remainder condition is closed under pointwise limits.
It identifies the second component with the true derivative. -/
theorem Good.hasFDerivAt {u : Domain S → Jet E} (h : Good K u)
    (t : Icc (0:ℝ) S) (x : Point) :
    HasFDerivAt (fun y => (u (t,y)).1) (u (t,x)).2 x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hc : Continuous (fun y => K * ‖y-x‖) := by fun_prop
  have hε' : K * ‖x-x‖ < ε := by simpa using hε
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hε')] with y hy
  apply (h.rem t y x).trans
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_of_lt hy) (norm_nonneg _)

theorem Good.contDiff {u : Domain S → Jet E} (h : Good K u)
    (t : Icc (0:ℝ) S) : ContDiff ℝ 1 (fun x => (u (t,x)).1) := by
  apply contDiff_one_iff_fderiv.mpr
  refine ⟨fun x => (h.hasFDerivAt t x).differentiableAt, ?_⟩
  have hm : fderiv ℝ (fun x => (u (t,x)).1) = fun x => (u (t,x)).2 :=
    funext fun x => (h.hasFDerivAt t x).fderiv
  rw [hm]
  exact h.cont.snd.comp (continuous_const.prodMk continuous_id)

/-- Ordinary spatial derivative and Lipschitz estimates imply the jet
conditions globally, by the mean-value theorem on a ball around y. -/
theorem Good.of_hasFDerivAt {u : Domain S → Jet E}
    (hK : 0 ≤ K) (hc : Continuous u) (hb : ∀ p, ‖u p‖ ≤ K)
    (hd : ∀ t x, HasFDerivAt (fun y => (u (t,y)).1) (u (t,x)).2 x)
    (hl : ∀ t x y, ‖(u (t,x)).2 - (u (t,y)).2‖ ≤ K * ‖x-y‖) :
    Good K u := by
  refine ⟨hc,hb,?_,?_⟩
  · intro t x y
    have h₁ : ‖(u (t,x)).1 - (u (t,y)).1‖ ≤ K * ‖x-y‖ :=
      (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun z _ => (hd t z).hasFDerivWithinAt)
        (fun z _ => (norm_snd_le _).trans (hb (t,z))) (mem_univ y) (mem_univ x)
    exact norm_prod_le_iff.mpr ⟨h₁,hl t x y⟩
  · intro t x y
    rw [sq, ← mul_assoc]
    apply (convex_closedBall y ‖x-y‖).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun z _ => (hd t z).hasFDerivWithinAt)
    · intro z hz
      exact (hl t z y).trans (mul_le_mul_of_nonneg_left
        (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hz) hK)
    · exact Metric.mem_closedBall_self (norm_nonneg _)
    · simp [Metric.mem_closedBall, dist_eq_norm]

theorem Good.mono {u : Domain S → Jet E} (h : Good K u) (hm : K ≤ M) : Good M u :=
  ⟨h.cont, fun p => (h.bound p).trans hm,
    fun t x y => (h.lip t x y).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _)),
    fun t x y => (h.rem t x y).trans (mul_le_mul_of_nonneg_right hm (sq_nonneg _))⟩

theorem Good.add {u v : Domain S → Jet E} (h : Good K u) (g : Good M v) :
    Good (K+M) (fun p => u p + v p) := by
  refine ⟨h.cont.add g.cont,
    fun p => (norm_add_le _ _).trans (add_le_add (h.bound p) (g.bound p)), ?_, ?_⟩
  · intro t x y
    rw [add_sub_add_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h.lip t x y) (g.lip t x y))
  · intro t x y
    change ‖(u (t,x)).1 + (v (t,x)).1 - ((u (t,y)).1 + (v (t,y)).1) -
      ((u (t,y)).2 (x-y) + (v (t,y)).2 (x-y))‖ ≤ _
    rw [add_sub_add_comm, add_sub_add_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h.rem t x y) (g.rem t x y))

theorem continuous_action : Continuous action.uncurry := by
  let B := ContinuousLinearMap.smulRightL ℝ ℝ ℝ Point Point
  exact (continuous_fst.fst.smul continuous_snd).prodMk
    ((B.continuous.comp continuous_fst.snd).clm_apply continuous_snd)

theorem action_bound (a : Jet ℝ) (b : Point) : ‖action a b‖ ≤ ‖a‖ * ‖b‖ := by
  apply norm_prod_le_iff.mpr
  constructor
  · change ‖a.1 • b‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (norm_fst_le _) (norm_nonneg _)
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro z
    change ‖a.2 z • b‖ ≤ _
    rw [norm_smul, mul_right_comm ‖a‖ ‖b‖]
    exact mul_le_mul_of_nonneg_right
      ((a.2.le_opNorm z).trans (mul_le_mul_of_nonneg_right (norm_snd_le _) (norm_nonneg _)))
      (norm_nonneg _)

theorem action_sub_left (a b : Jet ℝ) (z : Point) :
    action a z - action b z = action (a-b) z := by
  apply Prod.ext
  · exact (sub_smul a.1 b.1 z).symm
  · apply ContinuousLinearMap.ext
    intro u
    exact (sub_smul (a.2 u) (b.2 u) z).symm

theorem action_sub_right (a : Jet ℝ) (z w : Point) :
    action a z - action a w = action a (z-w) := by
  apply Prod.ext
  · exact (smul_sub a.1 z w).symm
  · apply ContinuousLinearMap.ext
    intro u
    exact (smul_sub (a.2 u) z w).symm

variable {k : Icc (0:ℝ) S → Point → Point} {v w : Domain S → Jet ℝ}
    {ext : Domain S → Jet Point}

private theorem integrable_action (hv : Good K v) {g : Point → Point}
    (hg : Integrable g) (p : Domain S) :
    Integrable (fun z => action (v (p.1,p.2-z)) (g z)) := by
  apply Integrable.mono' (hg.norm.const_mul K)
  · exact continuous_action.comp_aestronglyMeasurable₂
      (hv.cont.comp (continuous_const.prodMk (continuous_const.sub continuous_id))).aestronglyMeasurable
      hg.aestronglyMeasurable
  · exact Eventually.of_forall fun z => (action_bound _ _).trans
      (mul_le_mul_of_nonneg_right (hv.bound _) (norm_nonneg _))

theorem GoodKernel.dist_eq (hk : GoodKernel M k) (s t : Icc (0:ℝ) S) :
    dist ((hk.integrable s).toL1 (k s)) ((hk.integrable t).toL1 (k t)) =
      ∫ z, ‖k s z - k t z‖ := by
  rw [L1.dist_eq_integral_dist]
  apply integral_congr_ae
  filter_upwards [(hk.integrable s).coeFn_toL1, (hk.integrable t).coeFn_toL1] with z hs ht
  rw [hs,ht,dist_eq_norm]

private theorem fixed_continuity (hv : Good K v) {g : Point → Point} (hg : Integrable g) :
    Continuous (fun p : Domain S => ∫ z, action (v (p.1,p.2-z)) (g z)) := by
  apply continuous_of_dominated (bound := fun z => K * ‖g z‖)
  · exact fun p => (integrable_action hv hg p).aestronglyMeasurable
  · exact fun p => Eventually.of_forall fun z => (action_bound _ _).trans
      (mul_le_mul_of_nonneg_right (hv.bound _) (norm_nonneg _))
  · exact hg.norm.const_mul K
  · refine Eventually.of_forall fun z => ?_
    exact continuous_action.comp
      ((hv.cont.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const))).prodMk
        continuous_const)

/-- Freeze the kernel at an arbitrary time. The variation in the input is
handled by dominated convergence, while the other error uses L¹ continuity
of the original kernel. This works at both endpoints of the time interval. -/
theorem convolution_continuous (hk : GoodKernel M k) (hv : Good K v) :
    Continuous (convolution k v) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let g := fun q : Domain S => ∫ z, action (v (q.1,q.2-z)) (k p.1 z)
  let l := fun t => (hk.integrable t).toL1 (k t)
  have h₀ : Tendsto (fun q : Domain S => K * dist (l q.1) (l p.1)) (𝓝 p) (𝓝 0) := by
    have h : Continuous (fun q : Domain S => K * dist (l q.1) (l p.1)) :=
      continuous_const.mul ((hk.cont.comp continuous_fst).dist continuous_const)
    simpa only [dist_self,mul_zero] using h.continuousAt (x := p) |>.tendsto
  have h₁ : Tendsto (fun q => convolution k v q - g q) (𝓝 p) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_) h₀
    unfold convolution g l
    rw [← integral_sub (integrable_action hv (hk.integrable q.1) q)
        (integrable_action hv (hk.integrable p.1) q), hk.dist_eq, ← integral_const_mul]
    apply norm_integral_le_of_norm_le (((hk.integrable q.1).sub (hk.integrable p.1)).norm.const_mul K)
    refine Eventually.of_forall fun z => ?_
    rw [action_sub_right]
    exact (action_bound _ _).trans (mul_le_mul_of_nonneg_right (hv.bound _) (norm_nonneg _))
  have h₂ : Tendsto g (𝓝 p) (𝓝 (g p)) :=
    (fixed_continuity hv (hk.integrable p.1)).continuousAt
  have hsum := h₁.add h₂
  simp only [sub_add_cancel, zero_add] at hsum
  exact hsum

private theorem integral_bound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hk : GoodKernel M k) (t : Icc (0:ℝ) S)
    {f : Point → F} {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ z, ‖f z‖ ≤ ε * ‖k t z‖) :
    ‖∫ z, f z‖ ≤ M * ε := by
  have h₁ := norm_integral_le_of_norm_le ((hk.integrable t).norm.const_mul ε)
    (Eventually.of_forall h)
  rw [integral_const_mul, mul_comm] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_right (hk.bound t) hε)

theorem convolution_bound (hk : GoodKernel M k) (hv : Good K v) (p : Domain S) :
    ‖convolution k v p‖ ≤ M * K := by
  apply integral_bound hk p.1 ((norm_nonneg _).trans (hv.bound p))
  intro z
  exact (action_bound _ _).trans (mul_le_mul_of_nonneg_right (hv.bound _) (norm_nonneg _))

theorem convolution_difference {L : ℝ} (hk : GoodKernel M k) (hv : Good K v) (hw : Good L w)
    {t : Icc (0:ℝ) S} {x y : Point} {ε : ℝ} (hε : 0 ≤ ε)
    (hvw : ∀ z, ‖v (t,x-z) - w (t,y-z)‖ ≤ ε) :
    ‖convolution k v (t,x) - convolution k w (t,y)‖ ≤ M * ε := by
  unfold convolution
  rw [← integral_sub (integrable_action hv (hk.integrable t) (t,x))
    (integrable_action hw (hk.integrable t) (t,y))]
  apply integral_bound hk t hε
  intro z
  rw [action_sub_left]
  exact (action_bound _ _).trans (mul_le_mul_of_nonneg_right (hvw z) (norm_nonneg _))

/-- Evaluating a jet's affine approximation at an increment is a continuous
linear operation, so it commutes with the Bochner integral. -/
def affineEval (h : Point) : Jet Point →L[ℝ] Point :=
  ContinuousLinearMap.fst ℝ Point (Point →L[ℝ] Point) +
    (ContinuousLinearMap.apply ℝ Point h).comp (ContinuousLinearMap.snd ℝ Point _)

theorem convolution_remainder (hk : GoodKernel M k) (hv : Good K v)
    (t : Icc (0:ℝ) S) (x y : Point) :
    ‖(convolution k v (t,x)).1 - (convolution k v (t,y)).1 -
      (convolution k v (t,y)).2 (x-y)‖ ≤ (M * K) * ‖x-y‖ ^ 2 := by
  let L := ContinuousLinearMap.fst ℝ Point (Point →L[ℝ] Point)
  let A := affineEval (x-y)
  rw [sub_sub, mul_assoc]
  change ‖L (convolution k v (t,x)) - A (convolution k v (t,y))‖ ≤ _
  have hx := integrable_action hv (hk.integrable t) (t,x)
  have hy := integrable_action hv (hk.integrable t) (t,y)
  unfold convolution
  rw [← L.integral_comp_comm hx, ← A.integral_comp_comm hy, ← integral_sub
    (L.integrable_comp hx) (A.integrable_comp hy)]
  apply integral_bound hk t
    (mul_nonneg ((norm_nonneg _).trans (hv.bound (t,x))) (sq_nonneg _))
  intro z
  change ‖(v (t,x-z)).1 • k t z -
    ((v (t,y-z)).1 • k t z + (v (t,y-z)).2 (x-y) • k t z)‖ ≤ _
  rw [← add_smul, ← sub_smul, norm_smul, ← sub_sub]
  have hr := hv.rem t (x-z) (y-z)
  rw [sub_sub_sub_cancel_right] at hr
  exact mul_le_mul_of_nonneg_right hr (norm_nonneg _)

/-- A time-dependent kernel of mass M sends a jet ball of size K into
the ball of size M K, with the same bound for the remainder coefficient. -/
theorem good_convolution (hk : GoodKernel M k) (hv : Good K v) :
    Good (M*K) (convolution k v) := by
  refine ⟨convolution_continuous hk hv, convolution_bound hk hv, ?_,
    convolution_remainder hk hv⟩
  intro t x y
  rw [mul_assoc]
  apply convolution_difference hk hv hv
    (mul_nonneg ((norm_nonneg _).trans (hv.bound (t,x))) (norm_nonneg _))
  intro z
  simpa only [sub_sub_sub_cancel_right] using hv.lip t (x-z) (y-z)

/-- Velocity bound for the Picard ball of Lemma 5.10. -/
theorem good_U (hM : 1 ≤ M) (hk : GoodKernel M k) (he : Good M ext)
    (v : Domain S → Jet ℝ) (hv : Good (16*M) v) : Good (17*M*M) (U k ext v) := by
  apply ((good_convolution hk hv).add he).mono
  nlinarith [mul_nonneg (sub_nonneg.mpr hM) (show 0 ≤ M by linarith)]

/-- The difference of velocities uses no derivatives of the exterior field. -/
theorem lip_U (hk : GoodKernel M k) (v w : Domain S → Jet ℝ)
    (hv : Good (16*M) v) (hw : Good (16*M) w) (ε : ℝ) (hε : 0 ≤ ε)
    (hvw : ∀ p, ‖v p - w p‖ ≤ ε) (p : Domain S) :
    ‖U k ext v p - U k ext w p‖ ≤ M * ε := by
  rw [U,U,add_sub_add_right_eq_sub]
  exact convolution_difference hk hv hw hε (fun z => hvw (p.1,p.2-z))

end Gsqg.EarlyKernel

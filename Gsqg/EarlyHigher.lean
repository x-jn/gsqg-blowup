module

public import Gsqg.EarlyTransport
public import Gsqg.EarlyRegularity

@[expose] public section

/-!
# Spatial regularity through the early flow

For Lemma 5.10, the independent parameter is time. No time derivative
of a kernel or exterior field is requested in this argument. All spatial
differentials obtained by the induction are jointly continuous.
-/

noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Gsqg.EarlyHigher

section Calculus
variable {Z E F G : Type} [TopologicalSpace Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def dx (f : Z × E → F) (p : Z × E) : E →L[ℝ] F :=
  fderiv ℝ (fun y => f (p.1,y)) p.2

/-- Differentiability in the spatial variable with joint continuity
through order n. The derivative spaces remain curried throughout. -/
def Reg (n : ℕ) {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : Z × E → Y) : Prop :=
  match n with
  | 0 => Continuous f
  | n+1 => Continuous f ∧ (∀ t, Differentiable ℝ (fun x => f (t,x))) ∧ Reg n (dx f)

variable {n : ℕ} {f : Z × E → F}

theorem Reg.cont (hf : Reg n f) : Continuous f := by
  cases n <;> rw [Reg] at hf
  · exact hf
  · exact hf.1

theorem Reg.deriv (hf : Reg (n+1) f) : Reg n (dx f) := by
  rw [Reg] at hf
  exact hf.2.2

theorem Reg.has (hf : Reg (n+1) f) (t : Z) (x : E) :
    HasFDerivAt (fun y => f (t,y)) (dx f (t,x)) x := by
  rw [Reg] at hf
  exact (hf.2.1 t x).hasFDerivAt

theorem Reg.step {D : Z × E → E →L[ℝ] F} (hc : Continuous f)
    (hD : Reg n D) (hd : ∀ t x, HasFDerivAt (fun y => f (t,y)) (D (t,x)) x) :
    Reg (n+1) f := by
  rw [Reg]
  have he : dx f = D := funext fun p => (hd p.1 p.2).fderiv
  exact ⟨hc, fun t x => (hd t x).differentiableAt, he.symm ▸ hD⟩

theorem Reg.down (hf : Reg (n+1) f) : Reg n f := by
  induction n generalizing F with
  | zero => exact hf.cont
  | succ n ih => exact Reg.step hf.cont (ih hf.deriv) hf.has

theorem Reg.slice (hf : Reg n f) (t : Z) :
    ContDiff ℝ n (fun x => f (t,x)) := by
  induction n generalizing F with
  | zero =>
    simp only [Nat.cast_zero, contDiff_zero]
    exact hf.cont.comp (continuous_const.prodMk continuous_id)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
    exact ⟨_, ih hf.deriv, hf.has t⟩

theorem Reg.of_slice {g : E → F} (hg : ContDiff ℝ n g) :
    Reg n (fun p : Z × E => g p.2) := by
  induction n generalizing F with
  | zero => exact hg.continuous.comp continuous_snd
  | succ n ih =>
    have hc := hg.continuous
    rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt] at hg
    obtain ⟨D,hD,hd⟩ := hg
    exact Reg.step (hc.comp continuous_snd) (ih hD) (fun _ x => hd x)

theorem Reg.parameter {A : Z → F} (hA : Continuous A) (n : ℕ) :
    Reg n (fun p : Z × E => A p.1) := by
  induction n generalizing F with
  | zero => exact hA.comp continuous_fst
  | succ n ih =>
    exact Reg.step (hA.comp continuous_fst)
      (ih (continuous_const (y := (0 : E →L[ℝ] F)))) (fun t x => hasFDerivAt_const (A t) x)

theorem Reg.linear (hf : Reg n f) (L : F →L[ℝ] G) : Reg n (fun p => L (f p)) := by
  induction n generalizing F G with
  | zero => exact L.continuous.comp hf.cont
  | succ n ih =>
    exact Reg.step (L.continuous.comp hf.cont)
      (ih hf.deriv (ContinuousLinearMap.compL ℝ E F G L))
      (fun t x => L.hasFDerivAt.comp x (hf.has t x))

theorem Reg.pair {g : Z × E → G} (hf : Reg n f) (hg : Reg n g) :
    Reg n (fun p => (f p,g p)) := by
  induction n generalizing F G with
  | zero => exact hf.cont.prodMk hg.cont
  | succ n ih =>
    let L : (E →L[ℝ] F) × (E →L[ℝ] G) →L[ℝ] (E →L[ℝ] F × G) :=
      (ContinuousLinearMap.prodₗᵢ ℝ).toContinuousLinearEquiv.toContinuousLinearMap
    exact Reg.step (hf.cont.prodMk hg.cont) ((ih hf.deriv hg.deriv).linear L)
      (fun t x => (hf.has t x).prodMk (hg.has t x))

theorem Reg.post {g : F → G} (hf : Reg n f)
    (hg : ∀ p, ContDiffAt ℝ n g (f p)) : Reg n (fun p => g (f p)) := by
  have hc : Continuous (fun p => g (f p)) := continuous_iff_continuousAt.mpr
    fun p => (hg p).continuousAt.comp (hf.cont.continuousAt)
  induction n generalizing F G with
  | zero => exact hc
  | succ n ih =>
    have hgd (p : Z × E) : ContDiffAt ℝ n (fderiv ℝ g) (f p) :=
      (hg p).fderiv_right (by simp)
    have hA : Reg n (fun p => fderiv ℝ g (f p)) := by
      apply ih hf.down hgd
      exact continuous_iff_continuousAt.mpr fun p =>
        (hgd p).continuousAt.comp hf.cont.continuousAt
    let compose (p : (F →L[ℝ] G) × (E →L[ℝ] F)) : E →L[ℝ] G := p.1.comp p.2
    have hcomp : ContDiff ℝ n compose := contDiff_fst.clm_comp contDiff_snd
    have hD : Reg n (fun p => (fderiv ℝ g (f p)).comp (dx f p)) := by
      apply ih (hA.pair hf.deriv) (g := compose) (fun _ => hcomp.contDiffAt)
      exact hA.cont.clm_comp hf.deriv.cont
    exact Reg.step hc hD (fun t x =>
      ((hg (t,x)).differentiableAt (by simp)).hasFDerivAt.comp x (hf.has t x))

theorem Reg.clm_comp {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : Z × E → F →L[ℝ] G} {B : Z × E → Y →L[ℝ] F}
    (ha : Reg n A) (hb : Reg n B) : Reg n (fun p => (A p).comp (B p)) :=
  (ha.pair hb).post (g := fun r => r.1.comp r.2)
    (fun _ => (contDiff_fst.clm_comp contDiff_snd).contDiffAt)

theorem Reg.comp {g : Z × F → G} (hg : Reg n g) (hf : Reg n f) :
    Reg n (fun p => g (p.1, f p)) := by
  have hc := hg.cont.comp (continuous_fst.prodMk hf.cont)
  induction n generalizing G with
  | zero => exact hc
  | succ n ih =>
    have hA : Reg n (fun p => dx g (p.1, f p)) :=
      ih hg.deriv hf.down (hg.deriv.cont.comp (continuous_fst.prodMk hf.cont))
    exact Reg.step hc (hA.clm_comp hf.deriv)
      (fun t x => HasFDerivAt.comp (g := fun z => g (t,z)) x (hg.has t (f (t,x))) (hf.has t x))

theorem Reg.add {g : Z × E → F} (hf : Reg n f) (hg : Reg n g) :
    Reg n (fun p => f p + g p) :=
  (hf.pair hg).post (g := fun r => r.1 + r.2) (fun _ =>
    (contDiff_fst.add contDiff_snd).contDiffAt)

end Calculus
open FlowSmooth EarlyKernel EarlyTransport

variable {S : ℝ}
abbrev Time (S : ℝ) := Icc (0:ℝ) S

section Curves
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : Domain S → F} {n : ℕ}

/-- Superposition on rescaled curves. The physical time at which f is
sampled depends continuously on the starting time of the curve. -/
def sample (hc : Continuous f) (p : Time S × Curve) : Arc F :=
  ⟨fun r => f (clock p.1 r, p.2 r),
    hc.comp ((clock_cont.comp (continuous_const.prodMk continuous_id)).prodMk p.2.continuous)⟩

omit [NormedSpace ℝ F] in
theorem sample_cont (hc : Continuous f) : Continuous (sample hc) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact hc.comp ((clock_cont.comp (continuous_fst.fst.prodMk continuous_snd)).prodMk
    (continuous_fst.snd.eval continuous_snd))

theorem sample_deriv (hf : Reg (n+1) f) (t : Time S) (q : Curve) :
    HasFDerivAt (fun z => sample hf.cont (t,z))
      (applyAlong (sample hf.deriv.cont (t,q))) q := by
  let D := dx f
  let K := (univ : Set (Time S)) ×ˢ closedBall (0 : Point) (‖q‖ + 1)
  have hK : IsCompact K := isCompact_univ.prod (isCompact_closedBall _ _)
  have huc := hK.uniformContinuousOn_of_continuous hf.deriv.cont.continuousOn
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  have hmin : 0 < min δ 1 := lt_min hδ one_pos
  filter_upwards [ball_mem_nhds q hmin] with z hz
  refine (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg (z-q)))).mpr fun r => ?_
  let U := Metric.ball (q r) (min δ 1)
  have hq : q r ∈ U := mem_ball_self hmin
  have hzr : z r ∈ U := lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist r) hz
  have hsub (x : Point) (hx : x ∈ U) : (clock t r, x) ∈ K := by
    have hd : dist x (q r) < 1 := lt_of_lt_of_le hx (min_le_right _ _)
    refine ⟨trivial, ?_⟩
    rw [mem_closedBall, dist_zero_right]
    exact (norm_le_norm_add_const_of_dist_le hd.le).trans (add_le_add (q.norm_coe_le_norm r) le_rfl)
  have hb (x : Point) (hx : x ∈ U) : ‖D (clock t r,x) - D (clock t r,q r)‖ ≤ ε := by
    rw [← dist_eq_norm]
    exact (hclose _ (hsub x hx) _ (hsub _ hq) (by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      exact lt_of_lt_of_le hx (min_le_left δ 1))).le
  have hdf (x : Point) (_hx : x ∈ U) :
      HasFDerivWithinAt (fun y => f (clock t r,y)) (D (clock t r,x)) U x :=
    (hf.has _ _).hasFDerivWithinAt
  exact ((convex_ball _ _).norm_image_sub_le_of_norm_hasFDerivWithin_le' hdf hb hq hzr).trans
    (mul_le_mul_of_nonneg_left ((z-q).norm_coe_le_norm r) hε.le)

theorem sample_regular (hf : Reg n f) : Reg n (sample hf.cont) := by
  induction n generalizing F with
  | zero => exact sample_cont hf.cont
  | succ n ih =>
    exact Reg.step (sample_cont hf.cont) ((ih hf.deriv).linear applyAlong)
      (sample_deriv hf)

end Curves

section Flow

variable {K : ℝ} {u : Domain S → Jet Point} {n : ℕ} (h : Frozen S K u)

theorem path_deriv (t : Time S) (x : Point) :
    HasFDerivAt (fun y => h.path (t,y)) (h.tangent (t,x)) x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [ball_mem_nhds x hε] with y hy
  refine (h.path_remainder t y x).trans ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right ((dist_eq_norm y x) ▸ (Metric.mem_ball.mp hy).le)
    (norm_nonneg _)

theorem unit_linear (p : Domain S) : IsUnit (1 - h.linear p) :=
  IsUnit.one_sub_of_norm_lt_one (x := h.linear p)
    ((h.linear_norm p).trans_lt (by norm_num : (1:ℝ)/2 < 1))

theorem tangent_formula (p : Domain S) :
    h.tangent p = (Ring.inverse (1 - h.linear p)).comp constCurve := by
  have he : constCurve = (1 - h.linear p).comp (h.tangent p) := by
    rw [ContinuousLinearMap.sub_comp]
    exact eq_sub_of_add_eq (h.tangent_eq p)
  rw [he, ← ContinuousLinearMap.comp_assoc]
  have he' : (Ring.inverse (1 - h.linear p)).comp (1 - h.linear p) = 1 :=
    Ring.inverse_mul_cancel _ (unit_linear h p)
  rw [he']
  rfl

/-- Inverting the spatially parameterized linearized flow equation
costs no derivative. The uniform short-time bound ensures invertibility. -/
theorem tangent_regular (hl : Reg n h.linear) : Reg n h.tangent := by
  have h₁ : Reg n (fun p => 1 - h.linear p) :=
    hl.post (g := fun A => 1 - A) (fun _ => (contDiff_const.sub contDiff_id).contDiffAt)
  have h₂ : Reg n (fun p => Ring.inverse (1 - h.linear p)) := by
    apply h₁.post (g := Ring.inverse)
    intro p
    obtain ⟨w, hw⟩ := unit_linear h p
    rw [← hw]
    exact contDiffAt_ringInverse ℝ (R := Curve →L[ℝ] Curve) (n := n) w
  have hc : Reg n (fun _ : Domain S => constCurve) :=
    Reg.parameter (E := Point) (Z := Time S) (F := Variation) (A := fun _ => constCurve)
      continuous_const n
  rw [show h.tangent = _ from funext (tangent_formula h)]
  exact h₂.clm_comp hc

/-- A velocity of spatial class n gives a family of entire rescaled curves
of spatial class n. Time is a continuous parameter. -/
theorem path_regular (hu : Reg n (fun p => (u p).1)) : Reg n h.path := by
  induction n with
  | zero => exact h.path_cont
  | succ n ih =>
    have hd : dx (fun p => (u p).1) = fun p => (u p).2 :=
      funext fun p => (h.toGood.hasFDerivAt p.1 p.2).fderiv
    have hg := hu.deriv
    rw [hd] at hg
    have hr : Reg n (fun p : Domain S => h.grad p.1 (h.path p)) :=
      (sample_regular hg).comp (ih hu.down)
    have hl : Reg n h.linear :=
      (Reg.parameter (E := Point) (A := prim (S := S)) prim_cont n).clm_comp
        (hr.linear (G := Curve →L[ℝ] Curve) (applyAlong (E := Point) (F := Point)))
    exact Reg.step h.path_cont (tangent_regular h hl) (path_deriv h)

/-- Evaluation at the terminal time preserves the spatial derivatives. -/
theorem endpoint_regular (hu : Reg n (fun p => (u p).1)) : Reg n h.endpoint :=
  (path_regular h hu).linear (ContinuousMap.evalCLM ℝ Frozen.one)

theorem carry_regular {f : Point → Jet ℝ} (hu : Reg n (fun p => (u p).1))
    (hf : ContDiff ℝ n (fun x => (f x).1)) :
    Reg n (fun p => (h.carry f p).1) :=
  (endpoint_regular h hu).post (g := fun x => (f x).1) (fun _ => hf.contDiffAt)

end Flow

section Transfer

variable {M : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Domain S → Jet E}

/-- Identify the actual spatial derivative with the derivative part of a jet. -/
theorem dx_value (h : Good M u) :
    dx (fun p => (u p).1) = fun p => (u p).2 :=
  funext fun p => (h.hasFDerivAt p.1 p.2).fderiv

theorem reg_two (h : Good M u)
    (hd : ∀ t, Differentiable ℝ (fun x => (u (t,x)).2))
    (hc : Continuous (fun p : Domain S => fderiv ℝ (fun x => (u (p.1,x)).2) p.2)) :
    Reg 2 (fun p => (u p).1) := by
  have hg : Reg 1 (fun p => (u p).2) := by
    rw [Reg]
    exact ⟨h.cont.snd, hd, hc⟩
  exact Reg.step h.cont.fst hg h.hasFDerivAt

/-- After recovering classical second derivatives one retains the same
bound as for the Lipschitz seminorm of the gradient. -/
theorem second_bound (h : Good M u) (hr : Reg 2 (fun p => (u p).1)) (p : Domain S) :
    ‖dx (dx (fun p => (u p).1)) p‖ ≤ M := by
  have hg := hr.deriv
  rw [dx_value h] at hg ⊢
  exact (hg.has p.1 p.2).le_of_lip' ((norm_nonneg _).trans (h.bound p))
    (Eventually.of_forall fun x => (norm_snd_le _).trans (h.lip p.1 x p.2))

variable {k : Time S → Point → Point} {ext : Domain S → Jet Point}
    {f : Point → Jet ℝ} (h : Input S M k ext f)

/-- Transfer spatial regularity of the self-consistent velocity to an
actual solution, using the transport equation and the terminal trace. -/
theorem solution_regular {n : ℕ} {w : Domain S → Jet ℝ}
    (hw : Good (16*M) w)
    (ht : ∀ x, (w (⟨S,right_mem_Icc.mpr h.time⟩,x)).1 = (f x).1)
    (he : Equation w (U k ext w))
    (hu : Reg n (fun p => (U k ext w p).1))
    (hf : ContDiff ℝ n (fun x => (f x).1)) : Reg n (fun p => (w p).1) := by
  let g := h.freeze (pack hw)
  have hEq : w = g.carry f := g.eq_carry h.nonneg h.data hw he ht
  exact (congrArg (fun a : Domain S → Jet ℝ => Reg n (fun p => (a p).1)) hEq).mpr
    (carry_regular g hu hf)

end Transfer

/-- A positive uniform time for bounded data. -/
def localTime (M : ℝ) : ℝ := (8 * (17*M*M))⁻¹

theorem localTime_pos {M : ℝ} (hM : 1 ≤ M) : 0 < localTime M := by
  have hp : 0 < M := zero_lt_one.trans_le hM
  unfold localTime
  positivity

theorem input_of_le {M : ℝ} {k : Time S → Point → Point} {ext : Domain S → Jet Point}
    {f : Point → Jet ℝ} (hS : 0 ≤ S) (hM : 1 ≤ M) (ht : S ≤ localTime M)
    (hk : GoodKernel M k) (he : Good M ext) (hf : Data S M f) :
    Input S M k ext f := by
  refine ⟨hS, hM, ?_, hk, he, hf⟩
  have hp : 0 < M := zero_lt_one.trans_le hM
  rw [localTime, ← one_div, le_div_iff₀ (by positivity)] at ht
  linarith

section Classical
open EarlyRegularity
variable {M K : ℝ} {k : Time S → Point → Point} {ext : Domain S → Jet Point}
    {f : Point → Jet ℝ}

theorem velocity_regular (hk : GoodKernel M k) {w : Domain S → Jet ℝ}
    (hw : Good K w) (he : Reg 2 (fun p => (ext p).1)) :
    Reg 2 (fun p => (U k ext w p).1) :=
  (reg_two (good_convolution hk hw) (gradient_differentiable hk hw)
    (hessian_continuous hk hw)).add he

/-- The nonlinear short-time problem in the coordinates of Lemma 5.10.
Only the exterior and the terminal value require classical second derivatives.
The Hessian of the solution is continuous on the entire closed slab,
with a uniform bound on the unbounded spatial domain. -/
theorem exists_unique_two (h : Input S M k ext f)
    (he : Reg 2 (fun p => (ext p).1))
    (hf : ContDiff ℝ 2 (fun x => (f x).1)) :
    ∃! w : Domain S → Jet ℝ,
      Good (16*M) w ∧ (∀ x, w (⟨S,right_mem_Icc.mpr h.time⟩,x) = f x) ∧
      Equation w (U k ext w) ∧ Reg 2 (fun p => (w p).1) ∧
      ∀ p, ‖dx (dx (fun p => (w p).1)) p‖ ≤ 16*M := by
  obtain ⟨w,⟨hw,ht,hq⟩,huniq⟩ := h.exists_unique
  have hr := solution_regular h hw (fun x => congrArg Prod.fst (ht x)) hq
    (velocity_regular h.kernel hw he) hf
  exact ⟨w, ⟨hw,ht,hq,hr,second_bound hw hr⟩, fun z hz =>
    huniq z ⟨hz.1,hz.2.1,hz.2.2.1⟩⟩

end Classical
end Gsqg.EarlyHigher

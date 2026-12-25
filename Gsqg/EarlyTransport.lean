module

public import Gsqg.FlowSmooth
public import Gsqg.EarlyKernel
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# Bounded plane transport at the early join (st:early)

Use the terminal time S and an interval of length S after a translation of time.
Work with the value and the first spatial differential, with a common bound
on the Lipschitz constants. A quadratic remainder guarantees that the second
component is really the derivative, even after taking uniform limits on the plane.
No periodicity, temporal smoothness of the velocity or spatial compactness is assumed.
-/

noncomputable section
open Set Filter Topology Gsqg.FlowSmooth Gsqg.FlowIntegral
open scoped NNReal BoundedContinuousFunction

namespace Gsqg.EarlyTransport
open EarlyKernel

abbrev Curve := Arc Point
abbrev Variation := Point →L[ℝ] Curve
abbrev Spatial := Point →L[ℝ] Point

section Fixed
variable {X : Type*} [NormedAddCommGroup X] {f g : X → X}

/-- The error in a prediction is controlled by its residual. -/
theorem residual (hf : ContractingWith (1/2) f) {x : X} (hx : f x = x) (y : X) :
    ‖x - y‖ ≤ 2 * ‖f y - y‖ := by
  rw [← dist_eq_norm, ← dist_eq_norm, dist_comm x, dist_comm (f y)]
  have h := hf.dist_le_of_fixedPoint y hx
  norm_num at h
  linarith

theorem fixed_diff (hf : ContractingWith (1/2) f) {x y : X}
    (hx : f x = x) (hy : g y = y) :
    ‖x - y‖ ≤ 2 * ‖f y - g y‖ := by
  rw [hy]
  exact residual hf hx y

theorem fixed_continuous {Z : Type*} [TopologicalSpace Z] {F : Z → X → X} {x : Z → X}
    (hf : ∀ z, ContractingWith (1/2) (F z)) (hc : ∀ q, Continuous fun z => F z q)
    (hx : ∀ z, F z (x z) = x z) : Continuous x := by
  rw [continuous_iff_continuousAt]
  intro z
  refine tendsto_iff_dist_tendsto_zero.mpr ?_
  have hl : Continuous fun w => ‖F w (x z) - F z (x z)‖ := ((hc (x z)).sub continuous_const).norm
  have hl' := (hl.const_mul 2).tendsto z
  refine squeeze_zero (fun _ => dist_nonneg)
    (fun w => (dist_eq_norm (x w) (x z)).le.trans (fixed_diff (hf w) (hx w) (hx z))) ?_
  simpa using hl'
end Fixed

variable {S K : ℝ} {u v : Domain S → Jet Point}

/-- A frozen field with a uniform short-time condition. -/
structure Frozen (S K : ℝ) (u : Domain S → Jet Point) : Prop extends Good K u where
  time : 0 ≤ S
  nonneg : 0 ≤ K
  small : S * K ≤ 1 / 8

/-- Physical time on a rescaled segment from t to the terminal time. -/
def clock (t : Icc (0 : ℝ) S) (r : UnitSeg) : Icc (0 : ℝ) S :=
  ⟨t.val + (S - t.val) * r.val,
    rescale_mem t.property (right_mem_Icc.mpr (t.property.1.trans t.property.2)) r.property⟩

theorem clock_cont : Continuous fun p : Icc (0 : ℝ) S × UnitSeg => clock p.1 p.2 := by
  unfold clock
  fun_prop

def prim (t : Icc (0:ℝ) S) : Curve →L[ℝ] Curve := (S - t.val) • J

theorem prim_bound (t : Icc (0:ℝ) S) : ‖prim t‖ ≤ S := by
  refine ContinuousLinearMap.opNorm_le_bound _ (t.property.1.trans t.property.2) (fun q => ?_)
  change ‖(S - t.val) • J q‖ ≤ S * ‖q‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr t.property.2)]
  exact mul_le_mul (sub_le_self _ t.property.1) ((J.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg q) norm_J)) (norm_nonneg _) (t.property.1.trans t.property.2)

theorem prim_cont : Continuous fun t : Icc (0:ℝ) S => prim t :=
  (continuous_const.sub continuous_subtypeVal).smul continuous_const

theorem constCurve_norm : ‖constCurve‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_)
  rw [one_mul]
  exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun _ => le_rfl

theorem along_norm (G : Arc Spatial) :
    ‖(applyAlong G : Curve →L[ℝ] Curve)‖ ≤ ‖G‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg G) (fun q => ?_)
  refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg G) (norm_nonneg q))).mpr ?_
  intro r
  exact ((G r).le_opNorm (q r)).trans
    (mul_le_mul (G.norm_coe_le_norm _) (q.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg G))

namespace Frozen

variable (h : Frozen S K u)

def value (t : Icc (0:ℝ) S) (q : Curve) : Curve :=
  ⟨fun r => (u (clock t r, q r)).1, h.cont.fst.comp
    ((clock_cont.comp (continuous_const.prodMk continuous_id)).prodMk q.continuous)⟩

def grad (t : Icc (0:ℝ) S) (q : Curve) : Arc Spatial :=
  ⟨fun r => (u (clock t r, q r)).2, h.cont.snd.comp
    ((clock_cont.comp (continuous_const.prodMk continuous_id)).prodMk q.continuous)⟩

def step (p : Domain S) (q : Curve) : Curve :=
  constCurve p.2 + prim p.1 (h.value p.1 q)

theorem value_lip (t : Icc (0:ℝ) S) (q q' : Curve) :
    ‖h.value t q - h.value t q'‖ ≤ K * ‖q - q'‖ := by
  refine (ContinuousMap.norm_le _ (mul_nonneg h.nonneg (norm_nonneg _))).mpr ?_
  intro r
  exact ((norm_fst_le _).trans (h.lip (clock t r) (q r) (q' r))).trans
    (mul_le_mul_of_nonneg_left ((q-q').norm_coe_le_norm r) h.nonneg)

theorem step_contraction (p : Domain S) : ContractingWith (1/2) (h.step p) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul (fun q q' => ?_)⟩
  rw [dist_eq_norm, dist_eq_norm, step, step, add_sub_add_left_eq_sub, ← map_sub]
  refine ((prim p.1).le_opNorm _).trans ?_
  refine (mul_le_mul (prim_bound _) (h.value_lip p.1 q q') (norm_nonneg _) h.time).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.small.trans (by norm_num)) (norm_nonneg _)

def path (p : Domain S) : Curve :=
  ContractingWith.fixedPoint (h.step p) (h.step_contraction p)

theorem path_eq (p : Domain S) : h.step p (h.path p) = h.path p :=
  (h.step_contraction p).fixedPoint_isFixedPt

theorem path_cont : Continuous h.path := by
  refine fixed_continuous h.step_contraction (fun q => ?_) h.path_eq
  have hq : Continuous fun p : Domain S => h.value p.1 q := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact h.cont.fst.comp
      ((clock_cont.comp (continuous_fst.fst.prodMk continuous_snd)).prodMk
        (q.continuous.comp continuous_snd))
  exact (constCurve.continuous.comp continuous_snd).add
    ((prim_cont.comp continuous_fst).clm_apply hq)

theorem grad_cont : Continuous fun p : Domain S => h.grad p.1 (h.path p) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact h.cont.snd.comp
    ((clock_cont.comp (continuous_fst.fst.prodMk continuous_snd)).prodMk
      ((h.path_cont.comp continuous_fst).eval continuous_snd))

theorem grad_bound (p : Domain S) : ‖h.grad p.1 (h.path p)‖ ≤ K := by
  refine (ContinuousMap.norm_le _ h.nonneg).mpr ?_
  intro r
  exact (norm_snd_le _).trans (h.bound _)

def linear (p : Domain S) : Curve →L[ℝ] Curve :=
  (prim p.1).comp (applyAlong (h.grad p.1 (h.path p)))

theorem linear_norm (p : Domain S) : ‖h.linear p‖ ≤ 1/2 :=
  ((prim p.1).opNorm_comp_le _).trans <|
    (mul_le_mul (prim_bound _) ((along_norm _).trans (h.grad_bound _))
      (norm_nonneg (applyAlong (h.grad p.1 (h.path p)))) h.time).trans (h.small.trans (by norm_num))

def vary (p : Domain S) (A : Variation) : Variation :=
  constCurve + (h.linear p).comp A

theorem vary_contraction (p : Domain S) : ContractingWith (1/2) (h.vary p) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul (fun A B => ?_)⟩
  rw [dist_eq_norm, dist_eq_norm, vary, vary, add_sub_add_left_eq_sub,
    ← ContinuousLinearMap.comp_sub]
  refine ((h.linear p).opNorm_comp_le _).trans ?_
  exact mul_le_mul_of_nonneg_right ((h.linear_norm p).trans (by norm_num)) (norm_nonneg _)

def tangent (p : Domain S) : Variation :=
  ContractingWith.fixedPoint (h.vary p) (h.vary_contraction p)

theorem tangent_eq (p : Domain S) : h.vary p (h.tangent p) = h.tangent p :=
  (h.vary_contraction p).fixedPoint_isFixedPt

theorem tangent_cont : Continuous h.tangent := by
  refine fixed_continuous h.vary_contraction (fun A => ?_) h.tangent_eq
  have hl : Continuous h.linear :=
    (prim_cont.comp continuous_fst).clm_comp (applyAlong.continuous.comp h.grad_cont)
  exact continuous_const.add (hl.clm_comp continuous_const)

theorem tangent_bound (p : Domain S) : ‖h.tangent p‖ ≤ 2 := by
  have he := residual (h.vary_contraction p) (h.tangent_eq p) 0
  simp only [vary, ContinuousLinearMap.comp_zero, add_zero, sub_zero] at he
  exact he.trans (by linarith only [constCurve_norm])

theorem path_lip (t : Icc (0:ℝ) S) (x y : Point) :
    ‖h.path (t,x) - h.path (t,y)‖ ≤ 2 * ‖x-y‖ := by
  refine (fixed_diff (h.step_contraction _) (h.path_eq _) (h.path_eq _)).trans ?_
  simp only [step, add_sub_add_right_eq_sub, ← map_sub]
  exact mul_le_mul_of_nonneg_left ((constCurve.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) constCurve_norm)) (by norm_num)

theorem path_diff (g : Frozen S K v) {ε : ℝ} (hε : 0 ≤ ε)
    (he : ∀ p, ‖u p - v p‖ ≤ ε) (p : Domain S) :
    ‖h.path p - g.path p‖ ≤ 2 * (S * ε) := by
  refine (fixed_diff (h.step_contraction _) (h.path_eq _) (g.path_eq _)).trans ?_
  rw [step, step, add_sub_add_left_eq_sub, ← map_sub]
  refine mul_le_mul_of_nonneg_left (((prim p.1).le_opNorm _).trans ?_) (by norm_num)
  refine mul_le_mul (prim_bound _) ((ContinuousMap.norm_le _ hε).mpr ?_) (norm_nonneg _) h.time
  intro r
  exact (norm_fst_le _).trans (he _)

theorem tangent_delta (g : Frozen S K v) (t : Icc (0:ℝ) S) (x y : Point) :
    ‖h.tangent (t,x) - g.tangent (t,y)‖ ≤
      4 * (S * ‖h.grad t (h.path (t,x)) - g.grad t (g.path (t,y))‖) := by
  refine (fixed_diff (h.vary_contraction _) (h.tangent_eq _) (g.tangent_eq _)).trans ?_
  simp only [vary, linear, add_sub_add_left_eq_sub, ← ContinuousLinearMap.sub_comp,
    ← ContinuousLinearMap.comp_sub, ← map_sub]
  let A := h.grad t (h.path (t,x)) - g.grad t (g.path (t,y))
  have hl : ‖(prim t).comp (applyAlong A)‖ ≤ S * ‖A‖ :=
    ((prim t).opNorm_comp_le _).trans
      (mul_le_mul (prim_bound t) (along_norm A) (norm_nonneg (applyAlong A)) h.time)
  have ha := ((prim t).comp (applyAlong A)).opNorm_comp_le (g.tangent (t,y))
  have hb := ha.trans (mul_le_mul hl (g.tangent_bound _) (norm_nonneg _) (by
    exact mul_nonneg h.time (norm_nonneg A)))
  exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by change 2 * (S * ‖A‖ * 2) = 4 * (S * ‖A‖); ring)

theorem tangent_lip (t : Icc (0:ℝ) S) (x y : Point) :
    ‖h.tangent (t,x) - h.tangent (t,y)‖ ≤ ‖x-y‖ := by
  have he : ‖h.grad t (h.path (t,x)) - h.grad t (h.path (t,y))‖ ≤ K * (2 * ‖x-y‖) := by
    refine (ContinuousMap.norm_le _ (mul_nonneg h.nonneg (by positivity))).mpr fun r => ?_
    exact ((norm_snd_le _).trans
      (h.lip (clock t r) (h.path (t,x) r) (h.path (t,y) r))).trans
      (mul_le_mul_of_nonneg_left (((h.path (t,x) - h.path (t,y)).norm_coe_le_norm r).trans
        (h.path_lip t x y)) h.nonneg)
  refine (h.tangent_delta h t x y).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he h.time) (by norm_num)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right h.small (norm_nonneg (x-y))]

theorem tangent_diff (g : Frozen S K v) {ε : ℝ} (hε : 0 ≤ ε)
    (he : ∀ p, ‖u p - v p‖ ≤ ε) (p : Domain S) :
    ‖h.tangent p - g.tangent p‖ ≤ 5 * (S * ε) := by
  have hb : ‖h.grad p.1 (h.path p) - g.grad p.1 (g.path p)‖ ≤ K * (2 * (S * ε)) + ε := by
    have hS := h.time
    have hK := h.nonneg
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun r => ?_
    refine (norm_snd_le (u (clock p.1 r, h.path p r) - v (clock p.1 r, g.path p r))).trans ?_
    refine (norm_sub_le_norm_sub_add_norm_sub _ (u (clock p.1 r, g.path p r)) _).trans ?_
    exact add_le_add ((h.lip _ _ _).trans
      (mul_le_mul_of_nonneg_left (((h.path p - g.path p).norm_coe_le_norm r).trans
        (h.path_diff g hε he p)) h.nonneg)) (he _)
  refine (h.tangent_delta g p.1 p.2 p.2).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb h.time) (by norm_num)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right h.small (mul_nonneg h.time hε)]

/-- The linear prediction for the spatial derivative has a second-order
residual. This estimate is uniform in the starting point on the plane. -/
theorem path_remainder (t : Icc (0:ℝ) S) (x y : Point) :
    ‖h.path (t,x) - h.path (t,y) - h.tangent (t,y) (x-y)‖ ≤ ‖x-y‖^2 := by
  let X := h.path (t,x)
  let Y := h.path (t,y)
  let F (q : Curve) := constCurve (x-y) + h.linear (t,y) q
  have hF : ContractingWith (1/2) F := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul (fun A B => ?_)⟩
    simp only [dist_eq_norm, F, add_sub_add_left_eq_sub, ← map_sub]
    exact ((h.linear (t,y)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((h.linear_norm _).trans (by norm_num)) (norm_nonneg _))
  have he : F (h.tangent (t,y) (x-y)) = h.tangent (t,y) (x-y) :=
    congrArg (fun A : Variation => A (x-y)) (h.tangent_eq (t,y))
  have hxy : X - Y = constCurve (x-y) + prim t (h.value t X - h.value t Y) := by
    rw [map_sub, map_sub, sub_add_sub_comm]
    exact congrArg₂ (· - ·) (h.path_eq (t,x)).symm (h.path_eq (t,y)).symm
  have hr : ‖h.value t X - h.value t Y - applyAlong (h.grad t Y) (X-Y)‖ ≤
      K * (2 * ‖x-y‖) ^ 2 := by
    refine (ContinuousMap.norm_le _ (mul_nonneg h.nonneg (sq_nonneg _))).mpr fun r => ?_
    exact (h.rem (clock t r) (X r) (Y r)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg (X r-Y r))
        (((X-Y).norm_coe_le_norm r).trans (h.path_lip t x y)) 2) h.nonneg)
  rw [norm_sub_rev]
  refine (residual hF he (X-Y)).trans ?_
  have hd : X-Y-F (X-Y) =
      prim t (h.value t X - h.value t Y) - prim t (applyAlong (h.grad t Y) (X-Y)) := by
    refine (congrArg (· - F (X-Y)) hxy).trans ?_
    exact add_sub_add_left_eq_sub _ _ _
  rw [norm_sub_rev, hd]
  rw [← map_sub]
  refine (mul_le_mul_of_nonneg_left (((prim t).le_opNorm _).trans
    (mul_le_mul (prim_bound _) hr (norm_nonneg _) h.time)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right h.small (sq_nonneg ‖x-y‖)]

def one : UnitSeg := ⟨1,right_mem_Icc.mpr zero_le_one⟩

def endpoint (p : Domain S) : Point := h.path p one

def endTangent (p : Domain S) : Spatial :=
  (ContinuousMap.evalCLM ℝ one).comp (h.tangent p)

theorem endTangent_bound (p : Domain S) : ‖h.endTangent p‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun z => ?_)
  exact ((h.tangent p z).norm_coe_le_norm one).trans
    (((h.tangent p).le_opNorm z).trans (mul_le_mul_of_nonneg_right (h.tangent_bound _) (norm_nonneg _)))

theorem endTangent_diff (g : Frozen S K v) (p q : Domain S) :
    ‖h.endTangent p - g.endTangent q‖ ≤ ‖h.tangent p - g.tangent q‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (h.tangent p - g.tangent q)) (fun z => ?_)
  exact (((h.tangent p - g.tangent q) z).norm_coe_le_norm one).trans
    ((h.tangent p - g.tangent q).le_opNorm z)

theorem endpoint_cont : Continuous h.endpoint := h.path_cont.eval continuous_const

theorem endTangent_cont : Continuous h.endTangent :=
  continuous_const.clm_comp h.tangent_cont

/-- The frozen solution with terminal value f and its spatial differential. -/
def carry (f : Point → Jet ℝ) (p : Domain S) : Jet ℝ :=
  ((f (h.endpoint p)).1, (f (h.endpoint p)).2.comp (h.endTangent p))

end Frozen

/-- Terminal values and derivatives on the full plane. -/
def Data (S M : ℝ) (f : Point → Jet ℝ) : Prop :=
  Good (S := S) M (fun p => f p.2)

namespace Frozen
variable (h : Frozen S K u) {M : ℝ} {f : Point → Jet ℝ}

theorem carry_delta (g : Frozen S K v) (hM : 0 ≤ M) (hf : Data S M f)
    (p q : Domain S) :
    ‖h.carry f p - g.carry f q‖ ≤
      2 * M * ‖h.path p - g.path q‖ + M * ‖h.tangent p - g.tangent q‖ := by
  let a := f (h.endpoint p)
  let b := f (g.endpoint q)
  have he : ‖a-b‖ ≤ M * ‖h.path p - g.path q‖ :=
    (hf.lip p.1 (h.endpoint p) (g.endpoint q)).trans
      (mul_le_mul_of_nonneg_left ((h.path p - g.path q).norm_coe_le_norm one) hM)
  have h₂ : ‖a.2-b.2‖ ≤ M * ‖h.path p - g.path q‖ := (norm_snd_le _).trans he
  have hb : ‖b.2‖ ≤ M := (norm_snd_le _).trans (hf.bound (q.1,g.endpoint q))
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · have h₁ := (norm_fst_le _).trans he
    change ‖(a-b).1‖ ≤ _
    linarith only [h₁, norm_nonneg (a-b).1, mul_nonneg hM (norm_nonneg (h.tangent p - g.tangent q))]
  · change ‖a.2.comp (h.endTangent p) - b.2.comp (g.endTangent q)‖ ≤ _
    refine (norm_sub_le_norm_sub_add_norm_sub _ (b.2.comp (h.endTangent p)) _).trans ?_
    rw [← ContinuousLinearMap.sub_comp, ← ContinuousLinearMap.comp_sub]
    refine add_le_add ?_ (((b.2).opNorm_comp_le _).trans
      (mul_le_mul hb (h.endTangent_diff g p q) (norm_nonneg _) hM))
    have hnorm := ((a.2-b.2).opNorm_comp_le _).trans
      (mul_le_mul h₂ (h.endTangent_bound p) (norm_nonneg _) (mul_nonneg hM (norm_nonneg _)))
    exact hnorm.trans_eq (by ring)

theorem carry_diff (g : Frozen S K v) (hM : 0 ≤ M) (hf : Data S M f)
    {ε : ℝ} (hε : 0 ≤ ε) (he : ∀ p, ‖u p - v p‖ ≤ ε) (p : Domain S) :
    ‖h.carry f p - g.carry f p‖ ≤ 9 * M * S * ε := by
  refine (h.carry_delta g hM hf p p).trans ?_
  exact (add_le_add (mul_le_mul_of_nonneg_left (h.path_diff g hε he p) (by positivity : 0 ≤ 2 * M))
    (mul_le_mul_of_nonneg_left (h.tangent_diff g hε he p) hM)).trans_eq (by ring)

theorem carry_good (hM : 0 ≤ M) (hf : Data S M f) : Good (16*M) (h.carry f) := by
  have t : Icc (0:ℝ) S := ⟨0,left_mem_Icc.mpr h.time⟩
  have hc : Continuous f := hf.cont.comp ((continuous_const (y := t)).prodMk continuous_id)
  refine ⟨(hc.fst.comp h.endpoint_cont).prodMk
    ((hc.snd.comp h.endpoint_cont).clm_comp h.endTangent_cont), ?_, ?_, ?_⟩
  · intro p
    have hb : ‖f (h.endpoint p)‖ ≤ M := hf.bound (t, h.endpoint p)
    rw [Prod.norm_def]
    refine max_le ((norm_fst_le (f (h.endpoint p))).trans (hb.trans (show M ≤ 16*M by linarith))) ?_
    exact ((f (h.endpoint p)).2.opNorm_comp_le (h.endTangent p)).trans
      ((mul_le_mul ((norm_snd_le _).trans hb) (h.endTangent_bound p) (norm_nonneg _) hM).trans
        (by linarith))
  · intro s x y
    refine (h.carry_delta h hM hf (s,x) (s,y)).trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_left (h.path_lip s x y) (by positivity))
      (mul_le_mul_of_nonneg_left (h.tangent_lip s x y) hM)).trans ?_
    linarith only [mul_nonneg hM (norm_nonneg (x-y))]
  · intro s x y
    let X := h.endpoint (s,x)
    let Y := h.endpoint (s,y)
    let A := h.endTangent (s,y)
    let L := (f Y).2
    have hXY : ‖X-Y‖ ≤ 2 * ‖x-y‖ :=
      ((h.path (s,x)-h.path (s,y)).norm_coe_le_norm one).trans (h.path_lip s x y)
    have hR : ‖X-Y-A (x-y)‖ ≤ ‖x-y‖^2 :=
      ((h.path (s,x)-h.path (s,y)-h.tangent (s,y) (x-y)).norm_coe_le_norm one).trans
        (h.path_remainder s x y)
    have hl : ‖L‖ ≤ M := (norm_snd_le _).trans (hf.bound (s,Y))
    change ‖(f X).1 - (f Y).1 - L (A (x-y))‖ ≤ _
    rw [show (f X).1 - (f Y).1 - L (A (x-y)) =
          (f X).1 - (f Y).1 - L (X-Y) + L (X-Y-A (x-y)) by rw [map_sub L (X-Y)]; abel]
    refine (norm_add_le _ _).trans ?_
    have h₁ := (hf.rem s X Y).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hXY 2) hM)
    have h₂ := (L.le_opNorm _).trans (mul_le_mul hl hR (norm_nonneg _) hM)
    exact (add_le_add h₁ h₂).trans (by linarith only [mul_nonneg hM (sq_nonneg ‖x-y‖)])

end Frozen
/-- The Picard ball is a closed subset of the space of jointly continuous
bounded jets, with the uniform C¹ distance. -/
def ball (S M : ℝ) : Set (Domain S →ᵇ Jet ℝ) := {w | Good (16*M) w}

theorem ball_closed (S M : ℝ) : IsClosed (ball S M) := by
  refine isClosed_iff_forall_filter.mpr ?_
  intro z F _ hF hz
  have he : ∀ᶠ w : (Domain S →ᵇ Jet ℝ) in F, Good (16*M) w := le_principal_iff.mp hF
  have hv (p : Domain S) : Tendsto (fun w : Domain S →ᵇ Jet ℝ => w p) F (𝓝 (z p)) :=
    (continuous_eval_const p).continuousAt.mono_left hz
  refine ⟨z.continuous, ?_, ?_, ?_⟩
  · intro p
    exact le_of_tendsto (hv p).norm (he.mono fun _ hw => hw.bound p)
  · intro t x y
    exact le_of_tendsto ((hv (t,x)).sub (hv (t,y))).norm (he.mono fun _ hw => hw.lip t x y)
  · intro t x y
    have hc : Continuous (fun w : Domain S →ᵇ Jet ℝ => (w (t,y)).2 (x-y)) :=
      (continuous_eval_const _).snd.clm_apply continuous_const
    exact le_of_tendsto (((hv (t,x)).fst_nhds.sub (hv (t,y)).fst_nhds).sub
      (hc.continuousAt.mono_left hz)).norm
        (he.mono fun _ hw => hw.rem t x y)

def pack {M : ℝ} {w : Domain S → Jet ℝ} (hw : Good (16*M) w) : ball S M :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup w hw.cont _ hw.bound, hw⟩

variable {M : ℝ} {k : Icc (0 : ℝ) S → Point → Point} {ext : Domain S → Jet Point}
  {f : Point → Jet ℝ}

/-- All time restrictions and data bounds for this local construction.
A common M bounds the kernel L¹ norm, the exterior field and the datum. -/
structure Input (S M : ℝ) (k : Icc (0 : ℝ) S → Point → Point)
    (ext : Domain S → Jet Point) (f : Point → Jet ℝ) : Prop where
  time : 0 ≤ S
  size : 1 ≤ M
  small : S * (17*M*M) ≤ 1/8
  kernel : GoodKernel M k
  outer : Good M ext
  data : Data S M f

namespace Input

variable (h : Input S M k ext f)
include h

theorem nonneg : 0 ≤ M := zero_le_one.trans h.size

def seed : ball S M := pack (Good.mono h.data (by linarith [h.size]))

theorem freeze (w : ball S M) : Frozen S (17*M*M) (U k ext w.val) :=
  ⟨good_U h.size h.kernel h.outer w.val w.property, h.time,
    mul_nonneg (mul_nonneg (by norm_num) h.nonneg) h.nonneg, h.small⟩

def update (w : ball S M) : ball S M :=
  pack ((h.freeze w).carry_good h.nonneg h.data)

theorem update_contraction : ContractingWith (1/2) h.update := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul (fun w z => ?_)⟩
  let ε := dist w z
  have hε : 0 ≤ ε := dist_nonneg
  have he (p : Domain S) : ‖w.val p - z.val p‖ ≤ ε := by
    rw [← dist_eq_norm]
    exact BoundedContinuousFunction.dist_coe_le_dist p
  have hu := lip_U (ext := ext) h.kernel w.val z.val w.property z.property ε hε he
  change dist (h.update w).val (h.update z).val ≤ _ * ε
  refine (BoundedContinuousFunction.dist_le (mul_nonneg (NNReal.coe_nonneg _) hε)).mpr ?_
  intro p
  rw [dist_eq_norm]
  refine ((h.freeze w).carry_diff (h.freeze z) h.nonneg h.data
    (mul_nonneg h.nonneg hε) hu p).trans ?_
  norm_num
  have hm := mul_nonneg h.time (sq_nonneg M)
  have hb : 9 * M * S * M ≤ 1/2 := by linarith only [h.small, hm]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hb hε

/-- Starting from the constant-in-time terminal jet, the frozen iterations
converge uniformly in both value and derivative on the whole plane. -/
theorem iterate_limit : ∃ w : ball S M, h.update w = w ∧
    Tendsto (fun n : ℕ => h.update^[n] h.seed) atTop (𝓝 w) ∧
    ∀ n : ℕ, dist (h.update^[n] h.seed) w ≤
      dist h.seed (h.update h.seed) * (1/2 : ℝ)^n / (1 - 1/2) := by
  have : Nonempty (ball S M) := ⟨h.seed⟩
  have : IsClosed (ball S M) := ball_closed S M
  refine ⟨_, h.update_contraction.fixedPoint_isFixedPt,
    h.update_contraction.tendsto_iterate_fixedPoint h.seed, fun n => ?_⟩
  simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
    h.update_contraction.apriori_dist_iterate_fixedPoint_le h.seed n

end Input
open Transport

/-- Read a field as a total function. The off-slab values have no role
in the within derivatives or in the integral equations. -/
def read {E : Type} [Zero E] (w : Domain S → E) (r : ℝ) (x : Point) : E :=
  if hr : r ∈ Icc 0 S then w (⟨r,hr⟩,x) else 0

theorem read_at {E : Type} [Zero E] (w : Domain S → E) (t : Icc (0:ℝ) S) (x : Point) :
    read w t x = w (t,x) := by
  rw [read, dite_eq_left t.property]

theorem read_cont {E : Type} [Zero E] [TopologicalSpace E] {w : Domain S → E}
    (hc : Continuous w) (x : Point) : ContinuousOn (fun r => read w r x) (Icc 0 S) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have he : ((Icc 0 S).domRestrict (fun r => read w r x)) = fun t : Icc (0:ℝ) S => w (t,x) :=
    funext fun t => read_at w t x
  rw [he]
  exact hc.comp (continuous_id.prodMk continuous_const)

def field {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (w : Domain S → Jet E) :=
  read (fun p => (w p).1)

theorem field_at {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : Domain S → Jet E) (t : Icc (0:ℝ) S) :
    field w t = fun x => (w (t,x)).1 := funext fun x => read_at _ t x

namespace Frozen
variable (h : Frozen S K u)

include h in
/-- Whole-plane characteristics exist also for arbitrary nonperiodic
frozen fields, since their speed and Lipschitz constant are globally bounded. -/
theorem trajectory (t : Icc (0:ℝ) S) (x : Point) :
    ∃ X, Trajectory S (field u) X ∧ X t = x := by
  let L := K.toNNReal
  have hL : (L:ℝ) = K := Real.coe_toNNReal K h.nonneg
  have hp : IsPicardLindelof (field u) t x (L * S.toNNReal) 0 L L := by
    refine ⟨?_, fun z _ => read_cont h.cont.fst z, ?_, ?_⟩
    · intro r hr
      apply LipschitzWith.lipschitzOnWith
      apply LipschitzWith.of_dist_le_mul
      intro y z
      rw [dist_eq_norm, dist_eq_norm, hL, show field u r = _ from field_at u ⟨r,hr⟩]
      exact (norm_fst_le _).trans (h.lip ⟨r,hr⟩ y z)
    · intro r hr z _
      rw [hL, show field u r = _ from field_at u ⟨r,hr⟩]
      exact (norm_fst_le _).trans (h.bound _)
    · rw [NNReal.coe_mul, Real.coe_toNNReal S h.time, NNReal.coe_zero, sub_zero, sub_zero]
      exact mul_le_mul_of_nonneg_left
        (max_le (sub_le_self _ t.property.1) t.property.2) L.coe_nonneg
  obtain ⟨Z,hZ,hZ'⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨Z,hZ',hZ⟩

/-- A genuine trajectory, even at a starting time on a face of the slab,
is the fixed curve constructed by the rescaled Volterra operator. -/
theorem trace_endpoint {X : ℝ → Point} (hX : Trajectory S (field u) X)
    (t : Icc (0:ℝ) S) : h.endpoint (t, X t) = X S := by
  let τ (r : ℝ) := t.val + (S-t.val) * r
  have hτ : MapsTo τ UnitSeg (Icc 0 S) :=
    rescale_mem t.property (right_mem_Icc.mpr h.time)
  let q : Curve := ⟨fun r => X (τ r), (HasDerivWithinAt.continuousOn hX).comp_continuous
    (continuous_const.add (continuous_const.mul continuous_subtypeVal))
    (fun r => hτ r.property)⟩
  let b : Curve := (S-t.val) • h.value t q
  have hd (r : ℝ) (hr : r ∈ UnitSeg) :
      HasDerivWithinAt (X ∘ τ) (b ⟨r,hr⟩) UnitSeg r := by
    have ht : HasDerivWithinAt τ (S - t.val) UnitSeg r := by
      simpa only [mul_one] using!
        ((hasDerivWithinAt_id r UnitSeg).const_mul (S - t.val)).const_add t.val
    have hv := (hX _ (hτ hr)).scomp r ht hτ
    rw [show field u (τ r) = _ from field_at u (clock t ⟨r,hr⟩)] at hv
    exact hv
  have hq : h.step (t,X t) q = q := by
    apply ContinuousMap.ext
    intro r
    have hprim : prim t (h.value t q) = J b := (J.map_smul (S-t.val) (h.value t q)).symm
    change X t + prim t (h.value t q) r = X (τ r)
    rw [hprim, J_trajectory _ (X ∘ τ) hd]
    simp only [Function.comp_apply, τ, mul_zero, add_zero, add_sub_cancel]
  have he : q = h.path (t,X t) := (h.step_contraction _).fixedPoint_unique hq
  rw [endpoint, ← he]
  change X (t.val + (S-t.val) * 1) = _
  simp

theorem terminal (x : Point) : h.endpoint (⟨S,right_mem_Icc.mpr h.time⟩,x) = x := by
  let t : Icc (0:ℝ) S := ⟨S,right_mem_Icc.mpr h.time⟩
  obtain ⟨X,hX,he⟩ := h.trajectory t x
  have hw := h.trace_endpoint hX t
  change h.endpoint (t,x) = x
  rw [← he]
  exact hw

end Frozen

/-- The difference between evaluation at a fixed point and along a trajectory
through the test point. The gradient is only assumed jointly continuous
in time and space. Its time derivative is never taken. -/
theorem trajectory_shift {w : Domain S → Jet ℝ} (hw : Good M w)
    {X : ℝ → Point} (hX : Trajectory S (field u) X)
    (t : Icc (0:ℝ) S) :
    HasDerivWithinAt (fun r => field w r (X t) - field w r (X r))
      (-(fderiv ℝ (field w t) (X t) (field u t (X t)))) (Icc 0 S) t := by
  let L := 𝓝[Icc 0 S \ {t.val}] t.val
  let A : ℝ → Point →L[ℝ] ℝ := fun s => read (fun p => (w p).2) s (X t)
  let g := fun r => field w r (X t) - field w r (X r)
  have hX' := hX t t.property
  have hx : Tendsto (slope X t.val) L (𝓝 (field u t (X t))) :=
    hasDerivWithinAt_iff_tendsto_slope.mp hX'
  have hl : L ≤ 𝓝[Icc 0 S] t.val := nhdsWithin_mono _ sdiff_subset
  have hA : Tendsto A L (𝓝 (w (t,X t)).2) := by
    rw [← read_at (fun p => (w p).2) t (X t)]
    exact ((read_cont hw.cont.snd (X t) _ t.property).mono_left hl)
  have hh : Continuous (fun p : (Point →L[ℝ] ℝ) × Point => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have ht : Tendsto (fun s => A s (slope X t s)) L
      (𝓝 ((w (t,X t)).2 (field u t (X t)))) :=
    (hh.tendsto _).comp (hA.prodMk_nhds hx)
  have hdel : Tendsto (fun s => ‖X s - X t‖) L (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (hX'.continuousWithinAt.mono_left hl)
  have herror : Tendsto (fun s => slope g t s + A s (slope X t s)) L (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim := ((hx.norm.const_mul M).mul hdel)
    rw [mul_zero] at hlim
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [hl self_mem_nhdsWithin] with r hr
    let s : Icc (0:ℝ) S := ⟨r,hr⟩
    change ‖slope g t s + A s (slope X t s)‖ ≤ M * ‖slope X t s‖ * ‖X s - X t‖
    rw [slope_def_module, slope_def_module, map_smul, ← smul_add, norm_smul, norm_smul]
    have he : g s - g t + A s (X s - X t) =
        -((w (s,X s)).1 - (w (s,X t)).1 - (w (s,X t)).2 (X s-X t)) := by
      unfold g A
      rw [field_at _ s, field_at _ t, read_at _ s]
      abel
    rw [he, norm_neg]
    exact (mul_le_mul_of_nonneg_left (hw.rem s (X s) (X t)) (norm_nonneg _)).trans_eq (by ring)
  rw [hasDerivWithinAt_iff_tendsto_slope, field_at w t, (hw.hasFDerivAt t (X t)).fderiv]
  simpa only [Pi.sub_apply, add_sub_cancel_right, zero_sub] using herror.sub ht

/-- The closed-interval, terminal-value transport equation. -/
def Equation (w : Domain S → Jet ℝ) (u : Domain S → Jet Point) : Prop :=
  ∀ t : Icc (0:ℝ) S, ∀ x, HasDerivWithinAt (fun r => field w r x)
    (-(fderiv ℝ (field w t) x (field u t x))) (Icc 0 S) t

/-- Constancy on trajectories implies the equation, including at the faces. -/
theorem transport_of_trace {w : Domain S → Jet ℝ} (hw : Good M w)
    (h : Frozen S K u)
    (hc : ∀ X, Trajectory S (field u) X → ∀ s : Icc (0:ℝ) S,
      field w s (X s) = field w S (X S)) : Equation w u := by
  intro t x
  obtain ⟨X,hX,rfl⟩ := h.trajectory t x
  have hd := (trajectory_shift hw hX t).add_const (field w S (X S))
  refine hd.congr_of_mem ?_ t.property
  intro r hr
  change field w r (X t) = field w r (X t) - field w r (X r) + field w S (X S)
  rw [show field w r (X r) = _ from hc X hX ⟨r,hr⟩, sub_add_cancel]

/-- Conversely, the equation preserves values along each characteristic.
Only one continuous spatial derivative with a Lipschitz bound is used. -/
theorem trace_of_transport {w : Domain S → Jet ℝ} (hw : Good M w)
    (he : Equation w u) {X : ℝ → Point} (hX : Trajectory S (field u) X)
    (t : Icc (0:ℝ) S) : field w t (X t) = field w S (X S) := by
  have hd (r : ℝ) (hr : r ∈ Icc 0 S) :
      HasDerivWithinAt (fun s => field w s (X s)) 0 (Icc 0 S) r := by
    have hh := (he ⟨r,hr⟩ (X r)).sub (trajectory_shift hw hX ⟨r,hr⟩)
    simpa only [Pi.sub_def, sub_sub_cancel, sub_self] using hh
  have heq := (convex_Icc (0:ℝ) S).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := 0) hd (by simp) (right_mem_Icc.mpr (t.property.1.trans t.property.2)) t.property
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using heq

theorem Frozen.carry_equation (h : Frozen S K u) (hM : 0 ≤ M) (hf : Data S M f) :
    Equation (h.carry f) u := by
  apply transport_of_trace (h.carry_good hM hf) h
  intro X hX s
  rw [field_at _ s, show field _ S = _ from field_at (h.carry f) ⟨S,right_mem_Icc.mpr h.time⟩]
  simp only [Frozen.carry, h.trace_endpoint hX s, h.terminal]

/-- Equality of scalar values on a slice identifies both components,
including the derivatives. -/
theorem jets_eq {w z : Domain S → Jet ℝ} {A B : ℝ} (hw : Good A w) (hz : Good B z)
    (t : Icc (0:ℝ) S) (he : ∀ x, (w (t,x)).1 = (z (t,x)).1) (x : Point) :
    w (t,x) = z (t,x) := by
  refine Prod.ext (he x) ?_
  have h := hw.hasFDerivAt t x
  rw [show (fun y => (w (t,y)).1) = (fun y => (z (t,y)).1) from funext he] at h
  exact h.unique (hz.hasFDerivAt t x)

theorem Frozen.carry_terminal (h : Frozen S K u) (hM : 0 ≤ M) (hf : Data S M f) (x : Point) :
    h.carry f (⟨S,right_mem_Icc.mpr h.time⟩,x) = f x := by
  exact jets_eq (h.carry_good hM hf) hf ⟨S,right_mem_Icc.mpr h.time⟩
    (fun y => by simp [carry, h.terminal]) x

theorem Frozen.eq_carry (h : Frozen S K u) (hM : 0 ≤ M) (hf : Data S M f)
    {w : Domain S → Jet ℝ} {R : ℝ} (hw : Good R w) (he : Equation w u)
    (ht : ∀ x, (w (⟨S,right_mem_Icc.mpr h.time⟩,x)).1 = (f x).1) :
    w = h.carry f := by
  funext p
  apply jets_eq hw (h.carry_good hM hf) p.1 _ p.2
  intro x
  obtain ⟨X,hX,rfl⟩ := h.trajectory p.1 x
  have hh := trace_of_transport hw he hX p.1
  rw [field_at _ p.1, show field _ S = _ from field_at w ⟨S,right_mem_Icc.mpr h.time⟩] at hh
  exact hh.trans ((ht (X S)).trans (congrArg (fun y => (f y).1) (h.trace_endpoint hX p.1).symm))

namespace Input
variable (h : Input S M k ext f)

/-- Nonlinear terminal-value problem with the actual L¹ convolution
velocity from the early change of coordinates, with pointwise transport
and a genuine spatial derivative up to each time endpoint. -/
theorem exists_unique : ∃! w : Domain S → Jet ℝ,
    Good (16*M) w ∧ (∀ x, w (⟨S,right_mem_Icc.mpr h.time⟩,x) = f x) ∧
    Equation w (U k ext w) := by
  obtain ⟨z,hz,_,_⟩ := h.iterate_limit
  have he : (h.freeze z).carry f = ⇑z.val :=
    congrArg (fun q : ball S M => ⇑q.val) hz
  have ht := (h.freeze z).carry_terminal h.nonneg h.data
  have hq := (h.freeze z).carry_equation h.nonneg h.data
  rw [he] at ht hq
  refine ⟨z.val, ⟨z.property,ht,hq⟩, ?_⟩
  rintro w ⟨hw,hf,hwe⟩
  let y := pack hw
  have hy : h.update y = y := by
    apply Subtype.ext
    apply BoundedContinuousFunction.ext
    intro p
    exact congrFun ((h.freeze y).eq_carry h.nonneg h.data hw hwe
      (fun x => congrArg Prod.fst (hf x))).symm p
  exact congrArg (fun q : ball S M => ⇑q.val)
    (h.update_contraction.fixedPoint_unique' hy hz)

end Input
end Gsqg.EarlyTransport

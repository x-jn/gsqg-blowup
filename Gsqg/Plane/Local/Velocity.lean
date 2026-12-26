module

public import Gsqg.Plane.Local.Regularity
public import Gsqg.Plane.Local.Kernel
public import Gsqg.Plane.Local.Words
public import Gsqg.Plane.Exterior.TimeMeasure
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# Differentiating the planar velocity on a closed slab

A shift in the observation point translates the scalar inside the convolution.
The uniform weighted Taylor estimate transfers the whole first differential
to the scalar, including at both endpoints of time. Iteration yields all
spatial words and the joint time-space regularity of the velocity.
-/

@[expose] public section

noncomputable section
open Set Filter Metric Module
open scoped ContDiff Topology

namespace Gsqg.Plane.Local

variable {α S : ℝ} {n : ℕ} {f b c d : Z → ℝ} {p q : Z}

private def shift (p q : Z) (y : Point) : Z := (q.1, y + (q.2 - p.2))

private theorem shift_mem (p : Z) (hq : q ∈ Slab S) (y : Point) :
    shift p q y ∈ Slab S := ⟨hq.1,trivial⟩

private theorem shift_sub (p q : Z) (y : Point) :
    shift p q y - (p.1,y) = q - p := by
  refine Prod.ext rfl ?_
  change y + (q.2 - p.2) - y = q.2 - p.2
  abel

private theorem shift_dist (p q : Z) (y : Point) :
    dist (shift p q y) (p.1,y) = dist q p := by
  rw [dist_eq_norm, shift_sub, ← dist_eq_norm]

private theorem shift_input (hf : R0 S true f) (p : Z) (hq : q ∈ Slab S) :
    BddInput (fun y => f (shift p q y)) :=
  (hf.input hq.1).translate _

private theorem K_shift (α : ℝ) (f : Z → ℝ) (p q : Z) :
    K α (fun y => f (shift p q y)) p.2 = KV α f q := by
  have h := K_translate α (fun x => f (q.1,x)) (q.2 - p.2) p.2
  rw [show p.2 + (q.2 - p.2) = q.2 by abel] at h
  exact h

/-- The convolution maps a rapid continuous path to a jointly continuous,
uniformly bounded velocity on the entire slab. -/
theorem R0.kv (hf : R0 S true f) (ha : 0 < α) (hb : α < 1) :
    R0 S false (KV α f) := by
  obtain ⟨C,hC,hbnd⟩ := K_bound ha hb
  have hC' : 0 < C := zero_lt_one.trans_le hC
  constructor
  · rw [Metric.continuousOn_iff]
    intro p hp ε hε
    let η := (ε / 2) / C
    have hη : 0 < η := by unfold η; positivity
    obtain ⟨δ,hδ,hsmall⟩ := hf.uniform 2 hη
    refine ⟨δ,hδ,fun q hq hqp => ?_⟩
    let a : Field := fun y => f (shift p q y)
    let b : Field := fun y => f (p.1,y)
    have h₁ : BddInput a := shift_input hf p hq
    have h₂ : BddInput b := hf.input hp.1
    have he : ∀ y, W 2 y * |(a-b) y| ≤ η := by
      intro y
      exact hsmall (p.1,y) ⟨hp.1,trivial⟩ _ (shift_mem p hq y)
        ((shift_dist p q y).trans_lt hqp)
    have h := hbnd (a-b) η (h₁.sub h₂).1 hη.le he p.2
    rw [K_sub ha hb h₁ h₂, Pi.sub_apply, K_shift α f p q] at h
    rw [dist_eq_norm]
    refine h.trans_lt ?_
    unfold η
    rw [mul_div_cancel₀ _ hC'.ne']
    exact half_lt_self hε
  · intro k hk
    have hk0 : k = 0 := hk.resolve_left (by decide)
    subst k
    obtain ⟨M,hM,hm⟩ := hf.2 2 (.inl rfl)
    refine ⟨C * M, by positivity, fun p hp => ?_⟩
    rw [W_zero, one_mul]
    exact hbnd _ M (hf.slice hp.1) hM (fun y => hm (p.1,y) ⟨hp.1,trivial⟩) _

private theorem K_assembled (ha : 0 < α) (hu : α < 1)
    (hb : R0 S true b) (hc : R0 S true c) (hd : R0 S true d)
    (hp : p ∈ Slab S) (z : Z) :
    BddInput (fun y => assemble (b (p.1,y)) (c (p.1,y)) (d (p.1,y)) z) ∧
    K α (fun y => assemble (b (p.1,y)) (c (p.1,y)) (d (p.1,y)) z) p.2 =
      assemble (KV α b p) (KV α c p) (KV α d p) z := by
  let B : Field := fun y => b (p.1,y)
  let C : Field := fun y => c (p.1,y)
  let D : Field := fun y => d (p.1,y)
  have hb' : BddInput B := hb.input hp.1
  have hc' : BddInput C := hc.input hp.1
  have hd' : BddInput D := hd.input hp.1
  have hbc := (hb'.smul z.1).add (hc'.smul z.2.1)
  refine ⟨hbc.add (hd'.smul z.2.2), ?_⟩
  change K α (z.1 • B + z.2.1 • C + z.2.2 • D) p.2 = _
  rw [K_add ha hu hbc (hd'.smul _), K_add ha hu (hb'.smul _) (hc'.smul _),
    K_smul ha hu hb', K_smul ha hu hc', K_smul ha hu hd']
  rfl

/-- Full first derivative of the velocity on the closed slab. The derivative
of the singular kernel never occurs in the integral. -/
theorem R0.kv_deriv (hf : R0 S true f) (ha : 0 < α) (hu : α < 1)
    (hb : R0 S true b) (hc : R0 S true c) (hd : R0 S true d)
    (hg : ∀ z ∈ Slab S, HasFDerivWithinAt f (assemble (b z) (c z) (d z)) (Slab S) z)
    (p : Z) (hp : p ∈ Slab S) :
    HasFDerivWithinAt (KV α f) (assemble (KV α b p) (KV α c p) (KV α d p)) (Slab S) p := by
  obtain ⟨C,hC,hbnd⟩ := K_bound ha hu
  have hC' : 0 < C := zero_lt_one.trans_le hC
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ,hδ,hsmall⟩ := (hb.assembled hc hd).taylor hg 2 (div_pos hε hC')
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p hδ)]
    with q hq hqp
  let a : Field := fun y => f (shift p q y)
  let a₀ : Field := fun y => f (p.1,y)
  let da : Field := fun y => assemble (b (p.1,y)) (c (p.1,y)) (d (p.1,y)) (q-p)
  have h₁ : BddInput a := shift_input hf p hq
  have h₂ : BddInput a₀ := hf.input hp.1
  obtain ⟨h₃,h₄⟩ := K_assembled ha hu hb hc hd hp (q-p)
  have hb' : ∀ y, W 2 y * |(a - a₀ - da) y| ≤ ε / C * ‖q-p‖ := by
    intro y
    have h := hsmall (p.1,y) ⟨hp.1,trivial⟩ _ (shift_mem p hq y)
      ((shift_dist p q y).trans_lt (mem_ball.mp hqp))
    rw [shift_sub] at h
    exact h
  have h := hbnd (a-a₀-da) (ε / C * ‖q-p‖) ((h₁.sub h₂).sub h₃).1 (by positivity) hb' p.2
  rw [K_sub ha hu (h₁.sub h₂) h₃, K_sub ha hu h₁ h₂, Pi.sub_apply, Pi.sub_apply,
    K_shift α f p q, h₄, ← mul_assoc, mul_div_cancel₀ _ hC'.ne'] at h
  exact h

/-- The weighted scalar coefficients furnish bounded velocity coefficients
for every prescribed order of joint differentiability. -/
theorem Reg.kv (hf : Reg S true n f) (ha : 0 < α) (hu : α < 1) :
    Reg S false n (KV α f) := by
  induction n generalizing f with
  | zero => exact hf.base.kv ha hu
  | succ n ih =>
    obtain ⟨h₀,b,c,d,hb,hc,hd,hg⟩ := hf
    exact ⟨h₀.kv ha hu, _, _, _, ih hb, ih hc, ih hd,
      h₀.kv_deriv ha hu hb.base hc.base hd.base hg⟩

section Spatial

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {g : Z → F} {D : Z →L[ℝ] F} {t : ℝ} {x : Point}

private theorem slice_deriv (ht : t ∈ Icc 0 S)
    (hd : HasFDerivWithinAt g D (Slab S) (t,x)) (v : Point) :
    fderiv ℝ (fun y => g (t,y)) x v = D (0,v) := by
  have hp : HasFDerivAt (fun y => g (t,y))
      (D.comp ((0 : Point →L[ℝ] ℝ).prod (.id ℝ Point))) x :=
    hd.comp_hasFDerivAt x
      ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x))
      (Eventually.of_forall fun _ => ⟨ht,trivial⟩)
  rw [hp.fderiv]
  rfl

/-- A spatial directional derivative uses one order of joint regularity. -/
theorem Reg.directional {r : Bool} (hg : Reg S r (n+1) g) (v : Point) :
    Reg S r n (fun p => fderiv ℝ (fun y => g (p.1,y)) p.2 v) := by
  obtain ⟨_,_,_,_,_,hc,hd,hg'⟩ := hg
  refine ((hc.post (v.1 • ContinuousLinearMap.id ℝ F)).add
    (hd.post (v.2 • ContinuousLinearMap.id ℝ F))).congr ?_
  intro p hp
  change fderiv ℝ (fun y => g (p.1,y)) p.2 v = _
  rw [slice_deriv hp.1 (hg' p hp), assemble_apply]
  change (0 : ℝ) • _ + _ + _ = _
  rw [zero_smul, zero_add]
  rfl

/-- Directional derivatives commute with `K` in the closed slab, for scalar
coefficients with one rapidly decreasing derivative. -/
theorem Reg.k_directional (hf : Reg S true 1 f) (ha : 0 < α) (hu : α < 1)
    (ht : t ∈ Icc 0 S) (v : Point) :
    (fun x => fderiv ℝ (K α (fun y => f (t,y))) x v) =
      K α (fun x => fderiv ℝ (fun y => f (t,y)) x v) := by
  obtain ⟨h₀,b,c,d,hb,hc,hd,hg⟩ := hf
  have he : (fun x => fderiv ℝ (fun y => f (t,y)) x v) =
      (fun x => assemble (b (t,x)) (c (t,x)) (d (t,x)) (0,v)) :=
    funext fun x => slice_deriv ht (hg (t,x) ⟨ht,trivial⟩) v
  rw [he]
  funext x
  have hv := h₀.kv_deriv ha hu hb.base hc.base hd.base hg (t,x) ⟨ht,trivial⟩
  exact (slice_deriv ht hv v).trans
    (K_assembled ha hu hb.base hc.base hd.base (p := (t,x)) ⟨ht,trivial⟩ (0,v)).2.symm

end Spatial

/-- All spatial words remain rapid at every order of joint regularity. -/
theorem reg_jet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : Bool} {a : ℝ → Point → F} (h : ∀ n, Reg S r n a.uncurry)
    (p : Word) : ∀ n, Reg S r n (J p a).uncurry := by
  induction p with
  | nil => exact h
  | cons i p ih =>
    intro n
    exact (ih (n+1)).directional (Basis.finTwoProd ℝ i)

/-- Spatial velocity jets can be estimated using the very same weighted
zeroth-order estimate as the original convolution. -/
theorem jet_KV (ha : 0 < α) (hu : α < 1) {a : Path}
    (h : ∀ n, Reg S true n a.uncurry) (p : Word) {t : ℝ} (ht : t ∈ Icc 0 S) :
    MixedDeriv.jet p (K α (a t)) = K α (MixedDeriv.jet p (a t)) := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    rw [MixedDeriv.jet_cons, ih]
    exact (reg_jet h p 1).k_directional ha hu ht (Basis.finTwoProd ℝ i)

/-- Convergence in the second weight implies uniform convergence of the
velocity, without taking any spatial derivative. -/
theorem kv_limit (ha : 0 < α) (hu : α < 1) {a : ℕ → Z → ℝ} {f : Z → ℝ}
    (hA : TendstoUniformlyOn (fun i z => W 2 z.2 * a i z)
      (fun z => W 2 z.2 * f z) atTop (Slab S))
    (ha0 : ∀ i, R0 S true (a i)) (hf : R0 S true f) :
    TendstoUniformlyOn (fun i => KV α (a i)) (KV α f) atTop (Slab S) := by
  obtain ⟨C,hC,hbnd⟩ := K_bound ha hu
  have hC' : 0 < C := zero_lt_one.trans_le hC
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  let η := (ε / 2) / C
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hA η hη] with i hi
  intro p hp
  let A : Field := fun y => a i (p.1,y)
  let B : Field := fun y => f (p.1,y)
  have h₁ : BddInput A := (ha0 i).input hp.1
  have h₂ : BddInput B := hf.input hp.1
  have he : ∀ y, W 2 y * |(B - A) y| ≤ η := by
    intro y
    have h := hi (p.1,y) ⟨hp.1,trivial⟩
    change dist (W 2 y * B y) (W 2 y * A y) < η at h
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (W_nonneg _ _)] at h
    exact h.le
  have h := hbnd (B - A) η (h₂.sub h₁).1 hη.le he p.2
  rw [K_sub ha hu h₂ h₁, Pi.sub_apply] at h
  rw [dist_eq_norm]
  refine h.trans_lt ?_
  unfold η
  rw [mul_div_cancel₀ _ hC'.ne']
  exact half_lt_self hε

/-- Static smooth data with all weighted spatial bounds satisfy the joint
recursion. Their time coefficients vanish, including at the slab faces. -/
theorem reg_static (S : ℝ) {a : Field} (ha : ContDiff ℝ ∞ a)
    (hb : ∀ k m, ∃ M : ℝ, 0 ≤ M ∧ AtMost k m a M)
    (p : Word) (n : ℕ) : Reg S true n (fun z => MixedDeriv.jet p a z.2) := by
  have hbase (w : Word) : R0 S true (fun z => MixedDeriv.jet w a z.2) := by
    refine ⟨((MixedDeriv.jet_smooth ha w).continuous.comp continuous_snd).continuousOn,
      fun k _ => ?_⟩
    obtain ⟨M,hM,hm⟩ := hb k w.length
    exact ⟨M,hM,fun z _ => hm w le_rfl z.2⟩
  induction n generalizing p with
  | zero => exact hbase p
  | succ n ih =>
    have hz : Reg S true n (fun _ => (0 : ℝ)) := by
      refine ((ih p).add (ih p).neg).congr ?_
      intro z _
      simp
    refine ⟨hbase p, _, _, _, hz, ih (0::p), ih (1::p), fun z _ => ?_⟩
    have hd := ((MixedDeriv.jet_smooth ha p).differentiable (by simp) z.2).hasFDerivAt
    have hj := hd.comp z (ContinuousLinearMap.snd ℝ ℝ Point).hasFDerivAt
    refine hj.hasFDerivWithinAt.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    change fderiv ℝ (MixedDeriv.jet p a) z.2 v.2 = _
    rw [EnergyUnique.gradient_components _ v.2, assemble_apply]
    simp only [MixedDeriv.jet_cons, Basis.finTwoProd_zero, Basis.finTwoProd_one,
      mul_zero, zero_add, smul_eq_mul]

/-- The zeroth bound has no weight. -/
theorem R0.bounded {F : Type*} [NormedAddCommGroup F] {r : Bool} {g : Z → F}
    (hg : R0 S r g) : ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ Slab S, ‖g p‖ ≤ M := by
  simpa only [W_zero, one_mul] using hg.2 0 (.inr rfl)

/-- Bounds on the velocity and its first differential, in the form used
for the frozen trajectories on the full interval. -/
theorem Reg.bounded {v : Velocity} (h : Reg S false 1 v.uncurry) :
    ∃ M : ℝ, ∀ t ∈ Icc 0 S, ∀ x, ‖v t x‖ ≤ M ∧ ‖fderiv ℝ (v t) x‖ ≤ M := by
  obtain ⟨A,hA,ha⟩ := h.base.bounded
  obtain ⟨B,hB,hb⟩ := (h.directional (Basis.finTwoProd ℝ 0)).base.bounded
  obtain ⟨D,hD,hd⟩ := (h.directional (Basis.finTwoProd ℝ 1)).base.bounded
  refine ⟨A + 2 * (B + D), fun t ht x => ?_⟩
  have hp : (t,x) ∈ Slab S := ⟨ht,trivial⟩
  refine ⟨(ha _ hp).trans (le_add_of_nonneg_right (by positivity)), ?_⟩
  refine le_trans (two_columns (add_nonneg hB hD) ?_) (le_add_of_nonneg_left hA)
  intro i
  fin_cases i
  · exact (hb _ hp).trans (le_add_of_nonneg_right hD)
  · exact (hd _ hp).trans (le_add_of_nonneg_left hB)

/-- Static smooth compactly supported data are a special case. -/
theorem reg_compact (S : ℝ) {a : Field} (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) (p : Word) (n : ℕ) :
    Reg S true n (fun z => MixedDeriv.jet p a z.2) :=
  reg_static S ha (schwartz_bound (hc.toSchwartzMap ha)) p n

/-- Every static pullback of a real Schwartz datum has rapidly decreasing
joint coefficients at all orders. -/
theorem reg_pull (S : ℝ) (f : Data) (p : Word) (n : ℕ) :
    Reg S true n (fun z => MixedDeriv.jet p (pull f) z.2) :=
  reg_static S (smooth_pull f) (pull_bound f) p n

/-- Spatial differentiation of a static Schwartz convolution transfers
the derivative to the pulled-back scalar. -/
theorem K_pull_directional (ha : 0 < α) (hu : α < 1) (f : Data) (x e : Point) :
    fderiv ℝ (K α (pull f)) x e = K α (fun y => fderiv ℝ (pull f) y e) x :=
  congrFun ((reg_pull 1 f [] 1).k_directional ha hu
    (left_mem_Icc.mpr zero_le_one) e) x

theorem K_pull_smooth (ha : 0 < α) (hu : α < 1) (f : Data) :
    ContDiff ℝ ∞ (K α (pull f)) := by
  have h : ContDiffOn ℝ ∞ (KV α (fun z => pull f z.2)) (Slab 1) := by
    rw [contDiffOn_infty]
    exact fun n => ((reg_pull 1 f [] n).kv ha hu).contDiffOn zero_lt_one
  exact h.comp_contDiff (f := fun x => ((0 : ℝ),x))
    (contDiff_const.prodMk contDiff_id) (fun _ => ⟨left_mem_Icc.mpr zero_le_one,trivial⟩)

open MeasureTheory LineDeriv

/-- The Euclidean kernel written in product coordinates. -/
def pointKernel (α : ℝ) (z : Point) : Point := L.symm (kernel α (L z))

theorem pointKernel_eq (α : ℝ) (z : Point) :
    pointKernel α z =
      (-α * rieszConstant α * ‖L z‖ ^ (-2 - α)) • (-z.2, z.1) := by
  rw [pointKernel, kernel, map_smul]
  rfl

section ProductVolume

local instance pointVolume : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  infer_instance

theorem K_integrable_iff (α : ℝ) (a : Field) (x : Point) :
    Integrable (fun y : Point => a y • pointKernel α (x-y)) ↔
      Integrable (fun z : E => a (x-L.symm z) • kernel α z) := by
  let φ : E → Point := fun z => L.symm (a (x-L.symm z) • kernel α z)
  have h := Exterior.measurePreserving_L.integrable_comp_emb
    L.toHomeomorph.measurableEmbedding (g := φ)
  have hφ : Integrable φ ↔ Integrable (fun z : E => a (x-L.symm z) • kernel α z) :=
    L.symm.integrable_comp_iff
  rw [← hφ, ← h, ← integrable_comp_sub_left
    (fun y : Point => a y • pointKernel α (x-y)) x]
  simp only [Function.comp_def, φ, pointKernel, sub_sub_cancel, L.symm_apply_apply, map_smul]

theorem K_integrable (ha : 0 < α) (hu : α < 1) {a : Field}
    (h : BddInput a) (x : Point) :
    Integrable (fun y : Point => a y • pointKernel α (x-y)) :=
  (K_integrable_iff α a x).mpr (h.integrable ha hu x)

/-- Unconditional change of variables. Absolute convergence for weighted
inputs is recorded separately by `K_integrable`. -/
theorem K_integral (α : ℝ) (a : Field) (x : Point) :
    K α a x = ∫ y : Point, a y • pointKernel α (x-y) := by
  let φ : E → E := fun z => a (x-L.symm z) • kernel α z
  have h := Exterior.measurePreserving_L.integral_comp L.toHomeomorph.measurableEmbedding
    (fun z => L.symm (φ z))
  rw [L.symm.integral_comp_comm φ] at h
  rw [← integral_sub_left_eq_self (fun y : Point => a y • pointKernel α (x-y)) volume x]
  simpa only [K, φ, pointKernel, sub_sub_cancel, L.symm_apply_apply, map_smul] using h.symm

end ProductVolume

private theorem velocity_eq_comp (α : ℝ) (f : Data) :
    velocity α f = L ∘ K α (pull f) ∘ L.symm := by
  funext x
  simp only [Function.comp_apply, K_pull, L.apply_symm_apply]

/-- Smoothness for the original Euclidean velocity. -/
theorem velocity_smooth (ha : 0 < α) (hu : α < 1) (f : Data) :
    ContDiff ℝ ∞ (velocity α f) := by
  rw [velocity_eq_comp α f]
  exact L.contDiff.comp ((K_pull_smooth ha hu f).comp L.symm.contDiff)

theorem velocity_lineDeriv (ha : 0 < α) (hu : α < 1) (f : Data) (x v : E) :
    fderiv ℝ (velocity α f) x v = velocity α (∂_{v} f) x := by
  have hg := ((K_pull_smooth ha hu f).differentiable (by simp) (L.symm x)).hasFDerivAt
  have hj := L.hasFDerivAt.comp x (hg.comp x L.symm.hasFDerivAt)
  have hd : (fun y => fderiv ℝ (pull f) y (L.symm v)) = pull (∂_{v} f) := by
    have ht := SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv ℝ (L.symm v) L f
    rw [L.apply_symm_apply] at ht
    exact congrArg (fun g : SchwartzMap Point ℝ => (g : Point → ℝ)) ht
  rw [velocity_eq_comp α f, hj.fderiv]
  change L (fderiv ℝ (K α (pull f)) (L.symm x) (L.symm v)) = _
  rw [K_pull_directional ha hu f, hd, K_pull, L.apply_symm_apply, L.apply_symm_apply]

/-- In Euclidean coordinates the directional derivative acts on the datum. -/
theorem velocity_directional (ha : 0 < α) (hu : α < 1) (f : Data) (x v : E) :
    fderiv ℝ (velocity α f) x v = ∫ y : E, fderiv ℝ f y v • kernel α (x-y) :=
  velocity_lineDeriv ha hu f x v

/-- All Euclidean spatial derivatives commute with the velocity operator.
The input here is the iterated Schwartz directional derivative. -/
theorem velocity_iterated (ha : 0 < α) (hu : α < 1) (f : Data)
    {n : ℕ} (m : Fin n → E) (x : E) :
    iteratedFDeriv ℝ n (velocity α f) x m = velocity α (∂^{m} f) x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have h : (fun z => iteratedFDeriv ℝ n (velocity α f) z (Fin.tail m)) =
        velocity α (∂^{Fin.tail m} f) :=
      funext fun z => ih (Fin.tail m) z
    rw [iteratedLineDerivOp_succ_left, iteratedFDeriv_succ_apply_left,
      ← fderiv_continuousMultilinear_apply_const_apply, h, velocity_lineDeriv ha hu]
    exact (velocity_smooth ha hu f).differentiable_iteratedFDeriv
      (mod_cast ENat.natCast_lt_top n) x

/-- The integral for each spatial derivative converges absolutely. -/
theorem velocity_iterated_integrable (ha : 0 < α) (hu : α < 1) (f : Data)
    {n : ℕ} (m : Fin n → E) (x : E) :
    Integrable (fun y : E => iteratedFDeriv ℝ n f y m • kernel α (x-y)) := by
  simpa only [SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv] using
    velocity_integrable ha hu (∂^{m} f) x

end Gsqg.Plane.Local

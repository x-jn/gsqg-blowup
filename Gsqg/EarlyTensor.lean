module

public import Gsqg.EarlyRegularity

@[expose] public section

/-!
# Iteration of the regularity recovery for the early velocity

In Lemma 5.10, convergence initially leaves the highest classical
derivative one order short. At any finite order a uniform Lipschitz
estimate on that last available derivative suffices. The continuity
and bounds below apply to all spatial derivatives on the whole plane.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped Convolution ContDiff
namespace Gsqg.EarlyTensor
open EarlyKernel EarlyRegularity

variable {S M K C : ℝ} {n : ℕ} {b : Bool}
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def Dx (g : Domain S → E) (p : Domain S) : Point →L[ℝ] E :=
  fderiv ℝ (fun y => g (p.1,y)) p.2

/-- Bounds for the curried spatial derivatives through order n.
Only the top derivative has a separate Lipschitz condition when requested. -/
def BoundJet (topLip : Bool) (n : ℕ) (K : ℝ)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (g : Domain S → Y) : Prop :=
  match n with
  | 0 => Continuous g ∧ (∀ p, ‖g p‖ ≤ K) ∧
      (topLip = true → ∀ t x y, ‖g (t,x) - g (t,y)‖ ≤ K * ‖x-y‖)
  | n+1 => Continuous g ∧ (∀ p, ‖g p‖ ≤ K) ∧
      (∀ t, Differentiable ℝ (fun x => g (t,x))) ∧ BoundJet topLip n K (Dx g)

abbrev LipJet (n : ℕ) (K : ℝ) (g : Domain S → E) := BoundJet true n K g
abbrev BddJet (n : ℕ) (K : ℝ) (g : Domain S → E) := BoundJet false n K g

variable {g f : Domain S → E}

theorem BoundJet.cont (h : BoundJet b n K g) : Continuous g := by
  cases n <;> rw [BoundJet] at h <;> exact h.1

theorem BoundJet.bound (h : BoundJet b n K g) : ∀ p, ‖g p‖ ≤ K := by
  cases n <;> rw [BoundJet] at h <;> exact h.2.1

theorem BoundJet.deriv (h : BoundJet b (n+1) K g) : BoundJet b n K (Dx g) := by
  rw [BoundJet] at h
  exact h.2.2.2

theorem BoundJet.has (h : BoundJet b (n+1) K g) (t : Icc (0:ℝ) S) (x : Point) :
    HasFDerivAt (fun y => g (t,y)) (Dx g (t,x)) x := by
  rw [BoundJet] at h
  exact (h.2.2.1 t x).hasFDerivAt

theorem BoundJet.succ {D : Domain S → Point →L[ℝ] E}
    (hc : Continuous g) (hb : ∀ p, ‖g p‖ ≤ K)
    (hd : ∀ t x, HasFDerivAt (fun y => g (t,y)) (D (t,x)) x)
    (hD : BoundJet b n K D) : BoundJet b (n+1) K g := by
  rw [BoundJet]
  have he : Dx g = D := funext fun p => (hd p.1 p.2).fderiv
  exact ⟨hc,hb,fun t x => (hd t x).differentiableAt,he.symm ▸ hD⟩

theorem BoundJet.succ_lip (h : BoundJet b (n+1) K g) :
    ∀ t x y, ‖g (t,x) - g (t,y)‖ ≤ K * ‖x-y‖ := by
  intro t x y
  exact (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (h.has t z).hasFDerivWithinAt)
    (fun z _ => h.deriv.bound (t,z)) (mem_univ y) (mem_univ x)

theorem BoundJet.lip (h : LipJet n K g) :
    ∀ t x y, ‖g (t,x) - g (t,y)‖ ≤ K * ‖x-y‖ := by
  cases n with
  | zero =>
    rw [LipJet, BoundJet] at h
    exact h.2.2 rfl
  | succ n => exact h.succ_lip

theorem BoundJet.lower (h : BoundJet b (n+1) K g) : LipJet n K g := by
  induction n generalizing E with
  | zero =>
    rw [LipJet,BoundJet]
    exact ⟨h.cont,h.bound,fun _ => h.succ_lip⟩
  | succ n ih => exact BoundJet.succ h.cont h.bound h.has (ih h.deriv)

theorem BoundJet.add (h : BoundJet b n K g) (h' : BoundJet b n M f) :
    BoundJet b n (K+M) (fun p => g p + f p) := by
  induction n generalizing E with
  | zero =>
    rw [BoundJet] at h h' ⊢
    refine ⟨h.1.add h'.1,fun p => (norm_add_le _ _).trans
      (add_le_add (h.2.1 p) (h'.2.1 p)),?_⟩
    intro hb t x y
    rw [add_sub_add_comm,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h.2.2 hb t x y) (h'.2.2 hb t x y))
  | succ n ih =>
    exact BoundJet.succ (h.cont.add h'.cont)
      (fun p => (norm_add_le _ _).trans (add_le_add (h.bound p) (h'.bound p)))
      (fun t x => (h.has t x).add (h'.has t x)) (ih h.deriv h'.deriv)

theorem BoundJet.slice (h : BoundJet b n K g) (t : Icc (0:ℝ) S) :
    ContDiff ℝ n (fun x => g (t,x)) := by
  induction n generalizing E with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact h.cont.comp (continuous_const.prodMk continuous_id)
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_hasFDerivAt]
    exact ⟨_,ih h.deriv,h.has t⟩

theorem lipJet_of_good {v : Domain S → Jet E} (h : Good K v) :
    LipJet 1 K (fun p => (v p).1) := by
  apply BoundJet.succ (D := fun p => (v p).2) h.cont.fst (fun p => (norm_fst_le _).trans (h.bound p)) h.hasFDerivAt
  rw [BoundJet]
  exact ⟨h.cont.snd,fun p => (norm_snd_le _).trans (h.bound p),
    fun _ t x y => (norm_snd_le _).trans (h.lip t x y)⟩

variable (L : Point →L[ℝ] E →L[ℝ] F) {k : Icc (0:ℝ) S → Point → Point}

/-- Apply a time-dependent kernel to the tensor input g, using the
bilinear pairing L at each point. -/
def conv (k : Icc (0:ℝ) S → Point → Point) (g : Domain S → E) (p : Domain S) : F :=
  (k p.1 ⋆[L, volume] (fun y => g (p.1,y))) p.2

private theorem integrand_bound (hb : ∀ p, ‖g p‖ ≤ K) (p : Domain S) (z a : Point) :
    ‖L a (g (p.1,p.2-z))‖ ≤ ‖L‖ * K * ‖a‖ := by
  rw [mul_right_comm]
  exact (L.le_opNorm₂ _ _).trans
    (mul_le_mul_of_nonneg_left (hb _) (mul_nonneg (norm_nonneg L) (norm_nonneg _)))

theorem conv_integrable {j : Point → Point} (hj : Integrable j)
    (hc : Continuous g) (hb : ∀ p, ‖g p‖ ≤ K) (p : Domain S) :
    Integrable (fun z => L (j z) (g (p.1,p.2-z))) := by
  apply (hj.norm.const_mul (‖L‖*K)).mono'
  · have hL : Continuous (fun r : Point × E => L r.1 r.2) :=
      (L.continuous.comp continuous_fst).clm_apply continuous_snd
    exact hL.comp_aestronglyMeasurable (hj.aestronglyMeasurable.prodMk
      (hc.comp (continuous_const.prodMk (continuous_const.sub continuous_id))).aestronglyMeasurable)
  · exact Eventually.of_forall fun z => integrand_bound L hb p z (j z)

private theorem frozen {j : Point → Point} (hj : Integrable j)
    (hc : Continuous g) (hb : ∀ p, ‖g p‖ ≤ K) :
    Continuous (fun p : Domain S => ∫ z, L (j z) (g (p.1,p.2-z))) := by
  apply continuous_of_dominated (bound := fun z => ‖L‖ * K * ‖j z‖)
  · exact fun p => (conv_integrable L hj hc hb p).aestronglyMeasurable
  · exact fun p => Eventually.of_forall fun z => integrand_bound L hb p z (j z)
  · exact hj.norm.const_mul _
  · exact Eventually.of_forall fun z => continuous_const.clm_apply
      (hc.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const)))

theorem conv_continuous (hk : GoodKernel M k) (hc : Continuous g) (hb : ∀ p, ‖g p‖ ≤ K) :
    Continuous (conv L k g) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let G := fun q : Domain S => ∫ z, L (k p.1 z) (g (q.1,q.2-z))
  let l := fun t => (hk.integrable t).toL1 (k t)
  have h₀ : Tendsto (fun q : Domain S => ‖L‖ * K * dist (l q.1) (l p.1)) (𝓝 p) (𝓝 0) := by
    have h : Continuous (fun q : Domain S => ‖L‖ * K * dist (l q.1) (l p.1)) :=
      continuous_const.mul ((hk.cont.comp continuous_fst).dist continuous_const)
    simpa only [dist_self,mul_zero] using h.continuousAt (x := p) |>.tendsto
  have h₁ : Tendsto (fun q => conv L k g q - G q) (𝓝 p) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_) h₀
    unfold conv G l
    rw [MeasureTheory.convolution_def, ← integral_sub (conv_integrable L (hk.integrable q.1) hc hb q)
      (conv_integrable L (hk.integrable p.1) hc hb q),hk.dist_eq,← integral_const_mul]
    apply norm_integral_le_of_norm_le
      (((hk.integrable q.1).sub (hk.integrable p.1)).norm.const_mul (‖L‖*K))
    refine Eventually.of_forall fun z => ?_
    change ‖(L (k q.1 z) - L (k p.1 z)) (g (q.1,q.2-z))‖ ≤ _
    rw [← map_sub]
    exact integrand_bound L hb q z _
  have h₂ : Tendsto G (𝓝 p) (𝓝 (G p)) :=
    (frozen L (hk.integrable p.1) hc hb).continuousAt
  have hsum := h₁.add h₂
  simp only [sub_add_cancel,zero_add] at hsum
  exact hsum

theorem conv_bound (hk : GoodKernel M k) (hL : ‖L‖ ≤ C) (hb : ∀ p, ‖g p‖ ≤ K)
    (p : Domain S) : ‖conv L k g p‖ ≤ C * K * M := by
  have hi := norm_integral_le_of_norm_le ((hk.integrable p.1).norm.const_mul (‖L‖*K))
    (Eventually.of_forall fun z => integrand_bound L hb p z (k p.1 z))
  have hK := (norm_nonneg _).trans (hb p)
  rw [integral_const_mul] at hi
  exact hi.trans (mul_le_mul (mul_le_mul_of_nonneg_right hL hK) (hk.bound p.1)
    (integral_nonneg fun z => norm_nonneg _) (mul_nonneg ((norm_nonneg L).trans hL) hK))
variable [FiniteDimensional ℝ E]

theorem conv_hasFDerivAt (hk : GoodKernel M k) (h : LipJet n K g)
    (t : Icc (0:ℝ) S) (x : Point) :
    HasFDerivAt (fun y => conv L k g (t,y))
      (conv (L.precompR Point) k (Dx g) (t,x)) x :=
  (convolution_deriv L (hk.integrable t) (g := fun y => g (t,y))
    (fun y => h.bound (t,y)) (h.lip t) x).2

theorem conv_Dx (hk : GoodKernel M k) (h : LipJet n K g) :
    Dx (conv L k g) = conv (L.precompR Point) k (Dx g) :=
  funext fun p => (conv_hasFDerivAt L hk h p.1 p.2).fderiv

omit [FiniteDimensional ℝ E] in
theorem BoundJet.dx_bound (h : LipJet n K g) (p : Domain S) : ‖Dx g p‖ ≤ K := by
  have hK := (norm_nonneg _).trans (h.bound p)
  have hl : LipschitzWith K.toNNReal (fun y => g (p.1,y)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,dist_eq_norm,Real.coe_toNNReal K hK]
    exact h.lip p.1 x y
  simpa only [Dx,Real.coe_toNNReal K hK] using
    norm_fderiv_le_of_lipschitz ℝ (x₀ := p.2) hl

/-- Recovery through order n+1. The bound has no dependence on n.
At the top order only a Lipschitz input is available. At every lower
order the derivative commutes with convolution by the previous formula. -/
theorem conv_bddJet (hk : GoodKernel M k) (hL : ‖L‖ ≤ C) (h : LipJet n K g) :
    BddJet (n+1) (C*K*M) (conv L k g) := by
  induction n generalizing E F with
  | zero =>
    apply BoundJet.succ (D := Dx (conv L k g))
      (conv_continuous L hk h.cont h.bound) (conv_bound L hk hL h.bound)
    · intro t x
      rw [conv_Dx L hk h]
      exact conv_hasFDerivAt L hk h t x
    · rw [BoundJet]
      refine ⟨convolution_deriv_continuous L hk h.cont h.bound h.lip, ?_, by simp⟩
      rw [conv_Dx L hk h]
      exact conv_bound (L.precompR Point) hk ((L.norm_precompR_le Point).trans hL) h.dx_bound
  | succ n ih =>
    exact BoundJet.succ (conv_continuous L hk h.cont h.bound)
      (conv_bound L hk hL h.bound) (conv_hasFDerivAt L hk h)
      (ih (L.precompR Point) ((L.norm_precompR_le Point).trans hL) h.deriv)

/-- Pair the scalar tracer with the vector kernel. -/
def scalar : Point →L[ℝ] ℝ →L[ℝ] Point :=
  (ContinuousLinearMap.lsmul ℝ ℝ (E := Point)).flip

theorem scalar_norm : ‖scalar‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro c
  change ‖c • z‖ ≤ _
  rw [norm_smul,one_mul,mul_comm]

theorem scalar_bddJet {w : Domain S → ℝ} (hk : GoodKernel M k) (h : LipJet n K w) :
    BddJet (n+1) (M*K) (conv scalar k w) := by
  simpa only [one_mul,mul_comm K M] using conv_bddJet scalar hk scalar_norm h

theorem scalar_eq {v : Domain S → Jet ℝ} (hk : GoodKernel M k) (hv : Good K v) :
    (fun p => (EarlyKernel.convolution k v p).1) = conv scalar k (fun p => (v p).1) := by
  funext p
  have h : Integrable (fun z => action (v (p.1,p.2-z)) (k p.1 z)) := by
    apply Integrable.mono' ((hk.integrable p.1).norm.const_mul K)
    · exact continuous_action.comp_aestronglyMeasurable₂
        (hv.cont.comp (continuous_const.prodMk
          (continuous_const.sub continuous_id))).aestronglyMeasurable
        (hk.integrable p.1).aestronglyMeasurable
    · exact Eventually.of_forall fun z => (action_bound _ _).trans
        (mul_le_mul_of_nonneg_right (hv.bound _) (norm_nonneg _))
  exact ((ContinuousLinearMap.fst ℝ Point (Point →L[ℝ] Point)).integral_comp_comm h).symm

/-- Recover spatial regularity of the velocity in the transformed
coordinates, including the exterior field. -/
theorem velocity_bddJet {v : Domain S → Jet ℝ} {ext : Domain S → Jet Point} {R : ℝ}
    (hk : GoodKernel M k) (hv : Good R v) (h : LipJet n K (fun p => (v p).1))
    (he : BddJet (n+1) C (fun p => (ext p).1)) :
    BddJet (n+1) (M*K+C) (fun p => (U k ext v p).1) := by
  have hc := scalar_bddJet hk h
  rw [← scalar_eq hk hv] at hc
  exact hc.add he

end Gsqg.EarlyTensor

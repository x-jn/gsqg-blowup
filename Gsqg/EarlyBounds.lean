module

public import Gsqg.EarlyHigher
public import Gsqg.EarlyTensor

@[expose] public section

/-!
# Bounded derivatives and a modulus estimate for the early flow

A spatial derivative at the top order may be bounded and continuous
without a Lipschitz estimate. We propagate inequalities of the form
`osc(f,r*d) ≤ C*d + ε*B`, where R records admissible pairs d and B.
This allows the rough part of the convolution to be made small in L¹
before recovering a Lipschitz estimate for the transported scalar.
-/

noncomputable section
open Set Filter Topology
open scoped NNReal
namespace Gsqg.EarlyBounds
open EarlyHigher

section Calculus

variable {Z E F G : Type} [TopologicalSpace Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The spatial oscillation need only be small up to a linear error
with a constant depending on ε. The bound is uniform in time. -/
def Modulus (R : ℝ → ℝ → Prop) (r : ℝ≥0) (f : Z × E → F) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ d B : ℝ, 0 ≤ d → 0 ≤ B → R d B →
    ∀ t x y, ‖x-y‖ ≤ r*d → ‖f (t,x) - f (t,y)‖ ≤ C*d + ε*B

def UniformBound {X : Type} (g : X → F) : Prop := ∃ K : ℝ, 0 ≤ K ∧ ∀ p, ‖g p‖ ≤ K

structure Basic (R : ℝ → ℝ → Prop) (r : ℝ≥0) (f : Z × E → F) : Prop where
  cont : Continuous f
  bound : UniformBound f
  osc : Modulus R r f

def Controlled (R : ℝ → ℝ → Prop) (r : ℝ≥0) (n : ℕ)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : Z × E → Y) : Prop :=
  match n with
  | 0 => Basic R r f
  | n+1 => Basic R r f ∧ (∀ t, Differentiable ℝ (fun x => f (t,x))) ∧
    Controlled R r n (dx f)

variable {R : ℝ → ℝ → Prop} {r s : ℝ≥0} {n : ℕ} {f : Z × E → F}

omit [TopologicalSpace Z] [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem Modulus.of_lip {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ t x y, ‖f (t,x)-f (t,y)‖ ≤ K*‖x-y‖) : Modulus R r f := by
  intro ε hε
  refine ⟨K*r, by positivity, fun d B _ hB _ t x y hxy => ?_⟩
  rw [mul_assoc]
  exact (h t x y).trans ((mul_le_mul_of_nonneg_left hxy hK).trans
    (le_add_of_nonneg_right (mul_nonneg hε.le hB)))

omit [TopologicalSpace Z] [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G] in
theorem Modulus.comp {g : Z × F → G} (hg : Modulus R s g)
    (h : ∀ d : ℝ, 0 ≤ d → ∀ t x y, ‖x-y‖ ≤ r*d → ‖f (t,x)-f (t,y)‖ ≤ s*d) :
    Modulus R r (fun p => g (p.1,f p)) := by
  intro ε hε
  obtain ⟨C,hC,hg⟩ := hg ε hε
  exact ⟨C,hC,fun d B hd hB hR t x y hxy =>
    hg d B hd hB hR t _ _ (h d hd t x y hxy)⟩

omit [TopologicalSpace Z] [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G] in
theorem Modulus.pair {g : Z × E → G} (hf : Modulus R r f) (hg : Modulus R r g) :
    Modulus R r (fun p => (f p,g p)) := by
  intro ε hε
  obtain ⟨A,hA,hf⟩ := hf ε hε
  obtain ⟨C,hC,hg⟩ := hg ε hε
  refine ⟨max A C,hA.trans (le_max_left A C),fun d B hd hB hR t x y hxy => ?_⟩
  exact max_le ((hf d B hd hB hR t x y hxy).trans (add_le_add
    (mul_le_mul_of_nonneg_right (le_max_left A C) hd) le_rfl))
    ((hg d B hd hB hR t x y hxy).trans (add_le_add
      (mul_le_mul_of_nonneg_right (le_max_right A C) hd) le_rfl))

omit [TopologicalSpace Z] [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G] in
theorem Modulus.of_le {g : Z × E → G} (hf : Modulus R r f) {K : ℝ}
    (hK : 0 ≤ K) (h : ∀ t x y, ‖g (t,x)-g (t,y)‖ ≤ K*‖f (t,x)-f (t,y)‖) :
    Modulus R r g := by
  intro ε hε
  obtain ⟨C,hC,hf⟩ := hf (ε/(K+1)) (by positivity)
  refine ⟨(K+1)*C, by positivity,fun d B hd hB hR t x y hxy => ?_⟩
  refine (h t x y).trans ((mul_le_mul (le_add_of_nonneg_right zero_le_one)
    (hf d B hd hB hR t x y hxy) (norm_nonneg _) (by positivity)).trans ?_)
  rw [mul_add, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ (by positivity : K+1 ≠ 0)]

theorem Controlled.base (hf : Controlled R r n f) : Basic R r f := by
  cases n <;> rw [Controlled] at hf
  · exact hf
  · exact hf.1

theorem Controlled.deriv (hf : Controlled R r (n+1) f) :
    Controlled R r n (dx f) := by
  rw [Controlled] at hf
  exact hf.2.2

theorem Controlled.reg (hf : Controlled R r n f) : Reg n f := by
  induction n generalizing F with
  | zero => exact hf.base.cont
  | succ n ih =>
    rw [Controlled] at hf
    rw [Reg]
    exact ⟨hf.1.cont,hf.2.1,ih hf.2.2⟩

theorem Controlled.step {D : Z × E → E →L[ℝ] F} (h : Basic R r f)
    (hD : Controlled R r n D)
    (hd : ∀ t x, HasFDerivAt (fun y => f (t,y)) (D (t,x)) x) :
    Controlled R r (n+1) f := by
  rw [Controlled]
  have he : dx f = D := funext fun p => (hd p.1 p.2).fderiv
  exact ⟨h, fun t x => (hd t x).differentiableAt, he.symm ▸ hD⟩

theorem Controlled.down (hf : Controlled R r (n+1) f) : Controlled R r n f := by
  induction n generalizing F with
  | zero => exact hf.base
  | succ n ih => exact Controlled.step hf.base (ih hf.deriv) hf.reg.has

omit [NormedSpace ℝ E] in
theorem Basic.linear (hf : Basic R r f) (L : F →L[ℝ] G) : Basic R r (fun p => L (f p)) := by
  obtain ⟨A,hA,ha⟩ := hf.bound
  exact ⟨L.continuous.comp hf.cont,
    ⟨‖L‖*A,by positivity,fun p => (L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (ha p) (norm_nonneg L))⟩,
    hf.osc.of_le (norm_nonneg L) fun t x y => by rw [← map_sub]; exact L.le_opNorm _⟩

theorem Controlled.linear (hf : Controlled R r n f) (L : F →L[ℝ] G) :
    Controlled R r n (fun p => L (f p)) := by
  induction n generalizing F G with
  | zero => exact hf.base.linear L
  | succ n ih =>
    exact Controlled.step (hf.base.linear L)
      (ih hf.deriv (ContinuousLinearMap.compL ℝ E F G L))
      (fun t x => L.hasFDerivAt.comp x (hf.reg.has t x))

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G] in
theorem Basic.pair {g : Z × E → G} (hf : Basic R r f) (hg : Basic R r g) :
    Basic R r (fun p => (f p,g p)) := by
  obtain ⟨A,hA,ha⟩ := hf.bound
  obtain ⟨C,hC,hc⟩ := hg.bound
  exact ⟨hf.cont.prodMk hg.cont,
    ⟨max A C,hA.trans (le_max_left _ _),fun p => max_le_max (ha p) (hc p)⟩,
    hf.osc.pair hg.osc⟩

theorem Controlled.pair {g : Z × E → G} (hf : Controlled R r n f)
    (hg : Controlled R r n g) : Controlled R r n (fun p => (f p,g p)) := by
  induction n generalizing F G with
  | zero => exact hf.base.pair hg.base
  | succ n ih =>
    let L : (E →L[ℝ] F) × (E →L[ℝ] G) →L[ℝ] (E →L[ℝ] F × G) :=
      (ContinuousLinearMap.prodₗᵢ ℝ).toContinuousLinearEquiv.toContinuousLinearMap
    exact Controlled.step (hf.base.pair hg.base) ((ih hf.deriv hg.deriv).linear L)
      (fun t x => (hf.reg.has t x).prodMk (hg.reg.has t x))

theorem Controlled.add {g : Z × E → F} (hf : Controlled R r n f)
    (hg : Controlled R r n g) : Controlled R r n (fun p => f p + g p) :=
  (hf.pair hg).linear (ContinuousLinearMap.fst ℝ F F + ContinuousLinearMap.snd ℝ F F)

theorem Controlled.sub {g : Z × E → F} (hf : Controlled R r n f)
    (hg : Controlled R r n g) : Controlled R r n (fun p => f p - g p) :=
  (hf.pair hg).linear (ContinuousLinearMap.fst ℝ F F - ContinuousLinearMap.snd ℝ F F)

theorem Controlled.parameter {A : Z → F} (hc : Continuous A) (hb : UniformBound A)
    (n : ℕ) : Controlled R r n (fun p : Z × E => A p.1) := by
  induction n generalizing F with
  | zero =>
    obtain ⟨K,hK,hb⟩ := hb
    exact ⟨hc.comp continuous_fst, ⟨K,hK,fun p => hb p.1⟩,
      Modulus.of_lip (le_refl 0) (by simp)⟩
  | succ n ih =>
    let D (_ : Z) := (0 : E →L[ℝ] F)
    have h := ih (A := D) continuous_const ⟨0,le_rfl,by simp [D]⟩
    obtain ⟨K,hK,hb⟩ := hb
    exact Controlled.step ⟨hc.comp continuous_fst, ⟨K,hK,fun p => hb p.1⟩,
      Modulus.of_lip (le_refl 0) (by simp)⟩ h (fun t x => hasFDerivAt_const (A t) x)

theorem Controlled.const (a : F) (n : ℕ) :
    Controlled R r n (fun _ : Z × E => a) :=
  Controlled.parameter (A := fun _ => a) continuous_const ⟨‖a‖,norm_nonneg _,fun _ => le_rfl⟩ n

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

omit [NormedSpace ℝ E] in
theorem Basic.bilinear {g : Z × E → G} (hf : Basic R r f) (hg : Basic R r g)
    (L : F →L[ℝ] G →L[ℝ] Y) : Basic R r (fun p => L (f p) (g p)) := by
  obtain ⟨A,hA,ha⟩ := hf.bound
  obtain ⟨C,hC,hc⟩ := hg.bound
  refine ⟨(L.continuous.comp hf.cont).clm_apply hg.cont,
    ⟨‖L‖*A*C,by positivity,fun p => (L.le_opNorm₂ _ _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (ha p) (norm_nonneg L)) (hc p) (norm_nonneg _)
        (by positivity))⟩, ?_⟩
  refine (hf.osc.pair hg.osc).of_le (K := ‖L‖*A + ‖L‖*C) (by positivity) ?_
  intro t x y
  let B := ‖(f (t,x), g (t,x)) - (f (t,y),g (t,y))‖
  have hf' : ‖f (t,x)-f (t,y)‖ ≤ B := norm_fst_le ((f (t,x),g (t,x)) - (f (t,y),g (t,y)))
  have hg' : ‖g (t,x)-g (t,y)‖ ≤ B := norm_snd_le ((f (t,x),g (t,x)) - (f (t,y),g (t,y)))
  rw [add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (L (f (t,x)) (g (t,y))) _).trans ?_
  rw [← map_sub, show L (f (t,x)) (g (t,y)) - L (f (t,y)) (g (t,y)) =
    L (f (t,x)-f (t,y)) (g (t,y)) by rw [map_sub]; rfl]
  refine add_le_add ((L.le_opNorm₂ _ _).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (ha _) (norm_nonneg L))
      hg' (norm_nonneg _) (by positivity))) ?_
  rw [mul_right_comm]
  exact (L.le_opNorm₂ _ _).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hf' (norm_nonneg L)) (hc _) (norm_nonneg _)
    (mul_nonneg (norm_nonneg L) (show 0 ≤ B from norm_nonneg _)))

theorem Controlled.bilinear {g : Z × E → G} (hf : Controlled R r n f)
    (hg : Controlled R r n g) (L : F →L[ℝ] G →L[ℝ] Y) :
    Controlled R r n (fun p => L (f p) (g p)) := by
  induction n generalizing F G Y with
  | zero => exact hf.base.bilinear hg.base L
  | succ n ih =>
    exact Controlled.step (hf.base.bilinear hg.base L)
      ((ih hf.down hg.deriv (L.precompR E)).add (ih hf.deriv hg.down (L.precompL E)))
      (fun t x => L.hasFDerivAt_of_bilinear (hf.reg.has t x) (hg.reg.has t x))

theorem Controlled.clm_comp {A : Z × E → F →L[ℝ] G} {B : Z × E → Y →L[ℝ] F}
    (ha : Controlled R r n A) (hb : Controlled R r n B) :
    Controlled R r n (fun p => (A p).comp (B p)) :=
  ha.bilinear hb (ContinuousLinearMap.compL ℝ Y F G)

/-- Paths and their endpoints can be unbounded. Only a uniform
Lipschitz estimate and bounds on their derivatives are needed here. -/
structure Inner (R : ℝ → ℝ → Prop) (r s : ℝ≥0) (n : ℕ) (f : Z × E → F) : Prop where
  reg : Reg n f
  lip : ∀ d : ℝ, 0 ≤ d → ∀ t x y, ‖x-y‖ ≤ r*d → ‖f (t,x)-f (t,y)‖ ≤ s*d
  deriv : ∀ m, n = m+1 → Controlled R r m (dx f)

theorem Inner.down (hf : Inner R r s (n+1) f) : Inner R r s n f := by
  refine ⟨hf.reg.down,hf.lip,fun m he => ?_⟩
  subst n
  exact (hf.deriv _ rfl).down

theorem Controlled.comp {g : Z × F → G} (hg : Controlled R s n g)
    (hf : Inner R r s n f) : Controlled R r n (fun p => g (p.1,f p)) := by
  have hb : Basic R r (fun p => g (p.1,f p)) := by
    obtain ⟨K,hK,hb⟩ := hg.base.bound
    exact ⟨hg.base.cont.comp (continuous_fst.prodMk hf.reg.cont),
      ⟨K,hK,fun _ => hb _⟩,hg.base.osc.comp hf.lip⟩
  induction n generalizing G with
  | zero => exact hb
  | succ n ih =>
    have ha : Controlled R r n (fun p => dx g (p.1,f p)) := by
      apply ih hg.deriv hf.down
      obtain ⟨K,hK,hg'⟩ := hg.deriv.base.bound
      exact ⟨hg.deriv.base.cont.comp (continuous_fst.prodMk hf.reg.cont),
        ⟨K,hK,fun _ => hg' _⟩,hg.deriv.base.osc.comp hf.lip⟩
    exact Controlled.step hb (ha.clm_comp (hf.deriv _ rfl))
      (fun t x => HasFDerivAt.comp (g := fun z => g (t,z)) x
        (hg.reg.has t (f (t,x))) (hf.reg.has t x))

end Calculus

section Inverse
variable {Z E A : Type} [TopologicalSpace Z] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing A] [HasSummableGeomSeries A] [NormedAlgebra ℝ A]
    {R : ℝ → ℝ → Prop} {r : ℝ≥0} {n : ℕ} {f : Z × E → A}

omit [NormedSpace ℝ E] [NormedAlgebra ℝ A] in
theorem Basic.inv (hf : Basic R r f) (hu : ∀ p, IsUnit (f p))
    (hb : UniformBound (fun p => Ring.inverse (f p))) :
    Basic R r (fun p => Ring.inverse (f p)) := by
  have hc (p : Z × E) : ContinuousAt Ring.inverse (f p) := by
    obtain ⟨a,ha⟩ := hu p
    rw [← ha]
    exact NormedRing.inverse_continuousAt a
  refine ⟨continuous_iff_continuousAt.mpr fun p =>
    (hc p).comp hf.cont.continuousAt, hb, ?_⟩
  obtain ⟨K,hK,hb⟩ := hb
  apply hf.osc.of_le (K := K*K) (by positivity)
  intro t x y
  rw [Ring.inverse_sub_inverse (iff_of_true (hu _) (hu _)), mul_right_comm]
  refine (norm_mul_le _ _).trans (mul_le_mul ?_ (hb _) (norm_nonneg _)
    (mul_nonneg hK (norm_nonneg _)))
  rw [norm_sub_rev]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _))

theorem Controlled.inv (hf : Controlled R r n f) (hu : ∀ p, IsUnit (f p))
    (hb : UniformBound (fun p => Ring.inverse (f p))) :
    Controlled R r n (fun p => Ring.inverse (f p)) := by
  induction n with
  | zero => exact hf.base.inv hu hb
  | succ n ih =>
    have ha := ih hf.down
    have hD := (ha.bilinear ha (-ContinuousLinearMap.mulLeftRight ℝ A)).clm_comp hf.deriv
    refine Controlled.step (hf.base.inv hu hb) hD ?_
    intro t x
    have hi : HasFDerivAt Ring.inverse
        (-ContinuousLinearMap.mulLeftRight ℝ A (Ring.inverse (f (t,x)))
          (Ring.inverse (f (t,x)))) (f (t,x)) := by
      obtain ⟨a,ha⟩ := hu (t,x)
      rw [← ha, Ring.inverse_unit]
      exact hasFDerivAt_ringInverse a
    exact hi.comp x (hf.reg.has t x)

end Inverse

open EarlyKernel EarlyTransport FlowSmooth
variable {S K : ℝ} {R : ℝ → ℝ → Prop} {r : ℝ≥0} {n : ℕ}

section Sample
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Domain S → F}

omit [NormedSpace ℝ F] in
theorem sample_base (hf : Basic R r f) : Basic R r (sample hf.cont) := by
  obtain ⟨C,hC,hc⟩ := hf.bound
  refine ⟨sample_cont hf.cont, ⟨C,hC,fun p => (ContinuousMap.norm_le _ hC).mpr (fun _ => hc _)⟩,
    fun ε hε => ?_⟩
  obtain ⟨A,hA,hh⟩ := hf.osc ε hε
  refine ⟨A,hA,fun d B hd hB hR t x y hxy => ?_⟩
  exact (ContinuousMap.norm_le _ (by positivity : 0 ≤ A*d+ε*B)).mpr fun z =>
    hh d B hd hB hR (clock t z) (x z) (y z) (((x-y).norm_coe_le_norm z).trans hxy)

theorem sample_controlled (hf : Controlled R r n f) : Controlled R r n (sample hf.base.cont) := by
  induction n generalizing F with
  | zero => exact sample_base hf.base
  | succ n ih =>
    exact Controlled.step (sample_base hf.base) ((ih hf.deriv).linear applyAlong)
      (sample_deriv hf.reg)

end Sample

section Flow
variable {u : Domain S → Jet Point} (h : Frozen S K u)

theorem inverse_bound (p : Domain S) : ‖Ring.inverse (1 - h.linear p)‖ ≤ 2 := by
  let A := Ring.inverse (1 - h.linear p)
  have he : A * (1 - h.linear p) = 1 :=
    Ring.inverse_mul_cancel _ (unit_linear h p)
  rw [mul_sub,mul_one] at he
  have ha : ‖A‖ ≤ ‖A - A*h.linear p‖ + ‖A*h.linear p‖ :=
    norm_le_norm_sub_add A (A*h.linear p)
  rw [he,norm_one] at ha
  have hl := (norm_mul_le A (h.linear p)).trans
    (mul_le_mul_of_nonneg_left (h.linear_norm p) (norm_nonneg A))
  change ‖A‖ ≤ 2
  linarith

theorem tangent_controlled (hl : Controlled R r n h.linear) :
    Controlled R r n h.tangent := by
  have hs : Controlled R r n (fun p => 1 - h.linear p) :=
    (Controlled.const 1 n).sub hl
  have hi : UniformBound (fun p => Ring.inverse (1 - h.linear p)) :=
    ⟨2,by norm_num,inverse_bound h⟩
  have hinv := Controlled.inv (A := Curve →L[ℝ] Curve) (f := fun p => 1 - h.linear p)
    hs (unit_linear h) hi
  rw [show h.tangent = _ from funext (tangent_formula h)]
  exact hinv.clm_comp (Controlled.const constCurve n)

/-- A factor of two in the spatial radius accounts for divergence of
the two characteristics on the common rescaled time interval. -/
theorem path_controlled (hu : Controlled R 2 n (fun p => (u p).1)) :
    Inner R 1 2 n h.path := by
  have hp (d : ℝ) (_ : 0 ≤ d) (t : Time S) (x y : Point) (hxy : ‖x-y‖ ≤ (1:ℝ≥0)*d) :
      ‖h.path (t,x)-h.path (t,y)‖ ≤ (2:ℝ≥0)*d := by
    norm_num at hxy ⊢
    exact (h.path_lip t x y).trans (mul_le_mul_of_nonneg_left hxy (by norm_num))
  induction n with
  | zero => exact ⟨path_regular h hu.reg,hp,by simp⟩
  | succ n ih =>
    refine ⟨path_regular h hu.reg,hp,fun m he => ?_⟩
    cases he
    have hg := hu.deriv
    rw [dx_value h.toGood] at hg
    have hr : Controlled R 1 n (fun p : Domain S => h.grad p.1 (h.path p)) :=
      (sample_controlled hg).comp (ih hu.down)
    have hl : Controlled R 1 n h.linear :=
      (Controlled.parameter (E := Point) (A := prim (S := S)) prim_cont
        ⟨S,h.time,prim_bound⟩ n).clm_comp
        (hr.linear (G := Curve →L[ℝ] Curve) (applyAlong (E := Point) (F := Point)))
    have hd : dx h.path = h.tangent := funext (fun p => (path_deriv h p.1 p.2).fderiv)
    rw [hd]
    exact tangent_controlled h hl

theorem endpoint_controlled (hu : Controlled R 2 n (fun p => (u p).1)) :
    Inner R 1 2 n h.endpoint := by
  have hx := path_controlled h hu
  refine ⟨endpoint_regular h hu.reg,fun d hd t x y hxy =>
    ((h.path (t,x)-h.path (t,y)).norm_coe_le_norm Frozen.one).trans (hx.lip d hd t x y hxy),?_⟩
  intro m he
  subst n
  let L : Curve →L[ℝ] Point := ContinuousMap.evalCLM ℝ Frozen.one
  have hd : dx h.endpoint = fun p => L.comp (dx h.path p) :=
    funext fun p => (L.hasFDerivAt.comp p.2 (hx.reg.has p.1 p.2)).fderiv
  rw [hd]
  exact (hx.deriv m rfl).linear (ContinuousLinearMap.compL ℝ Point Curve Point L)

theorem carry_controlled {f : Point → Jet ℝ}
    (hu : Controlled R 2 n (fun p => (u p).1))
    (hf : Controlled R 2 n (fun p : Domain S => (f p.2).1)) :
    Controlled R 1 n (fun p => (h.carry f p).1) :=
  hf.comp (endpoint_controlled h hu)

end Flow

section Jets
open EarlyTensor
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : Bool} {g : Domain S → E}

/-- Globally bounded fields are automatically controlled at radii d ≥ 1.
This case passes all derivative bounds through the flow before the
small-scale oscillation of the top derivative is available. -/
def Large (d _ : ℝ) : Prop := 1 ≤ d

theorem basic_of_bounded (h : BoundJet b n K g) : Basic Large r g := by
  refine ⟨h.cont,⟨|K|, abs_nonneg _,fun p => (h.bound p).trans (le_abs_self K)⟩, ?_⟩
  intro ε hε
  refine ⟨|K|+|K|,by positivity,fun d B _ hB hd t x y _ => ?_⟩
  exact (norm_sub_le _ _).trans ((add_le_add ((h.bound _).trans (le_abs_self K))
    ((h.bound _).trans (le_abs_self K))).trans
    ((le_mul_of_one_le_right (by positivity : 0 ≤ |K|+|K|) hd).trans
    (le_add_of_nonneg_right (mul_nonneg hε.le hB))))

theorem of_bounded (h : BoundJet b n K g) : Controlled Large r n g := by
  induction n generalizing E with
  | zero => exact basic_of_bounded h
  | succ n ih => exact Controlled.step (basic_of_bounded h) (ih h.deriv) h.has

theorem of_lip (h : LipJet n K g) : Controlled R r n g := by
  induction n generalizing E with
  | zero =>
    exact ⟨h.cont,⟨|K|,abs_nonneg _,fun p => (h.bound p).trans (le_abs_self K)⟩,
      Modulus.of_lip (abs_nonneg K) (fun t x y => (h.lip t x y).trans
        (mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg _)))⟩
  | succ n ih =>
    exact Controlled.step (ih h.lower).base (ih h.deriv) h.has

theorem jet_mono {L : ℝ} (h : BoundJet b n K g) (hl : K ≤ L) :
    BoundJet b n L g := by
  induction n generalizing E with
  | zero =>
    rw [BoundJet] at h ⊢
    exact ⟨h.1,fun p => (h.2.1 p).trans hl,fun hb t x y =>
      (h.2.2 hb t x y).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))⟩
  | succ n ih =>
    exact BoundJet.succ h.cont (fun p => (h.bound p).trans hl) h.has (ih h.deriv)

theorem Controlled.bounded (h : Controlled R r n g) : ∃ C : ℝ, 0 ≤ C ∧ BddJet n C g := by
  induction n generalizing E with
  | zero =>
    obtain ⟨K,hK,hg⟩ := h.base.bound
    refine ⟨K,hK,?_⟩
    rw [BddJet,BoundJet]
    exact ⟨h.base.cont,hg,by simp⟩
  | succ n ih =>
    obtain ⟨K,hK,hg⟩ := h.base.bound
    obtain ⟨C,hC,hh⟩ := ih h.deriv
    exact ⟨max K C,hK.trans (le_max_left _ _),
      BoundJet.succ h.base.cont (fun p => (hg p).trans (le_max_left _ _))
        h.reg.has (jet_mono hh (le_max_right _ _))⟩
end Jets

section Transport

open EarlyTensor
variable {M M₁ M₂ : ℝ} {k : Time S → Point → Point} {ext : Domain S → Jet Point}
    {f : Point → Jet ℝ} (h : Input S M k ext f) {w : Domain S → Jet ℝ}

/-- Transport of bounds and moduli along the self-consistent characteristics.
The terminal field and velocity both enter at radius 2d. -/
theorem solution_controlled (hw : Good (16*M) w)
    (ht : ∀ x, (w (⟨S,right_mem_Icc.mpr h.time⟩,x)).1 = (f x).1)
    (he : Equation w (U k ext w))
    (hu : Controlled R 2 n (fun p => (U k ext w p).1))
    (hf : Controlled R 2 n (fun p : Domain S => (f p.2).1)) :
    Controlled R 1 n (fun p => (w p).1) := by
  let g := h.freeze (pack hw)
  have hEq : w = g.carry f := g.eq_carry h.nonneg h.data hw he ht
  exact (congrArg (fun a : Domain S → Jet ℝ => Controlled R 1 n (fun p => (a p).1)) hEq).mpr
    (carry_controlled g hu hf)

/-- A bounded spatially smooth terminal value and velocity give a solution
with bounded jointly continuous spatial derivatives up to the same order. -/
theorem solution_bounded (hw : Good (16*M) w)
    (ht : ∀ x, (w (⟨S,right_mem_Icc.mpr h.time⟩,x)).1 = (f x).1)
    (he : Equation w (U k ext w))
    (hu : BddJet n M₁ (fun p => (U k ext w p).1))
    (hf : BddJet n M₂ (fun p : Domain S => (f p.2).1)) :
    ∃ A : ℝ, 0 ≤ A ∧ BddJet n A (fun p => (w p).1) :=
  (solution_controlled h hw ht he (of_bounded hu) (of_bounded hf)).bounded

end Transport
end Gsqg.EarlyBounds

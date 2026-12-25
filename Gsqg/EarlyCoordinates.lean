module

public import Gsqg.EarlyModulus
public import Gsqg.EarlyTransport
public import Gsqg.ScaledKernel

@[expose] public section

/-!
# The early transport equation in physical coordinates

Higher spatial jets survive the time-dependent triangular change of
variables of Lemma 5.10. The material derivative of each moving coordinate
cancels exactly the linear drift. We work with within derivatives in
time on the closed slab, including both endpoints.
-/

noncomputable section
open Set Filter Topology

namespace Gsqg.EarlyModulus

/-- A top-order modulus which reproduces itself with an arbitrarily
small coefficient at twice the radius is necessarily Lipschitz.
No initial continuity modulus is needed on the unbounded spatial domain. -/
theorem lip_of_self_modulus {S K : ℝ} {E : Type} [NormedAddCommGroup E]
    {g : EarlyKernel.Domain S → E} (hb : ∀ p, ‖g p‖ ≤ K)
    (hh : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ d B : ℝ, 0 ≤ d → 0 ≤ B →
      (∀ t x y, ‖x-y‖ ≤ 2*d → ‖g (t,x)-g (t,y)‖ ≤ B) →
      ∀ t x y, ‖x-y‖ ≤ d → ‖g (t,x)-g (t,y)‖ ≤ C*d + ε*B) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t x y, ‖g (t,x)-g (t,y)‖ ≤ L*‖x-y‖ := by
  obtain ⟨C,hC,h⟩ := hh (1/4) (by norm_num)
  have hi (n : ℕ) (d : ℝ) (hd : 0 ≤ d) :
      ∀ t x y, ‖x-y‖ ≤ d →
        ‖g (t,x)-g (t,y)‖ ≤ 2*C*d + (1/4)^n * (2*|K|) := by
    induction n generalizing d with
    | zero =>
      intro t x y _
      apply (norm_sub_le _ _).trans
      rw [pow_zero,one_mul]
      linarith [hb (t,x),hb (t,y),le_abs_self K,mul_nonneg hC hd]
    | succ n ih =>
      intro t x y hxy
      exact (h d _ hd (by positivity : 0 ≤ 2*C*(2*d) + (1/4)^n * (2*|K|))
        (ih (2*d) (by positivity)) t x y hxy).trans_eq (by rw [pow_succ]; ring)
  refine ⟨2*C,by positivity,fun t x y => ?_⟩
  have ht : Tendsto (fun n : ℕ => (1/4:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hl := (ht.mul_const (2*|K|)).const_add (2*C*‖x-y‖)
  rw [zero_mul,add_zero] at hl
  exact ge_of_tendsto hl (Eventually.of_forall fun n => hi n _ (norm_nonneg _) t x y le_rfl)

end Gsqg.EarlyModulus

namespace Gsqg.EarlyCoordinates
open EarlyKernel EarlyTensor ScaledKernel EarlyTransport

variable {S K M B : ℝ} {n : ℕ} {b : Bool}
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem bound {X : Type} [NormedAddCommGroup X]
    {A : Time S → X} (hA : Continuous A) : ∃ B : ℝ, 1 ≤ B ∧ ∀ t, ‖A t‖ ≤ B := by
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hA.continuousOn
  exact ⟨max 1 B,le_max_left _ _,fun t => (hB t (mem_univ _)).trans (le_max_right _ _)⟩

/-- A time-dependent linear map on the target costs a single factor in
the norm at every derivative order. -/
theorem post {A : Time S → E →L[ℝ] F} {f : Domain S → E}
    (hA : Continuous A) (hB : 0 ≤ B) (hb : ∀ t, ‖A t‖ ≤ B)
    (hf : BoundJet b n K f) :
    BoundJet b n (B*K) (fun p => A p.1 (f p)) := by
  induction n generalizing E F with
  | zero =>
    have hc := (hA.comp continuous_fst).clm_apply hf.cont
    have hu := hf.bound
    rw [BoundJet] at hf ⊢
    refine ⟨hc,fun p => ((A p.1).le_opNorm _).trans
      (mul_le_mul (hb _) (hu p) (norm_nonneg _) hB),?_⟩
    intro ht t x y
    rw [← map_sub,mul_assoc]
    exact ((A t).le_opNorm _).trans
      (mul_le_mul (hb _) (hf.2.2 ht t x y) (norm_nonneg _) hB)
  | succ n ih =>
    let P := fun t => ContinuousLinearMap.compL ℝ Point E F (A t)
    have hp : Continuous P := (ContinuousLinearMap.compL ℝ Point E F).continuous.comp hA
    have hb' (t) : ‖P t‖ ≤ B := by
      apply ContinuousLinearMap.opNorm_le_bound _ hB
      intro D
      exact ((A t).opNorm_comp_le D).trans (mul_le_mul_of_nonneg_right (hb t) (norm_nonneg _))
    exact BoundJet.succ (D := fun p => P p.1 (Dx f p)) ((hA.comp continuous_fst).clm_apply hf.cont)
      (fun p => ((A p.1).le_opNorm _).trans
        (mul_le_mul (hb _) (hf.bound p) (norm_nonneg _) hB))
      (fun t x => (A t).hasFDerivAt.comp x (hf.has t x)) (ih hp hb' hf.deriv)

/-- At most one factor in the spatial substitution per derivative, plus
one for the optional top-order Lipschitz seminorm. -/
theorem pre {Q : Time S → Mat} {f : Domain S → E}
    (hQ : Continuous Q) (hB : 1 ≤ B) (hb : ∀ t, ‖Q t‖ ≤ B)
    (hf : BoundJet b n K f) :
    BoundJet b n (B^(n+1)*K) (fun p => f (p.1,Q p.1 p.2)) := by
  induction n generalizing E with
  | zero =>
    have hc := hf.cont.comp (continuous_fst.prodMk
      ((hQ.comp continuous_fst).clm_apply continuous_snd))
    have hu := hf.bound
    rw [BoundJet] at hf
    rw [BoundJet,pow_one]
    refine ⟨hc,fun p => (hu _).trans (le_mul_of_one_le_left
      ((norm_nonneg _).trans (hu p)) hB),?_⟩
    intro ht t x y
    have hK := (norm_nonneg _).trans (hu (t,x))
    have hs : ‖Q t x - Q t y‖ ≤ B * ‖x-y‖ := by
      rw [← map_sub]
      exact ((Q t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hb t) (norm_nonneg _))
    rw [mul_comm B K,mul_assoc]
    exact (hf.2.2 ht t _ _).trans (mul_le_mul_of_nonneg_left hs hK)
  | succ n ih =>
    let P := fun t => (ContinuousLinearMap.compL ℝ Point Point E).flip (Q t)
    have hp : Continuous P := (ContinuousLinearMap.compL ℝ Point Point E).flip.continuous.comp hQ
    have hB₀ := zero_le_one.trans hB
    have hb' (t) : ‖P t‖ ≤ B := by
      apply ContinuousLinearMap.opNorm_le_bound _ hB₀
      intro D
      rw [mul_comm]
      exact (D.opNorm_comp_le (Q t)).trans (mul_le_mul_of_nonneg_left (hb t) (norm_nonneg _))
    have hD := post hp hB₀ hb' (ih hf.deriv)
    rw [← mul_assoc, ← pow_succ'] at hD
    exact BoundJet.succ (D := fun p => P p.1 (Dx f (p.1,Q p.1 p.2))) (hf.cont.comp (continuous_fst.prodMk
      ((hQ.comp continuous_fst).clm_apply continuous_snd)))
      (fun p => (hf.bound _).trans (le_mul_of_one_le_left
        ((norm_nonneg _).trans (hf.bound p)) (one_le_pow₀ hB)))
      (fun t x => (hf.has t (Q t x)).comp (f := Q t) x (Q t).hasFDerivAt) hD

variable {a c χ r ν : ℝ → ℝ}

/-- The shear selected to vanish at the terminal time. -/
def shear (S : ℝ) (a r : ℝ → ℝ) (t : ℝ) := ∫ z in t..S, a z * r z

theorem shear_terminal (S : ℝ) (a r : ℝ → ℝ) : shear S a r S = 0 := by
  simp [shear]

theorem shear_deriv (ha : ContinuousOn a (Icc 0 S)) (hr : ContinuousOn r (Icc 0 S))
    (t : Time S) : HasDerivWithinAt (shear S a r) (-(a t * r t)) (Icc 0 S) t := by
  have hf := ha.mul hr
  have := Fact.mk t.property
  exact intervalIntegral.integral_hasDerivWithinAt_left
    ((hf.mono (Icc_subset_Icc t.property.1 le_rfl)).intervalIntegrable_of_Icc t.property.2)
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
    (hf.continuousWithinAt t.property)

theorem shear_cont (ha : ContinuousOn a (Icc 0 S)) (hr : ContinuousOn r (Icc 0 S)) :
    ContinuousOn (shear S a r) (Icc 0 S) :=
  fun t ht => (shear_deriv ha hr ⟨t,ht⟩).continuousWithinAt

def drift (χ r : ℝ → ℝ) (s : ℝ) (x : Point) : Point :=
  (2*χ s*x.1 + r s*x.2,0)

def P (a c : ℝ → ℝ) (s : ℝ) := frame (a s) (c s)

def spatial (a c : ℝ → ℝ) (w : Domain S → Jet ℝ) : Domain S → Jet ℝ :=
  preJet (fun t => P a c t) w

def exterior (a c : ℝ → ℝ) (V : Domain S → Jet Point) : Domain S → Jet Point :=
  postJet (fun t => P a c t) (preJet (fun t => reverseFrame (a t) (c t)) V)

theorem spatial_bound {w : Domain S → Jet ℝ} (ha : ContinuousOn a (Icc 0 S))
    (hc : ContinuousOn c (Icc 0 S)) (hw : BoundJet b n M (fun p => (w p).1)) :
    ∃ D : ℝ, BoundJet b n D (fun p => (spatial a c w p).1) := by
  have hP : Continuous (fun t : Time S => P a c t) :=
    frame_continuous (continuousOn_iff_continuous_domRestrict.mp ha)
      (continuousOn_iff_continuous_domRestrict.mp hc)
  obtain ⟨B,hB,hb⟩ := bound hP
  exact ⟨_,pre hP hB hb hw⟩

theorem exterior_bound {V : Domain S → Jet Point} (ha : ContinuousOn a (Icc 0 S))
    (hp : ∀ t : Time S, 0 < a t) (hc : ContinuousOn c (Icc 0 S))
    (hV : BoundJet b n M (fun p => (V p).1)) :
    ∃ D : ℝ, BoundJet b n D (fun p => (exterior a c V p).1) := by
  have hP : Continuous (fun t : Time S => P a c t) :=
    frame_continuous (continuousOn_iff_continuous_domRestrict.mp ha)
      (continuousOn_iff_continuous_domRestrict.mp hc)
  have hne : ∀ t : Time S, a t ≠ 0 := fun t => (hp t).ne'
  have ha' : Continuous (fun t : Time S => a t) := continuousOn_iff_continuous_domRestrict.mp ha
  have hc' : Continuous (fun t : Time S => c t) := continuousOn_iff_continuous_domRestrict.mp hc
  have hQ : Continuous (fun t : Time S => reverseFrame (a t) (c t)) :=
    frame_continuous (ha'.inv₀ hne) (hc'.neg.div ha' hne)
  obtain ⟨B,hB,hb⟩ := bound hP
  obtain ⟨D,hD,hd⟩ := bound hQ
  exact ⟨_,post hP (zero_le_one.trans hB) hb (pre hQ hD hd hV)⟩

/-- Differential cancellation of the shear and logarithmic stretching. -/
theorem frame_deriv
    (ha : ∀ t : Time S, HasDerivWithinAt a (-2*χ t*a t) (Icc 0 S) t)
    (hc : ∀ t : Time S, HasDerivWithinAt c (-(a t*r t)) (Icc 0 S) t)
    (t : Time S) (x : Point) :
    HasDerivWithinAt (fun s => P a c s x) (-(P a c t (drift χ r t x))) (Icc 0 S) t := by
  simp only [P,frame_apply,drift]
  have hd := (((ha t).mul_const x.1).add ((hc t).mul_const x.2)).prodMk
    (hasDerivWithinAt_const t.val (Icc 0 S) x.2)
  rw [show -2*χ t*a t*x.1 + -(a t*r t)*x.2 =
      -(a t*(2*χ t*x.1+r t*x.2)+c t*0) by ring] at hd
  simpa only [Prod.neg_mk, neg_zero, Pi.add_apply] using hd

variable {v : Domain S → Jet ℝ} {V : Domain S → Jet Point} {g : Point → Point}

theorem field_spatial (s : ℝ) (x : Point) :
    field (spatial a c v) s x = field v s (P a c s x) := by
  by_cases hs : s ∈ Icc 0 S
  · let t : Time S := ⟨s,hs⟩
    change field (spatial a c v) t x = field v t (P a c t x)
    rw [field_at _ t,field_at _ t]
    rfl
  · simp [field,EarlyTransport.read,hs]

theorem deriv_spatial (hv : Good K v) (t : Time S) (x u : Point) :
    fderiv ℝ (field (spatial a c v) t) x u =
      fderiv ℝ (field v t) (P a c t x) (P a c t u) := by
  rw [field_at v t,field_at _ t,(hv.hasFDerivAt t _).fderiv]
  exact DFunLike.congr_fun
    ((hv.hasFDerivAt t (P a c t x)).comp (f := P a c t) x (P a c t).hasFDerivAt).fderiv u

theorem along_frame (hv : Good K v)
    (ha : ∀ t : Time S, HasDerivWithinAt a (-2*χ t*a t) (Icc 0 S) t)
    (hc : ∀ t : Time S, HasDerivWithinAt c (-(a t*r t)) (Icc 0 S) t)
    (t : Time S) (x : Point) :
    HasDerivWithinAt (fun s => field v s (P a c t x) - field (spatial a c v) s x)
      (fderiv ℝ (field v t) (P a c t x) (P a c t (drift χ r t x))) (Icc 0 S) t := by
  let A : Domain S → Jet Point := fun p => (-(P a c p.1 (drift χ r p.1 x)),0)
  have hA : Transport.Trajectory S (field A) (fun s => P a c s x) := by
    intro s hs
    let u : Time S := ⟨s,hs⟩
    rw [show field A s = _ from field_at A u]
    exact frame_deriv ha hc u x
  have h := trajectory_shift hv hA t
  rw [field_at A t] at h
  simp only [A,map_neg,neg_neg] at h
  simp_rw [field_spatial]
  exact h

/-- The equation in the fixed physical coordinates, including the
unbounded linear drift and the kernel convolution on the entire plane. -/
def Physical (g : Point → Point) (ν χ r : ℝ → ℝ) (V : Domain S → Jet Point)
    (w : Domain S → Jet ℝ) : Prop :=
  ∀ t : Time S, ∀ x, HasDerivWithinAt (fun s => field w s x)
    (-(fderiv ℝ (field w t) x
      (ν t • Kernel.convolve g (field w t) x + field V t x + drift χ r t x))) (Icc 0 S) t

def kernel (g : Point → Point) (a c ν : ℝ → ℝ) (t : Time S) :=
  pushed g (a t) (c t) (ν t)

theorem transformed_velocity (hv : Good K v) (hp : ∀ t : Time S, 0 < a t)
    (hk : GoodKernel (S := S) M (kernel g a c ν))
    (t : Time S) (x : Point) :
    field (U (kernel g a c ν) (exterior a c V) v) t (P a c t x) =
      P a c t (ν t • Kernel.convolve g (field (spatial a c v) t) x + field V t x) := by
  rw [field_at _ t,field_at _ t,field_at _ t]
  apply jet_velocity (a := fun s => a s) (b := fun s => c s) (ν := fun s => ν s)
    (V := fun p => (V p).1) hp hk hv
  intro s z
  simp only [exterior,postJet,preJet,P,reverse_frame (hp s)]

/-- The two equations are equivalent, with no smallness hypothesis on
the linear drift and without differentiating the exterior field in time. -/
theorem equation_iff (hv : Good K v) (hp : ∀ t : Time S, 0 < a t)
    (ha : ∀ t : Time S, HasDerivWithinAt a (-2*χ t*a t) (Icc 0 S) t)
    (hc : ∀ t : Time S, HasDerivWithinAt c (-(a t*r t)) (Icc 0 S) t)
    (hk : GoodKernel (S := S) M (kernel g a c ν)) :
    Equation v (U (kernel g a c ν) (exterior a c V) v) ↔
      Physical g ν χ r V (spatial a c v) := by
  have at_x (t : Time S) (x : Point) :
      HasDerivWithinAt (fun s => field v s (P a c t x))
        (-(fderiv ℝ (field v t) (P a c t x)
          (field (U (kernel g a c ν) (exterior a c V) v) t (P a c t x)))) (Icc 0 S) t ↔
      HasDerivWithinAt (fun s => field (spatial a c v) s x)
        (-(fderiv ℝ (field (spatial a c v) t) x
          (ν t • Kernel.convolve g (field (spatial a c v) t) x + field V t x +
            drift χ r t x))) (Icc 0 S) t := by
    rw [transformed_velocity hv hp hk,deriv_spatial hv]
    have hs := along_frame hv ha hc t x
    constructor
    · intro h
      have h₁ := h.sub hs
      simp only [Pi.sub_def,sub_sub_cancel] at h₁
      simpa only [map_add,neg_add,sub_eq_add_neg] using h₁
    · intro h
      have h₁ := hs.add h
      simp only [Pi.add_def,sub_add_cancel] at h₁
      convert h₁ using 1
      simp only [map_add]
      abel
  constructor
  · exact fun h t x => (at_x t x).mp (h t _)
  · intro h t y
    have hy := (at_x t (reverseFrame (a t) (c t) y)).mpr (h t _)
    rwa [P,frame_reverse (hp t)] at hy

/-- The inverse frame is applied to the terminal jet only at time S. -/
def terminal (S : ℝ) (a c : ℝ → ℝ) (f : Point → Jet ℝ) (x : Point) : Jet ℝ :=
  ((f (reverseFrame (a S) (c S) x)).1,(f (reverseFrame (a S) (c S) x)).2.comp
    (reverseFrame (a S) (c S)))

theorem terminal_bound {f : Point → Jet ℝ}
    (hf : BoundJet b n K (fun p : Domain S => (f p.2).1)) :
    ∃ D : ℝ, BoundJet b n D (fun p : Domain S => (terminal S a c f p.2).1) := by
  let Q := reverseFrame (a S) (c S)
  exact ⟨_,pre (continuous_const (y := Q)) (le_max_left 1 ‖Q‖) (fun _ => le_max_right _ _) hf⟩

theorem spatial_terminal {f : Point → Jet ℝ} (hS : 0 ≤ S) (ha : 0 < a S)
    (ht : ∀ x, v (⟨S,right_mem_Icc.mpr hS⟩,x) = terminal S a c f x) (x : Point) :
    (spatial a c v (⟨S,right_mem_Icc.mpr hS⟩,x)).1 = (f x).1 := by
  simp only [spatial,preJet,P,ht,terminal,reverse_frame ha]
end Gsqg.EarlyCoordinates

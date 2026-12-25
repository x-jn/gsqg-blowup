module

public import Gsqg.EarlyUnique

@[expose] public section

/-!
# Uniform local existence for the physical early equation

Lemma 5.10. The physical coefficients are prescribed on the full interval
[0,T]. A common positive step works on every subinterval of this length
or shorter, for all terminal scalars within the given C² bound. Higher
regularity passes to the solution on that same step. No uniformity in
the cutoff, the strip parameters or the exponent is claimed.
-/

noncomputable section
open Set
namespace Gsqg.EarlyExistence
open EarlyKernel EarlyTensor EarlyCoordinates ScaledKernel EarlyTransport
open EarlyHigher (localTime input_of_le localTime_pos)
open EarlySmooth (jet jet_good solution_bdd)
open EarlyChain (Original)
variable {T s S K A M : ℝ} {n : ℕ}

/-- The local time u corresponds to the physical time s+u. -/
structure Slab (T s S : ℝ) : Prop where
  left : 0 ≤ s
  length : 0 ≤ S
  right : s + S ≤ T

namespace Slab
variable (J : Slab T s S)

def time (J : Slab T s S) (u : Time S) : Time T :=
  ⟨s+u,add_nonneg J.left u.property.1,(add_le_add_right u.property.2 s).trans J.right⟩

theorem cont : Continuous J.time := by unfold time; fun_prop

def restrict {E : Type} (J : Slab T s S) (u : Domain T → E) (p : Domain S) : E :=
  u (J.time p.1,p.2)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem bound {u : Domain T → E} (h : BddJet n K u) : BddJet n K (J.restrict u) := by
  induction n generalizing E with
  | zero =>
    rw [BddJet,BoundJet]
    exact ⟨h.cont.comp ((J.cont.comp continuous_fst).prodMk continuous_snd),
      fun p => h.bound _,by simp⟩
  | succ n ih =>
    exact BoundJet.succ (D := J.restrict (Dx u))
      (h.cont.comp ((J.cont.comp continuous_fst).prodMk continuous_snd))
      (fun p => h.bound _) (fun t x => h.has (J.time t) x) (ih h.deriv)

theorem good {u : Domain T → Jet E} (h : Good K u) : Good K (J.restrict u) :=
  ⟨h.cont.comp ((J.cont.comp continuous_fst).prodMk continuous_snd),
    fun _ => h.bound _,fun t => h.lip (J.time t),fun t => h.rem (J.time t)⟩

theorem kernel {k : Time T → Point → Point} (h : GoodKernel M k) :
    GoodKernel M (fun t => k (J.time t)) :=
  ⟨fun _ => h.integrable _,fun _ => h.bound _,h.cont.comp J.cont⟩

end Slab

def shift (s : ℝ) (a : ℝ → ℝ) (u : ℝ) : ℝ := a (s+u)

theorem shift_deriv (J : Slab T s S) {a : ℝ → ℝ} {b : Time T → ℝ}
    (h : ∀ t : Time T, HasDerivWithinAt a (b t) (Icc 0 T) t) (u : Time S) :
    HasDerivWithinAt (shift s a) (b (J.time u)) (Icc 0 S) u := by
  have hc : HasDerivWithinAt (fun r => s+r) 1 (Icc 0 S) u :=
    (hasDerivWithinAt_id u.val (Icc 0 S)).const_add s
  have hm : MapsTo (fun r => s+r) (Icc 0 S) (Icc 0 T) :=
    fun r hr => (J.time ⟨r,hr⟩).property
  simpa only [mul_one] using! (h (J.time u)).comp u.val hc hm

variable {g : Point → Point} {a c ν χ r : ℝ → ℝ} {V : Domain T → Point}

/-- Only these bounds enter the local time restriction. -/
structure Ready (T K M : ℝ) (g : Point → Point) (a c ν : ℝ → ℝ)
    (V : Domain T → Point) : Prop where
  size : 1 ≤ M
  data : 0 ≤ K
  kernel : GoodKernel (S := T) M (EarlyCoordinates.kernel g a c ν)
  outer : Good M (exterior a c (jet V))
  terminal : ∀ t : Time T, K * (max 1 ‖reverseFrame (a t) (c t)‖)^2 ≤ M

theorem prepare (hK : 0 ≤ K) (ha : ContinuousOn a (Icc 0 T)) (hp : ∀ t : Time T, 0 < a t)
    (hc : ContinuousOn c (Icc 0 T)) (hV : Good A (jet V)) (hA : 0 ≤ A)
    (hk : GoodKernel (S := T) M (EarlyCoordinates.kernel g a c ν)) :
    ∃ R : ℝ, Ready T K R g a c ν V := by
  have ha' : Continuous (fun t : Time T => a t) := continuousOn_iff_continuous_domRestrict.mp ha
  have hc' : Continuous (fun t : Time T => c t) := continuousOn_iff_continuous_domRestrict.mp hc
  have hne : ∀ t : Time T, a t ≠ 0 := fun t => (hp t).ne'
  have hQ : Continuous (fun t : Time T => reverseFrame (a t) (c t)) :=
    frame_continuous (ha'.inv₀ hne) (hc'.neg.div ha' hne)
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hQ.continuousOn
  obtain ⟨D,hD,he⟩ := exterior_good ha' hp hc' hA hV
  let R := max D (max M (K*(max 1 B)^2))
  have hd : D ≤ R := le_max_left _ _
  have hm : M ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨R,hD.trans hd,hK,increase_mass hk hm,he.mono hd,?_⟩
  intro t
  apply le_trans _ ((le_max_right _ _).trans (le_max_right D _))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (max_le_max le_rfl (hB t (mem_univ _))) _) hK

namespace Ready

variable (h : Ready T K M g a c ν V) (J : Slab T s S) {f : Point → ℝ}

include h in
theorem input (ht : S ≤ localTime M)
    (hf : BddJet 2 K (fun p : Domain S => f p.2)) :
    Input S M (EarlyCoordinates.kernel g (shift s a) (shift s c) (shift s ν))
      (exterior (shift s a) (shift s c) (jet (J.restrict V)))
      (EarlyCoordinates.terminal S (shift s a) (shift s c) (EarlySmooth.terminal f)) := by
  have hd : Good (S := S) K (fun p => EarlySmooth.terminal f p.2) :=
    jet_good h.data hf
  let Q := reverseFrame (shift s a S) (shift s c S)
  have hq := preJet_good h.data (le_max_left 1 ‖Q‖)
    (continuous_const (y := Q)) (fun _ => le_max_right _ _) hd
  exact input_of_le J.length h.size ht (J.kernel h.kernel)
    (J.good h.outer) (hq.mono (h.terminal (J.time ⟨S,right_mem_Icc.mpr J.length⟩)))

include h in
theorem exists_physical (ht : S ≤ localTime M)
    (hp : ∀ t : Time T, 0 < a t)
    (ha : ∀ t : Time T, HasDerivWithinAt a (-2*χ t*a t) (Icc 0 T) t)
    (hc : ∀ t : Time T, HasDerivWithinAt c (-(a t*r t)) (Icc 0 T) t)
    (hV : BddJet n A V)
    (hf₂ : BddJet 2 K (fun p : Domain S => f p.2))
    {B : ℝ} (hf : BddJet n B (fun p : Domain S => f p.2)) :
    ∃ W : Domain S → ℝ, (∃ D : ℝ, BddJet n D W) ∧
      (∀ x, W (⟨S,right_mem_Icc.mpr J.length⟩,x) = f x) ∧
      Original g (shift s ν) (shift s χ) (shift s r) (J.restrict V) W := by
  have h₀ := h.input J ht hf₂
  have h₁ (t : Time S) : HasDerivWithinAt (shift s a)
      (-2*shift s χ t*shift s a t) (Icc 0 S) t :=
    shift_deriv J (b := fun y => -2*χ y*a y) ha t
  have h₂ (t : Time S) : HasDerivWithinAt (shift s c)
      (-(shift s a t*shift s r t)) (Icc 0 S) t :=
    shift_deriv J (b := fun y => -(a y*r y)) hc t
  have h₃ : ContinuousOn (shift s a) (Icc 0 S) :=
    fun u hu => (h₁ ⟨u,hu⟩).continuousWithinAt
  have h₄ : ContinuousOn (shift s c) (Icc 0 S) :=
    fun u hu => (h₂ ⟨u,hu⟩).continuousWithinAt
  have h₅ (t : Time S) : 0 < shift s a t := hp (J.time t)
  obtain ⟨_,hx⟩ := exterior_bound h₃ h₅ h₄ (V := jet (J.restrict V)) (J.bound hV)
  obtain ⟨_,hy⟩ := terminal_bound (a := shift s a) (c := shift s c)
    (f := EarlySmooth.terminal f) hf
  obtain ⟨v,⟨hv,hterm,heq⟩,_⟩ := h₀.exists_unique
  obtain ⟨_,_,hb⟩ := solution_bdd h₀ hv (fun x => congrArg Prod.fst (hterm x)) heq hx hy
  refine ⟨fun p => (spatial (shift s a) (shift s c) v p).1,spatial_bound h₃ h₄ hb,
    spatial_terminal J.length (h₅ ⟨S,right_mem_Icc.mpr J.length⟩) hterm,?_⟩
  exact EarlyChain.physical_iff.mp
    ((EarlyCoordinates.equation_iff hv h₅ h₁ h₂ h₀.kernel).mp heq)

end Ready

section Uniqueness
variable {W Z : Domain S → ℝ} {V₀ : Domain S → Point} {L : ℝ}

/-- The physical uniqueness class needs a bounded continuous spatial
gradient, with no dependence on the Picard ball or on shortness of time. -/
theorem unique (hS : 0 ≤ S) (hp : ∀ t : Time S, 0 < a t)
    (ha : ∀ t : Time S, HasDerivWithinAt a (-2*χ t*a t) (Icc 0 S) t)
    (hc : ∀ t : Time S, HasDerivWithinAt c (-(a t*r t)) (Icc 0 S) t)
    (hk : GoodKernel (S := S) M (EarlyCoordinates.kernel g a c ν))
    (hV : BddJet 1 A V₀) (hw : BddJet 1 K W) (hz : BddJet 1 L Z)
    (he : Original g ν χ r V₀ W) (he' : Original g ν χ r V₀ Z)
    (ht : ∀ x, W (⟨S,right_mem_Icc.mpr hS⟩,x) = Z (⟨S,right_mem_Icc.mpr hS⟩,x)) :
    W = Z := by
  have ha' : ContinuousOn a (Icc 0 S) := fun u hu => (ha ⟨u,hu⟩).continuousWithinAt
  have hc' : ContinuousOn c (Icc 0 S) := fun u hu => (hc ⟨u,hu⟩).continuousWithinAt
  obtain ⟨_,hx⟩ := exterior_bound ha' hp hc' (V := jet V₀) hV
  obtain ⟨_,hw'⟩ := EarlyChain.lift_bdd ha' hp hc' hw
  obtain ⟨_,hz'⟩ := EarlyChain.lift_bdd ha' hp hc' hz
  have eqn {Y : Domain S → ℝ} {D : ℝ} (hy : BddJet 1 D (EarlyChain.liftScalar a c Y))
      (h : Original g ν χ r V₀ Y) :
      EarlyUnique.PDE (EarlyCoordinates.kernel g a c ν) (EarlyChain.liftField a c V₀)
        (EarlyChain.liftScalar a c Y) :=
    (EarlyChain.equation_iff hy hp ha hc).mpr (by rwa [EarlyChain.pull_lift hp])
  have heq := EarlyUnique.unique hS hk hw' hz'
    (ext := EarlyChain.liftField a c V₀) hx (eqn hw' he) (eqn hz' he') (fun x => ht _)
  exact (EarlyChain.pull_lift (c := c) hp W).symm.trans
    ((congrArg (EarlyChain.pull a c) heq).trans (EarlyChain.pull_lift hp Z))

end Uniqueness

/-- On any restart interval the constants controlling the coordinates
and the kernel are inherited from the original interval. -/
theorem Ready.unique_on (h : Ready T K M g a c ν V) (J : Slab T s S)
    (hp : ∀ t : Time T, 0 < a t)
    (ha : ∀ t : Time T, HasDerivWithinAt a (-2*χ t*a t) (Icc 0 T) t)
    (hc : ∀ t : Time T, HasDerivWithinAt c (-(a t*r t)) (Icc 0 T) t)
    (hV : BddJet 1 A V)
    {W Z : Domain S → ℝ} {D L : ℝ}
    (hw : BddJet 1 D W) (hz : BddJet 1 L Z)
    (he : Original g (shift s ν) (shift s χ) (shift s r) (J.restrict V) W)
    (he' : Original g (shift s ν) (shift s χ) (shift s r) (J.restrict V) Z)
    (ht : ∀ x, W (⟨S,right_mem_Icc.mpr J.length⟩,x) =
      Z (⟨S,right_mem_Icc.mpr J.length⟩,x)) :
    W = Z :=
  unique (a := shift s a) (c := shift s c) J.length (fun t => hp (J.time t))
    (shift_deriv J (b := fun t => -2*χ t*a t) ha)
    (shift_deriv J (b := fun t => -(a t*r t)) hc) (J.kernel h.kernel)
    (J.bound hV) hw hz he he' ht

variable {α d c₀ : ℝ} {ρ : ℝ → ℝ}

/-- The time step can be chosen with the actual cutoff gSQG kernel.
The shear is constructed by integration and its derivative is never
imposed as an external condition. -/
theorem gsqg_ready (hK : 0 ≤ K) (hA : 0 ≤ A) (hV : BddJet 2 A V)
    (ha : ContinuousOn a (Icc 0 T)) (hp : ∀ t : Time T, 0 < a t)
    (hr : ContinuousOn r (Icc 0 T)) (hν : ContinuousOn ν (Icc 0 T))
    (hα : 0 < α) (h1 : α < 1) (hd : 0 < d) (c₀ : ℝ)
    (hρ : ContDiff ℝ 2 ρ) (hs : ∀ x, 1 < |x| → ρ x = 0) :
    ∃ M, Ready T K M (Kernel.velocity (Kernel.potential α c₀ ρ d⁻¹))
      a (shear T a r) ν V := by
  have hc := shear_cont ha hr
  obtain ⟨_,_,hk⟩ := early_kernel (continuousOn_iff_continuous_domRestrict.mp ha) hp
    (continuousOn_iff_continuous_domRestrict.mp hc)
    (continuousOn_iff_continuous_domRestrict.mp hν) hα h1 hd c₀ hρ hs
  exact prepare hK ha hp hc (jet_good hA hV) hA hk

/-- Physical local well-posedness on every sufficiently short subinterval.
The same step works for all finite orders n+2 supported by the data.
The uniqueness conclusion compares against any solution with bounded
continuous first derivative, regardless of its bound. -/
theorem local_gsqg (hK : 0 ≤ K) (hA : 0 ≤ A) (hV : BddJet 2 A V)
    (ha : ∀ t : Time T, HasDerivWithinAt a (-2*χ t*a t) (Icc 0 T) t)
    (hp : ∀ t : Time T, 0 < a t)
    (hr : ContinuousOn r (Icc 0 T)) (hν : ContinuousOn ν (Icc 0 T))
    (hα : 0 < α) (h1 : α < 1) (hd : 0 < d) (c₀ : ℝ)
    (hρ : ContDiff ℝ 2 ρ) (hs : ∀ x, 1 < |x| → ρ x = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {s S : ℝ} (J : Slab T s S), S ≤ δ →
      ∀ {n : ℕ} {B D : ℝ} {f : Point → ℝ},
      BddJet (n+2) B V → BddJet 2 K (fun p : Domain S => f p.2) →
      BddJet (n+2) D (fun p : Domain S => f p.2) →
      ∃ W : Domain S → ℝ, (∃ L : ℝ, BddJet (n+2) L W) ∧
        (∀ x, W (⟨S,right_mem_Icc.mpr J.length⟩,x) = f x) ∧
        Original (Kernel.velocity (Kernel.potential α c₀ ρ d⁻¹))
          (shift s ν) (shift s χ) (shift s r) (J.restrict V) W ∧
        ∀ {P : ℝ} {Z : Domain S → ℝ}, BddJet 1 P Z →
          (∀ x, Z (⟨S,right_mem_Icc.mpr J.length⟩,x) = f x) →
          Original (Kernel.velocity (Kernel.potential α c₀ ρ d⁻¹))
            (shift s ν) (shift s χ) (shift s r) (J.restrict V) Z → W = Z := by
  have hca : ContinuousOn a (Icc 0 T) := fun t ht => (ha ⟨t,ht⟩).continuousWithinAt
  obtain ⟨M,h⟩ := gsqg_ready hK hA hV hca hp hr hν hα h1 hd c₀ hρ hs
  have hc := shear_deriv hca hr
  refine ⟨localTime M,localTime_pos h.size,?_⟩
  intro s S J hS n B D f hx hf₂ hf
  obtain ⟨W,⟨L,hw⟩,ht,he⟩ := h.exists_physical J hS hp ha hc hx hf₂ hf
  refine ⟨W,⟨L,hw⟩,ht,he,?_⟩
  intro P Z hz ht' he'
  exact h.unique_on J hp ha hc (EarlySmooth.restrict_order (by norm_num) hV)
    (EarlySmooth.restrict_order (by omega) hw) hz he he' (fun x => (ht x).trans (ht' x).symm)


end Gsqg.EarlyExistence

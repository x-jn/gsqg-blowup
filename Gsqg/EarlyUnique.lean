module

public import Gsqg.EarlySmooth
public import Gsqg.EarlyChain
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-!
# Stability of the early transport equation

In Lemma 5.10 and the early part of (S5) the difference of two scalar
solutions can be estimated on characteristics of the second velocity.
The bound uses only the first spatial derivative of the reference
solution. The comparison class is independent of the Picard ball.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal

namespace Gsqg.EarlyUnique
open EarlyHigher EarlyKernel EarlyTransport EarlyTensor EarlySmooth Transport

variable {S K L M A B : ℝ}

section Barrier

/-- Nonnegative derivative on a closed interval, with an existential
witness to avoid extending derivatives off the interval. -/
theorem increasing {F : ℝ → ℝ}
    (h : ∀ t ∈ Icc 0 S, ∃ v : ℝ, HasDerivWithinAt F v (Icc 0 S) t ∧ 0 ≤ v) :
    MonotoneOn F (Icc 0 S) := by
  choose! v hv hpos using h
  exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (HasDerivWithinAt.continuousOn hv)
    (fun t ht => (hv t (interior_subset ht)).mono interior_subset)
    (fun t ht => hpos t (interior_subset ht))

/-- If a barrier decreases sufficiently fast, it controls both signs of
the difference at every earlier time. -/
theorem backwards {F G H : ℝ → ℝ}
    (ht : ‖F S‖ ≤ G S)
    (hg : ∀ t ∈ Icc 0 S, HasDerivWithinAt G (-(H t)) (Icc 0 S) t)
    (hf : ∀ t ∈ Icc 0 S, ∃ v : ℝ, HasDerivWithinAt F v (Icc 0 S) t ∧ ‖v‖ ≤ H t)
    (t : Time S) : ‖F t‖ ≤ G t := by
  have h₁ : MonotoneOn (fun r => F r - G r) (Icc 0 S) := by
    apply increasing
    intro r hr
    obtain ⟨v,hv,hb⟩ := hf r hr
    rw [Real.norm_eq_abs,abs_le] at hb
    exact ⟨_,hv.sub (hg r hr),sub_nonneg.mpr hb.1⟩
  have h₂ : MonotoneOn (fun r => -F r - G r) (Icc 0 S) := by
    apply increasing
    intro r hr
    obtain ⟨v,hv,hb⟩ := hf r hr
    rw [Real.norm_eq_abs,abs_le] at hb
    exact ⟨_,hv.neg.sub (hg r hr),sub_nonneg.mpr (neg_le_neg hb.2)⟩
  have hs : S ∈ Icc 0 S := right_mem_Icc.mpr (t.property.1.trans t.property.2)
  rw [Real.norm_eq_abs,abs_le] at ht ⊢
  constructor
  · linarith [h₂ t.property hs t.property.2]
  · linarith [h₁ t.property hs t.property.2]

def weight (S R t : ℝ) := Real.exp (2*R*(S-t))

theorem weight_ge {R : ℝ} (hr : 0 ≤ R) (t : Time S) : 1 ≤ weight S R t :=
  Real.one_le_exp (mul_nonneg (by positivity) (sub_nonneg.mpr t.property.2))

theorem weight_deriv (S R t : ℝ) :
    HasDerivAt (weight S R) (weight S R t * (-2*R)) t := by
  have hd := (((hasDerivAt_id' t).const_sub S).const_mul (2*R)).exp
  simpa only [weight, mul_neg, mul_one, neg_mul] using! hd

/-- Halving the coefficient of an exponential bound costs only the
terminal error A and the integrated forcing error S B. -/
theorem halve {F : ℝ → ℝ} {D R : ℝ}
    (hD : 0 ≤ D) (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 0 ≤ R) (ht : ‖F S‖ ≤ A)
    (hf : ∀ t ∈ Icc 0 S, ∃ v : ℝ, HasDerivWithinAt F v (Icc 0 S) t ∧
      ‖v‖ ≤ R * (D * weight S R t) + B)
    (t : Time S) :
    ‖F t‖ ≤ (D/2 + (A + S*B)) * weight S R t := by
  let G := fun r => D/2*(weight S R r - 1) + (A + (S-r)*B)
  have hG : ∀ r ∈ Icc 0 S, HasDerivWithinAt G (-(R*(D*weight S R r) + B)) (Icc 0 S) r := by
    intro r _
    have hd := (((weight_deriv S R r).sub_const 1).const_mul (D/2)).add
      ((((hasDerivAt_id' r).const_sub S).mul_const B).const_add A)
    convert hd.hasDerivWithinAt using 1
    ring
  have hs : ‖F S‖ ≤ G S := by simpa [G,weight] using ht
  have h := backwards hs hG hf t
  refine h.trans ?_
  have hb := mul_nonneg t.property.1 hB
  have hp := mul_nonneg (add_nonneg hA (mul_nonneg (t.property.1.trans t.property.2) hB))
    (sub_nonneg.mpr (weight_ge hr t))
  unfold G
  linarith

end Barrier

variable {k : Time S → Point → Point} {ext ext' : Domain S → Point}
    {w z : Domain S → ℝ}

def velocity (k : Time S → Point → Point) (ext : Domain S → Point) (w : Domain S → ℝ)
    (p : Domain S) := conv scalar k w p + ext p

/-- No jet variable occurs in this equation. The velocity is the
time-dependent convolution plus the external field. -/
def PDE (k : Time S → Point → Point) (ext : Domain S → Point) (w : Domain S → ℝ) : Prop :=
  ∀ t : Time S, ∀ x, HasDerivWithinAt (fun r => read w r x)
    (-(Dx w (t,x) (velocity k ext w (t,x)))) (Icc 0 S) t

theorem pde_iff {v : Domain S → Jet ℝ} {e : Domain S → Jet Point}
    (hk : GoodKernel M k) (hv : Good K v) :
    Equation v (U k e v) ↔ PDE k (fun p => (e p).1) (fun p => (v p).1) := by
  have hu : field (U k e v) = read (velocity k (fun p => (e p).1) (fun p => (v p).1)) := by
    change read (fun p => (EarlyKernel.convolution k v p).1 + (e p).1) = _
    unfold velocity
    rw [← scalar_eq hk hv]
  constructor
  · intro h t x
    have he := h t x
    rw [hu, read_at, field_at v t] at he
    exact he
  · intro h t x
    rw [hu, read_at, field_at v t]
    exact h t x

/-- Global characteristics on the closed interval for an arbitrary
bounded C¹ velocity. No short-time bound applies to this statement. -/
theorem characteristic {u : Domain S → Point}
    (h : BddJet 1 K u) (t : Time S) (x : Point) :
    ∃ X, Trajectory S (read u) X ∧ X t = x := by
  let L := K.toNNReal
  have hS := t.property.1.trans t.property.2
  have hK := (norm_nonneg _).trans (h.bound (t,x))
  have hL : (L:ℝ) = K := Real.coe_toNNReal K hK
  have hp : IsPicardLindelof (read u) t x (L * S.toNNReal) 0 L L := by
    refine ⟨?_, fun z _ => read_cont h.cont z, ?_, ?_⟩
    · intro r hr
      apply LipschitzWith.lipschitzOnWith
      apply LipschitzWith.of_dist_le_mul
      intro y z
      rw [dist_eq_norm, dist_eq_norm, hL, read_at u ⟨r,hr⟩ y,read_at u ⟨r,hr⟩ z]
      exact h.succ_lip ⟨r,hr⟩ y z
    · intro r hr z _
      rw [hL, read_at u ⟨r,hr⟩ z]
      exact h.bound _
    · rw [NNReal.coe_mul, Real.coe_toNNReal S hS, NNReal.coe_zero, sub_zero, sub_zero]
      exact mul_le_mul_of_nonneg_left
        (max_le (sub_le_self _ t.property.1) t.property.2) L.coe_nonneg
  obtain ⟨Z,hZ,hZ'⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨Z,hZ',hZ⟩

theorem velocity_bounded (hk : GoodKernel M k) (he : BddJet 1 A ext)
    (hw : BddJet 1 K w) : BddJet 1 (M*K + A) (velocity k ext w) :=
  (scalar_bddJet hk hw.lower).add he

theorem velocity_diff {D : ℝ} (hk : GoodKernel M k) (hw : BddJet 1 K w)
    (hz : BddJet 1 L z) (t : Time S)
    (he : ∀ p, ‖ext p - ext' p‖ ≤ B) (hd : ∀ x, ‖w (t,x) - z (t,x)‖ ≤ D)
    (x : Point) :
    ‖velocity k ext w (t,x) - velocity k ext' z (t,x)‖ ≤ M*D + B := by
  unfold velocity
  rw [add_sub_add_comm]
  refine (norm_add_le _ _).trans (add_le_add ?_ (he _))
  let G := fun y => scalar (k t y) (w (t,x-y))
  let H := fun y => scalar (k t y) (z (t,x-y))
  have hg : Integrable G := conv_integrable scalar (hk.integrable t) hw.cont hw.bound (t,x)
  have hh : Integrable H := conv_integrable scalar (hk.integrable t) hz.cont hz.bound (t,x)
  change ‖(∫ y, G y) - (∫ y, H y)‖ ≤ M*D
  rw [← integral_sub hg hh]
  have hle (y : Point) : ‖G y - H y‖ ≤ ‖k t y‖ * D := by
    unfold G H
    rw [← map_sub]
    exact (scalar.le_opNorm₂ _ _).trans
      (mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) scalar_norm)
        (hd _) (norm_nonneg _) (norm_nonneg _))
  have h := norm_integral_le_of_norm_le ((hk.integrable t).norm.mul_const D)
    (Eventually.of_forall hle)
  rw [integral_mul_const] at h
  exact h.trans (mul_le_mul_of_nonneg_right (hk.bound t) ((norm_nonneg _).trans (hd x)))

/-- Along the second velocity the difference solves an inhomogeneous
transport equation with source Dw applied to the difference of velocities. -/
theorem difference_along (hw : BddJet 1 K w) (hz : BddJet 1 L z)
    (hp : PDE k ext w) (hq : PDE k ext' z) {X : ℝ → Point}
    (hX : Trajectory S (read (velocity k ext' z)) X) (t : Time S) :
    HasDerivWithinAt (fun r => read w r (X r) - read z r (X r))
      (Dx w (t,X t) (velocity k ext' z (t,X t) - velocity k ext w (t,X t))) (Icc 0 S) t := by
  have hd := hX t t.property
  rw [read_at _ t] at hd
  have ha := EarlyChain.derivative hw t (hp t (X t)) hd
  have hb := EarlyChain.derivative hz t (hq t (X t)) hd
  rw [map_sub]
  simpa only [Pi.sub_def, add_neg_cancel, sub_zero, sub_eq_add_neg, neg_zero, add_zero] using! ha.sub hb

theorem bound_step {D : ℝ} (hS : 0 ≤ S) (hk : GoodKernel M k)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hD : 0 ≤ D) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hw : BddJet 1 K w) (hz : BddJet 1 L z)
    (hp : PDE k ext w) (hq : PDE k ext' z)
    (ht : ∀ x, ‖w (⟨S,right_mem_Icc.mpr hS⟩,x) - z (⟨S,right_mem_Icc.mpr hS⟩,x)‖ ≤ A)
    (he : ∀ p, ‖ext p - ext' p‖ ≤ B)
    (hd : ∀ p, ‖w p - z p‖ ≤ D * weight S (K*M) p.1)
    {X : ℝ → Point} (hX : Trajectory S (read (velocity k ext' z)) X)
    (t : Time S) :
    ‖w (t,X t) - z (t,X t)‖ ≤ (D/2+(A+S*(K*B))) * weight S (K*M) t := by
  let F := fun r => read w r (X r) - read z r (X r)
  have hterm : ‖F S‖ ≤ A := by
    unfold F
    rw [read_at w ⟨S,right_mem_Icc.mpr hS⟩,read_at z ⟨S,right_mem_Icc.mpr hS⟩]
    exact ht (X S)
  have hf : ∀ r ∈ Icc 0 S, ∃ v : ℝ, HasDerivWithinAt F v (Icc 0 S) r ∧
      ‖v‖ ≤ K*M*(D*weight S (K*M) r) + K*B := by
    intro r hr
    let s : Time S := ⟨r,hr⟩
    refine ⟨_,difference_along hw hz hp hq hX s, ?_⟩
    apply ((Dx w (s,X s)).le_opNorm _).trans
    rw [norm_sub_rev, mul_assoc K M, ← mul_add]
    exact mul_le_mul (hw.deriv.bound _) (velocity_diff hk hw hz s he
      (fun x => hd (s,x)) (X s)) (norm_nonneg _) hK
  have hh := halve hD hA (mul_nonneg hK hB) (mul_nonneg hK hM) hterm hf t
  unfold F at hh
  rwa [read_at _ t,read_at _ t] at hh

/-- Continuous dependence for the early problem at a fixed scale,
on any closed interval of common existence. The exponential factor
does not depend on a norm of the second solution. -/
theorem stability {P : ℝ} (hS : 0 ≤ S) (hk : GoodKernel M k)
    (hw : BddJet 1 K w) (hz : BddJet 1 L z) (hx : BddJet 1 P ext')
    (hp : PDE k ext w) (hq : PDE k ext' z)
    (ht : ∀ x, ‖w (⟨S,right_mem_Icc.mpr hS⟩,x) - z (⟨S,right_mem_Icc.mpr hS⟩,x)‖ ≤ A)
    (he : ∀ p, ‖ext p - ext' p‖ ≤ B) (p : Domain S) :
    ‖w p - z p‖ ≤ 2*(A+S*(K*B)) * weight S (K*M) p.1 := by
  have hA := (norm_nonneg _).trans (ht 0)
  have hB := (norm_nonneg _).trans (he p)
  have hK := (norm_nonneg _).trans (hw.bound p)
  have hL := (norm_nonneg _).trans (hz.bound p)
  have hM := (integral_nonneg fun y => norm_nonneg _).trans (hk.bound p.1)
  let C := 2*(A+S*(K*B))
  have hC : 0 ≤ C := by unfold C; positivity
  let D (n : ℕ) := C + (1/2:ℝ)^n * (K+L)
  have hD (n : ℕ) : 0 ≤ D n := by unfold D; positivity
  have hi (n : ℕ) : ∀ q, ‖w q - z q‖ ≤ D n * weight S (K*M) q.1 := by
    induction n with
    | zero =>
      intro q
      refine (norm_sub_le _ _).trans ((add_le_add (hw.bound q) (hz.bound q)).trans ?_)
      refine le_trans ?_ (le_mul_of_one_le_right (hD 0) (weight_ge (mul_nonneg hK hM) q.1))
      simpa only [D,pow_zero,one_mul] using (show K+L ≤ C+(K+L) from le_add_of_nonneg_left hC)
    | succ n ih =>
      rintro ⟨t,x⟩
      obtain ⟨X,hX,rfl⟩ := characteristic (velocity_bounded hk hx hz) t x
      have hb := bound_step hS hk hM hK (hD n) hA hB hw hz hp hq ht he ih hX t
      rw [show D n/2 + (A+S*(K*B)) = D (n+1) by unfold D C; rw [pow_succ]; ring] at hb
      exact hb
  have hlim : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h := ((hlim.mul_const (K+L)).const_add C).mul_const (weight S (K*M) p.1)
  rw [zero_mul,add_zero] at h
  exact ge_of_tendsto h (Eventually.of_forall fun n => hi n p)

/-- Any two bounded C¹ solutions with a common terminal value coincide,
including solutions outside the ball used for the local construction. -/
theorem unique {P : ℝ} (hS : 0 ≤ S) (hk : GoodKernel M k)
    (hw : BddJet 1 K w) (hz : BddJet 1 L z) (hx : BddJet 1 P ext)
    (hp : PDE k ext w) (hq : PDE k ext z)
    (ht : ∀ x, w (⟨S,right_mem_Icc.mpr hS⟩,x) = z (⟨S,right_mem_Icc.mpr hS⟩,x)) :
    w = z := by
  funext p
  have h := stability (A := 0) (B := 0) hS hk hw hz hx hp hq
    (fun x => by rw [ht]; simp) (by simp) p
  simpa [sub_eq_zero] using h

/-- Scalar terminal data and a scalar solution. The uniqueness clause
ranges over every bounded C¹ solution. Higher spatial regularity of the
constructed solution is included separately. -/
theorem well_posed {f : Point → ℝ} {n : ℕ}
    (hS : 0 ≤ S) (hM : 1 ≤ M) (ht : S ≤ localTime M)
    (hk : GoodKernel M k) (he : BddJet (n+2) M ext)
    (hf : BddJet (n+2) M (fun p : Domain S => f p.2)) :
    ∃ w : Domain S → ℝ,
      (∃ C : ℝ, 0 ≤ C ∧ BddJet (n+2) C w) ∧
      (∀ x, w (⟨S,right_mem_Icc.mpr hS⟩,x) = f x) ∧ PDE k ext w ∧
      ∀ (z : Domain S → ℝ) (L : ℝ), BddJet 1 L z →
        (∀ x, z (⟨S,right_mem_Icc.mpr hS⟩,x) = f x) → PDE k ext z → z = w := by
  obtain ⟨v,⟨hv,hv₀,hp,C,hC,hb⟩,_⟩ := local_bdd hS hM ht hk he hf
  have hx := (pde_iff hk hv).mp hp
  have h₀ : ∀ x, (v (⟨S,right_mem_Icc.mpr hS⟩,x)).1 = f x :=
    fun x => congrArg Prod.fst (hv₀ x)
  refine ⟨fun p => (v p).1,⟨C,hC,hb⟩,h₀,hx,?_⟩
  intro z L hz hz₀ hq
  have hl : 1 ≤ n+2 := Nat.succ_le_succ (Nat.zero_le _)
  exact unique hS hk hz (restrict_order hl hb) (restrict_order hl he)
    hq hx (fun x => (hz₀ x).trans (h₀ x).symm)

end Gsqg.EarlyUnique

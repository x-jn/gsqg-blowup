module

public import Gsqg.EarlyCommutator

@[expose] public section

/-!
# Uniform strip estimates for the early commutators

In Lemma 5.10 the L¹ bound on a fixed cutoff kernel suffices for local
existence, but the a priori inequality needs a constant independent of
the cutoff. For a vertically supported input we use the translated-strip
mass bound from Lemma 6.2(e), also for every mixed spatial derivative.
-/

noncomputable section
open Set Filter Topology MeasureTheory Module
namespace Gsqg.EarlyVelocity
open EarlyKernel EarlyTensor EarlyHigher EarlyCommutator EarlyTransport Partials

local instance planeHaar : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  infer_instance

variable {T K M B C A R : ℝ} {n m i j : ℕ}

/-- The full-plane convolution is only paired with scalars supported
in the band |Y| ≤ R. No horizontal support bound occurs. -/
def Strip (R C : ℝ) (g : Point → Point) : Prop :=
  ∀ (f : Field) (B : ℝ), 0 ≤ B → (∀ y, |f y| ≤ B) →
    (∀ y : Point, R < |y.2| → f y = 0) → ∀ x, ‖Kernel.convolve g f x‖ ≤ C*B

theorem strip_gsqg {α : ℝ} {ρ : ℝ → ℝ}
    (ha : 0 < α) (h1 : α < 1) (hr : 0 < R) (c : ℝ) (hρ : ContDiff ℝ 2 ρ)
    (hs : ∀ t, 1 < |t| → ρ t = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, 0 ≤ σ →
      Strip R C (Kernel.velocity (Kernel.potential α c ρ σ)) := by
  obtain ⟨L,hL,hl⟩ := Kernel.velocity_bounds α c hρ hs
  have hh : 0 < 1-α := sub_pos.mpr h1
  refine ⟨L*((8/(1-α)+4*(1+1/α))*R^(1-α)),by positivity,?_⟩
  intro σ hσ f B hB hb hsupport x
  let S := {z : Point | |z.2 - x.2| ≤ R}
  let g := Kernel.velocity (Kernel.potential α c ρ σ)
  have hm : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  obtain ⟨hi,hmass⟩ := Kernel.strip_mass ha h1 hr x.2
  have hsi : Integrable (S.indicator (Kernel.singular α)) :=
    integrable_indicator_iff hm |>.mpr hi
  have hbound : ∀ᵐ z : Point, ‖f (x-z) • g z‖ ≤
      (B*L)*S.indicator (Kernel.singular α) z := by
    filter_upwards [show ∀ᵐ z : Point, z ≠ 0 from by simp [ae_iff]] with z hz
    by_cases h : z ∈ S
    · rw [indicator_of_mem h,norm_smul,Real.norm_eq_abs,mul_assoc]
      exact mul_le_mul (hb _) (hl σ hσ z hz).1 (norm_nonneg _) hB
    · have he : R < |(x-z).2| := by
        rw [Prod.snd_sub,abs_sub_comm]
        exact lt_of_not_ge h
      rw [hsupport _ he,zero_smul,norm_zero,indicator_of_notMem h,mul_zero]
  have h := norm_integral_le_of_norm_le (hsi.const_mul (B*L)) hbound
  rw [integral_const_mul,integral_indicator hm] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hmass (mul_nonneg hB hL.le)).trans_eq (by ring))

section Support

theorem coord_vanish {f : Field} (hf : ∀ y : Point, R < |y.2| → f y = 0)
    (k : Fin 2) (y : Point) (hy : R < |y.2|) : coord k f y = 0 := by
  have he : f =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
    filter_upwards [continuous_snd.abs.continuousAt.eventually (lt_mem_nhds hy)]
      with z hz
    exact hf z hz
  unfold coord
  rw [he.fderiv_eq]
  simp

theorem iter_vanish {f : Field} (hf : ∀ y : Point, R < |y.2| → f y = 0)
    (k : Fin 2) (n : ℕ) : ∀ y : Point, R < |y.2| → (coord k)^[n] f y = 0 := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact coord_vanish ih k

theorem mixed_vanish {f : Field} (hf : ∀ y : Point, R < |y.2| → f y = 0)
    (i j : ℕ) : ∀ y : Point, R < |y.2| → mixed i j f y = 0 :=
  iter_vanish (iter_vanish hf 1 j) 0 i

end Support

section Commutation

variable {k : Time T → Point → Point} {u w : Domain T → ℝ}
    {V F : Domain T → Point}

def partialField (i : Fin 2) (u : Domain T → ℝ) (p : Domain T) :=
  coord i (fun y => u (p.1,y)) p.2

theorem conv_bdd (hk : GoodKernel M k) (hu : BddJet n K u) :
    BddJet n (M*K) (conv scalar k u) := by
  cases n with
  | zero =>
    rw [BddJet,BoundJet]
    refine ⟨conv_continuous scalar hk hu.cont hu.bound,fun p => ?_,by simp⟩
    simpa only [one_mul,mul_comm K M] using conv_bound scalar hk scalar_norm hu.bound p
  | succ n => exact scalar_bddJet hk hu.lower

/-- No derivatives are paid on the L¹ kernel. -/
theorem partial_conv (hk : GoodKernel M k) (hu : BddJet (n+1) K u)
    (L : Point →L[ℝ] ℝ) (i : Fin 2) :
    partialField i (fun p => L (conv scalar k u p)) =
      fun p => L (conv scalar k (partialField i u) p) := by
  funext p
  have hc := (conv_bdd hk hu).has p.1 p.2
  have hd := (L.hasFDerivAt.comp p.2 hc).fderiv
  rw [conv_Dx scalar hk hu.lower] at hd
  let e := Basis.finTwoProd ℝ i
  let P := scalar.precompR Point
  have hi := conv_integrable P (hk.integrable p.1) hu.deriv.cont hu.deriv.bound p
  let E := ContinuousLinearMap.apply ℝ Point e
  have hh : E (conv P k (Dx u) p) = conv scalar k (partialField i u) p :=
    (E.integral_comp_comm hi).symm
  change fderiv ℝ (L ∘ fun y => conv scalar k u (p.1,y)) p.2 e = _
  rw [hd]
  exact congrArg L hh

theorem iter_conv (hk : GoodKernel M k) (hu : BddJet n K u)
    (L : Point →L[ℝ] ℝ) (i : Fin 2) :
    (partialField i)^[n] (fun p => L (conv scalar k u p)) =
      fun p => L (conv scalar k ((partialField i)^[n] u) p) := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,partial_conv hk hu,Function.iterate_succ_apply]
    exact ih (EarlyRestart.coord_bdd hu i)

theorem iterate_at (i : Fin 2) (n : ℕ) (u : Domain T → ℝ) (t : Time T) (x : Point) :
    (partialField i)^[n] u (t,x) = (coord i)^[n] (fun y => u (t,y)) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    unfold partialField
    exact congrArg (fun f => coord i f x) (funext ih)

theorem field_at_values (u : Domain T → ℝ) (i j : ℕ) :
    (partialField 0)^[i] ((partialField 1)^[j] u) =
      fun p => values u p.1 p.2 i j := by
  funext p
  rcases p with ⟨t,x⟩
  rw [iterate_at]
  simp_rw [iterate_at]
  rfl

theorem mixed_conv (hk : GoodKernel M k) (hu : BddJet m K u) (L : Point →L[ℝ] ℝ)
    (t : Time T) (x : Point) (hij : i+j ≤ m) :
    values (fun p => L (conv scalar k u p)) t x i j =
      L (conv scalar k (fun p => values u p.1 p.2 i j) (t,x)) := by
  have hj := EarlySmooth.restrict_order (by omega : j ≤ m) hu
  have hh : BddJet i K ((partialField 1)^[j] u) := by
    have he : (partialField 1)^[j] u = fun p : Domain T =>
        (coord 1)^[j] (fun y => u (p.1,y)) p.2 :=
      funext fun p => iterate_at 1 j u _ _
    rw [he]
    exact EarlyRestart.iter_bdd (EarlySmooth.restrict_order hij hu) 1
  have he := congrArg (fun f => (partialField 0)^[i] f) (iter_conv hk hj L 1)
  rw [iter_conv hk hh,field_at_values,field_at_values] at he
  exact congrFun he (t,x)

/-- Mixed partials of the whole vector convolution, in the two component
convention of st:cw. -/
theorem vvalues_conv (hk : GoodKernel M k) (hu : BddJet m K u)
    (t : Time T) (x : Point) (hij : i+j ≤ m) :
    vvalues (conv scalar k u) t x i j =
      Kernel.convolve (k t) (fun y => values u t y i j) x :=
  Prod.ext (mixed_conv hk hu (ContinuousLinearMap.fst ℝ ℝ ℝ) t x hij)
    (mixed_conv hk hu (ContinuousLinearMap.snd ℝ ℝ ℝ) t x hij)

end Commutation

section Addition
variable {u w : Domain T → ℝ} {V F : Domain T → Point}

theorem partial_add (hu : BddJet (n+1) K u) (hw : BddJet (n+1) B w) (i : Fin 2) :
    partialField i (u+w) = partialField i u + partialField i w := by
  funext p
  exact congrArg (fun L : Point →L[ℝ] ℝ => L (Basis.finTwoProd ℝ i))
    ((hu.has p.1 p.2).add (hw.has p.1 p.2)).fderiv

theorem iter_add (hu : BddJet n K u) (hw : BddJet n B w) (i : Fin 2) :
    (partialField i)^[n] (u+w) = (partialField i)^[n] u + (partialField i)^[n] w := by
  induction n generalizing u w with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply,partial_add hu hw]
    exact ih (EarlyRestart.coord_bdd hu i) (EarlyRestart.coord_bdd hw i)

theorem mixed_add (hu : BddJet m K u) (hw : BddJet m B w)
    (t : Time T) (x : Point) (hij : i+j ≤ m) :
    values (u+w) t x i j = values u t x i j + values w t x i j := by
  have hj : j ≤ m := by omega
  have hu' : BddJet i K ((partialField 1)^[j] u) := by
    rw [show (partialField 1)^[j] u = fun p : Domain T =>
        (coord 1)^[j] (fun y => u (p.1,y)) p.2 from funext fun p => iterate_at 1 j u _ _]
    exact EarlyRestart.iter_bdd (EarlySmooth.restrict_order hij hu) 1
  have hw' : BddJet i B ((partialField 1)^[j] w) := by
    rw [show (partialField 1)^[j] w = fun p : Domain T =>
        (coord 1)^[j] (fun y => w (p.1,y)) p.2 from funext fun p => iterate_at 1 j w _ _]
    exact EarlyRestart.iter_bdd (EarlySmooth.restrict_order hij hw) 1
  have he := congrArg (fun f => (partialField 0)^[i] f)
    (iter_add (EarlySmooth.restrict_order hj hu) (EarlySmooth.restrict_order hj hw) 1)
  rw [iter_add hu' hw',field_at_values,field_at_values,field_at_values] at he
  exact congrFun he (t,x)

theorem fst_bdd (h : BddJet n K V) : BddJet n K (fun p => (V p).1) := by
  have hh := EarlyCoordinates.post (A := fun _ => ContinuousLinearMap.fst ℝ ℝ ℝ)
    continuous_const zero_le_one (fun _ => ContinuousLinearMap.norm_fst_le _ _ _) h
  rw [one_mul] at hh
  exact hh

theorem snd_bdd (h : BddJet n K V) : BddJet n K (fun p => (V p).2) := by
  have hh := EarlyCoordinates.post (A := fun _ => ContinuousLinearMap.snd ℝ ℝ ℝ)
    continuous_const zero_le_one (fun _ => ContinuousLinearMap.norm_snd_le _ _ _) h
  rw [one_mul] at hh
  exact hh

theorem vvalues_bound (h : BddJet m K V) (t : Time T) (x : Point) (hij : i+j ≤ m) :
    ‖vvalues V t x i j‖ ≤ K := by
  have hj : 0+i+j ≤ m := by omega
  exact norm_prod_le_iff.mpr
    ⟨(EarlyRestart.mixed_bdd (fst_bdd h) hj).bound (t,x),
      (EarlyRestart.mixed_bdd (snd_bdd h) hj).bound (t,x)⟩

theorem vvalues_add (hV : BddJet m K V) (hF : BddJet m B F)
    (t : Time T) (x : Point) (hij : i+j ≤ m) :
    vvalues (V+F) t x i j = vvalues V t x i j + vvalues F t x i j :=
  Prod.ext (mixed_add (fst_bdd hV) (fst_bdd hF) t x hij)
    (mixed_add (snd_bdd hV) (snd_bdd hF) t x hij)
end Addition

section Estimate

open EarlyBootstrap (jetNorm)
variable {k : Time T → Point → Point} {u w : Domain T → ℝ} {V : Domain T → Point}
    {N H : ℝ} {p P : ℝ → ℝ}

theorem velocity_bdd (hk : GoodKernel M k) (hu : BddJet m K u) (hv : BddJet m B V) :
    BddJet m (M*K + B) (EarlyUnique.velocity k V u) :=
  (conv_bdd hk hu).add hv

theorem weighted_conv (hk : GoodKernel M k) (hu : BddJet m K u)
    (t : Time T) (x : Point) (hs : Scale N (p t) (P t) H)
    (hstrip : Strip R C (k t)) (hsupp : ∀ y : Point, R < |y.2| → u (t,y) = 0)
    (hij : i+j ≤ m) :
    wt N (p t) (P t) i j * ‖vvalues (conv scalar k u) t x i j‖ ≤
      C * jetNorm N p P (EarlyRestart.D m u) t := by
  let q := wt N (p t) (P t) i j
  have hq : 0 < q := hs.wt_pos i j
  let U := jetNorm N p P (EarlyRestart.D m u) t
  have hU : 0 ≤ U := EarlyBootstrap.jetNorm_nonneg _ hs.npos hs.ppos hs.peak_pos
  rw [vvalues_conv hk hu t x hij]
  have hh := hstrip (fun y => values u t y i j) (U/q) (div_nonneg hU hq.le)
    (fun y => (le_div_iff₀' hq).mpr (values_bound hu t hs y i j hij))
    (mixed_vanish (f := fun y => u (t,y)) hsupp i j) x
  refine (mul_le_mul_of_nonneg_left hh hq.le).trans_eq ?_
  change q*(C*(U/q)) = C*U
  rw [mul_left_comm, mul_div_cancel₀ _ hq.ne']

theorem velocity_bound (hk : GoodKernel M k) (hu : BddJet m K u) (hv : BddJet m B V)
    (t : Time T) (x : Point) (hs : Scale N (p t) (P t) H)
    (hstrip : Strip R C (k t)) (hsupp : ∀ y : Point, R < |y.2| → u (t,y) = 0)
    (hb : ∀ i j, i+j ≤ m → ‖vvalues V t x i j‖ ≤ A) :
    VelocityBound m N (p t) (P t) A C (jetNorm N p P (EarlyRestart.D m u) t)
      (vvalues (EarlyUnique.velocity k V u) t x) := by
  intro i j hij
  change wt N (p t) (P t) i j * ‖vvalues (conv scalar k u + V) t x i j‖ ≤ _
  rw [vvalues_add (conv_bdd hk hu) hv t x hij, add_comm (vvalues _ _ _ _ _)]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (hs.wt_pos i j).le).trans ?_
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left (hb i j hij) (hs.wt_pos i j).le)
    (weighted_conv hk hu t x hs hstrip hsupp hij)

end Estimate

section Background
open EarlyBootstrap (jetNorm)
variable {k : Time T → Point → Point} {u b : Domain T → ℝ} {V : Domain T → Point}
    {N H L : ℝ} {p P : ℝ → ℝ}

theorem ordinary_conv (hk : GoodKernel M k) (hb : BddJet m B b) (t : Time T) (x : Point)
    (hstrip : Strip R C (k t)) (hsupp : ∀ y : Point, R < |y.2| → b (t,y) = 0)
    (hij : i+j ≤ m) : ‖vvalues (conv scalar k b) t x i j‖ ≤ C*B := by
  have hB := (norm_nonneg _).trans (hb.bound (t,x))
  rw [vvalues_conv hk hb t x hij]
  apply hstrip _ _ hB _ (mixed_vanish (f := fun y => b (t,y)) hsupp i j)
  intro y
  rw [← Real.norm_eq_abs]
  exact (EarlyRestart.mixed_bdd (i := i) (j := j) (n := 0) hb (by omega)).bound (t,y)

theorem velocity_split (hk : GoodKernel M k) (hu : BddJet m K u) (hb : BddJet m B b)
    (V : Domain T → Point) :
    EarlyUnique.velocity k V (u+b) =
      EarlyUnique.velocity k (EarlyUnique.velocity k V b) u := by
  funext p
  have hi := conv_integrable scalar (hk.integrable p.1) hu.cont hu.bound p
  have hj := conv_integrable scalar (hk.integrable p.1) hb.cont hb.bound p
  change (∫ z, scalar (k p.1 z) (u (p.1,p.2-z) + b (p.1,p.2-z))) + V p = _
  simp_rw [map_add]
  rw [integral_add hi hj,add_assoc]
  rfl

/-- Splitting the actual velocity into the velocity of the perturbation,
the background velocity and the external field. -/
theorem combined_bound (hk : GoodKernel M k) (hu : BddJet m K u)
    (hb : BddJet m B b) (hv : BddJet m L V)
    (t : Time T) (x : Point) (hs : Scale N (p t) (P t) H)
    (hstrip : Strip R C (k t)) (hus : ∀ y : Point, R < |y.2| → u (t,y) = 0)
    (hbs : ∀ y : Point, R < |y.2| → b (t,y) = 0)
    (he : ∀ i j, i+j ≤ m → ‖vvalues V t x i j‖ ≤ A) :
    VelocityBound m N (p t) (P t) (C*B+A) C (jetNorm N p P (EarlyRestart.D m u) t)
      (vvalues (EarlyUnique.velocity k V (u+b)) t x) := by
  rw [velocity_split hk hu hb V]
  apply velocity_bound hk hu (velocity_bdd hk hb hv) t x hs hstrip hus
  intro i j hij
  change ‖vvalues (conv scalar k b + V) t x i j‖ ≤ _
  rw [vvalues_add (conv_bdd hk hb) hv t x hij]
  exact (norm_add_le _ _).trans
    (add_le_add (ordinary_conv hk hb t x hstrip hbs hij) (he i j hij))

end Background

section Scaling
variable {g : Point → Point} {ν : Time T → ℝ}

def scaled (ν : Time T → ℝ) (g : Point → Point) (t : Time T) (z : Point) :=
  ν t • g z

theorem scaled_good (hg : Integrable g) (hν : Continuous ν) :
    ∃ M, GoodKernel M (scaled ν g) := by
  obtain ⟨D,hD⟩ := isCompact_univ.exists_bound_of_continuousOn hν.continuousOn
  refine ⟨_,ScaledKernel.goodKernel_of_dominated (hg.norm.const_mul D)
    (fun t => (hg.smul (ν t)).aestronglyMeasurable) ?_ ?_⟩
  · intro t
    apply Eventually.of_forall
    intro z
    rw [scaled,norm_smul]
    exact mul_le_mul_of_nonneg_right (hD t (mem_univ _)) (norm_nonneg _)
  · exact Eventually.of_forall fun z => hν.smul continuous_const

theorem scaled_conv (ν : Time T → ℝ) (g : Point → Point) (t : Time T)
    (f : Field) (x : Point) :
    Kernel.convolve (scaled ν g t) f x = ν t • Kernel.convolve g f x := by
  unfold Kernel.convolve scaled
  simp_rw [smul_comm (f (x-_)) (ν t)]
  rw [integral_smul]

theorem scaled_strip (ν : Time T → ℝ) (t : Time T) (h : Strip R C g) :
    Strip R (|ν t| * C) (scaled ν g t) := by
  intro f B hB hb hs x
  rw [scaled_conv,norm_smul,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h f B hB hb hs x) (abs_nonneg _)

theorem scaled_velocity (ν : Time T → ℝ) (g : Point → Point)
    (V : Domain T → Point) (u : Domain T → ℝ) :
    EarlyUnique.velocity (scaled ν g) V u =
      fun p => ν p.1 • Kernel.convolve g (fun y => u (p.1,y)) p.2 + V p := by
  funext p
  change Kernel.convolve (scaled ν g p.1) (fun y => u (p.1,y)) p.2 + V p = _
  rw [scaled_conv]

end Scaling
end Gsqg.EarlyVelocity

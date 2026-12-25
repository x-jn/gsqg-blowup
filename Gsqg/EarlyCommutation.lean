module

public import Gsqg.EarlyUnique
public import Gsqg.Partials

@[expose] public section

/-!
# Derivatives along early characteristics at the last available order

For (st:comm) in Lemma 5.10, let X be a characteristic of the whole
velocity U, including the linear drift. Differentiate the scalar identity
on the translated curves X+h e. The coefficient of the possibly
nondifferentiable gradient is U(X)−U(X+h e), zero at h=0. A single
dominated limit therefore gives the identity for the next derivative
without taking any further spatial derivative of the gradient.
-/

noncomputable section
open Set Filter Topology MeasureTheory Module
namespace Gsqg.EarlyCommutation
open EarlyKernel EarlyTensor ScaledKernel Transport
open EarlyTransport (read_at)
variable {s S K L B : ℝ}

theorem integrate {a b : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (g t) (Icc a b) t)
    (hg : ContinuousOn g (Icc a b)) :
    ∫ t in a..b, g t = f b - f a := by
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (HasDerivWithinAt.continuousOn hf)
    (fun x hx => (hf x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
    (hg.intervalIntegrable_of_Icc hab)

/-- A parameter derivative of a closed-interval evolution. Only the
slope measured from zero is bounded, not a Lipschitz seminorm on pairs. -/
theorem swap {F G : ℝ → ℝ → ℝ} {f g : ℝ → ℝ}
    (he : ∀ h t, t ∈ Icc s S → HasDerivWithinAt (F h) (G h t) (Icc s S) t)
    (hG : ∀ h, ContinuousOn (G h) (Icc s S))
    (hg : ContinuousOn g (Icc s S))
    (hf : ∀ t ∈ Icc s S, HasDerivAt (fun h => F h t) (f t) 0)
    (hd : ∀ t ∈ Icc s S, HasDerivAt (fun h => G h t) (g t) 0)
    (hb : ∀ h t, t ∈ Icc s S → ‖G h t - G 0 t‖ ≤ B * ‖h‖) :
    ∀ t ∈ Icc s S, HasDerivWithinAt f (g t) (Icc s S) t := by
  have hi (t : ℝ) (ht : t ∈ Icc s S) : f t = (∫ x in s..t, g x) + f s := by
    have hsub : Icc s t ⊆ Icc s S := Icc_subset_Icc le_rfl ht.2
    have heq (h : ℝ) : ∫ x in s..t, G h x = F h t - F h s :=
      integrate ht.1 (fun x hx => (he h x (hsub hx)).mono hsub) ((hG h).mono hsub)
    let μ := volume.restrict (Ioc s t)
    have hint (h : ℝ) : Integrable (G h) μ :=
      ((hG h).mono hsub).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    let Q := fun h x => slope (fun u => G u x) (0:ℝ) h
    have hQ : Tendsto (fun h => ∫ x, Q h x ∂μ) (𝓝[≠] (0:ℝ)) (𝓝 (∫ x, g x ∂μ)) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun _ => B)
      · refine Eventually.of_forall fun h => ?_
        simp only [Q,slope_def_module]
        exact ((hint h).sub' (hint 0)).aestronglyMeasurable.const_smul (h-0)⁻¹
      · filter_upwards [self_mem_nhdsWithin] with h hh
        have hne : h ≠ 0 := hh
        apply (ae_restrict_iff' measurableSet_Ioc).mpr
        refine Eventually.of_forall fun x hx => ?_
        simp only [Q,slope_def_module,sub_zero,norm_smul,norm_inv]
        exact (mul_le_mul_of_nonneg_left (hb h x (hsub (Ioc_subset_Icc_self hx)))
          (inv_nonneg.mpr (norm_nonneg _))).trans_eq (by
            rw [mul_comm B,inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hne)])
      · exact integrableOn_const (by finiteness)
      · apply (ae_restrict_iff' measurableSet_Ioc).mpr
        exact Eventually.of_forall fun x hx =>
          hasDerivAt_iff_tendsto_slope.mp (hd x (hsub (Ioc_subset_Icc_self hx)))
    have hEq (h : ℝ) : (∫ x, Q h x ∂μ) =
        slope (fun d => F d t - F d s) (0:ℝ) h := by
      simp only [Q,slope_def_module,integral_smul,integral_sub (hint h) (hint 0)]
      rw [← heq h,← heq 0,intervalIntegral.integral_of_le ht.1,
        intervalIntegral.integral_of_le ht.1]
    simp_rw [hEq] at hQ
    have hF := (hf t ht).sub (hf s (left_mem_Icc.mpr (ht.1.trans ht.2)))
    have he' := tendsto_nhds_unique (hasDerivAt_iff_tendsto_slope.mp hF) hQ
    rw [intervalIntegral.integral_of_le ht.1]
    exact sub_eq_iff_eq_add.mp he'
  intro t ht
  have := Fact.mk ht
  have h : HasDerivWithinAt (fun b => ∫ x in s..b, g x) (g t) (Icc s S) t :=
    intervalIntegral.integral_hasDerivWithinAt_right
    ((hg.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1)
    (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
    (hg.continuousWithinAt ht)
  exact (h.add_const (f s)).congr_of_mem hi ht

variable {u F : Domain S → ℝ} {V : Domain S → Point}
    {X : ℝ → Point}

/-- The linear part of the velocity may grow at infinity. Only its
spatial derivative must have a uniform bound. -/
structure Regular (B : ℝ) (V : Domain S → Point) : Prop where
  cont : Continuous V
  has : ∀ t x, HasFDerivAt (fun y => V (t,y)) (Dx V (t,x)) x
  continuous : Continuous (Dx V)
  bound : ∀ p, ‖Dx V p‖ ≤ B

theorem Regular.lip (h : Regular B V) (t : Time S) (x y : Point) :
    ‖V (t,x)-V (t,y)‖ ≤ B*‖x-y‖ :=
  (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (h.has t z).hasFDerivWithinAt)
    (fun z _ => h.bound (t,z)) (mem_univ y) (mem_univ x)

def Law (s : ℝ) (V : Domain S → Point) (u F : Domain S → ℝ) : Prop :=
  ∀ t : Time S, s ≤ t.val → ∀ x,
    HasDerivWithinAt (fun r => EarlyTransport.read u r x) (F (t,x) - Dx u (t,x) (V (t,x)))
      (Icc s S) t

def translated (u F : Domain S → ℝ) (V : Domain S → Point) (d : Point)
    (p : Domain S) : ℝ :=
  F (p.1,p.2+d) + Dx u (p.1,p.2+d) (V p - V (p.1,p.2+d))

def comm (u F : Domain S → ℝ) (V : Domain S → Point) (e : Point)
    (p : Domain S) : ℝ :=
  Dx F p e - Dx u p (Dx V p e)

def direction (e : Point) (u : Domain S → ℝ) (p : Domain S) : ℝ :=
  Dx u p e

theorem translated_cont (hu : BddJet 1 K u) (hF : BddJet 1 L F) (hV : Regular B V)
    (d : Point) : Continuous (translated u F V d) := by
  have h : Continuous (fun p : Domain S => (p.1,p.2+d)) :=
    continuous_fst.prodMk (continuous_snd.add continuous_const)
  exact (hF.cont.comp h).add ((hu.deriv.cont.comp h).clm_apply (hV.cont.sub (hV.cont.comp h)))

theorem comm_cont (hu : BddJet 1 K u) (hF : BddJet 1 L F) (hV : Regular B V)
    (e : Point) : Continuous (comm u F V e) :=
  (hF.deriv.cont.clm_apply continuous_const).sub
    (hu.deriv.cont.clm_apply (hV.continuous.clm_apply continuous_const))

theorem translated_bound (hu : BddJet 1 K u) (hF : BddJet 1 L F) (hV : Regular B V)
    (e : Point) (p : Domain S) (h : ℝ) :
    ‖translated u F V (h • e) p - translated u F V ((0:ℝ) • e) p‖ ≤
      ((L + K*B)*‖e‖)*‖h‖ := by
  rcases p with ⟨t,x⟩
  simp only [translated,zero_smul,add_zero,sub_self,map_zero,add_sub_right_comm]
  have hK := (norm_nonneg _).trans (hu.bound (t,x))
  have h₁ := hF.succ_lip t (x+h • e) x
  have h₂ := hV.lip t x (x+h • e)
  rw [add_sub_cancel_left,norm_smul] at h₁
  rw [sub_add_cancel_left,norm_neg,norm_smul] at h₂
  exact ((norm_add_le _ _).trans (add_le_add h₁ (((Dx u (t,x+h • e)).le_opNorm _).trans
    (mul_le_mul (hu.deriv.bound _) h₂ (norm_nonneg _) hK)))).trans_eq (by ring)

theorem linear_path (x e : Point) : HasDerivAt (fun h : ℝ => x+h • e) e 0 := by
  simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const e).const_add x

theorem translated_deriv (hu : BddJet 1 K u) (hF : BddJet 1 L F) (hV : Regular B V)
    (e : Point) (p : Domain S) :
    HasDerivAt (fun h : ℝ => translated u F V (h • e) p) (comm u F V e p) 0 := by
  rcases p with ⟨t,x⟩
  have h₁ := (hF.has t x).comp_hasDerivAt_of_eq 0 (linear_path x e) (by simp)
  have h₂ := (hV.has t x).comp_hasDerivAt_of_eq 0 (linear_path x e) (by simp)
  let A := fun h : ℝ => Dx u (t,x+h • e)
  let Y := fun h : ℝ => V (t,x+h • e)
  have ha : Tendsto A (𝓝[≠] (0:ℝ)) (𝓝 (Dx u (t,x))) := by
    have h : Continuous A := hu.deriv.cont.comp (continuous_const.prodMk
      (continuous_const.add (continuous_id.smul continuous_const)))
    simpa [A] using h.continuousAt (x := 0) |>.tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  have hY : Tendsto (slope Y 0) (𝓝[≠] (0:ℝ)) (𝓝 (Dx V (t,x) e)) :=
    hasDerivAt_iff_tendsto_slope.mp h₂
  have hcl : Continuous (fun q : (Point →L[ℝ] ℝ) × Point => q.1 q.2) :=
    continuous_fst.clm_apply continuous_snd
  have h₃ : HasDerivAt (fun h : ℝ => A h (Y h - V (t,x))) (Dx u (t,x) (Dx V (t,x) e)) 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    have ht := (hcl.tendsto _).comp (ha.prodMk_nhds hY)
    have hY₀ : Y 0 = V (t,x) := by simp [Y]
    change Tendsto (fun b => slope (fun h => A h (Y h - V (t,x))) 0 b) _ _
    simpa only [Function.comp_def,slope_def_module,hY₀,sub_self,map_zero,sub_zero,map_smul] using ht
  have h₄ := h₁.sub h₃
  simp only [Pi.sub_def,Function.comp_def,A,Y] at h₄
  convert h₄ using 1
  funext h
  simp only [translated,map_sub]
  abel
  rfl

/-- The material derivative is interpreted along whole-slab
characteristics, over the closed suffix where the equation holds. -/
def Along (s : ℝ) (V : Domain S → Point) (u F : Domain S → ℝ) : Prop :=
  ∀ X, Trajectory S (EarlyTransport.read V) X →
    ∀ t : Time S, s ≤ t.val →
      HasDerivWithinAt (fun r => EarlyTransport.read u r (X r))
        (F (t,X t)) (Icc s S) t

theorem read_along {f : Domain S → ℝ} (hf : Continuous f)
    (hX : Trajectory S (EarlyTransport.read V) X) :
    ContinuousOn (fun t => EarlyTransport.read f t (X t)) (Icc 0 S) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have he : (Icc 0 S).domRestrict (fun t => EarlyTransport.read f t (X t)) =
      (fun t : Time S => f (t,X t)) := funext fun t => read_at f t _
  rw [he]
  exact hf.comp (continuous_id.prodMk
    (continuousOn_iff_continuous_domRestrict.mp (HasDerivWithinAt.continuousOn hX)))

theorem Law.translate (h : Law s V u F) (hs : 0 ≤ s) (hu : BddJet 1 K u)
    (hX : Trajectory S (EarlyTransport.read V) X) (d : Point)
    (t : Time S) (ht : s ≤ t.val) :
    HasDerivWithinAt (fun r => EarlyTransport.read u r (X r+d))
      (translated u F V d (t,X t)) (Icc s S) t := by
  have h₁ := hX t t.property
  rw [read_at V t] at h₁
  have h₂ := (EarlyChain.shift hu t (h₁.add_const d)).mono (Icc_subset_Icc hs le_rfl)
  have h₃ := h₂.add (h t ht (X t+d))
  simp only [Pi.add_def,sub_add_cancel] at h₃
  apply h₃.congr_deriv
  simp only [translated,map_sub]
  abel

theorem Law.along (h : Law s V u F) (hs : 0 ≤ s) (hu : BddJet 1 K u) :
    Along s V u F := by
  intro X hX t ht
  simpa only [translated,add_zero,sub_self,map_zero] using h.translate hs hu hX 0 t ht

theorem Law.raise (h : Law s V u F) (hs : 0 ≤ s) (hu : BddJet 1 K u)
    (hF : BddJet 1 L F) (hV : Regular B V) (e : Point) :
    Along s V (direction e u) (comm u F V e) := by
  intro X hX t ht
  have hsub : Icc s S ⊆ Icc 0 S := Icc_subset_Icc hs le_rfl
  let A := fun (d : ℝ) r => EarlyTransport.read u r (X r + d • e)
  let G := fun (d : ℝ) r => EarlyTransport.read (translated u F V (d • e)) r (X r)
  have hG (d : ℝ) : ContinuousOn (G d) (Icc s S) :=
    (read_along (translated_cont hu hF hV _) hX).mono hsub
  let f := fun r => EarlyTransport.read (direction e u) r (X r)
  let g := fun r => EarlyTransport.read (comm u F V e) r (X r)
  have hg : ContinuousOn g (Icc s S) := (read_along (comm_cont hu hF hV e) hX).mono hsub
  rw [← read_at (comm u F V e) t]
  refine swap (F := A) (f := f) (g := g) (B := (L+K*B)*‖e‖) ?_ hG hg ?_ ?_ ?_
    t ⟨ht,t.property.2⟩
  · intro d r hr
    unfold G
    rw [read_at _ ⟨r,hsub hr⟩]
    exact h.translate hs hu hX _ ⟨r,hsub hr⟩ hr.1
  · intro r hr
    let a : Time S := ⟨r,hsub hr⟩
    change HasDerivAt (fun d => EarlyTransport.read u a (X a+d • e))
      (EarlyTransport.read (direction e u) a (X a)) 0
    simp_rw [read_at u a,read_at (direction e u) a]
    exact (hu.has a (X a)).comp_hasDerivAt_of_eq 0 (linear_path (X a) e) (by simp)
  · intro r hr
    let a : Time S := ⟨r,hsub hr⟩
    change HasDerivAt (fun d => EarlyTransport.read (translated u F V (d • e)) a (X a))
      (EarlyTransport.read (comm u F V e) a (X a)) 0
    simp_rw [read_at _ a]
    exact translated_deriv hu hF hV e (a,X a)
  · intro d r hr
    unfold G
    rw [read_at _ ⟨r,hsub hr⟩,read_at _ ⟨r,hsub hr⟩]
    exact translated_bound hu hF hV e (⟨r,hsub hr⟩,X r) d

/-- Any field below the top order has one more available derivative.
Its material derivative can again be read in Eulerian coordinates. -/
theorem Along.law (h : Along s V u F) (hs : 0 ≤ s) (hu : BddJet 1 K u)
    (hex : ∀ t : Time S, ∀ x, ∃ X, Trajectory S (EarlyTransport.read V) X ∧ X t = x) :
    Law s V u F := by
  intro t ht x
  obtain ⟨X,hX,rfl⟩ := hex t x
  have h₁ := hX t t.property
  rw [read_at V t] at h₁
  have h₂ := (EarlyChain.shift hu t h₁).mono (Icc_subset_Icc hs le_rfl)
  simpa only [Pi.sub_def,sub_sub_cancel] using (h X hX t ht).sub h₂

open EarlyCoordinates

variable {χ r a c : ℝ → ℝ}

/-- The unbounded physical velocity with its linear part restored. -/
def full (χ r : ℝ → ℝ) (V : Domain S → Point) (p : Domain S) :=
  drift χ r p.1 p.2 + V p

def linear (χ r : ℝ → ℝ) (s : ℝ) : Mat :=
  frame (2*χ s) (r s) - frame 0 0

theorem linear_eq (t : ℝ) (x : Point) : linear χ r t x = drift χ r t x := by
  simp [linear,frame_apply,drift]

theorem full_deriv (hv : BddJet 1 B V) (t : Time S) (x : Point) :
    HasFDerivAt (fun y => full χ r V (t,y)) (linear χ r t + Dx V (t,x)) x := by
  have h := (linear χ r t).hasFDerivAt (x := x) |>.add (hv.has t x)
  simpa only [Pi.add_def,linear_eq] using! h

theorem full_regular (hv : BddJet 1 B V)
    (hχ : ContinuousOn χ (Icc 0 S)) (hr : ContinuousOn r (Icc 0 S)) :
    ∃ D, Regular D (full χ r V) := by
  have hl : Continuous (fun t : Time S => linear χ r t) :=
    (frame_continuous (continuous_const.mul (continuousOn_iff_continuous_domRestrict.mp hχ))
      (continuousOn_iff_continuous_domRestrict.mp hr)).sub continuous_const
  obtain ⟨A,hA⟩ := isCompact_univ.exists_bound_of_continuousOn hl.continuousOn
  have he : Dx (full χ r V) = fun p => linear χ r p.1 + Dx V p :=
    funext fun p => (full_deriv hv p.1 p.2).fderiv
  refine ⟨A+B,?_,?_,?_,?_⟩
  · have hc := ((hl.comp (continuous_fst (Y := Point))).clm_apply continuous_snd).add hv.cont
    simpa only [full,Function.comp_def,linear_eq,Pi.add_def] using! hc
  · intro t x
    rw [he]
    exact full_deriv hv t x
  · rw [he]
    exact (hl.comp continuous_fst).add hv.deriv.cont
  · rw [he]
    exact fun p => (norm_add_le _ _).trans (add_le_add (hA p.1 (mem_univ _)) (hv.deriv.bound p))

theorem inverse_path {Y : ℝ → Point} (t : Time S) {v : Point} (hp : 0 < a t)
    (ha : HasDerivWithinAt a (-2*χ t*a t) (Icc 0 S) t)
    (hc : HasDerivWithinAt c (-(a t*r t)) (Icc 0 S) t)
    (hy : HasDerivWithinAt Y (P a c t v) (Icc 0 S) t) :
    HasDerivWithinAt (fun s => reverseFrame (a s) (c s) (Y s))
      (drift χ r t (reverseFrame (a t) (c t) (Y t)) + v) (Icc 0 S) t := by
  have hy₁ : HasDerivWithinAt (fun s => (Y s).1) (P a c t v).1 (Icc 0 S) t := hy.fst
  have hy₂ : HasDerivWithinAt (fun s => (Y s).2) (P a c t v).2 (Icc 0 S) t := hy.snd
  have h₁ := (hy₁.sub (hc.mul hy₂)).div ha hp.ne'
  have h₂ := h₁.prodMk hy₂
  convert h₂ using 1
  · funext s
    simp only [reverseFrame,frame_apply,Pi.div_apply,Pi.sub_apply,Pi.mul_apply]
    ext <;> simp
    ring
  · simp only [reverseFrame,frame_apply,P,drift]
    ext <;> simp
    field_simp
    ring

/-- Use the inverse frame to obtain whole-plane characteristics without
requiring a uniform bound on the original velocity. -/
theorem characteristics (hv : BddJet 1 B V) (hp : ∀ t : Time S, 0 < a t)
    (ha : ∀ t : Time S, HasDerivWithinAt a (-2*χ t*a t) (Icc 0 S) t)
    (hc : ∀ t : Time S, HasDerivWithinAt c (-(a t*r t)) (Icc 0 S) t)
    (t : Time S) (x : Point) :
    ∃ X, Trajectory S (EarlyTransport.read (full χ r V)) X ∧ X t = x := by
  have ha' : ContinuousOn a (Icc 0 S) := fun t ht => (ha ⟨t,ht⟩).continuousWithinAt
  have hc' : ContinuousOn c (Icc 0 S) := fun t ht => (hc ⟨t,ht⟩).continuousWithinAt
  obtain ⟨D,hD⟩ := exterior_bound ha' hp hc' (V := EarlySmooth.jet V) hv
  obtain ⟨Y,hY,hy⟩ := EarlyUnique.characteristic
    (u := EarlyChain.liftField a c V) hD t (P a c t x)
  refine ⟨fun s => reverseFrame (a s) (c s) (Y s),?_,?_⟩
  · intro s hs
    let u : Time S := ⟨s,hs⟩
    have h := hY u u.property
    rw [read_at _ u] at h
    rw [read_at _ u]
    exact inverse_path u (v := V (u,reverseFrame (a u) (c u) (Y u))) (hp u) (ha u) (hc u) h
  · change reverseFrame (a t) (c t) (Y t) = x
    rw [hy,P,reverse_frame (hp t)]

end Gsqg.EarlyCommutation

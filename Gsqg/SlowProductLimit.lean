module

public import Gsqg.SlowProduct
public import Gsqg.SlowFamily

@[expose] public section

/-!
# Continuity of products on the slow interval

For §5.11 Step 2 we retain the weighted Fourier coefficients in a
common Bochner space. The changing weights cancel inside each product
up to a ratio bounded by one. Pushing the product through frequency
addition contracts the L¹ difference even when the two weights differ.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace Gsqg.SlowProductLimit
open SlowStrip SlowProduct SlowProduct.Product SlowSynthesis VerticalJet

section Transfer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The distribution of a pair coefficient under frequency addition. -/
def Represents (M : ℝ × ℝ → V) (u : ℝ → V) : Prop :=
  ∀ s : Set ℝ, MeasurableSet s →
    (∫ k in s, u k) = ∫ z in (fun z : ℝ × ℝ => z.1+z.2) ⁻¹' s, M z ∂volume.prod volume

theorem represents_of_tests {A : ℝ × ℝ → V} {u : ℝ → V}
    (h : ∀ φ : ℝ → ℂ, Measurable φ → (∀ k, ‖φ k‖ ≤ 1) →
      (∫ z, φ (z.1+z.2) • A z ∂volume.prod volume) = ∫ k, φ k • u k) :
    Represents A u := by
  intro s hs
  let S := fun z : ℝ × ℝ => z.1+z.2
  have hS : Measurable S := measurable_add
  let φ := s.indicator (fun _ => (1 : ℂ))
  have hm : Measurable φ := measurable_const.indicator hs
  have hb (k) : ‖φ k‖ ≤ 1 := by by_cases hk : k ∈ s <;> simp [φ,hk]
  have hu : (fun k => φ k • u k) = s.indicator u := by
    funext k
    by_cases hk : k ∈ s <;> simp [φ,hk]
  have hA : (fun z => φ (S z) • A z) = (S ⁻¹' s).indicator A := by
    funext z
    by_cases hz : S z ∈ s <;> simp [φ,hz]
  have ht := h φ hm hb
  change (∫ z, φ (S z) • A z ∂volume.prod volume) = _ at ht
  rw [hA,hu,integral_indicator (hS hs),integral_indicator hs] at ht
  exact ht.symm

variable [CompleteSpace V]

theorem difference_bound {A B : ℝ × ℝ → V} {u v : ℝ →₁[volume] V}
    (ha : Integrable A (volume.prod volume)) (hb : Integrable B (volume.prod volume))
    (hu : Represents A u) (hv : Represents B v) :
    ‖u - v‖ ≤ ∫ z, ‖A z - B z‖ ∂volume.prod volume := by
  obtain ⟨H,hH,hp,ht⟩ := push_sum (ha.sub hb)
  have hh := represents_of_tests ht
  have he : (fun k => u k - v k) =ᵐ[volume] H := by
    have hi := L1.integrable_coeFn u
    have hj := L1.integrable_coeFn v
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (hi.sub hj) hH ?_
    intro s hs _
    rw [integral_sub hi.integrableOn hj.integrableOn,hu s hs,hv s hs,hh s hs,
      ← integral_sub ha.integrableOn hb.integrableOn]
    rfl
  rw [L1.norm_eq_integral_norm]
  refine (integral_congr_ae ?_).trans_le hp
  filter_upwards [(Lp.coeFn_sub u v).trans he] with k hk
  exact congrArg norm hk

set_option maxHeartbeats 600000 in
theorem represents_op {p : Scales} (b : Product p V V V) (f g : p.Space V) :
    Represents (b.M f g) (b.op f g) := by
  have hi := b.integrable f g
  obtain ⟨H,hH,_,ht⟩ := push_sum hi
  have he : b.op f g = hH.toL1 H := by
    apply synthesis_injective
    intro t x
    rw [b.op_apply]
    have hh := push_apply hi hH _ (test_meas t x) (test_bound t x)
      (ht _ (test_meas t x) (test_bound t x)) t
    symm
    refine Eq.trans ?_ (hh.trans ?_)
    · apply integral_congr_ae
      filter_upwards [hH.coeFn_toL1] with k hk
      simp only [wave,test,Scales.Symbol.raw,hk,p.clamp_eq,mul_smul,Complex.coe_smul]
    · refine Eq.trans ?_ (integral_prod_bilin (b.B t) (integrable_wave f t x)
        (integrable_wave g t x))
      exact integral_congr_ae (Eventually.of_forall fun z => b.test_eq f g t x z)
  rw [he]
  intro s hs
  exact (integral_congr_ae (ae_restrict_of_ae hH.coeFn_toL1)).trans
    (represents_of_tests ht s hs)

end Transfer

section Continuity

open SlowFixedContinuous (retime)

abbrev Space (T : ℝ) (E : Set ℝ) [CompactSpace E] (m : ℕ) :=
  ℝ →₁[volume] C(Icc (0:ℝ) T, Jet E m)

variable {X : Type*} [TopologicalSpace X] {T d : ℝ}
  {Z : X → {p : Scales // p.T = T}}
  {E : Set ℝ} [CompactSpace E] {m : ℕ}
  {c : X → C(Icc (0:ℝ) T, ℂ)}
  (hbar : Continuous (fun x : X × Icc (0:ℝ) T => (retime (Z x.1)).bar x.2))
  (hd : ∀ x, (retime (Z x)).c = d)

include hbar hd

theorem weight (k : ℝ) :
    Continuous (fun x : X × Icc (0:ℝ) T => (retime (Z x.1)).weight k x.2) := by
  simp only [Scales.weight,Scales.exponent,Scales.radius,hd]
  exact (continuous_const.add (hbar.mul continuous_const)).mul
    ((((continuous_const.sub (continuous_snd.subtypeVal.div_const T)).mul
      (continuous_const.mul hbar)).mul continuous_const).rexp)

set_option maxHeartbeats 600000 in
theorem fiber (hc : Continuous c) (z : ℝ × ℝ)
    (u v : C(Icc (0:ℝ) T, Jet E m)) :
    Continuous (Y := C(Icc (0:ℝ) T, Jet E m)) (fun x : X => ((profiles (p := retime (Z x)) E m (c x)).fiber z u v :
      C(Icc (0:ℝ) T, Jet E m))) := by
  let Φ : X → C(Icc (0:ℝ) T, Jet E m) := fun x =>
    (profiles (p := retime (Z x)) E m (c x)).fiber z u v
  refine ContinuousMap.continuous_of_continuous_uncurry Φ ?_
  have h (k : ℝ) (w : C(Icc (0:ℝ) T, Jet E m)) :
      Continuous (fun x : X × Icc (0:ℝ) T =>
        ((retime (Z x.1)).weight k x.2)⁻¹ • w x.2) :=
    ((weight hbar hd k).inv₀ (fun x => ((retime (Z x.1)).weight_pos k x.2).ne')).smul
      (w.continuous.comp continuous_snd)
  exact (weight hbar hd (z.1 + z.2)).smul
    (((hc.comp continuous_fst).eval continuous_snd).smul
      (((prodCLM E m).continuous.comp (h z.1 u)).clm_apply (h z.2 v)))

variable [FirstCountableTopology X]

set_option maxHeartbeats 1000000 in
theorem fixed (hc : Continuous c) (f g : Space T E m) :
    Continuous (Y := Space T E m) (fun x => ((profiles (p := retime (Z x)) E m (c x)).op f g :
      Space T E m)) := by
  let b := fun x => profiles (p := retime (Z x)) E m (c x)
  have hb : Continuous (fun x => (b x).C) := hc.norm.mul continuous_const
  apply continuous_iff_continuousAt.mpr
  intro a
  let K := (b a).C + 1
  have he : ∀ᶠ x in 𝓝 a, (b x).C ≤ K :=
    hb.continuousAt.eventually (ge_mem_nhds (by unfold K; linarith))
  let A : X → ℝ × ℝ → C(Icc (0:ℝ) T, Jet E m) := fun x z => ((b x).M f g z : C(Icc (0:ℝ) T, Jet E m))
  let F := fun x z => ‖A x z - A a z‖
  have hi (x) : Integrable (F x) (volume.prod volume) :=
    (((b x).integrable f g).sub ((b a).integrable f g)).norm
  have ht : Tendsto (fun x => ∫ z, F x z ∂volume.prod volume) (𝓝 a) (𝓝 0) := by
    rw [← integral_zero (α := ℝ × ℝ) (G := ℝ) (μ := volume.prod volume)]
    apply tendsto_integral_filter_of_dominated_convergence
      (fun z : ℝ × ℝ => (2*K) * ‖f z.1‖ * ‖g z.2‖)
      (Eventually.of_forall fun x => (hi x).1) _
      (((L1.integrable_coeFn f).norm.const_mul (2*K)).mul_prod (L1.integrable_coeFn g).norm)
    · refine Eventually.of_forall fun z => ?_
      have ht : Continuous (fun x => A x z) := fiber hbar hd hc z (f z.1) (g z.2)
      simpa only [F,sub_self,norm_zero] using
        (ht.continuousAt (x := a)).sub_const (A a z) |>.norm
    · filter_upwards [he] with x hx
      refine Eventually.of_forall fun z => ?_
      have hil (y) (hy : (b y).C ≤ K) : ‖A y z‖ ≤ K * ‖f z.1‖ * ‖g z.2‖ :=
        ((b y).fiber_bound z _ _).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hy (norm_nonneg _)) (norm_nonneg _))
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans ((add_le_add (hil x hx) (hil a (by unfold K; linarith))).trans_eq
        (by ring))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (fun x =>
    difference_bound ((b x).integrable f g) ((b a).integrable f g)
      (represents_op (b x) f g) (represents_op (b a) f g)) ht




omit hbar hd [FirstCountableTopology X] in
theorem move_left {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (A : X → V →L[ℂ] V →L[ℂ] V) (K : X → ℝ) (hK : Continuous K)
    (hB : ∀ x f g, ‖A x f g‖ ≤ K x * ‖f‖ * ‖g‖)
    (h : ∀ f g, Continuous (fun x => A x f g))
    {f : X → V} (hf : Continuous f) (g : V) :
    Continuous (fun x => A x (f x) g) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  have ht : Tendsto (fun x => K x * ‖f x - f a‖ * ‖g‖) (𝓝 a) (𝓝 0) := by
    have hu : Continuous (fun x => K x * ‖f x - f a‖ * ‖g‖) :=
      (hK.mul (hf.sub (continuous_const (y := f a))).norm).mul continuous_const
    simpa only [sub_self,norm_zero,mul_zero,zero_mul] using hu.tendsto a
  have hdif : Tendsto (fun x => A x (f x) g - A x (f a) g) (𝓝 a) (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) ht
    have hh := hB x (f x - f a) g
    rw [map_sub] at hh
    rw [sub_zero]
    exact hh
  have hs := hdif.add ((h (f a) g).tendsto a)
  rw [zero_add] at hs
  exact hs.congr' (Eventually.of_forall fun x => sub_add_cancel _ _)

set_option maxHeartbeats 800000 in
theorem varying {f : X → Space T E m} (hc : Continuous c) (hf : Continuous f)
    (g : Space T E m) :
    Continuous (Y := Space T E m)
      (fun x => (profiles (p := retime (Z x)) E m (c x)).op (f x) g) := by
  let b := fun x => profiles (p := retime (Z x)) E m (c x)
  exact move_left (V := Space T E m) (fun x => (b x).op) (fun x => (b x).C)
    (hc.norm.mul continuous_const) (fun x => (b x).mul_bound)
    (fixed hbar hd hc) hf g

theorem jet {f : X → Space T E m} (hf : Continuous f) (g : Space T E m) :
    Continuous (Y := Space T E m) (fun x => (jetProduct E m (retime (Z x))).op (f x) g) :=
  varying hbar hd (continuous_const (y := (1 : C(Icc (0:ℝ) T, ℂ)))) hf g

/-- Successive products with the exterior Taylor coefficients. The
inputs can be arbitrary, including off the diagonal. -/
theorem power {f : X → Space T E m} (hf : Continuous f)
    (n : ℕ) (u : Fin n → Space T E m) :
    Continuous (Y := Space T E m)
      (fun x => seeded (jetProduct E m (retime (Z x))).op (f x) n u) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    exact jet hbar hd (ih (Fin.init u)) (u (Fin.last n))

theorem shear (hc : Continuous c) (j : ℕ) (f : Fin (j+2) → Space T E m) :
    Continuous (Y := Space T E m) (fun x =>
      SlowProduct.shear (profiles (p := retime (Z x)) E m (c x)).op j f) := by
  cases j with
  | zero => exact fixed hbar hd hc (f 0) (f 1)
  | succ j => exact continuous_const (y := (0 : Space T E m))

variable {P : X → ℕ → Space T E m} {Q : X → Series (Space T E m)}

/-- The degree-one feedback from the first vertical derivative. -/
theorem feedback (hP : ∀ q, Continuous (fun x => P x q)) (f : Space T E m) :
    Continuous (Y := Space T E m)
      (fun x => (jetProduct E m (retime (Z x))).op (P x 0) f) :=
  jet hbar hd (hP 0) f

/-- Strong continuity at every multilinear degree of the assembled flux. -/
theorem higher (hP : ∀ q, Continuous (fun x => P x q)) (hc : Continuous c)
    (hQ : ∀ j u, Continuous (fun x => Q x j u)) (j : ℕ) (f : Fin (j+2) → Space T E m) :
    Continuous (Y := Space T E m) (fun x =>
      assemble (jetProduct E m (retime (Z x))).op (Q x)
        (profiles (p := retime (Z x)) E m (c x)).op (P x) j f) := by
  have hn : Continuous (fun x => normalized (P x) (j+2)) :=
    (hP (j+1)).const_smul (((j+2).factorial : ℂ)⁻¹)
  exact ((hQ j f).add (shear hbar hd hc j f)).add (power hbar hd hn (j+2) f)

end Continuity

end Gsqg.SlowProductLimit

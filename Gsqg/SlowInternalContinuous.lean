module

public import Gsqg.SlowFamily
public import Gsqg.SlowInternal

@[expose] public section

/-!
# Strong continuity of the slow internal response

For §5.11 Step 2 we keep the input paths in their weighted coordinates.
The Fourier push under summation is contractive on differences of the
weighted integrands. This argument permits a varying analytic radius
and a varying frequency scale with no frequency-uniform convergence of
the mode kernels.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace Gsqg.SlowInternalContinuous
open SlowStrip SlowSynthesis SlowPush SlowProduct

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Identify the output selected by inverse synthesis on all measurable
frequency sets. This identity no longer tests against a scale-dependent
phase multiplier. -/
theorem represents {p : Scales} (a : Kernel p n E) (f : Fin n → p.Space E) :
    Push.Represents volume (a.input f) (a.op f) := by
  let S := fun k : Fin n → ℝ => ∑ i, k i
  have hS : Measurable S := by unfold S; fun_prop
  have hi := a.integrable f
  obtain ⟨H,hH,ht,_⟩ := Push.push hS (sum_ac a.arity) hi
  have h : a.op f = hH.toL1 H := by
    apply synthesis_injective (p := p)
    intro t x
    rw [a.op_apply]
    symm
    have hm := Product.test_meas t x
    have hb := Product.test_bound t x
    have hh := (Product.eval_integral hH hm hb t).symm.trans
      ((congrArg (fun u : C(p.I,E) => u t) (ht _ hm hb).symm).trans
        (Product.eval_integral hi (hm.comp hS) (fun k => hb (S k)) t))
    refine Eq.trans ?_ (hh.trans ?_)
    · apply integral_congr_ae
      filter_upwards [hH.coeFn_toL1] with k hk
      simp only [wave,Product.test,Scales.Symbol.raw,hk,p.clamp_eq,mul_smul,Complex.coe_smul]
    · exact integral_congr_ae (ae_of_all _ (a.test_eq f t x))
  rw [h]
  intro s hs
  exact (setIntegral_congr_ae hs (hH.coeFn_toL1.mono fun _ hk _ => hk)).trans
    (Push.represents_of_tests ht s hs)

/-- Contractivity of vector-valued addition-push in the L¹ distance. -/
theorem push_bound {M N : (Fin n → ℝ) → E} {f g : ℝ →₁[volume] E}
    (hn : 0 < n) (hM : Integrable M (tuples n)) (hN : Integrable N (tuples n))
    (hf : Push.Represents volume M f) (hg : Push.Represents volume N g) :
    ‖f-g‖ ≤ ∫ k, ‖M k - N k‖ ∂tuples n := by
  let S := fun k : Fin n → ℝ => ∑ i, k i
  have hS : Measurable S := by unfold S; fun_prop
  obtain ⟨H,hH,ht,hp⟩ := Push.push hS (sum_ac hn) (hM.sub hN)
  have he : (⇑(f-g)) =ᵐ[volume] H := by
    refine (Lp.coeFn_sub f g).trans ?_
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _
      ((L1.integrable_coeFn f).sub (L1.integrable_coeFn g)) hH ?_
    intro s hs _
    simp only [Pi.sub_apply]
    rw [integral_sub (L1.integrable_coeFn f).integrableOn (L1.integrable_coeFn g).integrableOn,
      hf s hs,hg s hs,Push.represents_of_tests ht s hs]
    exact (integral_sub hM.integrableOn hN.integrableOn).symm
  rw [L1.norm_eq_integral_norm]
  refine (integral_congr_ae (he.mono fun _ h => congrArg norm h)).trans_le ?_
  simpa only [preimage_univ,setIntegral_univ,coe_normSeminorm,Pi.sub_apply] using
    hp (normSeminorm ℝ _) continuous_norm univ MeasurableSet.univ

variable {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]

theorem push_continuous {M : X → (Fin n → ℝ) → E} {f : X → ℝ →₁[volume] E}
    {b : (Fin n → ℝ) → ℝ} (hn : 0 < n)
    (hM : ∀ x, Integrable (M x) (tuples n)) (hf : ∀ x, Push.Represents volume (M x) (f x))
    (hb : Integrable b (tuples n)) (h : ∀ x k, ‖M x k‖ ≤ b k)
    (hc : ∀ k, Continuous (fun x => M x k)) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro y
  have hd : Continuous (fun x => ∫ k, ‖M x k - M y k‖ ∂tuples n) := by
    refine continuous_of_dominated (F := fun x k => ‖M x k - M y k‖)
      (fun x => ((hM x).sub (hM y)).norm.1) ?_ (hb.add hb) ?_
    · intro x
      filter_upwards with k
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans (add_le_add (h x k) (h y k))
    · exact ae_of_all _ (fun k => ((hc k).sub continuous_const).norm)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun x => norm_nonneg _) (fun x => push_bound hn (hM x) (hM y) (hf x) (hf y))
  simpa using hd.tendsto y

open SlowFixedContinuous (retime)
open SlowInternal (V)
open GraphFront (signed)
open KernelInfinity (coeff)
open VerticalJet (domain)

variable {T c L H : ℝ} {Z : X → {p : Scales // p.T = T}} {v : X → C(Icc (0:ℝ) T,ℝ)}

omit [FirstCountableTopology X] in
theorem weight (hbar : Continuous (fun x : X × Icc (0:ℝ) T => (retime (Z x.1)).bar x.2))
    (hc : ∀ x, (retime (Z x)).c = c) (k : ℝ) :
    Continuous (fun z : X × Icc (0:ℝ) T => (retime (Z z.1)).weight k z.2) := by
  simp only [Scales.weight,Scales.exponent,Scales.radius,hc]
  change Continuous (fun z : X × Icc (0:ℝ) T =>
    (1 + (retime (Z z.1)).bar z.2 * |k|) *
      Real.exp ((2 - (z.2:ℝ) / T) * (c * (retime (Z z.1)).bar z.2) * |k|))
  fun_prop

variable (B : Weighted.Front) (he : B.ε ≤ 1/10) {α : ℝ} (ha : 0 < α)
    (h₁ : α < 1) (d : ℝ) {m : ℕ} (hm : 1 ≤ m)

omit [FirstCountableTopology X] in
theorem mode (hscale : Continuous (fun x : X × Icc (0:ℝ) T => (retime (Z x.1)).scale x.2))
    (hn : 2 ≤ n) (k : Fin n → ℝ)
    (u : X × Icc (0:ℝ) T → Fin n → V B m)
    (hu : ∀ i, Continuous (fun z => u z i)) :
    Continuous (fun z : X × Icc (0:ℝ) T =>
      SlowInternal.linear B he ha h₁ d hm (p := retime (Z z.1)) hn k z.2 (u z)) := by
  let P := fun z : X × Icc (0:ℝ) T =>
    SlowInternal.family B he ha h₁ d hm (p := retime (Z z.1)) hn z.2 (u z)
  exact SlowContinuous.continuous (α := α) (χ := SlowInternal.cutoff d)
    (c := coeff α) (q := signed B) P (fun _ => k)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    hscale continuous_const hu

set_option maxHeartbeats 600000 in
omit [FirstCountableTopology X] in
theorem input (hscale : Continuous (fun x : X × Icc (0:ℝ) T => (retime (Z x.1)).scale x.2))
    (hbar : Continuous (fun x : X × Icc (0:ℝ) T => (retime (Z x.1)).bar x.2))
    (hc : ∀ x, (retime (Z x)).c = c) (hv : Continuous v)
    (hn : 2 ≤ n) (f : Fin n → ℝ →₁[volume] C(Icc (0:ℝ) T, V B m)) (k : Fin n → ℝ) :
    Continuous (Y := C(Icc (0:ℝ) T, V B m)) (fun x : X =>
      (SlowInternal.kernel B he ha h₁ d hm (p := retime (Z x)) (v x) hn).input f k) := by
  let F : X → C(Icc (0:ℝ) T, V B m) := fun x =>
    (SlowInternal.kernel B he ha h₁ d hm (p := retime (Z x)) (v x) hn).input f k
  refine ContinuousMap.continuous_of_continuous_uncurry F ?_
  let u := fun z : X × Icc (0:ℝ) T => fun i =>
    ((retime (Z z.1)).weight (k i) z.2)⁻¹ • f i (k i) z.2
  have hu (i : Fin n) : Continuous (fun z => u z i) :=
    ((weight hbar hc (k i)).inv₀ (fun z =>
      ((retime (Z z.1)).weight_pos (k i) z.2).ne')).smul
        ((f i (k i)).continuous.comp continuous_snd)
  have hv' : Continuous (fun z : X × Icc (0:ℝ) T => (v z.1 z.2 : ℂ)) := by fun_prop
  exact (weight hbar hc (∑ i, k i)).smul
    (hv'.smul (mode B he ha h₁ d hm hscale hn k u hu))

set_option maxHeartbeats 600000 in
theorem series (hscale : Continuous (fun x : X × Icc (0:ℝ) T => (retime (Z x.1)).scale x.2))
    (hbar : Continuous (fun x : X × Icc (0:ℝ) T => (retime (Z x.1)).bar x.2))
    (hc : ∀ x, (retime (Z x)).c = c) (hL : ∀ x, (retime (Z x)).L = L)
    (hv : Continuous v) (hH : ∀ x, ‖v x‖ ≤ H) (j : ℕ)
    (u : Fin (j+2) → ℝ →₁[volume] C(Icc (0:ℝ) T, V B m)) :
    Continuous (Y := ℝ →₁[volume] C(Icc (0:ℝ) T, V B m)) (fun x : X =>
      SlowInternal.series B he ha h₁ d hm (p := retime (Z x)) (v x) j u) := by
  let a := fun x => SlowInternal.familySeries B he ha h₁ d hm (p := retime (Z x)) (v x) j
  let A := H * SlowInternal.size B α m * ((j+2:ℕ) : ℝ)^(m+2) * 8^(j+2) * L^(j+2)
  have hA (x : X) : (a x).cost ≤ A := by
    have h₀ : 0 ≤ SlowInternal.size B α m := SlowInternal.size_nonneg B α m
    have hl := ((retime (Z x)).L_pos.trans_eq (hL x))
    change ‖v x‖ * SlowInternal.size B α m * ((j+2:ℕ) : ℝ)^(m+2) *
      8^(j+2) * (retime (Z x)).L^(j+2) ≤ _
    rw [hL x]
    unfold A
    gcongr
    exact hH x
  have hi := (Integrable.fintype_prod (fun i => (L1.integrable_coeFn (u i)).norm)).const_mul A
  refine push_continuous (X := X) (E := C(Icc (0:ℝ) T, V B m)) (n := j+2)
    (M := fun x => (a x).input u) (f := fun x => (a x).op u) (by omega)
    (fun x => (a x).integrable u) (fun x => represents (a x) u) hi ?_
    (input B he ha h₁ d hm hscale hbar hc hv (n := j+2) (by omega) u)
  intro x k
  exact ((a x).fiber_bound k (fun i => u i (k i))).trans
    (mul_le_mul_of_nonneg_right (hA x) (Finset.prod_nonneg fun _ _ => norm_nonneg _))

end Gsqg.SlowInternalContinuous

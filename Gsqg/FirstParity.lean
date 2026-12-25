module

public import Gsqg.GraphDirectional
public import Gsqg.KernelJetCutoff
public import Gsqg.WaveSymmetry
public import Gsqg.Shift
public import Gsqg.ModeVarying
public import Gsqg.FirstMass

@[expose] public section

/-!
# The nonlinear first-strip sources on the actual lattice

Recover each atom of a represented series by integration over one
horizontal period. This also transfers measurability in time from the
physical series to the whole C¹ jet. Reality and central reflection
are separate conditions. The reflection acts on every input before
forming the nonlinear output, which can have a nonzero average.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Gsqg.GraphFront Real ComplexConjugate

namespace Gsqg.FirstParity

open Weighted (Front both)
open VerticalJet (Jet coord component)
open Multilinear (phase strip)
open GraphEnergy (toFun)
open StarProduct (synth)
open Mixed (first firstGrid)
open GraphLinearJet (space)
open GraphLinear (Data)
open GraphRemainder (residualTerm)

variable {I : Type*} [MeasurableSpace I] {F : Front} {N q : ℕ} {hN : 0 < N}

abbrev Coeff (F : Front) := ℝ → Jet (both F) 1

/-- Reality together with odd central parity of a zero-mean graph. -/
structure Input (hN : 0 < N) (X : I → Coeff F) : Prop where
  measurable : ∀ j, StronglyMeasurable (fun s => X s (firstGrid N hN j))
  zero : ∀ s, X s 0 = 0
  real : ∀ j : ℤ, 0 < j → ∀ s,
    X s (firstGrid N hN (-j)) = GraphNegative.jet (both F) 1 (X s (firstGrid N hN j))
  odd : ∀ j : ℤ, 0 < j → ∀ s, ∀ y ∈ both F,
    toFun F 1 (X s (firstGrid N hN j)) (-y) = -conj (toFun F 1 (X s (firstGrid N hN j)) y)

/-- The potential is even before the horizontal derivative is taken. -/
structure Output (hN : 0 < N) (G : I → Coeff F) : Prop where
  measurable : ∀ j, StronglyMeasurable (fun s => G s (firstGrid N hN j))
  real : ∀ j : ℤ, ∀ s,
    G s (firstGrid N hN (-j)) = GraphNegative.jet (both F) 1 (G s (firstGrid N hN j))
  even : ∀ j : ℤ, ∀ s, ∀ y ∈ both F,
    toFun F 1 (G s (firstGrid N hN j)) (-y) = conj (toFun F 1 (G s (firstGrid N hN j)) y)

theorem value_sub (u v : Jet (both F) 1) (y : ℝ) :
    toFun F 1 (u-v) y = toFun F 1 u y - toFun F 1 v y := by
  by_cases hy : y ∈ both F
  · simp only [toFun,map_sub,Compactness.rep_of_mem _ hy,sub_apply]
  simp only [toFun,GraphExistence.rep_out _ hy,sub_zero]

theorem Output.sub {G H : I → Coeff F} (hg : Output hN G) (hh : Output hN H) :
    Output hN (fun s => G s - H s) where
  measurable j := (hg.measurable j).sub (hh.measurable j)
  real j s := by simp only [Pi.sub_apply,hg.real j,hh.real j,map_sub]
  even j s y hy := by simp only [Pi.sub_apply,value_sub,hg.even j s y hy,hh.even j s y hy,map_sub]

theorem Input.add {G H : I → Coeff F} (hg : Input hN G) (hh : Input hN H) :
    Input hN (fun s => G s + H s) where
  measurable j := (hg.measurable j).add (hh.measurable j)
  zero s := by simp only [Pi.add_apply,hg.zero,hh.zero,add_zero]
  real j hj s := by simp only [Pi.add_apply,hg.real j hj,hh.real j hj,map_add]
  odd j hj s y hy := by
    have add (u v : Jet (both F) 1) (t : ℝ) :
        toFun F 1 (u+v) t = toFun F 1 u t + toFun F 1 v t := by
      simp only [toFun,map_add,VerticalJet.rep_add,Pi.add_apply]
    simp only [Pi.add_apply,add,hg.odd j hj s y hy,hh.odd j hj s y hy,map_add,neg_add]

theorem Input.sub {G H : I → Coeff F} (hg : Input hN G) (hh : Input hN H) :
    Input hN (fun s => G s - H s) where
  measurable j := (hg.measurable j).sub (hh.measurable j)
  zero s := by simp only [Pi.sub_apply,hg.zero,hh.zero,sub_zero]
  real j hj s := by simp only [Pi.sub_apply,hg.real j hj,hh.real j hj,map_sub]
  odd j hj s y hy := by
    simp only [Pi.sub_apply,value_sub,hg.odd j hj s y hy,hh.odd j hj s y hy,map_sub]
    ring

theorem input_zero : Input hN (fun _ : I => (0 : Coeff F)) where
  measurable _ := stronglyMeasurable_const
  zero _ := rfl
  real j _ _ := (map_zero _).symm
  odd _ _ _ _ _ := by simp [toFun,VerticalJet.rep_zero]

section Fourier

def wave (n : ℤ) (x : ℝ) := phase ((n:ℝ)*x)

theorem conj_wave (n : ℤ) (x : ℝ) : conj (wave n x) = wave (-n) x := by
  simp [wave,phase,← Complex.exp_conj]

theorem wave_neg (n : ℤ) (x : ℝ) : wave n (-x) = wave (-n) x := by simp [wave]

theorem average (m n : ℤ) :
    (∫ x in Icc (-π) π, wave (-n) x * wave m x) =
      if m = n then (↑(2*π : ℝ) : ℂ) else 0 := by
  by_cases h : m = n
  · subst m
    simp only [wave,← Multilinear.phase_add,Int.cast_neg,neg_mul,neg_add_cancel,ite_true]
    simp only [phase,Complex.ofReal_zero,mul_zero,Complex.exp_zero,setIntegral_const,
      Real.volume_real_Icc_of_le (neg_le_self Real.pi_pos.le)]
    rw [Complex.real_smul, mul_one]
    congr 1
    ring
  rw [ite_eq_right h,← Shift.integral_phase_coord (sub_ne_zero.mpr (Ne.symm h))]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x _
  simp only [wave,phase,← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The averaging variable is x/N, so the normalization is exactly 2π. -/
theorem recover {g : ℝ → ℂ} (hg : Integrable g (first N hN)) (n : ℤ) :
    g (firstGrid N hN n) = (↑(2*π : ℝ) : ℂ)⁻¹ *
      ∫ x in Icc (-π) π, wave (-n) x * synth (first N hN) g (N*x) := by
  let A := fun (m : ℤ) (x : ℝ) => wave (-n) x * wave m x * g (firstGrid N hN m)
  have hi (m : ℤ) : IntegrableOn (A m) (Icc (-π) π) := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    unfold A wave phase
    fun_prop
  have hs : Summable fun m => ∫ x in Icc (-π) π, ‖A m x‖ := by
    simp only [A,wave,norm_mul,Multilinear.norm_phase,one_mul,setIntegral_const,smul_eq_mul]
    exact ((Mixed.integrable_atoms_iff _).mp hg).mul_left _
  have he (x : ℝ) : wave (-n) x * synth (first N hN) g (N*x) = ∑' m, A m x := by
    have h := Push.integrable_phase (S := fun k => k) hg measurable_id ((N:ℝ)*x)
    rw [synth, first, Mixed.integral_atoms (g := firstGrid N hN) h, ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    have hmul : firstGrid N hN m * (N*x) = (m:ℝ)*x := by
      rw [Mixed.firstGrid_apply,← mul_assoc,div_mul_cancel₀ _ (by positivity : (N:ℝ) ≠ 0)]
    rw [hmul,smul_eq_mul,mul_comm _ Complex.I,← mul_assoc]
    rfl
  simp_rw [he]
  rw [← integral_tsum_of_summable_integral_norm hi hs,tsum_eq_single n]
  · unfold A
    rw [integral_mul_const,average,ite_eq_left rfl,
      inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne')]
  intro m hm
  unfold A
  rw [integral_mul_const,average,ite_eq_right hm,zero_mul]

def sensor (F : Front) (y : ℝ) : Jet (both F) 1 →L[ℂ] ℂ := by
  classical
  exact if hy : y ∈ both F then VerticalJet.coordCLM (both F) 1 0 ⟨y,hy⟩ else 0

theorem sensor_apply (u : Jet (both F) 1) (y : ℝ) : sensor F y u = toFun F 1 u y := by
  by_cases hy : y ∈ both F
  · rw [sensor,dite_eq_left hy,toFun,Compactness.rep_of_mem _ hy]; rfl
  rw [sensor,dite_eq_right hy,toFun,GraphExistence.rep_out _ hy]; rfl

def field (hN : 0 < N) (f : Coeff F) (x y : ℝ) :=
  toFun F 1 (synth (first N hN) f x) y

theorem synth_scalar {f : Coeff F} (hf : Integrable f (first N hN)) (x y : ℝ) :
    field hN f x y = synth (first N hN) (fun k => toFun F 1 (f k) y) x := by
  unfold field
  simp_rw [← sensor_apply]
  exact (StarProduct.synth_map (sensor F y) hf x).symm

theorem field_tsum {f : Coeff F} (hf : Integrable f (first N hN)) (x y : ℝ) :
    field hN f x y = ∑' j, phase (firstGrid N hN j * x) * toFun F 1 (f (firstGrid N hN j)) y := by
  rw [synth_scalar hf]
  simp_rw [← sensor_apply]
  have h := Push.integrable_phase (S := fun k => k) ((sensor F y).integrable_comp hf) measurable_id x
  rw [synth,first,Mixed.integral_atoms (g := firstGrid N hN) h]
  simp only [smul_eq_mul,phase,mul_comm Complex.I]

theorem extract {f : Coeff F} (hf : Integrable f (first N hN)) (j : ℤ) (y : ℝ) :
    toFun F 1 (f (firstGrid N hN j)) y =
      (↑(2*π : ℝ) : ℂ)⁻¹ * ∫ x in Icc (-π) π, wave (-j) x * field hN f (N*x) y := by
  simp_rw [synth_scalar hf,← sensor_apply]
  exact recover ((sensor F y).integrable_comp hf) j

end Fourier

section Physical

variable {X : I → Coeff F}

theorem Input.sign (h : Input hN X) (s : I) (j : ℤ) (y : ℝ) :
    toFun F 1 (X s (firstGrid N hN (-j))) y =
      conj (toFun F 1 (X s (firstGrid N hN j)) y) := by
  rcases lt_trichotomy j 0 with hj|hj|hj
  · have a := h.real (-j) (neg_pos.mpr hj) s
    rw [neg_neg] at a
    rw [a,GraphNegative.toFun_jet,starRingEnd_self_apply]
  · subst j; simp [h.zero,toFun,VerticalJet.rep_zero]
  rw [h.real j hj,GraphNegative.toFun_jet]

theorem Input.mirror (h : Input hN X) (s : I) (j : ℤ) (y : ℝ) :
    toFun F 1 (X s (firstGrid N hN j)) (-y) =
      -conj (toFun F 1 (X s (firstGrid N hN j)) y) := by
  by_cases hy : y ∈ both F
  · rcases lt_trichotomy j 0 with hj|hj|hj
    · have a := h.odd (-j) (neg_pos.mpr hj) s y hy
      rw [h.sign,h.sign,starRingEnd_self_apply] at a
      simpa only [map_neg,starRingEnd_self_apply] using congrArg conj a
    · subst j; simp [h.zero,toFun,VerticalJet.rep_zero]
    exact h.odd j hj s y hy
  rw [toFun,GraphExistence.rep_out _ hy,
    GraphExistence.rep_out _ (mt (WaveSymmetry.face F).mp hy),map_zero,neg_zero]

theorem Input.field_sign (h : Input hN X) (s : I) (hi : Integrable (X s) (first N hN))
    (x y : ℝ) : conj (field hN (X s) x y) = field hN (X s) x y := by
  rw [field_tsum hi,Complex.conj_tsum]
  refine Eq.trans ?_ ((Equiv.neg ℤ).tsum_eq (fun j =>
    phase (firstGrid N hN j * x) * toFun F 1 (X s (firstGrid N hN j)) y))
  apply tsum_congr
  intro j
  rw [map_mul,← h.sign]
  simp [phase,← Complex.exp_conj,neg_div]

theorem Input.field_odd (h : Input hN X) (s : I) (hi : Integrable (X s) (first N hN))
    (x y : ℝ) : field hN (X s) (-x) (-y) = -field hN (X s) x y := by
  conv_rhs => rw [← h.field_sign s hi x y]
  rw [field_tsum hi,field_tsum hi,Complex.conj_tsum,← tsum_neg]
  apply tsum_congr
  intro j
  rw [h.mirror,map_mul]
  simp [phase,← Complex.exp_conj]

theorem Input.field_measurable (h : Input hN X) (hi : ∀ s, Integrable (X s) (first N hN)) :
    Measurable (fun z : I × ℝ × ℝ => field hN (X z.1) z.2.1 z.2.2) := by
  simp_rw [field_tsum (hi _)]
  apply Measurable.tsum
  intro j
  have hM := KernelFubini.rep_uncurry
    ((coord (both F) 1 0).continuous.comp_stronglyMeasurable (h.measurable j))
  apply Measurable.mul
  · unfold phase; fun_prop
  exact hM.comp (measurable_fst.prodMk measurable_snd.snd)

def flip (y : both F) : both F := ⟨-y.1,(WaveSymmetry.face F).mpr y.property⟩

/-- Physical test at order zero, sufficient to identify the whole jet. -/
structure Regular (A : I → ℝ → both F → ℂ) : Prop where
  meas : ∀ y, Measurable (fun u : I × ℝ => A u.1 u.2 y)
  real : ∀ s x y, conj (A s x y) = A s x y
  even : ∀ s x y, A s (-x) (flip y) = A s x y

variable {A B : I → ℝ → both F → ℂ}

theorem Regular.sub (ha : Regular A) (hb : Regular B) :
    Regular (fun s x y => A s x y - B s x y) where
  meas y := (ha.meas y).sub (hb.meas y)
  real s x y := by rw [map_sub,ha.real,hb.real]
  even s x y := by rw [ha.even,hb.even]

theorem Regular.smul (ha : Regular A) (c : ℝ) :
    Regular (fun s x y => c • A s x y) where
  meas y := (ha.meas y).const_smul c
  real s x y := by rw [Complex.real_smul,map_mul,Complex.conj_ofReal,ha.real]
  even s x y := by rw [ha.even]

theorem Regular.sum {R : ℕ → I → ℝ → both F → ℂ}
    (hr : ∀ q, Regular (R q)) : Regular (fun s x y => ∑' q, R q s x y) where
  meas y := Measurable.tsum (fun q => (hr q).meas y)
  real s x y := by rw [Complex.conj_tsum]; exact tsum_congr fun q => (hr q).real s x y
  even s x y := tsum_congr fun q => (hr q).even s x y

theorem reflect_integral (f : ℝ → ℂ) :
    (∫ x in Icc (-π) π, f (-x)) = (∫ x in Icc (-π) π, f x) := by
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le),
    intervalIntegral.integral_comp_neg,neg_neg,
    intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le)]

theorem Regular.output (ha : Regular A) (hi : ∀ s, Integrable (X s) (first N hN))
    (hs : ∀ s x y, A s x y = component (both F) 1 0 (synth (first N hN) (X s) x) y) :
    Output hN X := by
  have he (s : I) (j : ℤ) (y : both F) : toFun F 1 (X s (firstGrid N hN j)) y =
      (↑(2*π : ℝ) : ℂ)⁻¹ * ∫ x in Icc (-π) π, wave (-j) x * A s (N*x) y := by
    rw [extract (hi s)]
    simp only [field,toFun,hs,VerticalJet.component_eq (both F) 1 (Nat.zero_le 1),
      Compactness.rep_of_mem _ y.property]
    rfl
  have hr (j : ℤ) (s : I) (y : both F) : toFun F 1 (X s (firstGrid N hN (-j))) y =
      conj (toFun F 1 (X s (firstGrid N hN j)) y) := by
    rw [he,he,map_mul,map_inv₀,Complex.conj_ofReal,← integral_conj]
    simp only [map_mul,conj_wave,ha.real]
  refine ⟨?_,?_,?_⟩
  · intro j
    let : MeasurableSpace (Jet (both F) 1) := borel _
    let : BorelSpace (Jet (both F) 1) := ⟨rfl⟩
    have ht := (coord (both F) 1 0).continuous.measurableEmbedding
      (VerticalJet.coord_zero_injective _ _ (GraphFront.both_local F) (GraphFront.unique_diff F))
    apply Measurable.stronglyMeasurable
    apply ht.measurable_comp_iff.mp
    apply ContinuousMap.measurable_iff_eval.mpr
    intro y
    have hv (s : I) : coord (both F) 1 0 (X s (firstGrid N hN j)) y =
        toFun F 1 (X s (firstGrid N hN j)) y := (Compactness.rep_of_mem _ y.property).symm
    simp only [Function.comp_apply,hv,he]
    apply Measurable.const_mul
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    exact (Measurable.mul (by unfold wave phase; fun_prop)
      ((ha.meas y).comp (measurable_fst.prodMk (measurable_const.mul measurable_snd)))).stronglyMeasurable
  · intro j s
    apply WaveSymmetry.ext F
    intro y hy
    rw [WaveSymmetry.jet_apply]
    exact hr j s ⟨y,hy⟩
  · intro j s y hy
    let v : both F := ⟨y,hy⟩
    change toFun F 1 (X s (firstGrid N hN j)) (flip v) =
      conj (toFun F 1 (X s (firstGrid N hN j)) v)
    rw [← hr,he,he]
    conv_lhs => rw [← reflect_integral]
    simp only [wave_neg,mul_neg,ha.even]

end Physical

section Kernel

variable (P : Data (both F))
  (b : Fin (q+2) → space (first N hN) P.L (both F))

theorem kernel_flip (hχ : ∀ r, P.χ (-r) = P.χ r)
    (q : ℕ) (y : ℝ) (z : ℝ × ℝ) :
    GraphLinearJet.kernel P q (-y) (-z) =
      (-1:ℂ)^(q+2) * GraphLinearJet.kernel P q y z := by
  unfold GraphLinearJet.kernel CauchyKernel.coefficient
  by_cases h : z = 0
  · simp [h]
  rw [ite_eq_right (neg_ne_zero.mpr h),ite_eq_right h]
  simp only [Fintype.card_fin,Prod.fst_neg,Prod.snd_neg,hχ,WaveSymmetry.potential_flip,
    neg_sub_neg,show z.2 - y = -(y-z.2) by ring,P.signed.odd,Complex.ofReal_neg,
    Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_one]
  have hp : (-1:ℂ)^(q+2) = (-1:ℂ)^(q+2-1) * (-1) := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  rw [hp]
  ring_nf

theorem kernel_real (q : ℕ) (y : ℝ) (z : ℝ × ℝ) :
    conj (GraphLinearJet.kernel P q y z) = GraphLinearJet.kernel P q y z := by
  by_cases h : z = 0 <;> simp [GraphLinearJet.kernel,CauchyKernel.coefficient,h]

theorem phase_integral {f : Coeff F} (hf : Integrable f (first N hN)) (x y : ℝ) :
    let a := fun k => phase (k*x) * toFun F 1 (f k) y
    Integrable a (first N hN) ∧ (∫ k, a k ∂first N hN) = field hN f x y := by
  dsimp only
  rw [synth_scalar hf]
  simp_rw [← sensor_apply]
  constructor
  · simpa only [phase,mul_comm Complex.I,smul_eq_mul,Function.comp_apply] using
      Push.integrable_phase (S := fun k => k) ((sensor F y).integrable_comp hf) measurable_id x
  rw [GraphFrequency.synth_phase]
  rfl

def increment (L x y : ℝ) (hN : 0 < N) (f : Coeff F) (z : ℝ × ℝ) :=
  field hN f x y - field hN f (x-L*z.1) (y-z.2)

/-- Absolute joint integrability has already been established for these
slots. Integrating out all frequencies gives the physical differences. -/
theorem actual (x : ℝ) (y : both F) :
    GraphLinearJet.form P (first N hN) q x y b = ∫ z,
      GraphLinearJet.kernel P q y z * ∏ i, increment P.L x y hN (b i).val z ∂strip := by
  change (∫ t, GraphLinearJet.jointTerm P b x y t
    ∂Multilinear.joint (Fin (q+2)) (first N hN)) = _
  rw [integral_prod_symm _ (GraphLinearJet.joint_integrable P b x y)]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  change (∫ k, GraphLinearJet.kernel P q y z *
    (∏ i, Multilinear.delta P.L x y (GraphLinearJet.profiles P b i) (k i) z)
    ∂Multilinear.frequencies (Fin (q+2)) (first N hN)) = _
  rw [integral_const_mul,integral_fintype_prod_eq_prod (E := fun _ => ℝ)
    (μ := fun _ : Fin (q+2) => first N hN)
    (fun i k => Multilinear.delta P.L x y (GraphLinearJet.profiles P b i) k z)]
  apply congrArg (GraphLinearJet.kernel P q y z * ·)
  apply Finset.prod_congr rfl
  intro i _
  have hi : Integrable (b i).val (first N hN) := (b i).property.2.1
  obtain ⟨h₁,e₁⟩ := phase_integral hi x y
  obtain ⟨h₂,e₂⟩ := phase_integral hi (x-P.L*z.1) (y-z.2)
  rw [increment,← e₁,← e₂,← integral_sub h₁ h₂]
  rfl

theorem increment_measurable {X : I → Coeff F} (h : Input hN X)
    (hi : ∀ s, Integrable (X s) (first N hN)) (L y : ℝ) :
    Measurable (fun z : (I × ℝ) × ℝ × ℝ => increment L z.1.2 y hN (X z.1.1) z.2) := by
  have h₁ : Measurable (fun z : (I × ℝ) × ℝ × ℝ => (z.1.1,z.1.2,y)) := by fun_prop
  have h₂ : Measurable (fun z : (I × ℝ) × ℝ × ℝ => (z.1.1,z.1.2-L*z.2.1,y-z.2.2)) := by
    fun_prop
  have hm := h.field_measurable hi
  have hsub := (hm.comp h₁).fun_sub (hm.comp h₂)
  simpa only [Function.comp_def,increment] using hsub

set_option maxHeartbeats 550000 in
theorem regular (hχ : ∀ r, P.χ (-r) = P.χ r)
    {v : I → Fin (q+2) → space (first N hN) P.L (both F)}
    (hv : ∀ i, Input hN (fun s => (v s i).val)) :
    Regular (fun s x y => GraphLinearJet.form P (first N hN) q x y (v s)) := by
  have hi (i : Fin (q+2)) (s : I) : Integrable (v s i).val (first N hN) :=
    (v s i).property.2.1
  constructor
  · intro y
    simp_rw [actual]
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    apply Measurable.stronglyMeasurable
    apply Measurable.mul
    · exact (CauchyKernel.coefficient_measurable _ _ _ _ P.cutoff
        (Complex.continuous_ofReal.comp P.signed.regular.continuous)).comp measurable_snd
    apply Finset.measurable_fun_prod
    intro i _
    exact increment_measurable (hv i) (hi i) P.L y
  · intro s x y
    rw [actual,← integral_conj]
    apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    simp only [map_mul,kernel_real,map_prod]
    apply congrArg (GraphLinearJet.kernel P q y z * ·)
    apply Finset.prod_congr rfl
    intro i _
    rw [increment,map_sub,(hv i).field_sign s (hi i s),(hv i).field_sign s (hi i s)]
  intro s x y
  rw [actual,actual]
  conv_lhs => rw [← WaveSymmetry.strip_reflected]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  have he (i : Fin (q+2)) :
      increment P.L (-x) (-(y:ℝ)) hN (v s i).val (-z) =
      -increment P.L x y hN (v s i).val z := by
    rw [increment, increment, Prod.fst_neg,Prod.snd_neg,
      show -x - P.L * -z.1 = -(x-P.L*z.1) by ring,show -(y:ℝ) - -z.2 = -(y-z.2) by ring,
      (hv i).field_odd s (hi i s),(hv i).field_odd s (hi i s)]
    ring
  simp only [flip,kernel_flip P hχ,he,Finset.prod_neg,Finset.card_univ,Fintype.card_fin]
  rw [mul_mul_mul_comm,← mul_pow,neg_one_mul,neg_neg,one_pow,one_mul]

end Kernel

section Sources

variable (P : Data (both F))
    {x u v : I → space (first N hN) P.L (both F)} {G H : I → Coeff F}

theorem regular_coupling (hχ : ∀ r, P.χ (-r) = P.χ r)
    (hx : Input hN (fun s => (x s).val)) (hu : Input hN (fun s => (u s).val))
    (q : ℕ) :
    Regular (fun s t y => GraphDirectional.first P (x s) (u s) t y q) := by
  simp_rw [GraphDirectional.first,← GraphCouplingNorm.input_form]
  apply Regular.smul
  apply regular P hχ
  intro i
  by_cases hi : i = 0
  · simpa only [GraphCouplingNorm.input,ite_eq_left hi] using hu
  simpa only [GraphCouplingNorm.input,ite_eq_right hi] using hx

theorem regular_residual (hχ : ∀ r, P.χ (-r) = P.χ r)
    (hx : Input hN (fun s => (x s).val)) (hu : Input hN (fun s => (u s).val))
    (hv : Input hN (fun s => (v s).val)) (q : ℕ) :
    Regular (fun s t y => residualTerm P (x s) (u s) (v s) q t y) := by
  simp only [residualTerm,← Nat.cast_smul_eq_nsmul ℝ]
  apply Regular.sub
  · apply Regular.sub
    · exact regular P hχ (v := fun s (_ : Fin (q+2)) => x s + u s) (fun _ => hx.add hu)
    exact regular P hχ (v := fun s (_ : Fin (q+2)) => x s + v s) (fun _ => hx.add hv)
  apply Regular.smul
  apply regular P hχ
  intro i
  by_cases hi : i = 0
  · simp only [TameNorm.initial,hi,Function.update_self]
    exact hu.sub hv
  simpa only [TameNorm.initial,Function.update_of_ne hi] using hx

/-- The derivative difference T of Proposition 3.10. -/
theorem coupling (hχ : ∀ r, P.χ (-r) = P.χ r)
    (hx : Input hN (fun s => (x s).val)) (hu : Input hN (fun s => (u s).val))
    (hG : ∀ s, Integrable (G s) (first N hN))
    (h : ∀ s t (y : both F), HasSum (GraphDirectional.first P (x s) (u s) t y)
      (component (both F) 1 0 (synth (first N hN) (G s) t) y)) :
    Output hN G :=
  (Regular.sum (R := fun q s t y => GraphDirectional.first P (x s) (u s) t y q)
    (regular_coupling P hχ hx hu)).output hG (fun s t y => (h s t y).tsum_eq)

/-- This applies to any representative returned by the quadratic
remainder estimate of Proposition 3.11. -/
theorem residual (hχ : ∀ r, P.χ (-r) = P.χ r)
    (hx : Input hN (fun s => (x s).val)) (hu : Input hN (fun s => (u s).val))
    (hv : Input hN (fun s => (v s).val))
    (hG : ∀ s, Integrable (G s) (first N hN))
    (h : ∀ s t (y : both F), HasSum (fun q => residualTerm P (x s) (u s) (v s) q t y)
      (component (both F) 1 0 (synth (first N hN) (G s) t) y)) :
    Output hN G :=
  (Regular.sum (R := fun q s t y => residualTerm P (x s) (u s) (v s) q t y)
    (regular_residual P hχ hx hu hv)).output hG (fun s t y => (h s t y).tsum_eq)

/-- The difference of the two actual representatives in Proposition
3.16(c). The infinite-cutoff kernel is even without any extra condition. -/
theorem cutoff (hχ : ∀ r, P.χ (-r) = P.χ r)
    (hx : Input hN (fun s => (x s).val)) (hu : Input hN (fun s => (u s).val))
    (hG : ∀ s, Integrable (G s) (first N hN)) (hH : ∀ s, Integrable (H s) (first N hN))
    (hg : ∀ s t (y : both F), HasSum (fun q => residualTerm P (x s) (u s) 0 q t y)
      (component (both F) 1 0 (synth (first N hN) (G s) t) y))
    (hh : ∀ s t (y : both F), HasSum
      (fun q => residualTerm (KernelCutoff.fullData P) (x s) (u s) 0 q t y)
      (component (both F) 1 0 (synth (first N hN) (H s) t) y)) :
    Output hN (fun s => G s - H s) :=
  (residual P (v := fun _ => 0) hχ hx hu input_zero hG hg).sub
    (residual (KernelCutoff.fullData P) (x := x) (u := u) (v := fun _ => 0)
      (fun _ => rfl) hx hu input_zero hH hh)

end Sources

section Time

variable {L l : ℝ} {X : Icc (-(L^40)) (0:ℝ) → Coeff F}
    {u : FirstMass.Family F}

theorem admissible (hN : 0 < N) (hu : FirstMass.Admissible L l N u)
    (he : ∀ t (j : ℤ), X t ((j:ℝ)/N) = u j t) : Input hN X where
  measurable j := by
    simp_rw [Mixed.firstGrid_apply,he]
    exact (continuousOn_iff_continuous_domRestrict.mp (hu.cont j)).stronglyMeasurable
  zero t := by simpa only [Int.cast_zero,zero_div,hu.zero,Pi.zero_apply] using he t 0
  real j hj s := by rw [Mixed.firstGrid_apply,Mixed.firstGrid_apply,he,he,hu.real j hj]; rfl
  odd j hj s y hy := by
    rw [Mixed.firstGrid_apply,he]
    exact hu.odd j hj s s.property y hy

/-- A source in the form used by the linear selection. The zero output
is removed after all products have been formed. -/
def projected (hN : 0 < N) (X : Icc (-(L^40)) (0:ℝ) → Coeff F) :
    FirstMass.Family F := by
  classical
  exact fun j t => if j = 0 then 0 else
    if h : t ∈ Icc (-(L^40)) (0:ℝ) then X ⟨t,h⟩ (firstGrid N hN j) else 0

theorem projected_apply {j : ℤ} (hj : j ≠ 0) (t : Icc (-(L^40)) (0:ℝ)) :
    projected hN X j t = X t (firstGrid N hN j) := by
  rw [projected,ite_eq_right hj,dite_eq_left t.property]

theorem Output.projected_measurable (h : Output hN X) (j : ℤ) :
    StronglyMeasurable (projected hN X j) := by
  by_cases hj : j = 0
  · subst j
    exact stronglyMeasurable_const
  apply stronglyMeasurable_of_restrict_of_restrict_compl
    (measurableSet_Icc : MeasurableSet (Icc (-(L^40)) (0:ℝ)))
  · have he : (Icc (-(L^40)) (0:ℝ)).domRestrict (projected hN X j) =
        fun t => X t (firstGrid N hN j) := funext (projected_apply hj)
    rw [he]
    exact h.measurable j
  · have he : ((Icc (-(L^40)) (0:ℝ))ᶜ).domRestrict (projected hN X j) = fun _ => 0 := by
      funext t
      change projected hN X j t = 0
      rw [projected,ite_eq_right hj,dite_eq_right t.property]
    rw [he]
    exact stronglyMeasurable_const

theorem Output.symmetric (h : Output hN X) :
    FirstMass.Symmetric L (projected hN X) 0 where
  real j hj := by
    funext t
    by_cases ht : t ∈ Icc (-(L^40)) (0:ℝ)
    · simp only [projected,StripLinearHigh.reflect,ite_eq_right (neg_ne_zero.mpr hj.ne'),
        ite_eq_right hj.ne',dite_eq_left ht,h.real]
    simp only [projected,StripLinearHigh.reflect,ite_eq_right (neg_ne_zero.mpr hj.ne'),
      ite_eq_right hj.ne',dite_eq_right ht,map_zero]
  scalar j _ := by funext t; simp [StripLinearHigh.scalar]
  even j hj t ht y hy := by
    simp only [Pi.zero_apply,map_zero,add_zero]
    rw [projected,ite_eq_right hj.ne',dite_eq_left ht]
    exact h.even j ⟨t,ht⟩ y hy

end Time

end Gsqg.FirstParity

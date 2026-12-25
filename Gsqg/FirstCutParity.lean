module

public import Gsqg.FirstParity
public import Gsqg.FirstNonlinearCut
public import Gsqg.FirstSourceControl
public import Gsqg.SourceLinearReflection
public import Gsqg.FirstKernel

@[expose] public section

/-!
# The first strip linear correction preserves parity

The regular operator carries the odd graph into an even potential. Its
separated scalar part is the product of a real-even multiplier and a
signed vertical integral. For the horizontal trace, reflection is needed
only inside one period cell. Both outputs are projected after evaluation.
-/

noncomputable section
open Set MeasureTheory
open scoped Gsqg.GraphFront ComplexConjugate

namespace Gsqg.FirstCutParity

open Weighted (Front both)
open GraphEnergy (toFun)
open WaveSymmetry (sigma sigma_apply jet_apply value_neg)
open GraphNegative (jet)
open FirstParity (Input Output Coeff)
open FirstMultiplier (phase coeff difference)
open FirstSourceControl (Times)
open Mixed (firstGrid)
open FirstNonlinearCut (rank eighth pairing)
open GevreyBump (ρ)

set_option maxHeartbeats 600000

variable {I : Type*} [MeasurableSpace I] {N : ℕ} {hN : 0 < N} {F : Front}
    {X : I → Coeff F} {α P l L : ℝ} {e : ℝ → ℝ}

theorem grid_neg (j : ℤ) : firstGrid N hN (-j) = -firstGrid N hN j := by
  simp only [Mixed.firstGrid_apply, Int.cast_neg, neg_div]

theorem input_sign (h : Input hN X) (s : I) (j : ℤ) :
    X s (firstGrid N hN (-j)) = jet (both F) 1 (X s (firstGrid N hN j)) := by
  apply WaveSymmetry.ext
  intro y _
  rw [jet_apply]
  exact h.sign s j y

theorem input_mirror (h : Input hN X) (s : I) (j : ℤ) :
    sigma F 1 (X s (firstGrid N hN j)) = jet (both F) 1 (X s (firstGrid N hN j)) := by
  apply WaveSymmetry.ext
  intro y _
  rw [sigma_apply,jet_apply]
  exact neg_eq_iff_eq_neg.mpr (h.mirror s j y)

theorem regular (ha : 0 < α) (h₁ : α < 1) (hp : 64 ≤ P) (l : ℝ) (h : Input hN X) :
    Output hN (FirstNonlinearCut.regular ha h₁ hp l X) where
  measurable j := by
    by_cases hk : firstGrid N hN j = 0
    · simp only [FirstNonlinearCut.regular,ite_eq_left hk]
      exact stronglyMeasurable_const
    simp only [FirstNonlinearCut.regular,ite_eq_right hk]
    exact (SourceCutoff.remainder ha h₁ (eighth hp) F _).continuous.comp_stronglyMeasurable
      (h.measurable j)
  real j s := by
    have a := input_sign h s j
    rw [grid_neg] at a ⊢
    by_cases hk : firstGrid N hN j = 0
    · simp only [hk,neg_zero,FirstNonlinearCut.regular_zero,map_zero]
    simp only [FirstNonlinearCut.regular,ite_eq_right (neg_ne_zero.mpr hk),ite_eq_right hk,
      mul_neg,a]
    have b := (SourceLinearReflection.remainder ha h₁ (eighth hp) F
      (-(l * firstGrid N hN j)) (X s (firstGrid N hN j))).1
    rw [neg_neg] at b
    exact b.symm
  even j s y _ := by
    let u := FirstNonlinearCut.regular ha h₁ hp l X s (firstGrid N hN j)
    have hs : sigma F 1 u = -jet (both F) 1 u := by
      by_cases hk : firstGrid N hN j = 0
      · simp only [u,hk,FirstNonlinearCut.regular_zero,map_zero,neg_zero]
      obtain ⟨hr,hm⟩ := SourceLinearReflection.remainder ha h₁ (eighth hp) F
        (-(l * firstGrid N hN j)) (X s (firstGrid N hN j))
      rw [neg_neg] at hr hm
      simp only [u,FirstNonlinearCut.regular,ite_eq_right hk,hr,hm,input_mirror h]
    have hh := congrArg (fun v => WaveKernel.value F 1 v y) hs
    rw [sigma_apply,value_neg,jet_apply,neg_inj] at hh
    exact hh

def TraceEven (P : ℝ) (e : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc (-(P/2)) (P/2), e (-x) = e x

theorem actual_even (ha : 0 < α) (h₁ : α < 1) (hp : 64 ≤ P) :
    TraceEven P (fun x => FirstKernel.E ρ α P x 0) :=
  fun _ hx => FirstKernel.horizontal_even ha h₁ GevreyBump.even hp hx (by norm_num)

theorem dilate_even {f : ℝ → ℝ} (hf : ∀ x, f (-x) = f x) (P α : ℝ) :
    TraceEven P (FirstMultiplier.dilate f P α) := by
  intro x _
  rw [FirstMultiplier.dilate,FirstMultiplier.dilate,mul_neg,hf]

/-- The representative of the periodic potential need only agree with
the smooth physical trace on the closed central cell. -/
theorem of_eq (ha : 0 < α) (h₁ : α < 1) (hp : 64 ≤ P)
    (he : ∀ x ∈ Icc (-(P/2)) (P/2), e x = FirstKernel.E ρ α P x 0) : TraceEven P e := by
  intro x hx
  have hn : -x ∈ Icc (-(P/2)) (P/2) := abs_le.mp (by rw [abs_neg]; exact abs_le.mpr hx)
  rw [he _ hn,he _ hx]
  exact actual_even ha h₁ hp _ hx

theorem coeff_conj (P κ : ℝ) (e : ℝ → ℝ) :
    conj (coeff P κ e) = coeff P (-κ) e := by
  simp only [coeff,phase,← integral_conj,map_mul,← Complex.exp_conj,Complex.conj_ofReal,
    map_neg,Complex.conj_I,Complex.ofReal_neg,neg_neg,neg_mul_neg]

theorem coeff_neg (he : TraceEven P e) (κ : ℝ) : coeff P (-κ) e = coeff P κ e := by
  have hs : Neg.neg ⁻¹' Icc (-(P/2)) (P/2) = Icc (-(P/2)) (P/2) := by
    ext x
    simp only [mem_preimage,mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  rw [coeff,coeff]
  conv => lhs; rw [← Measure.map_neg_eq_self (volume : Measure ℝ),
    measurableEmbedding_neg.restrict_map,hs,measurableEmbedding_neg.integral_map]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  simp only [he x hx,phase,Complex.ofReal_neg,mul_neg,neg_mul,neg_neg]

theorem difference_laws (he : TraceEven P e) (α l k : ℝ) :
    difference ρ α P l (-k) e = difference ρ α P l k e ∧
    difference ρ α P l k e = conj (difference ρ α P l k e) := by
  have hs : KernelLinearCutoff.scalar ρ α (P/8) (-(l*k)) =
      KernelLinearCutoff.scalar ρ α (P/8) (l*k) := by
    simp only [KernelLinearCutoff.scalar,TruncatedGeneral.gamma,TruncatedGeneral.finite,
      neg_mul,Real.cos_neg,abs_neg]
  by_cases hk : k = 0
  · simp [hk]
  simp only [difference,ite_eq_right (neg_ne_zero.mpr hk),ite_eq_right hk,
    mul_neg,hs,coeff_neg he,map_add,Complex.conj_ofReal,coeff_conj,and_self]

/-- The scalar part is independent of height, so reflection at a fixed
frequency reduces to real-valuedness. -/
structure ScalarOutput (hN : 0 < N) (z : I → ℝ → ℂ) : Prop where
  measurable : ∀ j, StronglyMeasurable (fun s => z s (firstGrid N hN j))
  real : ∀ j : ℤ, ∀ s, z s (firstGrid N hN (-j)) = conj (z s (firstGrid N hN j))
  even : ∀ j : ℤ, ∀ s, z s (firstGrid N hN j) = conj (z s (firstGrid N hN j))

theorem scalar (α l : ℝ) (h : Input hN X) (he : TraceEven P e) :
    ScalarOutput hN (rank α P l e X) where
  measurable j := by
    exact (stronglyMeasurable_const (b := difference ρ α P l (firstGrid N hN j) e)).mul
      ((pairing F).continuous.comp_stronglyMeasurable (h.measurable j))
  real j s := by
    obtain ⟨hn,hc⟩ := difference_laws he α l (firstGrid N hN j)
    rw [rank,rank,input_sign h,grid_neg,hn,map_mul,← hc,
      (SourceLinearReflection.mean F _).1]
  even j s := by
    obtain ⟨hr,hm⟩ := SourceLinearReflection.mean F (X s (firstGrid N hN j))
    rw [input_mirror h] at hm
    rw [rank,map_mul,← (difference_laws he α l _).2,hr,← hm]

section Time

variable {X U : Times L → Coeff F} {z : Times L → ℝ → ℂ}

def projected (hN : 0 < N) (z : Times L → ℝ → ℂ) : FirstMass.Scalar := by
  classical
  exact fun j t => if j = 0 then 0 else
    if h : t ∈ Times L then z ⟨t,h⟩ (firstGrid N hN j) else 0

theorem projected_apply {j : ℤ} (hj : j ≠ 0) (t : Times L) :
    projected hN z j t = z t (FirstLinear.freq N j) := by
  rw [projected,ite_eq_right hj,dite_eq_left t.property]
  rfl

theorem continuousOn (α l : ℝ) (e : ℝ → ℝ)
    (hc : ∀ j, Continuous (fun t => X t (firstGrid N hN j))) (j : ℤ) :
    ContinuousOn (projected hN (rank α P l e X) j) (Times L) := by
  by_cases hj : j = 0
  · subst j
    exact continuousOn_const
  rw [continuousOn_iff_continuous_domRestrict]
  have he : (Times L).domRestrict (projected hN (rank α P l e X) j) =
      fun t => rank α P l e X t (FirstLinear.freq N j) := funext (projected_apply hj)
  rw [he]
  exact (continuous_const (y := difference ρ α P l (FirstLinear.freq N j) e)).mul
    ((pairing F).continuous.comp (hc j))

theorem ScalarOutput.projected_measurable (h : ScalarOutput hN z) (j : ℤ) :
    StronglyMeasurable (projected hN z j) := by
  by_cases hj : j = 0
  · subst j
    exact stronglyMeasurable_const
  apply stronglyMeasurable_of_restrict_of_restrict_compl
    (measurableSet_Icc : MeasurableSet (Times L))
  · have he : (Times L).domRestrict (projected hN z j) =
        fun t => z t (FirstLinear.freq N j) := funext (projected_apply hj)
    rw [he]
    exact h.measurable j
  · have he : ((Times L)ᶜ).domRestrict (projected hN z j) = fun _ => 0 := by
      funext t
      change projected hN z j t = 0
      rw [projected,ite_eq_right hj,dite_eq_right t.property]
    rw [he]
    exact stronglyMeasurable_const

theorem matching (hU : Output hN U) (hz : ScalarOutput hN z) :
    FirstSourceControl.Matches L N U z (FirstParity.projected hN U) (projected hN z) where
  graph _ hj t := FirstParity.projected_apply hj t
  scalar _ hj t := projected_apply hj t
  meas j _ := (hU.projected_measurable j).aestronglyMeasurable
  measScalar j _ := (hz.projected_measurable j).aestronglyMeasurable

theorem symmetric (hU : Output hN U) (hz : ScalarOutput hN z) :
    FirstMass.Symmetric L (FirstParity.projected hN U) (projected hN z) where
  real := hU.symmetric.real
  scalar j hj := by
    funext t
    by_cases ht : t ∈ Times L
    · simp only [projected,StripLinearHigh.scalar,ite_eq_right (neg_ne_zero.mpr hj.ne'),
        ite_eq_right hj.ne',dite_eq_left ht,hz.real]
    simp only [projected,StripLinearHigh.scalar,ite_eq_right (neg_ne_zero.mpr hj.ne'),
      ite_eq_right hj.ne',dite_eq_right ht,map_zero]
  even j hj t ht y hy := by
    have add (u : SourceCutoff.J F) (c : ℂ) (x : ℝ) (hx : x ∈ both F) :
        toFun F 1 (u + GraphDuhamel.constant F c) x = toFun F 1 u x + c := by
      simp only [toFun,map_add,add_apply,
        Compactness.rep_of_mem _ hx,GraphDuhamel.constant_value]
    rw [add _ _ _ ((WaveSymmetry.face F).mpr hy),add _ _ _ hy,map_add]
    rw [FirstParity.projected,projected,ite_eq_right hj.ne',ite_eq_right hj.ne',
      dite_eq_left ht,dite_eq_left ht]
    exact congrArg₂ (· + ·) (hU.even j ⟨t,ht⟩ y hy) (hz.even j ⟨t,ht⟩)

end Time

end Gsqg.FirstCutParity

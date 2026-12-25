module

public import Gsqg.SlowPush
public import Gsqg.SlowContinuous
public import Gsqg.SlowCoefficient
public import Gsqg.KernelAssembly
public import Gsqg.ModeVarying

@[expose] public section

/-!
# The finite-cutoff internal nonlinearity in the long-time iteration

For every real frequency tuple we apply the strip kernel to constant
vertical coefficients. These need no artificial zero-frequency values.
The response is multilinear in the jets, as follows from integrability of
each mode and injectivity of the zeroth vertical coordinate.
-/

noncomputable section
open Set Filter MeasureTheory Function
open scoped Real Topology ContDiff

namespace Gsqg.SlowInternal

open SlowStrip SlowStrip.Scales SlowSynthesis Multilinear
open VerticalJet Compactness ModeIntegral
open GevreyBump (ρ)
open GraphFront (signed)
open KernelInfinity (coeff)

variable (B : Weighted.Front) (he : B.ε ≤ 1/10) {α : ℝ} (ha : 0 < α) (h₁ : α < 1)
    (d : ℝ) {m : ℕ} (hm : 1 ≤ m) {p : Scales} {n : ℕ}

abbrev V (m : ℕ) := Jet (domain B.ε) m

def cutoff (d r : ℝ) := ρ (r/d)

theorem signed_support (y : ℝ) (hy : y ∉ domain B.ε) : signed B y = 0 := by
  have hE : domain B.ε = ModeLeibniz.profile B.ε := union_comm _ _
  have hz : y ∉ Weighted.both B := fun h => hy (hE.ge ((KernelProfile.both_eq B).le h))
  simp [signed,Weighted.p,GraphFront.phi_out B hz]

def family (hn : 2 ≤ n) (t : p.I) (u : Fin n → V B m) :
    Family (Fin n) (domain B.ε) m where
  α := α
  c := coeff α
  ε := B.ε
  lambda := p.scale t
  χ := cutoff d
  q := signed B
  A i _ := u i
  alpha_pos := ha
  alpha_lt := h₁
  scale := (p.bar_pos _).le.trans (p.lower _ t.property)
  small := B.small.1
  upper := he
  shape := union_comm _ _
  nonneg := (HeatKernel.coefficient_pos ha h₁).le
  card := by simpa
  order := hm
  cutoff := GevreyBump.measurable.comp (measurable_id.div_const _)
  cutoff_bound := fun _ => GevreyBump.abs_le _
  regular := (GraphFront.smooth_signed B).of_le (by simp)
  support := signed_support B
  measurable _ := stronglyMeasurable_const

def atom (hn : 2 ≤ n) (k : Fin n → ℝ) (t : p.I) (u : Fin n → V B m) : V B m :=
  (family B he ha h₁ d hm hn t u).coefficientJet 0 k

def difference (u : V B m) (L k y : ℝ) (z : ℝ × ℝ) :=
  GraphIncrement.profile u y - phase (-(L*k*z.1)) * GraphIncrement.profile u (y-z.2)

def entry (α d : ℝ) (k : Fin n → ℝ) (t : p.I) (u : Fin n → V B m)
    (y : ℝ) (z : ℝ × ℝ) :=
  CauchyKernel.coefficient (n-1) α (coeff α) (cutoff d) (signed B) y z *
    ∏ i, difference B (u i) (p.scale t) (k i) y z

theorem apply_zero (hn : 2 ≤ n) (k : Fin n → ℝ) (t : p.I) (u : Fin n → V B m)
    (y : domain B.ε) :
    coord (domain B.ε) m 0 (atom B he ha h₁ d hm hn k t u) y =
      ∫ z, entry B α d k t u y z ∂strip := by
  let P := family B he ha h₁ d hm hn t u
  have h₀ : component (domain B.ε) m 0 = coord (domain B.ε) m 0 :=
    component_eq _ _ (Nat.zero_le _)
  rw [atom,← h₀,P.coefficientJet_apply (Nat.zero_le _),iteratedDerivWithin_zero,mul_zero,
    show phase 0 = 1 by simp [phase],one_mul]
  change Multilinear.mode (CauchyKernel.coefficient (Fintype.card (Fin n)-1)
    α (coeff α) (cutoff d) (signed B) y) (p.scale t) y
    (fun i _ => rep (component (domain B.ε) m 0 (u i))) k = _
  rw [Fintype.card_fin,h₀]
  rfl

include he ha h₁ hm in
theorem entry_integrable (hn : 2 ≤ n) (k : Fin n → ℝ) (t : p.I) (u : Fin n → V B m)
    (y : domain B.ε) : Integrable (entry B α d k t u y) strip := by
  let P := family B he ha h₁ d hm hn t u
  let D := P.data k
  have h₀ : component (domain B.ε) m 0 = coord (domain B.ε) m 0 :=
    component_eq _ _ (Nat.zero_le _)
  have hA : D.A 0 = fun i _ => GraphIncrement.profile (u i) := by
    funext i s v
    change (ModeLeibniz.profile B.ε).indicator
      (iteratedDerivWithin 0 (rep (component (domain B.ε) m 0 (u i)))
        (ModeLeibniz.profile B.ε)) v = _
    have hE : domain B.ε = ModeLeibniz.profile B.ε := union_comm _ _
    rw [iteratedDerivWithin_zero,← hE,h₀]
    by_cases hv : v ∈ domain B.ε
    · rw [indicator_of_mem hv]
      rfl
    rw [indicator_of_notMem hv,GraphIncrement.profile,GraphExistence.rep_out _ hv]
  have hL : D.L 0 = CauchyKernel.coefficient (n-1) α (coeff α) (cutoff d) (signed B) := by
    rw [ModeLeibniz.Data.L, Pi.zero_apply, iteratedDeriv_zero, Fintype.card_fin]
    rfl
  obtain ⟨_,_,h⟩ := D.control (a := 0) (by simp)
  have hI := (h y (P.shape.le y.property)).1
  rw [hL,hA] at hI
  apply hI.congr
  refine Eventually.of_forall fun z => ?_
  change CauchyKernel.coefficient (n-1) α (coeff α) (cutoff d) (signed B) y z *
    ∏ i, Multilinear.delta (p.scale t) 0 y (fun _ => GraphIncrement.profile (u i)) (k i) z = _
  simp only [Multilinear.delta_factored,mul_zero,show phase 0 = 1 by simp [phase],one_mul]
  rfl

theorem entry_update (α : ℝ) (k : Fin n → ℝ) (t : p.I) (u : Fin n → V B m)
    (i : Fin n) (v : V B m) (y : ℝ) (z : ℝ × ℝ) :
    entry B α d k t (update u i v) y z =
      CauchyKernel.coefficient (n-1) α (coeff α) (cutoff d) (signed B) y z *
        ((∏ j ∈ Finset.univ.erase i, difference B (u j) (p.scale t) (k j) y z) *
          difference B v (p.scale t) (k i) y z) := by
  unfold entry
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),update_self]
  congr 2
  apply Finset.prod_congr rfl
  intro j hj
  rw [update_of_ne (Finset.mem_erase.mp hj).1]

theorem difference_add (u v : V B m) (L k y : ℝ) (z : ℝ × ℝ) :
    difference B (u+v) L k y z = difference B u L k y z + difference B v L k y z := by
  simp only [difference,GraphIncrement.profile,map_add,rep_add,Pi.add_apply]
  ring

theorem difference_smul (c : ℂ) (u : V B m) (L k y : ℝ) (z : ℝ × ℝ) :
    difference B (c • u) L k y z = c * difference B u L k y z := by
  simp only [difference,GraphIncrement.profile,map_smul,rep_smul,Pi.smul_apply,smul_eq_mul]
  ring

theorem atom_add (hn : 2 ≤ n) (k : Fin n → ℝ) (t : p.I) (w : Fin n → V B m)
    (i : Fin n) (u v : V B m) :
    atom B he ha h₁ d hm hn k t (update w i (u+v)) =
      atom B he ha h₁ d hm hn k t (update w i u) +
      atom B he ha h₁ d hm hn k t (update w i v) := by
  let P := family B he ha h₁ d hm hn t w
  apply coord_zero_injective _ _ P.pieces P.unique
  apply ContinuousMap.ext
  intro y
  simp only [map_add,add_apply,apply_zero]
  rw [← integral_add (entry_integrable B he ha h₁ d hm hn k t (update w i u) y)
    (entry_integrable B he ha h₁ d hm hn k t (update w i v) y)]
  exact integral_congr_ae (ae_of_all _ fun z => by simp only [entry_update,difference_add,mul_add])

theorem atom_smul (hn : 2 ≤ n) (k : Fin n → ℝ) (t : p.I) (w : Fin n → V B m)
    (i : Fin n) (c : ℂ) (u : V B m) :
    atom B he ha h₁ d hm hn k t (update w i (c • u)) =
      c • atom B he ha h₁ d hm hn k t (update w i u) := by
  let P := family B he ha h₁ d hm hn t w
  apply coord_zero_injective _ _ P.pieces P.unique
  apply ContinuousMap.ext
  intro y
  simp only [map_smul,smul_apply,smul_eq_mul,apply_zero]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [entry_update,difference_smul]
  ring

def linear (hn : 2 ≤ n) (k : Fin n → ℝ) (t : p.I) :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin n => V B m) (V B m) :=
  MultilinearMap.mk' (atom B he ha h₁ d hm hn k t)
    (atom_add B he ha h₁ d hm hn k t) (atom_smul B he ha h₁ d hm hn k t)

theorem linear_apply (hn : 2 ≤ n) (k : Fin n → ℝ) (t : p.I) (u : Fin n → V B m) :
    linear B he ha h₁ d hm hn k t u = atom B he ha h₁ d hm hn k t u := rfl

def size (α : ℝ) (m : ℕ) := SlowCoefficient.constant α (coeff α) (signed B) m

theorem size_nonneg (α : ℝ) (m : ℕ) : 0 ≤ size B α m := SlowCoefficient.constant_nonneg ..

theorem linear_bound (hn : 2 ≤ n) (k : Fin n → ℝ) (t : p.I) (u : Fin n → V B m) :
    (1 + p.scale t * |∑ i, k i|) * ‖linear B he ha h₁ d hm hn k t u‖ ≤
      size B α m * (n : ℝ)^(m+2) * 8^n * ∏ i, ((1 + p.scale t * |k i|) * ‖u i‖) :=
  SlowCoefficient.bound (family B he ha h₁ d hm hn t u) k

section Assembly

variable (ν : C(p.I,ℝ))

theorem joint (hn : 2 ≤ n) :
    Continuous (fun x : (Fin n → ℝ) × p.I × (Fin n → V B m) =>
      linear B he ha h₁ d hm hn x.1 x.2.1 x.2.2) := by
  let P := fun x : (Fin n → ℝ) × p.I × (Fin n → V B m) =>
    family B he ha h₁ d hm hn x.2.1 x.2.2
  exact SlowContinuous.continuous (α := α) (χ := cutoff d)
    (c := coeff α) (q := signed B) P Prod.fst
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (p.scale.continuous.comp continuous_snd.fst.subtypeVal) continuous_fst
    (fun i => (continuous_apply i).comp continuous_snd.snd)

/-- Multiplication by the physical ν is performed at the same time as
the scale and the evaluation of the input jets. -/
def kernel (hn : 2 ≤ n) : SlowPush.Kernel p n (V B m) where
  arity := by omega
  value k t := (ν t : ℂ) • linear B he ha h₁ d hm hn k t
  continuous :=
    (Complex.continuous_ofReal.comp (ν.continuous.comp continuous_snd.fst)).smul
      (joint B he ha h₁ d hm hn)
  C := ‖ν‖ * size B α m * (n : ℝ)^(m+2) * 8^n
  nonneg := by have h := size_nonneg B α m; positivity
  bound k t u := by
    change _ * ‖(ν t : ℂ) • linear B he ha h₁ d hm hn k t u‖ ≤ _
    rw [norm_smul,Complex.norm_real,mul_left_comm]
    refine (mul_le_mul (ν.norm_coe_le_norm t) (linear_bound B he ha h₁ d hm hn k t u)
      ?_ (norm_nonneg _)).trans_eq ?_
    · have h := (p.bar_pos _).trans_le (p.lower _ t.property)
      positivity
    · ring

def familySeries (j : ℕ) := kernel B he ha h₁ d hm ν (n := j+2) (by omega)

def series := SlowPush.series (familySeries B he ha h₁ d hm ν)

def cost (α : ℝ) (m : ℕ) :=
  ‖ν‖ * size B α m * SlowPush.polynomial (m+2+1) * p.L^2

theorem major {R : ℝ} (hR : 0 ≤ R) (hs : p.L * R ≤ 1/32) (j : ℕ) :
    (series B he ha h₁ d hm ν).major R j ≤ cost B ν α m * (1/2 : ℝ)^j :=
  SlowPush.series_major (d := m+2) (familySeries B he ha h₁ d hm ν)
    (mul_nonneg (norm_nonneg ν) (size_nonneg B α m)) (fun _ => le_rfl) hR hs j

end Assembly

end Gsqg.SlowInternal

module

public import Gsqg.SlowInternal
public import Gsqg.SourceTuple
public import Gsqg.LatePush
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

/-!
# The mixed strip nonlinearity on paths, §5.11 Step 3(b)

A single mode acts on real frequencies and on either choice of horizontal
cutoff. The input coordinate of each slot is the jet multiplied at time s
by 1 + λ(s)|k|. The real-frequency version of the multilinear atom follows
the calculation of SlowInternal with the bands in the outer ordering.
-/

noncomputable section
open Set Filter MeasureTheory Function
open scoped Real Topology ContDiff NNReal
namespace Gsqg.LateProductLimit
open VerticalJet Compactness ModeIntegral Multilinear
open Weighted (Front both)
open GraphFront (signed)
open scoped GraphFront

abbrev J (B : Front) := Jet (both B) 1

structure Data (B : Front) where
  thin : B.ε ≤ 1/10
  α : ℝ
  pos : 0 < α
  lt : α < 1
  χ : ℝ → ℝ
  measurable : Measurable χ
  bound : ∀ r, |χ r| ≤ 1

namespace Data
variable {B : Front} (P : Data B) {n : ℕ}

def family (hn : 2 ≤ n) (t : ℝ≥0) (u : Fin n → J B) :
    Family (Fin n) (both B) 1 :=
  SourceTuple.family B P.thin P.pos P.lt t t.val_nonneg P.χ P.measurable P.bound hn u

def value (u : J B) := rep (coord (both B) 1 0 u)

def atom (hn : 2 ≤ n) (k : Fin n → ℝ) (t : ℝ≥0) (u : Fin n → J B) : J B :=
  (family P hn t u).coefficientJet 0 k

def difference (u : J B) (L k y : ℝ) (z : ℝ × ℝ) :=
  value u y - phase (-(L*k*z.1)) * value u (y-z.2)

def entry (k : Fin n → ℝ) (t : ℝ≥0) (u : Fin n → J B)
    (y : ℝ) (z : ℝ × ℝ) :=
  CauchyKernel.coefficient (n-1) P.α (HeatKernel.coefficient P.α) P.χ (signed B) y z *
    ∏ i, difference (u i) (t:ℝ) (k i) y z

theorem apply_zero (hn : 2 ≤ n) (k : Fin n → ℝ) (t : ℝ≥0) (u : Fin n → J B)
    (y : both B) :
    coord (both B) 1 0 (atom P hn k t u) y =
      ∫ z, entry P k t u y z ∂strip := by
  let A := family P hn t u
  have h₀ : component (both B) 1 0 = coord (both B) 1 0 :=
    component_eq _ _ (Nat.zero_le _)
  rw [atom,← h₀,A.coefficientJet_apply (Nat.zero_le _),iteratedDerivWithin_zero,mul_zero,
    show phase 0 = 1 by simp [phase],one_mul]
  change Multilinear.mode (CauchyKernel.coefficient (Fintype.card (Fin n)-1)
    P.α (HeatKernel.coefficient P.α) P.χ (signed B) y) (t:ℝ) y
    (fun i _ => rep (component (both B) 1 0 (u i))) k = _
  rw [Fintype.card_fin,h₀]
  rfl

theorem entry_integrable (hn : 2 ≤ n) (k : Fin n → ℝ) (t : ℝ≥0) (u : Fin n → J B)
    (y : both B) : Integrable (entry P k t u y) strip := by
  let A := family P hn t u
  let D := A.data k
  have h₀ : component (both B) 1 0 = coord (both B) 1 0 :=
    component_eq _ _ (Nat.zero_le _)
  have hA : D.A 0 = fun i _ => value (u i) := by
    funext i s v
    change (ModeLeibniz.profile B.ε).indicator
      (iteratedDerivWithin 0 (rep (component (both B) 1 0 (u i)))
        (ModeLeibniz.profile B.ε)) v = _
    have hE : both B = ModeLeibniz.profile B.ε := KernelProfile.both_eq B
    rw [iteratedDerivWithin_zero,← hE,h₀]
    by_cases hv : v ∈ both B
    · rw [indicator_of_mem hv]
      rfl
    rw [indicator_of_notMem hv,value,GraphExistence.rep_out _ hv]
  have hL : D.L 0 = CauchyKernel.coefficient (n-1) P.α (HeatKernel.coefficient P.α) P.χ (signed B) := by
    rw [ModeLeibniz.Data.L, Pi.zero_apply, iteratedDeriv_zero, Fintype.card_fin]
    rfl
  obtain ⟨_,_,h⟩ := D.control (a := 0) (by simp)
  have hI := (h y (A.shape.le y.property)).1
  rw [hL,hA] at hI
  apply hI.congr
  refine Eventually.of_forall fun z => ?_
  change CauchyKernel.coefficient (n-1) P.α (HeatKernel.coefficient P.α) P.χ (signed B) y z *
    ∏ i, Multilinear.delta (t:ℝ) 0 y (fun _ => value (u i)) (k i) z = _
  simp only [Multilinear.delta_factored,mul_zero,show phase 0 = 1 by simp [phase],one_mul]
  rfl

theorem entry_update (k : Fin n → ℝ) (t : ℝ≥0) (u : Fin n → J B)
    (i : Fin n) (v : J B) (y : ℝ) (z : ℝ × ℝ) :
    entry P k t (update u i v) y z =
      CauchyKernel.coefficient (n-1) P.α (HeatKernel.coefficient P.α) P.χ (signed B) y z *
        ((∏ j ∈ Finset.univ.erase i, difference (u j) (t:ℝ) (k j) y z) *
          difference v (t:ℝ) (k i) y z) := by
  unfold entry
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),update_self]
  congr 2
  apply Finset.prod_congr rfl
  intro j hj
  rw [update_of_ne (Finset.mem_erase.mp hj).1]

theorem difference_add (u v : J B) (L k y : ℝ) (z : ℝ × ℝ) :
    difference (u+v) L k y z = difference u L k y z + difference v L k y z := by
  simp only [difference,value,map_add,rep_add,Pi.add_apply]
  ring

theorem difference_smul (c : ℂ) (u : J B) (L k y : ℝ) (z : ℝ × ℝ) :
    difference (c • u) L k y z = c * difference u L k y z := by
  simp only [difference,value,map_smul,rep_smul,Pi.smul_apply,smul_eq_mul]
  ring

theorem atom_add (hn : 2 ≤ n) (k : Fin n → ℝ) (t : ℝ≥0) (w : Fin n → J B)
    (i : Fin n) (u v : J B) :
    atom P hn k t (update w i (u+v)) =
      atom P hn k t (update w i u) +
      atom P hn k t (update w i v) := by
  let A := family P hn t w
  apply coord_zero_injective _ _ A.pieces A.unique
  apply ContinuousMap.ext
  intro y
  simp only [map_add,add_apply,apply_zero]
  rw [← integral_add (entry_integrable P hn k t (update w i u) y)
    (entry_integrable P hn k t (update w i v) y)]
  exact integral_congr_ae (ae_of_all _ fun z => by simp only [entry_update,difference_add,mul_add])

theorem atom_smul (hn : 2 ≤ n) (k : Fin n → ℝ) (t : ℝ≥0) (w : Fin n → J B)
    (i : Fin n) (c : ℂ) (u : J B) :
    atom P hn k t (update w i (c • u)) =
      c • atom P hn k t (update w i u) := by
  let A := family P hn t w
  apply coord_zero_injective _ _ A.pieces A.unique
  apply ContinuousMap.ext
  intro y
  simp only [map_smul,smul_apply,smul_eq_mul,apply_zero]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [entry_update,difference_smul]
  ring

def linear (hn : 2 ≤ n) (k : Fin n → ℝ) (t : ℝ≥0) :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin n => J B) (J B) :=
  MultilinearMap.mk' (atom P hn k t)
    (atom_add P hn k t) (atom_smul P hn k t)

theorem linear_apply (hn : 2 ≤ n) (k : Fin n → ℝ) (t : ℝ≥0) (u : Fin n → J B) :
    linear P hn k t u = atom P hn k t u := rfl

def size := SlowCoefficient.constant P.α (HeatKernel.coefficient P.α) (signed B) 1

theorem size_nonneg : 0 ≤ size P := SlowCoefficient.constant_nonneg ..

theorem linear_bound (hn : 2 ≤ n) (k : Fin n → ℝ) (t : ℝ≥0) (u : Fin n → J B) :
    (1 + (t:ℝ) * |∑ i, k i|) * ‖linear P hn k t u‖ ≤
      size P * (n : ℝ)^3 * 8^n * ∏ i, ((1 + (t:ℝ) * |k i|) * ‖u i‖) :=
  SlowCoefficient.bound (family P hn t u) k


theorem joint (hn : 2 ≤ n) :
    Continuous (fun x : ((Fin n → ℝ) × ℝ≥0) × (Fin n → J B) =>
      P.linear hn x.1.1 x.1.2 x.2) := by
  let Q := fun x : ((Fin n → ℝ) × ℝ≥0) × (Fin n → J B) => P.family hn x.1.2 x.2
  exact SlowContinuous.continuous (α := P.α) (χ := P.χ)
    (c := HeatKernel.coefficient P.α) (q := signed B) Q (fun x => x.1.1)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (NNReal.continuous_coe.comp continuous_fst.snd) continuous_fst.fst
    (fun i => (continuous_apply i).comp continuous_snd)

def scaled (hn : 2 ≤ n) (k : Fin n → ℝ) (t : ℝ≥0) :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin n => J B) (J B) :=
  (P.linear hn k t).compLinearMap (fun i => ((1 + (t:ℝ) * |k i|)⁻¹ : ℝ) • LinearMap.id)

theorem scaled_apply (hn : 2 ≤ n) (k : Fin n → ℝ) (t : ℝ≥0) (u : Fin n → J B) :
    P.scaled hn k t u = P.linear hn k t (fun i => (1 + (t:ℝ) * |k i|)⁻¹ • u i) := rfl

theorem scaled_bound (hn : 2 ≤ n) (k : Fin n → ℝ) (t : ℝ≥0) (u : Fin n → J B) :
    ‖P.scaled hn k t u‖ ≤ P.size * (n : ℝ)^3 * 8^n * ∏ i, ‖u i‖ := by
  rw [scaled_apply]
  refine (le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right
    (mul_nonneg t.val_nonneg (abs_nonneg (∑ i, k i))))).trans ?_
  have h := P.linear_bound hn k t (fun i => (1 + (t:ℝ) * |k i|)⁻¹ • u i)
  refine h.trans_eq ?_
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have hp : 0 < 1 + (t:ℝ) * |k i| := by positivity
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),← mul_assoc,
    mul_inv_cancel₀ hp.ne',one_mul]

set_option maxHeartbeats 550000 in
theorem scaled_joint (hn : 2 ≤ n) :
    Continuous (fun x : ((Fin n → ℝ) × ℝ≥0) × (Fin n → J B) =>
      P.scaled hn x.1.1 x.1.2 x.2) := by
  let g := fun x : ((Fin n → ℝ) × ℝ≥0) × (Fin n → J B) =>
    fun i => (1 + (x.1.2:ℝ) * |x.1.1 i|)⁻¹ • x.2 i
  have hg : Continuous g := by
    apply continuous_pi
    intro i
    have h : Continuous (fun x : ((Fin n → ℝ) × ℝ≥0) × (Fin n → J B) =>
        1 + (x.1.2:ℝ) * |x.1.1 i|) := by fun_prop
    exact (h.inv₀ (fun x => by positivity)).smul ((continuous_apply i).comp continuous_snd)
  simp only [scaled_apply]
  exact (P.joint hn).comp (f := fun x : ((Fin n → ℝ) × ℝ≥0) × (Fin n → J B) =>
    (x.1, g x)) (continuous_fst.prodMk hg)

set_option maxHeartbeats 550000

section Path
open LatePush (Kernel Space)
open Mixed (mixed)

variable {I : Set ℝ} [CompactSpace I]

def kernel (L : C(I,ℝ)) (hn : 2 ≤ n) : Kernel I n (J B) where
  pos := by omega
  A k t := P.scaled hn k (L t).toNNReal
  joint := (P.scaled_joint hn).comp (f := fun z : ((Fin n → ℝ) × I) × (Fin n → J B) =>
    ((z.1.1,(L z.1.2).toNNReal),z.2))
    ((continuous_fst.fst.prodMk
      (continuous_real_toNNReal.comp (L.continuous.comp continuous_fst.snd))).prodMk continuous_snd)
  C := P.size * (n : ℝ)^3 * 8^n
  nonneg := by have := P.size_nonneg; positivity
  bound _ _ _ := P.scaled_bound hn _ _ _

theorem fiber_continuous (hn : 2 ≤ n) (k : Fin n → ℝ) (u : Fin n → C(I,J B)) :
    Continuous (fun L : C(I,ℝ) => (P.kernel L hn).fiber k u) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (P.scaled_joint hn).comp (f := fun z : C(I,ℝ) × I =>
    ((k,(z.1 z.2).toNNReal),fun i => u i z.2))
    ((continuous_const.prodMk (continuous_real_toNNReal.comp (continuous_fst.eval continuous_snd))).prodMk
      (continuous_pi fun i => (u i).continuous.comp continuous_snd))

def expansion (L : C(I,ℝ)) : SlowStrip.Series (Space I (J B)) :=
  fun j => (P.kernel (n := j+2) L (by omega)).op

def Q (L : C(I,ℝ)) (u : Space I (J B)) := (P.expansion L).sum u

def major (j : ℕ) : ℝ := P.size * SlowPush.polynomial 4 * (1/2)^j

theorem summable : Summable P.major :=
  (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num)).summable.mul_left _

theorem major_bound (L : C(I,ℝ)) (j : ℕ) :
    (P.expansion L).major (1/32) j ≤ P.major j := by
  have hs := P.size_nonneg
  have h := (P.kernel (n := j+2) L (by omega)).op_norm
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
    (Nat.cast_nonneg (α := ℝ) (j+2))) (by positivity : 0 ≤ (1/32:ℝ)^j)).trans ?_
  change P.size * ((j+2:ℕ):ℝ)^3 * 8^(j+2) * (j+2:ℕ) * (1/32:ℝ)^j ≤ _
  calc
    _ = P.size * (((j+2:ℕ):ℝ)^4 * 8^(j+2)) * (1/32:ℝ)^j := by ring
    _ ≤ P.size * (SlowPush.polynomial 4 * 16^j) * (1/32:ℝ)^j :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (SlowPush.polynomial_le 4 j) hs) (by positivity)
    _ = P.major j := by
      unfold major
      rw [show (1/2 : ℝ) = 16 * (1/32) by norm_num,mul_pow]
      ring

theorem major_summable (L : C(I,ℝ)) : Summable ((P.expansion L).major (1/32)) :=
  P.summable.of_nonneg_of_le (fun j => by unfold SlowStrip.Series.major; positivity)
    (P.major_bound L)

theorem term_limit {L : C(I,ℝ)} {M : ℕ → C(I,ℝ)} (hL : Tendsto M atTop (𝓝 L))
    (u : Space I (J B)) (j : ℕ) :
    Tendsto (fun n => (P.expansion (M n)).term u j) atTop (𝓝 ((P.expansion L).term u j)) := by
  let hn : 2 ≤ j+2 := by omega
  have h := LatePush.Kernel.limit (a := P.kernel L hn)
    (b := fun n => P.kernel (M n) hn)
    (C := P.size * (((j+2:ℕ):ℝ))^3 * 8^(j+2))
    (fun _ => by exact le_rfl)
    (fun k w => ((P.fiber_continuous hn k w).tendsto L).comp hL) (fun _ => u)
  exact h

theorem limit {L : C(I,ℝ)} {M : ℕ → C(I,ℝ)} {u : Space I (J B)}
    {v : ℕ → Space I (J B)} (hL : Tendsto M atTop (𝓝 L)) (hu : ‖u‖ ≤ 1/32)
    (hv : ∀ᶠ j in atTop, ‖v j‖ ≤ 1/32) (hc : Tendsto v atTop (𝓝 u)) :
    Tendsto (fun j => P.Q (M j) (v j)) atTop (𝓝 (P.Q L u)) := by
  have hfixed : Tendsto (fun j => P.Q (M j) u) atTop (𝓝 (P.Q L u)) := by
    refine tendsto_tsum_of_dominated_convergence
      (f := fun n => (P.expansion (M n)).term u) (g := (P.expansion L).term u)
      ((P.summable.mul_right (1/32)).mul_right ‖u‖) ?_ ?_
    · intro j
      exact P.term_limit hL u j
    · filter_upwards with n j
      have hd := (P.expansion (M n)).term_diff hu
        (show ‖(0 : Space I (J B))‖ ≤ 1/32 by norm_num) j
      rw [SlowStrip.Series.term_zero, sub_zero, sub_zero] at hd
      exact hd.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (P.major_bound _ _) (by positivity)) (norm_nonneg _))
  have hzero : Tendsto (fun n => P.Q (M n) (v n) - P.Q (M n) u) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := (tendsto_iff_norm_sub_tendsto_zero.mp hc).const_mul ((∑' j, P.major j) * (1/32))
    rw [mul_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ h
    filter_upwards [hv] with n hn
    have hd := (P.expansion (M n)).dist_sum (P.major_summable _) hn hu
    rw [dist_eq_norm, dist_eq_norm] at hd
    exact hd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((P.major_summable _).tsum_le_tsum (P.major_bound _ ) P.summable) (by positivity))
      (norm_nonneg _))
  simpa only [sub_add_cancel, zero_add] using hzero.add hfixed

/-- Physical inverse of each homogeneous part, including all mixed-measure
tuples summing to zero. The weights cancel at the same time in every slot. -/
theorem term_synth {L : C(I,ℝ)} {u f : Space I (J B)}
    (hl : ∀ t, 0 ≤ L t) (hw : ∀ᵐ k ∂mixed, ∀ t, u k t = (1+L t*|k|) • f k t)
    (j : ℕ) (t : I) (x : ℝ) :
    StarProduct.synth mixed ((P.expansion L).term u j) x t =
      ∫ k, phase ((∑ i, k i)*x) •
        P.atom (n := j+2) (by omega) k (L t).toNNReal (fun i => f (k i) t)
        ∂LatePush.tuples (j+2) := by
  refine ((P.kernel (n := j+2) L (by omega)).op_apply (fun _ => u) t x).trans ?_
  have hpi : ∀ᵐ k ∂LatePush.tuples (j+2), ∀ i,
      u (k i) t = (1+L t*|k i|) • f (k i) t :=
    ae_all_iff.mpr fun i =>
      ((Measure.quasiMeasurePreserving_eval (fun _ : Fin (j+2) => mixed) i).ae hw).mono
        (fun _ h => h t)
  apply integral_congr_ae
  filter_upwards [hpi] with k hk
  have he (i : Fin (j+2)) : (1+L t*|k i|)⁻¹ • u (k i) t = f (k i) t := by
    have := hl t
    rw [hk,inv_smul_smul₀ (by positivity)]
  simp only [kernel,scaled_apply,linear_apply,Real.coe_toNNReal _ (hl t),he]
end Path
end Data
end Gsqg.LateProductLimit

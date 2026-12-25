module

public import Gsqg.LateLinearPotential
public import Gsqg.LateQuadraticLimit

@[expose] public section

/-!
# Reflection of the nonlinear potential on the late time slab

Negate the complete tuple of mixed frequencies, keeping the atoms.
For central reflection the change of sign in each input difference
is canceled by the kernel parity in that homogeneous degree.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped ComplexConjugate Gsqg.GraphFront

namespace Gsqg.LateQuadraticReality
open Weighted (Front both)
open GraphFront (signed)
open VerticalJet (Jet domain)
open GraphIncrement (profile)
open Mixed (mixed)
open Multilinear (frequencies phase spectral mode)
open CauchyKernel (coefficient)
open KernelTaylor (modeTerm)
open KernelExpansion (form)

set_option maxHeartbeats 650000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 90000

variable {F : Front} {χ : ℝ → ℝ} {α c L x y : ℝ} {j : ℕ}
    {f : ℝ → Jet (domain F.ε) 1}

/-- Product negation preserves both parts of each mixed frequency. -/
theorem invariant (n : ℕ) : Measure.IsNegInvariant (frequencies (Fin n) mixed) := by
  let := LateSynthesis.neg_invariant
  have h : MeasurePreserving Neg.neg (frequencies (Fin n) mixed)
      (frequencies (Fin n) mixed) :=
    measurePreserving_pi (fun _ : Fin n => mixed) (fun _ : Fin n => mixed)
      (f := fun _ => Neg.neg) (fun _ => Measure.measurePreserving_neg mixed)
  exact ⟨h.map_eq⟩

theorem real_kernel (F : Front) (α c : ℝ) (χ : ℝ → ℝ) (j : ℕ) (y : ℝ) (z : ℝ × ℝ) :
    conj (coefficient (j+1) α c χ (signed F) y z) =
      coefficient (j+1) α c χ (signed F) y z := by
  by_cases h : z = 0 <;> simp [coefficient,h,signed]

theorem flip_kernel (F : Front) (α c : ℝ) (hχ : ∀ r, χ (-r) = χ r)
    (j : ℕ) (y : ℝ) (z : ℝ × ℝ) :
    coefficient (j+1) α c χ (signed F) (-y) (-z) =
      (-1 : ℂ)^(j+2) * coefficient (j+1) α c χ (signed F) y z := by
  unfold coefficient
  by_cases h : z = 0
  · simp [h]
  rw [ite_eq_right (neg_ne_zero.mpr h),ite_eq_right h]
  simp only [Prod.fst_neg,Prod.snd_neg,hχ,WaveSymmetry.potential_flip,signed,
    show -y - -z.2 = -(y-z.2) by ring,Weighted.p_odd,Complex.ofReal_neg,
    Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_one]
  rw [pow_succ (-1 : ℂ) (j+1)]
  ring

def Paired {ε : ℝ} (g : ℝ → Jet (domain ε) 1) (k : ℝ) : Prop :=
  ∀ t, conj (profile (g (-k)) t) = profile (g k) t ∧
    profile (g (-k)) (-t) = -profile (g k) t

theorem phase_real (a : ℝ) : conj (phase (-a)) = phase a := by
  simp [phase,← Complex.exp_conj]

theorem real_difference {ε : ℝ} {g : ℝ → Jet (domain ε) 1} {k : ℝ} (h : Paired g k)
    (L r y v : ℝ) :
    conj (profile (g (-k)) y - phase (-(L*(-k)*r)) * profile (g (-k)) (y-v)) =
      profile (g k) y - phase (-(L*k*r)) * profile (g k) (y-v) := by
  rw [map_sub,map_mul,(h y).1,(h (y-v)).1,mul_neg,neg_mul,phase_real]

theorem flip_difference {ε : ℝ} {g : ℝ → Jet (domain ε) 1} {k : ℝ} (h : Paired g k)
    (L r y v : ℝ) :
    profile (g (-k)) (-y) - phase (-(L*(-k)*(-r))) * profile (g (-k)) (-y - -v) =
      -(profile (g k) y - phase (-(L*k*r)) * profile (g k) (y-v)) := by
  rw [show -y - -v = -(y-v) by ring, (h y).2,(h (y-v)).2,mul_neg L k,neg_mul_neg,mul_neg]
  ring

theorem real_mode (χ : ℝ → ℝ) (α c L x y : ℝ) {k : Fin (j+2) → ℝ}
    (hk : ∀ i, Paired f (k i)) :
    conj (modeTerm α c χ (signed F) L x y f j (-k)) =
      modeTerm α c χ (signed F) L x y f j k := by
  rw [modeTerm,modeTerm,spectral,spectral,map_mul]
  simp only [Pi.neg_apply,Finset.sum_neg_distrib,neg_mul,phase_real]
  refine congrArg (phase ((∑ i, k i)*x) * ·) ?_
  rw [mode,mode,← integral_conj]
  apply integral_congr_ae
  filter_upwards with z
  rw [map_mul,real_kernel,map_prod]
  refine congrArg (coefficient (j+1) α c χ (signed F) y z * ·) ?_
  exact Finset.prod_congr rfl fun i _ => real_difference (hk i) L z.1 y z.2

theorem flip_mode (hχ : ∀ r, χ (-r) = χ r) (α c L x y : ℝ)
    {k : Fin (j+2) → ℝ} (hk : ∀ i, Paired f (k i)) :
    modeTerm α c χ (signed F) L (-x) (-y) f j (-k) =
      modeTerm α c χ (signed F) L x y f j k := by
  rw [modeTerm,modeTerm,spectral,spectral]
  simp only [Pi.neg_apply,Finset.sum_neg_distrib,neg_mul_neg]
  refine congrArg (phase ((∑ i, k i)*x) * ·) ?_
  rw [mode,mode,← WaveSymmetry.strip_reflected]
  apply integral_congr_ae
  filter_upwards with z
  have hdiff (i : Fin (j+2)) := flip_difference (hk i) L z.1 y z.2
  simp only [flip_kernel F α c hχ,Pi.neg_apply,Prod.fst_neg,Prod.snd_neg,
    hdiff,Finset.prod_neg,Finset.card_univ,Fintype.card_fin]
  rw [mul_mul_mul_comm,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]

theorem form_symmetry (hχ : ∀ r, χ (-r) = χ r) (α c L x y : ℝ)
    (hf : ∀ᵐ k ∂mixed, Paired f k) (j : ℕ) :
    conj (form mixed α c χ (signed F) L x y f j) = form mixed α c χ (signed F) L x y f j ∧
    form mixed α c χ (signed F) L (-x) (-y) f j = form mixed α c χ (signed F) L x y f j := by
  let := invariant (j+2)
  have hk : ∀ᵐ k ∂frequencies (Fin (j+2)) mixed, ∀ i, Paired f (k i) :=
    ae_all_iff.mpr fun i =>
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin (j+2) => mixed) i).ae hf
  unfold form
  constructor
  · rw [← integral_conj]
    conv_lhs => rw [← integral_neg_eq_self]
    apply integral_congr_ae
    filter_upwards [hk] with k h
    exact real_mode χ α c L x y h
  conv_lhs => rw [← integral_neg_eq_self]
  apply integral_congr_ae
  filter_upwards [hk] with k h
  exact flip_mode hχ α c L x y h

section Source
open LateQuadraticLimit (Input backward potential expression frozen)
open EarlySpectral (Scale)
open LateSourceSymmetry (reflect)
open WaveTrace (Strip)
open LateSymbolLimit (clock)

variable {R T Λ l : ℝ} {u b v : Input (Scale R) F.ε}

theorem paired (hu : LateLinearPotential.Odd (backward (I := Scale R) F u)) (s : Scale R) :
    ∀ᵐ k ∂mixed, Paired (fun k => u k s) k := by
  filter_upwards [hu,LateQuadraticLimit.backward_ae (I := Scale R) F u,
    LateSpace.ae_neg (LateQuadraticLimit.backward_ae (I := Scale R) F u)] with k hk ha hb
  have h (t : ℝ) : WaveKernel.value F 1 (backward (I := Scale R) F u k s) t = profile (u k s) t := by
    rw [ha]
    exact congrFun (LateQuadraticLimit.value_symm F (u k s)) t
  have h' (t : ℝ) : WaveKernel.value F 1 (backward (I := Scale R) F u (-k) s) t = profile (u (-k) s) t := by
    rw [hb]
    exact congrFun (LateQuadraticLimit.value_symm F (u (-k) s)) t
  intro t
  obtain ⟨h₁,h₂⟩ := hk s
  change conj (profile (u (-k) s) t) = profile (u k s) t ∧
    profile (u (-k) s) (-t) = -profile (u k s) t
  rw [← h' t,← h' (-t),← h t,← WaveSymmetry.jet_apply,h₁]
  have ht := WaveSymmetry.sigma_apply F 1 (backward (I := Scale R) F u (-k) s) t
  rw [h₂] at ht
  exact ⟨rfl,by rw [ht,neg_neg]⟩

theorem potential_symmetry (α : ℝ) (hχ : ∀ r, χ (-r) = χ r) (L : C(Scale R,ℝ))
    (hu : LateLinearPotential.Odd (backward (I := Scale R) F u)) (x : ℝ) (s : Scale R) (y : both F) :
    conj (potential F α χ L u x s y) = potential F α χ L u x s y ∧
    potential F α χ L u (-x) s (reflect y) = potential F α χ L u x s y := by
  have h := form_symmetry (F := F) hχ α (HeatKernel.coefficient α) (L s) x y (paired hu s)
  unfold potential
  rw [Complex.conj_tsum]
  exact ⟨tsum_congr fun j => (h j).1,tsum_congr fun j => (h j).2⟩

theorem symmetry (α d : ℝ) (w : Strip T R Λ l)
    (hu : LateLinearPotential.Odd (backward (I := Scale R) F u))
    (hb : LateLinearPotential.Odd (backward (I := Scale R) F b))
    (hv : LateLinearPotential.Odd (backward (I := Scale R) F v)) (x : ℝ) (s : Scale R) (y : both F) :
    conj (expression F α d w u b v x s y) = expression F α d w u b v x s y ∧
    expression F α d w u b v (-x) s (reflect y) = expression F α d w u b v x s y := by
  have hχ : ∀ r : ℝ, GevreyBump.ρ (-r/d) = GevreyBump.ρ (r/d) :=
    fun r => by rw [neg_div,GevreyBump.even]
  have hg := potential_symmetry (χ := fun r => GevreyBump.ρ (r/d)) α hχ
    (clock w).val hu x s y
  have hs := potential_symmetry (χ := fun r => GevreyBump.ρ (r/d)) α hχ
    (clock w).val hb x s y
  have hf := potential_symmetry (χ := fun _ => 1) α (fun _ => rfl) (frozen R l) hv x s y
  unfold expression
  rw [map_sub,map_sub,map_mul,Complex.conj_ofReal,hg.1,hs.1,hf.1,hg.2,hs.2,hf.2]
  exact ⟨rfl,rfl⟩

end Source
end Gsqg.LateQuadraticReality

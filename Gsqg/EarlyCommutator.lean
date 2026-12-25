module

public import Gsqg.EarlyRestart
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-!
# Early weighted transport estimates

Lemma 5.10, equations st:comm and st:cw. All estimates here are
pointwise at a common time, with p = p₁, P = π and H = l². The
background bounds are only used at the current spatial point.
-/

noncomputable section
open Set Finset Module
namespace Gsqg.EarlyCommutator

abbrev Matrix := Point →L[ℝ] ℝ
abbrev Vel := ℕ → ℕ → Point
abbrev Grad := ℕ → ℕ → Matrix

/-- If skip is true this is the commutator. Otherwise it is the
full product rule, including the term with no derivatives on V. -/
def sumTerms (skip : Bool) (i j : ℕ) (V : Vel) (U : Grad) : ℝ :=
  ∑ a ∈ range (i+1), ∑ b ∈ range (j+1),
    if skip = true ∧ a+b=0 then 0 else
      (Nat.choose i a : ℝ) * Nat.choose j b * U (i-a) (j-b) (V a b)

theorem sum_bound {i j m : ℕ} {V : Vel} {U : Grad} {w C : ℝ} {skip : Bool}
    (hm : i+j ≤ m) (hw : 0 ≤ w) (hc : 0 ≤ C)
    (h : ∀ a ≤ i, ∀ b ≤ j, (skip = true → 0 < a+b) →
      w * |U (i-a) (j-b) (V a b)| ≤ C) :
    w * |sumTerms skip i j V U| ≤ 2^m * C := by
  let c := fun a b : ℕ => (Nat.choose i a : ℝ) * Nat.choose j b
  let u := fun a b : ℕ => if skip = true ∧ a+b=0 then (0:ℝ)
    else c a b * U (i-a) (j-b) (V a b)
  have he : (∑ a ∈ range (i+1), ∑ b ∈ range (j+1), c a b * C) = 2^(i+j) * C := by
    unfold c
    simp_rw [← Finset.sum_mul,← Finset.mul_sum,← Nat.cast_sum,Nat.sum_range_choose]
    rw [← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose]
    simp [pow_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
    (by norm_num : (1:ℝ) ≤ 2) hm) hc)
  rw [← he]
  change w * |∑ a ∈ range (i+1), ∑ b ∈ range (j+1), u a b| ≤ _
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hw).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hw).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b hb
  have h₀ : 0 ≤ c a b := by unfold c; positivity
  unfold u
  split
  · simpa using mul_nonneg h₀ hc
  · rename_i hn
    rw [abs_mul, abs_of_nonneg h₀,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h a (Nat.le_of_lt_succ (mem_range.mp ha))
      b (Nat.le_of_lt_succ (mem_range.mp hb)) (by intro hs; by_contra! hh; exact hn ⟨hs,by omega⟩)) h₀

variable {N p P H C D U A B : ℝ} {i j a b m : ℕ}

/-- The two-sided information on pP is used differently for the two
velocity components. -/
structure Scale (N p P H : ℝ) : Prop where
  Nlarge : 1 ≤ N
  Pbig : 1 ≤ P
  ppos : 0 < p
  inv : p⁻¹ ≤ P
  Hlarge : 1 ≤ H
  high : p*P ≤ H

def wt (N p P : ℝ) (i j : ℕ) : ℝ := ((N*P)^j)⁻¹ * p^i

namespace Scale
variable (s : Scale N p P H)
include s

theorem npos : 0 < N := zero_lt_one.trans_le s.Nlarge
theorem peak_pos : 0 < P := zero_lt_one.trans_le s.Pbig
theorem hpos : 0 < H := zero_lt_one.trans_le s.Hlarge
theorem np : 0 < N*P := mul_pos s.npos s.peak_pos
theorem wt_pos (i j : ℕ) : 0 < wt N p P i j :=
  mul_pos (inv_pos.mpr (pow_pos s.np j)) (pow_pos s.ppos i)

theorem wt_bound (j : ℕ) (h : i ≤ m) : wt N p P i j ≤ H^m :=
  EarlyBootstrap.source_weight j s.Nlarge s.Pbig s.ppos s.Hlarge s.high h

omit s in
theorem split (ha : a ≤ i) (hb : b ≤ j) :
    wt N p P i j = wt N p P a b * wt N p P (i-a) (j-b) := by
  unfold wt
  rw [mul_mul_mul_comm,← mul_inv,← pow_add,← pow_add,
    Nat.add_sub_of_le hb,Nat.add_sub_of_le ha]

theorem shift_x (i j : ℕ) : wt N p P i j = p⁻¹ * wt N p P (i+1) j := by
  unfold wt
  rw [pow_succ,mul_left_comm,mul_left_comm p⁻¹,inv_mul_cancel₀ s.ppos.ne',mul_one]

theorem shift_y (i j : ℕ) : wt N p P i j = (N*P) * wt N p P i (j+1) := by
  unfold wt
  rw [pow_succ,mul_inv,← mul_assoc,mul_left_comm (N*P),mul_inv_cancel₀ s.np.ne',mul_one]

theorem shear_gain (i j : ℕ) :
    wt N p P i (j+1) ≤ N⁻¹ * wt N p P (i+1) j := by
  have hY : P⁻¹ ≤ p := (inv_le_comm₀ s.peak_pos s.ppos).mpr s.inv
  calc
    wt N p P i (j+1) = N⁻¹ * wt N p P i j * P⁻¹ := by
      unfold wt
      rw [pow_succ,mul_inv,mul_inv]
      ring
    _ ≤ N⁻¹ * wt N p P i j * p :=
      mul_le_mul_of_nonneg_left hY (mul_nonneg (inv_nonneg.mpr s.npos.le) (s.wt_pos i j).le)
    _ = N⁻¹ * wt N p P (i+1) j := by unfold wt; rw [pow_succ]; ring

end Scale

/-- The shear term has no loss at j=0: its coefficient vanishes. -/
theorem shear_bound (s : Scale N p P H) (hm : i+j ≤ m) (hU : 0 ≤ U)
    {w : ℕ → ℕ → ℝ} (hw : ∀ k l, k+l ≤ m → wt N p P k l * |w k l| ≤ U) (r : ℝ) :
    wt N p P i j * |(j:ℝ) * r * w (i+1) (j-1)| ≤
      m * |r| * N⁻¹ * U := by
  cases j with
  | zero =>
    have := s.npos
    simp only [Nat.cast_zero,zero_mul,abs_zero,mul_zero]
    positivity
  | succ j =>
    have hs := s.shear_gain i j
    have h : wt N p P i (j+1) * |w (i+1) j| ≤ N⁻¹ * U := by
      refine (mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hw (i+1) j (by omega)) (inv_nonneg.mpr s.npos.le)
    have hj : ((j+1 : ℕ):ℝ) ≤ m := by exact_mod_cast (by omega : j+1 ≤ m)
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),mul_left_comm, mul_assoc _ N⁻¹]
    have hN := s.npos
    exact mul_le_mul (mul_le_mul_of_nonneg_right hj (abs_nonneg _)) h
      (mul_nonneg (s.wt_pos _ _).le (abs_nonneg _)) (by positivity)

/-- Bounds for a velocity split into two parts: C controls its ordinary
uniform norm, D multiplies the corresponding same-order derivative of
the transported perturbation. -/
def VelocityBound (m : ℕ) (N p P C D U : ℝ) (V : Vel) : Prop :=
  ∀ a b, a+b ≤ m → wt N p P a b * ‖V a b‖ ≤ wt N p P a b * C + D*U

def GradientBound (m : ℕ) (N p P U : ℝ) (G : Grad) : Prop :=
  ∀ i j, i+j < m →
    wt N p P (i+1) j * |G i j (Basis.finTwoProd ℝ 0)| ≤ U ∧
    wt N p P i (j+1) * |G i j (Basis.finTwoProd ℝ 1)| ≤ U

theorem component_bound (s : Scale N p P H)
    (ha : a ≤ i) (hb : b ≤ j) (hC : 0 ≤ C) (hD : 0 ≤ D) (hU : 0 ≤ U)
    {q v z : ℝ} (hq' : q ≤ N*P) (hl : wt N p P a b * q ≤ N*H^m)
    (hv : wt N p P a b * |v| ≤ wt N p P a b * C + D*U)
    (hz : wt N p P (i-a) (j-b) * |z| ≤ q*U) :
    wt N p P i j * (|v| * |z|) ≤ (N*H^m*C + (N*P)*D*U)*U := by
  have h := mul_le_mul hv hz (mul_nonneg (s.wt_pos _ _).le (abs_nonneg _))
    (add_nonneg (mul_nonneg (s.wt_pos _ _).le hC) (mul_nonneg hD hU))
  rw [Scale.split ha hb, mul_mul_mul_comm]
  refine h.trans ?_
  calc
    _ = (wt N p P a b * q * C + q * D * U)*U := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_right hl hC)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq' hD) hU)) hU

theorem commutator_bound {V : Vel} {G : Grad} (s : Scale N p P H)
    (hm : i+j ≤ m) (hC : 0 ≤ C) (hD : 0 ≤ D) (hU : 0 ≤ U)
    (hv : VelocityBound m N p P C D U V) (hg : GradientBound m N p P U G) :
    wt N p P i j * |sumTerms true i j V G| ≤
      2^m * (2*((N*H^m*C + (N*P)*D*U)*U)) := by
  have hN := s.npos
  have hP := s.peak_pos
  have hH := s.hpos
  refine sum_bound hm (s.wt_pos _ _).le (by positivity) ?_
  intro a ha b hb hpos
  have hh := hpos rfl
  have hab : a+b ≤ m := by omega
  have hg' := hg (i-a) (j-b) (by omega)
  obtain ⟨hl,hr⟩ := EarlyBootstrap.commutator_weights s.Nlarge s.Pbig s.ppos s.inv
    s.Hlarge s.high hh hab
  have hx : wt N p P a b * p⁻¹ ≤ N*H^m := by
    rw [← div_eq_mul_inv]
    exact hl.trans (le_mul_of_one_le_left (pow_nonneg hH.le _) s.Nlarge)
  have hp' : p⁻¹ ≤ N*P := s.inv.trans (le_mul_of_one_le_left hP.le s.Nlarge)
  let z := V a b
  let L := G (i-a) (j-b)
  have h₁ := component_bound (v := z.1) (z := L (Basis.finTwoProd ℝ 0))
    s ha hb hC hD hU hp' hx
    ((mul_le_mul_of_nonneg_left (norm_fst_le z) (s.wt_pos _ _).le).trans (hv a b hab))
    (by rw [s.shift_x (i-a) (j-b),mul_assoc]
        exact mul_le_mul_of_nonneg_left hg'.1 (inv_nonneg.mpr s.ppos.le))
  have h₂ := component_bound (v := z.2) (z := L (Basis.finTwoProd ℝ 1))
    s ha hb hC hD hU le_rfl hr
    ((mul_le_mul_of_nonneg_left (norm_snd_le z) (s.wt_pos _ _).le).trans (hv a b hab))
    (by rw [s.shift_y (i-a) (j-b),mul_assoc]
        exact mul_le_mul_of_nonneg_left hg'.2 s.np.le)
  have hz : z.1 • Basis.finTwoProd ℝ 0 + z.2 • Basis.finTwoProd ℝ 1 = z := by
    ext <;> simp
  have he : L z = z.1 * L (Basis.finTwoProd ℝ 0) + z.2 * L (Basis.finTwoProd ℝ 1) := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul L,← map_smul L,← map_add,hz]
  change wt N p P i j * |L z| ≤ _
  rw [he,two_mul]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (s.wt_pos _ _).le).trans ?_
  rw [mul_add,abs_mul,abs_mul]
  exact add_le_add h₁ h₂

/-- In the source term a gradient of the smooth background is available
even when all m derivatives hit the background. The zeroth velocity
derivative is used here. -/
theorem source_bound {F : Vel} {W : Grad} (s : Scale N p P H)
    (hm : i+j ≤ m) (hA : 0 ≤ A) (hD : 0 ≤ D) (hU : 0 ≤ U) (hB : 0 ≤ B)
    (hf : VelocityBound m N p P A D U F) (hw : ∀ a b, a+b ≤ m → ‖W a b‖ ≤ B) :
    wt N p P i j * |sumTerms false i j F W| ≤
      2^m * (B * (H^m*A + H^m*D*U)) := by
  have hH := s.hpos
  refine sum_bound hm (s.wt_pos _ _).le (by positivity) ?_
  intro a ha b hb _
  have hv : wt N p P i j * ‖F a b‖ ≤ H^m*A + H^m*D*U := by
    have h := mul_le_mul_of_nonneg_left (hf a b (by omega))
      (s.wt_pos (i-a) (j-b)).le
    rw [← mul_assoc, mul_comm (wt N p P (i-a) (j-b)),← Scale.split ha hb,
      mul_add,← mul_assoc,mul_comm (wt N p P (i-a) (j-b)),← Scale.split ha hb,← mul_assoc] at h
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_right (s.wt_bound j (by omega)) hA)
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (s.wt_bound (j-b) (by omega)) hD) hU))
  rw [← Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left ((W (i-a) (j-b)).le_opNorm _) (s.wt_pos _ _).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul (hw _ _ (by omega)) hv
    (mul_nonneg (s.wt_pos _ _).le (norm_nonneg _)) hB

/-- Pointwise coefficients ready for time integration. C is the linear
velocity bound, D the coefficient of the convolution of the perturbation,
B the background derivative bound and A the external source bound. -/
def linearCoeff (m : ℕ) (N H r C D B : ℝ) : ℝ :=
  m * |r| * N⁻¹ + 2^m*2*N*H^m*C + 2^m*B*H^m*D

def quadraticCoeff (m : ℕ) (N P D : ℝ) : ℝ := 2^m*2*N*P*D
def forcing (m : ℕ) (H A B : ℝ) : ℝ := 2^m*B*H^m*A

def residual (p r : ℝ) (i j : ℕ) (w : ℕ → ℕ → ℝ)
    (V : Vel) (G : Grad) (F : Vel) (W : Grad) : ℝ :=
  -(p^i) * ((j:ℝ)*r*w (i+1) (j-1) + sumTerms true i j V G + sumTerms false i j F W)

theorem residual_bound {V F : Vel} {G W : Grad} {w : ℕ → ℕ → ℝ}
    (s : Scale N p P H) (hm : i+j ≤ m)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) (hU : 0 ≤ U)
    (hw : ∀ k l, k+l ≤ m → wt N p P k l * |w k l| ≤ U)
    (hv : VelocityBound m N p P C D U V) (hg : GradientBound m N p P U G)
    (hf : VelocityBound m N p P A D U F) (hW : ∀ a b, a+b ≤ m → ‖W a b‖ ≤ B) (r : ℝ) :
    ((N*P)^j)⁻¹ * |residual p r i j w V G F W| ≤ forcing m H A B +
      (linearCoeff m N H r C D B + quadraticCoeff m N P D * U) * U := by
  unfold residual
  rw [abs_mul,abs_neg,abs_of_pos (pow_pos s.ppos i),← mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) (s.wt_pos i j).le)
  rw [mul_add]
  refine le_trans (add_le_add
    (mul_le_mul_of_nonneg_left (abs_add_le _ _) (s.wt_pos i j).le)
    (source_bound s hm hA hD hU hB hf hW)) ?_
  rw [mul_add]
  refine (add_le_add (add_le_add (shear_bound s hm hU hw r)
    (commutator_bound s hm hC hD hU hv hg)) le_rfl).trans_eq ?_
  unfold forcing linearCoeff quadraticCoeff
  ring

section Derivatives

open EarlyTensor EarlyTransport Partials EarlyHigher
open EarlyKernel (Domain)
open EarlyBootstrap (Jet jetNorm)

variable {T K : ℝ} {u : Domain T → ℝ}

/-- The conventional order of coordinate differentiation can be used
even with exactly m finite derivatives. -/
theorem second_mixed (hu : BddJet m K u) (t : Time T) (hm : i+j < m) :
    coord 1 (mixed i j (fun y => u (t,y))) = mixed i (j+1) (fun y => u (t,y)) := by
  induction i with
  | zero => simp only [mixed,Function.iterate_zero_apply,Function.iterate_succ_apply']
  | succ i ih =>
    let f : Domain T → ℝ := fun p => mixed i j (fun y => u (p.1,y)) p.2
    have hf : BddJet 2 K f := EarlyRestart.mixed_bdd hu (by omega)
    rw [← coord_first_mixed,← coord_first_mixed,← ih (by omega)]
    funext x
    have hh : ContDiff ℝ 2 (fun y => f (t,y)) := by simpa using hf.slice t
    change coord 1 (coord 0 (fun y => f (t,y))) x = coord 0 (coord 1 (fun y => f (t,y))) x
    rw [EarlyRestart.second_entry hf, EarlyRestart.second_entry hf]
    exact hh.contDiffAt.isSymmSndFDerivAt (by norm_num) _ _

def values (u : Domain T → ℝ) (t : Time T) (x : Point) (i j : ℕ) : ℝ :=
  mixed i j (fun y => u (t,y)) x

def gradients (u : Domain T → ℝ) (t : Time T) (x : Point) (i j : ℕ) : Matrix :=
  fderiv ℝ (mixed i j (fun y => u (t,y))) x

/-- Both coordinate costs are read from the same weighted supremum,
using a derivative at most of order m. -/
theorem gradient_bound (hu : BddJet m K u) (t : Time T) (x : Point)
    (hw : ∀ k l, k+l ≤ m → wt N p P k l * |values u t x k l| ≤ U) :
    GradientBound m N p P U (gradients u t x) := by
  intro k l hkl
  change wt N p P (k+1) l * |coord 0 (mixed k l (fun y => u (t,y))) x| ≤ U ∧
    wt N p P k (l+1) * |coord 1 (mixed k l (fun y => u (t,y))) x| ≤ U
  rw [coord_first_mixed,second_mixed hu t hkl]
  exact ⟨hw (k+1) l (by omega),hw k (l+1) (by omega)⟩

theorem values_bound {p₁ π₁ : ℝ → ℝ} (hu : BddJet m K u)
    (t : Time T) (s : Scale N (p₁ t) (π₁ t) H) (x : Point) (k l : ℕ) (hkl : k+l ≤ m) :
    wt N (p₁ t) (π₁ t) k l * |values u t x k l| ≤
      jetNorm N p₁ π₁ (EarlyRestart.D m u) t := by
  let β : Jet m := ⟨(⟨k,by omega⟩,⟨l,by omega⟩),by dsimp; exact hkl⟩
  have hd : BddAbove (Set.range fun y => |EarlyRestart.D m u β t y|) :=
    ⟨K,forall_mem_range.mpr (EarlyRestart.D_bound hu β t t.property)⟩
  have hb := EarlyBootstrap.derivative_le β x s.npos s.ppos s.peak_pos hd
  rw [EarlyRestart.D_at] at hb
  exact (le_div_iff₀' (s.wt_pos k l)).mp hb

theorem background_bound (hu : BddJet (m+1) K u) (t : Time T) (x : Point)
    (i j : ℕ) (h : i+j ≤ m) : ‖gradients u t x i j‖ ≤ K :=
  (EarlyRestart.mixed_bdd (i := i) (j := j) (n := 1) hu (by omega)).deriv.bound (t,x)

end Derivatives

section Application
open EarlyTensor EarlyHigher
open EarlyKernel (Domain)
open EarlyBootstrap (Jet jetNorm)

variable {T K : ℝ} {u w : Domain T → ℝ} {V F : Domain T → Point}
    {p₁ π₁ : ℝ → ℝ}

def vvalues (V : Domain T → Point) (t : Time T) (x : Point) (i j : ℕ) : Point :=
  (values (fun p => (V p).1) t x i j, values (fun p => (V p).2) t x i j)

def term (p r : ℝ) (u w : Domain T → ℝ) (V F : Domain T → Point)
    (t : Time T) (x : Point) (β : Jet m) : ℝ :=
  residual p r β.val.1.val β.val.2.val (values u t x) (vvalues V t x) (gradients u t x)
    (vvalues F t x) (gradients w t x)

/-- The commutator inequality in the exact input form of
EarlyRestart.Estimates. The top spatial derivative is never exceeded
for u. The one additional derivative of the background w is explicit. -/
theorem term_bound (t : Time T) (x : Point) (β : Jet m)
    (s : Scale N (p₁ t) (π₁ t) H)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hu : BddJet m K u) (hw : BddJet (m+1) B w)
    (hv : VelocityBound m N (p₁ t) (π₁ t) C D
      (jetNorm N p₁ π₁ (EarlyRestart.D m u) t) (vvalues V t x))
    (hf : VelocityBound m N (p₁ t) (π₁ t) A D
      (jetNorm N p₁ π₁ (EarlyRestart.D m u) t) (vvalues F t x)) (r : ℝ) :
    ((N*π₁ t)^β.val.2.val)⁻¹ * |term (p₁ t) r u w V F t x β| ≤
      forcing m H A B + (linearCoeff m N H r C D B +
        quadraticCoeff m N (π₁ t) D * jetNorm N p₁ π₁ (EarlyRestart.D m u) t) *
        jetNorm N p₁ π₁ (EarlyRestart.D m u) t :=
  residual_bound s β.property hA hB hC hD
    (EarlyBootstrap.jetNorm_nonneg _ s.npos s.ppos s.peak_pos)
    (values_bound hu t s x) hv (gradient_bound hu t x (values_bound hu t s x)) hf
    (background_bound hw t x) r

end Application
end Gsqg.EarlyCommutator

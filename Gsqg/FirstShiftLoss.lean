module

public import Gsqg.FirstSourceControl
public import Gsqg.FirstNonlinearT
public import Gsqg.LateContraction
public import Gsqg.SourceMajorant

@[expose] public section

/-!
# Unit shifts on the first lattice in Proposition 5.13

At spacing 1/N the two translations of the energy component shift the
index by N. Every index, including the integer wave atoms, is counted
exactly once. The loss is applied at the output frequency before the
sum is taken. Only the input norm contains the discount.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal Gsqg.GraphFront

namespace Gsqg.FirstShiftLoss
open Weighted (Front both)
open VerticalJet (Jet coord)
open FirstLinear (freq)
open FirstMass (Family p nm onGrid)
open FirstLinearSplit (fv_nonneg fi_nonneg fi energy_bound value_bound)
open FirstAnalytic (fv)
open StripLinearNorm (loss discount)
open SourceMajorant (Profile moment Scaled)
open Mixed (first firstGrid)
set_option maxRecDepth 5000
set_option maxHeartbeats 600000

variable {N : ℕ} {F : Front} {L l : ℝ} {x : Family F}

def E (L l : ℝ) (N : ℕ) (x : Family F) (j : ℤ) :=
  fv l (L^40) (p N j) (L^78)⁻¹ (x j)

def D (L l : ℝ) (N : ℕ) (x : Family F) (j : ℤ) (i : Fin 2) :=
  fi l (L^40) (p N j) (L^78)⁻¹ (L^40)⁻¹ i (x j)

def V (L l : ℝ) (hN : 0 < N) (x : Family F) :=
  onGrid N hN (fun j => ENNReal.ofReal (E L l N x j))

def J (L l : ℝ) (hN : 0 < N) (x : Family F) :=
  onGrid N hN (fun j => ENNReal.ofReal (D L l N x j 0 + D L l N x j 1))

def slot (L : ℝ) (i : Fin 2) :=
  ENNReal.ofReal (((L^40)⁻¹ ^ (3+2*i.val))⁻¹)

def weight (k : ℝ) := ENNReal.ofReal (1+|k|)
def rate (L k : ℝ) := ENNReal.ofReal (loss L (L^40)⁻¹ |k|)

theorem grid (hN : 0 < N) (a : ℤ → ℝ≥0∞) (j : ℤ) :
    onGrid N hN a (freq N j) = a j := by
  change onGrid N hN a (firstGrid N hN j) = _
  have hj := mem_range_self (f := firstGrid N hN) j
  rw [onGrid,dite_eq_left hj,(firstGrid N hN).injective hj.choose_spec]

theorem measurable_grid (hN : 0 < N) (a : ℤ → ℝ≥0∞) :
    Measurable (onGrid N hN a) := by
  apply (measurable_const (a := (0:ℝ≥0∞))).measurable_of_countable_ne
  apply (countable_range (firstGrid N hN)).mono
  intro k hk
  by_contra h
  exact hk (by simp [onGrid,h])

theorem horizontal (k : ℝ) : weight k = 1+‖k‖ₑ := by
  rw [weight,ENNReal.ofReal_add zero_le_one (abs_nonneg _),ENNReal.ofReal_one,
    ← Real.norm_eq_abs,ofReal_norm]

theorem lattice (hN : 0 < N) (f : Profile) :
    moment (first N hN) f = ∑' j, weight (freq N j)*f (freq N j) := by
  simp only [moment,first,Mixed.atoms,lintegral_sum_measure,lintegral_dirac,
    Mixed.firstGrid_apply,horizontal,freq]

section Input
variable (hL : 1 ≤ L) (hx : ∀ j, ContinuousOn (x j) (Icc (-(L^40)) 0))
include hL hx

theorem positive (l : ℝ) (N : ℕ) (j : ℤ) :
    0 ≤ E L l N x j ∧ ∀ i, 0 ≤ D L l N x j i := by
  have hp := zero_lt_one.trans_le hL
  exact ⟨fv_nonneg (by positivity) (hx j) (by positivity) l _,
    fun i => fi_nonneg (by positivity) (hx j) (by positivity) (by positivity) l _ i⟩

theorem price (l : ℝ) (N : ℕ) (j : ℤ) :
    let W := weight (freq N j)
    let ω := ENNReal.ofReal (discount L (L^40)⁻¹ (p N j))
    let A := ENNReal.ofReal (E L l N x j)
    let B := ENNReal.ofReal (D L l N x j 0 + D L l N x j 1)
    ENNReal.ofReal (FirstMass.size L l (p N j) (x j)) = W*(ω*A+B) := by
  intro W ω A B
  obtain ⟨he,hd⟩ := positive hL hx l N j
  have hw := (StripLinearNorm.discount_bounds hL (p N j)).1
  change ENNReal.ofReal ((1+p N j) *
    (discount L (L^40)⁻¹ (p N j) * E L l N x j + D L l N x j 0 + D L l N x j 1)) = _
  rw [add_assoc (_ * _),ENNReal.ofReal_mul (by unfold p; positivity),
    ENNReal.ofReal_add (mul_nonneg hw.le he) (add_nonneg (hd 0) (hd 1)),
    ENNReal.ofReal_mul hw.le]
  rfl

theorem graph_moment (l : ℝ) (hN : 0 < N) :
    moment (first N hN) (J L l hN x) ≤ nm L l N x := by
  rw [lattice,nm]
  refine tsum_le_tsum fun j => ?_
  rw [J,grid,price hL hx]
  exact mul_le_mul_right le_add_self _

theorem energy_moment (l : ℝ) (hN : 0 < N) :
    moment (first N hN) (V L l hN x) ≤ ENNReal.ofReal (L^5) * nm L l N x := by
  have hp := zero_lt_one.trans_le hL
  rw [lattice,nm,← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun j => ?_
  have hω : (L^5)⁻¹ ≤ discount L (L^40)⁻¹ (p N j) := by
    unfold discount
    split
    · exact le_rfl
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hL)
  rw [V,grid,price hL hx,mul_left_comm (ENNReal.ofReal (L^5))]
  refine mul_le_mul_right (le_trans ?_ (mul_le_mul_right le_self_add _)) _
  rw [← mul_assoc]
  refine le_mul_of_one_le_left bot_le ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  rw [mul_comm (L^5)]
  exact ENNReal.one_le_ofReal.mpr ((inv_le_iff_one_le_mul₀ (by positivity)).mp hω)
end Input

section Shifts
variable (hL : 2 ≤ L) (hx : ∀ j, ContinuousOn (x j) (Icc (-(L^40)) 0))

theorem translate (hN : 0 < N) (j i : ℤ) :
    freq N j - (i:ℝ) = freq N (j - i*N) := by
  unfold freq
  push_cast
  rw [sub_div,mul_div_cancel_right₀ _ (by positivity)]

include hL hx in
theorem shift (l : ℝ) (hN : 0 < N) (i : ℤ) (hi : |(i:ℝ)| = 1) :
    (∑' j : ℤ, weight (freq N j)*rate L (freq N j)*V L l hN x (freq N j - i)) ≤
      ENNReal.ofReal (2*L⁻¹) * nm L l N x := by
  have hl : 1 ≤ L := by linarith
  conv_rhs => rw [nm,← (Equiv.subRight (i*N)).tsum_eq,← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun j => ?_
  have h := LateContraction.gain hL (freq N j) i hi
  dsimp only at h
  rw [translate hN] at h
  have ha := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity : 0 ≤ 2*L⁻¹),
    ENNReal.ofReal_mul (by positivity : 0 ≤ 1+|freq N (j-i*N)|)] at ha
  rw [translate hN,V,grid]
  change _ ≤ ENNReal.ofReal (2*L⁻¹) *
    ENNReal.ofReal (FirstMass.size L l (p N (j - i*N)) (x (j - i*N)))
  rw [price hl hx]
  refine (mul_le_mul_left ha _).trans ?_
  rw [mul_assoc,mul_assoc]
  refine mul_le_mul_right ?_ _
  refine mul_le_mul_right ?_ _
  exact le_self_add

include hL hx in
theorem pair (l : ℝ) (hN : 0 < N) :
    (∑' j : ℤ, weight (freq N j)*rate L (freq N j)*
      (V L l hN x (freq N j - 1) + V L l hN x (freq N j + 1))) ≤
      4 * ENNReal.ofReal L⁻¹ * nm L l N x := by
  have a := shift hL hx l hN 1 (by simp)
  have b := shift hL hx l hN (-1) (by simp)
  simp only [Int.cast_one,Int.cast_neg,sub_neg_eq_add] at a b
  simp only [mul_add,tsum_add]
  refine (add_le_add a b).trans_eq ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]
  ring

end Shifts

open FirstSourceControl (Times R energy graph budget scalar)
open FirstAnalyticMajorant (size peak)
open FirstNonlinearT (amplitude cost)
open SourceCoupling (value energyCost)
open GraphLinear (tau)
open GraphFront (phi)
open GraphBounds (weightedNorm)
open Wiener (analytic)
variable {hN : 0 < N} {P : GraphLinear.Data (both F)}
  {M T : Profile} {G : Times L → ℝ → Jet (both F) 1}
  {m : ℝ≥0∞}

section Data
variable (hL : 1 ≤ L) (hx : ∀ j, ContinuousOn (x j) (Times L))
  (Y : FirstNonlinearT.Family P hN L (R L l) M T G)
  (he : ∀ t (j : ℤ), (Y t).z.val (freq N j) = x j t)

include hL in
theorem slot_mono : slot L 0 ≤ slot L 1 := by
  simp only [slot,Fin.val_zero,Fin.val_one,inv_pow,inv_inv]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ (one_le_pow₀ hL) (by norm_num))

include hL hx he in
theorem scaled_energy (hp : P.p = Weighted.p F) (t : Times L) :
    Scaled (first N hN) (R L l t) (tau P (Y t).z.val)
      (amplitude L) (V L l hN x) := by
  refine ⟨GraphLinear.measurable_tau P _ (Y t).z.property.1,measurable_grid _ _,
    Mixed.ae_atoms_iff.mpr fun j => ?_⟩
  change analytic (R L l t) (freq N j) * tau P (Y t).z.val (freq N j) ≤
    amplitude L * V L l hN x (freq N j)
  have hl := zero_lt_one.trans_le hL
  rw [FirstNonlinearT.tau_eq hp,he,V,grid,amplitude,inv_pow,analytic,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (energy_bound (hx j) (by positivity) l (p N j) t.property)

include hL hx he in
theorem scaled_graph (t : Times L) (i : Fin 2) :
    Scaled (first N hN) (R L l t) (value (Y t).z.val i.val)
      (amplitude L*slot L i) (J L l hN x) := by
  have hm : Measurable (value (Y t).z.val i.val) :=
    ((VerticalJet.component (both F) 1 i.val).continuous.comp_stronglyMeasurable
      (Y t).z.property.1).measurable.eNorm
  refine ⟨hm,measurable_grid _ _,Mixed.ae_atoms_iff.mpr fun j => ?_⟩
  change analytic (R L l t) (freq N j)*value (Y t).z.val i.val (freq N j) ≤
    amplitude L*slot L i*J L l hN x (freq N j)
  have hl := zero_lt_one.trans_le hL
  have hsum : D L l N x j i ≤ D L l N x j 0 + D L l N x j 1 := by
    have hd := (positive hL hx l N j).2
    fin_cases i
    · exact le_add_of_nonneg_right (hd 1)
    exact le_add_of_nonneg_left (hd 0)
  rw [value,VerticalJet.component_val,he,J,grid,amplitude,inv_pow,slot,analytic,
    ← ofReal_norm,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal ((value_bound (hx j) (by positivity)
    (by positivity) l (p N j) i t.property).trans
    (mul_le_mul_of_nonneg_left hsum (by positivity)))

end Data

theorem joint (r k : ℝ) : Wiener.joint 1 r 1 k = weight k * analytic r k := by
  simp only [Wiener.joint,Wiener.horizontal,one_mul,pow_one,weight,
    ENNReal.ofReal_add zero_le_one (abs_nonneg _),ENNReal.ofReal_one]
  exact mul_comm _ _

theorem point {v b e f a w c : ℝ≥0∞} (hc : c ≤ 1) (he : e * a ≤ b * v + a * f) :
    w*a*(c*e) ≤ b*(w*c*v) + w*a*f := by
  calc
    _ = (w*c)*(e*a) := by ring
    _ ≤ (w*c)*(b*v + a*f) := mul_le_mul_right he _
    _ = b*(w*c*v) + w*a*f*c := by ring
    _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_right zero_le hc)

theorem energy_bound_from_shifts (hL : 2 ≤ L) (hx : ∀ j, ContinuousOn (x j) (Times L))
    {tail : Times L → Profile} (ht : size N (R L l) tail ≤
      ENNReal.ofReal ((L⁻¹)^226) * nm L l N x)
    (he : ∀ t (j : ℤ), let k := (j:ℝ) / N
       ENNReal.ofReal (weightedNorm (phi F) (G t k)) * analytic (R L l t) k ≤
         cost P m * amplitude L^2 * (V L l hN x (k-1)+V L l hN x (k+1)) +
           analytic (R L l t) k * tail t k) :
    energy L l N G ≤ (4*cost P m+1)*ENNReal.ofReal (L^157)⁻¹*nm L l N x := by
  have hl : 1 ≤ L := by linarith
  have hp := zero_lt_one.trans_le hl
  have hs := mul_le_mul_right (pair hL hx l hN) (cost P m * amplitude L^2)
  refine le_trans ?_ ((add_le_add hs ht).trans ?_)
  · unfold energy size
    rw [← ENNReal.tsum_mul_left,← tsum_add]
    refine tsum_le_tsum fun j => iSup_le fun t => ?_
    rw [joint]
    have hr := ENNReal.ofReal_le_one.mpr
      (FirstSourceControl.loss_bounds hl (L^40)⁻¹ (p N j)).2
    refine (point hr (he t j)).trans (add_le_add le_rfl ?_)
    rw [← joint]
    exact le_iSup (fun s => Wiener.joint 1 (R L l s) 1 (freq N j) * tail s (freq N j)) t
  · have hs : amplitude L ^ 2 * ENNReal.ofReal L⁻¹ = ENNReal.ofReal (L^157)⁻¹ := by
      rw [amplitude,← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_mul (by positivity),← pow_mul,← pow_succ,inv_pow]
    have hw : ENNReal.ofReal ((L⁻¹)^226) ≤ ENNReal.ofReal (L^157)⁻¹ := by
      rw [inv_pow]
      exact ENNReal.ofReal_le_ofReal (inv_anti₀ (by positivity)
        (pow_le_pow_right₀ hl (by norm_num)))
    refine (add_le_add le_rfl (mul_le_mul_left hw _)).trans_eq ?_
    rw [← hs]
    ring

theorem prices (hL : 2 ≤ L) (hl : 0 < l)
    (hp : P.p = Weighted.p F) (hx : ∀ j, ContinuousOn (x j) (Times L))
    (Y : FirstNonlinearT.Family P hN L (R L l) M T G)
    (he : ∀ t (j : ℤ), (Y t).z.val (freq N j) = x j t)
    (hm : moment (first N hN) (M+T) ≤ m)
    (hs : (amplitude L + FirstNonlinearT.second L) * m ≤ 1/32)
    (hc : energyCost P m ≤ ENNReal.ofReal L) :
    energy L l N G ≤ (4*cost P m+1)*ENNReal.ofReal (L^157)⁻¹*nm L l N x ∧
    ∀ i, graph L l N i G ≤ cost P m * amplitude L^2 * slot L i * nm L l N x := by
  have h₁ : 1 ≤ L := by linarith
  have h₀ := zero_lt_one.trans_le h₁
  have hT : 0 < L^40 := by positivity
  have hr (t : Times L) : 0 ≤ R L l t :=
    le_trans (by positivity : 0 ≤ l/16/2) (FirstAnalytic.bounds hl hT t.property).1
  let _ : Nonempty (Times L) := ⟨⟨0,right_mem_Icc.mpr (neg_nonpos.mpr hT.le)⟩⟩
  obtain ⟨tail,ht,he',hg⟩ := FirstNonlinearT.shifts hp hL hr Y (slot_mono h₁)
    (scaled_graph h₁ hx Y he) (scaled_energy h₁ hx Y he hp) hm hs hc
    (graph_moment h₁ hx l hN) (energy_moment h₁ hx l hN)
  exact ⟨energy_bound_from_shifts hL hx ht he',hg⟩

def constant (P : GraphLinear.Data (both F)) (m : ℝ≥0∞) :=
  6 * cost P m + 1

theorem constant_finite (P : GraphLinear.Data (both F)) (hm : m < ⊤) :
    constant P m < ⊤ :=
  ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num)
    (FirstNonlinearT.cost_lt P hm),by norm_num⟩

theorem constant_uniform (P : GraphLinear.Data (both F)) (hl : 0 ≤ l) :
    constant (SourceCoupling.atScale P l hl) m = constant P m := rfl

theorem energy_uniform (P : GraphLinear.Data (both F)) (hl : 0 ≤ l) :
    energyCost (SourceCoupling.atScale P l hl) m = energyCost P m := rfl

private theorem cancel (hL : 0 < L) (i : Fin 2) (a d : ℝ≥0∞) :
    ENNReal.ofReal ((L^40)⁻¹ ^ (3+2*i.val)) * (a * amplitude L^2 * slot L i * d) =
    a * amplitude L^2 * d := by
  have h : ENNReal.ofReal ((L^40)⁻¹ ^ (3+2*i.val)) * slot L i = 1 := by
    rw [slot,← ENNReal.ofReal_mul (by positivity),mul_inv_cancel₀ (by positivity),
      ENNReal.ofReal_one]
  rw [← mul_assoc,mul_left_comm _ (a*_),h,mul_one]

private theorem normalize (hL : 0 < L) :
    ENNReal.ofReal (((L^78)⁻¹ ^ 2)⁻¹) * ENNReal.ofReal (L^157)⁻¹ = ENNReal.ofReal L⁻¹ ∧
    ENNReal.ofReal (((L^78)⁻¹ ^ 2)⁻¹) * amplitude L^2 = 1 := by
  constructor
  · rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  rw [amplitude,inv_pow L 78,← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ (by positivity),ENNReal.ofReal_one]

private theorem combine {a d : ℝ≥0∞} (hL : 1 ≤ L)
    (he : energy L l N G ≤ (4*a+1)*ENNReal.ofReal (L^157)⁻¹*d)
    (hg : ∀ i, graph L l N i G ≤ a * amplitude L^2 * slot L i * d) :
    budget L l N G 0 ≤ (6*a+1)*ENNReal.ofReal L⁻¹*d := by
  have hp := zero_lt_one.trans_le hL
  have hz : scalar L l N 0 = 0 := by simp [scalar,size,peak]
  have h₀ := (mul_le_mul_right (hg 0) _).trans_eq (cancel hp 0 a d)
  have h₁ := (mul_le_mul_right (hg 1) _).trans_eq (cancel hp 1 a d)
  have h₂ : ENNReal.ofReal (L^37)⁻¹ ≤ ENNReal.ofReal L⁻¹ :=
    ENNReal.ofReal_le_ofReal (inv_anti₀ hp (le_self_pow₀ hL (by norm_num)))
  rw [budget,hz,mul_zero,add_zero]
  refine (mul_le_mul_right (add_le_add he (mul_le_mul' h₂ (add_le_add h₀ h₁))) _).trans_eq ?_
  obtain ⟨h₃,h₄⟩ := normalize hp
  let A := ENNReal.ofReal (((L^78)⁻¹ ^ 2)⁻¹)
  calc
    _ = (4*a+1)*(A*ENNReal.ofReal (L^157)⁻¹)*d +
        2*a*(A*amplitude L^2)*ENNReal.ofReal L⁻¹*d := by unfold A; ring
    _ = _ := by dsimp only [A]; rw [h₃,h₄]; ring

/-- The first variation Tζ at the integer wave. All three controls
come from a single continuous direction on the actual lattice, for
instance the difference of two admissible paths. -/
theorem estimate (hL : 2 ≤ L) (hl : 0 < l)
    (hp : P.p = Weighted.p F) (hx : ∀ j, ContinuousOn (x j) (Times L))
    (Y : FirstNonlinearT.Family P hN L (R L l) M T G)
    (he : ∀ t (j : ℤ), (Y t).z.val (freq N j) = x j t)
    (hm : moment (first N hN) (M+T) ≤ m)
    (hs : (amplitude L + FirstNonlinearT.second L) * m ≤ 1/32)
    (hc : energyCost P m ≤ ENNReal.ofReal L) :
    budget L l N G 0 ≤ constant P m * ENNReal.ofReal L⁻¹ * nm L l N x := by
  obtain ⟨ha,hb⟩ := prices hL hl hp hx Y he hm hs hc
  exact combine (by linarith) ha hb

open Filter

/-- Uniform in the grid spacing, cutoff scale and terminal frequency,
once the wave moment has a fixed finite cap. -/
theorem large (P : GraphLinear.Data (both F)) (hm : m < ⊤) :
    ∀ᶠ L : ℝ in atTop, 2 ≤ L ∧
      (amplitude L + FirstNonlinearT.second L)*m ≤ 1/32 ∧
      energyCost P m ≤ ENNReal.ofReal L := by
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (64*m.toReal),
    eventually_ge_atTop (energyCost P m).toReal] with L hl hM hc
  have hL : 1 ≤ L := by linarith
  have hp := zero_lt_one.trans_le hL
  have h₁ : (L⁻¹)^78 ≤ L⁻¹ := by
    rw [inv_pow]
    exact inv_anti₀ hp (le_self_pow₀ hL (by norm_num))
  have h₂ : L^2*((L⁻¹)^78)^2 ≤ L⁻¹ := by
    rw [inv_pow L 78,inv_pow,← pow_mul]
    rw [show L^2*((L^(78*2))⁻¹) = (L^154)⁻¹ by field_simp]
    exact inv_anti₀ hp (le_self_pow₀ hL (by norm_num))
  refine ⟨hl,?_,?_⟩
  · have hr : ((L⁻¹)^78 + L^2*((L⁻¹)^78)^2)*m.toReal ≤ 1/32 := by
      refine (mul_le_mul_of_nonneg_right (add_le_add h₁ h₂) ENNReal.toReal_nonneg).trans ?_
      field_simp
      linarith
    have h := ENNReal.ofReal_le_ofReal hr
    rw [ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_one,ENNReal.ofReal_ofNat,
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_toReal hm.ne] at h
    exact h
  · exact (ENNReal.ofReal_toReal (SourceCoupling.energyCost_lt P hm).ne).symm.trans_le
      (ENNReal.ofReal_le_ofReal hc)

theorem eventual (P : GraphLinear.Data (both F)) (hp : P.p = Weighted.p F)
    (hm : m < ⊤) :
    ∀ᶠ L : ℝ in atTop, ∀ {N : ℕ} {hN : 0 < N} {l : ℝ} (hl : 0 < l)
      {M T : Profile} {G : Times L → ℝ → Jet (both F) 1} {x : Family F},
      (∀ j, ContinuousOn (x j) (Times L)) →
      ∀ Y : FirstNonlinearT.Family (SourceCoupling.atScale P l hl.le) hN L (R L l) M T G,
      (∀ t (j : ℤ), (Y t).z.val (freq N j) = x j t) →
      moment (first N hN) (M+T) ≤ m →
      budget L l N G 0 ≤ constant P m * ENNReal.ofReal L⁻¹ * nm L l N x := by
  filter_upwards [large P hm] with L hs
  intro N hN l hl M T G x hx Y he hmass
  exact estimate hs.1 hl (P := SourceCoupling.atScale P l hl.le) hp hx Y he hmass hs.2.1 hs.2.2

end Gsqg.FirstShiftLoss

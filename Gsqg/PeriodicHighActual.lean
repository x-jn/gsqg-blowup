module

public import Gsqg.PeriodicReal
public import Gsqg.PeriodicHigh
public import Gsqg.PeriodicLowMode
public import Gsqg.PeriodicBandLimit
public import Gsqg.PeriodicResonance

@[expose] public section

/-!
# Return map on the complementary modes of a thin front

Each component of the complementary plane annihilates an actual low
mode in the dual coordinates. Its projection on the limiting normalized
profile is therefore small, even after interchanging the two components.
We compare to rotation at twice the **actual** fundamental frequency.
-/

noncomputable section
namespace Gsqg.PeriodicHighActual
open scoped InnerProductSpace ComplexConjugate
open Weighted (Front H profile unit)
open WeightedBlock (D K Data)
open PeriodicReal (real R E A P U p q)
open PeriodicResonance (Tuning V d b a)
open PeriodicBandLimit (proj limit)
open PeriodicHigh (defect gain)
open scoped Real
open Set

set_option maxHeartbeats 600000

variable {F : Front} {W : Data} {x y : real F}
    {α κ c r s v d₀ b₀ a₀ M L ρ : ℝ}

private theorem projection (u : real F) :
    ‖proj F u‖ = |⟪profile F,(u : H F)⟫_ℝ| := by
  have he := PeriodicLowMode.star_coeff F (u : H F)
  rw [(PeriodicReal.mem_real F).mp u.property] at he
  have hi := congrArg Complex.im he
  rw [Complex.conj_im] at hi
  have hc : ⟪profile F,(u : H F)⟫_ℂ = ↑⟪profile F,(u : H F)⟫_ℝ := by
    apply Complex.ext
    · have h := norm_add_sq (𝕜 := ℂ) (profile F) (u : H F)
      change ‖profile F + (u:H F)‖^2 = ‖profile F‖^2 +
        2*(⟪profile F,(u:H F)⟫_ℂ).re + ‖(u:H F)‖^2 at h
      rw [Complex.ofReal_re]
      linarith [norm_add_sq_real (profile F) (u : H F)]
    · rw [Complex.ofReal_im]
      linarith
  rw [PeriodicBandLimit.proj_apply,hc,norm_smul,unit,mul_one,
    Complex.norm_real,Real.norm_eq_abs]

private theorem almost_orthogonal (ha : 0 < a₀)
    (hy : ‖(y : H F) - a₀ • profile F‖ ≤ c) (u : real F)
    (hu : ⟪(y : H F),(u : H F)⟫_ℝ = 0) :
    ‖proj F u‖ ≤ (c/a₀)*‖u‖ := by
  have h := (abs_real_inner_le_norm ((y:H F)-a₀ • profile F) (u:H F)).trans
    (mul_le_mul_of_nonneg_right hy (norm_nonneg _))
  rw [inner_sub_left,hu,zero_sub,real_inner_smul_left, abs_neg,abs_mul,abs_of_pos ha] at h
  rw [projection,div_mul_eq_mul_div,le_div_iff₀ ha,mul_comm]
  exact h

def radius (a₀ : ℝ) := 2+a₀
def projCost (a₀ : ℝ) := 1+(a₀/2)⁻¹*radius a₀*radius a₀

theorem radius_pos (ha : 0 < a₀) : 0 < radius a₀ := by unfold radius; positivity

theorem projCost_pos (ha : 0 < a₀) : 0 < projCost a₀ := by
  unfold projCost radius
  positivity

theorem pair_control (ha : 0 < a₀) (h1 : c ≤ 1) (hs : radius a₀*c ≤ a₀/2)
    (hx : ‖(x : H F) - profile F‖ ≤ c) (hy : ‖(y : H F) - a₀ • profile F‖ ≤ c) :
    ‖(x:H F)‖ ≤ radius a₀ ∧ ‖(y:H F)‖ ≤ radius a₀ ∧
      a₀/2 ≤ ⟪(y:H F),(x:H F)⟫_ℝ := by
  have h2 : ‖(x:H F)‖ ≤ 2 := by
    have h := norm_le_norm_sub_add (x:H F) (profile F)
    rw [unit] at h
    linarith
  refine ⟨h2.trans (by unfold radius; linarith),?_,?_⟩
  · have h := norm_le_norm_sub_add (y:H F) (a₀ • profile F)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha,unit,mul_one] at h
    unfold radius
    linarith
  · have h₁ := (abs_real_inner_le_norm ((y:H F)-a₀ • profile F) (x:H F)).trans
      (mul_le_mul hy h2 (norm_nonneg _) ((norm_nonneg _).trans hy))
    have h₂ := abs_real_inner_le_norm (profile F) ((x:H F)-profile F)
    rw [inner_sub_left, real_inner_smul_left] at h₁
    rw [inner_sub_right, real_inner_self_eq_norm_sq,unit,one_mul,one_pow] at h₂
    unfold radius at hs
    linarith [(abs_le.mp h₁).1, mul_le_mul_of_nonneg_left (abs_le.mp (h₂.trans hx)).1 ha.le]

private theorem rank_bound {u v w : H F}
    (ha : 0 < a₀) (hu : ‖u‖ ≤ radius a₀) (hv : ‖v‖ ≤ radius a₀)
    (hd : a₀/2 ≤ r) (hw : ‖w‖ ≤ M) :
    ‖(r⁻¹*⟪v,w⟫_ℝ) • u‖ ≤ ((a₀/2)⁻¹*radius a₀*radius a₀)*M := by
  have hM := (norm_nonneg _).trans hw
  have hr := (half_pos ha).trans_le hd
  have hvw := (abs_real_inner_le_norm v w).trans (mul_le_mul hv hw (norm_nonneg _)
    (radius_pos ha).le)
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr hr)]
  have hR := radius_pos ha
  refine (mul_le_mul (mul_le_mul (inv_anti₀ (half_pos ha) hd) hvw (abs_nonneg _) (by positivity))
    hu (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem complement_control (ha : 0 < a₀)
    (hx : ‖(x:H F)‖ ≤ radius a₀) (hy : ‖(y:H F)‖ ≤ radius a₀)
    (hd : a₀/2 ≤ ⟪(y:H F),(x:H F)⟫_ℝ) (u : E F) :
    ‖(1-P F x y) u‖ ≤ projCost a₀*‖u‖ ∧
      ⟪(y:H F),(((1-P F x y) u).1:H F)⟫_ℝ = 0 ∧
      ⟪(x:H F),(((1-P F x y) u).2:H F)⟫_ℝ = 0 := by
  have he := (half_pos ha).trans_le hd
  have hp : ‖P F x y u‖ ≤ ((a₀/2)⁻¹*radius a₀*radius a₀)*‖u‖ := by
    change max ‖((P F x y u).1:H F)‖ ‖((P F x y u).2:H F)‖ ≤ _
    rw [PeriodicReal.P_fst,PeriodicReal.P_snd,PeriodicReal.p_apply,PeriodicReal.q_apply]
    exact max_le (rank_bound ha hx hy hd (norm_fst_le u)) (rank_bound ha hy hx hd (norm_snd_le u))
  refine ⟨?_,?_,?_⟩
  · have hn := (norm_sub_le u (P F x y u)).trans (add_le_add le_rfl hp)
    rw [projCost,add_mul,one_mul]
    exact hn
  · change ⟪(y:H F),(u.1:H F)-((P F x y u).1:H F)⟫_ℝ = 0
    rw [PeriodicReal.P_fst,PeriodicReal.p_apply,inner_sub_right, real_inner_smul_right]
    rw [mul_right_comm,inv_mul_cancel₀ he.ne',one_mul,sub_self]
  · change ⟪(x:H F),(u.2:H F)-((P F x y u).2:H F)⟫_ℝ = 0
    rw [PeriodicReal.P_snd,PeriodicReal.q_apply,inner_sub_right, real_inner_smul_right,
      real_inner_comm (y:H F) (x:H F)]
    rw [mul_right_comm,inv_mul_cancel₀ he.ne',one_mul,sub_self]

def bound (v d₀ b₀ : ℝ) := 1+|v|+|d₀|+|b₀|

theorem bound_pos (v d₀ b₀ : ℝ) : 0 < bound v d₀ b₀ := by
  unfold bound
  positivity

private theorem operator {T : H F →L[ℂ] H F} (hT : ‖T-limit F v r‖ ≤ c) (hc : c ≤ 1) :
    ‖T‖ ≤ 1+|v|+|r| := by
  have hi := norm_le_norm_sub_add T (limit F v r)
  linarith [PeriodicBandLimit.limit_norm F v r]

theorem generator (hD : ‖D F W-limit F v d₀‖ ≤ c)
    (hK : ‖K F W-limit F v b₀‖ ≤ c) (hc : c ≤ 1) :
    ‖A F W‖ ≤ |W.κ| * bound v d₀ b₀ := by
  have hB := bound_pos v d₀ b₀
  have hd : ‖D F W‖ ≤ bound v d₀ b₀ := by
    unfold bound
    linarith [operator hD hc,abs_nonneg b₀]
  have hk : ‖K F W‖ ≤ bound v d₀ b₀ := by
    unfold bound
    linarith [operator hK hc,abs_nonneg d₀]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  change max ‖((A F W u).1:H F)‖ ‖((A F W u).2:H F)‖ ≤ _
  rw [PeriodicReal.A_fst,PeriodicReal.A_snd,norm_smul,norm_smul,norm_neg,Real.norm_eq_abs,
    mul_assoc]
  exact max_le (mul_le_mul_of_nonneg_left (((K F W).le_opNorm _).trans
    (mul_le_mul hk (norm_snd_le u) (norm_nonneg _) hB.le)) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (((D F W).le_opNorm _).trans
      (mul_le_mul hd (norm_fst_le u) (norm_nonneg _) hB.le)) (abs_nonneg _))

def drift (a₀ v d₀ b₀ : ℝ) := 3 + (|d₀-v| + |b₀-v|)*(1+a₀⁻¹)

theorem drift_pos (ha : 0 < a₀) (v d₀ b₀ : ℝ) :
    0 < drift a₀ v d₀ b₀ := by unfold drift; positivity

private theorem drift_bound {T : H F →L[ℂ] H F}
    (hT : ‖T-limit F v r‖ ≤ c) (hr : |r-v| ≤ |d₀-v|+|b₀-v|)
    (hρ : |ρ-v/2| ≤ c) (_ha : 0 < a₀) {u : real F}
    (hu : ‖proj F u‖ ≤ ((1+a₀⁻¹)*c)*M) (hn : ‖u‖ ≤ M) :
    ‖T u - (2*ρ) • (u:H F)‖ ≤ drift a₀ v d₀ b₀ * c * M := by
  have hc := (abs_nonneg _).trans hρ
  have hT' : ‖T u - limit F v r u‖ ≤ c*M :=
    ((T-limit F v r).le_opNorm (u:H F)).trans (mul_le_mul hT hn (norm_nonneg _) hc)
  have hs : |v-2*ρ| ≤ 2*c := by
    obtain ⟨hl,hh⟩ := abs_le.mp hρ
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hL : ‖limit F v r u - (2*ρ) • (u:H F)‖ ≤
      2*c*M + (|d₀-v|+|b₀-v|)*(((1+a₀⁻¹)*c)*M) := by
    rw [PeriodicBandLimit.limit_apply,add_sub_right_comm,← sub_smul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact add_le_add (mul_le_mul hs hn (norm_nonneg _) (by positivity))
      (mul_le_mul hr hu (norm_nonneg _) (by positivity))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (limit F v r u) _).trans
    ((add_le_add hT' hL).trans_eq ?_)
  unfold drift
  ring

def turn (u : E F) : E F := (-u.2,u.1)

private theorem drift_pair
    (hD : ‖D F W-limit F v d₀‖ ≤ c) (hK : ‖K F W-limit F v b₀‖ ≤ c)
    (hρ : |ρ-v/2| ≤ c) (ha : 0 < a₀) (u : E F)
    (h₁ : ‖proj F u.1‖ ≤ ((1+a₀⁻¹)*c)*M)
    (h₂ : ‖proj F u.2‖ ≤ ((1+a₀⁻¹)*c)*M) (hn : ‖u‖ ≤ M) :
    ‖A F W u - (W.κ*(2*ρ)) • turn u‖ ≤ |W.κ| * (drift a₀ v d₀ b₀ * c * M) := by
  have hd := drift_bound (d₀ := d₀) (b₀ := b₀) hD (le_add_of_nonneg_right (abs_nonneg _)) hρ ha h₁
    ((norm_fst_le u).trans hn)
  have hk := drift_bound (d₀ := d₀) (b₀ := b₀) hK (le_add_of_nonneg_left (abs_nonneg _)) hρ ha h₂
    ((norm_snd_le u).trans hn)
  change max ‖((A F W u).1:H F) - (W.κ*(2*ρ)) • (-u.2:H F)‖
    ‖((A F W u).2:H F) - (W.κ*(2*ρ)) • (u.1:H F)‖ ≤ _
  rw [PeriodicReal.A_fst,PeriodicReal.A_snd, mul_smul W.κ,mul_smul W.κ,← smul_sub,
    ← smul_sub,norm_smul,norm_smul, Real.norm_eq_abs, smul_neg,neg_sub_neg,norm_sub_rev]
  exact max_le (mul_le_mul_of_nonneg_left hk (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hd (abs_nonneg _))

def cost (κ a₀ v d₀ b₀ : ℝ) := 2 * |κ| * drift a₀ v d₀ b₀*projCost a₀

theorem cost_nonneg (ha : 0 < a₀) (κ v d₀ b₀ : ℝ) : 0 ≤ cost κ a₀ v d₀ b₀ := by
  have := drift_pos ha v d₀ b₀
  have := projCost_pos ha
  unfold cost
  positivity

theorem deviation
    (hD : ‖D F W-limit F v d₀‖ ≤ c) (hK : ‖K F W-limit F v b₀‖ ≤ c)
    (hρ : |ρ-v/2| ≤ c) (ha : 0 < a₀) (h1 : c ≤ 1) (hs : radius a₀*c ≤ a₀/2)
    (hx : ‖(x : H F) - profile F‖ ≤ c) (hy : ‖(y : H F) - a₀ • profile F‖ ≤ c)
    (z : E F) :
    defect (A F W) (W.κ*(2*ρ)) ((1-P F x y) z) (turn ((1-P F x y) z)) ≤
      cost W.κ a₀ v d₀ b₀ * c * ‖z‖ := by
  have hc := (abs_nonneg _).trans hρ
  obtain ⟨hx',hy',hd⟩ := pair_control ha h1 hs hx hy
  obtain ⟨hn,hp,hq⟩ := complement_control ha hx' hy' hd z
  let u := (1-P F x y) z
  let M := projCost a₀*‖z‖
  have h₁ : ‖proj F u.1‖ ≤ ((1+a₀⁻¹)*c)*M := by
    refine (almost_orthogonal ha hy u.1 hp).trans ?_
    rw [div_eq_mul_inv,mul_comm c]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hc)
      ((norm_fst_le u).trans hn) (norm_nonneg _) (by positivity)
  have h₂ : ‖proj F u.2‖ ≤ ((1+a₀⁻¹)*c)*M := by
    have hx₁ : ‖(x:H F)-(1:ℝ) • profile F‖ ≤ c := by simpa using hx
    refine (almost_orthogonal zero_lt_one hx₁ u.2 hq).trans ?_
    rw [div_one, add_mul, one_mul]
    exact mul_le_mul (le_add_of_nonneg_right (by positivity)) ((norm_snd_le u).trans hn)
      (norm_nonneg _) (by positivity)
  have hs₁ : ‖proj F (turn u).1‖ ≤ ((1+a₀⁻¹)*c)*M := by
    change ‖proj F (-(u.2:H F))‖ ≤ _
    rwa [map_neg,norm_neg]
  have hm : ‖turn u‖ ≤ M := by
    rw [turn, Prod.norm_def,norm_neg,max_comm]
    exact hn
  have ht := drift_pair hD hK hρ ha (turn u) hs₁ h₁ hm
  rw [show turn (turn u) = -u from rfl,smul_neg,sub_neg_eq_add] at ht
  refine (add_le_add (drift_pair hD hK hρ ha u h₁ h₂ hn) ht).trans_eq ?_
  unfold cost M
  ring

def horizon (κ v : ℝ) := π/(κ*(v/4))

def coeff (κ v d₀ b₀ a₀ : ℝ) :=
  gain (|κ| * bound v d₀ b₀) (horizon κ v) * cost κ a₀ v d₀ b₀

theorem tolerance (ha : 0 < a₀) (hv : 0 < v) (κ d₀ b₀ : ℝ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ radius a₀*c ≤ a₀/2 ∧ c ≤ v/4 ∧
      coeff κ v d₀ b₀ a₀*c < 1 := by
  let W := |coeff κ v d₀ b₀ a₀|+1
  have hw : 0 < W := by unfold W; positivity
  have hr := radius_pos ha
  let c := min (min 1 (a₀/2 / radius a₀)) (min (v/4) W⁻¹)
  have hc : 0 < c := by unfold c; positivity
  have h₁ := (min_le_left _ _ : c ≤ min 1 (a₀/2 / radius a₀))
  have h₂ := (min_le_right _ _ : c ≤ min (v/4) W⁻¹)
  refine ⟨c,hc,h₁.trans (min_le_left _ _),?_,h₂.trans (min_le_left _ _),?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ hr).mp (h₁.trans (min_le_right _ _))
  · have hW : coeff κ v d₀ b₀ a₀ < W :=
      lt_of_le_of_lt (le_abs_self _) (lt_add_one _)
    exact (mul_lt_mul_of_pos_right hW hc).trans_le
      ((mul_le_mul_of_nonneg_left (h₂.trans (min_le_right _ _)) hw.le).trans_eq
        (mul_inv_cancel₀ hw.ne'))

theorem estimate (hk : 0 < W.κ) (hv : 0 < v)
    (hD : ‖D F W-limit F v d₀‖ ≤ c) (hK : ‖K F W-limit F v b₀‖ ≤ c)
    (hρ : |ρ-v/2| ≤ c) (ha : 0 < a₀) (h1 : c ≤ 1) (hs : radius a₀*c ≤ a₀/2)
    (hc : c ≤ v/4) (hx : ‖(x : H F) - profile F‖ ≤ c)
    (hy : ‖(y : H F) - a₀ • profile F‖ ≤ c) :
    ‖(U F W ρ-1)*(1-P F x y)‖ ≤ coeff W.κ v d₀ b₀ a₀*c := by
  have hlo : v/4 ≤ ρ := by linarith [(abs_le.mp hρ).1]
  have hp : 0 < ρ := lt_of_lt_of_le (by positivity) hlo
  have ht : π / (W.κ*ρ) ∈ Icc 0 (horizon W.κ v) :=
    ⟨by positivity, div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
      (mul_le_mul_of_nonneg_left hlo hk.le)⟩
  have he : W.κ*(2*ρ)*(π / (W.κ*ρ)) = 2*π := by field_simp
  have hh : 0 < |W.κ| * bound v d₀ b₀ := mul_pos (abs_pos.mpr hk.ne') (bound_pos ..)
  have h0 := (abs_nonneg _).trans hρ
  rw [coeff,mul_assoc]
  exact PeriodicHigh.high hh (generator hD hK h1) ht he
    (mul_nonneg (cost_nonneg ha W.κ v d₀ b₀) h0)
    (fun z => ⟨_,deviation hD hK hρ ha h1 hs hx hy z⟩)

/-- A single tolerance on the low oscillator works for every thin front.
In particular the low pair may also be chosen to meet smaller tolerances
required by the perturbation argument. -/
theorem uniform (ha : 0 < α) (h1 : α < 1) (ht : Tuning α κ) :
    ∃ c > (0:ℝ), ∃ ε > (0:ℝ), ∀ F : Front, F.ε ≤ ε →
      let W := Dispersion.input ha h1 zero_le_one κ
      ∀ ρ (x y : real F), |ρ-V α/2| ≤ c → ‖(x:H F)-profile F‖ ≤ c →
        ‖(y:H F)-(a α κ:ℂ) • profile F‖ ≤ c →
        0 < ⟪(y:H F),(x:H F)⟫_ℝ ∧ ‖(U F W ρ-1)*(1-P F x y)‖ < 1 := by
  have ha₀ : 0 < a α κ := Real.sqrt_pos.mpr (div_pos ht.hd (ht.hd.trans ht.hb))
  obtain ⟨c,hc,hc₁,hc₂,hc₃,hcost⟩ := tolerance ha₀ ht.hV κ (d α κ) (b α κ)
  obtain ⟨ε,hε,h⟩ := PeriodicBandLimit.approx ha h1 ht.hz hc
  refine ⟨c,hc,ε,hε,?_⟩
  intro F hF W r x y hr hx hy
  have hk : W.κ = κ := ite_eq_left ht.hz
  have hy' : ‖(y:H F)-a α κ • profile F‖ ≤ c := by
    rwa [RCLike.real_smul_eq_coe_smul (K := ℂ),RCLike.ofReal_eq_complex_ofReal]
  obtain ⟨hD,hK,_⟩ := h F hF
  refine ⟨(half_pos ha₀).trans_le (pair_control ha₀ hc₁ hc₂ hx hy').2.2,?_⟩
  refine (estimate (W := W) (hk.symm ▸ ht.hz) ht.hV hD hK hr ha₀ hc₁ hc₂ hc₃ hx hy').trans_lt ?_
  rwa [hk]

end Gsqg.PeriodicHighActual

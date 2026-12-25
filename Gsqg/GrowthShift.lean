module

public import Gsqg.CriticalWindow
public import Gsqg.ModeScale

@[expose] public section

/-!
# Growth under a change of shear

For Lemma 2.7(iv) we compare the two pencils by testing each on the
normalized mode of the other. This argument also treats frequencies that
leave the unstable band. In particular it does not require differentiating
the clipped rate at the crossing.
-/

noncomputable section
open scoped InnerProductSpace Topology
open Filter Set
open Gsqg.Coercivity Gsqg.Dispersion Gsqg.CriticalBand Gsqg.CriticalWindow
open Gsqg.Weighted Gsqg.WeightedBlock Gsqg.FrozenParam

namespace Gsqg.GrowthShift

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {K L D : E →L[ℂ] E} {a b q : ℝ}

/-- Comparison of inverse quadratic forms by completing a square in L.
There is no commutativity assumption on K and L. -/
theorem inverse_compare (hi : IsUnit K) (hj : IsUnit L) (hp : 0 ≤ L)
    (ha : 0 < a) (he : ∀ z, form L z ≤ a * form K z) (v : E) :
    form (Ring.inverse K) v ≤ a * form (Ring.inverse L) v := by
  let z := Ring.inverse K v
  let w := Ring.inverse L v
  have hz := inv_right hi v
  have hw := inv_right hj v
  have hs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (IsSelfAdjoint.of_nonneg hp)
  have hn : 0 ≤ form L (z - (a:ℂ) • w) :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hp).re_inner_nonneg_right _
  have hz' : form K z = form (Ring.inverse K) v := by
    rw [form, show K z = v from hz, ← inner_conj_symm, Complex.conj_re]
    rfl
  have hzv : (⟪z,v⟫_ℂ).re = form (Ring.inverse K) v := by
    rw [← inner_conj_symm, Complex.conj_re]
    rfl
  have hwv : (⟪w,v⟫_ℂ).re = form (Ring.inverse L) v := by
    rw [← inner_conj_symm, Complex.conj_re]
    rfl
  have hwl : (⟪w,L z⟫_ℂ).re = form (Ring.inverse K) v := by
    rw [← hs.apply_clm, show L w = v from hw]
    rfl
  rw [form, map_sub, map_smul, show L w = v from hw, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_sub_right, inner_smul_right, inner_smul_right, Complex.conj_ofReal,
    Complex.sub_re, Complex.sub_re, Complex.mul_re, Complex.mul_re, Complex.sub_re,
    Complex.mul_re] at hn
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hzv, hwv, hwl] at hn
  have hh := he z
  rw [hz',form] at hh
  apply (mul_le_mul_iff_right₀ ha).mp
  linarith only [hn,hh]

/-- The input at the mode of the other problem is a unit vector in
the inverse-K metric. -/
structure Pencil (K D : E →L[ℂ] E) (q b : ℝ) : Prop where
  pos : 0 ≤ K
  unit : IsUnit K
  lower : ∀ v, b * ‖v‖ ^ 2 ≤ form K v
  nonnegative : 0 ≤ q
  test : ∀ v, 0 ≤ form D v + q * form (Ring.inverse K) v
  mode : 0 < q → ∃ v, form D v = -q ∧ form (Ring.inverse K) v = 1 ∧
    b ≤ ‖v‖ ^ 2 ∧ ‖v‖ ^ 2 ≤ ‖K‖

theorem pencil_of_root {u : E} (h : Root K D u q) (hb : 0 < b)
    (hl : ∀ v, b * ‖v‖ ^ 2 ≤ form K v) : Pencil K D q b := by
  refine ⟨h.pos,h.unit,hl,h.nonneg,?_,?_⟩
  · intro v
    rw [← form_pencil]
    exact h.lower v
  · intro _
    let p := pair K D u q
    obtain ⟨hk,hd,hn,_⟩ := (show IsMode K D u (-q) p from h.mode)
    have ht : form K p.2 = 1 := by
      rw [form, hk, ← inner_conj_symm, hn, map_one, Complex.one_re]
    have hx : form (Ring.inverse K) p.1 = 1 := by
      rw [form, ← hk, inv_left h.unit, hk, hn, Complex.one_re]
    refine ⟨p.1,?_,hx,?_,?_⟩
    · rw [form, hd, inner_smul_right, hn, mul_one, Complex.ofReal_re]
    · have he : 1 ≤ ‖p.1‖ * ‖p.2‖ := by simpa [hn] using norm_inner_le_norm (𝕜 := ℂ) p.1 p.2
      have h₁ := pow_le_pow_left₀ zero_le_one he 2
      rw [one_pow,mul_pow] at h₁
      have h₂ := (hl p.2).trans_eq ht
      linarith only [mul_le_mul_of_nonneg_left h₁ hb.le,
        mul_le_mul_of_nonneg_left h₂ (sq_nonneg ‖p.1‖)]
    · have he := inverse_form h.pos (inv_right h.unit) p.1
      rwa [hx,mul_one] at he

variable {D' : E →L[ℂ] E} {q' b' B : ℝ}

/-- Decrease of q. Only the zero-shear mode is needed, so the estimate
survives the crossing where the second mode disappears. -/
theorem Pencil.decrease (h : Pencil K D q b) (h' : Pencil L D' q' b')
    (hB : 0 ≤ B) (hk : ∀ v, form K v ≤ form L v)
    (hd : ∀ v, form D' v ≤ form D v + B * (5/4 * ‖v‖ ^ 2)) :
    q - q' ≤ B * (5/4 * ‖K‖) := by
  rcases h.nonnegative.eq_or_lt with hq | hq
  · rw [← hq, zero_sub]
    exact (neg_nonpos.mpr h'.nonnegative).trans (by positivity)
  obtain ⟨v,hv,hi,_,hn⟩ := h.mode hq
  have hr := inverse_compare h'.unit h.unit h.pos zero_lt_one
    (fun w => (hk w).trans_eq (one_mul _).symm) v
  rw [hi, one_mul] at hr
  have he := mul_le_mul_of_nonneg_left hr h'.nonnegative
  have hf := mul_le_mul_of_nonneg_left hn hB
  linarith only [h'.test v,hd v,hv,he,hf]

/-- Increase of q. The negative term pays for the stabilizing effect
of the shear near the threshold. -/
theorem Pencil.increase (h : Pencil K D q b) (h' : Pencil L D' q' b')
    (hB : 0 ≤ B) (hb : 0 < b) (hk : ∀ v, form L v ≤ form K v + B * (5/4 * ‖v‖ ^ 2))
    (hd : ∀ v, form D v + B * (3/4 * ‖v‖ ^ 2) ≤ form D' v)
    (hq' : 0 < q') : q' - q ≤ B * (5/4 * (q/b) - 3/4 * b') := by
  obtain ⟨v,hv,hi,hn,_⟩ := h'.mode hq'
  have hc : 0 < 1 + B * (5/4) / b := by positivity
  have hr := inverse_compare h.unit h'.unit h'.pos hc (by
    intro w
    apply (hk w).trans
    rw [add_mul,one_mul]
    apply add_le_add le_rfl
    rw [div_mul_eq_mul_div (B*(5/4)) b,le_div_iff₀ hb]
    linarith only [mul_le_mul_of_nonneg_left (h.lower w) hB]) v
  rw [hi,mul_one] at hr
  have he := mul_le_mul_of_nonneg_left hr h.nonnegative
  have hf := mul_le_mul_of_nonneg_left hn hB
  rw [show B * (5/4 * (q/b) - 3/4 * b') = q * (1 + B * (5/4) / b) - q - B * (3/4 * b')
    by field_simp; ring]
  linarith only [h.test v,hd v,hv,he,hf]

end Abstract

variable {F : Front} {α B x R c C : ℝ}
variable {ha : 0 < α} {h1 : α < 1} {hb : 0 ≤ B} {h : Thin α F}

/-- The rates τ² and σ at the physical frequency, including their
zero extension outside the unstable band. -/
def q (ha : 0 < α) (h1 : α < 1) (h : Thin α F) (hb : 0 ≤ B) (x : ℝ) : ℝ :=
  Band.rate (critical ha h1 h B) (physicalSquare ha h1 hb F) x ^ 2

def growth (ha : 0 < α) (h1 : α < 1) (h : Thin α F) (hb : 0 ≤ B) (x : ℝ) : ℝ :=
  Band.growth (critical ha h1 h B) (physicalSquare ha h1 hb F) x

theorem q_right (hx : critical ha h1 h B ≤ x) :
    q ha h1 h hb x = 0 := by simp [q,Band.rate,hx.not_gt]

theorem growth_nonneg (ha : 0 < α) (h1 : α < 1) (h : Thin α F) (hb : 0 ≤ B) (hx : 0 < x) :
    0 ≤ growth ha h1 h hb x := by
  unfold growth Band.growth Band.rate
  split <;> positivity

theorem growth_sq (ha : 0 < α) (h1 : α < 1) (h : Thin α F) (hb : 0 ≤ B) (x : ℝ) :
    growth ha h1 h hb x ^ 2 = x ^ 2 * q ha h1 h hb x := mul_pow ..

/-- Uniform constants provided by the pointwise front estimates of §2. -/
structure Control {α : ℝ} (ha : 0 < α) (h1 : α < 1) (c C R : ℝ) : Prop where
  small : 0 < c
  large : 0 < C
  radius : 0 < R
  band : ∀ F, ∀ h : Thin α F, critical ha h1 h 0 ≤ R
  estimates : ∀ F, Thin α F → ∀ B, ∀ hb : 0 ≤ B, ∀ x : ℝ,
    let P := input ha h1 hb x
    Bounds F P (d₀ α) c C (error α F.ε) ∧ ‖K F P‖ ≤ C * (1+B)

theorem control (ha : 0 < α) (h1 : α < 1) : ∃ c C R, Control ha h1 c C R := by
  obtain ⟨R,hR,hhi⟩ := high_scale ha h1
  obtain ⟨c,C,k,L,hc,hC,_,_,hu⟩ := ModeScale.uniform_control ha h1
  refine ⟨c,C,R,hc,hC,hR,fun _ h => critical_le ha h1 h le_rfl hR (hhi _ le_rfl),?_⟩
  intro F h B hb x
  have ht := hu F (h.small ha h1) (regime ha h1 hb x) rfl
  exact ⟨ht.bounds,ht.normK⟩

theorem K_shift (ha : 0 < α) (h1 : α < 1) (F : Front) (hb : 0 ≤ B)
    (hx : 0 < x) (v : H F) :
    form (K F (input ha h1 hb x)) v = form (K F (input ha h1 le_rfl x)) v +
      B * form (shear F) v := by
  have he (P : Data) :
      form (K F P) v - form (D F P) v = form (T F P 1) v - form (T F P (-1)) v := by
    change (⟪v,mult F (U F P) v - T F P (-1) v⟫_ℂ).re -
      (⟪v,mult F (U F P) v - T F P 1 v⟫_ℂ).re = _
    rw [inner_sub_right,inner_sub_right,Complex.sub_re,Complex.sub_re,form,form]
    ring
  have hh : form (K F (input ha h1 hb x)) v - form (D F (input ha h1 hb x)) v =
      form (K F (input ha h1 le_rfl x)) v - form (D F (input ha h1 le_rfl x)) v := by
    rw [he,he]
    rfl
  have hd := form_shift ha h1 le_rfl hb F hx v
  rw [sub_zero] at hd
  linarith only [hd,hh]

namespace Control

variable (Hc : Control ha h1 c C R)

include Hc

theorem strength (h : Thin α F) (hb : 0 ≤ B) (hx : 0 < x)
    (hl : x < critical ha h1 h B) :
    let P := input ha h1 hb x
    0 < q ha h1 h hb x ∧
      c * |m F P| * θ P ≤ q ha h1 h hb x ∧ q ha h1 h hb x ≤ 2*C * |m F P| * θ P := by
  intro P
  have hm := (critical_spec ha h1 h hb).left x ⟨hx,hl⟩
  obtain ⟨_,hp,ht,_⟩ := front_root (P := P) (Hc.estimates F h B hb x).1 hm
  have he : q ha h1 h hb x = square F P := Band.rate_sq (show x ∈ Ioo 0 _ from ⟨hx,hl⟩) hp.le
  rw [he]
  have hlo := ht.lower
  have hhi := ht.upper
  rw [Real.sq_sqrt hp.le] at hlo hhi
  exact ⟨hp,hlo,hhi⟩

theorem pencil (h : Thin α F) (hb : 0 ≤ B) (hx : 0 < x) :
    let P := input ha h1 hb x
    Pencil (K F P) (D F P) (q ha h1 h hb x) (c * θ P) := by
  intro P
  have hp := (Hc.estimates F h B hb x).1
  have hc := critical_spec ha h1 h hb
  rcases lt_or_ge x (critical ha h1 h B) with hl | hl
  · obtain ⟨hr,hp',_⟩ := front_root (P := P) hp (hc.left x ⟨hx,hl⟩)
    have he : q ha h1 h hb x = square F P := Band.rate_sq (show x ∈ Ioo 0 _ from ⟨hx,hl⟩) hp'.le
    rw [he]
    exact pencil_of_root hr (mul_pos Hc.small (θ_pos P)) (WeightedBlock.K_lower F P hp)
  · rw [q_right hl]
    refine ⟨K_nonneg F P hp,K_unit F P hp,WeightedBlock.K_lower F P hp,le_rfl,?_,
      fun he => (lt_irrefl _ he).elim⟩
    intro v
    have hm : 0 ≤ m F P := by
      rcases hl.eq_or_lt with rfl | ht
      · exact hc.zero.ge
      · exact (hc.right x ht).le
    rw [zero_mul,add_zero]
    exact (mul_nonneg hm (sq_nonneg _)).trans (inf_form (unit F) (D_sa F P) v)

theorem decrease (h : Thin α F) (hb : 0 ≤ B) (hx : 0 < x) :
    q ha h1 h le_rfl x - q ha h1 h hb x ≤ B * (5/4 * C) := by
  have hK := (Hc.estimates F h 0 le_rfl x).2
  rw [add_zero,mul_one] at hK
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hK (by norm_num : (0:ℝ) ≤ 5/4)) hb)
  apply (Hc.pencil h le_rfl hx).decrease (Hc.pencil h hb hx) hb
  · intro v
    rw [K_shift ha h1 F hb hx]
    exact le_add_of_nonneg_right (mul_nonneg hb
      ((by positivity : 0 ≤ 3/4 * ‖v‖^2).trans (coord_bounds F v).1))
  · intro v
    rw [form_shift ha h1 le_rfl hb F hx,sub_zero]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (coord_bounds F v).2 hb) _

theorem increase (h : Thin α F) (hb : 0 ≤ B) (hx : 0 < x)
    (hp : 0 < q ha h1 h hb x) :
    let P := input ha h1 le_rfl x
    q ha h1 h hb x - q ha h1 h le_rfl x ≤
      B * (5/4 * (q ha h1 h le_rfl x / (c * θ P)) - 3/4 * (c * θ (input ha h1 hb x))) := by
  intro P
  apply (Hc.pencil h le_rfl hx).increase (Hc.pencil h hb hx) hb
    (mul_pos Hc.small (θ_pos P)) _ _ hp
  · intro v
    rw [K_shift ha h1 F hb hx]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (coord_bounds F v).2 hb) _
  · intro v
    rw [form_shift ha h1 le_rfl hb F hx,sub_zero]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (coord_bounds F v).1 hb) _

omit Hc in
theorem within (hp : 0 < q ha h1 h hb x) : x < critical ha h1 h 0 := by
  have hl : x < critical ha h1 h B := lt_of_not_ge fun he => hp.ne' (q_right he)
  exact hl.trans_le ((critical_decreases ha h1 h).antitoneOn (mem_Ici.mpr le_rfl) hb hb)

omit Hc in
theorem m0_upper (hx : 0 < x) (hl : x < critical ha h1 h 0) :
    |m F (input ha h1 le_rfl x)| ≤ upper α * x ^ (α-1) := by
  have ht := ((critical_spec ha h1 h le_rfl).left_difference le_rfl hx hl.le).2
  exact ht.trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (Real.rpow_pos_of_pos (critical_spec ha h1 h le_rfl).pos _).le)
    (upper_pos h1).le)

theorem increase_m (h : Thin α F) (hb : 0 ≤ B) (hx : 0 < x)
    (hp : 0 < q ha h1 h hb x) :
    q ha h1 h hb x - q ha h1 h le_rfl x ≤
      B * ((5/4 * (2*C/c)) * |m F (input ha h1 le_rfl x)| -
        3/4 * (c * θ (input ha h1 hb x))) := by
  let P := input ha h1 le_rfl x
  have hs := (Hc.strength h le_rfl hx (within hp)).2.2
  apply (Hc.increase h hb hx hp).trans
  apply mul_le_mul_of_nonneg_left _ hb
  apply sub_le_sub_right
  rw [mul_assoc (5/4)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hc := Hc.small
  have ht := θ_pos P
  rw [div_le_iff₀ (mul_pos hc ht)]
  exact hs.trans_eq (by field_simp; rfl)

def A (α c C : ℝ) := max (5/4*C / critLow α) ((5/4 * (2*C/c)) * upper α)

theorem Apos : 0 < A α c C :=
  (div_pos (mul_pos (by norm_num : (0:ℝ) < 5/4) Hc.large)
    (critLow_pos ha h1)).trans_le (le_max_left ..)

/-- The bound for τ² is valid even above one or both thresholds. -/
theorem q_difference (h : Thin α F) (hb : 0 ≤ B) (hx : 0 < x) :
    |q ha h1 h hb x - q ha h1 h le_rfl x| ≤ B * (A α c C * x ^ (α-1)) := by
  have h₀ := critical_spec ha h1 h le_rfl
  have hc := Hc.small
  have hC := Hc.large
  have hn := mul_nonneg hb (mul_nonneg Hc.Apos.le (Real.rpow_nonneg hx.le (α-1)))
  rcases lt_or_ge x (critical ha h1 h 0) with hl | hl
  · apply abs_sub_le_iff.mpr
    constructor
    · rcases (sq_nonneg (Band.rate (critical ha h1 h B)
        (physicalSquare ha h1 hb F) x)).eq_or_lt with hz | hp
      · have he : q ha h1 h hb x = 0 := hz.symm
        rw [he,zero_sub]
        exact (neg_nonpos.mpr (sq_nonneg _)).trans hn
      · apply (Hc.increase_m h hb hx hp).trans
        apply mul_le_mul_of_nonneg_left _ hb
        refine (sub_le_self _ (mul_nonneg (by norm_num)
          (mul_pos hc (θ_pos _)).le)).trans ?_
        refine (mul_le_mul_of_nonneg_left (m0_upper hx hl) (by positivity)).trans ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg hx.le _)
    · apply (Hc.decrease h hb hx).trans
      apply mul_le_mul_of_nonneg_left _ hb
      have hw := h₀.powers.1
      rw [add_zero,mul_one] at hw
      have ht := hw.trans (Real.rpow_le_rpow_of_nonpos hx hl.le (sub_nonpos.mpr h1.le))
      have hd := critLow_pos ha h1
      calc
        _ = 5/4*C / critLow α * critLow α := (div_mul_cancel₀ _ hd.ne').symm
        _ ≤ _ := mul_le_mul (le_max_left ..) ht hd.le Hc.Apos.le
  · have hb' := ((critical_decreases ha h1 h).antitoneOn (mem_Ici.mpr le_rfl) hb hb).trans hl
    rw [q_right hl,q_right hb',sub_self,abs_zero]
    exact hn

omit Hc in
theorem power_identity (hx : 0 < x) (α : ℝ) :
    x ^ (1+α) = x ^ 2 * x ^ (α-1) := by
  rw [show 1+α = 2+(α-1) by ring, Real.rpow_add hx, Real.rpow_two]

/-- Formula (fr:sigmaB) with an explicit constant independent of the
profile, shear and frequency. -/
theorem square_difference (h : Thin α F) (hb : 0 ≤ B) (hx : 0 < x) :
    |growth ha h1 h hb x ^ 2 - growth ha h1 h le_rfl x ^ 2| ≤
      A α c C * B * x ^ (1+α) := by
  rw [growth_sq,growth_sq,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _),power_identity hx]
  exact (mul_le_mul_of_nonneg_left (Hc.q_difference h hb hx) (sq_nonneg x)).trans_eq (by ring)

theorem growth_sqrt (h : Thin α F) (hb : 0 ≤ B) (hx : 0 < x) :
    |growth ha h1 h hb x - growth ha h1 h le_rfl x| ≤
      Real.sqrt (A α c C) * Real.sqrt (B * x ^ (1+α)) := by
  rw [← Real.sqrt_mul Hc.Apos.le, ← mul_assoc]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  apply le_trans _ (Hc.square_difference h hb hx)
  have hs (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) : (u-v)^2 ≤ |u^2 - v^2| := by
    rcases le_total u v with h' | h'
    · exact le_trans (b := -(u^2-v^2)) (by nlinarith) (neg_le_abs _)
    · exact le_trans (b := u^2-v^2) (by nlinarith) (le_abs_self _)
  exact hs _ _ (growth_nonneg ha h1 h hb hx) (growth_nonneg ha h1 h le_rfl hx)

theorem theta0 (h : Thin α F) (hx : 0 < x) (hl : x < critical ha h1 h 0) :
    x ^ (1+α) / cap α R ≤ θ (input ha h1 le_rfl x) := by
  have ht := (compare_weight ha (le_refl 0) (show x ∈ Ioo 0 R from
    ⟨hx,hl.trans_le (Hc.band F h)⟩)).1
  simpa only [θ, input, regime, physical, low, ite_eq_left hx, zero_add] using ht

def scaleUpper (α C R : ℝ) := 2*C * upper α * cap α R

/-- σ₀ is at most a constant times the zero-shear transverse scale. -/
theorem sigma_upper (h : Thin α F) (hx : 0 < x) (hl : x < critical ha h1 h 0) :
    growth ha h1 h le_rfl x ≤ Real.sqrt (scaleUpper α C R) * θ (input ha h1 le_rfl x) := by
  let P := input ha h1 le_rfl x
  have ht := θ_pos P
  have hc := Hc.large
  have hu := upper_pos h1
  have hw := cap_pos α R
  have hp : 0 < scaleUpper α C R := by unfold scaleUpper; positivity
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) ht.le)
  rw [mul_pow, Real.sq_sqrt hp.le,growth_sq]
  have hx' := (div_le_iff₀ hw).mp (Hc.theta0 h hx hl)
  rw [power_identity hx] at hx'
  calc
    _ ≤ x^2 * (2*C * |m F P| * θ P) :=
      mul_le_mul_of_nonneg_left (Hc.strength h le_rfl hx hl).2.2 (sq_nonneg x)
    _ ≤ x^2 * (2*C * (upper α * x ^ (α-1)) * θ P) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (m0_upper hx hl) (by positivity)) ht.le) (sq_nonneg _)
    _ = (2*C * upper α * θ P) * (x^2 * x ^ (α-1)) := by ring
    _ ≤ (2*C * upper α * θ P) * (θ P * cap α R) :=
      mul_le_mul_of_nonneg_left hx' (by positivity)
    _ = scaleUpper α C R * θ P ^ 2 := by unfold scaleUpper; ring

def scaleLower (α c R : ℝ) := c * (lower α R * (1-α)) / (cap α R * R)

theorem scaleLower_pos : 0 < scaleLower α c R :=
  div_pos (mul_pos Hc.small (mul_pos (lower_pos h1 R) (sub_pos.mpr h1)))
    (mul_pos (cap_pos α R) Hc.radius)

/-- Matching lower bound for division by the unperturbed growth rate. -/
theorem sigma_lower (h : Thin α F) (hx : 0 < x) (hl : x < critical ha h1 h 0) :
    Real.sqrt (scaleLower α c R) * x ^ (1+α) * Real.sqrt (critical ha h1 h 0 - x) ≤
      growth ha h1 h le_rfl x := by
  let L := critical ha h1 h 0
  let P := input ha h1 le_rfl x
  let d := lower α R * (1-α)
  have hL : 0 < L := hx.trans hl
  have hd : 0 < d := mul_pos (lower_pos h1 R) (sub_pos.mpr h1)
  have ht := θ_pos P
  have hc := Hc.small
  have hw := cap_pos α R
  have hr := Hc.radius
  have hm : d * (x ^ (α-1) * (1-x/L)) ≤ |m F P| := by
    have hh := ((critical_spec ha h1 h le_rfl).bottom (Hc.band F h)).scale x ⟨hx,hl⟩
    rw [show -(1-α) = α-1 by ring] at hh
    exact hh.1
  have hz : d * (x ^ (α-1) * ((L-x)/R)) ≤ |m F P| := by
    rw [show 1-x/L = (L-x)/L by rw [sub_div, div_self hL.ne']] at hm
    exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (sub_nonneg.mpr hl.le) hL (Hc.band F h))
      (Real.rpow_pos_of_pos hx _).le) hd.le) hm
  apply le_of_sq_le_sq _ (growth_nonneg ha h1 h le_rfl hx)
  rw [mul_pow,mul_pow,Real.sq_sqrt Hc.scaleLower_pos.le,Real.sq_sqrt (sub_nonneg.mpr hl.le),
    growth_sq]
  have hw' := Real.rpow_pos_of_pos hx (1+α)
  calc
    _ = x ^ 2 * (c * (d * (x ^ (α-1) * ((L-x)/R))) * (x ^ (1+α) / cap α R)) := by
      change c*d / (cap α R*R) * (x ^ (1+α)) ^ 2 * (L-x) = _
      rw [power_identity hx]
      field_simp
    _ ≤ x ^ 2 * (c * |m F P| * θ P) := mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul_of_nonneg_left hz hc.le) (Hc.theta0 h hx hl)
        (by positivity) (by positivity)) (sq_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (Hc.strength h le_rfl hx hl).2.1 (sq_nonneg _)

/-- The first consequence of (fr:sigmaB), with the explicit factor
blowing up at the edge. -/
theorem growth_edge (h : Thin α F) (hb : 0 ≤ B) (hx : 0 < x)
    (hl : x < critical ha h1 h 0) :
    let v := growth ha h1 h hb x
    let u := growth ha h1 h le_rfl x
    |v-u| ≤ A α c C * B * x ^ (1+α) / u ∧
    A α c C * B * x ^ (1+α) / u ≤
      (A α c C / Real.sqrt (scaleLower α c R)) * B / Real.sqrt (critical ha h1 h 0 - x) := by
  intro v u
  have hd := Hc.sigma_lower h hx hl
  have hs := Real.sqrt_pos.mpr Hc.scaleLower_pos
  have ht := Real.sqrt_pos.mpr (sub_pos.mpr hl)
  have hp : 0 < u := lt_of_lt_of_le (by positivity) hd
  have hv := growth_nonneg ha h1 h hb hx
  constructor
  · rw [le_div_iff₀ hp]
    have hh := Hc.square_difference h hb hx
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg hv hp.le), mul_comm] at hh
    exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hv) (abs_nonneg _)) hh
  · have hh := Hc.Apos
    rw [div_le_div_iff₀ hp ht]
    apply le_trans _ (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ A α c C /
      Real.sqrt (scaleLower α c R) * B))
    exact le_of_eq (by field_simp)

def linear (α c C R : ℝ) := 5/4 * Real.sqrt (scaleUpper α C R) / c

theorem linear_pos : 0 < linear α c C R := by
  have hs := Hc.small
  have hc := Hc.large
  have hu := upper_pos h1
  have hw := cap_pos α R
  unfold linear scaleUpper
  positivity

/-- The positive part of the change is O(B) globally. Retaining q₀
in the comparison avoids dividing a uniform error by a very small
unperturbed rate near threshold. -/
theorem growth_linear (h : Thin α F) (hb : 0 ≤ B) (hx : 0 < x) :
    growth ha h1 h hb x ≤ growth ha h1 h le_rfl x + linear α c C R * B := by
  let v := growth ha h1 h hb x
  let u := growth ha h1 h le_rfl x
  have hu : 0 ≤ u := growth_nonneg ha h1 h le_rfl hx
  rcases le_or_gt v u with hv | hv
  · exact hv.trans (le_add_of_nonneg_right (mul_nonneg Hc.linear_pos.le hb))
  have hp : 0 < q ha h1 h hb x := by
    have hh : 0 < growth ha h1 h hb x ^ 2 := sq_pos_of_pos (hu.trans_lt hv)
    rw [growth_sq] at hh
    exact pos_of_mul_pos_right hh (sq_nonneg _)
  have hl := within hp
  have h₀ := Hc.sigma_upper h hx hl
  have ht := Hc.sigma_lower h hx hl
  have hu' : 0 < u := lt_of_lt_of_le (by have := Hc.scaleLower_pos; positivity) ht
  let P := input ha h1 le_rfl x
  have hc := Hc.small
  have hw := θ_pos P
  have hq := (Hc.increase h hb hx hp).trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (mul_nonneg (by norm_num) (mul_pos hc (θ_pos _)).le)) hb)
  have hdiff : v^2-u^2 ≤ B * (5/4 * (u^2 / (c * θ P))) := by
    unfold u v
    rw [growth_sq,growth_sq, ← mul_sub]
    exact (mul_le_mul_of_nonneg_left hq (sq_nonneg _)).trans_eq (by unfold P; ring)
  apply sub_le_iff_le_add'.mp
  apply (mul_le_mul_iff_left₀ hu').mp
  calc
    _ ≤ v^2 - u^2 := by change (v-u)*u ≤ _; nlinarith
    _ ≤ _ := hdiff
    _ = (B * (5/4) * u / (c * θ P)) * u := by ring
    _ ≤ linear α c C R * B * u := by
      apply mul_le_mul_of_nonneg_right _ hu
      rw [div_le_iff₀ (mul_pos hc hw)]
      refine (mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ B * (5/4))).trans_eq ?_
      unfold linear P
      field_simp

theorem growth_min (h : Thin α F) (hb : 0 ≤ B) (hx : 0 < x) :
    growth ha h1 h hb x ≤ growth ha h1 h le_rfl x +
      max (linear α c C R) (Real.sqrt (A α c C)) *
        min B (Real.sqrt (B * x ^ (1+α))) := by
  let K := max (linear α c C R) (Real.sqrt (A α c C))
  have hk : 0 ≤ K := Hc.linear_pos.le.trans (le_max_left ..)
  rw [mul_min_of_nonneg _ _ hk, ← sub_le_iff_le_add']
  refine le_min ?_ ?_
  · exact (sub_le_iff_le_add'.mpr (Hc.growth_linear h hb hx)).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) hb)
  · exact (le_abs_self _).trans ((Hc.growth_sqrt h hb hx).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.sqrt_nonneg _)))

omit Hc in
theorem critical_lower (ha : 0 < α) (h1 : α < 1) :
    ∃ t > 0, ∀ F, ∀ h : Thin α F, t < critical ha h1 h 0 := by
  obtain ⟨t,hg,hp⟩ := ((low_frequency (B := 0) ha h1).and
    (self_mem_nhdsWithin (s := Ioi 0) (a := 0))).exists
  have ht : 0 < t := hp
  refine ⟨t,ht,?_⟩
  intro F h
  have hm : m F (input ha h1 le_rfl t) < 0 := by
    apply m_negative
    simpa only [regime, ite_eq_left ht] using hg
  have h₀ := critical_spec ha h1 h le_rfl
  by_contra! he
  rcases he.eq_or_lt with he | he
  · rw [← he,h₀.zero] at hm
    exact lt_irrefl _ hm
  · exact hm.not_ge (h₀.right t he).le

/-- Near the zero-shear threshold the stabilizing term dominates.
The conclusion applies to every nonnegative B, including those for which
the frequency already lies outside the unstable band. -/
theorem no_increase :
    ∃ r ∈ Ioc (0:ℝ) 1, ∀ F, ∀ h : Thin α F,
      3/4 * critical ha h1 h 0 ≤ critical ha h1 h 0 - r ∧
      ∀ x ≥ critical ha h1 h 0 - r, ∀ B, ∀ hb : 0 ≤ B,
        growth ha h1 h hb x ≤ growth ha h1 h le_rfl x := by
  obtain ⟨t,ht,ht'⟩ := critical_lower ha h1
  let a := t/2
  let d := min 1 (a ^ (1+α))
  let k := 5/4 * (2*C/c)
  let M := upper α * (a ^ (α-1) / a)
  have ha' : 0 < a := half_pos ht
  have hd : 0 < d := lt_min zero_lt_one (Real.rpow_pos_of_pos ha' _)
  have hc := Hc.small
  have hC := Hc.large
  have hk : 0 < k := by unfold k; positivity
  have hM : 0 < M := mul_pos (upper_pos h1) (by positivity)
  let r := min 1 (min (t/4) (3/4 * (c*d) / (k*M)))
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ t/4 := (min_le_right ..).trans (min_le_left ..)
  have hr'' : r * (k*M) ≤ 3/4 * (c*d) :=
    (le_div_iff₀ (mul_pos hk hM)).mp ((min_le_right ..).trans (min_le_right ..))
  refine ⟨r,⟨hr,min_le_left ..⟩,?_⟩
  intro F h
  let L := critical ha h1 h 0
  have hL : t < L := ht' F h
  refine ⟨by change 3/4*L ≤ L-r; linarith,?_⟩
  intro x hx B hb
  change L-r ≤ x at hx
  have hax : a ≤ x := by unfold a; linarith
  have hxp := ha'.trans_le hax
  apply le_of_sq_le_sq _ (growth_nonneg ha h1 h le_rfl hxp)
  rw [growth_sq,growth_sq]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rcases (Hc.pencil h hb hxp).nonnegative.eq_or_lt with hq | hq
  · exact hq.ge.trans (Hc.pencil h le_rfl hxp).nonnegative
  have hxl : x < L := within hq
  have hLR : L ≤ R := Hc.band F h
  have hm : |m F (input ha h1 le_rfl x)| ≤ M * r := by
    have hh := (near_bounds (critical_spec ha h1 h le_rfl) ha'
      ⟨hax,hxl.le.trans hLR⟩ ⟨hax.trans hxl.le,hLR⟩).2
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hxl.le)] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (by change L-x ≤ r; linarith) hM.le)
  have hw : d ≤ θ (input ha h1 hb x) := by
    simp only [θ,low,input,physical,regime,ite_eq_left hxp]
    exact (min_le_min le_rfl (Real.rpow_le_rpow ha'.le hax (by positivity : 0 ≤ 1+α))).trans
      (le_add_of_nonneg_left hb)
  have hbnd : k * |m F (input ha h1 le_rfl x)| ≤ 3/4 * (c * θ (input ha h1 hb x)) := by
    refine (mul_le_mul_of_nonneg_left hm hk.le).trans ?_
    rw [← mul_assoc,mul_comm _ r]
    exact hr''.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw hc.le) (by norm_num))
  exact sub_nonpos.mp ((Hc.increase_m h hb hxp hq).trans
    (mul_nonpos_of_nonneg_of_nonpos hb (sub_nonpos.mpr hbnd)))

end Control

end Gsqg.GrowthShift

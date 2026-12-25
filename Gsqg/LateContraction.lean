module

public import Gsqg.StripLinearNorm
public import Gsqg.SourceCoupling
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

/-! # Contraction of the late graph, Proposition 5.9

Integer translations preserve both summands of the mixed measure. The
small loss at the fundamental frequencies must be paired with the full,
undiscounted input norm there. The graph estimates are used on the
selected output and on differences of selected outputs.
-/
noncomputable section
open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology
namespace Gsqg.LateContraction
open Weighted (Front both)
open VerticalJet (Jet)
open Mixed (mixed ae_mixed_iff)
open EvolutionFrozen (scaleQ)
open StripLinearLow (fv tiny)
open StripLinearNorm (discount loss constant output rhs Bounds slots st_linn)

variable {E : Type*} [NormedAddCommGroup E] {L Q μ A r : ℝ}

theorem exists_unique [CompleteSpace E] (hr : 0 ≤ r) (K : E → E)
    (h₀ : ‖K 0‖ ≤ r/4)
    (hK : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖K x - K y‖ ≤ ‖x-y‖/4) :
    ∃! x, ‖x‖ ≤ r ∧ K x = x := by
  let S := Metric.closedBall (0 : E) r
  have mem (x : E) : x ∈ S ↔ ‖x‖ ≤ r := by simp [S, Metric.mem_closedBall]
  have hz := (mem 0).mpr (by simpa using hr)
  have hm : MapsTo K S S := by
    intro x hx
    rw [mem] at hx ⊢
    have h := hK x 0 hx ((mem 0).mp hz)
    rw [sub_zero] at h
    have ht := norm_add_le (K x - K 0) (K 0)
    rw [sub_add_cancel] at ht
    linarith
  have hc : ContractingWith (1/4 : ℝ≥0) (hm.restrict K S S) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (K x.val) (K y.val) ≤ ((1/4 : ℝ≥0):ℝ) * dist x.val y.val
    rw [dist_eq_norm, dist_eq_norm]
    push_cast
    linarith [hK x.val y.val ((mem _).mp x.property) ((mem _).mp y.property)]
  obtain ⟨z, hz', he, _⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hm hc hz (edist_ne_top _ _)
  refine ⟨z, ⟨(mem _).mp hz', he⟩, ?_⟩
  rintro y ⟨hy, hy'⟩
  have h := hK y z hy ((mem _).mp hz')
  rw [hy', he.eq] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith : ‖y-z‖ ≤ 0))

/-- Either sign of the translation moves the resonant band off itself. -/
theorem separation {k i : ℝ} (hm : μ ≤ 1/4) (hk : |(|k|-1)| ≤ μ)
    (hi : |i| = 1) : μ < |(|k-i|-1)| := by
  by_contra! h
  rw [abs_le] at hk h
  rcases abs_eq zero_le_one |>.mp hi with hi|hi <;>
    rcases le_total k 0 with h'|h' <;>
    rcases le_total (k-i) 0 with h''|h'' <;>
    first | rw [abs_of_nonpos h'] at hk | rw [abs_of_nonneg h'] at hk
  all_goals first | rw [abs_of_nonpos h''] at h | rw [abs_of_nonneg h''] at h
  all_goals linarith

theorem gain (hL : 2 ≤ L) (k : ℝ) (i : ℤ) (hi : |(i:ℝ)| = 1) :
    let μ := (L^40)⁻¹
    (1+|k|) * loss L μ |k| ≤ (2*L⁻¹) * ((1+|k-i|) * discount L μ |k-i|) := by
  intro μ
  have h₁ : 1 ≤ L := by linarith
  have hp := zero_lt_one.trans_le h₁
  have hx : 1+|k| ≤ 2*(1+|k-i|) := by
    have h := abs_add_le (k-i) (i:ℝ)
    rw [sub_add_cancel,hi] at h
    linarith [abs_nonneg (k-i)]
  have hm : μ ≤ 1/4 := by
    rw [one_div]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
      (le_trans (by norm_num : (4:ℝ) ≤ 2^40)
        (pow_le_pow_left₀ (by norm_num) hL 40))
  have ht : loss L μ |k| ≤ L⁻¹ * discount L μ |k-i| := by
    unfold loss discount
    split
    next hk => rw [ite_eq_right (separation hm hk hi).not_ge, mul_one]
    next =>
      split
      · rw [← mul_inv, ← pow_succ']
        exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
          (pow_le_pow_right₀ h₁ (by norm_num))
      · rw [mul_one]
        exact (inv_le_inv₀ (by positivity) hp).mpr (le_self_pow₀ h₁ (by norm_num))
  have hn : 0 ≤ loss L μ |k| := by unfold loss; split <;> positivity
  exact (mul_le_mul hx ht hn (by positivity)).trans_eq (by ring)

/-- First moment of a real control in the graph estimate. -/
def mass (f : ℝ → ℝ) : ℝ≥0∞ := ∫⁻ k, ENNReal.ofReal ((1+|k|)*f k) ∂mixed

theorem mass_eq_moment (f : ℝ → ℝ) :
    mass f = SourceMajorant.moment mixed (fun k => ENNReal.ofReal (f k)) := by
  unfold mass SourceMajorant.moment
  refine lintegral_congr fun k => ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add zero_le_one (abs_nonneg _),
    ENNReal.ofReal_one, ← ofReal_norm, Real.norm_eq_abs]

/-- Bounds on a majorant alone suffice. No pointwise sign or
measurability assumption is needed on the difference being estimated. -/
structure Cap (f : ℝ → ℝ) (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  meas : AEMeasurable f mixed
  bound : mass f ≤ ENNReal.ofReal c

variable {f g : ℝ → ℝ} {c d : ℝ}

/-- Conversion from the real integral form of the four source
estimates, including the weighted integrability required there. -/
theorem Cap.of_integral (hn : ∀ k, 0 ≤ f k)
    (hi : Integrable (fun k => (1+|k|)*f k) mixed)
    (hb : (∫ k, (1+|k|)*f k ∂mixed) ≤ c) : Cap f c := by
  have h (k : ℝ) : 0 ≤ (1+|k|)*f k := mul_nonneg (by positivity) (hn k)
  refine ⟨(integral_nonneg h).trans hb, ?_, ?_⟩
  · have hm : Measurable (fun k : ℝ => (1+|k|)⁻¹) := by fun_prop
    exact (hm.aemeasurable.fun_mul hi.aemeasurable).congr
      (ae_of_all _ fun k => inv_mul_cancel_left₀ (by positivity : 1+|k| ≠ 0) _)
  · unfold mass
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h)]
    exact ENNReal.ofReal_le_ofReal hb

theorem Cap.mono (h : Cap f c) (hg : ∀ᵐ k ∂mixed, g k ≤ f k) :
    mass g ≤ ENNReal.ofReal c := by
  refine le_trans (lintegral_mono_ae ?_) h.bound
  filter_upwards [hg] with k hk
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hk (by positivity))

theorem Cap.scale (h : Cap f c) (ha : 0 ≤ A) :
    Cap (fun k => A * f k) (A*c) := by
  refine ⟨mul_nonneg ha h.nonneg, aemeasurable_const.fun_mul h.meas, ?_⟩
  unfold mass
  simp_rw [mul_left_comm (1+|_|) A, ENNReal.ofReal_mul ha]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right h.bound _

theorem Cap.add (h : Cap f c) (h' : Cap g d) :
    Cap (fun k => f k + g k) (c+d) := by
  refine ⟨add_nonneg h.nonneg h'.nonneg, h.meas.fun_add h'.meas, ?_⟩
  rw [ENNReal.ofReal_add h.nonneg h'.nonneg]
  refine le_trans ?_ (add_le_add h.bound h'.bound)
  have hm : AEMeasurable (fun k => ENNReal.ofReal ((1+|k|)*f k)) mixed :=
    ((by fun_prop : Measurable fun k : ℝ => 1+|k|).aemeasurable.fun_mul h.meas).ennreal_ofReal
  unfold mass
  rw [← lintegral_add_left' hm]
  refine lintegral_mono fun k => ?_
  rw [mul_add]
  exact ENNReal.ofReal_add_le

theorem ae_shift {P : ℝ → Prop} (i : ℤ) (h : ∀ᵐ k ∂mixed, P k) :
    ∀ᵐ k ∂mixed, P (k-i) := by
  obtain ⟨hv, ha⟩ := ae_mixed_iff.mp h
  refine ae_mixed_iff.mpr ⟨?_, fun n => by simpa using ha (n-i)⟩
  simp_rw [sub_eq_add_neg]
  exact (quasiMeasurePreserving_add_right volume (-(i:ℝ))).ae hv

theorem aeMeas_shift (i : ℤ) (h : AEMeasurable f mixed) :
    AEMeasurable (fun k => f (k-i)) mixed := by
  refine ⟨fun k => h.mk f (k-i), h.measurable_mk.comp (measurable_id.sub measurable_const), ?_⟩
  exact ae_shift (P := fun k => f k = h.mk f k) i h.ae_eq_mk

theorem Cap.translate (hL : 2 ≤ L) (i : ℤ) (hi : |(i:ℝ)| = 1)
    (hx : AEMeasurable f mixed) (hn : ∀ᵐ k ∂mixed, 0 ≤ f k)
    (h : mass (fun k => discount L (L^40)⁻¹ |k| * f k) ≤ ENNReal.ofReal c) (hc : 0 ≤ c) :
    Cap (fun k => loss L (L^40)⁻¹ |k| * f (k-i)) (2*L⁻¹*c) := by
  have hp : 0 < L := by linarith
  have hl : Measurable (fun k : ℝ => loss L (L^40)⁻¹ |k|) := by
    unfold loss
    exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
      measurable_const measurable_const
  refine ⟨by positivity, hl.aemeasurable.fun_mul (aeMeas_shift i hx), ?_⟩
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2*L⁻¹)]
  refine le_trans ?_ (mul_le_mul_right h _)
  unfold mass
  rw [← SourceCoupling.translate (Or.inl rfl) i (fun k => ENNReal.ofReal ((1+|k|)*(discount L (L^40)⁻¹ |k| * f k))), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_shift (P := fun k => 0 ≤ f k) i hn] with k hk
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  convert! mul_le_mul_of_nonneg_right (gain hL k i hi) hk using 1 <;> ring

/-- Controls in Lemma 5.8(i), with the early bound relaxed to the
square-root scale shared by the differences. -/
structure Base (Q L : ℝ) (v v₀ v₁ w : ℝ → ℝ) : Prop where
  late : Cap (fun k => v k + v₀ k + v₁ k) (Q ^ (-(1/6):ℝ))
  early : Cap w (tiny L)

structure Difference (L A d : ℝ) (x v v₀ v₁ w : ℝ → ℝ) : Prop where
  pair : ∃ g : ℝ → ℝ, Cap g ((L^70)⁻¹*d) ∧
    ∀ᵐ k ∂mixed, 0 ≤ g k ∧ v k ≤ A*(x (k-1)+x (k+1)) + g k
  jets : Cap (fun k => v₀ k + v₁ k) (A*d)
  early : Cap w (tiny L*d)

theorem Cap.early (hl : 0 ≤ L) (h : Cap f (Real.exp (-(L^(1/15:ℝ))) ^ (2/3:ℝ))) :
    Cap f (tiny L) := by
  refine ⟨(Real.exp_pos _).le, h.meas, h.bound.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [← Real.exp_mul, tiny, Real.exp_le_exp]
  have hL : 0 ≤ L^(1/15:ℝ) := by positivity
  linarith

variable {v v₀ v₁ w x : ℝ → ℝ} {n : ℕ}

def controls (v v₀ v₁ : ℝ → ℝ) : Prop :=
  ∀ᵐ k ∂mixed, 0 ≤ v k ∧ 0 ≤ v₀ k ∧ 0 ≤ v₁ k

theorem loss_le (hL : 1 ≤ L) (μ k : ℝ) : loss L μ k ≤ L⁻¹ := by
  unfold loss
  split
  · exact le_rfl
  exact inv_anti₀ (zero_lt_one.trans_le hL) (le_self_pow₀ hL (by norm_num))

theorem Base.bound (hL : 1 ≤ L) (hQ : 0 ≤ Q) (hn : controls v v₀ v₁)
    (h : Base Q L v v₀ v₁ w) (μ : ℝ) (n : ℕ) :
    rhs L μ Q n v v₀ v₁ w ≤ ENNReal.ofReal (Q^(-(1/6):ℝ) + Q^n * tiny L) := by
  refine (h.late.add (h.early.scale (pow_nonneg hQ n))).mono
    (g := fun k => loss L μ |k| * v k + (L^37)⁻¹ * (v₀ k+v₁ k) + Q^n*w k) ?_
  filter_upwards [hn] with k hk
  refine add_le_add_left ?_ _
  rw [add_assoc (v k)]
  exact add_le_add
    (mul_le_of_le_one_left hk.1 ((loss_le hL μ _).trans (inv_le_one_of_one_le₀ hL)))
    (mul_le_of_le_one_left (add_nonneg hk.2.1 hk.2.2)
      (inv_le_one_of_one_le₀ (one_le_pow₀ hL)))

def ratio (L Q A : ℝ) (n : ℕ) :=
  4*A*L⁻¹ + L⁻¹*(L^70)⁻¹ + (L^37)⁻¹*A + Q^n*tiny L

theorem Difference.bound (hL : 2 ≤ L) (hQ : 0 ≤ Q) (hA : 0 ≤ A) (hd : 0 ≤ d)
    (hx : AEMeasurable x mixed) (hn : ∀ᵐ k ∂mixed, 0 ≤ x k)
    (he : mass (fun k => discount L (L^40)⁻¹ |k| * x k) ≤ ENNReal.ofReal d)
    (h : Difference L A d x v v₀ v₁ w) (n : ℕ) :
    rhs L (L^40)⁻¹ Q n v v₀ v₁ w ≤ ENNReal.ofReal (ratio L Q A n * d) := by
  have hp : 0 < L := by linarith
  have h₁ : 1 ≤ L := by linarith
  obtain ⟨g,hg,hm⟩ := h.pair
  have hl := Cap.translate hL 1 (by norm_num) hx hn he hd
  have hr := Cap.translate hL (-1) (by norm_num) hx hn he hd
  simp only [Int.cast_one, Int.cast_neg, sub_neg_eq_add] at hl hr
  have hb := (((((hl.add hr).scale hA).add (hg.scale (inv_nonneg.mpr hp.le))).add
    (h.jets.scale (by positivity : 0 ≤ (L^37)⁻¹))).add (h.early.scale (pow_nonneg hQ n)))
  refine le_trans (hb.mono
    (g := fun k => loss L (L^40)⁻¹ |k| * v k + (L^37)⁻¹ * (v₀ k+v₁ k) + Q^n*w k) ?_) ?_
  · filter_upwards [hm] with k hk
    refine add_le_add_left (add_le_add_left ?_ _) _
    obtain ⟨hgg,hk⟩ := hk
    have hh : 0 ≤ loss L (L^40)⁻¹ |k| := by unfold loss; split <;> positivity
    refine (mul_le_mul_of_nonneg_left hk hh).trans ?_
    rw [mul_add, mul_left_comm _ A, mul_add]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (loss_le h₁ _ _) hgg)
  · apply ENNReal.ofReal_le_ofReal
    exact le_of_eq (by unfold ratio; ring)

/-- The early source absorbs every fixed power from the selected
backward evolution. The exponent here is the same one as in (5.19). -/
theorem early_small (n : ℕ) :
    ∀ᶠ L : ℝ in atTop, scaleQ L ^ n * tiny L ≤ (scaleQ L)⁻¹ := by
  filter_upwards [StripLinearLow.subpower (n+1) (show (0:ℝ)<1/2 by norm_num)
    (show (0:ℝ)<1/15 by norm_num)] with L h
  have hp : 0 < scaleQ L := Real.exp_pos _
  rw [tiny, show -(L^(1/15:ℝ))/2 = -(1/2*L^(1/15:ℝ)) by ring,
    Real.exp_neg, ← div_eq_mul_inv, ← one_div (scaleQ L), div_le_div_iff₀ (Real.exp_pos _) hp,
    one_mul, ← pow_succ]
  exact h

def ball (Q : ℝ) := Q ^ (-(1/7):ℝ)

structure Small (L Q A K : ℝ) (n : ℕ) : Prop where
  size : 2 ≤ L
  scale : 1 ≤ Q
  base : K * (Q ^ (-(1/6):ℝ) + Q^n * tiny L) ≤ ball Q / 4
  lip : K * ratio L Q A n ≤ 1/4

theorem eventually_small {K : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A) (n : ℕ) :
    ∀ᶠ L : ℝ in atTop, Small L (scaleQ L) A K n := by
  have ht := EvolutionPhysical.tendsto_scale
  have hu := ((tendsto_rpow_neg_atTop (show (0:ℝ)<1/42 by norm_num)).comp ht).const_mul (K*2)
  have hv := ((tendsto_inv_atTop_zero.const_mul (5*A+1)).add
    (tendsto_inv_atTop_zero.comp ht)).const_mul K
  rw [mul_zero] at hu
  rw [mul_zero,add_zero,mul_zero] at hv
  filter_upwards [eventually_ge_atTop (2:ℝ), ht.eventually_ge_atTop 1, early_small n,
    hu.eventually (gt_mem_nhds (show (0:ℝ)<1/4 by norm_num)),
    hv.eventually (gt_mem_nhds (show (0:ℝ)<1/4 by norm_num))] with L hL hQ he hu' hv'
  have hp := zero_lt_one.trans_le hQ
  have h₁ : 1 ≤ L := by linarith
  have h₂ := zero_lt_one.trans_le h₁
  refine ⟨hL,hQ,?_,?_⟩
  · have hb : 0 < ball (scaleQ L) := Real.rpow_pos_of_pos hp _
    have he' : scaleQ L ^ n * tiny L ≤ scaleQ L ^ (-(1/6):ℝ) := by
      refine he.trans ?_
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hQ (by norm_num)
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl he') hK).trans ?_
    change K*2*scaleQ L ^ (-(1/42):ℝ) < 1/4 at hu'
    have h := mul_le_mul_of_nonneg_right hu'.le hb.le
    rw [mul_assoc (K*2), ball, ← Real.rpow_add hp, show -(1/42:ℝ) + -(1/7:ℝ) = -(1/6:ℝ) by norm_num] at h
    unfold ball
    linarith
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ hK) (le_of_lt hv')
    change ratio L (scaleQ L) A n ≤ (5*A+1)*L⁻¹ + (scaleQ L)⁻¹
    unfold ratio
    refine add_le_add ?_ he
    have hx := mul_le_of_le_one_right (inv_nonneg.mpr h₂.le)
      (inv_le_one_of_one_le₀ (one_le_pow₀ (n := 70) h₁))
    have hy := mul_le_mul_of_nonneg_right (inv_anti₀ h₂ (le_self_pow₀ h₁
      (show (37:ℕ) ≠ 0 by norm_num))) hA
    linarith

section Selected

variable {F : Front} {a T h r₀ ω C Z D b l c₀ : ℝ} {n₇ : ℕ} {ρ : ℝ → ℝ}
  {raw : E → ℝ → ℝ → Jet (both F) 1} {K : E → E}

def energy (Q a T h r₀ ω : ℝ) (ρ : ℝ → ℝ) (f : ℝ → ℝ → Jet (both F) 1) :=
  fun k : ℝ => fv Q a T h r₀ ω |k| ρ (f k)

structure Model (Q μ L a T h r₀ ω : ℝ) (n₇ : ℕ) (ρ : ℝ → ℝ)
    (raw : E → ℝ → ℝ → Jet (both F) 1) : Prop where
  norm : ∀ z, output Q μ a T h r₀ ω n₇ ρ (raw z) L = ENNReal.ofReal ‖z‖
  meas : ∀ z, AEMeasurable (energy Q a T h r₀ ω ρ (raw z)) mixed
  nonneg : ∀ z, ∀ᵐ k ∂mixed, 0 ≤ energy Q a T h r₀ ω ρ (raw z) k
  jets : ∀ z, ∀ᵐ k ∂mixed,
    0 ≤ StripLinearSplit.fi Q μ a T h r₀ ω |k| n₇ 0 ρ (raw z k) ∧
    0 ≤ StripLinearSplit.fi Q μ a T h r₀ ω |k| n₇ 1 ρ (raw z k)

theorem Model.discounted (m : Model Q μ L a T h r₀ ω n₇ ρ raw) (z : E) :
    mass (fun k => discount L μ |k| * energy Q a T h r₀ ω ρ (raw z) k) ≤
      ENNReal.ofReal ‖z‖ := by
  rw [← m.norm]
  refine lintegral_mono_ae ?_
  filter_upwards [m.jets z] with k hk
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (le_add_of_le_of_nonneg (le_add_of_nonneg_right hk.1) hk.2) (by positivity))

theorem source_nonneg {f : ℝ → ℝ → Jet (both F) 1}
    (B : Bounds Q μ L a T h r₀ ω C Z D n n₇ ρ f v v₀ v₁ w) :
    controls v v₀ v₁ := by
  filter_upwards [B.estimates] with k hk
  by_cases e : k = 0
  · simp [e,B.zero_source.1,B.zero_source.2.1,B.zero_source.2.2.1]
  exact ⟨(hk e).1,(hk e).2.1,(hk e).2.2.1⟩

/-- No Lipschitz or mapping property is assumed here. The required
pointwise graph outputs are precisely those in Lemma 5.7, on the two
source decompositions in Lemma 5.8. -/
structure Estimates (Q μ L a T h r₀ ω C Z D A : ℝ) (n n₇ : ℕ) (ρ : ℝ → ℝ)
    (raw : E → ℝ → ℝ → Jet (both F) 1) (K : E → E) : Prop where
  zero : ∃ v v₀ v₁ w, Base Q L v v₀ v₁ w ∧
    Bounds Q μ L a T h r₀ ω C Z D n n₇ ρ (raw (K 0)) v v₀ v₁ w
  sub : ∀ u z, ‖u‖ ≤ ball Q → ‖z‖ ≤ ball Q → ∃ v v₀ v₁ w,
    Difference L A ‖u-z‖ (energy Q a T h r₀ ω ρ (raw (u-z))) v v₀ v₁ w ∧
    Bounds Q μ L a T h r₀ ω C Z D n n₇ ρ (raw (K u - K z)) v v₀ v₁ w

def cost (C Z D b : ℝ) := 7*constant C Z D b

theorem cost_pos (C Z D : ℝ) (hb : 0 < b) : 0 < cost C Z D b :=
  mul_pos (by norm_num) (zero_lt_one.trans_le (StripLinearNorm.constant_one C Z D hb))

theorem contraction (hc : c₀ ∈ Ioc (0:ℝ) 1) (hb : 0 < b) (hl : b ≤ l)
    (hZ : 0 ≤ Z) (hA : 0 ≤ A) (ha : a ≤ 0) (hw : 0 < ω)
    (s : Small L Q A (cost C Z D b) n) :
    let μ := (L^40)⁻¹
    let T := c₀*L/(l*μ)
    let r₀ := (L^78)⁻¹
    Model Q μ L a T h r₀ ω n₇ ρ raw →
    Estimates Q μ L a T h r₀ ω C Z D A n n₇ ρ raw K →
    ‖K 0‖ ≤ ball Q/4 ∧
      ∀ u z, ‖u‖ ≤ ball Q → ‖z‖ ≤ ball Q → ‖K u-K z‖ ≤ ‖u-z‖/4 := by
  intro μ T r₀ m e
  have hQ := zero_lt_one.trans_le s.scale
  have hL := one_le_two.trans s.size
  have hp := cost_pos C Z D hb
  have out {z : E} {v v₀ v₁ w : ℝ → ℝ}
      (B : Bounds Q μ L a T h r₀ ω C Z D n n₇ ρ (raw z) v v₀ v₁ w)
      {d r : ℝ} (hr : 0 ≤ r)
      (hs : rhs L μ Q n v v₀ v₁ w ≤ ENNReal.ofReal d)
      (hd : cost C Z D b * d ≤ r) : ‖z‖ ≤ r := by
    rw [← ENNReal.ofReal_le_ofReal_iff hr, ← m.norm]
    refine (st_linn hL hb hl hc hZ s.scale ha hw B).trans
      ((mul_le_mul_right hs _).trans ?_)
    unfold cost at hp
    rw [← ENNReal.ofReal_mul hp.le]
    exact ENNReal.ofReal_le_ofReal hd
  constructor
  · obtain ⟨v,v₀,v₁,w,hs,B⟩ := e.zero
    exact out B (by unfold ball; positivity)
      (hs.bound hL hQ.le (source_nonneg B) μ n) s.base
  intro u z hu hz
  obtain ⟨v,v₀,v₁,w,hs,B⟩ := e.sub u z hu hz
  refine out B (by positivity)
    (hs.bound s.size hQ.le hA (norm_nonneg _) (m.meas _) (m.nonneg _)
      (m.discounted _) n) ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right s.lip (norm_nonneg _)).trans_eq (by ring)

theorem fixed [CompleteSpace E]
    (hc : c₀ ∈ Ioc (0:ℝ) 1) (hb : 0 < b) (hl : b ≤ l)
    (hZ : 0 ≤ Z) (hA : 0 ≤ A) (ha : a ≤ 0) (hw : 0 < ω)
    (s : Small L Q A (cost C Z D b) n) :
    let μ := (L^40)⁻¹
    let T := c₀*L/(l*μ)
    let r₀ := (L^78)⁻¹
    Model Q μ L a T h r₀ ω n₇ ρ raw →
    Estimates Q μ L a T h r₀ ω C Z D A n n₇ ρ raw K →
    ∃! z, ‖z‖ ≤ ball Q ∧ K z = z := by
  intro μ T r₀ m e
  obtain ⟨hz,hs⟩ := contraction hc hb hl hZ hA ha hw s m e
  have hq := zero_lt_one.trans_le s.scale
  exact exists_unique (Real.rpow_nonneg hq.le _) K hz hs

end Selected

end Gsqg.LateContraction

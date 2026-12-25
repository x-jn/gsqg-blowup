module

public import Gsqg.GeneralInputs

@[expose] public section

/-!
# Explicit admissible data at arbitrarily large scales

Take a constant upper triangular matrix with longitudinal strain
H_p/l^39 and shear H_p. At time l^40/H_p its first column has length
exp(l). Both external fields can vanish. The example works independently
of the profiles or the construction of the outer fixed point.
-/

noncomputable section
namespace Gsqg.GeneralInputs

open Set Real MeasureTheory MovingFrame
open Compactness (rep rep_of_mem fieldBounds zero_fieldClass)
open ExteriorGaussian (Source Rough)

set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

namespace Example

variable {s : Params}

def rate (s : Params) := s.Hp/s.l^39

def upper (s : Params) : Mat :=
  ((rate s • ContinuousLinearMap.fst ℝ ℝ ℝ) +
    s.Hp • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((-rate s) • ContinuousLinearMap.snd ℝ ℝ ℝ)

def matrix (s : Params) : C(s.I, Mat) := ContinuousMap.const _ (upper s)

def b (s : Params) : C(s.Ip, ℝ) := ContinuousMap.const _ s.Hp

theorem entries (t : ℝ) (ht : t ∈ s.I) :
    rep (matrix s) t (1,0) = (rate s,0) ∧ rep (matrix s) t (0,1) = (s.Hp,-rate s) := by
  rw [rep_of_mem _ ht]
  simp [matrix,upper]

theorem coefficients (t : ℝ) (ht : t ∈ s.I) :
    chi (rep (matrix s) t) (1,0) = rate s ∧
    omega (rep (matrix s) t) (1,0) = 0 ∧
    shear (rep (matrix s) t) (1,0) = s.Hp := by
  obtain ⟨ha,hb⟩ := entries t ht
  simp [chi,omega,shear,dot,J_apply,ha,hb]

def frame (s : Params) : Frame s.T (rep (matrix s)) where
  g t := exp (rate s * t)
  e _ := (1,0)
  g_zero := by simp
  e_zero := rfl
  positive _ _ := exp_pos _
  unit _ _ := by simp [dot]
  trace t ht := by
    simp [traceless,(entries t ht).1,(entries t ht).2]
  dg t ht := by
    rw [(coefficients t ht).1]
    simpa only [mul_one,one_mul,mul_comm,Params.I] using
      ((hasDerivAt_id' t).const_mul (rate s)).exp.hasDerivWithinAt (s := s.I)
  de t ht := by
    rw [(coefficients t ht).2.1,zero_smul]
    exact hasDerivWithinAt_const _ _ _

theorem positive (h : Valid s) : 0 < rate s :=
  div_pos (zero_lt_one.trans_le h.scale) (pow_pos h.hl _)

theorem bound (h : Valid s) (hl : 1 ≤ s.l) :
    ∀ t ∈ s.I, FirstStretch.Box (rep (matrix s) t) (s.C*s.Hp) := by
  intro t ht
  have hp := zero_lt_one.trans_le h.scale
  have hr := (positive h).le
  have hC : s.Hp ≤ s.C*s.Hp := le_mul_of_one_le_left hp.le h.hC
  have hb : rate s ≤ s.Hp := div_le_self hp.le (one_le_pow₀ hl)
  obtain ⟨ha,hb'⟩ := entries t ht
  constructor <;> simp only [Gsqg.Stretch.entries,ha,hb',abs_neg,abs_zero,
    abs_of_nonneg hr,abs_of_pos hp]
  · exact hb.trans hC
  · exact hC
  · exact hp.le.trans hC
  · exact hb.trans hC

theorem last (h : Valid s) :
    TimeChange.H2 (s.T-s.τ*s.l^40/s.Hp) s.T s.c s.C s.Hp s.l
      (TimeChange.longitudinal (frame s)) (rep (b s)) (TimeChange.transverse (frame s)) := by
  have hp := zero_lt_one.trans_le h.scale
  have hl := h.hl
  have hc : s.c*s.Hp ≤ s.Hp := mul_le_of_le_one_left hp.le h.hc'
  have hC : s.Hp ≤ s.C*s.Hp := le_mul_of_one_le_left hp.le h.hC
  have he : EqOn (rep (b s)) (fun _ => s.Hp) s.Ip := fun _ ht => rep_of_mem _ ht
  have hχ (t : ℝ) (ht : t ∈ s.Ip) :
      TimeChange.longitudinal (frame s) t = rate s :=
    (coefficients t (s := s) ⟨h.start.trans ht.1,ht.2⟩).1
  have hB (t : ℝ) (ht : t ∈ s.Ip) :
      TimeChange.transverse (frame s) t = s.Hp :=
    (coefficients t (s := s) ⟨h.start.trans ht.1,ht.2⟩).2.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro t ht
    rw [hχ t ht]
    exact ⟨div_le_div_of_nonneg_right hc (by positivity),
      div_le_div_of_nonneg_right hC (by positivity)⟩
  · intro t ht
    rw [hB t ht]
    exact ⟨hc,hC⟩
  · intro t ht
    rw [hB t ht,he ht,sub_self,abs_zero]
    positivity
  · refine ⟨0,LipschitzOnWith.of_dist_le_mul ?_⟩
    intro u hu v hv
    rw [he hu,he hv,dist_self]
    positivity
  · have := h.hC
    apply ae_of_all
    intro t ht
    exact ⟨0,by rw [abs_zero]; positivity,
      (hasDerivWithinAt_const _ _ s.Hp).congr (fun _ hy => he hy) (he ht)⟩

theorem exterior_zero (s : Params) :
    Rough s.R s.γ s.c₁ s.L (0 : Source) ∧
      ∀ᵐ y ∂volume, (0 : Source) (-y) = (0 : Source) y := by
  have h₀ : ∀ᵐ y ∂volume, (0 : Source) y = 0 :=
    Lp.coeFn_zero ℝ 1 (volume : Measure Point)
  have hp : MeasurePreserving Neg.neg (volume : Measure Point) volume := by
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (Measure.measurePreserving_neg (volume : Measure ℝ))
  refine ⟨⟨?_,?_⟩,?_⟩
  · filter_upwards [h₀] with y hy
    rw [hy,abs_zero]
    exact (exp_pos _).le
  · filter_upwards [h₀] with y hy
    exact fun hn => False.elim (hn hy)
  · filter_upwards [h₀,hp.quasiMeasurePreserving.ae h₀] with y h₁ h₂
    exact h₂.trans h₁.symm

end Example

/-- The admissibility space is inhabited at the natural unperturbed
duration for every allowed choice of constants and every l ≥ 1. -/
theorem nonempty_of_time {s : Params} (h : Valid s) (hl : 1 ≤ s.l)
    (hT : s.T = s.l^40/s.Hp) : Nonempty (Datum s) := by
  have hp := zero_lt_one.trans_le h.scale
  have hV := zero_lt_one.trans_le h.hV
  have hD := s.D_pos
  have hd := s.d_pos
  let p : s.Field := ⟨0,zero_fieldClass _ (by intro n; unfold fieldBounds; positivity)⟩
  let x : Paths s :=
    (Example.matrix s,Example.b s,ContinuousMap.const _ p,ContinuousMap.const _ 0)
  have hx : (Example.frame s).g s.T = Real.exp s.l := by
    change exp (s.Hp/s.l^39*s.T) = _
    rw [hT]
    have := h.hl
    congr 1
    field_simp
  have h₁ : exp (s.c*s.l) ≤ (Example.frame s).g s.T := by
    rw [hx]
    exact Real.exp_le_exp.mpr (mul_le_of_le_one_left h.hl.le h.hc')
  have h₂ : (Example.frame s).g s.T ≤ exp (s.C*s.l) := by
    rw [hx]
    exact Real.exp_le_exp.mpr (le_mul_of_one_le_left h.hl.le h.hC)
  refine ⟨x,Example.bound h hl,⟨Example.frame s,h₁,h.scale,h.height,h.limit,h.window,h₂,
    ?_,Example.last h⟩,fun _ => (Example.exterior_zero s).1,fun _ => (Example.exterior_zero s).2⟩
  intro u _ t ht
  exact (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ht.1 (Example.positive h).le)).trans
    (le_mul_of_one_le_left (exp_pos _).le hl)

/-- In particular there is an explicit admissible parameter set and
datum for every exponent and arbitrarily large base scale. -/
theorem nonempty_all_scales {α l : ℝ} (ha : 0 < α) (ha' : α < 1) (hl : 1 ≤ l) :
    ∃ s : Params, s.α = α ∧ s.l = l ∧ Valid s ∧ Nonempty (Datum s) := by
  let s : Params := ⟨α,1,1,1,1,1,1/16,1,1/16,l,1,l^40,1⟩
  have hp : 0 < l := zero_lt_one.trans_le hl
  have hq := StripTimes.q_ge_one l
  have hQ : s.H ≤ s.Q^3 := by
    change StripTimes.q l * 1 ≤ StripTimes.q l ^ 3
    rw [mul_one]
    exact le_self_pow₀ hq (by decide)
  have hL : s.T ≤ s.L^40 := by
    have h : l ≤ StripTimes.nextScale l := by
      calc
        l = l ^ (1:ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
    exact pow_le_pow_left₀ hp.le h _
  have ht : 0 < s.T := pow_pos hp 40
  have hv : Valid s := by
    constructor <;> first | exact hQ | exact hL | exact ha | exact ha' | exact hp | exact ht |
      norm_num [s]
  exact ⟨s,rfl,rfl,hv,nonempty_of_time hv hl (by simp [s])⟩

end Gsqg.GeneralInputs

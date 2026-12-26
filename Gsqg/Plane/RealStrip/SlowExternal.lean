module

public import Gsqg.SlowExternal
public import Gsqg.Plane.RealStrip.ExteriorPotential

@[expose] public section

/-!
# The slow forcing of a real exterior field

The power series estimates only need bounds on the jets of the potential.
Both the undifferentiated drive and the feedback keep their common
weighted norm.
-/

noncomputable section
open Set MeasureTheory Metric
open scoped Topology

namespace Gsqg.Plane.RealStrip.SlowExternal
open ExteriorSmooth VerticalJet
open Gsqg.SlowExternal (cap cap_uniform vertical_domain coefficients)
open Gsqg.SlowExternal.PolynomialData (cost cost_pos)
export Gsqg.SlowExternal (Coefficients)
open Gsqg.Plane.RealStrip.ExteriorPotential

variable {p : SlowStrip.Scales} {C R α M K D ε : ℝ}

/-- Actual fields in the compact projection class, with the mass and
pointwise estimates supplied by st_ext_ab for the original dilation. -/
theorem physical (m : ℕ) (he : ε ≤ 1/10) (hR : 2 ≤ R) (hM : 1 ≤ M)
    (hD : 0 < D) (hC : 1 ≤ C) (hdR : D/(100*M) ≤ R)
    (hΞ : 2*bandwidth (constant C) M D ≤ 1)
    {V : p.I → Class α D C (D/(100*M)) R} (hV : Continuous V)
    (hB : ∀ t, Bounds (V t) M K)
    (hi : Integrable (psi V (fun t => p.scale t) M))
    (ha : (∫ k, psi V (fun t => p.scale t) M k) ≤ K) :
    Nonempty (Coefficients p (domain ε) m (order M) (window (bandwidth (constant C) M D))
      (fun t => evalJets (potential (V t))) (cost m * (cap p (bandwidth (constant C) M D) * K))) := by
  have hF := family hV hR (by positivity) hdR hD hC (order_bounds hM).1
  have hχ := window_cut (scales_of_choice hM (zero_lt_one.trans_le (const_ge hC)) hD hΞ).pos
  refine coefficients m (vertical_domain he) hF hχ hΞ ?_ hi ha
  intro t k z hz
  have hb : ∀ t : p.I, p.scale t ≤ p.L * p.bar 0 :=
    fun t => (p.upper _ t.property).trans (mul_le_mul_of_nonneg_left
      (p.anti (left_mem_Icc.mpr p.time_pos.le) t.property t.property.1) p.L_pos.le)
  exact (psi_spec hB (mul_nonneg p.L_pos.le (p.bar_pos _).le) hb k).2 t
    ⟨z,mem_closedBall_zero_iff.mpr hz⟩


open Filter MovingFrame

set_option maxHeartbeats 900000 in
/-- The choice of scale is uniform in the duration, the frame, the
frequency in its prescribed compact band, and the projected field.
One extra power of Q pays for all the fixed Cauchy constants. -/
theorem at_scales (m : ℕ) {A H lo hi : ℝ} (ha : 0 < α) (ha' : α < 1)
    (he : ε ≤ 1/10) (hA : 1 ≤ A) (hC : 1 ≤ C) (hH : 1 ≤ H)
    (hlo : 0 < lo) (hlh : lo ≤ hi) :
    ∀ᶠ l : ℝ in atTop,
      let Q := StripTimes.q l
      let M := Q ^ A
      let D := Real.exp (α/100*Real.sqrt l)
      let R := D * Q ^ 1000
      let Ξ := bandwidth (constant C) M D
      let K := Q^(ExteriorPotential.exponent A + 1) * D^(-α/2)
      ∀ f ∈ Icc lo hi, ∀ p : SlowStrip.Scales, p.c = Q^(-(3*A+1))*D →
        ∀ {W : ℝ → Mat} (Z : Frame p.T W),
          Z.g p.T ≤ Real.exp (H*l) →
          (∀ u ∈ Icc 0 p.T, ∀ t ∈ Icc u p.T, Z.g u ≤ l * Z.g t) →
          (∀ t : p.I, p.scale t = TimeChange.freq f p.T Z.g t) →
          ∀ V : p.I → Class α D C (D/(100*M)) R, Continuous V →
            Cut Ξ (window Ξ) ∧
            Family (constant C) (R*D^(-α/2)) (D/(100*M)) R (order M)
              (fun t => evalJets (potential (V t))) ∧
            Nonempty (Coefficients p (domain ε) m (order M) (window Ξ)
              (fun t => evalJets (potential (V t))) K) := by
  filter_upwards [st_ext_ab ha ha' hA hC hH hlo hlh,scale_choices ha ha' hA C,
    large (cost m * (2 * Real.exp (4 * Real.exp 2 * 40000 * constant C)))] with l h h₀ h₁
  intro Q M D R Ξ K f hf p hc W Z hZ hgr hs V hV
  have hq : 1 ≤ Q := Gsqg.Scales.one_le_Q l 1
  have hq' := zero_lt_one.trans_le hq
  have hR : 2 ≤ R := (h₀ 0).1
  have hd : 0 < D := Real.exp_pos _
  have hm : 1 ≤ M := (show 1 ≤ (10:ℝ) by norm_num).trans (h₀ 0).2.2.1
  have hdr : D/(100*M) ≤ R := (h₀ 0).2.2.2.1
  have hΞ : 2*Ξ ≤ 1 := (h₀ 0).2.2.2.2.2.2
  have hc' := zero_lt_one.trans_le (const_ge hC)
  refine ⟨window_cut (scales_of_choice hm hc' hd hΞ).pos,
    family hV hR (by positivity) hdr hd hC (order_bounds hm).1,?_⟩
  obtain ⟨ht,hi,hk⟩ := h f hf p.T p.time_pos.le Z hZ hgr V
  rw [← funext hs] at hi hk
  obtain ⟨Y⟩ := physical (p := p) m he hR hm hd hC hdr hΞ hV (fun t => (ht t).2.2) hi hk
  refine Y.enlarge ?_
  have hb : cost m * cap p Ξ ≤ Q :=
    (mul_le_mul_of_nonneg_left (cap_uniform hc'.le hq hd hc) (cost_pos _).le).trans (h₁ 0)
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans_eq ?_
  unfold K
  rw [Real.rpow_add hq',Real.rpow_one]
  ring

end Gsqg.Plane.RealStrip.SlowExternal

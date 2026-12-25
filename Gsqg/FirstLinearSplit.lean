module

public import Gsqg.StripLinearSplit
public import Gsqg.FirstAnalytic
public import Gsqg.StripLinearHigh

@[expose] public section

/-!
# The two vertical seminorms for the first strip (st:lin1)

The analytic radius has slope −λ_f/(32T) on the entire interval.
The graph inequalities therefore cost only a fixed multiple of T, even
when 0 < k < 1. The extra factor min(1,k) in the scalar input is needed
only at order zero. The first derivative of the scalar input vanishes.
-/

noncomputable section
open Set MeasureTheory
open Gsqg.Weighted (Front both)
open Gsqg.VerticalJet (Jet coord)
open Gsqg.GraphFront (phi)
open Gsqg.GraphBounds (weightedNorm)
open Gsqg.GraphEnergy (iota)
open Gsqg.StripLinearSplit (Graph val)
open scoped Gsqg.GraphFront

namespace Gsqg.FirstLinearSplit

/-- The lower and upper frequency controls c and R are fixed before
the first-strip scale L. -/
def cost (c R : ℝ) : ℝ := R + (1 + 32/c) * R^3

structure Scale (c R T μ L : ℝ) : Prop where
  lower : 0 < c
  upper : 1 ≤ R
  time : 1 ≤ T
  pos : 0 < μ
  inverse : T * μ = 1
  bound : cost c R ≤ T
  square : cost c R ≤ L^2

section Scalar

variable {c R T μ L k l r₀ s : ℝ}

theorem large (hc : 0 < c) (hR : 1 ≤ R) (hL : max 1 (cost c R) ≤ L) :
    Scale c R (L^40) (L^40)⁻¹ L := by
  obtain ⟨h,h'⟩ := max_le_iff.mp hL
  have hp := zero_lt_one.trans_le h
  refine ⟨hc,hR,one_le_pow₀ h,by positivity,mul_inv_cancel₀ (by positivity),?_,?_⟩
  · exact h'.trans (le_self_pow₀ h (by norm_num))
  · exact h'.trans (le_self_pow₀ h (by norm_num))

theorem scalar_weight (hR : 1 ≤ R) (hl : l ≤ R) (hk : 0 < k) :
    l*k ≤ (1+k)*R^2*min 1 k := by
  have hl' : l ≤ R^2 := hl.trans (le_self_pow₀ hR (by norm_num))
  rcases le_total 1 k with h|h
  · rw [min_eq_left h,mul_one,mul_comm (1+k)]
    exact mul_le_mul hl' (by linarith) hk.le (sq_nonneg _)
  · rw [min_eq_right h]
    exact mul_le_mul_of_nonneg_right (hl'.trans
      (le_mul_of_one_le_left (sq_nonneg _) (by linarith))) hk.le

namespace Scale

variable (w : Scale c R T μ L)
include w

theorem cost_lower : R ≤ cost c R := by
  have := w.lower
  have := zero_lt_one.trans_le w.upper
  exact le_add_of_nonneg_right (by positivity)

theorem cost_pos : 0 < cost c R := (zero_lt_one.trans_le w.upper).trans_le w.cost_lower

theorem time_pos : 0 < T := zero_lt_one.trans_le w.time

theorem small : μ ≤ 1 := by
  calc
    μ ≤ T * μ := le_mul_of_one_le_left w.pos.le w.time
    _ = 1 := w.inverse

theorem growth (hs : s ≤ 0) {p : ℕ} (hp : p ≤ 3) :
    R + (s-(-T) + 1/(c/(32*T))) * R^p ≤ cost c R * T := by
  have ht := w.time_pos
  have hc := w.lower
  have hr := zero_lt_one.trans_le w.upper
  have hu : s-(-T) + 1/(c/(32*T)) ≤ (1+32/c)*T := by
    rw [one_div, inv_div]
    rw [add_mul,one_mul,div_mul_eq_mul_div]
    linarith
  rw [cost, add_mul R, mul_right_comm (1+32/c)]
  exact add_le_add (le_mul_of_one_le_right hr.le w.time)
    (mul_le_mul hu (pow_le_pow_right₀ w.upper hp) (by positivity) (by positivity))

theorem zero_absorb : cost c R * T * μ^3 ≤ μ := by
  have hp := w.pos
  have ht := w.time_pos
  calc
    _ ≤ T * T * μ^3 := by gcongr; exact w.bound
    _ = (T*μ)^2 * μ := by ring
    _ = μ := by rw [w.inverse,one_pow,one_mul]

theorem first_absorb : cost c R * T * μ^2 ≤ L^2 * μ := by
  rw [pow_two μ, ← mul_assoc, mul_assoc (cost c R), w.inverse, mul_one]
  exact mul_le_mul_of_nonneg_right w.square w.pos.le

theorem initial_absorb : R * μ^5 ≤ L^2 * μ := by
  have hp := w.pos
  exact mul_le_mul (w.cost_lower.trans w.square)
    (pow_le_of_le_one hp.le w.small (by norm_num)) (by positivity) (sq_nonneg _)

end Scale

/-- Divide the C⁰ estimate by the first-strip denominator. Both the
initial and the integrated energy terms use the same energy bound. -/
theorem divide_zero (w : Scale c R T μ L) (hr : 0 < r₀)
    {V A x J : ℝ} (hv : 0 ≤ V) (ha : 0 ≤ A) (hJ : R+J ≤ cost c R*T)
    (hx : x ≤ R * (r₀*V) + J * (r₀*V + r₀^2*(μ^3)⁻¹*A)) :
    x / (r₀ * (μ^3)⁻¹) ≤ μ * V + cost c R*T*r₀*A := by
  have hm := w.pos
  have hj : J ≤ cost c R*T := (le_add_of_nonneg_left (zero_le_one.trans w.upper)).trans hJ
  calc
    _ ≤ (cost c R*T*(r₀*V) + cost c R*T*(r₀^2*(μ^3)⁻¹*A)) /
        (r₀ * (μ^3)⁻¹) := by
      refine div_le_div_of_nonneg_right (hx.trans ?_) (by positivity)
      rw [mul_add J, ← add_assoc, ← add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hJ (by positivity))
        (mul_le_mul_of_nonneg_right hj (by positivity))
    _ = cost c R*T*μ^3*V + cost c R*T*r₀*A := by field_simp
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right w.zero_absorb hv) le_rfl

/-- One vertical differentiation transfers the order-zero seminorm
with a factor μ², without any scalar forcing term. -/
theorem divide_first (w : Scale c R T μ L) (hr : 0 < r₀)
    {V W A x J : ℝ} (hv : 0 ≤ V) (hw : 0 ≤ W) (ha : 0 ≤ A)
    (hJ : R+J ≤ cost c R*T)
    (hx : x ≤ R * (r₀*V) + J * (r₀*(μ^3)⁻¹*W + r₀^2*(μ^5)⁻¹*A)) :
    x / (r₀ * (μ^5)⁻¹) ≤ L^2*μ*(V+W) + cost c R*T*r₀*A := by
  have hm := w.pos
  have hj : J ≤ cost c R*T := (le_add_of_nonneg_left (zero_le_one.trans w.upper)).trans hJ
  calc
    _ ≤ (R * (r₀*V) + cost c R*T * (r₀*(μ^3)⁻¹*W + r₀^2*(μ^5)⁻¹*A)) /
        (r₀ * (μ^5)⁻¹) := by
      exact div_le_div_of_nonneg_right (hx.trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right hj (by positivity)))) (by positivity)
    _ = R*μ^5*V + cost c R*T*μ^2*W + cost c R*T*r₀*A := by field_simp; ring
    _ ≤ _ := by
      rw [mul_add (L^2*μ)]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right w.initial_absorb hv)
        (mul_le_mul_of_nonneg_right w.first_absorb hw)) le_rfl

end Scalar

open FirstAnalytic (rho fv)

section Norms

variable {F : Front} {l T k r₀ μ : ℝ} {f : ℝ → Jet (both F) 1}

/-- The two spatial seminorms in (st:lin1), on the full closed time
interval, with the first-strip denominators. -/
def fi (l T k r₀ μ : ℝ) (i : Fin 2) (f : ℝ → Jet (both F) 1) : ℝ :=
  ⨆ t : Icc (-T) (0:ℝ),
    Real.exp (rho l T t*k)*val i (f t) / (r₀ * (μ^(3+2*i.val))⁻¹)

theorem weighted_sup {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-T) 0))
    (l k : ℝ) {d : ℝ} (hd : 0 < d) {s : ℝ} (hs : s ∈ Icc (-T) 0) :
    Real.exp (rho l T s*k)*g s ≤
      d * ⨆ t : Icc (-T) (0:ℝ), Real.exp (rho l T t*k)*g t / d := by
  have hρ := FirstAnalytic.continuous_rho l T
  have hc : ContinuousOn (fun t => Real.exp (rho l T t*k)*g t / d) (Icc (-T) 0) := by
    fun_prop
  have hb := (isCompact_range hc.domRestrict).bddAbove
  exact (div_le_iff₀' hd).mp (le_ciSup hb (⟨s,hs⟩ : Icc (-T) 0))

theorem energy_bound (hf : ContinuousOn f (Icc (-T) 0)) (hr : 0 < r₀)
    (l k : ℝ) {s : ℝ} (hs : s ∈ Icc (-T) 0) :
    Real.exp (rho l T s*k)*weightedNorm (phi F) (f s) ≤ r₀*fv l T k r₀ f :=
  weighted_sup (GraphBounds.weighted_continuousOn (GraphFront.phi_mem F) hf) l k hr hs

theorem value_bound (hf : ContinuousOn f (Icc (-T) 0)) (hr : 0 < r₀) (hm : 0 < μ)
    (l k : ℝ) (i : Fin 2) {s : ℝ} (hs : s ∈ Icc (-T) 0) :
    Real.exp (rho l T s*k)*val i (f s) ≤
      r₀ * (μ^(3+2*i.val))⁻¹ * fi l T k r₀ μ i f := by
  have hc : ContinuousOn (fun t => val i (f t)) (Icc (-T) 0) :=
    ((coord (both F) 1 i).continuous.comp_continuousOn hf).norm
  exact weighted_sup hc l k (show 0 < r₀ * (μ^(3+2*i.val))⁻¹ by positivity) hs

theorem fv_nonneg (hT : 0 ≤ T) (hf : ContinuousOn f (Icc (-T) 0)) (hr : 0 < r₀)
    (l k : ℝ) : 0 ≤ fv l T k r₀ f := by
  have hb := energy_bound hf hr l k (left_mem_Icc.mpr (neg_nonpos.mpr hT))
  exact nonneg_of_mul_nonneg_right
    ((mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)).trans hb) hr

theorem fi_nonneg (hT : 0 ≤ T) (hf : ContinuousOn f (Icc (-T) 0)) (hr : 0 < r₀)
    (hm : 0 < μ) (l k : ℝ) (i : Fin 2) : 0 ≤ fi l T k r₀ μ i f := by
  have hb := value_bound hf hr hm l k i (left_mem_Icc.mpr (neg_nonpos.mpr hT))
  exact nonneg_of_mul_nonneg_right
    ((mul_nonneg (Real.exp_pos _).le (norm_nonneg _)).trans hb) (by positivity)

theorem initial (hT : 0 ≤ T) (hf : ContinuousOn f (Icc (-T) 0)) (hr : 0 < r₀)
    {R U : ℝ} (hR : 1 ≤ R) (hU : U ≤ R)
    (hu : ‖f (-T)‖ ≤ U * ‖iota F 1 (f (-T))‖) (l k : ℝ) (i : Fin 2) :
    Real.exp (rho l T (-T)*k)*val i (f (-T)) ≤ R*(r₀*fv l T k r₀ f) := by
  have hr' := zero_le_one.trans hR
  have hv : val i (f (-T)) ≤ R * weightedNorm (phi F) (f (-T)) :=
    (VerticalJet.norm_coord_le _ _ _ _).trans (hu.trans
      (mul_le_mul hU (GraphDuhamel.iota_le_weighted _) (norm_nonneg _) hr'))
  refine (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (energy_bound hf hr l k (left_mem_Icc.mpr (neg_nonpos.mpr hT))) hr'

end Norms

section Main

variable {F : Front} {α c R T μ L k l r₀ U A B : ℝ} {ha : 0 < α} {h1 : α < 1}
  {f N : ℝ → Jet (both F) 1} {z : ℝ → ℂ}

/-- The last two inequalities of (st:lin1) with the undifferentiated
constant forcing kept at order zero. The input bound on f(-T) holds
both when the initial value vanishes and when it is the growing mode. -/
theorem split (hc : 0 < c) (hR : 1 ≤ R) (hT : 1 ≤ T)
    (hm : 0 < μ) (hi : T*μ = 1) (hT' : cost c R ≤ T) (hsq : cost c R ≤ L^2)
    (hlo : c ≤ l) (hhi : l ≤ R) (hr : 0 < r₀)
    (hG : |FrozenKernel.g α * Real.sqrt 2| ≤ R) (hC : |GraphFront.cost F 1 ha h1 1| ≤ R)
    (hU : U ≤ R) (g : Graph ha h1 k (-T) (fun _ => l) (fun _ => 0) f N z)
    (hu : ‖f (-T)‖ ≤ U * ‖iota F 1 (f (-T))‖)
    (h0 : 0 ≤ A) (h1' : 0 ≤ B)
    (hN : ∀ t ∈ Icc (-T) 0,
      Real.exp (rho l T t*k)*(val 0 (N t) + min 1 k*‖z t‖) ≤ r₀^2*(μ^3)⁻¹*A)
    (hN' : ∀ t ∈ Icc (-T) 0,
      Real.exp (rho l T t*k)*val 1 (N t) ≤ r₀^2*(μ^5)⁻¹*B) :
    fi l T k r₀ μ 0 f ≤ μ*fv l T k r₀ f + cost c R*T*r₀*A ∧
    fi l T k r₀ μ 1 f ≤ L^2*μ*(fv l T k r₀ f + fi l T k r₀ μ 0 f) + cost c R*T*r₀*B := by
  let w : Scale c R T μ L := ⟨hc,hR,hT,hm,hi,hT',hsq⟩
  have ht := w.time_pos
  have ha' : -T ∈ Icc (-T) (0:ℝ) := left_mem_Icc.mpr (neg_nonpos.mpr ht.le)
  have : Nonempty (Icc (-T) (0:ℝ)) := ⟨⟨-T,ha'⟩⟩
  have hf : ContinuousOn f (Icc (-T) 0) := g.solution.continuousOn
  have hv := fv_nonneg ht.le hf hr l k
  have hw := fi_nonneg ht.le hf hr hm l k 0
  have hu' := initial ht.le hf hr hR hU hu l k
  have hρ (s t : ℝ) (hts : t ∈ Icc (-T) s) :
      c/(32*T)*(s-t) ≤ rho l T t - rho l T s := by
    rw [FirstAnalytic.slope]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hlo (by positivity))
      (sub_nonneg.mpr hts.2)
  constructor
  · apply ciSup_le
    intro s
    have hb := g.zero_piece (ρ := rho l T) (q := fun _ => min 1 k) ha' s.property
      (show 0 < c/(32*T) by positivity) (hρ s) hR hG (fun _ _ => hhi)
      (fun _ _ => scalar_weight hR hhi g.pos)
      (mul_nonneg hr.le hv) (show 0 ≤ r₀^2*(μ^3)⁻¹*A by positivity)
      (fun _ ht => energy_bound hf hr l k ⟨ht.1,ht.2.trans s.property.2⟩)
      (fun _ ht => hN _ ⟨ht.1,ht.2.trans s.property.2⟩)
    refine divide_zero w hr hv h0 (w.growth s.property.2 (by norm_num : 2 ≤ 3)) ?_
    refine hb.trans (add_le_add (hu' 0) ?_)
    rw [← mul_assoc]
  · apply ciSup_le
    intro s
    have hb := g.first_piece (ρ := rho l T) ha' s.property
      (show 0 < c/(32*T) by positivity) (hρ s) hR hC (fun _ _ => hhi)
      (fun _ _ => by simpa using hR)
      (show 0 ≤ r₀*(μ^3)⁻¹*fi l T k r₀ μ 0 f by positivity)
      (show 0 ≤ r₀^2*(μ^5)⁻¹*B by positivity)
      (fun _ ht => value_bound hf hr hm l k 0 ⟨ht.1,ht.2.trans s.property.2⟩)
      (fun _ ht => hN' _ ⟨ht.1,ht.2.trans s.property.2⟩)
    refine divide_first w hr hv hw h1' (w.growth s.property.2 le_rfl) ?_
    refine hb.trans (add_le_add (hu' 1) ?_)
    rw [← mul_assoc]

end Main

section Uniform
open Filter

/-- The constant in (st:lin1) is selected before L, k, the amplitude
and the source. Here K is the critical frequency and U is the fixed
graph bound furnished by the eigenvector estimate. -/
theorem uniform {F : Front} {α K : ℝ} (ha : 0 < α) (h1 : α < 1) (hK : 0 < K) (U : ℝ) :
    ∃ C > 0, ∀ᶠ L : ℝ in atTop,
      let T := L^40
      let μ := (L^40)⁻¹
      ∀ l ∈ Icc (3/4*K) K, ∀ k r₀ A B : ℝ, 0 < r₀ →
      ∀ f N : ℝ → Jet (both F) 1, ∀ z : ℝ → ℂ,
      Graph ha h1 k (-T) (fun _ => l) (fun _ => 0) f N z →
      ‖f (-T)‖ ≤ U * ‖iota F 1 (f (-T))‖ → 0 ≤ A → 0 ≤ B →
      (∀ t ∈ Icc (-T) 0, Real.exp (rho l T t*k)*(val 0 (N t) + min 1 k*‖z t‖) ≤
        r₀^2*(μ^3)⁻¹*A) →
      (∀ t ∈ Icc (-T) 0, Real.exp (rho l T t*k)*val 1 (N t) ≤ r₀^2*(μ^5)⁻¹*B) →
      fi l T k r₀ μ 0 f ≤ μ*fv l T k r₀ f + C*T*r₀*A ∧
      fi l T k r₀ μ 1 f ≤ L^2*μ*(fv l T k r₀ f + fi l T k r₀ μ 0 f) + C*T*r₀*B := by
  let c := 3/4*K
  let R := max (max 1 K)
    (max U (max |FrozenKernel.g α * Real.sqrt 2| |GraphFront.cost F 1 ha h1 1|))
  have hc : 0 < c := by unfold c; positivity
  have hR : 1 ≤ R := (le_max_left ..).trans (le_max_left ..)
  have hRK : K ≤ R := (le_max_right ..).trans (le_max_left ..)
  have hU : U ≤ R := (le_max_left ..).trans (le_max_right ..)
  have hG : |FrozenKernel.g α * Real.sqrt 2| ≤ R :=
    ((le_max_left ..).trans (le_max_right ..)).trans (le_max_right ..)
  have hC : |GraphFront.cost F 1 ha h1 1| ≤ R :=
    ((le_max_right ..).trans (le_max_right ..)).trans (le_max_right ..)
  refine ⟨cost c R,?_,?_⟩
  · have := zero_lt_one.trans_le hR
    unfold cost
    positivity
  filter_upwards [eventually_ge_atTop (max 1 (cost c R))] with L hL
  have w := large hc hR hL
  intro T μ l hl k r₀ A B hr f N z g hu h0 h1' hN hN'
  exact split hc hR w.time w.pos w.inverse w.bound w.square hl.1 (hl.2.trans hRK) hr
    hG hC hU g hu h0 h1' hN hN'

end Uniform

section Signs

open StripLinearHigh (reflect)
variable {F : Front} {l T k r₀ μ : ℝ} {f : ℝ → Jet (both F) 1}

/-- The radius and velocity scale depend on the absolute frequency,
so reflection preserves all three seminorms. -/
theorem fv_reflect : fv l T k r₀ (reflect f) = fv l T k r₀ f := by
  simp only [fv,reflect,StripLinearHigh.norm_jet]

theorem fi_reflect {i : Fin 2} :
    fi l T k r₀ μ i (reflect f) = fi l T k r₀ μ i f := by
  simp only [fi,reflect,val,GraphNegative.coord_jet,norm_star]

theorem fv_zero (hT : 0 ≤ T) :
    fv l T k r₀ (0 : ℝ → Jet (both F) 1) = 0 := by
  have : Nonempty (Icc (-T) (0:ℝ)) := ⟨⟨0,neg_nonpos.mpr hT,le_rfl⟩⟩
  simp [fv, GraphEnergy.iota_norm]

theorem fi_zero (hT : 0 ≤ T) (i : Fin 2) :
    fi l T k r₀ μ i (0 : ℝ → Jet (both F) 1) = 0 := by
  have : Nonempty (Icc (-T) (0:ℝ)) := ⟨⟨0,neg_nonpos.mpr hT,le_rfl⟩⟩
  simp [fi,val]

end Signs

end Gsqg.FirstLinearSplit

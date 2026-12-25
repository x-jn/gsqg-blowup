module

public import Gsqg.ExteriorPotential
public import Gsqg.ComparisonAssembly
public import Gsqg.StripTrace
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

@[expose] public section

/-!
# The stream function of the projected field (Remark 6.14)

The jet at the boundary is differentiated within the closed square.
The Euclidean norm on field values gives the factor 3 in the potential
estimate even though the spatial box uses the maximum norm.
-/

noncomputable section

namespace Gsqg.TruncationRemark

open Set Metric Module Filter Real
open Compactness StripProjection ExteriorPotential
open scoped ContDiff Topology

set_option maxRecDepth 16000
set_option maxHeartbeats 600000

variable {α D C d R : ℝ} (q : Class α D C d R)

theorem simply_connected (hR : 0 < R) : SimplyConnectedSpace (box R) := by
  let : ContractibleSpace (box R) :=
    (convex_closedBall _ _).contractibleSpace ⟨0,zero_mem hR⟩
  infer_instance

/-- The normalization and the two components of the prescribed velocity. -/
def Normalized (ψ : Field) : Prop :=
  ψ 0 = 0 ∧ DifferentiableOn ℝ ψ (box R) ∧
  ∀ z ∈ box R, (-fderivWithin ℝ ψ (box R) z (0,1),
    fderivWithin ℝ ψ (box R) z (1,0)) = coord q [] z

theorem normalized (hR : 0 < R) : Normalized q (primitive q) := by
  refine ⟨by simp [formula], (primitive_smooth q hR).differentiableOn (by simp), ?_⟩
  intro z hz
  rw [(primitive_deriv q hR z hz).fderivWithin (unique_box hR z hz)]
  simp [form]

/-- Uniqueness is on the box, with no constraint on representatives outside. -/
theorem unique (hR : 0 < R) {ψ : Field} (h : Normalized q ψ) :
    EqOn ψ (primitive q) (box R) := by
  have h' := normalized q hR
  refine (convex_closedBall _ _).eqOn_of_fderivWithin_eq h.2.1 h'.2.1
    (unique_box hR) ?_ (zero_mem hR) (h.1.trans h'.1.symm)
  intro z hz
  have he := (h.2.2 z hz).trans (h'.2.2 z hz).symm
  have hv : fderivWithin ℝ ψ (box R) z (0,1) =
      fderivWithin ℝ (primitive q) (box R) z (0,1) :=
    neg_injective (congrArg Prod.fst he)
  have hu : fderivWithin ℝ ψ (box R) z (1,0) =
      fderivWithin ℝ (primitive q) (box R) z (1,0) := congrArg Prod.snd he
  apply ContinuousLinearMap.ext
  intro w
  have hw : w = w.1 • (show Point from (1,0)) + w.2 • (show Point from (0,1)) := by ext <;> simp
  rw [hw,map_add,map_add,map_smul,map_smul,map_smul,map_smul,hv,hu]

private theorem determinant (hR : 0 < R) {z : Point} (hz : z ∈ box R) (v : Point) :
    |z.1*v.2-z.2*v.1| ≤ 3*R * Kernel.radius v := by
  have h := mem_closedBall_zero_iff.mp hz
  have h₁ := (norm_fst_le z).trans h
  have h₂ := (norm_snd_le z).trans h
  rw [Real.norm_eq_abs] at h₁ h₂
  have h₃ : z.1^2 + z.2^2 ≤ (3*R)^2 := by
    have h₄ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
    have h₅ := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
    rw [sq_abs] at h₄ h₅
    nlinarith [sq_nonneg R]
  have hr : 0 ≤ Kernel.radius v := Real.sqrt_nonneg _
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 3*R*Kernel.radius v)).mp
  rw [sq_abs,mul_pow,Kernel.radius,Real.sq_sqrt (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₃ (by positivity))
  nlinarith only [sq_nonneg (z.1*v.1+z.2*v.2)]

theorem size (hR : 0 < R) {z : Point} (hz : z ∈ box R) :
    |primitive q z| ≤ 3*R*C*D^(-α/2) := by
  rw [formula,← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := 3*R*fieldBounds α D C d 0) ?_).trans ?_
  · intro t ht
    have ht' := uIoc_subset_uIcc ht
    rw [uIcc_of_le zero_le_one] at ht'
    have htz : t • z ∈ box R := by
      simpa [AffineMap.lineMap_apply] using
        (convex_closedBall _ _).lineMap_mem (zero_mem hR) hz ht'
    rw [Real.norm_eq_abs]
    exact (determinant hR hz _).trans <|
      mul_le_mul_of_nonneg_left (coord_bound q [] _ htz) (by positivity)
  · simp [fieldBounds]
    exact le_of_eq (by ring)

/-- Coordinate derivatives in any order, taken from within the box. -/
def partialBox (R : ℝ) : List (Fin 2) → Field → Field
  | [], ψ => ψ
  | i :: w, ψ => fun z => fderivWithin ℝ (partialBox R w ψ) (box R) z (Basis.finTwoProd ℝ i)

private theorem component (hR : 0 < R) {ψ : Field} (L : Point →L[ℝ] ℝ)
    (h : EqOn ψ (L ∘ coord q []) (box R)) (w : List (Fin 2)) :
    EqOn (partialBox R w ψ) (L ∘ coord q (w.map axis)) (box R) := by
  induction w with
  | nil => exact h
  | cons i w ih =>
    intro z hz
    have hd := L.hasFDerivAt.comp_hasFDerivWithinAt z
      (((coord_smooth hR q (w.map axis)).differentiableOn (by simp)) z hz).hasFDerivWithinAt
    simp only [partialBox]
    rw [fderivWithin_congr ih (ih hz),hd.fderivWithin (unique_box hR z hz),
      ContinuousLinearMap.comp_apply,coord_derivative hR q _ z hz]
    fin_cases i <;> simp [axis]

private theorem split (w : List (Fin 2)) (i : Fin 2) (ψ : Field) :
    partialBox R (w ++ [i]) ψ = partialBox R w (partialBox R [i] ψ) := by
  induction w with
  | nil => rfl
  | cons j w ih => simp only [List.cons_append,partialBox,ih]

theorem positive_order (hR : 0 < R) (w : List (Fin 2)) (hw : 0 < w.length)
    {z : Point} (hz : z ∈ box R) :
    |partialBox R w (primitive q) z| ≤ fieldBounds α D C d (w.length - 1) := by
  induction w using List.reverseRecOn with
  | nil => simp at hw
  | append_singleton w i _ =>
    let L := (ContinuousLinearMap.apply ℝ ℝ (Basis.finTwoProd ℝ i)).comp rotate
    have h : EqOn (partialBox R [i] (primitive q)) (L ∘ coord q []) (box R) := by
      intro y hy
      simp only [partialBox]
      rw [(primitive_deriv q hR y hy).fderivWithin (unique_box hR y hy)]
      rfl
    have hL (v : Point) : |L v| ≤ Kernel.radius v := by
      fin_cases i
      · simpa [L] using (norm_snd_le v).trans (Kernel.norm_le_radius v)
      · simpa [L] using (norm_fst_le v).trans (Kernel.norm_le_radius v)
    rw [split,(component q hR L h w hz),Function.comp_apply]
    exact (hL _).trans (by simpa using coord_bound q (w.map axis) z hz)

/-- A common bound of type (H3), including order zero. -/
theorem all_orders (hR : 0 < R) (hd : 0 < d) (hdr : d ≤ R)
    (hD : 0 < D) (hC : 1 ≤ C) (w : List (Fin 2)) {z : Point} (hz : z ∈ box R) :
    |partialBox R w (primitive q) z| ≤ 3*R * fieldBounds α D C d w.length := by
  have hcp := zero_lt_one.trans_le hC
  cases w with
  | nil =>
    refine (size q hR hz).trans_eq ?_
    simp [fieldBounds]
    ring
  | cons i w =>
    refine (positive_order q hR (i :: w) (by simp) hz).trans ?_
    rw [List.length_cons,Nat.add_sub_cancel,fieldBounds,fieldBounds]
    have hc : C^(w.length+1) ≤ C^(w.length+1+1) :=
      pow_le_pow_right₀ hC (Nat.le_succ _)
    have hf : (w.length.factorial : ℝ) ≤ (w.length+1).factorial := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ _)
    have hr : d ≤ 3*R := by linarith
    calc
      _ = d * (D^(-α/2)*C^(w.length+1)*(w.length.factorial:ℝ)^2 / d^(w.length+1)) := by
        rw [pow_succ d]
        field_simp
      _ ≤ _ := by gcongr

/-- The same segment integral witnesses existence, parity and uniqueness. -/
theorem stream (hR : 0 < R) :
    SimplyConnectedSpace (box R) ∧ Normalized q (primitive q) ∧
      ContDiffOn ℝ ∞ (primitive q) (box R) ∧
      (∀ z ∈ box R, primitive q (-z) = primitive q z ∧
        |primitive q z| ≤ 3*R*C*D^(-α/2)) ∧
      (∀ ψ, Normalized q ψ → EqOn ψ (primitive q) (box R)) ∧
      ∀ w : List (Fin 2), 0 < w.length → ∀ z ∈ box R,
        |partialBox R w (primitive q) z| ≤ fieldBounds α D C d (w.length-1) :=
  ⟨simply_connected hR, normalized q hR, primitive_smooth q hR,
    fun z hz => ⟨primitive_even q hR z hz, size q hR hz⟩,
    fun _ h => unique q hR h,fun w hw _ hz => positive_order q hR w hw hz⟩

/-- The whole-plane extension is obtained by cutting the scalar function.
It has zero divergence and agrees with the projected field on the strip. -/
theorem cutoff (hR : 2 ≤ R) :
    ContDiff ℝ ∞ (potential q) ∧
    (∀ z, potential q (-z) = potential q z) ∧
    (∀ z, StripTrace.Free (Kernel.velocity (potential q)) z) ∧
    (∀ z, Kernel.velocity (potential q) (-z) = -Kernel.velocity (potential q) z) ∧
    (∀ z ∉ box R, Kernel.velocity (potential q) z = 0) ∧
    ∀ z : Point, |z.1| ≤ R → |z.2| ≤ 2 → Kernel.velocity (potential q) z = coord q [] z := by
  have hr : 0 < R := by linarith
  refine ⟨potential_smooth q hr,potential_even q hr,
    fun _ => StripTrace.curl_free (potential_smooth q hr).contDiffAt,?_,?_,?_⟩
  · intro z
    have he : (fun w : Point => potential q ((-1:ℝ) • w)) = potential q := by
      funext w
      rw [neg_one_smul,potential_even q hr]
    have hd := congrArg (fun G => fderiv ℝ G z) he
    rw [fderiv_comp_smul,neg_one_smul,neg_one_smul] at hd
    have hn := congrArg Neg.neg hd
    rw [neg_neg] at hn
    ext <;> simp [Kernel.velocity,hn]
  · intro z hz
    have he := potential_vanish q hr (z := z) (fun h => hz (mem_of_mem_nhds (box_nhds h.1 h.2)))
    simp [Kernel.velocity,he.fderiv_eq]
  · rintro ⟨x,y⟩ hx hy
    change |x| ≤ R at hx
    change |y| ≤ 2 at hy
    have hd := (primitive_at q hr (x := x) (y := y) (by linarith) (by linarith)).congr_of_eventuallyEq
      (central_eq q hR hx hy)
    simp [Kernel.velocity,hd.fderiv,form]

/-- Cutting the velocity itself introduces exactly the derivative of
the cutoff along the field, which need not vanish. -/
theorem direct_cutoff {V : Point → Point} {χ : Field} {z : Point}
    (hv : StripTrace.Free V z) (hc : DifferentiableAt ℝ χ z) :
    StripTrace.Free (χ • V) z ↔ fderiv ℝ χ z (V z) = 0 := by
  have h : StripTrace.trace (fderiv ℝ (χ • V) z) = fderiv ℝ χ z (V z) := by
    rw [fderiv_smul hc hv.diff,map_add,map_smul,hv.zero,smul_zero,zero_add,StripTrace.trace_apply]
    have e : V z = (V z).1 • (show Point from (1,0)) + (V z).2 • (show Point from (0,1)) := by ext <;> simp
    conv_rhs => rw [e,map_add,map_smul,map_smul]
    simp [mul_comm]
  exact ⟨fun h' => h.symm.trans h'.zero,fun h' => ⟨hc.smul hv.diff,h.trans h'⟩⟩

section Outer
open MovingFrame StripSpace StripSource Scales AssignedExterior ComparisonAssembly

variable {a : Parameters} {b CV γ Cw : ℝ} {j : ℕ}
  {ρ : ℝ → ℝ} {M : a.space → ℝ → Mat} {F : ∀ x, Frame (b^40) (M x)}
  {G : Geometry F j C γ} {v : Family a (b^40)}

/-- The actual outer equation retains the whole projected jet and the
full plane convolution, for every physical time. The length cutoff in
the self velocity does not multiply either exterior contribution. -/
theorem outer (E : Exterior G v ρ CV Cw) (x : a.space) (W : Path)
    (t : Icc 0 (b^40)) (z : Point) :
    field E x W t z =
      coord (E.V (x,t)) [] z +
      Kernel.convolve (HeatAnalytic.plane a.α) (v.source G.m γ (x,t)) z +
      self a.α (F x) j ρ Cw W t z :=
  field_eq E x W t z

/-- The scale hypotheses for the closed-square estimate hold at all
successor stages above one common first-scale threshold. -/
theorem uniform (ha : 0 < α) (h₁ : α < 1) (hc : 1 ≤ CV) (hw : 2 ≤ Cw) :
    ∀ᶠ u : ℝ in atTop, ∀ k : ℕ,
      let r := Widths.Rb α (Scales.L u k)
      let d' := cutoffLength α u Cw k
      ∀ p : Class α (Scales.D α u k) CV d' r, Normalized p (primitive p) ∧
        (∀ (w : List (Fin 2)) z, z ∈ box r → |partialBox r w (primitive p) z| ≤
          3*r*fieldBounds α (Scales.D α u k) CV d' w.length) ∧
        (∀ z, StripTrace.Free (Kernel.velocity (potential p)) z) ∧
        ∀ z : Point, |z.1| ≤ r → |z.2| ≤ 2 → Kernel.velocity (potential p) z = coord p [] z := by
  filter_upwards [scale_choices ha h₁ (by linarith : 1 ≤ Cw+6) CV] with u h k
  intro r d' p
  obtain ⟨hr,hD,hM,hle,_⟩ := h k
  have hr' : 2 ≤ r := by
    simpa only [r, Widths.Rb, Scales.D, Scales.Q, Scales.L] using hr
  have hle' : d' ≤ r := by
    simpa only [r, d', Widths.Rb, cutoffLength, ComparisonScales.depth, Scales.D, Scales.Q,
      Scales.L] using hle
  have hpos : 0 < r := lt_of_lt_of_le (by norm_num : (0:ℝ)<2) hr'
  have hd : 0 < d' := div_pos (zero_lt_one.trans_le hD)
    (mul_pos (by norm_num) (lt_of_lt_of_le (by norm_num : (0:ℝ)<10) hM))
  have ht := cutoff p hr'
  exact ⟨normalized p hpos, fun w _ hz => all_orders p hpos hd hle'
    (zero_lt_one.trans_le hD) hc w hz,ht.2.2.1,ht.2.2.2.2.2⟩

end Outer
end Gsqg.TruncationRemark

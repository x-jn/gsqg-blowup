module

public import Gsqg.TimeChange
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Gsqg.Scales
public import Gsqg.StripProjection
public import Gsqg.GevreyBump
public import Gsqg.ExteriorSmooth
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

@[expose] public section

/-!
# The real stream function in §5.4

We work on the actual closed box of the projection in ou:map. A representative
of a jet outside that box is irrelevant. Only after multiplying by the
horizontal and vertical cutoffs do we take ordinary derivatives on the
entire plane. On |Y| ≤ 2 the vertical cutoff is identically one nearby.
-/

noncomputable section

open Set MeasureTheory Metric Filter Real
open scoped Topology ContDiff

namespace Gsqg.ExteriorPotential
open Compactness StripProjection

variable {α D C d R : ℝ}

/-- The covector dual to the velocity via J. -/
def rotate : Point →L[ℝ] Point →L[ℝ] ℝ :=
  (StrongDual.smulRightL ℝ Point ℝ (ContinuousLinearMap.fst ℝ ℝ ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ ℝ) -
    (StrongDual.smulRightL ℝ Point ℝ (ContinuousLinearMap.snd ℝ ℝ ℝ)).comp
      (ContinuousLinearMap.fst ℝ ℝ ℝ)

@[simp] theorem rotate_apply (v u : Point) : rotate v u = u.1*v.2-u.2*v.1 := rfl

theorem rotate_norm (v : Point) : ‖rotate v‖ ≤ 2*‖v‖ := by
  change ‖(ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v.2 -
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v.1‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  rw [ContinuousLinearMap.norm_smulRight_apply,ContinuousLinearMap.norm_smulRight_apply,
    two_mul]
  exact add_le_add
    ((mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ..)).trans
      (norm_snd_le v))
    ((mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ..)).trans
      (norm_fst_le v))

variable (q : Class α D C d R)

def form (x : Point) := rotate (coord q [] x)

def formDeriv (x : Point) := rotate.comp (fderivWithin ℝ (coord q []) (box R) x)

theorem form_deriv (hR : 0 < R) (x : Point) (hx : x ∈ box R) :
    HasFDerivWithinAt (form q) (formDeriv q x) (box R) x :=
  rotate.hasFDerivAt.comp_hasFDerivWithinAt x
    ((coord_smooth hR q []).differentiableOn (by simp) x hx).hasFDerivWithinAt

/-- The closed-form identity is precisely the zero divergence of the jet. -/
theorem form_closed (hR : 0 < R) (x : Point) (hx : x ∈ box R) (u v : Point) :
    formDeriv q x u v = formDeriv q x v u := by
  have hd := coord_div hR q x hx
  rw [coord_derivative hR q _ _ hx,coord_derivative hR q _ _ hx] at hd
  simp only [one_smul,zero_smul,add_zero,zero_add] at hd
  simp only [formDeriv,ContinuousLinearMap.comp_apply,rotate_apply,
    coord_derivative hR q _ _ hx,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul]
  linear_combination (v.1*u.2-u.1*v.2) * hd

/-- The primitive based at the origin. -/
def primitive (x : Point) := curveIntegral (form q) (.segment 0 x)

theorem formula (x : Point) :
    primitive q x =
      ∫ t in (0:ℝ)..1, x.1*(coord q [] (t • x)).2 - x.2*(coord q [] (t • x)).1 := by
  rw [primitive,curveIntegral_segment]
  simp [AffineMap.lineMap_apply,form]

theorem zero_mem (hR : 0 < R) : (0:Point) ∈ box R := mem_closedBall_self (by positivity)

theorem primitive_deriv (hR : 0 < R) (x : Point) (hx : x ∈ box R) :
    HasFDerivWithinAt (primitive q) (form q x) (box R) x :=
  (convex_closedBall _ _).hasFDerivWithinAt_curveIntegral_segment_of_hasFDerivWithinAt_symmetric
    (form_deriv q hR) (fun z hz u _ v _ => form_closed q hR z hz u v) (zero_mem hR) hx

theorem primitive_smooth (hR : 0 < R) : ContDiffOn ℝ ∞ (primitive q) (box R) := by
  rw [contDiffOn_infty_iff_fderivWithin (unique_box hR)]
  refine ⟨fun x hx => (primitive_deriv q hR x hx).differentiableWithinAt,?_⟩
  exact (rotate.contDiff.comp_contDiffOn (coord_smooth hR q [])).congr
    (fun x hx => (primitive_deriv q hR x hx).fderivWithin (unique_box hR x hx))

theorem primitive_even (hR : 0 < R) (x : Point) (hx : x ∈ box R) :
    primitive q (-x) = primitive q x := by
  rw [formula,formula]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  have ht' : t • x ∈ box R := by
    simpa [AffineMap.lineMap_apply] using
      (convex_closedBall _ _).lineMap_mem (zero_mem hR) hx ht
  dsimp only
  rw [smul_neg,coord_odd q _ ht']
  simp

theorem primitive_bound (hR : 0 < R) (x : Point) (hx : x ∈ box R) :
    |primitive q x| ≤ 4*R*fieldBounds α D C d 0 := by
  have h₀ : 0 ≤ fieldBounds α D C d 0 := (norm_nonneg _).trans
    ((Kernel.norm_le_radius _).trans (coord_bound q [] _ hx))
  rw [← Real.norm_eq_abs,primitive]
  calc
    _ ≤ 2*fieldBounds α D C d 0 * ‖x-0‖ := by
      apply norm_curveIntegral_segment_le
      intro z hz
      exact (rotate_norm _).trans (mul_le_mul_of_nonneg_left
        ((Kernel.norm_le_radius _).trans (coord_bound q [] z
          ((convex_closedBall _ _).segment_subset (zero_mem hR) hx hz))) (by norm_num))
    _ ≤ 2*fieldBounds α D C d 0 * (2*R) :=
      mul_le_mul_of_nonneg_left (by simpa using mem_closedBall_zero_iff.mp hx) (by positivity)
    _ = _ := by ring

section Derivatives

variable {x y : ℝ}

theorem box_nhds (hx : |x| < 2*R) (hy : |y| < 2*R) : box R ∈ 𝓝 (x,y) := by
  apply closedBall_mem_nhds_of_mem
  rw [mem_ball_zero_iff,Prod.norm_def]
  exact max_lt (by simpa using hx) (by simpa using hy)

theorem coord_at (hR : 0 < R) (w : List Bool) (hx : |x| < 2*R) (hy : |y| < 2*R) :
    HasFDerivAt (coord q w) (fderivWithin ℝ (coord q w) (box R) (x,y)) (x,y) :=
  (((coord_smooth hR q w).differentiableOn (by simp) _
    (mem_of_mem_nhds (box_nhds hx hy))).hasFDerivWithinAt).hasFDerivAt (box_nhds hx hy)

theorem coord_horizontal (hR : 0 < R) (w : List Bool) (L : Point →L[ℝ] ℝ)
    (i : ℕ) (hx : |x| < 2*R) (hy : |y| < 2*R) :
    iteratedDeriv i (fun t => L (coord q w (t,y))) x =
      L (coord q (List.replicate i false ++ w) (x,y)) := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    have he : iteratedDeriv i (fun t => L (coord q w (t,y))) =ᶠ[𝓝 x]
        fun t => L (coord q (List.replicate i false ++ w) (t,y)) :=
      (continuous_abs.continuousAt.eventually (gt_mem_nhds hx)).mono fun _ ht => ih ht
    rw [iteratedDeriv_succ,he.deriv_eq]
    have h := L.hasFDerivAt.comp (x,y)
      (coord_at q hR (List.replicate i false ++ w) hx hy)
    have hh := h.comp_hasDerivAt_of_eq x
      ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y)) rfl
    simpa [Function.comp_def,coord_derivative hR q _ _ (mem_of_mem_nhds (box_nhds hx hy)),
      List.replicate_succ] using hh.deriv

theorem coord_vertical (hR : 0 < R) (w : List Bool) (L : Point →L[ℝ] ℝ)
    (i : ℕ) (hx : |x| < 2*R) (hy : |y| < 2*R) :
    iteratedDeriv i (fun t => L (coord q w (x,t))) y =
      L (coord q (List.replicate i true ++ w) (x,y)) := by
  induction i generalizing y with
  | zero => simp
  | succ i ih =>
    have he : iteratedDeriv i (fun t => L (coord q w (x,t))) =ᶠ[𝓝 y]
        fun t => L (coord q (List.replicate i true ++ w) (x,t)) :=
      (continuous_abs.continuousAt.eventually (gt_mem_nhds hy)).mono fun _ ht => ih ht
    rw [iteratedDeriv_succ,he.deriv_eq]
    have h := L.hasFDerivAt.comp (x,y)
      (coord_at q hR (List.replicate i true ++ w) hx hy)
    have hh := h.comp_hasDerivAt_of_eq y
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y)) rfl
    simpa [Function.comp_def,coord_derivative hR q _ _ (mem_of_mem_nhds (box_nhds hx hy)),
      List.replicate_succ] using hh.deriv

theorem primitive_at (hR : 0 < R) (hx : |x| < 2*R) (hy : |y| < 2*R) :
    HasFDerivAt (primitive q) (form q (x,y)) (x,y) :=
  (primitive_deriv q hR _ (mem_of_mem_nhds (box_nhds hx hy))).hasFDerivAt (box_nhds hx hy)

theorem primitive_dx (hR : 0 < R) (hx : |x| < 2*R) (hy : |y| < 2*R) :
    deriv (fun t => primitive q (t,y)) x = (coord q [] (x,y)).2 := by
  simpa [Function.comp_def,form] using ((primitive_at q hR hx hy).comp_hasDerivAt_of_eq x
    ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y)) rfl).deriv

theorem primitive_dy (hR : 0 < R) (hx : |x| < 2*R) (hy : |y| < 2*R) :
    deriv (fun t => primitive q (x,t)) y = -(coord q [] (x,y)).1 := by
  simpa [Function.comp_def,form] using ((primitive_at q hR hx hy).comp_hasDerivAt_of_eq y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y)) rfl).deriv

def height (j : ℕ) (y x : ℝ) := iteratedDeriv j (fun v => primitive q (x,v)) y

theorem height_zero (y : ℝ) : height q 0 y = fun v => primitive q (v,y) := by
  funext x
  simp [height]

theorem height_pos (hR : 0 < R) (hx : |x| < 2*R) (hy : |y| < 2*R) (j : ℕ) :
    height q (j+1) y x = -(coord q (List.replicate j true) (x,y)).1 := by
  have he : deriv (fun v => primitive q (x,v)) =ᶠ[𝓝 y] fun v => -(coord q [] (x,v)).1 :=
    (continuous_abs.continuousAt.eventually (gt_mem_nhds hy)).mono
      fun _ ht => primitive_dy q hR hx ht
  rw [height,iteratedDeriv_succ',he.iteratedDeriv_eq,iteratedDeriv_fun_neg]
  simpa using congrArg Neg.neg
    (coord_vertical q hR [] (ContinuousLinearMap.fst ℝ ℝ ℝ) j hx hy)

theorem height_smooth (hR : 0 < R) (hx : |x| < 2*R) (hy : |y| < 2*R) (j : ℕ) :
    ContDiffAt ℝ ∞ (height q j y) x := by
  cases j with
  | zero =>
    rw [height_zero]
    have hc : ContDiffAt ℝ ∞ (fun t : ℝ => (t,y)) x := contDiffAt_id.prodMk contDiffAt_const
    have hs := ((primitive_smooth q hR).contDiffAt (box_nhds hx hy)).comp x hc
    exact hs
  | succ j =>
    have hc := (coord_smooth hR q (List.replicate j true)).contDiffAt (box_nhds hx hy)
    apply ((hc.comp x (contDiffAt_id.prodMk contDiffAt_const)).fst.neg).congr_of_eventuallyEq
    exact (continuous_abs.continuousAt.eventually (gt_mem_nhds hx)).mono
      fun _ ht => height_pos q hR ht hy j

theorem primitive_positive_order (hR : 0 < R) (hx : |x| < 2*R) (hy : |y| < 2*R)
    (i j : ℕ) (hij : 0 < i+j) :
    |iteratedDeriv i (height q j y) x| ≤ fieldBounds α D C d (i+j-1) := by
  have hm := mem_of_mem_nhds (box_nhds hx hy)
  cases j with
  | zero =>
    cases i with
    | zero => omega
    | succ i =>
      have he : deriv (fun t => primitive q (t,y)) =ᶠ[𝓝 x] fun t => (coord q [] (t,y)).2 :=
        (continuous_abs.continuousAt.eventually (gt_mem_nhds hx)).mono
          fun _ ht => primitive_dx q hR ht hy
      have hh := coord_horizontal q hR [] (ContinuousLinearMap.snd ℝ ℝ ℝ) i hx hy
      rw [List.append_nil] at hh
      change iteratedDeriv i (fun t => (coord q [] (t,y)).2) x =
        (coord q (List.replicate i false) (x,y)).2 at hh
      rw [height_zero,iteratedDeriv_succ',he.iteratedDeriv_eq,hh]
      simpa only [List.length_replicate,Real.norm_eq_abs,Nat.add_zero,Nat.add_sub_cancel] using
        (norm_snd_le _).trans ((Kernel.norm_le_radius _).trans
          (coord_bound q (List.replicate i false) _ hm))
  | succ j =>
    have he : height q (j+1) y =ᶠ[𝓝 x] fun t => -(coord q (List.replicate j true) (t,y)).1 :=
      (continuous_abs.continuousAt.eventually (gt_mem_nhds hx)).mono
        fun _ ht => height_pos q hR ht hy j
    have hh := coord_horizontal q hR (List.replicate j true) (ContinuousLinearMap.fst ℝ ℝ ℝ) i hx hy
    change iteratedDeriv i (fun t => (coord q (List.replicate j true) (t,y)).1) x =
      (coord q (List.replicate i false ++ List.replicate j true) (x,y)).1 at hh
    rw [he.iteratedDeriv_eq,iteratedDeriv_fun_neg,abs_neg,hh]
    simpa only [List.length_append,List.length_replicate,Real.norm_eq_abs,
      ← Nat.add_assoc,Nat.add_sub_cancel] using
      (norm_fst_le _).trans ((Kernel.norm_le_radius _).trans
        (coord_bound q (List.replicate i false ++ List.replicate j true) _ hm))

end Derivatives

section DerivativeBounds
variable {x y : ℝ}

theorem primitive_bound_all (hR : 0 < R) (hd : 0 < d) (hdR : d ≤ R)
    (hD : 0 < D) (hC : 1 ≤ C) (hx : |x| < 2*R) (hy : |y| < 2*R) (i j : ℕ) :
    |iteratedDeriv i (height q j y) x| ≤
      4 * C * (R * D^(-α/2)) * (C/d)^(i+j) * ((i+j).factorial : ℝ)^2 := by
  have hC₀ := zero_lt_one.trans_le hC
  rcases eq_zero_or_pos (i+j) with h|h
  · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp h
    simp only [height,iteratedDeriv_zero,zero_add,pow_zero,mul_one,
      Nat.factorial_zero,Nat.cast_one,one_pow]
    exact (primitive_bound q hR _ (mem_of_mem_nhds (box_nhds hx hy))).trans_eq
      (by simp [fieldBounds]; ring)
  refine (primitive_positive_order q hR hx hy i j h).trans ?_
  generalize hn : i+j = n
  rw [hn] at h
  have hfac : ((n-1).factorial : ℝ) ≤ n.factorial := by
    exact_mod_cast Nat.factorial_le (Nat.sub_le n 1)
  rw [fieldBounds,Nat.sub_add_cancel h,div_pow]
  calc
    _ = d * D^(-α/2) * C^n / d^n * ((n-1).factorial : ℝ)^2 := by
      conv_rhs => rw [show d^n = d^(n-1) * d by rw [← pow_succ,Nat.sub_add_cancel h]]
      field_simp
    _ ≤ (4*C*R) * D^(-α/2) * C^n / d^n * (n.factorial : ℝ)^2 := by
      have : d ≤ 4*C*R := hdR.trans (le_mul_of_one_le_left hR.le (by linarith))
      gcongr
    _ = _ := by ring

/-- Absorb the fixed Gevrey constant of the spatial cutoff and the
binomial sum, retaining the total-order factorial. -/
def constant (C : ℝ) : ℝ := 4 * GevreyBump.K * C

theorem const_ge (hC : 1 ≤ C) : 1 ≤ constant C := by
  have hK : 1 ≤ GevreyBump.K := by unfold GevreyBump.K; linarith [GevreyBump.B_one]
  unfold constant
  nlinarith

theorem horizontal_bound (hR : 0 < R) (hd : 0 < d) (hdR : d ≤ R) (hC : 1 ≤ C)
    (n : ℕ) (x : ℝ) :
    |iteratedDeriv n (GevreyBump.exterior R) x| ≤
      GevreyBump.K * (constant C / 2 / d)^n * (n.factorial : ℝ)^2 := by
  have hk := GevreyBump.K_pos
  have hc := zero_lt_one.trans_le (const_ge hC)
  have h₀ : GevreyBump.K ≤ constant C / 2 := by unfold constant; nlinarith
  refine ((GevreyBump.exterior_properties hR).2.2.2.2.2 n x).trans ?_
  rw [pow_succ,div_pow]
  calc
    _ ≤ ((constant C / 2)^n * GevreyBump.K) * (n.factorial : ℝ)^2 / d^n := by gcongr
    _ = _ := by ring

theorem product_bound (hR : 0 < R) (hd : 0 < d) (hdR : d ≤ R)
    (hD : 0 < D) (hC : 1 ≤ C) (hx : |x| < 2*R) (hy : |y| < 2*R) (i j : ℕ) :
    |iteratedDeriv i (fun t => GevreyBump.exterior R t * height q j y t) x| ≤
      constant C * (R * D^(-α/2)) * (constant C/d)^(i+j) *
        ((i+j).factorial : ℝ)^2 := by
  have hρ : ContDiffAt ℝ i (GevreyBump.exterior R) x :=
    ((GevreyBump.exterior_properties hR).1.of_le (by simp)).contDiffAt
  have hp : ContDiffAt ℝ i (height q j y) x := (height_smooth q hR hx hy j).of_le (by simp)
  rw [iteratedDeriv_fun_mul hρ hp]
  have hk := GevreyBump.K_pos
  have hC₀ := zero_lt_one.trans_le hC
  have hK : 1 ≤ GevreyBump.K := by unfold GevreyBump.K; linarith [GevreyBump.B_one]
  have hc₀ := zero_lt_one.trans_le (const_ge hC)
  have hC₁ : C ≤ constant C / 2 := by unfold constant; nlinarith
  let W := constant C * (R * D^(-α/2)) * (constant C/2/d)^(i+j) * ((i+j).factorial : ℝ)^2
  have hw : 0 ≤ W := by unfold W; positivity
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ Finset.range (i+1), (i.choose n : ℝ) * W := by
      apply Finset.sum_le_sum
      intro n hn
      have hn₁ : n ≤ i := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
      have hf : (n.factorial : ℝ) * (i-n+j).factorial ≤ (i+j).factorial := by
        rw [show i-n+j = i+j-n by omega]
        exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos (i+j))
          (Nat.factorial_mul_factorial_dvd_factorial (show n ≤ i+j by omega))
      simp only [abs_mul,Nat.abs_cast]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left (horizontal_bound hR hd hdR hC n x)
        (Nat.cast_nonneg _)) (primitive_bound_all q hR hd hdR hD hC hx hy (i-n) j)
        (abs_nonneg _) (by positivity)).trans ?_
      calc
        _ ≤ (i.choose n : ℝ) *
            (GevreyBump.K*(constant C/2/d)^n*(n.factorial : ℝ)^2) *
            (4*C*(R*D^(-α/2))*(constant C/2/d)^(i-n+j)*((i-n+j).factorial : ℝ)^2) := by
              gcongr
        _ = (i.choose n : ℝ) * (constant C * (R * D^(-α/2)) *
            ((constant C/2/d)^n * (constant C/2/d)^(i-n+j)) *
            ((n.factorial : ℝ) * (i-n+j).factorial)^2) := by unfold constant; ring
        _ ≤ _ := by
          rw [← pow_add,show n+(i-n+j) = i+j by omega]
          unfold W
          gcongr
    _ ≤ _ := by
      rw [← Finset.sum_mul,show (∑ n ∈ Finset.range (i+1), (i.choose n : ℝ)) = 2^i from
        by exact_mod_cast Nat.sum_range_choose i]
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
        (Nat.le_add_right i j)) hw).trans_eq ?_
      unfold W
      rw [show constant C/d = 2*(constant C/2/d) by ring,mul_pow]
      ring

end DerivativeBounds

section Cutoff

variable {x y : ℝ}

/-- An auxiliary vertical cutoff avoids any choice of smooth extension
of the field outside the domain of the projection. -/
def potential (x : Point) :=
  GevreyBump.exterior R x.1 * GevreyBump.exterior R x.2 * primitive q x

theorem potential_zero (hR : 0 < R) {z : Point}
    (hz : 7/4*R ≤ |z.1| ∨ 7/4*R ≤ |z.2|) : potential q z = 0 := by
  have h := (GevreyBump.exterior_properties hR).2.2.2.2.1
  cases hz with
  | inl h₁ => simp [potential,h _ h₁]
  | inr h₂ => simp [potential,h _ h₂]

theorem potential_vanish (hR : 0 < R) {z : Point}
    (hz : ¬ (|z.1| < 2*R ∧ |z.2| < 2*R)) :
    potential q =ᶠ[𝓝 z] fun _ => 0 := by
  by_cases h : |z.1| < 2*R
  · have h₂ : 7/4*R < |z.2| := by
      have h' : 2*R ≤ |z.2| := le_of_not_gt (fun h₂ => hz ⟨h,h₂⟩)
      linarith
    filter_upwards [continuous_snd.abs.continuousAt.eventually (lt_mem_nhds h₂)] with u hu
    exact potential_zero q hR (Or.inr hu.le)
  · have h₁ : 7/4*R < |z.1| := by linarith
    filter_upwards [continuous_fst.abs.continuousAt.eventually (lt_mem_nhds h₁)] with u hu
    exact potential_zero q hR (Or.inl hu.le)

theorem potential_smooth (hR : 0 < R) : ContDiff ℝ ∞ (potential q) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases h : |z.1| < 2*R ∧ |z.2| < 2*R
  · have hc := (GevreyBump.exterior_properties hR).1
    exact (((hc.comp contDiff_fst).mul (hc.comp contDiff_snd)).contDiffAt).mul
      ((primitive_smooth q hR).contDiffAt (box_nhds h.1 h.2))
  · exact contDiffAt_const.congr_of_eventuallyEq (potential_vanish q hR h)

theorem potential_even (hR : 0 < R) (z : Point) : potential q (-z) = potential q z := by
  by_cases h : |z.1| < 2*R ∧ |z.2| < 2*R
  · have hm : z ∈ box R := mem_of_mem_nhds (box_nhds h.1 h.2)
    simp [potential,primitive_even q hR z hm,(GevreyBump.exterior_properties hR).2.1]
  · rw [(potential_vanish q hR (z := z) h).eq_of_nhds]
    exact (potential_vanish q hR (z := -z) (by simpa using h)).eq_of_nhds

theorem height_cutoff (hR : 2 ≤ R) (hy : |y| ≤ 2) (j : ℕ) (x : ℝ) :
    iteratedDeriv j (fun v => potential q (x,v)) y =
      GevreyBump.exterior R x * height q j y x := by
  have he : (fun v => potential q (x,v)) =ᶠ[𝓝 y]
      (fun v => GevreyBump.exterior R x * primitive q (x,v)) := by
    have h : |y| < 5/4*R := by linarith
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds h)] with v hv
    have hr := (GevreyBump.exterior_properties (by linarith : 0 < R)).2.2.2.1 v hv.le
    simp [potential,hr]
  rw [he.iteratedDeriv_eq,iteratedDeriv_const_mul_field]
  rfl

theorem mixed_slice {φ : Field} (h : ContDiff ℝ ∞ φ) (i j : ℕ) (x y : ℝ) :
    Partials.mixed i j φ (x,y) =
      iteratedDeriv i (fun t => iteratedDeriv j (fun v => φ (t,v)) y) x := by
  induction i generalizing x with
  | zero =>
    simpa [Partials.mixed] using (ExteriorSmooth.vertical_mixed h 0 0 j x y).symm
  | succ i ih =>
    rw [iteratedDeriv_succ,← funext ih]
    rw [(Partials.hasDerivAt_coord_zero (Partials.smooth_mixed h i j) (x,y)).deriv,
      Partials.coord_first_mixed]

theorem mixed_cutoff (hR : 2 ≤ R) (hy : |y| ≤ 2) (i j : ℕ) (x : ℝ) :
    Partials.mixed i j (potential q) (x,y) =
      iteratedDeriv i (fun t => GevreyBump.exterior R t * height q j y t) x := by
  rw [mixed_slice (potential_smooth q (by linarith))]
  simp_rw [height_cutoff q hR hy]

theorem gevrey (hR : 2 ≤ R) (hd : 0 < d) (hdR : d ≤ R)
    (hD : 0 < D) (hC : 1 ≤ C) :
    ExteriorSmooth.Potential (constant C) (R*D^(-α/2)) d R (potential q) := by
  have hr : 0 < R := by linarith
  refine ⟨potential_smooth q hr,fun x y hx _ => potential_zero q hr (Or.inl ?_),?_⟩
  · change 7/4*R ≤ |x|
    linarith
  intro i j x y hy
  rw [mixed_cutoff q hR hy]
  by_cases hx : |x| < 2*R
  · exact product_bound q hr hd hdR hD hC hx (by linarith) i j
  · have h : 7/4*R < |x| := by linarith
    have he : (fun t => GevreyBump.exterior R t * height q j y t) =ᶠ[𝓝 x]
        (fun _ => (0:ℝ)) := by
      filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds h)] with v hv
      rw [(GevreyBump.exterior_properties hr).2.2.2.2.1 _ hv.le,zero_mul]
    have hc := zero_lt_one.trans_le (const_ge hC)
    rw [he.iteratedDeriv_eq]
    simp
    positivity

theorem central_eq (hR : 2 ≤ R) (hx : |x| ≤ R) (hy : |y| ≤ 2) :
    potential q =ᶠ[𝓝 (x,y)] primitive q := by
  have h₁ : |x| < 5/4*R := by linarith
  have h₂ : |y| < 5/4*R := by linarith
  have hr := (GevreyBump.exterior_properties (by linarith : 0 < R)).2.2.2.1
  filter_upwards [continuous_fst.abs.continuousAt.eventually (gt_mem_nhds h₁),
    continuous_snd.abs.continuousAt.eventually (gt_mem_nhds h₂)] with z h₃ h₄
  simp [potential,hr _ h₃.le,hr _ h₄.le]

theorem recover (hR : 2 ≤ R) (hx : |x| ≤ R) (hy : |y| ≤ 2) :
    Partials.mixed 1 0 (potential q) (x,y) = (coord q [] (x,y)).2 ∧
    Partials.mixed 0 1 (potential q) (x,y) = -(coord q [] (x,y)).1 := by
  have h₁ : |x| < 2*R := by linarith
  have h₂ : |y| < 2*R := by linarith
  have h := (primitive_at q (by linarith) h₁ h₂).congr_of_eventuallyEq (central_eq q hR hx hy)
  simp [Partials.mixed,Partials.coord,h.fderiv,form]

end Cutoff

section Approximation

open ExteriorSmooth
open scoped ComplexConjugate

variable {M : ℝ}

/-- The actual H3 input gives a continuous family of jets in the data
topology of the projection. This pointwise continuity is enough for the
Fourier integrals thanks to the common support and the derivative bounds. -/
theorem coord_continuous (w : List Bool) {z : Point} (hz : z ∈ box R) :
    Continuous (fun p : Class α D C d R => coord p w z) := by
  simp only [coord,rep_of_mem _ hz]
  exact decode.continuous.comp
    (((continuous_apply w).comp continuous_subtypeVal).eval_const (⟨z,hz⟩ : box R))

set_option maxHeartbeats 800000 in
theorem primitive_continuous (hR : 0 < R) {z : Point} (hz : z ∈ box R) :
    Continuous (fun p : Class α D C d R => primitive p z) := by
  let F := fun (p : Class α D C d R) (t : ℝ) => form p (t • z) z
  have he : (fun p : Class α D C d R => primitive p z) =
      (fun p => ∫ t in (0:ℝ)..1, F p t) := funext fun p => formula p z
  rw [he]
  have hm : MapsTo (fun t : ℝ => t • z) (Icc 0 1) (box R) := by
    intro t ht
    simpa [AffineMap.lineMap_apply] using
      (convex_closedBall _ _).lineMap_mem (zero_mem hR) hz ht
  refine intervalIntegral.continuous_of_dominated_interval (F := F)
    (bound := fun _ => 2*fieldBounds α D C d 0 * ‖z‖) ?_ ?_ intervalIntegrable_const ?_
  · intro p
    have h : ContinuousOn (fun t : ℝ => coord p [] (t • z)) (Icc 0 1) :=
      (coord_smooth hR p []).continuousOn.comp
        (continuous_id.smul continuous_const).continuousOn hm
    have h' : ContinuousOn (F p) (Icc 0 1) :=
      (rotate.continuous.comp_continuousOn h).clm_apply continuousOn_const
    rw [uIoc_of_le zero_le_one]
    exact (h'.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · intro p
    filter_upwards with t
    rw [uIoc_of_le zero_le_one]
    intro ht
    exact ((form p (t • z)).le_opNorm z).trans (mul_le_mul_of_nonneg_right
      ((rotate_norm _).trans (mul_le_mul_of_nonneg_left ((Kernel.norm_le_radius _).trans
        (coord_bound p [] _ (hm (Ioc_subset_Icc_self ht)))) (by norm_num))) (norm_nonneg _))
  · filter_upwards with t
    rw [uIoc_of_le zero_le_one]
    intro ht
    exact (rotate.continuous.comp (coord_continuous [] (hm (Ioc_subset_Icc_self ht)))).clm_apply
      continuous_const

theorem jets_continuous (hR : 2 ≤ R) (j : ℕ) (x : ℝ) :
    Continuous (fun p : Class α D C d R => evalJets (potential p) j x) := by
  have hr : 0 < R := by linarith
  have hy : |(0:ℝ)| < 2*R := by simpa using (show 0 < 2*R by positivity)
  change Continuous (fun p : Class α D C d R =>
    Complex.ofReal (iteratedDeriv j (fun v => potential p (x,v)) (0:ℝ)))
  simp_rw [height_cutoff _ hR (by norm_num : |(0:ℝ)| ≤ 2)]
  by_cases hx : |x| < 2*R
  · have hm := mem_of_mem_nhds (box_nhds hx hy)
    have hh : Continuous (fun p : Class α D C d R => height p j 0 x) := by
      cases j with
      | zero =>
        simp_rw [height_zero]
        exact primitive_continuous hr hm
      | succ j =>
        simp_rw [height_pos _ hr hx hy]
        exact (coord_continuous (List.replicate j true) hm).fst.neg
    exact (continuous_const.mul hh).ofReal
  · simp only [(GevreyBump.exterior_properties hr).2.2.2.2.1 x (by linarith),zero_mul]
    exact continuous_const

theorem family {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]
    {F : P → Class α D C d R} (hF : Continuous F) (hR : 2 ≤ R)
    (hd : 0 < d) (hdR : d ≤ R) (hD : 0 < D) (hC : 1 ≤ C)
    {N : ℕ} (hN : 3 ≤ N) :
    Family (constant C) (R*D^(-α/2)) d R N (fun t => evalJets (potential (F t))) := by
  have hr : 0 < R := by linarith
  exact ⟨fun t => (gevrey (F t) hR hd hdR hD hC).data hr
    (zero_le_one.trans (const_ge hC)) (by positivity) hd hN,
      fun j _ x => (jets_continuous hR j x).comp hF⟩

def projected (q : Class α D C d R) (M x : ℝ) :=
  sharp (order M) (window (bandwidth (constant C) M D)) (evalJets (potential q)) x

theorem real_and_even (hR : 2 ≤ R) (hC : 1 ≤ C) (hD : 0 < D) (hM : 1 ≤ M) (x y : ℝ) :
    conj (projected q M x y) = projected q M x y ∧
    projected q M (-x) (-y) = projected q M x y := by
  have hc := zero_lt_one.trans_le (const_ge hC)
  have hm := zero_lt_one.trans_le hM
  have hb : 0 < bandwidth (constant C) M D := by unfold bandwidth; positivity
  exact real_even (φ := fun x y => potential q (x,y))
    (fun x y => potential_even q (by linarith) (x,y)) (window_cut hb) _ _ _

/-- The two components of V₀ − J∇Ψ₀♯, with V₀ the projected real velocity
and q_* and Ξ chosen exactly as in the text. -/
theorem velocity_error {q : Class α D C (D/(100*M)) R}
    (hR : 2 ≤ R) (hD : 1 ≤ D) (hC : 1 ≤ C) (hM : 1 ≤ M) (ha : 0 < α)
    (hdR : D/(100*M) ≤ R) (hr : R ≤ Real.exp (M/2))
    (hc : Real.exp 2*constant C*(1+8*π) ≤ Real.exp M)
    (hΞ : 2*bandwidth (constant C) M D ≤ 1)
    {x y : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ 3/2) :
    ‖((coord q [] (x,y)).1:ℂ) +
        deriv (fun v : ℝ => projected q M x v) y‖ ≤ Real.exp (-3*M) ∧
    ‖((coord q [] (x,y)).2:ℂ) -
        deriv (fun t => projected q M t y) x‖ ≤ Real.exp (-3*M) := by
  have hr' : 0 < R := by linarith
  have hc' := zero_lt_one.trans_le (const_ge hC)
  have hd := zero_lt_one.trans_le hD
  have hm := zero_lt_one.trans_le hM
  have hy' : |y| ≤ 2 := by linarith
  have hb : R*D^(-α/2) ≤ R :=
    mul_le_of_le_one_right hr'.le (Real.rpow_le_one_of_one_le_of_nonpos hD (by linarith))
  have h := (gevrey q hR (by positivity) hdR hd hC).velocity_error_floor hM hc' hd hr'
    (by positivity) hb hr hc hΞ x hy'
  obtain ⟨h₁,h₂⟩ := recover q hR hx hy'
  dsimp only at h
  rw [h₁,h₂,Complex.ofReal_neg,show ∀ a b : ℂ, -a-b = -(a+b) by intros; ring,norm_neg] at h
  exact h.symm

end Approximation

section ScaleChoices
open ExteriorSmooth

/-- Any fixed constant is paid by one power of Q, uniformly over all
subsequent strips. -/
theorem large (A : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ j : ℕ, A ≤ Gsqg.Scales.Q b (j+1) := by
  filter_upwards [Gsqg.Scales.transport_scales A] with b hb j
  exact (hb j).2.2.2.trans
    (Real.rpow_le_self_of_one_le (Gsqg.Scales.one_le_Q _ _) (by norm_num))

/-- The size conditions for the real approximation and all the frequency
estimates hold simultaneously for all subsequent strips. To use arbitrary
preceding scale l one can take b = l and j = 0. -/
theorem scale_choices {A : ℝ} (ha : 0 < α) (ha' : α < 1) (hA : 1 ≤ A) (C : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ j : ℕ,
      let Q := Gsqg.Scales.Q b (j+1)
      let M := Q ^ A
      let D := Gsqg.Scales.D α b j
      let R := D * Q ^ 1000
      2 ≤ R ∧ 1 ≤ D ∧ 10 ≤ M ∧ D/(100*M) ≤ R ∧ R ≤ Real.exp (M/2) ∧
        Real.exp 2*constant C*(1+8*π) ≤ Real.exp M ∧
        2*bandwidth (constant C) M D ≤ 1 := by
  obtain ⟨B, hB, hh⟩ := Gsqg.Scales.comparison (N := 1) (by norm_num : (0:ℝ)<1/2)
    (zero_lt_one.trans_le hA)
  filter_upwards [eventually_ge_atTop B,large (2:ℝ),large (10:ℝ),
    large (Real.exp 2*constant C*(1+8*π)),large (2*(Real.exp 2*40000*constant C)),
    Gsqg.Scales.Q_le_D ha (by norm_num : (0:ℝ)<1) (1+A*3),
    Gsqg.Scales.Q_le_D (by norm_num : (0:ℝ)<50) (by norm_num : (0:ℝ)<1) 1000]
    with b hb hq₂ hq₁₀ hp hc hu hv j
  let Q := Gsqg.Scales.Q b (j+1)
  let M := Q ^ A
  let D := Gsqg.Scales.D α b j
  let l := Gsqg.Scales.L b j
  have hd : 1 ≤ D := Real.one_le_exp (by positivity)
  have hd' := zero_lt_one.trans_le hd
  have hq : 1 ≤ Q := Gsqg.Scales.one_le_Q _ _
  have hq' := zero_lt_one.trans_le hq
  have hqM : Q ≤ M := Real.self_le_rpow_of_one_le hq hA
  have hM : 1 ≤ M := hq.trans hqM
  have hM' := zero_lt_one.trans_le hM
  have hqP : Q ≤ Q^1000 := le_self_pow₀ hq (by norm_num)
  have hr : Q^1000 ≤ D * Q^1000 := le_mul_of_one_le_left (by positivity) hd
  refine ⟨(hq₂ j).trans (hqP.trans hr),hd,(hq₁₀ j).trans hqM,?_,?_,?_,?_⟩
  · exact (div_le_self hd'.le (show 1 ≤ 100*M by linarith)).trans
      (le_mul_of_one_le_right hd'.le (hq.trans hqP))
  · have hl : 1 ≤ l := (hB.trans hb).trans (Gsqg.Scales.initial_le_L (hB.trans hb) j)
    have hls : √l ≤ l := by
      nlinarith [Real.sq_sqrt (zero_le_one.trans hl),sq_nonneg (√l-1)]
    have hM₂ : l ≤ M/2 := by
      have h := (hh b hb j).2.2.2
      rw [Real.rpow_one,one_mul] at h
      exact (Gsqg.Scales.L_le_succ (hB.trans hb) j).trans
        (h.trans_eq (by unfold M Q; ring))
    have hD₁ : D ≤ Real.exp (√l/2) := by
      apply Real.exp_le_exp.mpr
      change α/100 * √l ≤ _
      nlinarith [Real.sqrt_nonneg l]
    have hD₂ : Q^1000 ≤ Real.exp (√l/2) := by
      specialize hv j
      rw [show (1000:ℝ) = ((1000:ℕ):ℝ) by norm_num,Real.rpow_natCast,
        Real.rpow_one,Gsqg.Scales.D,show (50:ℝ)/100 = 1/2 by norm_num,one_div,inv_mul_eq_div] at hv
      exact hv
    exact (mul_le_mul hD₁ hD₂ (by positivity) (Real.exp_pos _).le).trans (by
      rw [← Real.exp_add,add_halves]
      exact Real.exp_le_exp.mpr (hls.trans hM₂))
  · exact ((hp j).trans hqM).trans (by linarith [Real.add_one_le_exp M])
  · specialize hu j
    rw [Real.rpow_add hq',Real.rpow_one,Real.rpow_mul hq'.le,
      show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast,Real.rpow_one] at hu
    rw [bandwidth,← mul_div_assoc,div_le_iff₀ hd',one_mul,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (hc j) (by positivity : 0 ≤ M^3)).trans hu

end ScaleChoices

section RealVelocity

open ExteriorSmooth

variable {M : ℝ}

/-- The real field synthesized from the Fourier polynomial. -/
def projectedReal (M : ℝ) (z : Point) := (projected q M z.1 z.2).re

def velocity (M : ℝ) (z : Point) : Point :=
  (-deriv (fun y => projectedReal q M (z.1,y)) z.2,
    deriv (fun x => projectedReal q M (x,z.2)) z.1)

theorem velocity_eq {q : Class α D C d R}
    (hR : 2 ≤ R) (hd : 0 < d) (hdR : d ≤ R) (hD : 0 < D)
    (hC : 1 ≤ C) (hM : 1 ≤ M) (x y : ℝ) :
    velocity q M (x,y) =
      (-(deriv (fun v : ℝ => projected q M x v) y).re,
        (deriv (fun v => projected q M v y) x).re) := by
  have hr : 0 < R := by linarith
  have hc := zero_lt_one.trans_le (const_ge hC)
  have hm := zero_lt_one.trans_le hM
  have hχ := window_cut (show 0 < bandwidth (constant C) M D by unfold bandwidth; positivity)
  have hG := (gevrey q hR hd hdR hD hC).data hr hc.le (by positivity) hd (order_bounds hM).1
  have hy : DifferentiableAt ℝ (fun v : ℝ => projected q M x v) y :=
    (series_deriv (order M)
      (fun j => low (window (bandwidth (constant C) M D)) (evalJets (potential q) j) x)
      (y:ℂ)).comp_ofReal.differentiableAt
  have hx : DifferentiableAt ℝ (fun v => projected q M v y) x := by
    unfold projected sharp series
    refine DifferentiableAt.fun_sum fun j hj => ?_
    exact (low_deriv hχ (hG.slice _ (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) x).differentiableAt.const_mul _
  exact Prod.ext
    (congrArg Neg.neg (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hy.hasDerivAt).deriv)
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hx.hasDerivAt).deriv

/-- Lemma 5.4(a) in the Euclidean norm. Evaluate the exponential error
estimate with M + 1, leaving a factor for passage from scalar components. -/
theorem velocity_euclidean {q : Class α D C (D/(100*M)) R}
    (hR : 2 ≤ R) (hD : 1 ≤ D) (hC : 1 ≤ C) (hM : 10 ≤ M) (ha : 0 < α)
    (hdR : D/(100*M) ≤ R) (hr : R ≤ Real.exp (M/2))
    (hc : Real.exp 2*constant C*(1+8*π) ≤ Real.exp M)
    (hΞ : 2*bandwidth (constant C) M D ≤ 1)
    {x y : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ 3/2) :
    Kernel.radius (coord q [] (x,y) - velocity q M (x,y)) ≤ Real.exp (-3*M) := by
  have hr' : 0 < R := by linarith
  have hc' := zero_lt_one.trans_le (const_ge hC)
  have hd := zero_lt_one.trans_le hD
  have hm : 1 ≤ M := by linarith
  have hm' := zero_lt_one.trans_le hm
  have hy' : |y| ≤ 2 := by linarith
  have hb : R*D^(-α/2) ≤ R :=
    mul_le_of_le_one_right hr'.le (Real.rpow_le_one_of_one_le_of_nonpos hD (by linarith))
  have hs := scales_of_choice hm hc' hd hΞ
  have hp := pre_factor hm hc' (by positivity) hb hr hc
  have hn : 9*(M+1) ≤ (order M:ℝ) := by
    unfold order
    linarith [Nat.lt_floor_add_one (10*M)]
  have h := (gevrey q hR (by positivity) hdR hd hC).velocity_error hr' hc'.le
    (by positivity) (by positivity) (order_bounds hm).1 hs (window_cut hs.pos)
    x hy' hn (hp.trans (Real.exp_le_exp.mpr (by linarith)))
  obtain ⟨h₁,h₂⟩ := recover q hR hx hy'
  rw [h₁,h₂,Complex.ofReal_neg,show ∀ a b : ℂ, -a-b = -(a+b) by intros; ring,norm_neg] at h
  rw [velocity_eq hR (by positivity) hdR hd hC hm x y]
  refine (Kernel.radius_le _).trans ?_
  calc
    _ ≤ 2*Real.exp (-3*(M+1)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [Prod.norm_def]
      apply max_le
      · simpa only [Prod.fst_sub,sub_neg_eq_add,Real.norm_eq_abs,Complex.add_re,
          Complex.ofReal_re,projected] using (Complex.abs_re_le_norm _).trans h.2
      · simpa only [Prod.snd_sub,Real.norm_eq_abs,Complex.sub_re,
          Complex.ofReal_re,projected] using (Complex.abs_re_le_norm _).trans h.1
    _ ≤ Real.exp 3 * Real.exp (-3*(M+1)) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 3]) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end RealVelocity

open scoped ComplexConjugate

/-- Lemma 5.4(a), with no scale assumptions beyond the original hypotheses.
All later strips use the same lower threshold for b. -/
theorem part_a {A : ℝ} (ha : 0 < α) (ha' : α < 1) (hA : 1 ≤ A) (hC : 1 ≤ C) :
    ∀ᶠ b : ℝ in atTop, ∀ j : ℕ,
      let Q := Gsqg.Scales.Q b (j+1)
      let M := Q ^ A
      let D := Gsqg.Scales.D α b j
      let R := D * Q ^ 1000
      ∀ p : Class α D C (D/(100*M)) R,
        (∀ x y : ℝ, conj (projected p M x y) = projected p M x y ∧
          projected p M (-x) (-y) = projected p M x y) ∧
        (∀ x y : ℝ, |x| ≤ R → |y| ≤ 3/2 →
          Kernel.radius (coord p [] (x,y) - velocity p M (x,y)) ≤ Real.exp (-3*M)) := by
  filter_upwards [scale_choices ha ha' hA C] with b h j
  obtain ⟨hR,hD,hM,hdR,hr,hc,hΞ⟩ := h j
  dsimp only
  intro p
  refine ⟨real_and_even p hR hC (zero_lt_one.trans_le hD)
    (le_trans (by norm_num : (1:ℝ) ≤ 10) hM),?_⟩
  exact fun _ _ hx hy => velocity_euclidean hR hD hC hM ha hdR hr hc hΞ hx hy

section VelocityDerivatives

open ExteriorSmooth Partials
variable {χ : ℝ → ℝ} {G : Jets} {B Ξ : ℝ} {N : ℕ}

theorem low_smooth {g : ℝ → ℂ} (hχ : Cut Ξ χ) (hg : Slice R g) :
    ContDiff ℝ ∞ (low χ g) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing g with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x => (low_deriv hχ hg x).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun x => (low_deriv hχ hg x).differentiableAt,by simp,?_⟩
    rw [show deriv (low χ g) = low χ (deriv g) from funext fun x => (low_deriv hχ hg x).deriv]
    exact ih hg.derivative

theorem real_iter {f : ℝ → ℂ} (h : ContDiff ℝ ∞ f) (i : ℕ) (x : ℝ) :
    iteratedDeriv i (fun t => (f t).re) x = (iteratedDeriv i f x).re := by
  induction i generalizing f with
  | zero => simp
  | succ i ih =>
    have he : deriv (fun t => (f t).re) = fun t => (deriv f t).re := by
      funext t
      exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
        (h.differentiable (by simp) t).hasDerivAt).deriv
    rw [iteratedDeriv_succ',iteratedDeriv_succ',he]
    exact ih (contDiff_infty_iff_deriv.mp h).2

theorem smooth_sharp (hG : Data C B d R N G) (hχ : Cut Ξ χ) :
    ContDiff ℝ ∞ (fun z : Point => sharp N χ G z.1 z.2) := by
  unfold sharp series
  have hc : ContDiff ℝ ∞ (fun z : Point => (z.2:ℂ)) := Complex.ofRealCLM.contDiff.comp contDiff_snd
  refine ContDiff.sum fun j hj => ?_
  exact ((hc.pow j).div_const _).mul
    ((low_smooth hχ (hG.slice j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))).comp contDiff_fst)

theorem mixed_re {f : Point → ℂ} (h : ContDiff ℝ ∞ f) (i j : ℕ) (x y : ℝ)
    (hh : ContDiff ℝ ∞ (fun t => iteratedDeriv j (fun w => f (t,w)) y)) :
    mixed i j (fun z => (f z).re) (x,y) =
      (iteratedDeriv i (fun t => iteratedDeriv j (fun w => f (t,w)) y) x).re := by
  have hφ : ContDiff ℝ ∞ (fun z => (f z).re) := Complex.reCLM.contDiff.comp h
  have he : (fun t => iteratedDeriv j (fun w => (f (t,w)).re) y) =
      (fun t => (iteratedDeriv j (fun w => f (t,w)) y).re) := by
    funext t
    have hu : ContDiff ℝ ∞ (fun w : ℝ => (t,w)) := contDiff_const.prodMk contDiff_id
    exact real_iter (h.comp hu) j y
  rw [mixed_slice hφ,he,real_iter hh]

theorem vertical_sharp_smooth (hG : Data C B d R N G) (hχ : Cut Ξ χ) (j : ℕ) (y : ℝ) :
    ContDiff ℝ ∞ (fun t => iteratedDeriv j (fun w : ℝ => sharp N χ G t w) y) := by
  simp_rw [sharp,series_iter,series]
  refine ContDiff.sum fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  exact contDiff_const.mul (low_smooth hχ (hG.slice (k+j) (by omega)))

theorem real_mixed_bound (hG : Data C B d R N G) (hχ : Cut Ξ χ)
    (hs : ExteriorSmooth.Scales C d Ξ N) {i j : ℕ} (hij : 0 < i+j)
    (x : ℝ) {y : ℝ} (hy : |y| ≤ 2) :
    |mixed i j (fun z : Point => (sharp N χ G z.1 z.2).re) (x,y)| ≤
      4*Ξ*coefficient R C B d N := by
  rw [mixed_re (smooth_sharp hG hχ) i j x y (vertical_sharp_smooth hG hχ j y)]
  exact (Complex.abs_re_le_norm _).trans (hG.velocity_bound hs hχ hij x hy)

theorem mixed_horizontal {φ : Field} (h : ContDiff ℝ ∞ φ) (i j : ℕ) :
    mixed i j (Partials.coord 0 φ) = mixed (i+1) j φ := by
  induction j with
  | zero => simp [mixed,Function.iterate_succ_apply]
  | succ j ih =>
    rw [← coord_second_mixed (smooth_coord h _),ih,coord_second_mixed h]

theorem mixed_vertical (φ : Field) (i j : ℕ) :
    mixed i j (Partials.coord 1 φ) = mixed i (j+1) φ := by
  simp [mixed,Function.iterate_succ_apply]

theorem mixed_negative {φ : Field} (h : ContDiff ℝ ∞ φ) (i j : ℕ) (x y : ℝ) :
    mixed i j (-φ) (x,y) = -mixed i j φ (x,y) := by
  have hn : ContDiff ℝ ∞ (-φ) := h.neg
  rw [mixed_slice hn,mixed_slice h]
  simp only [Pi.neg_apply,iteratedDeriv_fun_neg]

variable {M : ℝ}

theorem smooth_real (hR : 2 ≤ R) (hd : 0 < d) (hdR : d ≤ R)
    (hD : 0 < D) (hC : 1 ≤ C) (hM : 1 ≤ M) :
    ContDiff ℝ ∞ (projectedReal q M) := by
  have hr : 0 < R := by linarith
  have hc := zero_lt_one.trans_le (const_ge hC)
  have hm := zero_lt_one.trans_le hM
  have hχ := window_cut (show 0 < bandwidth (constant C) M D by unfold bandwidth; positivity)
  have hG := (gevrey q hR hd hdR hD hC).data hr hc.le (by positivity) hd (order_bounds hM).1
  exact Complex.reCLM.contDiff.comp (smooth_sharp hG hχ)

theorem velocity_derivatives {q : Class α D C (D/(100*M)) R}
    (hR : 2 ≤ R) (hD : 0 < D) (hC : 1 ≤ C) (hM : 1 ≤ M)
    (hdR : D/(100*M) ≤ R) (hΞ : 2*bandwidth (constant C) M D ≤ 1)
    (i j : ℕ) (x : ℝ) {y : ℝ} (hy : |y| ≤ 2) :
    Kernel.radius (mixed i j (fun z => (velocity q M z).1) (x,y),
                   mixed i j (fun z => (velocity q M z).2) (x,y)) ≤
      8*bandwidth (constant C) M D *
        coefficient R (constant C) (R*D^(-α/2)) (D/(100*M)) (order M) := by
  have hr : 0 < R := by linarith
  have hc := zero_lt_one.trans_le (const_ge hC)
  have hm := zero_lt_one.trans_le hM
  have hd : 0 < D/(100*M) := by positivity
  have hs := scales_of_choice hM hc hD hΞ
  have hG := (gevrey q hR hd hdR hD hC).data hr hc.le (by positivity) hd (order_bounds hM).1
  have hf := smooth_real q hR hd hdR hD hC hM
  have h₁ : (fun z => (velocity q M z).1) = -Partials.coord 1 (projectedReal q M) := by
    rw [coord_one hf]; rfl
  have h₂ : (fun z => (velocity q M z).2) = Partials.coord 0 (projectedReal q M) := by
    rw [coord_zero hf]; rfl
  rw [h₁,h₂,mixed_negative (smooth_coord hf _),mixed_vertical,mixed_horizontal hf]
  refine (Kernel.radius_le _).trans ?_
  rw [Prod.norm_def, Real.norm_eq_abs,Real.norm_eq_abs,abs_neg,
    show (8:ℝ) = 2*4 by norm_num,mul_assoc 2,mul_assoc 2]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact max_le (real_mixed_bound hG (window_cut hs.pos) hs (i := i) (j := j+1) (by omega) x hy)
    (real_mixed_bound hG (window_cut hs.pos) hs (i := i+1) (j := j) (by omega) x hy)

end VelocityDerivatives

section Quantitative
open ExteriorSmooth

/-- A single exponent pays for the frequency bound, the physical velocity
derivatives and the integrated time supremum. -/
def exponent (A : ℝ) := 6*A + 2003

def pointCost (C : ℝ) := 160000 * Real.exp 2 * C^2
def globalCost (C : ℝ) := 153600000000 * Real.exp 2 ^ 2 * C^3

variable {A Q M P U L : ℝ}

theorem point_loss (hD : 0 < D) (hP : 0 < P) (hM : 1 ≤ M) (hC : 0 < C)
    (hU : 0 ≤ U) :
    2*coefficient (D*P) C (D*P*U) (D/(100*M)) (order M) ≤
      pointCost C * M^3 * P * (D*P) * U := by
  have hm := zero_lt_one.trans_le hM
  calc
    _ = 1600 * Real.exp 2 * C^2 * M * (order M:ℝ)^2 * P * (D*P) * U := by
      unfold coefficient ratio
      field_simp
      ring
    _ ≤ 1600 * Real.exp 2 * C^2 * M * (10*M)^2 * P * (D*P) * U := by
      have := (order_bounds hM).2.2
      gcongr
    _ = _ := by unfold pointCost; ring

theorem full_loss (hD : 0 < D) (hP : 0 < P) (hM : 1 ≤ M) (hC : 0 < C)
    (hU : 0 ≤ U) :
    12*(4*bandwidth C M D * coefficient (D*P) C (D*P*U) (D/(100*M)) (order M)) ≤
      globalCost C * M^6 * P^2 * U := by
  have hm := zero_lt_one.trans_le hM
  rw [scale_cost hD P U hM]
  calc
    _ ≤ 12 * (128000000 * Real.exp 2 ^ 2 * C^3 * M^4 * (10*M)^2 * P^2 * U) := by
      have := (order_bounds hM).2.2
      gcongr
    _ = _ := by unfold globalCost; ring

theorem polynomial_loss (hQ : 1 ≤ Q) :
    Q*(Q^A)^6 * ((Q^1000)^2) * Q^2 = Q^exponent A := by
  have hq := zero_lt_one.trans_le hQ
  rw [← pow_mul,← Real.rpow_natCast (Q^A),← Real.rpow_mul hq.le,
    ← Real.rpow_natCast Q (1000*2),← Real.rpow_natCast Q 2]
  conv_lhs => lhs; lhs; lhs; rw [← Real.rpow_one Q]
  rw [← Real.rpow_add hq,← Real.rpow_add hq,← Real.rpow_add hq]
  congr 1
  unfold exponent
  push_cast
  ring

theorem costs_of {E : ℝ} (hQ : 1 ≤ Q) (hp : 1 ≤ P) (hm : 1 ≤ M)
    (hC : 0 < C) (hD : 0 < D) (hU : 0 ≤ U) (hL : L ≤ Q^2)
    (h₁ : pointCost C ≤ Q) (h₂ : globalCost C ≤ Q)
    (he : Q*M^6 * P^2 * Q^2 = E) :
    let R := D*P
    let Ξ := bandwidth C M D
    let S := coefficient R C (R*U) (D/(100*M)) (order M)
    2*S ≤ E * R * U ∧ 8*Ξ*S ≤ E * U ∧ 8*Ξ*(2*S)*(1+2*L) ≤ E * U := by
  let Ξ := bandwidth C M D
  let S := coefficient (D*P) C (D*P*U) (D/(100*M)) (order M)
  have hp₀ := zero_lt_one.trans_le hp
  have hm₀ := zero_lt_one.trans_le hm
  have hq := zero_lt_one.trans_le hQ
  have hsq := one_le_pow₀ hQ (n := 2)
  have hs : 0 ≤ S := by unfold S coefficient ratio; positivity
  have hx : 0 ≤ Ξ := by unfold Ξ bandwidth; positivity
  have hfull : 12*(4*Ξ*S)*Q^2 ≤ E * U := by
    calc
      _ ≤ globalCost C * M^6 * P^2 * U * Q^2 :=
        mul_le_mul_of_nonneg_right (full_loss hD hp₀ hm hC hU) (sq_nonneg _)
      _ ≤ Q * M^6 * P^2 * U * Q^2 := by gcongr
      _ = _ := by rw [← he]; ring
  refine ⟨(point_loss hD hp₀ hm hC hU).trans ?_,le_trans ?_ hfull,le_trans ?_ hfull⟩
  · have hk : pointCost C * M^3 * P ≤ E := by
      calc
        _ ≤ Q * M^6 * P^2 := by
          have : 0 ≤ pointCost C := by unfold pointCost; positivity
          have hp' : P ≤ P^2 := le_self_pow₀ hp (by norm_num)
          gcongr
          norm_num
        _ ≤ Q * M^6 * P^2 * Q^2 := le_mul_of_one_le_right (by positivity) hsq
        _ = _ := he
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk (by positivity)) hU
  · change 8*Ξ*S ≤ _
    have hw := mul_le_mul_of_nonneg_right hsq (show 0 ≤ Ξ*S by positivity)
    linarith only [hw,mul_nonneg hx hs]
  · change 8*Ξ*(2*S)*(1+2*L) ≤ _
    have hw : 1+2*L ≤ 3*Q^2 := by linarith
    exact (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 8*Ξ*(2*S))).trans_eq (by ring)

theorem costs (hQ : 1 ≤ Q) (hA : 1 ≤ A) (hC : 0 < C) (hD : 0 < D)
    (hU : 0 ≤ U) (hL : L ≤ Q^2) (h₁ : pointCost C ≤ Q) (h₂ : globalCost C ≤ Q) :
    let M := Q ^ A
    let R := D * Q ^ 1000
    let Ξ := bandwidth C M D
    let S := coefficient R C (R*U) (D/(100*M)) (order M)
    2*S ≤ Q^exponent A * R * U ∧
    8*Ξ*S ≤ Q^exponent A * U ∧
    8*Ξ*(2*S)*(1+2*L) ≤ Q^exponent A * U := by
  exact costs_of hQ (one_le_pow₀ hQ) (hQ.trans (Real.self_le_rpow_of_one_le hQ hA))
    hC hD hU hL h₁ h₂ (polynomial_loss hQ)

end Quantitative

section ExteriorBounds

open ExteriorSmooth
variable {A Q H M : ℝ}

def density (M ξ : ℝ) :=
  sharpHat (order M) (window (bandwidth (constant C) M D))
    (evalJets (potential q)) ξ

def scaledDensity (M a : ℝ) (z : ℂ) :=
  Mixed.ofDensity (fun k => (a:ℂ) * density q M (a*k) z)

@[simp] theorem scaledDensity_atom (M a : ℝ) (z : ℂ) (n : ℤ) :
    scaledDensity q M a z n = 0 := Mixed.ofDensity_int _ n

/-- In the x = λX coordinates the ordinary Lebesgue density is converted
to a mixed density only after rescaling. In particular no discrete
coefficient survives at any integer, even if λ is irrational. -/
theorem rescale
    (hG : Data (constant C) (R*D^(-α/2)) d R (order M) (evalJets (potential q)))
    (hΞ : 0 < bandwidth (constant C) M D) {a : ℝ} (ha : 0 < a) (x : ℝ) (z : ℂ) :
    Integrable (scaledDensity q M a z) Mixed.mixed ∧
      projected q M (x/a) z =
        ∫ k, wave x k * scaledDensity q M a z k ∂Mixed.mixed := by
  have hχ := window_cut hΞ
  have h : Integrable (fun ξ => density q M ξ z) := by
    unfold density sharpHat series
    exact integrable_finsetSum _ fun j hj =>
      (cutHat_int hχ (hG.slice j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))).const_mul _
  let f := fun k => (a:ℂ) * density q M (a*k) z
  have hf : Integrable f := (h.comp_mul_left' ha.ne').const_mul _
  have he : (fun k => wave x k * scaledDensity q M a z k) =
      Mixed.ofDensity (fun k => wave x k * f k) := by
    funext k
    by_cases hk : k ∈ range Mixed.integers
    · obtain ⟨n,rfl⟩ := hk
      rw [Mixed.integers_apply,scaledDensity_atom,mul_zero,Mixed.ofDensity_int]
    · simp only [scaledDensity,Mixed.ofDensity,Mixed.assemble,dite_eq_right hk,f]
  refine ⟨Mixed.integrable_ofDensity_iff.mpr hf,?_⟩
  rw [he,Mixed.integral_ofDensity (wave_int hf x)]
  exact sharp_dilate hG hχ ha x z

/-- Frequency and physical results of st:ext(b) at a single time.
K is the bound Q^C D^(-α/2). -/
structure Bounds (M K : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ (projectedReal q M)
  synthesis : ∀ x z, projected q M x z = synth (fun ξ => density q M ξ z) x
  mixed : ∀ {a : ℝ}, 0 < a → ∀ x z, Integrable (scaledDensity q M a z) Mixed.mixed ∧
    projected q M (x/a) z = ∫ k, wave x k * scaledDensity q M a z k ∂Mixed.mixed
  polynomial : ∀ ξ, ∃ p : Polynomial ℂ, ∀ z, density q M ξ z = p.eval z
  support : ∀ ξ, 2*bandwidth (constant C) M D ≤ |ξ| →
    ∀ z, density q M ξ z = 0 ∧ deriv (density q M ξ) z = 0
  coefficients : ∀ ξ : ℝ, ∀ z : ℂ, ‖z‖ ≤ 2 →
    ‖(ξ:ℂ)*density q M ξ z‖ + ‖deriv (density q M ξ) z‖ ≤ K*R
  derivatives : ∀ i j : ℕ, ∀ x y : ℝ, |y| ≤ 3/2 →
    Kernel.radius (Partials.mixed i j (fun z => (velocity q M z).1) (x,y),
                   Partials.mixed i j (fun z => (velocity q M z).2) (x,y)) ≤ K

theorem polynomial (M ξ : ℝ) :
    ∃ p : Polynomial ℂ, ∀ z, density q M ξ z = p.eval z := by
  let a := fun j => cutHat (window (bandwidth (constant C) M D))
    (evalJets (potential q) j) ξ
  refine ⟨∑ j ∈ Finset.range (order M+1), Polynomial.X^j *
    Polynomial.C ((j.factorial : ℂ)⁻¹) * Polynomial.C (a j),?_⟩
  intro z
  change series (order M+1) a z = _
  simp [series,Polynomial.eval_finsetSum,div_eq_mul_inv]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem data (hR : 2 ≤ R) (hd : 0 < d) (hdR : d ≤ R) (hD : 0 < D)
    (hC : 1 ≤ C) (hM : 1 ≤ M) :
    Data (constant C) (R*D^(-α/2)) d R (order M) (evalJets (potential q)) := by
  have hr : 0 < R := by linarith
  exact (gevrey q hR hd hdR hD hC).data hr (zero_le_one.trans (const_ge hC))
    (by positivity) hd (order_bounds hM).1

theorem bounds {q : Class α D C (D/(100*M)) R}
    (hR : 2 ≤ R) (hD : 0 < D) (hC : 1 ≤ C) (hM : 1 ≤ M)
    (hdR : D/(100*M) ≤ R) (hΞ : 2*bandwidth (constant C) M D ≤ 1)
    {K : ℝ} (h₁ : 2*coefficient R (constant C) (R*D^(-α/2)) (D/(100*M)) (order M) ≤ K*R)
    (h₂ : 8*bandwidth (constant C) M D *
      coefficient R (constant C) (R*D^(-α/2)) (D/(100*M)) (order M) ≤ K) :
    Bounds q M K := by
  have hm := zero_lt_one.trans_le hM
  have hd : 0 < D/(100*M) := by positivity
  have hs := scales_of_choice hM (zero_lt_one.trans_le (const_ge hC)) hD hΞ
  have hG := data q hR hd hdR hD hC hM
  have hχ := window_cut hs.pos
  refine ⟨smooth_real q hR hd hdR hD hC hM,sharp_synth hG hχ,
    fun {a} ha => rescale q hG hs.pos ha,polynomial q M,
    fun _ h z => outside hχ h _ _ z,?_,?_⟩
  · intro ξ z hz
    obtain ⟨hx,hy⟩ := hG.coefficient_bounds hs hχ ξ hz
    rw [two_mul] at h₁
    exact (add_le_add hx hy).trans h₁
  · intro i j x y hy
    exact (velocity_derivatives (q := q) hR hD hC hM hdR hΞ i j x (by linarith : |y| ≤ 2)).trans h₂

abbrev Disc := ↥(closedBall (0:ℂ) 2)

def psi {I : Type*} (p : I → Class α D C d R) (a : I → ℝ) (M k : ℝ) :=
  ⨆ u : I × Disc, a u.1 * (‖((a u.1*k : ℝ):ℂ) * density (p u.1) M (a u.1*k) u.2‖ +
     ‖deriv (density (p u.1) M (a u.1*k)) u.2‖)

/-- The supremum over a product equals the nested suprema of the paper.
Its pointwise majorization applies with the coefficient and the dilation
evaluated at the same time, including at zero Lebesgue frequency. -/
theorem psi_spec {I : Type*} {p : I → Class α D C d R} {a : I → ℝ} {K U : ℝ}
    (hp : ∀ t, Bounds (p t) M K) (hU : 0 ≤ U) (ha : ∀ t, a t ≤ U) (k : ℝ) :
    let F := fun (t : I) (z : Disc) => a t *
      (‖((a t*k : ℝ):ℂ) * density (p t) M (a t*k) z‖ + ‖deriv (density (p t) M (a t*k)) z‖)
    psi p a M k = (⨆ t, ⨆ z, F t z) ∧ ∀ t z, F t z ≤ psi p a M k := by
  intro F
  have hb : BddAbove (Set.range fun u : I × Disc => F u.1 u.2) := by
    refine ⟨U*(K*R),?_⟩
    rintro _ ⟨⟨t,z⟩,rfl⟩
    exact mul_le_mul (ha t)
      ((hp t).coefficients _ z (mem_closedBall_zero_iff.mp z.property))
      (add_nonneg (norm_nonneg _) (norm_nonneg _)) hU
  exact ⟨ciSup_prod hb,fun t z => le_ciSup hb (t,z)⟩

set_option maxHeartbeats 950000 in
/-- Lemma 5.4(b). The only dilation assumption is the bound of st:t(i).
The arbitrary index I may be the entire time interval or the product of
that interval with a family of admissible data. -/
theorem part_b (ha : 0 < α) (ha' : α < 1)
    (hA : 1 ≤ A) (hC : 1 ≤ C) (hH : 0 ≤ H) :
    ∀ᶠ b : ℝ in atTop, ∀ j : ℕ,
      let Q := Gsqg.Scales.Q b (j+1)
      let M := Q ^ A
      let D := Gsqg.Scales.D α b j
      let R := D * Q ^ 1000
      let L := H * Gsqg.Scales.L b j
      let K := Q^exponent A * D^(-α/2)
      (∀ p : Class α D C (D/(100*M)) R, Bounds p M K) ∧
      (∀ (I : Type*) [Nonempty I] (p : I → Class α D C (D/(100*M)) R) (a : I → ℝ),
        (∀ t, Real.exp (-L) ≤ a t) → (∀ t, a t ≤ Real.exp L) →
        Integrable (psi p a M) ∧ (∫ k, psi p a M k) ≤ K) := by
  obtain ⟨B,hB,hb⟩ := Gsqg.Scales.comparison (N := 1) (by norm_num : (0:ℝ)<1)
    (by norm_num : (0:ℝ)<1)
  filter_upwards [scale_choices ha ha' hA C,large (pointCost (constant C)),
    large (globalCost (constant C)),large H,eventually_ge_atTop B] with b h h₁ h₂ h₃ h₄ j
  obtain ⟨hR,hD,hM,hdR,_,_,hΞ⟩ := h j
  let Q := Gsqg.Scales.Q b (j+1)
  let M := Q^A
  let D := Gsqg.Scales.D α b j
  let R := D*Q^1000
  let L := H * Gsqg.Scales.L b j
  have hb' := hB.trans h₄
  have hl := Gsqg.Scales.L_pos (zero_lt_one.trans_le hb') j
  have hL : L ≤ Q^2 := by
    have h₀ : Gsqg.Scales.L b j ≤ Q := (Gsqg.Scales.L_le_succ hb' j).trans
      (by simpa using (hb b h₄ j).1)
    rw [pow_two]
    exact mul_le_mul (h₃ j) h₀ hl.le (Gsqg.Scales.Q_pos _ _).le
  have hm : 1 ≤ M := le_trans (by norm_num : (1:ℝ) ≤ 10) hM
  have hm' := zero_lt_one.trans_le hm
  have hc := zero_lt_one.trans_le (const_ge hC)
  have hd : 0 < D := zero_lt_one.trans_le hD
  obtain ⟨hc₁,hc₂,hc₃⟩ := costs (Gsqg.Scales.one_le_Q b (j+1)) hA hc hd
    (Real.rpow_nonneg hd.le (-α/2)) hL (h₁ j) (h₂ j)
  have hs := scales_of_choice hm hc hd hΞ
  constructor
  · intro p
    exact bounds hR hd hC hm hdR hΞ (hc₁.trans_eq (mul_right_comm _ R _)) hc₂
  · intro I _ p a ha₁ ha₂
    let : Nonempty Disc := ⟨⟨0,mem_closedBall_self (by norm_num)⟩⟩
    have hG (t : I) := data (p t) hR (by positivity) hdR hd hC hm
    obtain ⟨hi,hj⟩ := psi₀ a hG (fun z : Disc => z.val)
      (fun z => mem_closedBall_zero_iff.mp z.property)
      hs (window_cut hs.pos) (show 0 ≤ L from mul_nonneg hH hl.le) ha₁ ha₂
    exact ⟨hi,hj.trans hc₃⟩

end ExteriorBounds

open MovingFrame in
set_option maxHeartbeats 950000 in
/-- The real smooth exterior field in the strip. This uses only (H3),
the size and growth clauses of (H1) and the two bounds on λ_f.
The scale threshold is chosen before T, F, the data and λ_f. -/
theorem st_ext_ab {A Cₕ lo hi : ℝ} (ha : 0 < α) (ha' : α < 1)
    (hA : 1 ≤ A) (hC : 1 ≤ C) (hH : 1 ≤ Cₕ) (hlo : 0 < lo) (hlh : lo ≤ hi) :
    ∀ᶠ l : ℝ in atTop,
      let Q := StripTimes.q l
      let M := Q ^ A
      let D := Real.exp (α/100*√l)
      let R := D * Q ^ 1000
      let K := Q^exponent A * D^(-α/2)
      ∀ f ∈ Icc lo hi, ∀ T : ℝ, 0 ≤ T → ∀ {W : ℝ → Mat} (F : Frame T W),
        F.g T ≤ Real.exp (Cₕ*l) →
        (∀ u ∈ Icc 0 T, ∀ t ∈ Icc u T, F.g u ≤ l * F.g t) →
        ∀ p : Icc (0:ℝ) T → Class α D C (D/(100*M)) R,
          let a := fun t : Icc (0:ℝ) T => TimeChange.freq f T F.g t
          (∀ t, (∀ x y : ℝ, conj (projected (p t) M x y) = projected (p t) M x y ∧
            projected (p t) M (-x) (-y) = projected (p t) M x y) ∧
            (∀ x y : ℝ, |x| ≤ R → |y| ≤ 3/2 →
              Kernel.radius (coord (p t) [] (x,y) - velocity (p t) M (x,y)) ≤ Real.exp (-3*M)) ∧
            Bounds (p t) M K) ∧
          Integrable (psi p a M) ∧ (∫ k, psi p a M k) ≤ K := by
  let H := 2 + 2*Cₕ + hi + lo⁻¹
  have hp := hlo.trans_le hlh
  have hH' : 0 ≤ H := by unfold H; positivity
  filter_upwards [part_a ha ha' hA hC,part_b ha ha' hA hC hH',
    eventually_ge_atTop 1] with l ha₀ hb₀ hl
  intro Q M D R K f hf T hT W F hR hgr p a
  let : Nonempty (Icc (0:ℝ) T) := ⟨⟨0,le_rfl,hT⟩⟩
  have he (t : Icc (0:ℝ) T) : Real.exp (-(H*l)) ≤ a t ∧ a t ≤ Real.exp (H*l) := by
    have hg := hgr 0 ⟨le_rfl,hT⟩ t t.property
    rw [F.g_zero] at hg
    rw [← neg_mul]
    exact TimeChange.freq_range hlo hf.1 hf.2 hH hl (F.positive T ⟨hT,le_rfl⟩)
      hR (F.positive _ t.property) hg (hgr _ t.property T ⟨t.property.2,le_rfl⟩)
  refine ⟨fun t => ⟨(ha₀ 0 (p t)).1,(ha₀ 0 (p t)).2,(hb₀ 0).1 (p t)⟩,?_⟩
  exact (hb₀ 0).2 _ p a (fun t => (he t).1) (fun t => (he t).2)

end Gsqg.ExteriorPotential

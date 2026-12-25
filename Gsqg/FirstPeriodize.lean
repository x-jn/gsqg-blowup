module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Gsqg.StripMap
public import Gsqg.LevelGraph

@[expose] public section

/-!
# First strip, Proposition 5.13, Step 5

In the rescaled coordinates the level integral is already periodic in X.
Only the Y coordinate needs sewing. We use overlapping charts, keeping
a neighbourhood where both descriptions vanish on either side of each
seam. The derivative formulas are valid at seam points as well.
-/

noncomputable section
open Set Real Filter
open scoped Topology ContDiff

namespace Gsqg.FirstPeriodize

open StripSpace (Parameters)

def n (z : Point) : ℤ := (StripMap.shift z).2

def offset (k : ℤ) : Point := (0,2*π*k)

def chart (δ : ℝ) (k : ℤ) (z : Point) : Point := δ⁻¹ • (z - offset k)

/-- Physical field on the plane representing the 2π-periodic torus. -/
def lift (δ : ℝ) (w : Field) (z : Point) : ℝ := w (chart δ (n z) z)

/-- The doubly periodic field before the dilation to physical space. -/
def extend (δ : ℝ) (w : Field) (z : Point) : ℝ := lift δ w (δ • z)

theorem centered (z : Point) : |z.2-2*π*n z| ≤ π :=
  abs_le.mpr ⟨(StripMap.shift_mem z).1.2,(StripMap.shift_mem z).2.2⟩

theorem gap {k m : ℤ} (h : k ≠ m) : 2*π ≤ |2*π*k - 2*π*m| := by
  have hg : (1:ℤ) ≤ |k-m| := by
    have := abs_pos.mpr (sub_ne_zero.mpr h)
    omega
  have hg' : (1:ℝ) ≤ |(k:ℝ)-m| := by exact_mod_cast hg
  rw [← mul_sub,abs_mul,abs_of_pos Real.two_pi_pos]
  exact le_mul_of_one_le_right Real.two_pi_pos.le hg'

section Vertical

variable {w : Field} {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1)
  (hw : ∀ z : Point, 6/5 ≤ |z.2| → w z = 0)
  {k : ℤ} {z : Point}

include hd in
theorem chart_abs (k : ℤ) (z : Point) : |(chart δ k z).2| = |z.2-2*π*k|/δ := by
  change |δ⁻¹ * (z.2-2*π*k)| = _
  rw [abs_mul,abs_of_pos (inv_pos.mpr hd),div_eq_inv_mul]

include hd hu hw

omit hu in
private theorem other {m : ℤ} (h : k ≠ m)
    (hx : |z.2-2*π*k| < 2*π-6/5*δ) : w (chart δ m z) = 0 := by
  apply hw
  rw [chart_abs hd,le_div_iff₀ hd]
  have hi := gap h
  rw [show 2*π*k-2*π*m = (z.2-2*π*m)-(z.2-2*π*k) by ring] at hi
  linarith [hi.trans (abs_sub _ _)]

theorem lift_chart (hx : |z.2-2*π*k| < 2*π-6/5*δ) :
    lift δ w z = w (chart δ k z) := by
  by_cases h : k = n z
  · rw [h]; rfl
  have hy := (centered z).trans_lt (show π < 2*π-6/5*δ by linarith [Real.pi_gt_three])
  rw [lift,other hd hw h hx,other hd hw (Ne.symm h) hy]

theorem lift_local (hx : |z.2-2*π*k| ≤ π) :
    lift δ w =ᶠ[𝓝 z] fun u => w (chart δ k u) := by
  have hc : Continuous (fun u : Point => |u.2-2*π*k|) := by fun_prop
  have ht := hx.trans_lt (show π < 2*π-6/5*δ by linarith [Real.pi_gt_three])
  exact (hc.continuousAt.eventually (gt_mem_nhds ht)).mono fun _ h => lift_chart hd hu hw h

theorem lift_center (hz : |z.2| ≤ π) : lift δ w z = w (δ⁻¹ • z) := by
  have hx : |z.2-2*π*(0:ℤ)| ≤ π := by simpa using hz
  have ho : offset 0 = 0 := by ext <;> simp [offset]
  simpa [chart,ho] using (lift_local hd hu hw hx).eq_of_nhds

theorem extend_center (hz : |z.2| ≤ (2*π/δ)/2) : extend δ w z = w z := by
  have hx : |(δ • z).2| ≤ π := by
    change |δ * z.2| ≤ _
    rw [abs_mul,abs_of_pos hd]
    apply (mul_le_mul_of_nonneg_left hz hd.le).trans_eq
    field_simp
  rw [extend,lift_center hd hu hw hx,inv_smul_smul₀ hd.ne']

theorem seam (hz : |z.2-2*π*k| = π) :
    lift δ w =ᶠ[𝓝 z] fun _ => 0 := by
  refine (lift_local hd hu hw hz.le).trans ?_
  have hc : Continuous (fun u : Point => |u.2-2*π*k|) := by fun_prop
  have ht : 6/5*δ < |z.2-2*π*k| := by linarith [Real.pi_gt_three]
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds ht)] with u h
  apply hw
  rw [chart_abs hd,le_div_iff₀ hd]
  exact le_of_lt h

theorem periodic (hx : ∀ X Y, w (X+2*π/δ,Y) = w (X,Y)) : Periodic (lift δ w) := by
  intro z j
  have hv : (z+lattice j).2 - 2*π*((n z+j.2:ℤ):ℝ) = z.2 - 2*π*n z := by
    simp [lattice]; ring
  have hc : |(z+lattice j).2 - 2*π*((n z+j.2:ℤ):ℝ)| ≤ π := by rw [hv]; exact centered z
  rw [(lift_local hd hu hw hc).eq_of_nhds]
  let u := chart δ (n z) z
  have hh : Function.Periodic (fun X => w (X,u.2)) (2*π/δ) := fun X => hx X _
  have hi : chart δ (n z+j.2) (z+lattice j) = (u.1+j.1 • (2*π/δ),u.2) := by
    ext <;> simp [chart,offset,lattice,u,zsmul_eq_mul,div_eq_mul_inv,hd.ne'] <;> ring
  rw [hi]
  exact hh.zsmul j.1 u.1

theorem even (he : ∀ u, w (-u) = w u) (z : Point) : lift δ w (-z) = lift δ w z := by
  have hv : |(-z).2-2*π*(-n z:ℤ)| ≤ π := by
    rw [show (-z).2-2*π*(-n z:ℤ) = -(z.2-2*π*n z) by simp; ring,abs_neg]
    exact centered z
  rw [(lift_local hd hu hw hv).eq_of_nhds]
  have hi : chart δ (-n z) (-z) = -chart δ (n z) z := by
    ext <;> simp [chart,offset]; ring
  rw [hi,he]
  rfl

theorem smooth {m : ℕ∞ω} (hs : ContDiff ℝ m w) : ContDiff ℝ m (lift δ w) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  have hc : ContDiff ℝ m (chart δ (n z)) := by unfold chart; fun_prop
  exact (hs.comp hc).contDiffAt.congr_of_eventuallyEq (lift_local hd hu hw (centered z))

theorem derivatives (m : ℕ) (hs : ContDiff ℝ m w)
    (hz : |z.2-2*π*k| ≤ π) :
    iteratedFDeriv ℝ m (lift δ w) z = (δ⁻¹)^m • iteratedFDeriv ℝ m w (chart δ k z) := by
  rw [((lift_local hd hu hw hz).iteratedFDeriv (𝕜 := ℝ) m).eq_of_nhds]
  let f : Field := fun x => w (δ⁻¹ • x)
  change iteratedFDeriv ℝ m (fun x => f (x - offset k)) z = _
  rw [iteratedFDeriv_comp_sub]
  unfold f
  rw [iteratedFDeriv_comp_const_smul _ hs]
  rfl

theorem bounds {C : ℕ → ℝ} (hs : ContDiff ℝ ∞ w)
    (hb : ∀ m z, ‖iteratedFDeriv ℝ m w z‖ ≤ C m) (m : ℕ) (z : Point) :
    ‖iteratedFDeriv ℝ m (lift δ w) z‖ ≤ (δ⁻¹)^m * C m := by
  rw [derivatives hd hu hw m (hs.of_le (by simp)) (centered z),norm_smul,
    Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (δ⁻¹)^m)]
  exact mul_le_mul_of_nonneg_left (hb _ _) (by positivity)

end Vertical

section Initial

variable {a : Parameters} {w : Field} {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1)
  (hs : ContDiff ℝ ∞ w) (hx : ∀ X Y, w (X+2*π/δ,Y) = w (X,Y))
  (he : ∀ z, w (-z) = w z)
  (hw : ∀ z, w z ∈ Icc (0:ℝ) 1 ∧ (|z.2| ≤ 3/4 → w z = 1) ∧ (6/5 ≤ |z.2| → w z = 0))

include hd hu hw in
theorem one (z : Point) (hz : |z.2| ≤ 3/4 * δ) : lift δ w z = 1 := by
  rw [lift_center hd hu (fun u => (hw u).2.2) (show |z.2| ≤ π by linarith [Real.pi_gt_three])]
  apply (hw _).2.1
  change |δ⁻¹*z.2| ≤ _
  rw [abs_mul,abs_of_pos (inv_pos.mpr hd),← div_eq_inv_mul,div_le_iff₀ hd]
  exact hz

include hd hu hw in
theorem zero (z : Point) (hc : |z.2| ≤ π) (hz : 5/4 * δ ≤ |z.2|) : lift δ w z = 0 := by
  rw [lift_center hd hu (fun u => (hw u).2.2) hc]
  apply (hw _).2.2
  change 6/5 ≤ |δ⁻¹*z.2|
  rw [abs_mul,abs_of_pos (inv_pos.mpr hd),← div_eq_inv_mul,le_div_iff₀ hd]
  linarith

include hd hu hs hx he hw

theorem result' {C : ℕ → ℝ} (hb : ∀ k z, ‖iteratedFDeriv ℝ k w z‖ ≤ C k)
    (hC : ∀ k, (δ⁻¹)^k * C k ≤ a.fixedBound 0 k) (heq : δ = a.δ) :
    StripMap.FirstResult a (lift δ w) := by
  have hz := fun u => (hw u).2.2
  subst δ
  exact ⟨⟨smooth hd hu hz hs,periodic hd hu hz hx⟩,even hd hu hz he,fun z => (hw _).1,
    one hd hu hw,fun z hc => zero hd hu hw z (abs_le.mpr ⟨hc.1.2,hc.2.2⟩),
    fun k z => (bounds hd hu hz hs hb k z).trans (hC k)⟩

theorem result (hb : ∀ k z, ‖iteratedFDeriv ℝ k w z‖ ≤ δ^k * a.fixedBound 0 k)
    (heq : δ = a.δ) : StripMap.FirstResult a (lift δ w) := by
  refine result' hd hu hs hx he hw (C := fun k => δ^k * a.fixedBound 0 k) hb ?_ heq
  intro k
  rw [← mul_assoc,← mul_pow,inv_mul_cancel₀ hd.ne',one_pow,one_mul]

end Initial

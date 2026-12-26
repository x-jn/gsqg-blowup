module

public import Gsqg.Plane.Torus.Basic
public import Gsqg.Plane.Torus.ChartBasic
public import Gsqg.Plane.Insertion.Background

/-!
# Flattening a periodic background

A single compactly supported Schwartz function agrees with the physical
background on an open neighborhood of the entire closed period cell. After
rescaling we subtract only the periodized, windowed oscillation. In every
local chart the remaining component agrees with a translate of the planar
flattened background minus its central value, so the same amplitude and
gradient estimates hold across the seams.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped ContDiff Topology Real

namespace Gsqg.Plane.Torus

open Local Insertion

variable {α ε N δ R : ℝ} {e : Bool} {F : Field} {f : Data}

private theorem truncate_background (hf : SmoothPeriodic F) (hp : Symmetry e F) :
    ∃ f : Data, Parity e f ∧ ∀ x : Point, ‖x‖ < 2 * π → f (L x) = F x := by
  let χ := Frequency.core (show 0 < 4 * π by positivity)
  let q := fun y : E => χ y * F (L.symm y)
  have hq : HasCompactSupport q := χ.hasCompactSupport.mul_right
  have hq' : ContDiff ℝ ∞ q := χ.contDiff.mul (hf.1.comp L.symm.contDiff)
  refine ⟨hq.toSchwartzMap hq', ?_, ?_⟩
  · intro he y
    change χ (-y) * F (L.symm (-y)) = χ y * F (L.symm y)
    rw [χ.neg, map_neg, hp he]
  · intro x hx
    have hχ : χ (L x) = 1 := by
      apply χ.one_of_mem_closedBall
      rw [Metric.mem_closedBall, dist_zero_right]
      change ‖L x‖ ≤ 4 * π
      linarith [Exterior.norm_L_upper x]
    change χ (L x) * F (L.symm (L x)) = F x
    rw [hχ, one_mul, L.symm_apply_apply]

private theorem window_support (α N : ℝ) (hr : 0 < R) (hd : 0 < δ) (f : Data) :
    ∀ y : E, 10 * R < ‖y‖ → flatten α N (cutoff hr) f δ y = 0 := by
  intro y hy
  rw [flatten_pos hd, window_apply, cutoff_zero hr hy.le, mul_zero]

private def remainder (α N δ : ℝ) (hr : 0 < R) (f : Data) (F : Field) (y : E) : ℝ :=
  F (δ • L.symm y) / (N * δ ^ α) -
    lift δ (flatten α N (cutoff hr) f δ) (δ • L.symm y) - F 0 / (N * δ ^ α)

private theorem remainder_chart (α : ℝ) (hr : 0 < R) (hN : 0 < N) (hd : 0 < δ)
    (hb : δ * (10*R) < 1) (hf : Periodic F)
    (hF : ∀ x : Point, ‖x‖ < 2 * π → f (L x) = F x)
    {y : E} {i : Mode} (hi : δ • L.symm y - lattice i ∈ cell) :
    remainder α N δ hr f F =ᶠ[𝓝 y]
      fun z => flatPart α N hd (cutoff hr) f (z - L (period δ i)) -
        flatPart α N hd (cutoff hr) f 0 := by
  let d := fun z : E => δ • L.symm z
  have hc : Continuous d := by unfold d; fun_prop
  have hmem : ‖d y - lattice i‖ < 2 * π := by
    have ha : ‖d y - lattice i‖ ≤ π := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_le (abs_le.mpr ⟨hi.1.1,hi.2.1⟩) (abs_le.mpr ⟨hi.1.2,hi.2.2⟩)
    linarith [Real.pi_pos]
  have hh : Continuous fun z : E => ‖d z - lattice i‖ := (hc.sub continuous_const).norm
  have hw := (lift_local (by positivity : 0 < 10*R) hd hb (window_support α N hr hd f)
    hi).comp_tendsto (hc.tendsto y)
  filter_upwards [hh.continuousAt.eventually (gt_mem_nhds hmem), hw] with z hz hwz
  let a := z - L (period δ i)
  have he : δ⁻¹ • L (d z - lattice i) = a := by
    simp only [d, a, period, map_sub, map_smul L, L.apply_symm_apply, smul_sub,
      inv_smul_smul₀ hd.ne']
  have hfz : f (δ • a) = F (d z) := by
    rw [← he, smul_inv_smul₀ hd.ne', hF _ hz]
    simpa only [sub_add_cancel] using (hf (d z - lattice i) i).symm
  have hf0 : f 0 = F 0 := by simpa using hF 0 (by rw [norm_zero]; positivity)
  change lift δ (flatten α N (cutoff hr) f δ) (d z) =
    flatten α N (cutoff hr) f δ (δ⁻¹ • L (d z - lattice i)) at hwz
  rw [he] at hwz
  change F (d z) / (N * δ ^ α) - lift δ (flatten α N (cutoff hr) f δ) (d z) -
    F 0 / (N * δ ^ α) = flatPart α N hd (cutoff hr) f a - _
  rw [hwz, flatten_pos hd, flatPart_center]
  change _ = Spatial.background α N hd f a -
    window (cutoff hr) (Spatial.background α N hd f) a - Spatial.background α N hd f 0
  rw [Spatial.background_apply α hN, Spatial.background_apply α hN, hfz, smul_zero, hf0]

private theorem remainder_component (α : ℝ) (hr : 0 < R) (hN : 0 < N) (hd : 0 < δ)
    (hd' : δ ≤ 1) (hb : δ * (10*R) < 1) (hf : Periodic F)
    (hF : ∀ x : Point, ‖x‖ < 2 * π → f (L x) = F x)
    {B : ℝ} (hp : 0 < B) (h0 : SchwartzMap.seminorm ℝ 0 0 f ≤ B)
    (hB : ∀ i ∈ Finset.Icc 1 2, SchwartzMap.seminorm ℝ 0 i f ≤ B) :
    let C := (2 + windowCost (cutoff hr) 0 1) * B
    let m := C / (N * δ ^ α)
    Component δ R m (δ * m) (remainder α N δ hr f F) := by
  let q := flatPart α N hd (cutoff hr) f
  let g := remainder α N δ hr f F
  let C := (2 + windowCost (cutoff hr) 0 1) * B
  let m := C / (N * δ ^ α)
  have hC : 0 < C := mul_pos (by linarith [windowCost_nonneg (cutoff hr) 0 1]) hp
  have hm : 0 < m := div_pos hC (by positivity)
  have hchart (y : E) := remainder_chart α hr hN hd hb hf hF
    (StripMap.shift_mem (δ • L.symm y))
  refine ⟨hm, mul_pos hd hm, ?_, ?_, ?_, ?_⟩
  · have hper := (lift_smooth (by positivity : 0 < 10 * R) hd hb
      (window_support α N hr hd f)).2
    intro y i
    simp only [remainder, period, map_add, L.symm_apply_apply, smul_add,
      smul_inv_smul₀ hd.ne', hf (δ • L.symm y) i, hper (δ • L.symm y) i]
  · intro y hy
    have hi : δ • L.symm y - lattice 0 ∈ cell := by
      rw [show lattice 0 = 0 by simp [lattice], sub_zero, TorusKernel.cell_eq,
        Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hd.le]
      refine (mul_le_mul_of_nonneg_left ((Exterior.norm_L_symm y).trans
        (hy.trans (by linarith : 5*R ≤ 10*R))) hd.le).trans ?_
      linarith [Real.pi_gt_three]
    have hz : L (period δ 0) = 0 := by simp [period, lattice]
    rw [(remainder_chart α hr hN hd hb hf hF hi).eq_of_nhds, hz, sub_zero,
      flatPart_osc, cutoff_unit hr hy, sub_self, mul_zero]
  · intro y
    rw [(hchart y).eq_of_nhds, Real.norm_eq_abs]
    exact flatPart_amplitude α hN hd hr f hp h0 _
  · have hh (y : E) : DifferentiableAt ℝ g y ∧ ‖fderiv ℝ g y‖ ≤ δ * m := by
      let a := L (period δ (StripMap.shift (δ • L.symm y)))
      have he : g =ᶠ[𝓝 y] fun z => q (z-a) - q 0 := hchart y
      have hq : DifferentiableAt ℝ (fun z => q (z-a)) y :=
        (differentiableAt_comp_sub a).mpr (q.differentiable (y-a))
      refine ⟨(hq.sub_const (q 0)).congr_of_eventuallyEq he, ?_⟩
      rw [he.fderiv_eq, fderiv_sub_const, fderiv_comp_sub]
      exact flatPart_derivative α hN hd hd' (cutoff hr) f hp hB _
    intro x y
    exact (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
      (f := g) (fun p _ => (hh p).1) (fun p _ => (hh p).2) (mem_univ y) (mem_univ x)

/-- The same physical truncation and the same constant work for every
positive speed and every length with the prescribed room in the chart.
The resulting interpolation cost is exactly C/N. -/
theorem background_uniform (α : ℝ) (hr : 0 < R)
    (hf : SmoothPeriodic F) (hp : Symmetry e F) :
    ∃ f : Data, Parity e f ∧ ∃ C : ℝ, 0 < C ∧
      ∀ N δ : ℝ, 0 < N → 0 < δ → δ ≤ 1 → δ * (10 * R) < 1 →
        let m := C / (N * δ ^ α)
        ∃ g : E → ℝ, Component δ R m (δ * m) g ∧ m^(1-α)*(δ * m)^α = C/N ∧
          ∀ y : E, F (δ • L.symm y) / (N * δ^α) =
            lift δ (flatten α N (cutoff hr) f δ) (δ • L.symm y) + g y + F 0 / (N * δ^α) := by
  obtain ⟨f,hf',hF⟩ := truncate_background hf hp
  let p := fun i => SchwartzMap.seminorm ℝ 0 i f
  have h (i : ℕ) : 0 ≤ p i := apply_nonneg _ _
  let B := (1 + p 0) + p 1 + p 2
  have hB : 0 < B := by unfold B; linarith [h 0,h 1,h 2]
  have hB0 : p 0 ≤ B := by unfold B; linarith [h 1,h 2]
  have hb : ∀ i ∈ Finset.Icc 1 2, p i ≤ B := by
    intro i hi
    obtain ⟨u,v⟩ := Finset.mem_Icc.mp hi
    interval_cases i <;> unfold B <;> linarith [h 0,h 1,h 2]
  let C := (2 + windowCost (cutoff hr) 0 1) * B
  have hC : 0 < C := mul_pos (by linarith [windowCost_nonneg (cutoff hr) 0 1]) hB
  refine ⟨f,hf',C,hC,?_⟩
  intro N δ hN hd hd' hδ
  refine ⟨remainder α N δ hr f F,
    remainder_component α hr hN hd hd' hδ hf.2 hF hB hB0 hb, strain_factor α hN hd hC, ?_⟩
  intro y
  unfold remainder
  abel

/-- Fix the physical cutoff before choosing the speed, and choose the
speed before the inner length. The plateau, interpolation bound and
decomposition all hold with the same exterior scalar. -/
theorem background (_ha : 0 < α) (_hu : α < 1) (hr : 0 < R) (he : 0 < ε)
    (hf : SmoothPeriodic F) (hp : Symmetry e F) :
    ∃ f : Data, Parity e f ∧ ∀ᶠ N : ℝ in atTop, ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ∃ g : E → ℝ, ∃ m l : ℝ, Component δ R m l g ∧ m^(1-α)*l^α ≤ ε ∧
        ∀ y : E, F (δ • L.symm y) / (N * δ^α) =
          lift δ (flatten α N (cutoff hr) f δ) (δ • L.symm y) + g y + F 0 / (N * δ^α) := by
  obtain ⟨f,hf',C,hC,H⟩ := background_uniform α hr hf hp
  refine ⟨f,hf',?_⟩
  filter_upwards [eventually_gt_atTop (C / ε)] with N hlarge
  have hN := (div_pos hC he).trans hlarge
  have hr' : 0 < 10*R := by positivity
  filter_upwards [self_mem_nhdsWithin,
    (eventually_le_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds (one_div_pos.mpr hr')).filter_mono nhdsWithin_le_nhds]
    with δ hd hd' hδ
  have hd₀ : 0 < δ := hd
  obtain ⟨g,hg,hsize,hid⟩ := H N δ hN hd₀ hd' ((lt_div_iff₀ hr').mp hδ)
  refine ⟨g,_,_,hg,hsize.trans_le ?_,hid⟩
  exact (div_le_iff₀ hN).mpr (by rw [mul_comm]; exact ((div_lt_iff₀ he).mp hlarge).le)

end Gsqg.Plane.Torus

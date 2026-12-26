module

public import Gsqg.Plane.Recovery.Old
public import Gsqg.Plane.Core.Terminal.Formula
public import Gsqg.StripTrace

/-!
# Older strips at an arbitrary material center

This file imposes no parity on the transported densities or the exterior
velocity. The physical velocity at the center is subtracted before the
affine approximation. The matrix remains the derivative of the physical
velocity at that same point. All estimates are uniform in the center.

This argument is spatial. A point of a chosen trajectory can be substituted
for the center at every time, without any estimate of its total displacement.
-/

@[expose] public section
noncomputable section

open Set Filter Real MeasureTheory
open scoped Topology ContDiff
namespace Gsqg.Plane.Recovery.Old.Centered
open MovingFrame OldStrips OldGevrey StripGevrey HeatAnalytic

variable {α γ r K A H ρ : ℝ} {c : Point} {f : Field} {U V : Point → Point}

/-- The velocity in coordinates relative to the point c. -/
def increment (c : Point) (V : Point → Point) (z : Point) := V (z+c) - V c

theorem smooth (c : Point) (hV : ContDiff ℝ ∞ V) : ContDiff ℝ ∞ (increment c V) :=
  (hV.comp (contDiff_id.add contDiff_const)).sub contDiff_const

@[simp] theorem zero (c : Point) (V : Point → Point) : increment c V 0 = 0 := by
  simp [increment]

theorem derivative (c : Point) (V : Point → Point) (x : Point) :
    fderiv ℝ (increment c V) x = fderiv ℝ V (x+c) := by
  unfold increment
  rw [fderiv_sub_const, fderiv_comp_add_right]

theorem higher (c : Point) (V : Point → Point) (n : ℕ) (x : Point) :
    iteratedFDeriv ℝ (n+1) (increment c V) x = iteratedFDeriv ℝ (n+1) V (x+c) := by
  unfold increment
  rw [iteratedFDeriv_sub_const_apply (by omega : 1 ≤ n+1), iteratedFDeriv_comp_add_right]

theorem translate (α : ℝ) (f : Field) (c : Point) :
    Local.K α (fun z => f (z+c)) = fun z => Local.K α f (z+c) :=
  funext (Local.K_translate α f c)

private theorem compact (c : Point) (hc : HasCompactSupport f) :
    HasCompactSupport (fun z => f (z+c)) :=
  hc.comp_homeomorph (Homeomorph.addRight c)

theorem matrix (ha : 0 < α) (hu : α < 1) (hr : 0 < r) (hf : Continuous f)
    (hc : HasCompactSupport f) (hb : ∀ z, f z ∈ Icc (0 : ℝ) 1)
    (hp : ∀ z, Kernel.radius z < 2*r → f (z+c) = 1) :
    fderiv ℝ (Local.K α f) c = ∫ z : Point, (f (z+c)-1) • fderiv ℝ (plane α) (0-z) := by
  have h := K_derivative ha hu hr (hf.comp (continuous_id.add continuous_const))
    (compact c hc) (fun z => hb (z+c)) hp
  change fderiv ℝ (Local.K α (fun z => f (z+c))) 0 = _ at h
  rw [translate, fderiv_comp_add_right, zero_add] at h
  exact h

/-- A common plateau about a continuous moving point suffices. The sizes
and the locations of the supports are unrestricted. -/
theorem matrix_continuous {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {f : X → Field} {c : X → Point} (ha : 0 < α) (hu : α < 1) (hr : 0 < r)
    (hc : Continuous c) (hf : Continuous f.uncurry)
    (hs : ∀ t, HasCompactSupport (f t)) (hb : ∀ t z, f t z ∈ Icc (0 : ℝ) 1)
    (hp : ∀ t z, Kernel.radius z < 2*r → f t (z+c t) = 1) :
    Continuous (fun t => fderiv ℝ (Local.K α (f t)) (c t)) := by
  let g (t : X) (z : Point) := f t (z + c t)
  have hg : Continuous g.uncurry :=
    hf.comp (continuous_fst.prodMk (continuous_snd.add (hc.comp continuous_fst)))
  apply (integral_continuous ha hu hr hg (fun t z => hb t (z+c t)) hp).congr
  intro t
  have ht : Continuous (f t) := hf.comp ((continuous_const (y := t)).prodMk continuous_id)
  exact (matrix ha hu hr ht (hs t) (hb t) (hp t)).symm

variable {n : ℕ} {R : ℕ → ℝ} {q : ℕ → Field}

/-- The whole older velocity, including the exterior term. The scalar is
the finite physical partial sum, with its original central values. -/
def velocity (α : ℝ) (n : ℕ) (m : ℕ → ℝ) (q : ℕ → Field) (V : Point → Point) :
    Point → Point :=
  Local.K α (∑ i ∈ Finset.range (n+1), m i • q i) + V

private theorem split (ha : 0 < α) (hu : α < 1) (m : ℕ → ℝ) (V : Point → Point)
    (hs : ∀ i ≤ n, ContDiff ℝ ∞ (q i)) (hc : ∀ i ≤ n, HasCompactSupport (q i)) :
    velocity α n m q V = (∑ i ∈ Finset.range (n+1), m i • Local.K α (q i)) + V := by
  let s := Finset.range (n+1)
  have hq (i : ↥s) : Local.BddInput (q i) := by
    have hi : i.val ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp i.property)
    exact Core.BddInput_of_compact (hs i hi).continuous (hc i hi)
  have h := (Core.K_finset ha hu (f := fun i : ↥s => m i • q i)
    (fun i => (hq i).smul (m i)) s.attach).2
  unfold velocity
  rw [← Finset.sum_attach s (fun i => m i • q i), h,
    ← Finset.sum_attach s (fun i => m i • Local.K α (q i))]
  exact congrArg (· + V) (Finset.sum_congr rfl fun i _ => Local.K_smul ha hu (hq i) (m i))

/-- The actual matrix at c is additive across all older waves and the
background. Neither the total velocity nor any individual wave has to
vanish there. -/
theorem velocity_matrix (ha : 0 < α) (hu : α < 1) (m : ℕ → ℝ)
    (hs : ∀ i ≤ n, ContDiff ℝ ∞ (q i)) (hc : ∀ i ≤ n, HasCompactSupport (q i))
    (hv : DifferentiableAt ℝ V c) :
    fderiv ℝ (velocity α n m q V) c = fderiv ℝ V c +
      ∑ i ∈ Finset.range (n+1), m i • fderiv ℝ (Local.K α (q i)) c := by
  have hd (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
      DifferentiableAt ℝ (m i • Local.K α (q i)) c := by
    have h := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    exact ((Core.Terminal.K_smooth ha hu (hs i h) (hc i h)).differentiable
      (by simp) c).const_smul _
  rw [split ha hu m V hs hc, fderiv_add (DifferentiableAt.sum hd) hv, add_comm, fderiv_sum hd]
  refine congrArg (fderiv ℝ V c + ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [fderiv_const_smul_field, Pi.smul_apply]

theorem velocity_matrix_integral (ha : 0 < α) (hu : α < 1) (m : ℕ → ℝ)
    (hs : ∀ i ≤ n, ContDiff ℝ ∞ (q i)) (hc : ∀ i ≤ n, HasCompactSupport (q i))
    (hv : DifferentiableAt ℝ V c) (hr : ∀ i ≤ n, 0 < R i)
    (hb : ∀ i ≤ n, ∀ z, q i z ∈ Icc (0 : ℝ) 1)
    (hp : ∀ i ≤ n, ∀ z, Kernel.radius z < 2*R i → q i (z+c) = 1) :
    fderiv ℝ (velocity α n m q V) c = fderiv ℝ V c +
      ∑ i ∈ Finset.range (n+1), m i •
        ∫ z : Point, (q i (z+c)-1) • fderiv ℝ (plane α) (0-z) := by
  rw [velocity_matrix ha hu m hs hc hv]
  refine congrArg (fderiv ℝ V c + ·) (Finset.sum_congr rfl fun i hi => ?_)
  have h := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [matrix ha hu (hr i h) (hs i h).continuous (hc i h) (hb i h) (hp i h)]

/-- Joint continuity for a fixed number of waves under a common positive
plateau radius for each wave. Among the velocity gradients only the exterior
one is assumed continuous in the parameters. -/
theorem velocity_matrix_continuous {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {q : X → ℕ → Field} {m : X → ℕ → ℝ} {V : X → Point → Point} {c : X → Point}
    (ha : 0 < α) (hu : α < 1) (hc : Continuous c)
    (hv : ∀ t, DifferentiableAt ℝ (V t) (c t))
    (hdv : Continuous (fun t => fderiv ℝ (V t) (c t)))
    (hm : ∀ i ≤ n, Continuous (fun t => m t i))
    (hq : ∀ i ≤ n, Continuous (fun p : X × Point => q p.1 i p.2))
    (hs : ∀ t, ∀ i ≤ n, ContDiff ℝ ∞ (q t i))
    (hk : ∀ t, ∀ i ≤ n, HasCompactSupport (q t i))
    (hb : ∀ t, ∀ i ≤ n, ∀ z, q t i z ∈ Icc (0 : ℝ) 1)
    (hp : ∀ i ≤ n, ∃ r : ℝ, 0 < r ∧ ∀ t z, Kernel.radius z < 2*r → q t i (z+c t) = 1) :
    Continuous (fun t => fderiv ℝ (velocity α n (m t) (q t) (V t)) (c t)) := by
  have hh : Continuous (fun t => ∑ i ∈ Finset.range (n+1),
      m t i • fderiv ℝ (Local.K α (q t i)) (c t)) := by
    refine continuous_finsetSum _ fun i hi => ?_
    have h := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    obtain ⟨r,hr,hp'⟩ := hp i h
    exact (hm i h).smul (matrix_continuous (f := fun t => q t i) ha hu hr hc (hq i h)
      (fun t => hk t i h) (fun t => hb t i h) hp')
  exact (hdv.add hh).congr fun t => (velocity_matrix ha hu (m t) (hs t) (hk t) (hv t)).symm

private theorem velocity_increment (ha : 0 < α) (hu : α < 1) (c : Point)
    (m : ℕ → ℝ) (V : Point → Point)
    (hs : ∀ i ≤ n, ContDiff ℝ ∞ (q i)) (hc : ∀ i ≤ n, HasCompactSupport (q i)) :
    increment c (velocity α n m q V) =
      (∑ i ∈ Finset.range (n+1), m i • increment c (Local.K α (q i))) + increment c V := by
  rw [split ha hu m V hs hc]
  funext z
  simp only [increment, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_sub,
    Finset.sum_sub_distrib]
  abel

/-- Specializing the finite-sum estimate to the waves alone leaves the
actual exterior velocity free of any symmetry requirement. -/
private theorem empty_background : Core.Background 1 0 1 (fun _ _ => 0) := by
  refine ⟨contDiffOn_const,?_,?_,?_,?_,?_⟩
  · intros; simp
  · intros; simp [traceless]
  · intros; simp
  · intros; simp
  · intro t ht k hk z hz
    cases k with
    | zero => omega
    | succ k => simp

theorem wave_bounds (ha : 0 < α) (hu : α < 1) (hγ : 0 < γ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {b : ℝ}, 0 < b → 8 ≤ log b →
      ∀ {n : ℕ} {m R : ℕ → ℝ} {q : ℕ → Field} {c : Point},
      (∀ i ≤ n, 0 < m i) → (∀ i ≤ n, 0 < R i) → (∀ i ≤ n, R n ≤ R i) →
      (∀ i ≤ n, m i * R i ^ (-α) ≤ 2 * γ ^ (-α) * Scales.H b i) →
      (∀ i ≤ n, ContDiff ℝ ∞ (q i)) → (∀ i ≤ n, HasCompactSupport (q i)) →
      (∀ i ≤ n, ∀ z, q i z ∈ Icc (0 : ℝ) 1) →
      (∀ i ≤ n, ∀ z, Kernel.radius z < 2*R i → q i (z+c) = 1) →
      CenterBound A (Scales.H b n) (min 1 (R n))
        (∑ i ∈ Finset.range (n+1), m i • increment c (Local.K α (q i))) := by
  obtain ⟨A,hA,hk⟩ := Old.single_bound ha hu
  refine ⟨combined α γ A 1, combined_pos α hγ hA 1,?_⟩
  intro b hb hl n m R q c hm hr ho hcost hs hc hq hp
  have hρ : 0 < min 1 (R n) := lt_min zero_lt_one (hr n le_rfl)
  have hd (i : ℕ) (hi : i ≤ n) {z : Point} (hz : ‖z‖ ≤ R i) (k : ℕ) :
      ‖iteratedFDeriv ℝ (k+1) (increment c (Local.K α (q i))) z‖ ≤
        analytic A k * R i ^ (-α) * (R i ^ k)⁻¹ := by
    have h := hk (f := fun y => q i (y+c)) (hr i hi)
      ((hs i hi).continuous.comp (continuous_id.add continuous_const))
      (compact c (hc i hi)) (fun y => hq i hi (y+c)) (hp i hi) hz k
    rw [translate, iteratedFDeriv_comp_add_right] at h
    rwa [higher]
  have h := combine (U := fun i => increment c (Local.K α (q i))) hA hγ hb hl hm hr hρ
    (min_le_left _ _) (fun i hi => (min_le_right _ _).trans (ho i hi)) hcost
    (fun i hi => smooth c (Core.Terminal.K_smooth ha hu (hs i hi) (hc i hi)))
    (fun _ _ => zero _ _) hd empty_background (left_mem_Icc.mpr zero_le_one)
    zero_le_one zero_lt_one
  simpa only [show (fun _ : Point => (0 : Point)) = 0 from rfl, add_zero] using h



/-- The analytic estimate for a general exterior velocity uses only its
positive order derivatives on the disk about c. -/
private theorem exterior_bound (hK : 0 < K) (hH : 1 ≤ H)
    (hρ : 0 < ρ) (hr : ρ ≤ 1) (hs : ContDiff ℝ ∞ V)
    (hv : ∀ z : Point, ‖z‖ ≤ 1 → ∀ j : ℕ, ‖iteratedFDeriv ℝ (j+1) V (z+c)‖ ≤
      analytic K j) : CenterBound K H ρ (increment c V) := by
  refine ⟨smooth c hs, zero _ _, ?_⟩
  intro z hz j
  rw [higher]
  have hp : 0 ≤ analytic K j := by unfold analytic; positivity
  have h₁ : 1 ≤ (ρ^j)⁻¹ := by
    simpa only [inv_one] using
      inv_anti₀ (pow_pos hρ j) (pow_le_one₀ hρ.le hr (n := j))
  refine (hv z (hz.trans hr) j).trans ?_
  rw [mul_assoc]
  exact le_mul_of_one_le_right hp (one_le_mul_of_one_le_of_one_le hH h₁)

/-- Add the exterior term after subtracting its value at the center. -/
private theorem add (hA : 0 < A) (hK : 0 < K) (hH : 0 < H) (hρ : 0 < ρ)
    (hU : CenterBound A H ρ U) (hV : CenterBound K H ρ V) :
    CenterBound (max A K * (1+2)) H ρ (U+V) := by
  refine ⟨hU.smooth.add hV.smooth,by rw [Pi.add_apply, hU.zero, hV.zero, add_zero],?_⟩
  intro z hz j
  rw [iteratedFDeriv_add_apply (hU.smooth.of_le (by simp)).contDiffAt
    (hV.smooth.of_le (by simp)).contDiffAt]
  refine ((norm_add_le _ _).trans (add_le_add (hU.spatial hz j) (hV.spatial hz j))).trans ?_
  have hm : 0 < max A K := lt_max_of_lt_left hA
  have ht := add_le_add (analytic_mono hA.le (le_max_left A K) j)
    (analytic_mono hK.le (le_max_right A K) j)
  rw [← mul_two] at ht
  rw [← add_mul, ← add_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (ht.trans (merge hm (by norm_num) j)) hH.le) (by positivity)


/-- The shift of the reference coordinates does not affect the mixed
derivatives. The doubled box contains every shifted reference box used here. -/
theorem translate_third {D d B R : ℝ} {G : Point → Point}
    (h : Third α D B d (2*R) G) {a : Point} (ha : ‖a‖ ≤ R) :
    Third α D B d R (fun z => G (z-a)) := by
  have hr := (norm_nonneg _).trans ha
  have hfit (z : Point) (hz : z ∈ Compactness.box R) : z-a ∈ Compactness.box (2*R) := by
    rw [Compactness.box, mem_closedBall_zero_iff] at hz ⊢
    linarith [norm_sub_le z a]
  have hjet (w : List (Fin 2)) :
      MixedDeriv.jet w (fun z => G (z-a)) = fun z => MixedDeriv.jet w G (z-a) := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      rw [MixedDeriv.jet_cons, ih]
      simp only [fderiv_comp_sub, MixedDeriv.jet_cons]
  refine ⟨fun z hz => ?_,fun w z hz => ?_⟩
  · exact (h.smooth _ (hfit z hz)).comp (f := fun y => y-a) z
      (contDiffAt_id.sub contDiffAt_const)
  · rw [hjet]
    exact h.bound w _ (hfit z hz)

private def chart {T t w : ℝ} {M : ℝ → Mat} (F : Frame T M)
    (hw : 0 < w) (ht : t ∈ Icc 0 T) : StripRegions.Rect Unit where
  δ := fun _ => F.δ w t
  e := fun _ => F.e t
  r := fun _ => 1
  s := fun _ => 1
  pos := fun _ => F.δ_pos hw ht
  unit := fun _ => F.unit t ht
  width_cont := continuous_const
  axis_cont := continuous_const
  r_cont := continuous_const
  s_cont := continuous_const

section Divergence

open StripTrace

theorem velocity_free (ha : 0 < α) (hu : α < 1) (m : ℕ → ℝ)
    (hs : ∀ i ≤ n, ContDiff ℝ ∞ (q i)) (hc : ∀ i ≤ n, HasCompactSupport (q i))
    (hv : ∀ y, Free V y) (x : Point) : Free (velocity α n m q V) x := by
  constructor
  · rw [split ha hu m V hs hc]
    refine (DifferentiableAt.sum (fun i hi => ?_)).add (hv x).diff
    have h := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    exact ((Core.Terminal.K_smooth ha hu (hs i h) (hc i h)).differentiable
      (by simp) x).const_smul _
  · rw [velocity_matrix ha hu m hs hc (hv x).diff, map_add, map_sum, (hv x).zero, zero_add]
    refine Finset.sum_eq_zero fun i hi => ?_
    have h := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have he : StripTrace.trace (fderiv ℝ (Local.K α (q i)) x) = 0 :=
      Core.Terminal.K_traceless ha hu (hs i h) (hc i h) x
    rw [map_smul,he,smul_zero]

/-- Subtracting the value at the true center, removing the traceless
linear part and shifting the reference coordinates all preserve zero
divergence. -/
theorem frame_free {T t w : ℝ} {M : ℝ → Mat} (F : Frame T M)
    (hw : 0 < w) (ht : t ∈ Icc 0 T) (hv : ∀ y, Free V y) (c a z : Point) :
    Free (fun Z => F.B w t (increment c V (F.A w t (Z-a)) -
      M t (F.A w t (Z-a)))) z := by
  let N := chart F hw ht
  have hi (y : Point) : Free (increment c V) y := by
    refine ⟨((hv (y+c)).diff.comp y (differentiableAt_id.add_const c)).sub_const _,?_⟩
    rw [derivative]
    exact (hv (y+c)).zero
  let G := fun y => F.B w t (increment c V (F.A w t y) - M t (F.A w t y))
  have hg (y) : Free G y := Free.pull N () y
    ((hi (N.forward () y)).sub (Free.linear (F.trace t ht)))
  change Free (fun Z => G (Z-a)) z
  refine ⟨(hg (z-a)).diff.comp (f := fun Z => Z-a) (g := G) z
    (differentiableAt_id.sub_const a),?_⟩
  rw [fderiv_comp_sub]
  exact (hg (z-a)).zero

end Divergence

/-- One scale test pays for the enlarged box in both the fit condition
and the low-order Taylor estimate. -/
private theorem doubled {R D δ : ℝ} (ha : 0 < α) (hA : 0 < A) (hH : 1 ≤ H)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hR : 1 ≤ R) (hD : 1 ≤ D)
    (hb : 4 * cost A * (H * (δ/ρ) * R^2) ≤ 1/3 * D ^ (-α/2)) :
    4 * δ * (2*R) ≤ ρ ∧
    cost A * (H * (δ/ρ) * (2*R)^2) ≤ 1/3 * D ^ (-α/2) := by
  have hk := cost_ge hA
  have hk' : 0 < cost A := by linarith
  have hh : 0 < H := zero_lt_one.trans_le hH
  have hr : 0 < R := zero_lt_one.trans_le hR
  constructor
  · apply (div_le_one hρ).mp
    calc
      _ = 4*2 * (1 * (δ/ρ) * (1*R)) := by ring
      _ ≤ 4 * cost A * (H * (δ/ρ) * R^2) := by rw [sq]; gcongr
      _ ≤ 1/3 * D ^ (-α/2) := hb
      _ ≤ 1 := by linarith [Real.rpow_le_one_of_one_le_of_nonpos hD (by linarith : -α/2 ≤ 0)]
  · exact (show _ = 4 * cost A * (H * (δ/ρ) * R^2) by ring).le.trans hb

theorem shifted (ha : 0 < α) (hu : α < 1) (hA : 0 < A) :
    ∀ᶠ b : ℝ in atTop, ∀ {n : ℕ} {T t w ρ : ℝ} {M : ℝ → Mat} {F : Frame T M}
      {W : Point → Point}, 0 < w → t ∈ Icc 0 T → 0 < ρ →
      F.δ w t / ρ ≤ exp (-(9/10)*√(Scales.L b n)) →
      CenterBound A (Scales.H b n) ρ W → M t = fderiv ℝ W 0 →
      let G := fun z => F.B w t (W (F.A w t z) - M t (F.A w t z))
      ∀ d : ℝ, 0 < d → d ≤ Scales.D α b n →
      ∀ a : Point, ‖a‖ ≤ Widths.Rb α (Scales.L b n) →
        Third α (Scales.D α b n) (base A) d (Widths.Rb α (Scales.L b n))
          (fun z => G (z-a)) := by
  filter_upwards [uniform_scale (K := 4 * cost A) (η := 1/3) ha hu (by norm_num)]
    with b hgev
  intro n T t w ρ M F W hw ht hρ hδ hW hm G d hd hdD a ha'
  have hs : ContDiff ℝ ∞ G :=
    (F.B w t).contDiff.comp ((hW.smooth.sub (M t).contDiff).comp (F.A w t).contDiff)
  let N := chart F hw ht
  obtain ⟨hR,hDR,hnum⟩ := hgev n
  have hD : 1 ≤ Scales.D α b n := Real.one_le_exp (by positivity)
  have hcost := (hnum (N.δ ()) ρ (N.pos ()) hρ ((div_le_iff₀ hρ).mp hδ)).2
  obtain ⟨hfit,hh⟩ := doubled ha hA (Scales.one_le_H b n) hρ (N.pos ()) hR hD hcost
  refine translate_third ⟨fun _ _ => hs.contDiffAt,?_⟩ ha'
  intro v x hx
  refine rescaled_bound (V := W) (M := M t) N () hA (Scales.H_pos b n)
    (by linarith only [hR]) hρ hd (by linarith only [hR,hDR,hdD]) hfit hW.smooth ?_ hh v hx
  intro y hy
  have he := hW.estimates hy
  rw [hm]
  exact ⟨he.1,he.2.2.1,he.2.2.2⟩

/-- Uniform physical and translated Gevrey estimates without symmetry.
The scale threshold is independent of the center, the frame, the shift,
the number of sources, and the value of the exterior velocity at c. -/
theorem results (ha : 0 < α) (hu : α < 1) (hK : 0 < K) (hγ : 0 < γ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ b : ℝ in atTop,
      ∀ {n : ℕ} {m R : ℕ → ℝ} {q : ℕ → Field} {c : Point} {V : Point → Point},
      (∀ i ≤ n, 0 < m i) → (∀ i ≤ n, 0 < R i) → (∀ i ≤ n, R n ≤ R i) →
      (∀ i ≤ n, m i * R i ^ (-α) ≤ 2 * γ ^ (-α) * Scales.H b i) →
      (∀ i ≤ n, ContDiff ℝ ∞ (q i)) → (∀ i ≤ n, HasCompactSupport (q i)) →
      (∀ i ≤ n, ∀ z, q i z ∈ Icc (0 : ℝ) 1) →
      (∀ i ≤ n, ∀ z, Kernel.radius z < 2*R i → q i (z+c) = 1) →
      ContDiff ℝ ∞ V →
      (∀ z : Point, ‖z‖ ≤ 1 → ∀ j : ℕ, ‖iteratedFDeriv ℝ (j+1) V (z+c)‖ ≤ analytic K j) →
      let W := velocity α n m q V
      let P := increment c W
      CenterBound A (Scales.H b n) (min 1 (R n)) P ∧
      ∀ {T t w : ℝ} {M : ℝ → Mat} {F : Frame T M}, 0 < w → t ∈ Icc 0 T →
        F.δ w t / min 1 (R n) ≤ exp (-(9/10)*√(Scales.L b n)) →
        M t = fderiv ℝ W c →
        let G := fun z => F.B w t (P (F.A w t z) - M t (F.A w t z))
        ContDiff ℝ ∞ G ∧
        (∀ z : Point, ‖z‖ ≤ Scales.Q b (n+1)^5 * outer (Scales.L b n) →
          ‖G z‖ ≤ exp (-√(Scales.L b n)/2)) ∧
        (∀ d : ℝ, 0 < d → d ≤ Scales.D α b n →
          ∀ a : Point, ‖a‖ ≤ Widths.Rb α (Scales.L b n) →
            Third α (Scales.D α b n) (base A) d (Widths.Rb α (Scales.L b n))
              (fun z => G (z-a))) := by
  obtain ⟨B,hB,hbound⟩ := wave_bounds ha hu hγ
  have hA : 0 < max B K * (1+2) := mul_pos (lt_max_of_lt_left hB) (by norm_num)
  refine ⟨_,hA,?_⟩
  filter_upwards [rescale ha hu hA, shifted ha hu hA, eventually_gt_atTop 0,
    Real.tendsto_log_atTop.eventually_ge_atTop 8] with b htrue hshift hb hl
  intro n m R q c V hm hr ho hcost hs hc hq hp hV hv W P
  have hρ : 0 < min 1 (R n) := lt_min zero_lt_one (hr n le_rfl)
  have hP : CenterBound (max B K * (1+2)) (Scales.H b n) (min 1 (R n)) P := by
    dsimp only [P,W]
    rw [velocity_increment ha hu c m V hs hc]
    exact add hB hK (Scales.H_pos b n) hρ (hbound hb hl hm hr ho hcost hs hc hq hp)
      (exterior_bound hK (Scales.one_le_H b n) hρ (min_le_left _ _) hV hv)
  refine ⟨hP,?_⟩
  intro T t w M F hw ht hgap he G
  have he' : M t = fderiv ℝ P 0 := by
    dsimp only [P]
    rw [derivative, zero_add, he]
  have h := htrue (F := F) hw ht hρ hgap hP he'
  exact ⟨h.1,h.2.1,hshift (F := F) hw ht hρ hgap hP he'⟩

end Gsqg.Plane.Recovery.Old.Centered

module

public import Gsqg.Plane.Recovery.TimeFinite
public import Gsqg.Plane.Core.General.Stage
public import Gsqg.Plane.Core.General.Packets.Waves
public import Gsqg.Plane.Core.General.Terminal.Formula
public import Gsqg.Plane.Core.General.Zoom
public import Gsqg.Plane.Core.Matrix.Recovery

/-!
# Matrix recovery with a moving origin

The material coordinates contain no parity assumptions on the flow or
on the ordinary waves. The increment in the physical law removes the
value at the origin before the waves and the remaining tail are estimated.
The observation itself uses the spatial differential of the true velocity.
-/

@[expose] public section
noncomputable section

namespace Gsqg.Plane.Recovery.Time.General

open Set Filter Scales MovingFrame
open Core (Plan relativeK)
open Core.General (Space Scene wave height rest prefixField Plateaux)

/-- Speed exterior to each of the recovered plateaux, at the cost of its own scale. -/
theorem speed {α γ : ℝ} (ha : 0 < α) (hu : α < 1) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {p : Plan} {a : StripSpace.Parameters},
      p.γ = γ → a.α = α → p.Ready a →
      ∀ (d : Scene p a) (x : Space p a) (n : ℕ) {r : ℕ → ℝ → ℝ},
        Plateaux d.q d.σ x (d.family.Ψ x) n r →
        ∀ i ≤ n, ∀ t ∈ p.I, ∀ z, r i t ≤ Kernel.radius z →
          ‖d.family.v x t z‖ ≤ C * H p.b i * ‖z‖ := by
  obtain ⟨A, hA, hwave, htail⟩ := material_cost ha hu
  refine ⟨3 * (A * (2 * γ ^ (-α))) + 1, by positivity, ?_⟩
  intro p a hpg hα hr d x n r hp i hi t ht z hz
  subst γ
  subst α
  let D := 2 * p.γ ^ (-a.α)
  have hD : 0 < D := by unfold D; positivity
  let u (j : ℕ) := wave d.q d.σ x j ∘ d.family.Ψ x t
  have hw (j : ℕ) (hj : j ≤ i) :
      ‖height d.σ x j • relativeK a.α (u j) z‖ ≤ A * (D * H p.b j) * ‖z‖ := by
    have hj' := hj.trans hi
    obtain ⟨hs,hc⟩ := (d.family.flow x).transported ht
      (hr.wave_smooth d.seed d.σ x j) (hr.wave_compact d.seed d.scale x j)
    exact hwave (hp.pos j hj' t ht) (hr.height_pos d.scale x j).le (hp.cost j hj' t ht)
      hs hc (fun y => hr.wave_range d.seed d.σ x j (d.family.Ψ x t y))
      (fun y hy => hp.plateau j hj' t ht y hy.le) z
  have hP := finite_increment (m := height d.σ x) (q := u)
    hr.widths.base hr.widths.log hA.le hD.le
    (hr.prefixField_velocity d.seed d.scale x i (d.family.flow x) ht) z hw
  have hT : ‖relativeK a.α (rest x i ∘ d.family.Ψ x t) z‖ ≤ A * (D * H p.b i) * ‖z‖ := by
    obtain ⟨hs,hc⟩ := (d.family.flow x).transported ht (hr.rest_smooth x i) (hr.rest_compact x i)
    have hm (y : Point) : |rest x i (d.family.Ψ x t y)| ≤ height d.σ x i := by
      rw [abs_of_nonneg (hr.rest_unit x i _).1]
      exact hr.rest_le_height d.scale d.contraction x i _
    exact htail (hp.pos i hi t ht) (hr.height_pos d.scale x i).le (hp.cost i hi t ht)
      hs.continuous hc hm z hz
  rw [hr.law_prefix d.seed d.scale d.family x i ht]
  exact speed_with_tail d.small.2 ((d.family.background x).small t ht z) hP hT

/-- The rate is uniform in the trial, all offset paths and the spatial dilation. -/
theorem observed {α γ : ℝ} (ha : 0 < α) (hu : α < 1) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {p : Plan} {a : StripSpace.Parameters},
      p.γ = γ → a.α = α → p.Ready a →
      ∀ (d : Scene p a) (x : Space p a) (n : ℕ) {r : ℕ → ℝ → ℝ},
        Plateaux d.q d.σ x (d.family.Ψ x) n r →
        ∀ t ∈ p.I, ∀ s ∈ p.I,
          ‖d.M n x t - d.M n x s‖ ≤ C * H p.b n ^ 2 * |t-s| := by
  obtain ⟨B, hB, hspeed⟩ := speed ha hu hγ
  obtain ⟨C, hC, hrate⟩ := material_rate ha hu
  refine ⟨2 * (C * B * (2 * γ ^ (-α))) + 1, by positivity, ?_⟩
  intro p a hpg hα hr d x n r hp t ht s hs
  have hv := hspeed hpg hα hr d x n hp
  subst γ
  subst α
  let D := 2 * p.γ ^ (-a.α)
  have hD : 0 < D := by unfold D; positivity
  let U (w : ℝ) (i : ℕ) := height d.σ x i •
    fderiv ℝ (Local.K a.α (wave d.q d.σ x i ∘ d.family.Ψ x w)) 0
  have hi (i : ℕ) (hi : i ≤ n) :
      ‖U t i - U s i‖ ≤ C * (B * H p.b i) * (D * H p.b i) * |t-s| := by
    have hH := H_pos p.b i
    exact hrate (d.family.flow x) (mul_nonneg hB.le hH.le) (hr.height_pos d.scale x i)
      (mul_nonneg hD.le hH.le) (hp.pos i hi) (hp.cost i hi)
      (hr.wave_smooth d.seed d.σ x i).continuous (hr.wave_compact d.seed d.scale x i)
      (hr.wave_range d.seed d.σ x i)
      (fun w hw y hy => hp.plateau i hi w hw y hy.le) (hv i hi) t ht s hs
  rw [Core.General.Scene.M,
    hr.observe_sum d.seed d.scale x n (d.family.flow x) (d.family.background x) ht,
    hr.observe_sum d.seed d.scale x n (d.family.flow x) (d.family.background x) hs]
  exact finite_rate (U := U t) (W := U s) hr.widths.base hr.widths.log
    hC.le hB.le hD.le d.small.2 ((d.family.background x).rate t ht s hs) hi

/-- The available half of the Lipschitz budget for the true matrix. -/
def Projection (α γ b : ℝ) : Prop :=
  ∀ {p : Plan} {a : StripSpace.Parameters},
    p.b = b → p.γ = γ → a.α = α → p.Ready a →
    ∀ (d : Scene p a) (x : Space p a) (i : ℕ) {r : ℕ → ℝ → ℝ},
      Plateaux d.q d.σ x (d.family.Ψ x) i r →
      ∀ z ∈ p.I, ∀ w ∈ p.I,
        ‖d.M i x z - d.M i x w‖ ≤ Scales.H p.b i ^ 2 * Scales.L p.b i / 2 * |z-w|

/-- The threshold is independent of the normalized scene and spatial scale. -/
theorem projection {α γ : ℝ} (ha : 0 < α) (hu : α < 1) (hγ : 0 < γ) :
    ∀ᶠ b : ℝ in atTop, Projection α γ b := by
  obtain ⟨C,_,hC⟩ := observed ha hu hγ
  filter_upwards [eventually_ge_atTop (2*C)] with b hb
  intro p a hpb hpg hα hr d x i r hp z hz w hw
  have hl : 2*C ≤ Scales.L p.b i := (hb.trans_eq hpb.symm).trans
    (Scales.initial_le_L hr.large.le i)
  have h := hC hpg hα hr d x i hp z hz w hw
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg (Scales.H p.b i))]

/-- After comparison of the four entries, all conditions of the matrix
transition hold for the same observed matrix. -/
theorem Projection.recovered {α γ b : ℝ} {p : Plan} {a : StripSpace.Parameters}
    (h : Projection α γ b) (hb : p.b = b) (hγ : p.γ = γ) (ha : a.α = α)
    (hr : p.Ready a) (d : Scene p a) (x : Space p a) (i : ℕ)
    {r : ℕ → ℝ → ℝ} (hp : Plateaux d.q d.σ x (d.family.Ψ x) i r)
    {B : ℝ → Mat}
    (he : ∀ t ∈ p.I, FirstStretch.Box (d.M i x t - B t) (FirstStretch.error (Scales.L p.b i) / 2)) :
    Core.Matrix.Recovered p.T p.τ (Scales.L p.b i) (Scales.H p.b i) (d.M i x) B := by
  have hrate := h hb hγ ha hr d x i hp
  have hwin := Scales.window_le_final hr.widths.log hr.widths.base hr.τpos.le hr.window i
  have hsub : LaterStretch.interval p.T p.τ (Scales.L p.b i) (Scales.H p.b i) ⊆ p.I :=
    Icc_subset_Icc (sub_nonneg.mpr (hwin.1.trans hwin.2)) le_rfl
  refine ⟨?_, fun t ht => hr.observe_traceless d.seed d.scale x i
    (d.family.flow x) (d.family.background x) ht, he,
    fun z hz w hw => hrate z (hsub hz) w (hsub hw)⟩
  let D := Scales.H p.b i ^ 2 * Scales.L p.b i / 2
  have hD : 0 ≤ D := div_nonneg (mul_nonneg (sq_nonneg _)
    (Scales.L_pos hr.widths.base i).le) zero_le_two
  have hl : LipschitzOnWith D.toNNReal (d.M i x) p.I := by
    rw [lipschitzOnWith_iff_norm_sub_le]
    simpa only [Real.norm_eq_abs, Real.coe_toNNReal _ hD] using hrate
  exact hl.continuousOn

end Gsqg.Plane.Recovery.Time.General

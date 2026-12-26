module

public import Gsqg.Plane.Recovery.TimeSum
public import Gsqg.Plane.Core.Plan
public import Gsqg.Plane.Core.Matrix.Recovery

/-!
# Absorbing the rate into the matrix budget

The projection is tested on the last time window. A bound on the full
interval also yields continuity at both endpoints. The trace identity
uses the actual finite sum.
-/

@[expose] public section
noncomputable section

namespace Gsqg.Plane.Recovery.Time

open Set Filter Core MovingFrame

/-- The available half of the Lipschitz budget for the true matrix. -/
def Projection (α γ b : ℝ) : Prop :=
  ∀ {p : Plan} {a : StripSpace.Parameters},
    p.b = b → p.γ = γ → a.α = α → p.Ready a →
    ∀ (d : Scene p a) (x : a.enlarge.space) (i : ℕ) {r : ℕ → ℝ → ℝ},
      Plateaux a d.q d.σ p.γ p.b x (d.family.Ψ x) i r →
      ∀ z ∈ p.I, ∀ w ∈ p.I,
        ‖d.M i x z - d.M i x w‖ ≤ Scales.H p.b i ^ 2 * Scales.L p.b i / 2 * |z-w|

/-- The threshold is independent of the normalized scene and spatial scale. -/
theorem projection {α γ : ℝ} (ha : 0 < α) (hu : α < 1) (hγ : 0 < γ) :
    ∀ᶠ b : ℝ in atTop, Projection α γ b := by
  obtain ⟨C,_,hC⟩ := observed ha hu hγ
  filter_upwards [eventually_ge_atTop (2*C)] with b hb
  intro p a hpb hpg hα hr d x i r hp z hz w hw
  subst γ
  have hl : 2*C ≤ Scales.L p.b i := (hb.trans_eq hpb.symm).trans
    (Scales.initial_le_L hr.large.le i)
  have h := hC hα hr.box d.seed d.scale d.contraction hr.widths.base hr.widths.log d.small.2
    (d.family.flow x) (d.family.background x) (d.family.law x) hp z hz w hw
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg (Scales.H p.b i))]

/-- After comparison of the four entries, all conditions of the matrix
transition hold for the same observed matrix. -/
theorem Projection.recovered {α γ b : ℝ} {p : Plan} {a : StripSpace.Parameters}
    (h : Projection α γ b) (hb : p.b = b) (hγ : p.γ = γ) (ha : a.α = α)
    (hr : p.Ready a) (d : Scene p a) (x : a.enlarge.space) (i : ℕ)
    {r : ℕ → ℝ → ℝ} (hp : Plateaux a d.q d.σ p.γ p.b x (d.family.Ψ x) i r)
    {B : ℝ → Mat}
    (he : ∀ t ∈ p.I, FirstStretch.Box (d.M i x t - B t) (FirstStretch.error (Scales.L p.b i) / 2)) :
    Core.Matrix.Recovered p.T p.τ (Scales.L p.b i) (Scales.H p.b i) (d.M i x) B := by
  have hrate := h hb hγ ha hr d x i hp
  have hwin := Scales.window_le_final hr.widths.log hr.widths.base hr.τpos.le hr.window i
  have hsub : LaterStretch.interval p.T p.τ (Scales.L p.b i) (Scales.H p.b i) ⊆ p.I :=
    Icc_subset_Icc (sub_nonneg.mpr (hwin.1.trans hwin.2)) le_rfl
  refine ⟨?_, fun t ht => hr.box.observe_traceless d.seed d.scale x i
    (d.family.flow x) (d.family.background x) ht, he,
    fun z hz w hw => hrate z (hsub hz) w (hsub hw)⟩
  let D := Scales.H p.b i ^ 2 * Scales.L p.b i / 2
  have hD : 0 ≤ D := div_nonneg (mul_nonneg (sq_nonneg _)
    (Scales.L_pos hr.widths.base i).le) zero_le_two
  have hl : LipschitzOnWith D.toNNReal (d.M i x) p.I := by
    rw [lipschitzOnWith_iff_norm_sub_le]
    simpa only [Real.norm_eq_abs, Real.coe_toNNReal _ hD] using hrate
  exact hl.continuousOn

end Gsqg.Plane.Recovery.Time

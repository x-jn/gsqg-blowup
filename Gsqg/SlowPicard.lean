module

public import Gsqg.SlowFixedContinuous
public import Mathlib.Analysis.Normed.Group.FunctionSeries

@[expose] public section

/-!
# Dependence of the fixed point in §5.11 Step 2

The quarter-radius condition on the drive places the fixed point in
the half-radius ball. On that smaller ball summability in the original
norm gives a uniform geometric majorant for the terms of every frozen
Picard map. This needs no inclusion between two analytic balls.
-/

noncomputable section
open Set Filter Topology MeasureTheory
namespace Gsqg.SlowPicard
open SlowStrip SlowFixedContinuous

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T c L R : ℝ}

section Bounds
variable {p : Scales} {a : p.Flux E} {u : p.Space E}

theorem major_bound (h : a.Small R) (hR : 0 < R) (j : ℕ) :
    a.series.major R j ≤ (1/2) / (p.T * (p.L/p.c) * R) := by
  have hpos := p.time_pos
  have hL := p.L_pos
  have hc := p.c_pos
  have hm : a.series.major R j ≤ ∑' n, a.series.major R n :=
    h.summable.le_tsum j (fun i _ => by unfold Series.major; positivity)
  have hg : 0 ≤ p.T * (p.L/p.c) := by positivity
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ h.slope
  rw [mul_comm, mul_assoc, mul_comm R]
  exact (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hm hR.le).trans (le_add_of_nonneg_left (norm_nonneg _))) hg).trans
      (le_add_of_nonneg_left (mul_nonneg hpos.le (norm_nonneg _)))

variable [CompleteSpace E]

theorem interior (h : a.Small R) (hu : ‖u‖ ≤ R) (he : a.Evolves u u) :
    ‖u‖ ≤ R / 2 := by
  have h₀ := a.update_zero.trans h.drive
  have h₁ := a.contraction h hu (show ‖(0 : p.Space E)‖ ≤ R by simpa using h.nonneg)
  rw [(a.differential u).mpr he,dist_zero_right,dist_eq_norm] at h₁
  linarith [norm_le_norm_sub_add u (a.update 0)]

theorem residual (h : a.Small R) (hu : ‖u‖ ≤ R) (he : a.Evolves u u)
    {v : p.Space E} (hv : ‖v‖ ≤ R) :
    dist u v ≤ 2 * dist (a.update v) v := by
  have h₁ := a.contraction h hu hv
  rw [(a.differential u).mpr he] at h₁
  linarith [dist_triangle u (a.update v) v]

end Bounds

variable {X : Type*} [TopologicalSpace X] {Z : X → {p : Scales // p.T = T}}
    {a : ∀ x, (retime (Z x)).Flux E} {u : X → Space T E} [CompleteSpace E]

theorem series_general {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    {A : X → Series W} {K : ℝ} (hR : 0 < R)
    (hm : ∀ x j, (A x).major R j ≤ K)
    (hq : ∀ j v, Continuous (fun x => A x j v)) (f : W) (hf : ‖f‖ ≤ R/2) :
    Continuous (fun x => (A x).sum f) := by
  let g : ℕ → X → W := fun j x => (A x).term f j
  have h : Summable (fun j : ℕ => K * (1/2:ℝ)^j * (R/2) * ‖f‖) :=
    ((((hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num)).mul_left K).summable.mul_right (R/2)).mul_right ‖f‖)
  refine continuous_tsum (f := g) (fun j => hq j (fun _ => f)) h ?_
  intro j x
  have hd : ‖(A x).term f j‖ ≤ (A x).major (R/2) j * (R/2) * ‖f‖ := by
    simpa only [Series.term_zero,sub_zero] using (A x).term_diff hf
      (show ‖(0 : W)‖ ≤ R/2 from (norm_zero.trans_le ((norm_nonneg f).trans hf))) j
  refine hd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
    (by positivity)) (norm_nonneg _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hm x j) (by positivity))
  rw [Series.major,Series.major,show R/2 = R*(1/2) by ring,mul_pow,mul_assoc _ (R^j)]

theorem series (hc : ∀ x, (retime (Z x)).c = c) (hl : ∀ x, (retime (Z x)).L = L)
    (hR : 0 < R) (hs : ∀ x, (a x).Small R)
    (hq : ∀ j (v : Fin (j+2) → Space T E),
      Continuous (Y := Space T E) fun x => (a x).series j v)
    (f : Space T E) (hf : ‖f‖ ≤ R / 2) :
    Continuous (Y := Space T E) (fun x => (a x).series.sum f) := by
  let A : X → Series (Space T E) := fun x => (a x).series
  refine series_general (A := A) (K := (1/2)/(T*(L/c)*R)) hR ?_ hq f hf
  intro x j
  have he := major_bound (hs x) hR j
  rw [hc x,hl x] at he
  exact he

theorem point (hs : ∀ x, (a x).Small R)
    (hstep : ∀ f : Space T E, ‖f‖ ≤ R / 2 →
      Continuous (Y := Space T E) (fun x => (a x).update f))
    (hu : ∀ x, ‖u x‖ ≤ R) (he : ∀ x, (a x).Evolves (u x) (u x)) :
    Continuous u := by
  rw [continuous_iff_continuousAt]
  intro x
  have hd := interior (hs x) (hu x) (he x)
  let g : X → Space T E := fun y => (a y).update (u x)
  have hx : g x = u x := ((a x).differential _).mpr (he x)
  have hg : Continuous (fun y => (2:ℝ) * dist (g y) (u x)) :=
    continuous_const.mul ((hstep _ hd).dist continuous_const)
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  have ht : Tendsto (fun y => (2:ℝ) * dist (g y) (u x)) (𝓝 x) (𝓝 0) := by
    simpa only [ContinuousAt,hx,dist_self,mul_zero] using hg.continuousAt (x := x)
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun y => residual (hs y) (hu y) (he y) (v := u x) (hu x)) ht

variable [FirstCountableTopology X]

theorem continuous
    (hscale : Continuous (fun x : X × Time T => (retime (Z x.1)).scale x.2))
    (hbar : Continuous (fun x : X × Time T => (retime (Z x.1)).bar x.2))
    (hc : ∀ x, (retime (Z x)).c = c) (hl : ∀ x, (retime (Z x)).L = L)
    (hR : 0 < R) (hs : ∀ x, (a x).Small R)
    (hlo : ∀ f : Space T E, Continuous (Y := Space T E) (fun x => (a x).low f))
    (hhi : ∀ f : Space T E, Continuous (Y := Space T E) (fun x => (a x).high f))
    (hd : Continuous (Y := Space T E) (fun x => (a x).drive))
    (hq : ∀ j (v : Fin (j+2) → Space T E),
      Continuous (Y := Space T E) fun x => (a x).series j v)
    (hu : ∀ x, ‖u x‖ ≤ R) (he : ∀ x, (a x).Evolves (u x) (u x)) :
    Continuous u := by
  refine point hs ?_ hu he
  intro f hf
  have h₁ := regular hbar hc ((hlo f).add hd)
  have h₂ := horizontal hscale hbar hc hl ((hhi f).add (series hc hl hR hs hq f hf))
  exact h₁.add h₂

end Gsqg.SlowPicard

module

public import Gsqg.Plane.Seed.Plateau
public import Gsqg.Plane.Local.Divergence
public import Gsqg.FirstAssignment
public import Gsqg.EarlyStretch

/-!
# The true center matrix

The finite kernel used in the reference matrix may have an arbitrarily
large cutoff. Its size is chosen before the perturbed flow is supplied.
All comparisons are in the operator norm on the product plane.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff

namespace Gsqg.Plane.Seed
open FirstStretch (full time error freq)
open MovingFrame (Mat traceless)
open GevreyBump (ρ)
open LevelVelocity (Kd)

variable {α c A C D L T δ d f t τ N : ℝ} {W : Path} {q : Field} {v Φ Ψ V : Velocity}

def reference (α d : ℝ) (W : Path) (t : ℝ) : Mat :=
  fderiv ℝ (Kd ρ α d (W t)) 0

private theorem add_traceless {M N : Mat} (hM : traceless M) (hN : traceless N) :
    traceless (M + N) := by
  change (M (1,0)).1 + (N (1,0)).1 + ((M (0,1)).2 + (N (0,1)).2) = 0
  unfold traceless at hM hN
  linarith

private theorem sub_traceless {M N : Mat} (hM : traceless M) (hN : traceless N) :
    traceless (M - N) := by
  change (M (1,0)).1 - (N (1,0)).1 + ((M (0,1)).2 - (N (0,1)).2) = 0
  unfold traceless at hM hN
  linarith

theorem compact_velocity (ha : 0 < α) (hu : α < 1) (hs : ContDiff ℝ ∞ q)
    (hc : HasCompactSupport q) :
    ContDiff ℝ ∞ (Local.K α q) ∧ traceless (fderiv ℝ (Local.K α q) 0) := by
  let a : Data := (hc.comp_homeomorph Local.L.symm.toHomeomorph).toSchwartzMap
    (hs.comp Local.L.symm.contDiff)
  have hp : Local.pull a = q := by
    funext z
    change q (Local.L.symm (Local.L z)) = q z
    rw [Local.L.symm_apply_apply]
  rw [← hp]
  exact ⟨Local.K_pull_smooth ha hu a,Local.K_divergence ha hu a 0⟩

theorem external_size (hV : Core.Background D δ T V) (ht : t ∈ Icc 0 T) :
    ‖fderiv ℝ (V t) 0‖ ≤ D^2 * δ := by
  simpa only [norm_iteratedFDeriv_one, Nat.factorial_one, Nat.cast_one, mul_one,
    show (1:ℕ)+1 = 2 from rfl] using
    hV.analytic t ht 1 (by norm_num) 0 (by norm_num)

namespace Run

variable (r : Run α δ (time L) q (W 0) v Φ Ψ)
include r

theorem observe (ha : 0 < α) (hu : α < 1)
    (hV : Core.Background D δ (time L) V) (ht : t ∈ full L) :
    Core.observe α q Ψ V t = fderiv ℝ (Local.K α (q ∘ Ψ t)) 0 + fderiv ℝ (V t) 0 ∧
      traceless (Core.observe α q Ψ V t) := by
  obtain ⟨hs,hc⟩ := r.flow.transported ht r.launch.seed.smooth r.launch.compact
  obtain ⟨hk,htr⟩ := compact_velocity ha hu hs hc
  have hv : ContDiff ℝ ∞ (V t) :=
    hV.smooth.comp_contDiff ((contDiff_const (c := t)).prodMk contDiff_id)
      (fun _ => ⟨ht,trivial⟩)
  rw [Core.observe, fderiv_add ((hk.differentiable (by simp)) 0)
    ((hv.differentiable (by simp)) 0)]
  exact ⟨rfl,add_traceless htr (hV.free t ht 0)⟩

theorem observe_rate (ha : 0 < α) (hu : α < 1) (hV : Core.Background D δ (time L) V)
    (hlip : ∀ t ∈ full L, ∀ s ∈ full L,
      ‖fderiv ℝ (Local.K α (q ∘ Ψ t)) 0 - fderiv ℝ (Local.K α (q ∘ Ψ s)) 0‖ ≤ N * |t-s|) :
    ∀ t ∈ full L, ∀ s ∈ full L,
      ‖Core.observe α q Ψ V t - Core.observe α q Ψ V s‖ ≤ (N+1) * |t-s| := by
  intro t ht s hs
  rw [(r.observe ha hu hV ht).1,(r.observe ha hu hV hs).1,add_sub_add_comm,add_mul,one_mul]
  exact (norm_add_le _ _).trans (add_le_add (hlip t ht s hs)
    ((hV.rate t ht s hs).trans
      (mul_le_of_le_one_left (abs_nonneg _) (r.launch.small.trans (by norm_num)))))

end Run

/-- The cutoff scale is uniform over all subsequent flows, even for
compactly supported scalars with very large support radii. -/
theorem observation (ha : 0 < α) (hu : α < 1) (k : KernelControl α C)
    (m : Motion α A L W) (hA : 0 < A) (b : Budget C A D L δ) :
    ∀ᶠ d : ℝ in atTop, ∀ {q : Field} {v Φ Ψ V : Velocity},
      Run α δ (time L) q (W 0) v Φ Ψ →
      Core.Background D δ (time L) V → ∀ t ∈ full L,
      ‖Core.observe α q Ψ V t - reference α d W t‖ ≤ error L / 2 := by
  have he : 0 < error L := Real.exp_pos _
  filter_upwards [k.gradient (error L / 4) (by positivity)] with d hd
  intro q v Φ Ψ V r hV t ht
  have hsize := width_large k.positive r.flow.positive.le
  have hq := (r.flow.transported ht r.launch.seed.smooth r.launch.compact).2
  have hctrl := hd (by linarith : 1 ≤ width C (time L))
    (mul_pos (gain_pos _ _ _) b.positive).le (r.confined k t ht) ((m.layer t ht).mono hsize)
    (r.close k m hA ht) hq (r.plateau k m hA b ht) (m.plateau t ht)
  rw [(r.observe ha hu hV ht).1,add_sub_right_comm,reference]
  refine (norm_add_le _ _).trans ?_
  linarith only [hctrl, external_size hV ht, b.observe]

theorem path_continuous {F : ℝ → Mat} (hN : 0 ≤ N)
    (h : ∀ t ∈ full L, ∀ s ∈ full L, ‖F t - F s‖ ≤ N * |t-s|) :
    ContinuousOn F (full L) := by
  have hl : LipschitzOnWith N.toNNReal F (full L) := by
    rw [lipschitzOnWith_iff_norm_sub_le]
    simpa only [Real.norm_eq_abs,Real.coe_toNNReal _ hN] using h
  exact hl.continuousOn

/-- Operator bounds imply each of the entrywise bounds used in the
first stretch. The terminal Lipschitz estimate here holds on all of
the closed time interval. -/
theorem stretch_input {M B : ℝ → Mat} (hL : 1 ≤ L) (hτ : τ ≤ 1/2)
    (hA : 0 < A) (hN : 0 ≤ N) (hlarge : N+1+A ≤ L)
    (hentries : Outer.Prediction.FirstEntries c A f τ L B)
    (hB : ∀ t ∈ full L, traceless (B t)) (hM : ∀ t ∈ full L, traceless (M t))
    (hBrate : ∀ t ∈ full L, ∀ s ∈ full L, ‖B t - B s‖ ≤ A * freq L * |t-s|)
    (hMrate : ∀ t ∈ full L, ∀ s ∈ full L, ‖M t - M s‖ ≤ (N+1) * |t-s|)
    (hclose : ∀ t ∈ full L, ‖M t - B t‖ ≤ error L / 2) :
    FirstStretch.Data c A f τ L B (M - B) := by
  have hfreq : freq L ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hL)
  have hcb := path_continuous (by unfold freq; positivity : 0 ≤ A*freq L) hBrate
  have hcm := path_continuous (by positivity : 0 ≤ N+1) hMrate
  refine ⟨hcb,hcm.sub hcb,hB,?_,hentries.B12,hentries.B11,hentries.B21,?_,
    hentries.reg11,hentries.reg12,hentries.reg21,hentries.reg22,?_⟩
  · intro t ht
    exact sub_traceless (hM t ht) (hB t ht)
  · intro t ht
    exact EarlyStretch.box_of_norm (hclose t ht)
  · intro t ht s hs
    have ht' := FirstStretch.terminal_subset hτ ht
    have hs' := FirstStretch.terminal_subset hτ hs
    apply EarlyStretch.box_of_norm
    rw [Pi.sub_apply, Pi.sub_apply, sub_sub_sub_comm]
    refine (norm_sub_le _ _).trans ((add_le_add (hMrate _ ht' _ hs') (hBrate _ ht' _ hs')).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right
      ((add_le_add_right (mul_le_of_le_one_right hA.le hfreq) _).trans hlarge) (abs_nonneg _)

end Gsqg.Plane.Seed

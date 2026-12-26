module

public import Gsqg.Plane.Torus.LocalIntegral

/-!
# Spatial limits of periodic gradient concentrations

The limiting set is defined on the cover. Its part in the closed period
cell is compact and nonempty. A bound outside a smaller periodic ball
excludes all gradient concentrations outside the prescribed ball.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology ENNReal

namespace Gsqg.Plane.Torus

open Local

/-- A gradient singularity is witnessed by a sequence in space and time.
The positions used to witness it need not follow one trajectory. -/
def singularSet (T : ℝ) (θ : Path) : Set Point :=
  {x | ∃ t : ℕ → ℝ, ∃ z : ℕ → Point, (∀ n, t n ∈ Ico 0 T) ∧
    Tendsto t atTop (𝓝[<] T) ∧ Tendsto z atTop (𝓝 x) ∧
    Tendsto (fun n => Gsqg.gradSize (θ (t n)) (z n)) atTop atTop}

variable {T r B : ℝ} {θ : Path} {c : Point}

private theorem approach {t : ℕ → ℝ}
    (ht : ∀ n, t n ∈ Ico 0 T) (hs : ∀ n : ℕ, T - 1 / ((n : ℝ) + 1) < t n) :
    Tendsto t atTop (𝓝[<] T) := by
  have hl : Tendsto (fun n : ℕ => T - 1 / ((n : ℝ) + 1)) atTop (𝓝 T) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := T)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le hl
    tendsto_const_nhds (fun n => (hs n).le) (fun n => (ht n).2.le),
    Eventually.of_forall fun n => (ht n).2⟩

theorem mem_singularSet_iff {x : Point} :
    x ∈ singularSet T θ ↔ ∀ s < T, ∀ M : ℝ, x ∈ closure
      {y | ∃ t ∈ Ico 0 T, s < t ∧ M < Gsqg.gradSize (θ t) y} := by
  constructor
  · rintro ⟨t,z,ht,ht',hz,hg⟩ s hs M
    refine isClosed_closure.mem_of_tendsto hz ?_
    filter_upwards [ht'.eventually (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hs)),
      hg.eventually (eventually_gt_atTop M)] with n hn hgn
    exact subset_closure ⟨t n,ht n,hn,hgn⟩
  · intro h
    have hseq (n : ℕ) : ∃ (t : ℝ) (z : Point), t ∈ Ico 0 T ∧
        T - 1 / ((n : ℝ) + 1) < t ∧ dist x z < 1 / ((n : ℝ) + 1) ∧
        (n : ℝ) < Gsqg.gradSize (θ t) z := by
      have hp : 0 < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨z,⟨t,ht,hl,hg⟩,hd⟩ := Metric.mem_closure_iff.mp
        (h _ (sub_lt_self T hp) n) _ hp
      exact ⟨t,z,ht,hl,hd,hg⟩
    choose t z ht hl hd hg using hseq
    refine ⟨t,z,ht,approach ht hl,Metric.tendsto_nhds.mpr ?_,
      tendsto_atTop_mono (fun n => (hg n).le) tendsto_natCast_atTop_atTop⟩
    intro ε hε
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds hε)]
      with n hn
    exact (dist_comm _ _).trans_lt ((hd n).trans hn)

theorem compact_singular (T : ℝ) (θ : Path) : IsCompact (cell ∩ singularSet T θ) := by
  have he : singularSet T θ = ⋂ s < T, ⋂ M : ℝ, closure
      {y | ∃ t ∈ Ico 0 T, s < t ∧ M < Gsqg.gradSize (θ t) y} := by
    ext x
    simp only [mem_singularSet_iff, Set.mem_iInter]
  rw [he]
  exact Gradient.cell_compact.inter_right (isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_closure)

theorem nonempty_singular (hT : 0 < T)
    (hg : Tendsto (fun t => Gsqg.gradSup (θ t)) (𝓝[<] T) (𝓝 ⊤)) :
    (cell ∩ singularSet T θ).Nonempty := by
  have hseq (n : ℕ) : ∃ (t : ℝ) (z : Point), t ∈ Ico 0 T ∧
      T - 1 / ((n : ℝ) + 1) < t ∧ z ∈ cell ∧ (n : ℝ) < Gsqg.gradSize (θ t) z := by
    have hnear : ∀ᶠ t in 𝓝[<] T, T - 1 / ((n : ℝ) + 1) < t :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (sub_lt_self T (by positivity)))
    obtain ⟨t,ht,h₁,h₂⟩ := (hnear.and ((show ∀ᶠ t in 𝓝[<] T, t ∈ Ioo 0 T
      from Ioo_mem_nhdsLT hT).and (hg.eventually_const_lt
        (show ENNReal.ofReal (n : ℝ) < ⊤ from ENNReal.ofReal_lt_top)))).exists
    have hz : ∃ z ∈ cell, (n : ℝ) < Gsqg.gradSize (θ t) z := by
      by_contra! hn
      exact h₂.not_ge (iSup₂_le fun z h => ENNReal.ofReal_le_ofReal (hn z h))
    obtain ⟨z,hz,h₃⟩ := hz
    exact ⟨t,z,⟨h₁.1.le,h₁.2⟩,ht,hz,h₃⟩
  choose t z ht hl hz hd using hseq
  obtain ⟨x,hx,φ,hφ,hlim⟩ := Gradient.cell_compact.tendsto_subseq hz
  have hgrad : Tendsto (fun n => Gsqg.gradSize (θ (t n)) (z n)) atTop atTop :=
    tendsto_atTop_mono (fun n => (hd n).le) tendsto_natCast_atTop_atTop
  exact ⟨x,hx,t ∘ φ,z ∘ φ,fun n => ht (φ n),(approach ht hl).comp hφ.tendsto_atTop,
    hlim,hgrad.comp hφ.tendsto_atTop⟩

theorem singular_confined (hr : 0 < r)
    (hb : ∀ t ∈ Ico 0 T, ∀ x : Point, ¬ InBall c (r/2) x → Gsqg.gradSize (θ t) x ≤ B) :
    ∀ x ∈ singularSet T θ, InBall c r x := by
  rintro x ⟨t,z,ht,_,hz,hg⟩
  obtain ⟨n,hn,hgn⟩ := ((hz.eventually (Metric.ball_mem_nhds x
    (show 0 < r/4 by positivity))).and (hg.eventually (eventually_gt_atTop B))).exists
  have hi : InBall c (r/2) (z n) := by
    by_contra h
    exact hgn.not_ge (hb (t n) (ht n) (z n) h)
  obtain ⟨k,hk⟩ := hi
  have hx : ‖x-z n‖ < r/4 := by
    rw [← dist_eq_norm,dist_comm]
    exact Metric.mem_ball.mp hn
  refine ⟨k,?_⟩
  rw [show x-c-lattice k = x-z n + (z n-c-lattice k) by abel,map_add]
  exact (norm_add_le _ _).trans_lt (by linarith only [hk,hx,Exterior.norm_L_upper (x-z n)])

end Gsqg.Plane.Torus

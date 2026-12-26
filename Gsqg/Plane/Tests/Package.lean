module

public import Gsqg.Plane.Tests.Bounds
public import Gsqg.Plane.Tests.Sobolev

/-!
# Insertion at an arbitrary prescribed radius

The support margin lies outside the input disk. The correcting piece
ranges over a compact subset of the Schwartz space.
-/

@[expose] public section
noncomputable section

open Set Filter Metric
open scoped Topology

namespace Gsqg.Plane.Tests

variable {ι : Type} {φ : ι → E → ℝ} {R ε B : ℝ}

theorem Columns.package (Q : Columns)
    (hQ : ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ a : Data →L[ℝ] Q.X,
      Q.Valid φ t a ∧ ∀ u : Data, Central u → Central (Q.col (a u)))
    (hR : 0 < R) (hε : 0 < ε) (_hB : 0 < B) :
    ∃ S : ℝ, 0 < S ∧ ∃ Z : Set Data, IsCompact Z ∧ (∀ e ∈ Z, Small 2 ε e) ∧
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ A : Data →L[ℝ] Data, ∀ u : Data,
      (∀ x : E, 10 * R < ‖x‖ → u x = 0) →
      Small 2 B u →
      (∀ i : ℕ, i ≤ 1 → SchwartzMap.seminorm ℝ 0 i u < B) →
      A u - u ∈ Z ∧ (Central u → Central (A u)) ∧
      (Compact (A u) ∧ Scaled φ δ (A u) ∧ tsupport (A u : E → ℝ) ⊆ Metric.ball 0 S) ∧
      Small 2 (B+ε) (A u) ∧
      (∀ z : E, ‖z‖ ≤ 5*R → A u z = u z) ∧
      ∀ i : ℕ, i ≤ 1 → ∀ z : E,
        ‖iteratedFDeriv ℝ i ((A u - u : Data) : E → ℝ) z‖ ≤ ε := by
  obtain ⟨r,hr,hn,hj⟩ := Q.small_parameter hε
  obtain ⟨M,hM,hMR,hsmall⟩ := Q.large_radius R B hr
  have hp := zero_lt_one.trans_le hM
  let Z := ((zoom hp).comp Q.col) '' closedBall (0:Q.X) (r/M)
  have hZ : IsCompact Z := (isCompact_closedBall _ _).image ((zoom hp).comp Q.col).continuous
  have hcorr : ∀ e ∈ Z, Small 2 ε e := by
    rintro _ ⟨c,hc,rfl⟩
    have hb : M • c ∈ closedBall (0:Q.X) r := by
      rw [mem_closedBall,dist_zero_right] at hc ⊢
      rw [norm_smul,Real.norm_of_nonneg hp.le,mul_comm]
      exact (le_div_iff₀ hp).mp hc
    have hd := hn (M • c) hb
    rw [map_smul,map_smul,norm_smul,Real.norm_of_nonneg hp.le] at hd
    exact small_iff.mpr ((zoom_h2 hp hM (Q.col c)).trans_lt hd)
  refine ⟨8*M+1,by positivity,Z,hZ,hcorr,?_⟩
  filter_upwards [(Columns.rescale_near hp).eventually hQ] with δ hδ
  obtain ⟨a,hv,hc⟩ := hδ
  refine ⟨Q.operator hp a,?_⟩
  intro u hs hu hu'
  let v := zoom (inv_pos.mpr hp) u
  let c := a v
  let e := zoom hp (Q.col c)
  have hball : c ∈ closedBall (0:Q.X) (r/M) := hv.small hp hsmall hs (hu' 0 (by decide))
  have he : e ∈ Z := ⟨c,hball,rfl⟩
  have hsum := Q.support_sum hp hMR hs c
  have hsub : Q.operator hp a u - u = e := add_sub_cancel_left _ _
  refine ⟨hsub.symm ▸ he,?_,⟨hsum.1,hv.scaled hp hMR hs,hsum.2⟩,?_,?_,?_⟩
  · intro hcen x
    have hc' : Central e := central_zoom hp (hc v (central_zoom _ hcen))
    change u (-x) + e (-x) = u x + e x
    rw [hcen,hc']
  · change Small 2 (B + ε) (u + e)
    rw [small_iff, map_add]
    exact (norm_add_le _ _).trans_lt
      (add_lt_add (small_iff.mp hu) (small_iff.mp (hcorr _ he)))
  · intro z hz
    have he' : e z = 0 := by
      by_contra hn
      have ho := (Q.outer hp c z hn).1
      linarith only [hz,ho,hR,hMR]
    change u z + e z = u z
    rw [he',add_zero]
  · intro i hi z
    rw [hsub]
    have hc : c ∈ closedBall (0:Q.X) r :=
      closedBall_subset_closedBall (div_le_self hr.le hM) hball
    exact (zoom_jet hp hM (Q.col c) i hi z).trans (hj c hc i hi)

end Gsqg.Plane.Tests

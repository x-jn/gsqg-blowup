module

public import Gsqg.Plane.Core.Packets.Geometry
public import Gsqg.Plane.Core.Tail
public import Gsqg.Plane.Core.History

/-!
# Physical prefixes, from the first wave to the current strip

In the normalized spatial coordinates the fixed first wave has height
`σ ^ (-α)`. All later heights and profiles are the actual trial data.
We split the velocity of a transported prefix into the velocities of
these same waves, each transported by the common inverse flow.
-/

@[expose] public section
noncomputable section

open Set Metric
open scoped ContDiff

namespace Gsqg.Plane.Core

/-- The first term and all later terms with their physical indexing. -/
theorem prefixField_sum (a : StripSpace.Parameters) (q : Field) (σ : ℝ)
    (x : a.enlarge.space) (n : ℕ) (z : Point) :
    prefixField a q σ x n z =
      ∑ i ∈ Finset.range (n+1), height a σ x i * wave a q σ x i z := by
  rw [Finset.sum_range_succ', add_comm]
  rfl

/-- A continuous compactly supported function belongs to the weighted
domain of the planar velocity operator. -/
theorem BddInput_of_compact {f : Field} (hf : Continuous f) (hc : HasCompactSupport f) :
    Local.BddInput f := by
  have hw : HasCompactSupport (fun z => Local.W 2 z * |f z|) :=
    (hc.comp_left (g := abs) abs_zero).mul_left
  obtain ⟨A,hA⟩ := hw.exists_bound_of_continuous ((Local.continuous_W 2).mul hf.abs)
  exact ⟨hf,max 0 A, le_max_left _ _, fun z => (le_abs_self _).trans
    ((hA z).trans (le_max_right _ _))⟩

variable {T t : ℝ} {u Φ Ψ : Velocity}

theorem Flow.compact (h : Flow T u Φ Ψ) (ht : t ∈ Icc 0 T)
    {f : Field} (hc : HasCompactSupport f) : HasCompactSupport (f ∘ Ψ t) :=
  hc.comp_homeomorph (h.homeomorph ht).symm

/-- Finite additivity on the actual weighted domain of `Local.K`.
Every intermediate sum remains in the domain. -/
theorem K_finset {α : ℝ} (ha : 0 < α) (hb : α < 1) {ι : Type*} {f : ι → Field}
    (hf : ∀ i, Local.BddInput (f i)) (s : Finset ι) :
    Local.BddInput (∑ i ∈ s, f i) ∧
      Local.K α (∑ i ∈ s, f i) = ∑ i ∈ s, Local.K α (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    refine ⟨⟨continuous_const,0,le_rfl, fun z => by simp⟩,?_⟩
    funext z
    simp [Local.K]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    refine ⟨(hf i).add ih.1,?_⟩
    rw [Local.K_add ha hb (hf i) ih.1,ih.2]

namespace Box

variable {a : StripSpace.Parameters} {q : Field} {R σ : ℝ} (h : Box a)
include h

theorem height_pos (hσ : 0 < σ) (x : a.enlarge.space) (i : ℕ) : 0 < height a σ x i := by
  cases i with
  | zero => exact Real.rpow_pos_of_pos hσ _
  | succ n => exact h.amplitude_pos x (n+1)

theorem rest_le_height (hσ : 0 < σ) (hσ' : σ ≤ 1) (x : a.enlarge.space) (i : ℕ) (z : Point) :
    rest a x i z ≤ height a σ x i := by
  cases i with
  | zero =>
    exact (h.rest_le_one x 0 z).trans
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hσ hσ' (neg_nonpos.mpr h.αpos.le))
  | succ n => exact (h.rest_mass x (n+1) z).2.trans (h.mass_le x (n+1))

theorem wave_smooth (hq : Seed R q) (σ : ℝ) (x : a.enlarge.space) (i : ℕ) :
    ContDiff ℝ ∞ (wave a q σ x i) := by
  cases i with
  | zero => exact hq.smooth.comp (contDiff_id.const_smul σ)
  | succ n => exact h.packet_smooth x n

theorem wave_even (hq : Seed R q) (σ : ℝ) (x : a.enlarge.space) (i : ℕ) (z : Point) :
    wave a q σ x i (-z) = wave a q σ x i z := by
  cases i with
  | zero => simp only [wave,smul_neg,hq.even]
  | succ n => exact h.packet_even x n z

theorem wave_range (hq : Seed R q) (σ : ℝ) (x : a.enlarge.space) (i : ℕ) (z : Point) :
    wave a q σ x i z ∈ Icc (0:ℝ) 1 := by
  cases i with
  | zero => exact hq.range _
  | succ n => exact h.packet_range x n z

theorem wave_zero (hq : Seed R q) (σ : ℝ) (x : a.enlarge.space) (i : ℕ) :
    wave a q σ x i 0 = 1 := by
  cases i with
  | zero => simp only [wave,smul_zero,hq.plateau.self_of_nhds]
  | succ n => exact h.packet_zero x n

theorem wave_compact (hq : Seed R q) (hσ : 0 < σ) (x : a.enlarge.space) (i : ℕ) :
    HasCompactSupport (wave a q σ x i) := by
  cases i with
  | zero =>
    have hc : HasCompactSupport q :=
      HasCompactSupport.intro (isCompact_closedBall 0 R) fun z hz =>
        hq.support z (le_of_not_ge (fun h => hz (mem_closedBall_zero_iff.mpr h)))
    exact hc.comp_smul hσ.ne'
  | succ n => exact h.packet_compact x n

theorem wave_continuous (hq : Seed R q) (σ : ℝ) (i : ℕ) :
    Continuous fun p : a.enlarge.space × Point => wave a q σ p.1 i p.2 := by
  cases i with
  | zero => exact hq.smooth.continuous.comp (continuous_snd.const_smul σ)
  | succ n => exact h.packet_continuous n

theorem wave_input (hq : Seed R q) (hσ : 0 < σ) (x : a.enlarge.space) (i : ℕ)
    (hf : Flow T u Φ Ψ) (ht : t ∈ Icc 0 T) :
    Local.BddInput (wave a q σ x i ∘ Ψ t) := by
  obtain ⟨hs,hc⟩ := hf.transported ht (h.wave_smooth hq σ x i) (h.wave_compact hq hσ x i)
  exact BddInput_of_compact hs.continuous hc

theorem prefixField_velocity (hq : Seed R q) (hσ : 0 < σ) (x : a.enlarge.space) (n : ℕ)
    (hf : Flow T u Φ Ψ) (ht : t ∈ Icc 0 T) :
    Local.K a.α (prefixField a q σ x n ∘ Ψ t) =
      ∑ i ∈ Finset.range (n+1), height a σ x i • Local.K a.α (wave a q σ x i ∘ Ψ t) := by
  let f : ℕ → Field := fun i => height a σ x i • (wave a q σ x i ∘ Ψ t)
  have hsum : prefixField a q σ x n ∘ Ψ t = ∑ i ∈ Finset.range (n+1), f i := by
    funext z
    rw [Function.comp_apply,prefixField_sum,Finset.sum_apply]
    rfl
  have hi (i : ℕ) : Local.BddInput (f i) := (h.wave_input hq hσ x i hf ht).smul _
  rw [hsum,(K_finset h.αpos h.αlt hi _).2]
  exact Finset.sum_congr rfl fun i _ => Local.K_smul h.αpos h.αlt (h.wave_input hq hσ x i hf ht) _

end Box

end Gsqg.Plane.Core

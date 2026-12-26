module

public import Gsqg.Plane.Insertion.Background
public import Gsqg.Plane.Moments
public import Gsqg.Plane.FrequencySobolev

/-!
# Uniformly admissible data for the two exterior prescriptions

The estimates are simultaneous for the entire compact input family. No
assumption about smooth existence or the fate of any candidate occurs here.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology

namespace Gsqg.Plane.Insertion

open Spatial Exterior

variable {α R B δ ε N : ℝ} {f : Data}

structure Raw (R B : ℝ) (g : Data) : Prop where
  central : Central g
  support : ∀ x : E, 10 * R < ‖x‖ → g x = 0
  small : Small 2 B g
  jets : ∀ i : ℕ, i ≤ 1 → SchwartzMap.seminorm ℝ 0 i g < B

/-- A compact core minus the local oscillation of the normalized background. -/
def raw (α N : ℝ) (hR : 0 < R) (f : Data) (δ : ℝ) (u : Data) : Data :=
  u - flatten α N (cutoff hR) f δ

theorem raw_support (α N : ℝ) (hR : 0 < R) (f : Data) (hd : 0 < δ) {u : Data}
    (hu : ∀ x : E, 10 * R < ‖x‖ → u x = 0) :
    ∀ x : E, 10 * R < ‖x‖ → raw α N hR f δ u x = 0 := by
  intro x hx
  change u x - flatten α N (cutoff hR) f δ x = 0
  rw [hu x hx, flatten_pos hd, window_apply, cutoff_zero hR hx.le, mul_zero, sub_zero]

def size (g : Data) : ℝ :=
  ‖hsMap 2 g‖ + SchwartzMap.seminorm ℝ 0 0 g + SchwartzMap.seminorm ℝ 0 1 g

theorem size_continuous : Continuous size := by
  unfold size
  fun_prop

theorem size_zero : size 0 = 0 := by simp [size]

theorem size_sub (u v : Data) : size (u-v) ≤ size u + size v := by
  unfold size
  rw [map_sub]
  have hsub (i : ℕ) : SchwartzMap.seminorm ℝ 0 i (u-v) ≤
      SchwartzMap.seminorm ℝ 0 i u + SchwartzMap.seminorm ℝ 0 i v := by
    simpa only [sub_eq_add_neg, map_neg_eq_map] using
      map_add_le_add (SchwartzMap.seminorm ℝ 0 i) u (-v)
  linarith only [hsub 0,hsub 1,norm_sub_le (hsMap 2 u) (hsMap 2 v)]

theorem small_of_size {g : Data} (h : size g < B) : Small 2 B g := by
  rw [small_iff]
  unfold size at h
  exact lt_of_le_of_lt ((le_add_of_nonneg_right (apply_nonneg _ _)).trans
    (le_add_of_nonneg_right (apply_nonneg _ _))) h

theorem jets_of_size {g : Data} (h : size g < B) :
    ∀ i : ℕ, i ≤ 1 → SchwartzMap.seminorm ℝ 0 i g < B := by
  intro i hi
  unfold size at h
  have h0 : 0 ≤ SchwartzMap.seminorm ℝ 0 0 g := apply_nonneg _ _
  have h1 : 0 ≤ SchwartzMap.seminorm ℝ 0 1 g := apply_nonneg _ _
  interval_cases i <;> linarith [norm_nonneg (hsMap 2 g)]

/-- The bound B is fixed before choosing the inner frequency hole
or the scaled length. -/
theorem raw_uniform (hu : α < 1) (hN : 1 ≤ N) (hR : 0 < R)
    (hf : Central f) {S : Set Data} (hS : IsCompact S)
    (he : ∀ u ∈ S, Central u) (hs : ∀ u ∈ S, ∀ z : E, 10 * R < ‖z‖ → u z = 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ u ∈ S, Raw R B (raw α N hR f δ u) := by
  obtain ⟨C,hC⟩ := hS.exists_bound_of_continuousOn size_continuous.continuousOn
  refine ⟨max C 0 + 1, by positivity, ?_⟩
  have hw := (size_continuous.tendsto 0).comp (flatten_zero hu hN (cutoff hR) f)
  rw [size_zero] at hw
  filter_upwards [hw.eventually_lt_const zero_lt_one, self_mem_nhdsWithin] with δ hwδ hd
  intro u hu
  have hd' : 0 < δ := hd
  have hsz : size (raw α N hR f δ u) < max C 0 + 1 := by
    refine (size_sub u _).trans_lt (add_lt_add_of_le_of_lt ?_ hwδ)
    exact ((le_abs_self _).trans (hC u hu)).trans (le_max_left _ _)
  refine ⟨central_sub (he u hu) ?_, raw_support α N hR f hd' (hs u hu),
    small_of_size hsz, jets_of_size hsz⟩
  rw [flatten_pos hd']
  exact window_central (cutoff_central hR) (bg_central α (one_pos.trans_le hN) hd' hf)

theorem correction_ready {u v : Data} (α : ℝ) (hR : 0 < R) (hε : 0 < ε)
    (hu : Central u) (hv : Central v) (he : ∀ z : E, ‖z‖ ≤ 5*R → v z = u z)
    (hj : ∀ i : ℕ, i ≤ 1 → ∀ z : E,
      ‖iteratedFDeriv ℝ i ((v-u : Data) : E → ℝ) z‖ ≤ ε) :
    Ready α R ε (v-u) := by
  have hz (z : E) (h : ‖z‖ ≤ 5 * R) : (v-u : Data) z = 0 := sub_eq_zero.mpr (he z h)
  have hz0 := hz 0 (by rw [norm_zero]; positivity)
  refine ⟨central_sub hv hu, fun z h => (hz z h).trans hz0.symm, ε, ε, hε, hε, ?_, ?_, ?_⟩
  · intro z
    rw [hz0, sub_zero]
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hj 0 (by decide) z
  · intro z
    simpa only [norm_iteratedFDeriv_one] using hj 1 le_rfl z
  · rw [← Real.rpow_add hε, sub_add_cancel, Real.rpow_one]

/-- A *single* continuous operator, independent of the trial and the
length, produces compact data with all the desired moments. -/
theorem moment_trials_confined (α : ℝ) (hR : 0 < R) (hε : 0 < ε) (hB : 0 < B) (m : ℕ) :
    ∃ S C : ℝ, 0 < S ∧ 0 < C ∧ ∃ A : Data →L[ℝ] Data, ∀ u : Data, Raw R B u →
      Central (A u) ∧ (Compact (A u) ∧ Moments m (A u) ∧ tsupport (A u : E → ℝ) ⊆ Metric.ball 0 S) ∧ Small 2 C (A u) ∧
        Ready α R ε (A u - u) := by
  have hd : 0 < ε / B := div_pos hε hB
  obtain ⟨S, hS, A, hm, he, hs, ha⟩ := exterior_moment_operator m (10 * R) (10 * R) le_rfl hd
  refine ⟨S+1,2^(m+1) * B,by linarith, by positivity,A,?_⟩
  intro u hu
  obtain ⟨hc, hsup, heq, hjet⟩ := ha u hu.support
  have hsub : Function.support (A u : E → ℝ) ⊆ Metric.closedBall 0 S := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_not_gt fun h => hz (hsup z h)
  have hsupp := (closure_minimal hsub Metric.isClosed_closedBall).trans
    (Metric.closedBall_subset_ball (lt_add_one _))
  refine ⟨he u hu.central, ⟨hc, hm u, hsupp⟩, hs u 2 B hu.small,
    correction_ready α hR hε hu.central (he u hu.central)
      (fun z hz => heq z (by linarith)) ?_⟩
  intro i hi z
  exact (hjet i z).trans ((mul_le_mul_of_nonneg_left (hu.jets i hi).le hd.le).trans
    (div_mul_cancel₀ ε hB.ne').le)

theorem moment_trials (α : ℝ) (hR : 0 < R) (hε : 0 < ε) (hB : 0 < B) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ A : Data →L[ℝ] Data, ∀ u : Data, Raw R B u →
      Central (A u) ∧ (Compact (A u) ∧ Moments m (A u)) ∧ Small 2 C (A u) ∧
        Ready α R ε (A u - u) := by
  obtain ⟨_,C,_,hC,A,hA⟩ := moment_trials_confined α hR hε hB m
  refine ⟨C,hC,A,fun u hu => ?_⟩
  obtain ⟨hp,⟨hc,hm,_⟩,hs⟩ := hA u hu
  exact ⟨hp,⟨hc,hm⟩,hs⟩

/-- The normalized frequency radius precedes the length. The H² bound
suffices to make the correcting field and its first derivative small. -/
theorem gap_trials (α : ℝ) (hR : 0 < R) (hε : 0 < ε) (hB : 0 < B) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ A : Data →L[ℝ] Data, ∀ u : Data, Raw R B u →
      Central (A u) ∧ Gap c (A u) ∧ Small 2 C (A u) ∧
        Ready α R ε (A u - u) := by
  obtain ⟨c,hc,ht⟩ := Frequency.uniform_gap_trials_two
    (show 0 < 5 * R by positivity) hε B 1
  obtain ⟨A,hA⟩ := ht c hc le_rfl
  refine ⟨c,2 * B,hc,by positivity,A,?_⟩
  intro u hu
  obtain ⟨heq,hg,hp,hs,hjet⟩ := hA u hu.small
  have hcen := hp true (fun _ => hu.central) rfl
  exact ⟨hcen,hg,hs,correction_ready α hR hε hu.central hcen heq
    (fun i hi z => (hjet i hi z).le)⟩

end Gsqg.Plane.Insertion

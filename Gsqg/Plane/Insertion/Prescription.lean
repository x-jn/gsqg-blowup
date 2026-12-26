module

public import Gsqg.Plane.Insertion.Family

/-!
# Fixed and scale-dependent exterior prescriptions

The full sets of corrected profiles have bounded Schwartz seminorms.
The radius in the compact case and the frequency hole in the spectral case
are determined before either physical parameter.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology

namespace Gsqg.Plane.Insertion

open Spatial

def Confined (P : Data → Prop) (c _δ : ℝ) (q : Data) : Prop :=
  Compact q ∧ tsupport (q : E → ℝ) ⊆ Metric.ball 0 c ∧ P q

theorem confined_of_exterior {P : Data → Prop}
    (hop : ∀ r δ : ℝ, 0 < r → 0 < δ → ∃ S : ℝ, r < S ∧ ∃ A : Data →L[ℝ] Data,
      (∀ u, P (A u)) ∧ (∀ u, Central u → Central (A u)) ∧
      ∀ u : Data, (∀ x : E, r < ‖x‖ → u x = 0) →
        Compact (A u) ∧ (∀ x : E, S < ‖x‖ → A u x = 0) ∧
        (∀ x : E, ‖x‖ ≤ r → A u x = u x) ∧
        ∀ k : ℕ, ∀ x : E, ‖iteratedFDeriv ℝ k ((A u - u : Data) : E → ℝ) x‖ ≤
          δ * SchwartzMap.seminorm ℝ 0 k u) : Prescription (Confined P) := by
  intro R ε B hr he hb W hw
  have hd := div_pos he hb
  obtain ⟨S,hS,A,hP,hc,hm⟩ := hop (10*R) _ (by positivity) hd
  refine ⟨S+1,by linarith,A '' W,hw.image A,Eventually.of_forall fun _ => ⟨A,?_⟩⟩
  intro u hu h
  obtain ⟨hcom,hsup,heq,hjet⟩ := hm u h.1
  have hsub : Function.support (A u : E → ℝ) ⊆ Metric.closedBall 0 S := by
    intro z hz
    rw [Metric.mem_closedBall,dist_zero_right]
    exact le_of_not_gt fun h => hz (hsup z h)
  have hsupp := (closure_minimal hsub Metric.isClosed_closedBall).trans
    (Metric.closedBall_subset_ball (lt_add_one _))
  refine ⟨hc u,⟨hcom,hsupp,hP u⟩,mem_image_of_mem _ hu,fun z hz => heq z (by linarith),?_⟩
  intro i hi z
  exact (hjet i z).trans ((mul_le_mul_of_nonneg_left (h.2.2 i hi).le hd.le).trans
    (div_mul_cancel₀ ε hb.ne').le)

theorem moment_prescription (m : ℕ) : Prescription (Confined (Moments m)) := by
  apply confined_of_exterior
  intro r δ _ hd
  obtain ⟨S,hS,A,hm,hc,_,hj⟩ := exterior_moment_operator m r r le_rfl hd
  exact ⟨S,hS,A,hm,hc,hj⟩

theorem gap_prescription : Prescription (fun c _ => Gap c) := by
  intro R ε B hr he _ W hw
  obtain ⟨c,hc,ht⟩ := Frequency.uniform_gap_trials_two (show 0 < 5*R by positivity) he B 1
  obtain ⟨A,hA⟩ := ht c hc le_rfl
  refine ⟨c,hc,A '' W,hw.image A,Eventually.of_forall fun _ => ⟨A,?_⟩⟩
  intro u hu h
  obtain ⟨heq,hg,hp,_,hjet⟩ := hA u h.2.1
  exact ⟨fun hc => hp true (fun _ => hc) rfl,hg,mem_image_of_mem _ hu,heq,
    fun i hi z => (hjet i hi z).le⟩

end Gsqg.Plane.Insertion

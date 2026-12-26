module

public import Gsqg.Plane.Local.LocalityGradient
public import Gsqg.Plane.Local.OutsideTime
public import Gsqg.Plane.Local.TensorLimit

/-!
# Endpoint limits away from a moving core

A strict displacement margin gives a common open neighborhood of the
exterior region. Every pair of times belongs to a shorter closed interval,
whose estimates depend only on the full upper bound for its length.
-/

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped ContDiff Topology

namespace Gsqg.Plane.Local

variable {α T V r δ B d R : ℝ} {F G : Data} {x₀ : E} {θ : ScalarPath}
    {u : VectorPath} {Ω W : Set E}

theorem smoothLimit_of_estimate {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] {f : ℝ → E → Z} {C : ℕ → ℝ}
    (hT : 0 < T) (hw : IsOpen W) (hsu : Ω ⊆ W)
    (hs : ∀ t ∈ Ico 0 T, ContDiff ℝ ∞ (f t)) (hC : ∀ n, 0 ≤ C n)
    (h : ∀ n, ∀ s ∈ Ico 0 T, ∀ t ∈ Ico 0 T, ∀ x ∈ W,
      ‖iteratedFDeriv ℝ n (f s) x - iteratedFDeriv ℝ n (f t) x‖ ≤ C n * |s - t|) :
    SmoothLimit f T Ω := by
  obtain ⟨g,hg,_,hc,hall⟩ := uniform_tensor_limit_of_time_lipschitz hT hs hC h
  rw [hw.interior_eq] at hc hall
  exact ⟨W,g,hw,hsu,hc,hg,fun n => ⟨(hall n).1,C n,hC n,(hall n).2⟩⟩

theorem outside_estimate (ha : 0 < α) (hb : α < 1) (hr : 0 < r)
    (hd : 0 < δ) (hB : 0 ≤ B) (hT : 0 < T)
    (h : RegularBefore α (F+G) T θ u) (hs : SeparatedBefore T F G r δ B x₀ u)
    (hV : 0 ≤ V) (hu : ∀ t ∈ Ico 0 T, ∀ x, ‖u t x‖ ≤ V)
    (hd' : 0 < d) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Ico 0 T, ∀ t ∈ Ico 0 T, ∀ x : E,
      r+V*T+d < ‖x-x₀‖ →
      ‖iteratedFDeriv ℝ m (θ s) x - iteratedFDeriv ℝ m (θ t) x‖ ≤ C * |s-t| ∧
      ‖iteratedFDeriv ℝ m (u s) x - iteratedFDeriv ℝ m (u t) x‖ ≤ C * |s-t| := by
  obtain ⟨C,hC,hc⟩ := outside_total (F := F) (G := G) (x₀ := x₀) ha hb hr hd hB hT hd' m
  refine ⟨C,hC,?_⟩
  intro s hsi t hti x hx
  obtain ⟨S,hmax,hST⟩ := exists_between (max_lt hsi.2 hti.2)
  obtain ⟨hsS,htS⟩ := max_lt_iff.mp hmax
  have hS := hsi.1.trans_lt hsS
  refine hc (h S hS hST) hST.le (hs S hS hST) x ?_ s ⟨hsi.1,hsS.le⟩ t ⟨hti.1,htS.le⟩
  intro q hq
  rw [← particle_eq ha hb h x₀ hS hST hq]
  have he := particle_le ha hb h x₀ hV hu (t := q) ⟨hq.1,hq.2.trans_lt hST⟩
  linarith only [hx,he,norm_sub_le_norm_sub_add_norm_sub x (particle ha hb h x₀ q) x₀]

theorem outside_limits (ha : 0 < α) (hb : α < 1) (hr : 0 < r)
    (hd : 0 < δ) (hB : 0 ≤ B) (hT : 0 < T)
    (h : RegularBefore α (F+G) T θ u) (hs : SeparatedBefore T F G r δ B x₀ u)
    (hV : 0 ≤ V) (hu : ∀ t ∈ Ico 0 T, ∀ x, ‖u t x‖ ≤ V)
    (hR : r+V*T < R) (hsub : ball x₀ R ⊆ Ω) :
    SmoothLimit (fun t => (θ t : E → ℝ)) T Ωᶜ ∧ SmoothLimit u T Ωᶜ := by
  let d := (R-(r+V*T))/2
  have hd' : 0 < d := half_pos (sub_pos.mpr hR)
  let A := {x : E | r+V*T+d < ‖x-x₀‖}
  have hopen : IsOpen A := isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
  have hA : Ωᶜ ⊆ A := by
    intro x hx
    have hn : x ∉ ball x₀ R := fun hy => hx (hsub hy)
    rw [mem_ball,dist_eq_norm,not_lt] at hn
    change r+V*T+d < ‖x-x₀‖
    unfold d
    linarith only [hn,hR]
  choose C hC hc using outside_estimate ha hb hr hd hB hT h hs hV hu hd'
  have hu' : ∀ t ∈ Ico 0 T, ContDiff ℝ ∞ (u t) := by
    intro t ht
    obtain ⟨S,htS,hST⟩ := exists_between ht.2
    rw [((h S (ht.1.trans_lt htS) hST).law t ⟨ht.1,htS.le⟩).eq_velocity]
    exact velocity_smooth ha hb _
  exact ⟨smoothLimit_of_estimate hT hopen hA (fun t _ => (θ t).smooth ⊤) hC
      (fun m s hsi t hti x hx => (hc m s hsi t hti x hx).1),
    smoothLimit_of_estimate hT hopen hA hu' hC
      (fun m s hsi t hti x hx => (hc m s hsi t hti x hx).2)⟩

end Gsqg.Plane.Local

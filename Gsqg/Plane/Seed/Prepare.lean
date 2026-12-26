module

public import Gsqg.Plane.Seed.Observation
public import Gsqg.FirstMatrix
public import Gsqg.Plane.Recovery.Time

/-!
# Parameter order for the first wave

The rate bound is uniform in the size of the horizontal cutoff, in
the external analytic constant, and in the wave frequency. Choose the
first scale after this bound, and then the cutoff and the budgets for
the remaining velocities.
-/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology

namespace Gsqg.Plane.Seed
open FirstStretch (full time error freq)
open MovingFrame (Mat traceless)

variable {α C : ℝ}

/-- A uniform Lipschitz constant for the observation. The factor coming
from the central radius is fixed before selecting the first scale. -/
theorem uniform_rate (ha : 0 < α) (hu : α < 1) (k : KernelControl α C) :
    ∃ N : ℝ, 0 < N ∧
      ∀ {A D L δ : ℝ} {q : Field} {W : Path} {v Φ Ψ V : Velocity},
        Run α δ (time L) q (W 0) v Φ Ψ → Motion α A L W → 0 < A →
        Budget C A D L δ → Core.Background D δ (time L) V →
        ∀ t ∈ full L, ∀ s ∈ full L,
          ‖Core.observe α q Ψ V t - Core.observe α q Ψ V s‖ ≤ (N+1) * |t-s| := by
  obtain ⟨M,hM,hm⟩ := Recovery.Time.single ha hu
  have hv := speedBound_pos k.positive
  refine ⟨M * speedBound C * (1/16 : ℝ) ^ (-α), by positivity, ?_⟩
  intro A D L δ q W v Φ Ψ V r m hA b hV
  apply r.observe_rate ha hu hV
  refine hm (r := fun _ => 1/16) r.flow hv.le (by positivity)
    (fun _ _ => ⟨by norm_num,le_rfl⟩) r.launch.seed.smooth.continuous r.launch.compact
    r.launch.seed.range ?_ (fun _ ht => r.far_speed k m hA b ht)
  intro t ht z hz
  exact r.plateau k m hA b ht z ((Kernel.norm_le_radius z).trans (by linarith))

/-- Passing to the full derivative in the comparison costs no extra
error. Both its reference limit and the observations use the same
normalization of the planar kernel. -/
theorem observation_limit (ha : 0 < α) (hu : α < 1) (k : KernelControl α C)
    {A D L δ : ℝ} {q : Field} {W : Path} {v Φ Ψ V : Velocity} {B : ℝ → Mat}
    (m : Motion α A L W) (hA : 0 < A) (b : Budget C A D L δ)
    (r : Run α δ (time L) q (W 0) v Φ Ψ) (hV : Core.Background D δ (time L) V)
    (hlim : ∀ t ∈ full L, Tendsto (fun d => reference α d W t) atTop (𝓝 (B t))) :
    ∀ t ∈ full L, ‖Core.observe α q Ψ V t - B t‖ ≤ error L / 2 := by
  intro t ht
  apply le_of_tendsto ((tendsto_const_nhds (x := Core.observe α q Ψ V t)).sub (hlim t ht)).norm
  filter_upwards [observation ha hu k m hA b] with d hd
  exact hd r hV t ht

/-- The operator bound for the entire range of the reference matrix. -/
theorem smooth_rate {A L : ℝ} {B : ℝ → Mat}
    (h : FirstMatrix.SmoothTime L A B) :
    ∀ t ∈ full L, ∀ s ∈ full L, ‖B t - B s‖ ≤ A * freq L * |t-s| := by
  choose! D hD hB using h
  exact fun _ ht _ hs =>
    (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hD hB hs ht

/-- First fix the frequency and constants by the isolated wave. At a
given large scale every sufficiently small positive δ works. The
physical profile and its matrix are then fixed for every flow. -/
theorem prepare (ha : 0 < α) (hu : α < 1) (k : KernelControl α C) :
    ∃ N : ℝ, 0 < N ∧
      ∀ {c A L f τ lo hi : ℝ} {W : Path} {B : ℝ → Mat},
      0 < A → 1 ≤ L → N+1+A ≤ L → τ ≤ 1/2 → f ∈ Icc lo hi →
      Motion α A L W → FirstMatrix.Result c A L f B →
      (∀ t ∈ full L, Tendsto (fun d => reference α d W t) atTop (𝓝 (B t))) →
      ∀ D : ℝ, ∀ᶠ δ : ℝ in 𝓝[>] 0,
        0 < δ ∧ δ ≤ 1 ∧ ∃ p : Core.PreparedSeed α D δ τ (1/16) c A lo hi L δ,
          p.A = B ∧ p.f = f ∧ Launch δ p.q (W 0) := by
  obtain ⟨N,hN,hrate⟩ := uniform_rate ha hu k
  refine ⟨N,hN,?_⟩
  intro c A L f τ lo hi W B hA hL hlarge hτ hf m hB hlim D
  have hl := zero_lt_one.trans_le hL
  filter_upwards [budget C A D hl] with δ b
  obtain ⟨q,hq⟩ := m.launch hl b.positive b.half
  refine ⟨b.positive,b.half.trans (by norm_num),⟨2 * δ⁻¹,q,f,B,hq.seed,hf,?_⟩,rfl,rfl,hq⟩
  intro v Φ Ψ V w hflo hV hw hv
  have r := hq.run hflo hV hw hv
  have hp := hB.prediction hl τ hA.le le_rfl le_rfl
  refine ⟨stretch_input hL hτ hA hN.le hlarge hp hB.trace
    (fun _ ht => (r.observe ha hu hV ht).2) (smooth_rate hB.derivative)
    (hrate r m hA b hV) (observation_limit ha hu k m hA b r hV hlim),?_⟩
  intro t ht z hz
  exact r.plateau k m hA b ht z (hz.trans (by norm_num))

end Gsqg.Plane.Seed

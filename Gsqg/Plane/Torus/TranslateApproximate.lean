module

public import Gsqg.Plane.Torus.TranslateDensity

/-!
# Smooth approximation with infinitely many coefficients fixed

For any set of modes closed under negation, the precise condition is rapid
decay of the prescribed coefficients. We keep them all and truncate only
the complementary coefficients. The optional reflection is about a given
point in the original periodic coordinates.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped Real Topology

namespace Gsqg.Plane.Torus

/-- Summability of every polynomially weighted absolute moment on K. -/
def RapidOn (K : Set Mode) (a : Mode → ℂ) : Prop :=
  Synthesis.Moments (K.indicator a)

namespace Affine

variable {s ε : ℝ} {e : Bool} {c : Point} {K : Set Mode}
    {f : Field} {a : Mode → ℂ}

theorem necessary (hf : SmoothPeriodic f) (h : ∀ k ∈ K, Gsqg.fourier f k = a k) :
    RapidOn K a := by
  intro n
  have he : (fun k => Synthesis.weight k ^ n * ‖K.indicator a k‖) =
      K.indicator (fun k => Synthesis.weight k ^ n * ‖Gsqg.fourier f k‖) := by
    funext k
    by_cases hk : k ∈ K
    · rw [indicator_of_mem hk,indicator_of_mem hk,h k hk]
    · simp only [indicator_of_notMem hk,norm_zero,mul_zero]
  rw [he]
  exact (Synthesis.moments hf n).indicator K

theorem extend_finite (h : RapidOn K a) (G : Finset Mode) :
    RapidOn (K ∪ (G : Set Mode)) a := by
  intro n
  apply (h n).congr_cofinite
  filter_upwards [G.finite_toSet.compl_mem_cofinite] with k hk
  have hn : k ∉ (G : Set Mode) := hk
  by_cases hK : k ∈ K
  · have hu : k ∈ K ∪ (G : Set Mode) := Or.inl hK
    simp only [indicator_of_mem hK,indicator_of_mem hu]
  · have hu : k ∉ K ∪ (G : Set Mode) := fun h => Or.elim h hK hn
    simp only [indicator_of_notMem hK,indicator_of_notMem hu]

theorem restrict (ha : CenteredHs e c s a) (hK : ∀ k, -k ∈ K ↔ k ∈ K) :
    CenteredHs e c s (K.indicator a) := by
  refine ⟨?_,?_,?_⟩
  · intro k
    by_cases hk : k ∈ K
    · rw [indicator_of_mem hk,indicator_of_mem ((hK k).mpr hk),ha.real k]
    · rw [indicator_of_notMem hk,indicator_of_notMem (mt (hK k).mp hk),map_zero]
  · intro he k
    by_cases hk : k ∈ K
    · rw [indicator_of_mem hk,indicator_of_mem ((hK k).mpr hk),ha.even he k]
    · rw [indicator_of_notMem hk,indicator_of_notMem (mt (hK k).mp hk),zero_mul,zero_mul]
  · have he : spectralEnergy s (K.indicator a) = K.indicator (spectralEnergy s a) := by
      funext k
      by_cases hk : k ∈ K <;> simp [spectralEnergy,Set.indicator,hk]
    rw [he]
    exact ha.finite.indicator _

theorem error (s : ℝ) (a : Mode → ℂ) (K : Set Mode) :
    spectralEnergy s (K.indicator a - a) = Kᶜ.indicator (spectralEnergy s a) := by
  funext k
  by_cases hk : k ∈ K <;> simp [spectralEnergy,Set.indicator,hk]

/-- Every sufficiently large finite truncation outside the prescribed
set yields an admissible smooth approximation. -/
theorem approximate (ha : CenteredHs e c s a) (hK : ∀ k, -k ∈ K ↔ k ∈ K)
    (hr : RapidOn K a) (he : 0 < ε) :
    ∃ f : Field, SmoothPeriodic f ∧ (e = true → ∀ z, f (c-z) = f (c+z)) ∧
      (∀ k ∈ K, Gsqg.fourier f k = a k) ∧
      Summable (spectralEnergy s (Gsqg.fourier f - a)) ∧
      (2 * π)^2 * (∑' k, spectralEnergy s (Gsqg.fourier f - a) k) < ε^2 := by
  have ht := (tendsto_tsum_compl_atTop_zero (spectralEnergy s a)).const_mul ((2 * π)^2)
  rw [mul_zero] at ht
  obtain ⟨G,hG⟩ := eventually_atTop.1 (ht.eventually_lt_const (sq_pos_of_pos he))
  let H := K ∪ (Density.balanced G : Set Mode)
  have hH (k : Mode) : -k ∈ H ↔ k ∈ H := by
    simp only [H,mem_union,Finset.mem_coe,hK,Density.neg_balanced_iff]
  have hm : Synthesis.Moments (H.indicator a) := extend_finite hr _
  have hh : CenteredHs e c s (H.indicator a) := restrict ha hH
  let f := Synthesis.realSeries (H.indicator a)
  have hf : SmoothPeriodic f := ⟨Synthesis.realSeries_smooth hm,Synthesis.realSeries_periodic _⟩
  have heq : Gsqg.fourier f = H.indicator a :=
    funext (Synthesis.coefficient hh.real hm.summable)
  refine ⟨f,hf,(Translation.centered_iff (s := s) hf).mp ?_,?_,?_,?_⟩
  · rwa [heq]
  · intro k hk
    rw [heq,indicator_of_mem (show k ∈ H from Or.inl hk)]
  · rw [heq,error]
    exact ha.finite.indicator _
  · rw [heq,error]
    have sub : Hᶜ ⊆ (G : Set Mode)ᶜ := by
      intro k hk hkg
      exact hk (Or.inr (Density.mem_balanced (F := G) (k := k) hkg))
    have hle : ∀ k, Hᶜ.indicator (spectralEnergy s a) k ≤
        (G : Set Mode)ᶜ.indicator (spectralEnergy s a) k :=
      indicator_le_indicator_of_subset sub (fun k => by unfold spectralEnergy; positivity)
    refine (mul_le_mul_of_nonneg_left
      ((ha.finite.indicator _).tsum_le_tsum hle (ha.finite.indicator _)) (sq_nonneg _)).trans_lt ?_
    rw [← tsum_subtype]
    exact hG G le_rfl

theorem feasible_iff (ha : CenteredHs e c s a) (hK : ∀ k, -k ∈ K ↔ k ∈ K) :
    RapidOn K a ↔ ∃ f : Field, SmoothPeriodic f ∧
      (e = true → ∀ z, f (c-z) = f (c+z)) ∧ (∀ k ∈ K, Gsqg.fourier f k = a k) := by
  constructor
  · intro hr
    obtain ⟨f,hf,hp,hF,_⟩ := approximate ha hK hr zero_lt_one
    exact ⟨f,hf,hp,hF⟩
  · rintro ⟨f,hf,_,hF⟩
    exact necessary hf hF

end Affine
end Gsqg.Plane.Torus

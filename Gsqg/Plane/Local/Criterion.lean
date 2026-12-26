module

public import Gsqg.Plane.Local.Continuation

/-!
# Continuation of the same trajectory

The maximal path has finite gradient integrals exactly on strictly
shorter closed intervals. The assertions are independent of any
values assigned to the path after its lifetime.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace Gsqg.Plane.Local

variable {α T q : ℝ} {f : Data} {θ : ScalarPath} {u : VectorPath}

/-- Prolong the very same scalar and velocity, with agreement on the
entire half-open interval of regularity. -/
theorem continue_pair (ha : 0 < α) (hb : α < 1) (hT : 0 < T)
    (h : RegularBefore α f T θ u) (hq : α ≤ q)
    (hf : (∫⁻ t in Ico 0 T, Amplitude.gradSup (θ t) ^ q) ≠ ⊤) :
    ∃ R ψ v, T < R ∧ Solves α f R ψ v ∧ EqOn θ ψ (Ico 0 T) ∧ EqOn u v (Ico 0 T) := by
  obtain ⟨R,hR,ψ,v,k⟩ := continue_of_finite_gradient_power ha hb hT h hq hf
  have he (t : ℝ) (ht : t ∈ Ico 0 T) : θ t = ψ t ∧ u t = v t := by
    obtain ⟨s,hs,hst⟩ := exists_between ht.2
    exact agree (fun a b => unique_closed ha hb a b) (h s (ht.1.trans_lt hs) hst) k
      ⟨ht.1,hs.le⟩ ⟨ht.1,(ht.2.trans hR).le⟩
  exact ⟨R,ψ,v,hR,k,fun _ ht => (he _ ht).1,fun _ ht => (he _ ht).2⟩

theorem gradient_power_finite_iff (ha : 0 < α) (hb : α < 1) (hT : 0 < T)
    (h : Maximal α f θ u) (hq : α ≤ q) :
    (∫⁻ t in Ico 0 T, Amplitude.gradSup (θ t) ^ q) ≠ ⊤ ↔
      ENNReal.ofReal T < lifetime α f := by
  constructor
  · intro hf
    by_contra! hle
    have hfin := (hle.trans_lt ENNReal.ofReal_lt_top).ne
    have ht := ENNReal.toReal_pos h.positive.ne' hfin
    have hts := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hT.le)
    have hd := gradient_power_blowup ha hb ht h (ENNReal.ofReal_toReal hfin).symm hq
    exact hf (top_unique (hd.symm.le.trans (lintegral_mono_set (Ico_subset_Ico_right hts))))
  · exact fun hlt => grad_integral_ne_top hT.le (h.solves T hT hlt).decay (ha.le.trans hq)

theorem gradient_integral_finite_iff (ha : 0 < α) (hb : α < 1) (hT : 0 < T)
    (h : Maximal α f θ u) :
    (∫⁻ t in Ico 0 T, Amplitude.gradSup (θ t)) ≠ ⊤ ↔
      ENNReal.ofReal T < lifetime α f := by
  simpa only [ENNReal.rpow_one] using gradient_power_finite_iff ha hb hT h hb.le

theorem gradient_integral_infinite_iff (ha : 0 < α) (hb : α < 1) (hT : 0 < T)
    (h : Maximal α f θ u) :
    (∫⁻ t in Ico 0 T, Amplitude.gradSup (θ t)) = ⊤ ↔
      ¬ ExistsThrough α f T := by
  rw [closed_iff h hT, ← gradient_integral_finite_iff ha hb hT h, not_ne_iff]

end Gsqg.Plane.Local

module

public import Gsqg.Plane.Local.Criterion
public import Gsqg.Plane.Local.Rate

/-!
# Endpoint conclusions for the planar statements

These implications retain the very same initial datum, scalar and
velocity. In particular the divergence clause for a prescribed peak
requires no further choice of the data.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace Gsqg.Plane.Local

variable {α τ P : ℝ} {g : Data} {θ : ScalarPath} {u : VectorPath}

/-- Every prescribed finite lifespan entails both the critical and
the ordinary divergence clauses for this same maximal solution. -/
theorem endpoint (ha : 0 < α) (hb : α < 1) (hP : 0 < P)
    (hm : Maximal α g θ u) (hl : lifetime α g = ENNReal.ofReal P) :
    (∫⁻ t in Ico 0 P, Amplitude.gradSup (θ t)) = ⊤ ∧
    (∀ q : ℝ, α ≤ q → (∫⁻ t in Ico 0 P, Amplitude.gradSup (θ t) ^ q) = ⊤) ∧
    Tendsto (fun t => grad (θ t)) (𝓝[<] P) atTop ∧
    ∀ s ∈ Ico 0 P, 1 ≤ rateConstant α * (SchwartzMap.seminorm ℝ 0 0 g) ^ (1 - α) *
      grad (θ s) ^ α * (P - s) :=
  ⟨gradient_blowup ha hb hP hm hl, fun _ => gradient_power_blowup ha hb hP hm hl,
    tendsto_gradient ha hb hP hm hl, fun _ hs => gradient_lower_rate ha hb hP hm hl hs.1 hs.2⟩

theorem prescribed_with_gradient (h : AStatement) (ha : 0 < α) (hb : α < 1) (hP : 0 < P) :
    ∃ g : Data, Peak g ∧ lifetime α g = ENNReal.ofReal P ∧
      ∃ θ u, Maximal α g θ u ∧ (∫⁻ t in Ico 0 P, Amplitude.gradSup (θ t)) = ⊤ := by
  obtain ⟨g,hg,hl,θ,u,hm⟩ := h α ha hb P hP
  exact ⟨g,hg,hl,θ,u,hm,gradient_blowup ha hb hP hm hl⟩

/-- The integral is evaluated at the actual lifespan of this datum.
Strict shortness is equivalent to divergence already at some strictly
earlier horizon than the requested upper bound. -/
theorem short_iff_gradient (ha : 0 < α) (hb : α < 1) :
    Short α τ g ↔ ∃ θ u, Maximal α g θ u ∧
      ∃ T : ℝ, 0 < T ∧ T < τ ∧ (∫⁻ t in Ico 0 T, Amplitude.gradSup (θ t)) = ⊤ := by
  constructor
  · rintro ⟨hl,θ,u,hm⟩
    have hfin := hl.trans ENNReal.ofReal_lt_top
    have hτ := ENNReal.ofReal_pos.mp (hm.positive.trans hl)
    have ht := ENNReal.toReal_pos hm.positive.ne' hfin.ne
    have hst := (ENNReal.ofReal_lt_ofReal_iff hτ).mp ((ENNReal.ofReal_toReal hfin.ne).trans_lt hl)
    exact ⟨θ,u,hm,_,ht,hst,gradient_blowup_of_finite ha hb hm hfin⟩
  · rintro ⟨θ,u,hm,T,hT,hTτ,hθ⟩
    exact Amplitude.short_of_no_through hT hTτ hm
      ((gradient_integral_infinite_iff ha hb hT hm).mp hθ)

end Gsqg.Plane.Local

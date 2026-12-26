module

public import Gsqg.Plane.Core.Plan
public import Gsqg.Plane.Core.Trial.Boxes
public import Gsqg.OuterProfile

/-!
# Simultaneous choice of a physical plan and a storage space

The matrix constants and time window are common to both kinds of
wave. The unused zeroth coordinate is filled independently. All
ordinary orders use the schedule provided by the strip proposition.
-/

@[expose] public section
noncomputable section

open Set Filter

namespace Gsqg.Plane.Core.Plan

open StripSpace (Parameters)
open OuterProfile (Schedule)
open Scales (L)

set_option maxHeartbeats 800000
set_option maxRecDepth 12000

def store (p : Plan) (α : ℝ) (s : Schedule) (D : ℕ → ℝ) : Parameters :=
  OuterProfile.parameters s α p.c p.C p.b 1 (FirstScale.waveCount α p.b)
    p.Cw (fun _ => 0) D

theorem store_shape {p : Plan} {α : ℝ} {s : Schedule} {D : ℕ → ℝ}
    {n : ℕ} {q W : Field}
    (h : StripMollify.S3 (Widths.Rb α (L p.b n)) ((p.store α s D).width n)
      (p.params (p.store α s D) n).M (s.order (L p.b (n+1))) D W q) :
    StripMap.PlaneResult (p.store α s D) n q :=
  OuterProfile.of_s3 s h

variable {α cA CA lo hi β : ℝ}

/-- Neither the derivative bounds nor the order schedule influence
the lower cutoff on the starting scale. -/
theorem choose (ha : 0 < α) (hu : α < 1)
    (hcA : 0 < cA) (hCA : 0 < CA)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hβ : 0 ≤ β) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧
    ∀ {τ γ c₀ CV Cw : ℝ}, 0 < τ → τ ≤ Stretch.window hi →
      0 < γ → γ ≤ 1/16 → 0 < c₀ → c₀ ≤ ((α*c/2)/2)/16 → 1 ≤ CV → 2 ≤ Cw →
    ∀ᶠ b : ℝ in atTop, ∀ (s : Schedule) (D : ℕ → ℝ),
      let p := Plan.mk b τ γ c C cA CA lo hi β c₀ CV Cw
      p.Ready (p.store α s D) := by
  obtain ⟨c,C,hc,hc',hC,hst⟩ := LaterStretch.stretching hcA hCA hlo hlh hβ
  refine ⟨c,C,hc,hc',hC,?_⟩
  intro τ γ c₀ CV Cw ht ht' hg hg' h₀ h₀' hv hw
  have hζ : 0 < α*c/2 := by positivity
  have h₀₁ : c₀ ≤ 1 := by
    have h := (mul_le_of_le_one_left hc.le hu.le).trans hc'
    linarith
  filter_upwards [hst α τ c₀ ha hu ht ht' h₀ h₀₁, Box.chosen ha hu hc hc' hC,
    StripSource.small_scales ha hζ C, eventually_ge_atTop (4 : ℝ),
    eventually_ge_atTop (2 * PredictionRate.bound CA), WidthScale.eventually hg hg']
      with b hs hbox hsmall hb hbudget hwidth
  intro s D p
  let R := OuterProfile.fixed b Cw (fun _ => 0)
  let B := OuterProfile.common D
  obtain ⟨hbox',hstorage⟩ := hbox s.threshold s.zero R B
  exact ⟨hbox',hstorage,rfl,rfl,rfl,hsmall _ _ _ s.threshold R B,hb,hbudget,hwidth,
    hc,hc',hC,hg',ht,ht'.trans (min_le_left _ _),hv,hw,h₀,h₀',hs.2.2.1,hs.2.2.2⟩

end Gsqg.Plane.Core.Plan

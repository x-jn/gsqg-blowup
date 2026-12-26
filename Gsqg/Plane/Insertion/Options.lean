module

public import Gsqg.Plane.Insertion.Physical
public import Gsqg.Plane.Tests.Insertion
public import Gsqg.Plane.Tests.Moments
public import Gsqg.Plane.Lines
public import Gsqg.Plane.Local.PeakLocality

/-!
# Localizing the singularity under spatial or spectral constraints
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace Gsqg.Plane

/-- Every open neighborhood may be chosen before the perturbation.
Analytic tests can be redundant. Each line in the second option is
an entire real line in the angular frequency plane. -/
def PlacementResult (p : Bool) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∀ f : Data, ∀ a : E, AtCenter p a f →
    ∀ Ω : Set E, IsOpen Ω → a ∈ Ω →
    ∀ s β : ℝ, s < 1 + α → 0 < β → β < α →
    ∀ ε τ : ℝ, 0 < ε → 0 < τ →
    (∀ r : ℝ, 0 < r → ∀ m : ℕ, ∀ (ι : Type) [Fintype ι] (φ : ι → E → ℝ),
      (∀ i, AnalyticAt ℝ (φ i) a) →
        ∃ b : Data, Placed p α s β ε τ a Ω f b ∧ Compact b ∧
          tsupport (b : E → ℝ) ⊆ Metric.ball a r ∧ Moments m b ∧ Tests.Vanishes φ b) ∧
    (∀ r : ℝ, 0 < r → ∀ m : ℕ, ∀ D : Finset E,
      ∃ b : Data, Placed p α s β ε τ a Ω f b ∧ Compact b ∧
        tsupport (b : E → ℝ) ⊆ Metric.ball a r ∧ Moments m b ∧ LineGaps D b) ∧
    (∀ K : ℝ, 0 < K → ∃ b : Data, Placed p α s β ε τ a Ω f b ∧
      Gap K b ∧ (∀ m, Moments m b) ∧
        EqOn (fourier (f+b)) (fourier f) (Metric.closedBall 0 K))

def LocalPeakResult : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∀ P : ℝ, 0 < P →
    ∀ Ω : Set E, IsOpen Ω → 0 ∈ Ω → ∀ s β : ℝ, s < 1+α → 0 < β → β < α →
    ∀ ε r : ℝ, 0 < ε → 0 < r → ∃ g : Data, Peak g ∧
      tsupport (g : E → ℝ) ⊆ Metric.ball 0 r ∧ JointSmall s β ε g ∧
        Breakdown α P g ∧ Local.Localized α 0 Ω g

namespace Insertion
open Spatial MomentCorrection

variable {p : Bool} {α r : ℝ} {a : E}

theorem lines_prescription (m : ℕ) (D : Finset E) :
    Prescription (Confined (fun q => Moments m q ∧ LineGaps D q)) := by
  apply confined_of_exterior
  intro r δ _ hd
  obtain ⟨S,hS,A,hm,hg,hc,_,hj⟩ := exterior_line_operator D m r r le_rfl hd
  exact ⟨S,hS,A,fun u => ⟨hm u,hg u⟩,hc,hj⟩

theorem lines_restore (α : ℝ) (a : E) (m : ℕ) (D : Finset E) (hr : 0 < r) :
    Restore α a (Confined (fun q => Moments m q ∧ LineGaps D q)) (fun b =>
      Compact b ∧ tsupport (b : E → ℝ) ⊆ Metric.ball a r ∧ Moments m b ∧ LineGaps D b) := by
  intro c N hc hn
  filter_upwards [moment_restore α a m hr c N hc hn] with δ h
  rintro hd q ⟨hk,hs,hm,hg⟩
  obtain ⟨hk',hs',hm'⟩ := h hd q ⟨hk,hs,hm⟩
  exact ⟨hk',hs',hm',(hg.rescale hd (perturb_apply α N hd q)).shift a⟩

theorem tests_restore (α : ℝ) (a : E) (m : ℕ) (hr : 0 < r) {ι : Type} (φ : ι → E → ℝ) :
    Restore α a (fun c δ q => Compact q ∧
      Tests.Scaled (Tests.withMoments m (fun i x => φ i (x+a))) δ q ∧
      tsupport (q : E → ℝ) ⊆ Metric.ball 0 c)
      (fun b => Compact b ∧ tsupport (b : E → ℝ) ⊆ Metric.ball a r ∧ Moments m b ∧
        Tests.Vanishes φ b) := by
  intro c N _ _
  filter_upwards [shrink_eventually hr c] with δ h
  rintro hd q ⟨hc,ht,hs⟩
  obtain ⟨hv,hm⟩ := (Tests.vanishes_withMoments m).mp (ht.perturb α N hd)
  exact ⟨Translation.compact _ (Spatial.compact hc hd (perturb_apply α N hd q)),
    physical_support α N a hd hs h,Translation.moments a hm,
    Tests.Vanishes.translate (φ := φ) (a := a) hv⟩

theorem placement (site : ∀ α : ℝ, 0 < α → α < 1 → Nonempty (Site p α)) :
    PlacementResult p := by
  intro α ha hu f a hf Ω ho hx s β hs hb hl ε τ he ht
  refine ⟨?_,?_,?_⟩
  · intro r hr m ι _ φ hφ
    exact place ha hu (site α ha hu) hf hs hb hl he ht ho hx
      (Tests.prescription (Tests.analytic_withMoments m (Tests.analytic_translate hφ)))
      (tests_restore α a m hr φ)
  · intro r hr m D
    exact place ha hu (site α ha hu) hf hs hb hl he ht ho hx
      (lines_prescription m D) (lines_restore α a m D hr)
  · intro K hk
    obtain ⟨b,hb',hg⟩ := place ha hu (site α ha hu) hf hs hb hl he ht ho hx
      gap_prescription (gap_restore α a K)
    exact ⟨b,hb',hg,Frequency.gap_moments hk hg,hg.preserves f⟩

end Insertion

theorem placed_peak : LocalPeakResult := by
  intro α ha hu P hp Ω ho hx s β hs hb hl ε r he hr
  have hd : 0 < ε/4 := by positivity
  obtain ⟨g,hg,hsup,hsm,hho,heq,hloc⟩ :=
    compact_peak.prescribe_localized ha hu hs hb hl hd hp hr ho hx
  exact ⟨g,hg,hsup,⟨_,hd,by linarith,hsm,hho⟩,AtTime.breakdown ha hu hp heq,hloc⟩

theorem placed_even : PlacementResult true :=
  Insertion.placement fun _ => Insertion.even_site

theorem placed_of_moving (core : Core.General.Statement) : PlacementResult false :=
  Insertion.placement fun _ => Insertion.moving_site core

end Gsqg.Plane

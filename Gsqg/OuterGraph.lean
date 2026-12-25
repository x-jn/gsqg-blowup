module

public import Gsqg.OuterResponseSchedule
public import Gsqg.ComparisonSlow
public import Gsqg.StripMatrixAssigned
public import Gsqg.EarlyUniform

@[expose] public section

/-! One spectrum of the late graph has to provide both the terminal
control and the assigned orientation. -/
noncomputable section

namespace Gsqg.Outer
open Set Filter StripSpace StripSource StripMap FirstStretch Scales
open ComparisonProfiles (Traces Rates)
open ComparisonExterior (Fields)
open StripVelocityCore (beta)
open StripMatrixAssigned (Oriented Matrices)
open ComparisonStability (Extra)
open scoped Topology

set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {α γ c C τ c₀ lo hi CV Cw cA CA f b lam : ℝ} {P : Weighted.Front}
  {a : Parameters} {v : Family a.enlarge (time (a.L 0))}
  {ha : 0 < a.α} {hu : a.α < 1} {hd : StripData.Conclusions a.enlarge}
  {n m N : ℕ} {s : Stage (a := a) v ha hu hd c C τ n}
  {I : Inputs s γ GevreyBump.ρ CV Cw}
  {r : Rates (a.c/2) C lo hi} {d : Fields I}
  {u : ComparisonClock.Clock s c₀ lo hi f}
  {Z Y : a.enlarge.space → LevelGraph.Point → ℝ}
  {he : P.ε ≤ 1/10} {sch : OuterProfile.Schedule} {first : ℕ → ℝ}

/-- Joint control in exactly the topology used by the outer map. -/
theorem trace_control (h : Traces P r m d u Z Y)
    (hx : Extra P (r.k a.α Cw m) a.α m (L (a.L 0) n))
    (hlo : 0 < lo)
    {U : EarlyUniform.Spectrum h.profiles} (hU : EarlyUniform.Spectral h.profiles U)
    (hm : ∀ w : h.profiles.Section, h.profiles.resolved he w →
      Matrices h.profiles w cA CA) :
    ∀ w : h.profiles.Section, h.profiles.resolved he w →
      h.profiles.Control w cA CA (beta a.α P.ε (Weighted.p P)) := by
  intro w hw
  have hc := EarlyUniform.outputs d rfl rfl hw hx hlo hU
  exact StripMatrixAssigned.control h.profiles (hm w hw) hc.1 hc.2.2

/-- One oriented late graph on the actual clock and slow solution. -/
def LateOn (P : Weighted.Front) (r : Rates (a.c/2) C lo hi) (m : ℕ)
    (d : Fields I) (u : ComparisonClock.Clock s c₀ lo hi f) : Prop :=
  ∀ K : ℝ, 0 ≤ K → ∀ Y : a.enlarge.space → LevelGraph.Point → ℝ,
    (∀ x, ComparisonSlow.Selection P m K I u x (Y x)) →
    ∃ Z, ∃ h : Traces P r m d u Z Y, Oriented h.profiles ∧
      ∃ U, EarlyUniform.Spectral h.profiles U

def Derivatives (P : Weighted.Front) (he : P.ε ≤ 1/10)
    (r : Rates (a.c/2) C lo hi) (m : ℕ) (cA CA : ℝ)
    (d : Fields I) (u : ComparisonClock.Clock s c₀ lo hi f) : Prop :=
  ∀ {Z Y} (h : Traces P r m d u Z Y), Oriented h.profiles →
    ∀ w : h.profiles.Section, h.profiles.resolved he w → Matrices h.profiles w cA CA

theorem late_control
    (hx : Extra P (r.k a.α Cw m) a.α m (L (a.L 0) n))
    (hs : ComparisonSlow.Local P m a.α C CV Cw lo hi (L (a.L 0) n))
    (hm : Derivatives P he r m cA CA d u) (hg : LateOn P r m d u)
    (hb : 2 ≤ a.L 0) (hlog : 8 ≤ Real.log (a.L 0)) (ht : 0 ≤ τ) (ht' : τ ≤ 1) :
    ∃ p : Profiles I P (r.k a.α Cw m) m c₀ lo hi, ∀ w, p.resolved he w →
      p.Control w cA CA (beta a.α P.ε (Weighted.p P)) := by
  obtain ⟨K,hK,Y,hY⟩ := ComparisonSlow.realize I u hb hlog ht ht' hs
  obtain ⟨Z,h,ho,U,hU⟩ := hg K hK Y hY
  exact ⟨h.profiles, trace_control h hx r.positive hU (hm h ho)⟩

end Gsqg.Outer

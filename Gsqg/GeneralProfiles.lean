module

public import Gsqg.GeneralClock
public import Gsqg.GeneralEarly
public import Gsqg.GeneralExterior
public import Gsqg.ComparisonProfiles

@[expose] public section

/-! Two level graphs for arbitrary signed exterior data, with a single common depth. -/

noncomputable section
namespace Gsqg.GeneralProfiles

open Set Filter GeneralInputs GeneralExterior
open GeneralClock (Clock)
open GeneralEarly (weight kernel)
open ComparisonProfiles (Rates Late Windows Terminal)
open TimeChange (freq longitudinal transverse)
open scoped Topology GraphFront

set_option maxRecDepth 20000
set_option maxHeartbeats 1100000

variable {s : Params} {lo hi f : ℝ} {P : Weighted.Front} {m : ℕ}
  {r : Rates s.c₁ s.C lo hi} {d : Fields s} {b : Clock s lo hi f}
  {Z Y : GeneralInputs.Datum s → LevelGraph.Point → ℝ}

def constants (s : Params) (r : Rates s.c₁ s.C lo hi) (m : ℕ) :=
  GeneralExterior.constants s.α s.CM s.C lo hi r.perturbation s.c₁ 2
    (m+2).factorial r.C₆ r.Dg r.constant r.positive r.range r.decay r.small
    (by norm_num) (by positivity) m

def Slow (P : Weighted.Front) (m : ℕ) (b : Clock s lo hi f) (x : GeneralInputs.Datum s)
    (Y : LevelGraph.Point → ℝ) :=
  EarlyGraph.Slow m P s.l (m+2).factorial s.I Y
    (freq f s.T x.frame.g) (weight x.frame s.α s.l s.Hp)
    (longitudinal x.frame) (transverse x.frame)
    (kernel s.α s.CM s.l) (ComparisonGeneral.restrict (b.joining x) (V₀ x))

structure Traces (P : Weighted.Front) (r : Rates s.c₁ s.C lo hi) (m : ℕ)
    (d : Fields s) (b : Clock s lo hi f) (Z Y : GeneralInputs.Datum s → LevelGraph.Point → ℝ) : Prop where
  slow : ∀ x, Slow P m b x (Y x)
  late : ∀ x, Late P s.T (b.joining x) s.α s.d
    (freq f s.T x.frame.g) (weight x.frame s.α s.l s.Hp)
    (transverse x.frame) (potential x) (Z x)
  windows : ∀ x, Windows P s.l f
    (FirstScale.duration s.c₀ f s.L) (b.joining x) s.T
    (weight x.frame s.α s.l s.Hp) (Z x)
  terminal : ∀ x, Terminal P r m s.l (b.joining x) (Z x) (Y x)

namespace Traces
variable (h : Traces P r m d b Z Y)
include h

theorem graph (x : GeneralInputs.Datum s) :
    ComparisonGeneral.Graph P x.frame (b.joining x) s.α s.d f
      (weight x.frame s.α s.l s.Hp) (Z x) (V₀ x + V₁ x) := by
  have g := h.late x
  refine ⟨g.smooth,g.odd,g.spectrum,potential x,?_,g.equation⟩
  intro t ht
  exact d.velocity_eq x t ⟨(b.join x).start.le.trans ht.1,ht.2⟩

theorem data (x : GeneralInputs.Datum s) :
    GeneralEarly.Data P (constants s r m) m x.frame s.α s.C s.CM s.l s.Hp (b.joining x)
      (FirstScale.duration s.c₀ f s.L) f x.b₀ (fun t => StripProjection.coord (x.p t) [])
      x.θ (Z x) (Y x) (V₀ x) (V₁ x) := by
  have ht := (b.join x).stop.le
  exact ⟨x.continuous,b.join x,b.frequency.1,
    ⟨(d.approximation x).1,(d.approximation x).2⟩,
    d.analytic x ht m,d.rough x ht m,
    ComparisonStability.restrict_slow (h.slow x) (b.join x).start,
    h.graph x,(h.windows x).bound,(h.terminal x).smooth,(h.terminal x).size⟩

end Traces
end Gsqg.GeneralProfiles

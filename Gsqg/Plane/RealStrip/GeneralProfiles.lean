module

public import Gsqg.GeneralProfiles
public import Gsqg.Plane.RealStrip.GeneralClock
public import Gsqg.Plane.RealStrip.GeneralEarly
public import Gsqg.Plane.RealStrip.GeneralExterior
public import Gsqg.Plane.RealStrip.ComparisonProfiles
public import Gsqg.Plane.RealStrip.ComparisonStability

@[expose] public section

noncomputable section
namespace Gsqg.Plane.RealStrip.GeneralProfiles

open Set Filter
open GeneralInputs (Params)
open Gsqg.Plane.RealStrip.GeneralExterior (Fields V₀ V₁ potential)
open Gsqg.Plane.RealStrip.GeneralClock (Clock)
open Gsqg.GeneralEarly (weight kernel)
open Gsqg.GeneralProfiles (constants)
open Gsqg.ComparisonProfiles (Rates Windows Terminal)
open Gsqg.Plane.RealStrip.ComparisonProfiles (Late)
open TimeChange (freq longitudinal transverse)
open scoped Topology GraphFront

set_option maxRecDepth 20000
set_option maxHeartbeats 1100000

variable {s : Params} {lo hi f : ℝ} {P : Weighted.Front} {m : ℕ}
  {r : Rates s.c₁ s.C lo hi} {d : Fields s} {b : Clock s lo hi f}
  {Z Y : Datum s → LevelGraph.Point → ℝ}

def Slow (P : Weighted.Front) (m : ℕ) (b : Clock s lo hi f) (x : Datum s)
    (Y : LevelGraph.Point → ℝ) :=
  EarlyGraph.Slow m P s.l (m+2).factorial s.I Y
    (freq f s.T x.frame.g) (weight x.frame s.α s.l s.Hp)
    (longitudinal x.frame) (transverse x.frame)
    (kernel s.α s.CM s.l) (Gsqg.ComparisonGeneral.restrict (b.joining x) (V₀ x))

structure Traces (P : Weighted.Front) (r : Rates s.c₁ s.C lo hi) (m : ℕ)
    (d : Fields s) (b : Clock s lo hi f) (Z Y : Datum s → LevelGraph.Point → ℝ) : Prop where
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

theorem graph (x : Datum s) :
    ComparisonGeneral.Graph P x.frame (b.joining x) s.α s.d f
      (weight x.frame s.α s.l s.Hp) (Z x) (V₀ x + V₁ x) := by
  have g := h.late x
  refine ⟨g.smooth,g.spectrum,potential x,?_,g.equation⟩
  intro t ht
  exact d.velocity_eq x t ⟨(b.join x).start.le.trans ht.1,ht.2⟩

theorem data (x : Datum s) :
    GeneralEarly.Data P (constants s r m) m x.frame s.α s.C s.CM s.l s.Hp (b.joining x)
      (FirstScale.duration s.c₀ f s.L) f x.b₀ (fun t => coord (x.p t) [])
      x.θ (Z x) (Y x) (V₀ x) (V₁ x) := by
  have ht := (b.join x).stop.le
  exact ⟨x.continuous b.valid,b.join x,b.frequency.1,
    ⟨(d.approximation x).1,(d.approximation x).2⟩,
    d.analytic x ht m,d.rough x ht m,
    ComparisonStability.restrict_slow (h.slow x) (b.join x).start,
    h.graph x,(h.windows x).bound,(h.terminal x).smooth,(h.terminal x).size⟩

end Traces

end Gsqg.Plane.RealStrip.GeneralProfiles

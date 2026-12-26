module

public import Gsqg.Plane.RealStrip.GeneralWindowsNorm
public import Gsqg.Plane.RealStrip.GeneralActual

@[expose] public section

/-!
# The unique late correction on the full real strip data space

The fixed point is unique in the specified closed ball, as a mixed
Fourier class. The physical graph, both norms and the joining trace
are evaluated at exactly that class, with the residual computed from
the four prescribed data paths.
-/

noncomputable section
open Set Filter
open scoped Topology Gsqg.GraphFront
namespace Gsqg.Plane.RealStrip.GeneralWindowsSolution

open Weighted (Front)
open GeneralInputs (Params)
open Gsqg.Plane.RealStrip.GeneralClock (Clock rate)
open Gsqg.Plane.RealStrip.GeneralWaves (Waves Correction graph start)
open Gsqg.Plane.RealStrip.GeneralExterior (Fields potential)
open Gsqg.Plane.RealStrip.GeneralSlowPath (Family)
open Gsqg.Plane.RealStrip.GeneralSolved (Priced assignedForcing assignedForcing_spec assignedForcing_source)
open Gsqg.GeneralWindowsNorm (total exponent Reserve)
open TimeChange (clock freq transverse)
open FirstScale (duration)
open StripTimes (epsilon)
open StripWave (amplitude)
open Gsqg.Plane.RealStrip.GeneralScale (Data)
open WaveAssembly (seed)

set_option maxRecDepth 20000
set_option maxHeartbeats 1850000
set_option synthInstance.maxHeartbeats 150000

variable {s : Params} {lo f U D V N R Z C' K : ℝ} {F : Front} {he : F.ε ≤ 1/10}
  {n₆ n₇ m : ℕ} {hf : CriticalBand.Thin s.α F} {b : Clock s lo U f}
  {Y : Datum s → LevelGraph.Point → ℝ}
  (A : Data b.valid.alpha b.valid.upper hf he
    s.l f s.c₀ s.c s.C s.τ U D V N R Z C' lo s.c₁ s.CV s.CM n₆ n₇ m)
  (w : Waves F he b U D V N) (y : Family F m K b Y) (d : Fields s) (hd : 8 ≤ s.d)

/-- The forcing in the fixed point equation is specified on the full
ball, even when the equation is tested at a competitor. -/
def Fixed (i : Datum s)
    (v : RealStrip.Correction.Space F (GeneralWaves.params A.scale.prepared w i)) : Prop :=
  ‖v‖ ≤ LateContraction.ball s.Q ∧
    RealStrip.Correction.rep v =ᵐ[Mixed.mixed]
      (A.scale.prepared.problem (w.trace i)).result (GeneralSolved.forcing A w y d hd i v)

structure Solution (z : Correction A.scale.prepared w) : Prop where
  fixed : ∀ i, Fixed A w y d hd i (z i)
  unique : ∀ i v, Fixed A w y d hd i v → v = z i
  admissible : ∀ i, LevelGraph.Admissible F.ε (Icc (b.joining i) s.T)
    (Weighted.p F) (graph w Y z i)
  late : ∀ i, ComparisonProfiles.Late F s.T (b.joining i) s.α s.d
    (freq f s.T i.frame.g) (rate i) (transverse i.frame) (potential i) (graph w Y z i)
  windows : ∀ i, ∀ t ∈ Icc (b.joining i) s.T,
    let S := duration s.c₀ f s.L
    let u := clock s.T (rate i) t
    let r := amplitude s.L f u
    let h := freq f s.T i.frame.g t
    let Z₀ := fun x j => graph w Y z i ((t,x),j)
    (u ∈ Icc (start b i) (-S) → total F h Z₀ ≤ epsilon s.l ^ 2) ∧
    (u ∈ Icc (-S) 0 → total F h
      (fun x j => Z₀ x j - r * WavePhase.first F (seed w.g 0) x j) ≤
      (s.L ^ 75)⁻¹ * r + epsilon s.l ^ 2)
  terminal : ∀ i,
    let G := fun p : Point => graph w Y z i ((b.joining i,p.1),p.2) -
      Y i ((b.joining i,p.1),p.2)
    ∀ a c : ℕ, a+c ≤ m → ∀ p ∈ interior (LevelComparison.domain F.ε),
      |Partials.mixed a c G p| ≤ s.Q ^ exponent s.α n₆ m * LevelComparison.errorWeight s.c₀ n₆ s.l
  selected : GeneralWindowsTraces.Selected A.scale.toData w z
  stable : ∀ (u : ℕ → Datum s) x, Tendsto u atTop (𝓝 x) →
    Gsqg.EarlySpectral.Primed (GeneralWaves.spectrum w z) x u

/-- The contraction supplies a unique Fourier class for each datum.
The slope condition follows from the analytic mass of that graph. -/
theorem of_priced (h : ∀ i, Priced A w y d hd i)
    (hR : Reserve s.α s.c₀ U D N n₆ n₇ s.l) :
    ∃ z : Correction A.scale.prepared w, Solution A w y d hd z := by
  let E := assignedForcing A w y d hd h
  obtain ⟨hc,hl⟩ := assignedForcing_spec A w y d hd h
  refine ⟨E.solution,?_,?_,?_,hl,
    GeneralWindowsNorm.st_Zbd A.scale.toData y E.solution hR E.selected,
    GeneralWindowsNorm.st_Zs0 (Y := Y) A.scale.toData E.solution E.selected,E.selected,E.limit hc⟩
  · intro i
    exact ⟨E.bound i,by
      rw [← assignedForcing_source A w y d hd h i]
      exact (E.fixed i).2.2⟩
  · intro i v hv
    apply E.unique i v hv.1
    rw [show (E i).f = _ from assignedForcing_source A w y d hd h i]
    exact hv.2
  · intro i
    obtain ⟨μ,u,hm,hb,hZ⟩ := (hl i).spectrum
    exact LevelVelocity.of_mass F.small.1 he (LevelVelocity.smooth_p F).continuous
      (Weighted.p_odd F) (LevelVelocity.support_p F) (hl i).smooth hm hb hZ

end Gsqg.Plane.RealStrip.GeneralWindowsSolution

module

public import Gsqg.GeneralWindowsNorm
public import Gsqg.GeneralActual

@[expose] public section

/-!
# Proposition 5.9 on arbitrary strip data

The fixed point is unique in the specified closed ball, as a mixed
Fourier class. The physical graph, both norms and the joining trace
are evaluated at exactly that class, with the residual computed from
the four prescribed data paths.
-/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology Gsqg.GraphFront ContDiff
namespace Gsqg.GeneralWindowsSolution

open Weighted (Front)
open GeneralInputs (Params)
open GeneralClock (Clock rate)
open GeneralWaves (Waves Correction graph start)
open GeneralExterior (Fields potential)
open GeneralSlowPath (Family)
open GeneralForcingFamily (assigned)
open GeneralSolved (Forcing Priced)
open GeneralWindowsNorm (total exponent Reserve)
open LateSourcePhysical (source)
open LateSpectralLimit (Disc)
open LateSpectralInput (read)
open LateSourceBridge (path)
open TimeChange (clock freq transverse)
open FirstScale (duration)
open LevelGraph (bands)
open StripTimes (epsilon)
open StripWave (amplitude)
open GeneralScale (Data)
open WaveAssembly (seed)

set_option maxRecDepth 20000
set_option maxHeartbeats 1850000
set_option synthInstance.maxHeartbeats 150000

variable {s : Params} {lo f U D V N R Z C' K : ℝ} {F : Front} {he : F.ε ≤ 1/10}
  {n₆ n₇ m : ℕ} {hf : CriticalBand.Thin s.α F} {b : Clock s lo U f}
  {Y : GeneralInputs.Datum s → LevelGraph.Point → ℝ}
  (A : Data b.valid.alpha b.valid.upper hf he
    s.l f s.c₀ s.c s.C s.τ U D V N R Z C' lo s.c₁ s.CV s.CM n₆ n₇ m)
  (w : Waves F he b U D V N) (y : Family F m K b Y) (d : Fields s) (hd : 8 ≤ s.d)

/-- The forcing in the fixed point equation is specified on the full
ball, even when the equation is tested at a competitor. -/
def Fixed (i : GeneralInputs.Datum s)
    (v : LateSpace.Space F (GeneralWaves.params A.scale.prepared w i)) : Prop :=
  let r := A.scale.prepared
  let j := w.trace i
  let G := assigned w y d i
  let rhs := source b.valid.alpha b.valid.upper hd j.κ
    (fun z => read (path r j he hd G z))
  ‖v‖ ≤ LateContraction.ball s.Q ∧
    LateSpace.rep v =ᵐ[Mixed.mixed] (r.problem j).result (rhs v)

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
  selected : GeneralWindowsTraces.Selected A.scale w z
  stable : ∀ (u : ℕ → GeneralInputs.Datum s) x, Tendsto u atTop (𝓝 x) →
    EarlySpectral.Primed (GeneralWaves.spectrum w z) x u

open GeneralExteriorIdentity (model)

/-- The contraction supplies a unique Fourier class for each datum.
The slope condition follows from the analytic mass of that graph. -/
theorem of_priced (h : ∀ i, Priced A w y d hd i)
    (hR : Reserve s.α s.c₀ U D N n₆ n₇ s.l) :
    ∃ z : Correction A.scale.prepared w, Solution A w y d hd z := by
  let r := A.scale.prepared
  let E : Forcing r w := fun i => LateSourceAssembly.data r (w.trace i) hd (h i).2.1
  have hl : E.Evolves Y := by
    intro i
    obtain ⟨hR,heq⟩ := LateSourceAssembly.solution r (w.trace i) hd (h i).2.1
    exact GeneralEvolution.assigned A w y d i hd (E.bound i) (E.data i) hR heq
      ((h i).2.2 ⟨E.solution i,mem_closedBall_zero_iff.mpr (E.bound i)⟩)
  refine ⟨E.solution,fun i => ⟨E.bound i,(E i).equation.2.1⟩,?_,?_,hl,
    GeneralWindowsNorm.st_Zbd A.scale y E.solution hR E.selected,
    GeneralWindowsNorm.st_Zs0 (Y := Y) A.scale E.solution E.selected,E.selected,?_⟩
  · intro i v hv
    let v' : Disc F (r.params (w.trace i)) := ⟨v,mem_closedBall_zero_iff.mpr hv.1⟩
    have hv' : (E i).strip.Solves v' := hv.2
    exact congrArg Subtype.val ((E i).strip.exists_unique.unique hv' (E i).strip.solves)
  · intro i
    obtain ⟨μ,u,hm,hb,hZ⟩ := (hl i).spectrum
    exact LevelVelocity.of_mass F.small.1 he (LevelVelocity.smooth_p F).continuous
      (Weighted.p_odd F) (LevelVelocity.support_p F) (hl i).smooth hm hb hZ
  apply E.limit
  obtain ⟨ρ,hρ,hr,C,hC⟩ := GeneralForcingFamily.analytic w y
    (GeneralExteriorIdentity.path b (model d).smooth) (GeneralExteriorIdentity.path b (model d))
  intro i t hi
  exact LateSourceLimit.common (H := assigned w y d) he hd E
    (fun _ _ => rfl) (fun _ _ => rfl) (w.trace_limit hi)
    (GeneralForcingFamily.assigned_converges w y d hi) hρ hr hC (h i).1

end Gsqg.GeneralWindowsSolution

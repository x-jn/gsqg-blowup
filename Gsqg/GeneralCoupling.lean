module

public import Gsqg.GeneralSlowPath
public import Gsqg.GeneralWaves
public import Gsqg.ComparisonSourceScale
public import Gsqg.SourceCouplingSlow
public import Gsqg.LateAssignedTransport

@[expose] public section

/-!
# The two coupling windows for arbitrary ordinary-strip data

The slow Fourier density uses the selected inverse clock of the
datum. The first harmonic and tail use that clock's frequency. Their
atoms are never counted in the slow input. The two source envelopes
retain the integrated time supremum on the moving closed windows.
-/

noncomputable section
namespace Gsqg.GeneralCoupling
open Set MeasureTheory Filter
open Weighted (Front)
open GeneralInputs (Params)
open GeneralClock (Clock rate)
open GeneralWaves (Waves strip params)
open GeneralSlowPath (Family)
open ComparisonSourceScale (Data)
open ComparisonLateOn (Λ time_eq)
open TimeChange (freq physical)
open SlowFixedContinuous (retime)
open StripWaveTail (coeff)
open WaveAssembly (seed)
open SourceShearWindows (inverseClock)
open SourceCouplingSlow (path loss)
open SourceCouplingInputs (Stage Packet FieldPath)

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

variable {s : Params} {lo f U D V N R Z C' B K : ℝ}
    {F : Front} {he : F.ε ≤ 1/10} {hf : CriticalBand.Thin s.α F}
    {m n₆ n₇ k : ℕ} {b : Clock s lo U f}
    {Y : GeneralInputs.Datum s → LevelGraph.Point → ℝ}

abbrev slow (y : Family F m K b Y) (x : GeneralInputs.Datum s) : FieldPath F :=
  path F (show 1 ≤ m+2 by omega) (y.u x)
    (inverseClock (retime (y.p x)) (b.joining x) (rate x))

theorem slow_int (y : Family F m K b Y) (x : GeneralInputs.Datum s) (t : ℝ) (j : ℤ) :
    slow y x t j = 0 := SourceCouplingSlow.path_int _ _ _

variable (A : Data b.valid.alpha b.valid.upper hf he s.l f s.c₀ s.c s.C s.τ U D V N R Z C'
    lo B s.CM n₆ n₇ k)
    (w : Waves F he b U D V N) (y : Family F m K b Y) (x : GeneralInputs.Datum s)

/-- The clock used by the solution of the slow equation, including the
terminal endpoint and the junction, is the one in the source estimates. -/
theorem stage :
    Stage (params A.prepared w x) (w.trace x).κ (slow y x)
      (w.z x) (coeff w.tower) (seed w.g 1)
      f (loss lo) U V D N (Λ s.α) s.l := by
  let p := retime (y.p x)
  let j := strip b x
  have hc := (b.join x).late
  have hd : 0 ≤ b.joining x := (b.join x).start.le
  have heq (t : p.I) : p.scale t = freq f p.T x.frame.g t :=
    ((y.witness x).scale t t.property).1
  have hT : 0 ≤ FirstScale.duration s.c₀ f s.L := A.prepared.pos.le.trans_eq (time_eq _ _ _)
  obtain ⟨ht,hs⟩ := SourceShearWindows.physical_frequency (p₀ := p) hc hd hT heq
  have hfinal : p.scale p.T = f := by
    have h₀ := hc.coefficients.final
    rw [Function.comp_apply,hc.rescale.final] at h₀
    exact (heq ⟨_,p.time_pos.le,le_rfl⟩).trans h₀
  have hk (r : ℝ) (hr : r ∈ Icc j.start 0) :
      j.κ r = p.scale (inverseClock p (b.joining x) (rate x) r) := by
    have h := hc.rescale.back hr
    rw [heq,inverseClock,SlowStrip.Scales.clamp,projIcc_of_mem _ (show
      physical (b.joining x) p.T (rate x) r ∈ p.I from ⟨hd.trans h.1,h.2⟩)]
    rfl
  refine SourceCouplingSlow.stage (by omega) (y.witness x).result w.lower A.frequency.1
    hfinal ht hk (fun r hr => (hs r hr).trans_eq (hk r hr).symm) le_rfl
    (w.mode x).continuous w.frozen.tail.major ?_ A.prices.mode
    (LateAssignedTransport.rate_eq _ _) rfl
  change StripWaveAssembly.SourceReady j.start (LateParameters.T s.l f s.c₀)
    s.Q s.L f (Λ s.α) U D V N (StripTimes.epsilon s.l) j.κ (w.z x)
    (seed w.g 1) (coeff w.tower)
  rw [time_eq]
  exact w.ready x

/-- In this packet the slow cost is uniform on the entire interval.
Both wave pieces have distinct early and late budgets. -/
def packet : Packet (params A.prepared w x) (w.trace x).κ (slow y x)
    (w.z x) (coeff w.tower) f (loss lo) U V N :=
  SourceCouplingInputs.packet rfl (LateClock.physical A.prepared (w.trace x))
    (stage A w y x)

/-- Identifying the two forms of the window parameters transports all
weights, including the assigned time-dependent analytic radius. -/
theorem physical_eq {a T₁ T₂ Q L μ h₁ h₂ r₀ ω δ Λ' : ℝ}
    {lam shear : ℝ → ℝ}
    {v₁ : EvolutionPhysical.Slab a T₁ Q Λ' f lam shear}
    {v₂ : EvolutionPhysical.Slab a T₂ Q Λ' f lam shear}
    {u₁ : StripLinearSplit.Weights Q μ T₁ h₁ r₀ ω δ n₆ n₇}
    {u₂ : StripLinearSplit.Weights Q μ T₂ h₂ r₀ ω δ n₆ n₇}
    {hL : 1 ≤ L} {t₁ : 0 < T₁} {t₂ : 0 < T₂}
    (ht : T₁ = T₂) (hh : h₁ = h₂) :
    LateSpace.Params.physical v₁ u₁ hL t₁ = LateSpace.Params.physical v₂ u₂ hL t₂ := by
  subst T₂ h₂
  rfl

/-- The common scale also pays for the two tail terms. In particular
the cutoff exponent is CM itself. -/
theorem paid : ∃ hd : 8 ≤ s.d, SourceTailInitial.Paid hd (w.trace x).κ
    w.tower (params A.prepared w x) (w.z x) := by
  obtain ⟨hd,hp⟩ := A.price
  have prices := A.prepared.prices
  rw [LateAssignedTransport.rate_eq,time_eq] at prices
  let j := strip b x
  obtain ⟨hL,hT,hPaid⟩ := hp A.frequency j.data A.prices.mode w.frozen
    (w.mode x).continuous (w.ready x) prices
  have heq : params A.prepared w x =
      LateSpace.Params.physical j.data prices.weights hL hT :=
    physical_eq (time_eq _ _ _) (LateAssignedTransport.rate_eq _ _)
  refine ⟨hd,?_⟩
  rw [heq]
  exact hPaid

end Gsqg.GeneralCoupling

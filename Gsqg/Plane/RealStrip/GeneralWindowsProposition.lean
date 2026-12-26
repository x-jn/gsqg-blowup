module

public import Gsqg.Plane.RealStrip.GeneralWindowsFrequency
public import Gsqg.Plane.RealStrip.GeneralWindowsResult
public import Gsqg.Plane.RealStrip.GeneralActualStage

@[expose] public section

/-!
# Real strip solutions at the prescribed frequency

Select one slow family and a single frozen tower, then solve the
actual fixed point equation for every admissible datum. Neither the
choice of frequency nor the two integer exponents depend on the
order of the terminal comparison. The chosen order enters only
through the lower threshold on l.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.GeneralWindowsProposition

open Set Filter
open Weighted (Front)
open GeneralInputs (Params Valid)
open Gsqg.Plane.RealStrip.GeneralClock (Clock)
open Gsqg.Plane.RealStrip.GeneralExterior (Fields)
open Gsqg.Plane.RealStrip.GeneralScale (Data)
open Gsqg.GeneralWindowsNorm (Reserve)
open StripTimes (nextScale)
open StripWave (mu)
open CriticalBand (Thin)
open scoped Topology

set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {s : Params} {α k r p a₀ C₂ ψ t lo f U D V N R Z C' : ℝ}
  {F : Front} {he : F.ε ≤ 1/10} {n₆ n₇ m : ℕ} {ha : 0 < α} {hu : α < 1}

/-- The selector built from the actual forcing of this family. -/
abbrev Result.assigned (h : Result s F he lo f U D V N R Z C' n₆ n₇ m) :
    GeneralSolved.Forcing h.A.scale.prepared h.w :=
  GeneralSolved.assignedForcing h.A h.w h.y h.d h.hd
    (GeneralSolved.estimates h.A h.w h.y h.d h.hd)

theorem Result.assigned_source (h : Result s F he lo f U D V N R Z C' n₆ n₇ m)
    (i : Datum s) : (h.assigned i).f = GeneralSolved.forcing h.A h.w h.y h.d h.hd i :=
  GeneralSolved.assignedForcing_source h.A h.w h.y h.d h.hd
    (GeneralSolved.estimates h.A h.w h.y h.d h.hd) i

/-- Uniqueness identifies the correction in any result with the one
constructed directly by the spectral selector. -/
theorem Result.solution_eq (h : Result s F he lo f U D V N R Z C' n₆ n₇ m) :
    h.z = h.assigned.solution := by
  funext i
  apply Eq.symm
  apply (h.fixed_iff i _).mp
  rw [← h.assigned_source i]
  exact ⟨h.assigned.bound i,(h.assigned.fixed i).2.2⟩

theorem Result.source_regular (h : Result s F he lo f U D V N R Z C' n₆ n₇ m)
    (i : Datum s) :
    RealStrip.Correction.Regular (GeneralWaves.params h.A.scale.prepared h.w i)
      (GeneralSolved.forcing h.A h.w h.y h.d h.hd i (h.z i)) := by
  rw [h.solution_eq,← h.assigned_source i]
  exact (h.assigned.fixed i).2.1

/-- At zero exterior fields the chosen source acts through the very
same selector, at every frequency and on the same time interval. -/
theorem Result.fixed_base (h : Result s F he lo f U D V N R Z C' n₆ n₇ m)
    (i : Datum s) :
    let i₀ := ofSymmetric (i.base h.b.valid)
    let N₀ := GeneralSolved.forcing h.A h.w h.y h.d h.hd i₀ (h.z i₀)
    ‖h.z i₀‖ ≤ LateContraction.ball s.Q ∧
    RealStrip.Correction.Regular (GeneralWaves.params h.A.scale.prepared h.w i) N₀ ∧
    RealStrip.Correction.rep (h.z i₀) =ᵐ[Mixed.mixed]
      (h.A.scale.prepared.problem (h.w.trace i)).result N₀ := by
  intro i₀ N₀
  exact ⟨(h.solution.fixed i₀).1,h.source_regular i₀,(h.solution.fixed i₀).2⟩

theorem realize (b : Clock s lo U f)
    {hf : Thin s.α F}
    (A : Data b.valid.alpha b.valid.upper hf he s.l f s.c₀ s.c s.C s.τ U D V N R Z C'
      lo s.c₁ s.CV s.CM n₆ n₇ m)
    (d : Fields s) (hs : GeneralSlow.Local F m s.α s.C s.CV s.CM lo U s.l)
    (hR : Reserve s.α s.c₀ U D N n₆ n₇ s.l) :
    Nonempty (Result s F he lo f U D V N R Z C' n₆ n₇ m) := by
  obtain ⟨w⟩ := GeneralWaves.realize b A.scale.regular A.scale.wave
  obtain ⟨K,hK,Y,⟨y⟩⟩ := GeneralSlowPath.family b hs
  obtain ⟨hd,_⟩ := A.scale.price
  obtain ⟨z,hz⟩ := GeneralWindowsSolution.of_priced A w y d hd
    (GeneralSolved.estimates A w y d hd) hR
  exact ⟨⟨b,hf,A,d,hd,w,K,hK,Y,y,z,hz⟩⟩

/-- The lower bound on the scale is independent of the duration,
height, physical width and all four paths. -/
theorem st_z (S : UniformSelection.Selection ha hu k r p a₀ C₂ ψ t U) :
    ∃ η > 0, ∃ hη : η ≤ ψ, ∀ F : Front, ∀ hF : F.ε ≤ η, ∀ hf : Thin α F,
    ∃ he : F.ε ≤ 1/10, ∀ {c C τ c₀ c₁ CV CM : ℝ},
    0 < c → 1 ≤ C → 0 < τ → 0 < c₀ → c₀ ≤ 1 → 0 < c₁ → c₀ ≤ c₁/16 →
    1 ≤ CV → 1 ≤ CM → ∃ R Z C' D V N : ℝ, ∃ n₆ n₇ : ℕ, 0 < V ∧ 0 ≤ N ∧ ∀ m : ℕ, 1 ≤ m →
    ∀ᶠ l : ℝ in atTop,
      let f := (S.data F (hF.trans hη) hf).frequency (mu (nextScale l))
      ∀ {s : Params}, Valid s → s.α = α → s.c = c → s.C = C → s.τ = τ →
      s.c₀ = c₀ → s.c₁ = c₁ → s.CV = CV → s.CM = CM → s.l = l →
      Nonempty (Result s F he (3/4*t) f U D V N R Z C' n₆ n₇ m) := by
  obtain ⟨η,hη,hη',hs⟩ := GeneralWindowsFrequency.uniform S
  refine ⟨η,hη,hη',?_⟩
  intro P hP hf
  obtain ⟨he,hs⟩ := hs P hP hf
  refine ⟨he,?_⟩
  intro c C τ c₀ c₁ CV CM hc hC ht h₀ h₀' h₁ hle hv hm
  obtain ⟨R,Z,C',D,V,N,n₆,n₇,hV,hN,hs⟩ := hs hc hC ht h₀ h₀' h₁ hle hv hm
  refine ⟨R,Z,C',D,V,N,n₆,n₇,hV,hN,?_⟩
  intro m hm'
  have hlo : 0 < 3/4*t := mul_pos (by norm_num) S.lower
  have hlh : 3/4*t ≤ U := le_trans (by linarith [S.lower] : 3/4*t ≤ t)
    ((S.span P hf).1.trans (S.span P hf).2)
  filter_upwards [hs m hm',GeneralSlow.local_bounds P he m ha hu hC hv hm hlo hlh,
    GeneralClock.uniform ha hu hc hC hlo hlh ht h₀,GeneralExterior.uniform ha hu hv hm]
    with l h hslow hclock hfield
  intro f s hvalid ea ec eC et ec₀ ec₁ ev eM el
  obtain ⟨b⟩ := hclock hvalid ea ec eC et ec₀ el f h.2.scale.frequency
  have hd := hfield ea ev eM el hvalid
  subst α c C τ c₀ c₁ CV CM l
  exact realize b h.2 hd hslow h.1

end Gsqg.Plane.RealStrip.GeneralWindowsProposition

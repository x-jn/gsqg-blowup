module

public import Gsqg.GeneralWindowsFrequency
public import Gsqg.GeneralWindowsSolution
public import Gsqg.GeneralActualStage

@[expose] public section

/-!
# Proposition 5.9 at the prescribed frequency

Select one slow family and a single frozen tower, then solve the
actual fixed point equation for every admissible datum. Neither the
choice of frequency nor the two integer exponents depend on the
order of the terminal comparison. The chosen order enters only
through the lower threshold on l.
-/

noncomputable section
namespace Gsqg.GeneralWindowsProposition

open Set Filter
open Weighted (Front)
open GeneralInputs (Params Valid)
open GeneralClock (Clock)
open GeneralWaves (Waves Correction)
open GeneralSlowPath (Family)
open GeneralExterior (Fields)
open GeneralScale (Data)
open GeneralWindowsNorm (Reserve)
open GeneralWindowsSolution (Solution)
open StripTimes (nextScale)
open StripWave (mu)
open CriticalBand (Thin)
open scoped Topology

set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {s : Params} {α k r p a₀ C₂ ψ t lo f U D V N R Z C' : ℝ}
  {F : Front} {he : F.ε ≤ 1/10} {n₆ n₇ m : ℕ} {ha : 0 < α} {hu : α < 1}

structure Result (s : Params) (F : Front) (he : F.ε ≤ 1/10)
    (lo f U D V N R Z C' : ℝ) (n₆ n₇ m : ℕ) where
  b : Clock s lo U f
  hf : Thin s.α F
  A : Data b.valid.alpha b.valid.upper hf he s.l f s.c₀ s.c s.C s.τ U D V N R Z C'
    lo s.c₁ s.CV s.CM n₆ n₇ m
  d : Fields s
  hd : 8 ≤ s.d
  w : Waves F he b U D V N
  K : ℝ
  nonneg : 0 ≤ K
  Y : GeneralInputs.Datum s → LevelGraph.Point → ℝ
  y : Family F m K b Y
  z : Correction A.scale.prepared w
  solution : Solution A w y d hd z

/-- The same forcing as in (st:src) is evaluated at the proposed
competitor. Uniqueness uses the closed-ball norm. -/
theorem Result.fixed_iff (h : Result s F he lo f U D V N R Z C' n₆ n₇ m)
    (i : GeneralInputs.Datum s)
    (v : LateSpace.Space F (GeneralWaves.params h.A.scale.prepared h.w i)) :
    (‖v‖ ≤ LateContraction.ball s.Q ∧ LateSpace.rep v =ᵐ[Mixed.mixed]
      (h.A.scale.prepared.problem (h.w.trace i)).result
        (GeneralSolved.forcing h.A h.w h.y h.d h.hd i v)) ↔ v = h.z i := by
  refine ⟨h.solution.unique i v,?_⟩
  rintro rfl
  exact h.solution.fixed i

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
    1 ≤ CV → 1 ≤ CM → ∃ R Z C' D V N : ℝ, ∃ n₆ n₇ : ℕ, ∀ m : ℕ, 1 ≤ m →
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
  obtain ⟨R,Z,C',D,V,N,n₆,n₇,hs⟩ := hs hc hC ht h₀ h₀' h₁ hle hv hm
  refine ⟨R,Z,C',D,V,N,n₆,n₇,?_⟩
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

end Gsqg.GeneralWindowsProposition

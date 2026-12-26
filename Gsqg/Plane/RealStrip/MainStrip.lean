module

public import Gsqg.Plane.RealStrip.Center
public import Gsqg.Plane.RealStrip.Finishing
public import Gsqg.Plane.RealStrip.GeneralMatrixSolved
public import Gsqg.Plane.RealStrip.GeneralMatrixMoved
public import Gsqg.Plane.RealStrip.SampleSolved

@[expose] public section

/-!
# The real ordinary strip at a moving point

The profile and shear constants are selected before the four physical
data paths and the additional offset. All conclusions arise from the
same selected scalar, including the velocity at the reference point.
-/

noncomputable section
namespace Gsqg.Plane.RealStrip.GeneralStrip

open Set Filter
open Weighted (Front)
open CriticalBand (Thin)
open GeneralInputs (Params Valid)
open Gsqg.Plane.RealStrip.GeneralMatrixProfiles (At branchRates Output)
open Gsqg.Plane.RealStrip.GeneralWindowsProposition (Result)
open Gsqg.Plane.RealStrip.GeneralWaves (graph)
open Gsqg.EarlyLate (joined)
open GevreyBump (ρ)
open LevelVelocity (Kd)
open StripTimes (nextScale epsilon)
open StripWave (mu)
open OuterProfile (schedule)

set_option maxRecDepth 28000
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 150000

variable {α k r p a₀ C₂ ψ t U : ℝ} {ha : 0 < α} {hu : α < 1}

theorem realization {s : Params} {F : Front} {he : F.ε ≤ 1/10}
    {lo f D V N R Z C' cA CA cB CB E : ℝ} {n₆ n₇ m : ℕ} {Cn Bn : ℕ → ℝ}
    (h : Result s F he lo f U D V N R Z C' n₆ n₇ m)
    (ht : At F (branchRates h.b) h.b cA CA Cn)
    (hl : GeneralOutputsAssembly.Local F he
      (Gsqg.GeneralProfiles.constants s (branchRates h.b) m) s.α s.γ s.CM m s.l)
    (heps : epsilon s.l ≤ 1/100) (hcB : cB ≤ cA) (hCB : CA ≤ CB) (hBn : ∀ n, Cn n ≤ Bn n)
    (hD : UniformReadout s E) (hM : UniformMatrix F s f cA CA cB CB Cn Bn)
    (hc : ∀ w, Output F he (branchRates h.b) m h.b (graph h.w h.Y h.z) h.Y w →
      ∀ x : Datum s, ∀ t ∈ s.I,
        ‖Kd ρ s.α s.d (joined F (fun i : Datum s => i.frame) f (graph h.w h.Y h.z) w x t) 0‖ ≤
          epsilon s.l ^ (5/4:ℝ)) :
    Realized F he s lo U f cB CB E Bn m := by
  obtain ⟨w,hw,hs⟩ := GeneralMatrixSolved.select_output h.A.scale.toData h.y h.z h.d ht hl
    h.solution.selected h.solution.late h.solution.stable
  exact ⟨h.b,_,_,assemble heps hcB hCB hBn hD hM hs.scalar hs.matrix hs.outputs
    (initial_eq h.b F (graph h.w h.Y h.z) w) hs.continuous (hc w hw)⟩

theorem selected (S : UniformSelection.Selection ha hu k r p a₀ C₂ ψ t U) :
    ∃ δ > 0, ∀ F : Front, F.ε ≤ δ → ∀ hF : F.ε ≤ ψ, ∀ hf : Thin α F,
      Statement S F hF hf := by
  obtain ⟨η,hη,_,hs⟩ := GeneralWindowsProposition.st_z S
  obtain ⟨ε,hε,hm⟩ := GeneralMatrixProfiles.uniform ha hu
  refine ⟨min η ε,lt_min hη hε,?_⟩
  intro F h hF hf
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp h
  obtain ⟨he,hz⟩ := hs F h₁ hf
  have hlo : 0 < 3/4*t := mul_pos (by norm_num) S.lower
  have hlh : 3/4*t ≤ U := le_trans (by linarith [S.lower] : 3/4*t ≤ t)
    ((S.span F hf).1.trans (S.span F hf).2)
  obtain ⟨hb,hb',cA,CA,hcA,hCA,hm⟩ := hm F he h₂ _ _ hlo hlh
  obtain ⟨E,hE,hread⟩ := Sample.readout ha hu
  obtain ⟨cB,CB,hcB,hcB',hCB,hmove⟩ := GeneralMatrixMoved.uniform ha hu hcA hCA
  refine ⟨he,hb,hb',cB,CB,E,hcB,hcB'.trans (hCA.trans hCB),hE,?_⟩
  intro c C c₀ c₁ CM hc hC h₀ h₁ h₁' hle hM
  obtain ⟨Cn,hCn,hm⟩ := hm c C c₀ c₁ CM hc hC h₀ h₁ hM
  obtain ⟨Bn,hBn,hmove⟩ := hmove Cn
  refine ⟨Bn,fun i => (hCn i).trans_le (hBn i),?_⟩
  intro τ CV γ ht hv hg
  obtain ⟨R,Z,C',D,V,N,n₆,n₇,hV,hN,hz⟩ := hz hc hC ht h₀ (by linarith) h₁ hle hv hM
  have hvel := center ha hu F he hf c C τ h₀ h₁ hle hv hM hlo U hV hN R Z C' D n₆ n₇
  have heps : ∀ᶠ l : ℝ in atTop, epsilon l ≤ 1/100 :=
    SourceCutoff.epsilon_tends.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/100))
  let Good := fun (m : ℕ) (l : ℝ) => ∀ {s : Params}, Valid s →
      s.α = α → s.c = c → s.C = C → s.c₀ = c₀ → s.c₁ = c₁ → s.CM = CM →
      s.τ = τ → s.CV = CV → s.γ = γ → s.l = l →
      Realized F he s (3/4*t) U ((S.data F hF hf).frequency (mu (nextScale l)))
        cB CB E Bn m
  suffices hg' : ∀ n : ℕ, ∀ᶠ l in atTop, Good (n+2) l by
    obtain ⟨σ,hσ⟩ := schedule hg'
    exact ⟨σ,σ.order_tendsto,hσ⟩
  intro n
  filter_upwards [hz (n+2) (by omega),hm τ CV γ ht hv hg n,hvel,heps,hmove]
    with l hz' hm' hc' he' hmove'
  intro s hv' ea ec eC ec₀ ec₁ eM et ev eg el
  obtain ⟨z⟩ := hz' hv' ea ec eC et ec₀ ec₁ ev eM el
  obtain ⟨_,_,ht',hl⟩ := hm' hv' ea ec eC ec₀ ec₁ eM et ev eg el _ z.b.frequency
  have hε' : epsilon s.l ≤ 1/100 := el.symm ▸ he'
  refine realization z ht' hl hε' hcB' hCB hBn (hread (s := s) ea (hε'.trans (by norm_num))) ?_
    (hc' z ea ec eC et ec₀ ec₁ ev eM el)
  intro ν W hr
  rw [← ea,← el] at hmove'
  exact hmove' s.d_pos hr

/-- All scalar choices precede the datum. The profile may be chosen
under any prescribed positive thickness cap. -/
theorem proposition (ha : 0 < α) (hu : α < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ k r p a₀ C₂ ψ t U : ℝ,
    ∃ S : UniformSelection.Selection ha hu k r p a₀ C₂ ψ t U,
    ∃ F : Front, F.ε ≤ ε ∧ ∃ hF : F.ε ≤ ψ, ∃ hf : Thin α F, Statement S F hF hf := by
  obtain ⟨k,r,p,a₀,C₂,ψ,t,U,S⟩ := UniformSelection.selection ha hu
  obtain ⟨δ,hδ,h⟩ := selected S
  obtain ⟨F,he,hF,hf⟩ := S.compatible_front (lt_min hε hδ)
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp he
  exact ⟨k,r,p,a₀,C₂,ψ,t,U,S,F,h₁,hF,hf,h F h₂ hF hf⟩

end Gsqg.Plane.RealStrip.GeneralStrip

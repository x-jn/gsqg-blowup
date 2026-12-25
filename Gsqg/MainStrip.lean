module

public import Gsqg.GeneralWindowsProposition
public import Gsqg.GeneralMatrixSolved
public import Gsqg.OuterProfile

@[expose] public section

/-!
# Proposition 5.1 on the full domain of the four data paths

The inverse growth branch fixes the frequency before the choice of data.
The order schedule is common to every admissible height, time and width.
For each scale we use the same spectral correction for all five clauses.
-/

noncomputable section
namespace Gsqg.GeneralStrip
open Set Filter
open Weighted (Front)
open CriticalBand (Thin)
open GeneralInputs (Params Valid)
open GeneralClock (Clock)
open GeneralMatrixSolved (Solved)
open GeneralMatrixProfiles (At branchRates)
open GeneralWindowsProposition (Result)
open StripTimes (nextScale)
open StripWave (mu)
open OuterProfile (Schedule schedule)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {α k r p a₀ C₂ ψ t U : ℝ} {ha : 0 < α} {hu : α < 1}

def Realized (F : Front) (he : F.ε ≤ 1/10) (s : Params) (lo U f cA CA : ℝ)
    (Cn : ℕ → ℝ) (m : ℕ) : Prop :=
  ∃ b : Clock s lo U f, ∃ W : GeneralInputs.Datum s → Path,
    ∃ q₀ : GeneralInputs.Datum s → Field, Solved F he b m cA CA Cn W q₀

theorem realization {s : Params} {F : Front} {he : F.ε ≤ 1/10}
    {lo f D V N R Z C' cA CA : ℝ} {n₆ n₇ m : ℕ} {Cn : ℕ → ℝ}
    (h : Result s F he lo f U D V N R Z C' n₆ n₇ m)
    (ht : At F (branchRates h.b) h.b cA CA Cn)
    (hl : GeneralOutputsAssembly.Local F he
      (GeneralProfiles.constants s (branchRates h.b) m) s.α s.γ s.CM m s.l) :
    Realized F he s lo U f cA CA Cn m :=
  ⟨h.b,GeneralMatrixSolved.select h.A.scale h.y h.z h.d ht hl
    h.solution.selected h.solution.late h.solution.stable⟩

def Statement (S : UniformSelection.Selection ha hu k r p a₀ C₂ ψ t U)
    (F : Front) (hF : F.ε ≤ ψ) (hf : Thin α F) : Prop :=
  ∃ he : F.ε ≤ 1/10,
    0 < GeneralMatrix.shear F α ∧
    deriv (TruncatedDrift.U α F.ε (Weighted.p F)) 0 = GeneralMatrix.shear F α ∧
    ∃ cA CA : ℝ, 0 < cA ∧ cA ≤ CA ∧
    ∀ c C c₀ c₁ CM : ℝ, 0 < c → 1 ≤ C → 0 < c₀ → 0 < c₁ → c₁ ≤ 1 →
    c₀ ≤ c₁/16 → 1 ≤ CM →
    ∃ Cn : ℕ → ℝ, (∀ n, 0 < Cn n) ∧
    ∀ τ CV γ : ℝ, 0 < τ → 1 ≤ CV → 0 < γ →
    ∃ σ : Schedule, Tendsto σ.order atTop atTop ∧
    ∀ᶠ l : ℝ in atTop, ∀ {s : Params}, Valid s →
      s.α = α → s.c = c → s.C = C → s.c₀ = c₀ → s.c₁ = c₁ → s.CM = CM →
      s.τ = τ → s.CV = CV → s.γ = γ → s.l = l →
      Realized F he s (3/4*t) U ((S.data F hF hf).frequency (mu (nextScale l)))
        cA CA Cn (σ.order (nextScale l))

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
  refine ⟨he,hb,hb',cA,CA,hcA,hCA,?_⟩
  intro c C c₀ c₁ CM hc hC h₀ h₁ h₁' hle hM
  obtain ⟨Cn,hCn,hm⟩ := hm c C c₀ c₁ CM hc hC h₀ h₁ hM
  refine ⟨Cn,hCn,?_⟩
  intro τ CV γ ht hv hg
  obtain ⟨R,Z,C',D,V,N,n₆,n₇,hz⟩ := hz hc hC ht h₀ (by linarith) h₁ hle hv hM
  let Good := fun (m : ℕ) (l : ℝ) => ∀ {s : Params}, Valid s →
      s.α = α → s.c = c → s.C = C → s.c₀ = c₀ → s.c₁ = c₁ → s.CM = CM →
      s.τ = τ → s.CV = CV → s.γ = γ → s.l = l →
      Realized F he s (3/4*t) U ((S.data F hF hf).frequency (mu (nextScale l)))
        cA CA Cn m
  suffices hg' : ∀ n : ℕ, ∀ᶠ l in atTop, Good (n+2) l by
    obtain ⟨σ,hσ⟩ := schedule hg'
    exact ⟨σ,σ.order_tendsto,hσ⟩
  intro n
  filter_upwards [hz (n+2) (by omega),hm τ CV γ ht hv hg n] with l hz' hm'
  intro s hv' ea ec eC ec₀ ec₁ eM et ev eg el
  obtain ⟨z⟩ := hz' hv' ea ec eC et ec₀ ec₁ ev eM el
  obtain ⟨_,_,ht',hl⟩ := hm' hv' ea ec eC ec₀ ec₁ eM et ev eg el _ z.b.frequency
  exact realization z ht' hl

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

end Gsqg.GeneralStrip

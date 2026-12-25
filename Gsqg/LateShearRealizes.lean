module

public import Gsqg.LateShearLimit
public import Gsqg.LateExteriorBounds
public import Gsqg.LateSpectralLimit

@[expose] public section

/-!
# The physical shear of (st:N) on the closed strip interval

Use the L¹ paths of §5.11(b) on the time interval of Lemma 5.8.
Taking a horizontal increment cancels precisely the discarded atom.
The inputs to the two squares are unprojected graph profiles.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Gsqg.GraphFront
namespace Gsqg.LateShearRealizes

open Weighted (Front both)
open Mixed (mixed)
open LateSpace (Params)
open LateShearLimit (Space joined joinedValue eval_joined)
open LateExteriorLimit (project eval)
open LateExteriorBounds (sample sample_integrable sample_joint sample_value centered)
open LateSourceScale (Realizes)
open StarProduct (synth)
open SourceShearWindows (Profile)
open VerticalJet (coordCLM)

set_option maxRecDepth 5000
set_option maxHeartbeats 550000

variable {F : Front} (p : Params) (B b : C(p.I,ℝ)) (slow ell tail z : Space p.I F)

theorem project_realizes (g : Space p.I F) :
    Realizes p (sample p (project g)) (fun t x y => eval x (p.clamp t) y g) :=
  ⟨sample_joint _,fun _ => sample_integrable _ _,fun t => centered (p := p) g t⟩

/-- The complete contribution before combining it with the other
source terms. This formulation does not require the inputs to have zero atom. -/
theorem realizes :
    Realizes p (sample p (project (joined B b slow ell tail z)))
      (fun t x y => joinedValue B b slow ell tail z x (p.clamp t) y) := by
  refine ⟨sample_joint _,fun _ => sample_integrable _ _,?_⟩
  intro t x y
  rw [centered,eval_joined,eval_joined]

/-- The time variable of the profile is unrestricted. The physical
comparison uses the closed interval and both endpoint values. -/
def profile (v : Space p.I F) : Profile F :=
  fun t x => synth mixed (fun k => sample p v k t) x

theorem value_profile (v : Space p.I F) (t x : ℝ) (y : both F) :
    coordCLM _ 1 0 y (profile p v t x) = eval x (p.clamp t) y v :=
  sample_value v t x y

/-- Passing from the chosen representative of an input to any other
Fourier representative with the same full density and all its atoms. -/
theorem profile_congr {v : Space p.I F} {g : ℝ → ℝ → LateSpace.J F}
    {t : ℝ} (h : (fun k => sample p v k t) =ᵐ[mixed] g t) :
    profile p v t = synth mixed (g t) := by
  funext x
  unfold profile synth
  apply integral_congr_ae
  filter_upwards [h] with k hk
  simp only [hk]

theorem profile_embed (a : LateSpace.Space F p) :
    profile p (LateSpectralLimit.embed a) = SourceShearWindows.graph a := by
  funext t
  apply profile_congr p (g := fun t k => LateSpace.raw a k t)
  filter_upwards [LateSpectralLimit.embed_ae a] with k hk
  simp only [sample,LateSpace.raw,hk]

theorem profile_fundamental (e : ℝ → LateSpace.J F) (t : ℝ)
    (h : (fun k => sample p ell k t) =ᵐ[mixed] WaveVarying.modes e t) :
    profile p ell t = SourceShearWindows.fundamental F e t :=
  profile_congr p (g := WaveVarying.modes e) h

theorem profile_tail (L f : ℝ) (Z : ℕ → ℤ → VerticalJet.Jet (both F) 2) (t : ℝ)
    (h : (fun k => sample p tail k t) =ᵐ[mixed] StripWaveAssembly.mode L f Z t) :
    profile p tail t = SourceShearWindows.tail F L f Z t :=
  profile_congr p (g := StripWaveAssembly.mode L f Z) h

section Slow
open SlowStrip.Scales.Symbol (raw)
open SourceShearWindows (slowMap slowGraph)
variable {r : SlowStrip.Scales} {m : ℕ}

/-- The slow field contributes a Lebesgue density. Replacing it by a
mixed-measure coefficient requires zero values at every integer. -/
theorem profile_slow (hm : 1 ≤ m) (u : r.Fourier (VerticalJet.domain F.ε) m)
    (τ : ℝ → r.I) (t : ℝ)
    (h : (fun k => sample p slow k t) =ᵐ[mixed]
      Mixed.ofDensity (fun k => slowMap F hm (raw u k (τ t)))) :
    profile p slow t = slowGraph F hm u τ t := by
  let g (k : ℝ) := slowMap F hm (raw u k (τ t))
  have hg := (sample_integrable (p := p) slow t).congr h
  funext x
  rw [profile_congr p (g := fun _ => Mixed.ofDensity g) h]
  change synth mixed (Mixed.ofDensity g) x = synth volume g x
  have hi := Push.integrable_phase hg measurable_id x
  simp only [id_eq] at hi
  rw [synth,synth,Mixed.integral_mixed hi]
  simp only [Mixed.ofDensity_int,smul_zero,tsum_zero,add_zero]
  apply integral_congr_ae
  filter_upwards [Mixed.assemble_ae g 0] with k hk
  rw [Mixed.ofDensity,hk]

end Slow
end Gsqg.LateShearRealizes

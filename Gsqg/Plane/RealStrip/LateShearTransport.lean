module

public import Gsqg.Plane.RealStrip.LateShearRealizes
public import Gsqg.Plane.RealStrip.LateSourceTransport.Profile

@[expose] public section

/-!
# Physical transport of the shear for real corrections

Match the potential integrated against the mixed measure with the
transport representative used in Lemma 5.8. The comparison keeps
the Lebesgue slow density separate from the two atomic waves.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Gsqg.GraphFront
namespace Gsqg.Plane.RealStrip.LateShearTransport

open Weighted (Front both)
open Mixed (mixed)
open LateSpace (Params)
open LateShearLimit (Space joined joinedValue)
open Gsqg.Plane.RealStrip.LateShearRealizes (profile value_profile profile_embed profile_fundamental
  profile_slow profile_tail)
open LateExteriorLimit (project)
open LateExteriorBounds (sample)
open Gsqg.LateSourceScale (Realizes)
open Gsqg.SourceShearWindows (slowGraph slowMap fundamental)
open Gsqg.Plane.RealStrip.LateSourceTransport (full trace)
open Gsqg.Plane.RealStrip.LateSpectralLimit (embed)

set_option maxRecDepth 6000
set_option maxHeartbeats 600000

variable {F : Front} (p : Params) (B b : C(p.I,ℝ)) (slow ell tail : Space p.I F)

theorem joined_eq (a : Correction.Space F p) (t : Icc p.a 0) (x : ℝ) (y : both F) :
    joinedValue B b slow ell tail (embed a) x (p.clamp t) y =
      full (fun t => B (p.clamp t)) (fun t => b (p.clamp t))
        (profile p slow) (profile p ell) (profile p tail) a t x y := by
  simp only [joinedValue,full,trace,← profile_embed p a,value_profile,map_add]

theorem realizes (a : Correction.Space F p) :
    Realizes p (sample p (project (joined B b slow ell tail (embed a))))
      (full (fun t => B (p.clamp t)) (fun t => b (p.clamp t))
        (profile p slow) (profile p ell) (profile p tail) a) := by
  have h := LateShearRealizes.realizes p B b slow ell tail (embed a)
  exact ⟨h.joint,h.integrable,fun t x y => by
    rw [h.values,joined_eq,joined_eq]⟩

section Actual
variable {r : SlowStrip.Scales} {m : ℕ} (hm : 1 ≤ m)
    (u : r.Fourier (VerticalJet.domain F.ε) m) (τ : ℝ → r.I)
    (e : ℝ → LateSpace.J F) (L f : ℝ) (Z : ℕ → ℤ → VerticalJet.Jet (both F) 2)

open SlowStrip.Scales.Symbol (raw)

/-- It suffices to identify the densities on the actual time slab.
No assumption about their values outside that slab is needed. -/
theorem actual (a : Correction.Space F p) (B₀ b₀ : ℝ → ℝ)
    (hB : ∀ t : Icc p.a 0, B (p.clamp t) = B₀ t)
    (hb : ∀ t : Icc p.a 0, b (p.clamp t) = b₀ t)
    (hu : ∀ t : Icc p.a 0, (fun k => sample p slow k t) =ᵐ[mixed]
      Mixed.ofDensity (fun k => slowMap F hm (raw u k (τ t))))
    (he : ∀ t : Icc p.a 0, (fun k => sample p ell k t) =ᵐ[mixed] WaveVarying.modes e t)
    (ht : ∀ t : Icc p.a 0, (fun k => sample p tail k t) =ᵐ[mixed]
      StripWaveAssembly.mode L f Z t) :
    Realizes p (sample p (project (joined B b slow ell tail (embed a))))
      (full B₀ b₀ (slowGraph F hm u τ) (fundamental F e)
        (Gsqg.SourceShearWindows.tail F L f Z) a) := by
  have h := realizes p B b slow ell tail a
  refine ⟨h.joint,h.integrable,?_⟩
  intro t x y
  rw [h.values]
  simp only [full,trace,hB t,hb t,profile_slow p slow hm u τ t (hu t),
    profile_fundamental p ell e t (he t),profile_tail p tail L f Z t (ht t)]

end Actual

end Gsqg.Plane.RealStrip.LateShearTransport

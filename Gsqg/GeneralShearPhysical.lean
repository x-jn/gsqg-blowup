module

public import Gsqg.GeneralForcingFamily
public import Gsqg.GeneralShearFamily
public import Gsqg.GeneralQuadratic
public import Gsqg.LateShearTransport
public import Gsqg.LateSourceRealizes

@[expose] public section

/-!
# The physical shear on every ordinary strip in Proposition 5.1

The slow field is the actual solution determined by the data in (H3).
The fundamental pair and the frozen tail are the waves of that same
strip. We identify the complete physical potential for each correction,
and only then take nonzero output frequencies. No compactness assumption
on the family of admissible data enters this calculation.
-/

noncomputable section
namespace Gsqg.GeneralShearPhysical

open Set Filter MeasureTheory
open scoped Gsqg.GraphFront
open Weighted (Front)
open GeneralInputs (Params)
open GeneralClock (Clock rate)
open GeneralWaves (Waves params)
open GeneralSlowPath (Family)
open GeneralShearFamily (actual bhat background transverse)
open GeneralQuadratic (leading_coeff tail_coeff)
open ComparisonLateOn (Λ)
open LateShearProfiles (row)
open LateExteriorBounds (sample)
open SourceShearWindows (inverseClock slowGraph fundamental)
open SlowFixedContinuous (retime)
open LateSourceScale (Realizes)
open LateShearLimit (joined joinedValue)
open LateExteriorLimit (project)
open LateShearRealizes (profile_slow profile_fundamental profile_tail)

set_option maxRecDepth 15000
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 150000

variable {s : Params} {lo hi f U D V N R Z C' B K A lo' : ℝ}
    {F : Front} {he : F.ε ≤ 1/10} {hf : CriticalBand.Thin s.α F}
    {m n₆ n₇ : ℕ} {b : Clock s lo hi f}
    {Y : GeneralInputs.Datum s → LevelGraph.Point → ℝ}
    {ha : 0 < s.α} {hu : s.α < 1}
    (r : LateParameters.Prepared ha hu hf R s.l f Z C' A lo' s.c₀ (Λ s.α) B n₆ n₇)
    (w : Waves F he b U D V N) (y : Family F m K b Y) (x : GeneralInputs.Datum s)

/-- The shear potential for the transport estimate, with the physical
inverse of the actual clock. -/
def potential :=
  LateSourceTransport.full (p := params r w x) (w.trace x).B (actual b x)
    (slowGraph (p₀ := retime (y.p x)) F (show 1 ≤ m+2 by omega) (y.u x)
      (inverseClock (retime (y.p x)) (b.joining x) (rate x)))
    (fundamental F (w.z x)) (SourceShearWindows.tail F s.L f (StripWaveTail.coeff w.tower))

def chosen (z : LateSpace.Space F (params r w x)) : LateSourceScale.Field F (params r w x) :=
  fun t q v => joinedValue (LateSymbolLimit.background (w.trace x)) (bhat b x)
    (row F (y.fb x) (y.extended.integrable x))
    (row F (w.leading x) (w.leading_part.integrable x))
    (row F (w.tail x) (w.tail_part.integrable x))
    (row F (LateSynthesis.U z) (LateSynthesis.integrable z)) q ((params r w x).clamp t) v

/-- Equality already holds before passing to horizontal increments. -/
theorem formula : chosen r w y x = potential r w y x := by
  let g := row F (y.fb x) (y.extended.integrable x)
  let h := row F (w.leading x) (w.leading_part.integrable x)
  let j := row F (w.tail x) (w.tail_part.integrable x)
  funext z t q v
  have hs := profile_slow (params r w x) g (r := retime (y.p x))
    (show 1 ≤ m+2 by omega) (y.u x) (inverseClock (retime (y.p x)) (b.joining x) (rate x))
    t (y.slow_coeff r w x t)
  have he' := profile_fundamental (params r w x) h (w.z x) t (leading_coeff r w x t)
  have ht' := profile_tail (params r w x) j s.L f (StripWaveTail.coeff w.tower)
    t (tail_coeff r w x t)
  refine (congrArg (fun a => joinedValue (LateSymbolLimit.background (w.trace x))
    (bhat b x) g h j a q ((params r w x).clamp t) v) (LateShearProfiles.correction z)).trans ?_
  refine (LateShearTransport.joined_eq (params r w x)
    (LateSymbolLimit.background (w.trace x)) (bhat b x) g h j z t q v).trans ?_
  simp only [potential,LateSourceTransport.full,LateSourceTransport.trace,
    hs,he',ht']
  rw [← background r w x t,← transverse r w x t]
  rfl

theorem realizes (z : LateSpace.Space F (params r w x)) :
    Realizes (params r w x)
      (sample (params r w x) (project (joined (LateSymbolLimit.background (w.trace x)) (bhat b x)
        (row F (y.fb x) (y.extended.integrable x))
        (row F (w.leading x) (w.leading_part.integrable x))
        (row F (w.tail x) (w.tail_part.integrable x))
        (row F (LateSynthesis.U z) (LateSynthesis.integrable z)))))
      (potential r w y x z) := by
  rw [← formula r w y x]
  exact LateShearRealizes.realizes (params r w x) (LateSymbolLimit.background (w.trace x))
    (bhat b x) (row F (y.fb x) (y.extended.integrable x))
    (row F (w.leading x) (w.leading_part.integrable x))
    (row F (w.tail x) (w.tail_part.integrable x))
    (row F (LateSynthesis.U z) (LateSynthesis.integrable z))

/-- Direct identification in the assigned mixed source, independently of the
two exterior paths. -/
theorem family_formula (V₀ V₁ : GeneralForcingFamily.Paths s) (hd : 8 ≤ s.d) :
    (LateSourceRealizes.potential (params r w x) ha hu hd (w.trace x)
      (GeneralForcingFamily.family w y V₀ V₁ x)).shear = potential r w y x :=
  formula r w y x

end Gsqg.GeneralShearPhysical

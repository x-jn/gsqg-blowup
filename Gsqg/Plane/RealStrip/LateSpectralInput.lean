module

public import Gsqg.LateSpectralInput
public import Gsqg.Plane.RealStrip.LateSpectralLimit
public import Gsqg.Plane.RealStrip.LateSourceSymmetry

@[expose] public section

/-!
# The physical source as input to the real selector

The regular part is read at the moving join. The scalar multiplier is
unweighted only at nonzero frequencies. Its weighted representative
recovers the original path even at the zero atom. Conjugation of the
combined forcing follows from physical reality of the regular potential.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Gsqg.GraphFront ComplexConjugate
namespace Gsqg.Plane.RealStrip.LateSpectralInput

open Weighted (Front)
open LateSpace (Params)
open Correction (Space raw Input Estimates)
open Mixed (mixed)
open Gsqg.Plane.RealStrip.LateSpectralLimit (Ambient Regular Scalar Split tag Data Frame embed)
open Gsqg.LateParameters (Prepared)
open LateContraction (ball)
open StripTimes (q)
open Gsqg.LateSourceScale (Realizes)
open Gsqg.Plane.RealStrip.LateSourceSymmetry (cutoff)
export Gsqg.LateSpectralInput (join read read_cont read_join read_integrable realizes)

set_option maxRecDepth 12000
set_option maxHeartbeats 950000

variable {F : Front}
variable {α d R x l Z C A b c₀ Λ B : ℝ} {n₆ n₇ : ℕ}
    {ha : 0 < α} {h1 : α < 1} {hf : CriticalBand.Thin α F}
    (P : Prepared ha h1 hf R x l Z C A b c₀ Λ B n₆ n₇)
    (w : Frame x l c₀ Λ) (hd : 8 ≤ d)

def reg (r : Ambient F (P.params w)) (u : Space F (P.params w)) :
    Regular F (P.params w) := fun k =>
  let v : LateSpace.Path F (P.params w) :=
    (LateSymbolLimit.regular ha h1 hd F w.data.frequency).act (LateSymbolLimit.clock w)
      (embed u) k
  v + (r k).comp (join (P.params w))

def scalar (u : Space F (P.params w)) : Scalar (P.params w) := fun k =>
  let v : C((P.params w).I,ℂ) :=
    (LateSymbolLimit.scalar ha h1 hd F w.data.frequency).act
      (LateSymbolLimit.clock w) (embed u) k
  (min 1 |k|)⁻¹ • v

theorem scalar_zero (u : Space F (P.params w)) : scalar P w hd u 0 = 0 := by
  dsimp only [scalar]
  rw [abs_zero,min_eq_right zero_le_one,inv_zero]
  exact zero_smul ℝ ((LateSymbolLimit.scalar ha h1 hd F w.data.frequency).act
    (LateSymbolLimit.clock w) (embed u) 0)

theorem tag_scalar (u : Space F (P.params w)) : tag (scalar P w hd u) =
    (fun k => (LateSymbolLimit.scalar ha h1 hd F w.data.frequency).act
      (LateSymbolLimit.clock w) (embed u) k) := by
  funext k
  by_cases hk : k = 0
  · subst k
    have h : tag (scalar P w hd u) 0 = 0 := by
      rw [tag,abs_zero,min_eq_right zero_le_one]
      exact zero_smul ℝ (scalar P w hd u 0)
    exact h.trans ((LateSymbolLimit.scalar ha h1 hd F w.data.frequency).zero
      (LateSymbolLimit.clock w) (embed u)).symm
  have hn : min 1 |k| ≠ 0 := (lt_min zero_lt_one (abs_pos.mpr hk)).ne'
  dsimp only [tag,scalar]
  exact smul_inv_smul₀ hn _

theorem regular_path (u : Space F (P.params w)) :
    ∀ᵐ k ∂mixed, k ≠ 0 → ∀ s : (P.params w).I,
      (LateSymbolLimit.regular ha h1 hd F w.data.frequency).act
        (LateSymbolLimit.clock w) (embed u) k s =
      SourceCutoff.remainder ha h1 hd F (w.κ (max (P.params w).a s)*k)
        (raw u k (max (P.params w).a s)) := by
  let M := LateSymbolLimit.regular ha h1 hd F w.data.frequency
  filter_upwards [M.act_ae (LateSymbolLimit.clock w) (embed u),
    LateSpectralLimit.embed_ae u] with k hk hu
  intro hn s
  change M.act (LateSymbolLimit.clock w) (embed u) k s = _
  erw [hk,hu,M.path_eq (LateSymbolLimit.clock w) hn,Correction.raw_eq]
  rfl

theorem scalar_path (u : Space F (P.params w)) :
    ∀ᵐ k ∂mixed, k ≠ 0 → ∀ s : (P.params w).I,
      scalar P w hd u k s =
      SourceCutoff.rank (α := α) (d := d) F (w.κ (max (P.params w).a s)*k)
        (raw u k (max (P.params w).a s)) := by
  let M := LateSymbolLimit.scalar ha h1 hd F w.data.frequency
  filter_upwards [M.act_ae (LateSymbolLimit.clock w) (embed u),
    LateSpectralLimit.embed_ae u] with k hk hu
  intro hn s
  have hn' : min 1 |k| ≠ 0 := (lt_min zero_lt_one (abs_pos.mpr hn)).ne'
  change ((min 1 |k|)⁻¹ • M.act (LateSymbolLimit.clock w) (embed u) k) s = _
  erw [hk,hu,smul_apply,M.path_eq (LateSymbolLimit.clock w) hn,Correction.raw_eq]
  change (min 1 |k|)⁻¹ • LateSymbolLimit.scalarOp F α d ((LateSymbolLimit.clock w).val s)
      k (Correction.rep u k s) = _
  rw [LateSymbolLimit.scalar_eq,inv_smul_smul₀ hn']
  rfl

theorem split (r : Space F (P.params w) → Ambient F (P.params w))
    (u : Space F (P.params w)) :
    Split (P.params w) (cutoff ha h1 hd w.κ u + read (r u))
      (reg P w hd (r u) u) (scalar P w hd u) := by
  filter_upwards [regular_path P w hd u,scalar_path P w hd u] with k hr hs
  intro hn s
  erw [Pi.add_apply,Pi.add_apply,cutoff,SourceCutoff.split,
    reg,add_apply,hr hn s,hs hn s,read_join,ContinuousMap.comp_apply]
  exact add_right_comm _ _ _

theorem input (r : Space F (P.params w) → Ambient F (P.params w))
    (u : Space F (P.params w)) {U : Gsqg.LateSourceScale.Field F (P.params w)}
    (hR : Realizes (P.params w) (read (r u)) U)
    (hr : ∀ t ξ y, conj (U t ξ y) = U t ξ y) :
    Input (P.params w) (cutoff ha h1 hd w.κ u + read (r u)) := by
  have hl : ContinuousOn w.κ (Icc (P.params w).a 0) :=
    w.data.lip.choose_spec.continuousOn
  have hp : ∀ t ∈ Icc (P.params w).a 0, 0 < w.κ t := by
    intro t ht
    exact w.data.frequency.trans_le (w.data.final.symm.trans_le
      (w.data.anti ht (right_mem_Icc.mpr w.data.start_neg.le) ht.2))
  exact (LateSourceSymmetry.combined_field ha h1 hd hl hp u (g := read (r u)) (U := U)
    hR.joint hR.integrable hR.values hr (Eventually.of_forall fun k _ =>
      (read_cont (r u) k).continuousOn)).1

def data (r : Space F (P.params w) → Ambient F (P.params w))
    {U : Space F (P.params w) → Gsqg.LateSourceScale.Field F (P.params w)}
    (he : Estimates (P.params w) w.κ B
      (fun z => cutoff ha h1 hd w.κ z + read (r z)))
    (hR : ∀ z, ‖z‖ ≤ ball (q x) → Realizes (P.params w) (read (r z)) (U z))
    (hr : ∀ z, ‖z‖ ≤ ball (q x) → ∀ t ξ y, conj (U z t ξ y) = U z t ξ y) :
    Data P w where
  f := fun z => cutoff ha h1 hd w.κ z + read (r z)
  estimates := he
  input := fun z hz => input P w hd r z (hR z hz) (hr z hz)
  reg := fun z => reg P w hd (r z.val) z.val
  scalar := fun z => scalar P w hd z.val
  split := fun z => split P w hd r z.val

end Gsqg.Plane.RealStrip.LateSpectralInput

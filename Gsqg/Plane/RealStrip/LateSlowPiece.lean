module

public import Gsqg.Plane.RealStrip.LateSlowPieceBase
public import Gsqg.Plane.RealStrip.ComparisonSlow

@[expose] public section

/-!
# The actual slow graph as a summand of the late solution (§5.9)

Pass from Lebesgue density to the mixed measure with zero values at
every integer. The dilation in the mass estimate is evaluated at the
same time as the Fourier coefficient. Replace the running extension
of the scale by the physical one only on the represented time slab.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal ContDiff Topology
namespace Gsqg.Plane.RealStrip.LateSlowPiece

open Weighted (Front)
open Mixed (mixed)
open Gsqg.Plane.RealStrip.LateClock (Piece)
open VerticalJet (domain)
open AnalyticGraph (mass)
open LevelGraph (bracket)
open Gsqg.SlowDiagonal (slice)
open SlowStrip (Scales)
open StripTimes (epsilon)

set_option maxRecDepth 12000
set_option maxHeartbeats 600000

variable {P : Front} {p : Scales} {m : ℕ}
    {α D CV M R d l K Cw T τ : ℝ} {lam ν χ β : ℝ → ℝ}

section Slices
variable {V : p.I → Class α D CV (D/(100*M)) R} {u : p.Fourier (domain P.ε) m}

theorem size (hm : 1 ≤ m) (h : SlowResult.Result P d l K ν χ β V u)
    (t : p.I) :
    mass mixed 1 0 (p.scale t) (density hm u t) ≤ ENNReal.ofReal (epsilon l ^ 3) := by
  rw [density,p.clamp_eq,mass_density]
  refine le_trans ?_ (h.late univ)
  apply lintegral_mono
  intro k
  refine le_trans ?_ (le_iSup_of_le t (le_iSup_of_le (mem_univ t) le_rfl))
  have ht := (p.bar_pos _).trans_le (p.lower _ t.property)
  have hT := (p.bar_pos _).trans_le (p.lower _ (right_mem_Icc.mpr p.time_pos.le))
  have h₁ : 1 ≤ 1 + p.scale t * |k| := le_add_of_nonneg_right (by positivity)
  have h₂ : 1 ≤ Real.exp (p.scale p.T/16 * |k|) := Real.one_le_exp (by positivity)
  have h₃ : 1 + p.scale t * |k| ≤
      (1 + p.scale t * |k|)^2 * Real.exp (p.scale p.T/16 * |k|) :=
    (le_self_pow₀ h₁ (by norm_num : 2 ≠ 0)).trans
      (le_mul_of_one_le_right (sq_nonneg _) h₂)
  have he := ENNReal.ofReal_le_ofReal
    (mul_le_mul h₃ (Gsqg.SlowDiagonal.lower_norm hm (SlowStrip.Scales.Symbol.raw u k t))
      (norm_nonneg _) (by positivity))
  rw [mul_comm (1 + _),ENNReal.ofReal_mul (norm_nonneg _),ofReal_norm,
    ENNReal.ofReal_add zero_le_one (mul_nonneg ht.le (abs_nonneg _)),ENNReal.ofReal_one] at he
  simpa only [slice,Wiener.joint,Wiener.analytic,zero_mul,Real.exp_zero,ENNReal.ofReal_one,
    one_mul,pow_one,Wiener.horizontal] using he

end Slices

variable {Y : LevelGraph.Point → ℝ}

theorem piece {V : Icc 0 T → Class α D CV (D/(100*M)) R}
    (h : ComparisonSlow.Spectral P m l Cw K lam ν χ β V Y)
    (hl : epsilon l ^ 3 ≤ 1/128) (hτ : 0 ≤ τ) :
    Piece P τ T lam Y (force P α (D/(100*M)) lam ν β Y (stream M V)) (1/128) := by
  obtain ⟨p,rfl,u,_,_,hs,hr,rfl⟩ := h
  have hm : 1 ≤ m+2 := by omega
  have hi : Icc τ p.T ⊆ p.I := Icc_subset_Icc_left hτ
  have hu := hr.solution.1
  refine ⟨by norm_num,hr.admissible.smooth.mono (fun _ hw => ⟨⟨hi hw.1.1,trivial⟩,hw.2⟩),
    ⟨density hm u,fun t _ => measurable hm u t,
      ?_,fun t ht x _ hy => value hm hu ⟨t,hi ht⟩ x hy⟩,?_⟩
  · intro t ht
    rw [← (hs t (hi ht)).1]
    exact (size hm hr ⟨t,hi ht⟩).trans (ENNReal.ofReal_le_ofReal hl)
  intro t ht x y hy
  let a : p.I := ⟨t,hi ht⟩
  refine (((hr.solution.2.2 x y hy).2 a).mono hi).congr_deriv ?_
  have hψ : SlowFlux.stream (p := p) (ComparisonSlow.read p rfl V) a = stream M V a := by
    funext z
    rw [SlowFlux.stream,p.clamp_eq,stream_at]
    rfl
  have hscale := (hs a a.property).1
  change p.scale a * deriv _ x =
    lam a * deriv (bracket _ _ _ _ (ν a) (β a) (stream M V a) a y) x
  rw [hscale,bracket_scale hscale,hψ]


end Gsqg.Plane.RealStrip.LateSlowPiece

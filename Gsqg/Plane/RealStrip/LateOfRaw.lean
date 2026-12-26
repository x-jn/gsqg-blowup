module

public import Gsqg.Plane.RealStrip.Correction
public import Gsqg.SourceWindows

@[expose] public section

/-!
# Weighted controls on real corrections

The three norm components use the same density as the symmetric space.
Each estimate below uses the shared time representative, with no reflection
assumption on the vertical variable.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Gsqg.GraphFront ENNReal NNReal Topology
namespace Gsqg.Plane.RealStrip.Correction

open Weighted (Front both)
open Mixed (mixed)
open LateContraction (energy)
open LateSpace (Params)
open SourceCutoff (Mass massCost)
open StripLinearNorm (discount slots)
open StripLinearSplit (fi val denom)
open StripLinearLow (weight fv)

variable {F : Front} {p : Params} {d : ℝ}

variable (z : Space F p)

def jet (i : Fin 2) (k : ℝ) := fi p.Q p.μ p.a p.T p.h p.r₀ p.ω |k| p.n₇ i p.ρ (raw z k)

def total (k : ℝ) := slots p.Q p.μ p.a p.T p.h p.r₀ p.ω p.n₇ p.ρ (raw z k) p.L k

theorem jet_nonneg (i : Fin 2) (k : ℝ) : 0 ≤ jet z i k :=
  Real.iSup_nonneg fun _ => div_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
    (p.w.denom_pos _ _).le

theorem energy_nonneg (k : ℝ) : 0 ≤ energy p.Q p.a p.T p.h p.r₀ p.ω p.ρ (raw z) k :=
  (StripLinearNorm.nonneg_slots (zero_lt_one.trans_le p.w.large)
    p.w.pos p.w.amp p.w.omega _ _ _ _ p.n₇ _ _).1

theorem total_mass : Mass (total z) ‖z‖ := by
  have h : massCost (total z) =ᵐ[mixed] fun k =>
      LateSpace.density k (LateSpace.Ambient.toModel z.val k) :=
    (density_ae z).mono fun _ hk => hk.symm
  refine ⟨fun k => add_nonneg (add_nonneg (mul_nonneg (p.discount_bounds k).1
    (energy_nonneg z k)) (jet_nonneg z 0 k)) (jet_nonneg z 1 k), ?_,
    (LateSpace.density.integrable _).congr h.symm, ?_⟩
  · exact StripLinearNorm.zero_slots _ _ _ _ _ _ _ _ _
      (fun t _ => raw_zero z t) p.ha.2 _ _
  exact (integral_congr_ae h).le

theorem jet_mass : Mass (fun k => jet z 0 k + jet z 1 k) ‖z‖ := by
  refine (total_mass z).drop (fun k => add_nonneg (jet_nonneg z 0 k) (jet_nonneg z 1 k))
    (fun k => add_le_add (le_add_of_nonneg_left (mul_nonneg (p.discount_bounds k).1
      (energy_nonneg z k))) le_rfl) ?_
  exact ((fi_meas z 0).fun_add (fi_meas z 1)).aestronglyMeasurable

theorem energy_mass : Mass (energy p.Q p.a p.T p.h p.r₀ p.ω p.ρ (raw z))
    (p.L^5 * ‖z‖) := by
  have hp := zero_lt_one.trans_le p.hL
  refine ((total_mass z).scale (show 0 ≤ p.L^5 by positivity)).drop (energy_nonneg z)
    (fun k => ?_) (fv_meas z).aestronglyMeasurable
  have hd : 1 ≤ p.L^5 * discount p.L p.μ |k| := by
    unfold discount
    split
    · rw [mul_inv_cancel₀ (by positivity)]
    rw [mul_one]
    exact one_le_pow₀ p.hL
  have he : discount p.L p.μ |k| * energy p.Q p.a p.T p.h p.r₀ p.ω p.ρ (raw z) k ≤ total z k :=
    le_add_of_le_of_nonneg (le_add_of_nonneg_right (jet_nonneg z 0 k)) (jet_nonneg z 1 k)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (pow_nonneg hp.le 5))
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (energy_nonneg z k) hd

private theorem slot_point {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (b : LateSpace.Window p) (T : LateSpace.J F →L[ℝ] Y) (k : ℝ)
    {s : ℝ} (hs : s ∈ Icc p.a 0) :
    Real.exp (p.ρ s * |k|) * ‖T (raw z k s)‖ ≤ b.d s *
    ⨆ t : p.I, Real.exp (p.ρ t * |k|) * ‖T (raw z k (max p.a t))‖ / b.d t := by
  let x := LateSpace.encode k (rep z k)
  let U (t : p.I) := Real.exp (p.ρ t * |k|) * ‖T (raw z k (max p.a t))‖ / b.d t
  have h : BddAbove (range U) := by
    refine ⟨(‖T‖ / b.lo) * ‖x‖, forall_mem_range.mpr fun t => ?_⟩
    refine le_trans ?_ (b.term T x t)
    unfold U
    rw [raw_eq]
    change _ ≤ ‖T (p.factor k t • rep z k t)‖ / b.d t
    rw [map_smul,norm_smul,Real.norm_of_nonneg (p.factor_pos _ _).le]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (Real.exp_pos _).le (le_add_of_nonneg_right (abs_nonneg _)))
      (norm_nonneg _)) (b.pos.le.trans (b.ge _))
  let t : p.I := ⟨s, p.ha.1.trans hs.1, hs.2⟩
  have hu := le_ciSup h t
  change Real.exp (p.ρ s * |k|) * ‖T (raw z k (max p.a s))‖ / b.d s ≤ _ at hu
  rw [max_eq_right hs.1] at hu
  rw [mul_comm (b.d s)]
  exact (div_le_iff₀ (b.pos.trans_le (b.ge _))).mp hu

theorem jet_point (i : Fin 2) (k : ℝ) {s : ℝ} (hs : s ∈ Icc p.a 0) :
    Real.exp (p.ρ s * |k|) * val i (raw z k s) ≤
      denom p.Q p.μ p.T p.h p.r₀ p.ω p.n₇ i.val s * jet z i k :=
  slot_point z (p.deriv i) (LateSpace.proj F i) k hs

theorem energy_point (k : ℝ) {s : ℝ} (hs : s ∈ Icc p.a 0) :
    Real.exp (p.ρ s * |k|) * GraphBounds.weightedNorm (GraphFront.phi F) (raw z k s) ≤
      weight p.T p.h p.r₀ p.ω s * energy p.Q p.a p.T p.h p.r₀ p.ω p.ρ (raw z) k := by
  have h := slot_point z p.energy (LateSpace.en F) k hs
  simp only [LateSpace.en_norm] at h
  exact h

end Gsqg.Plane.RealStrip.Correction

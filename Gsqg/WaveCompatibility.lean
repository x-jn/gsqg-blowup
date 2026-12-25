module

public import Gsqg.WaveKernel

@[expose] public section

/-!
# The same physical wave in every vertical jet space (nl:N6)

Construct the rows with the genuine infinite-cutoff interaction at
every positive order. The passage to lower regularity is done before
the projection, so it includes the zero Fourier coefficient of Q.
-/

noncomputable section
namespace Gsqg.WaveKernel

open Weighted (Front both)
open GraphFront (lower lower_zero)
open VerticalJet (coord)
open WaveResolvent (Space Bounds)
open WaveCoefficients (Formal seed Coeff Q)
open scoped Gsqg.GraphFront

variable (F : Front) (he : F.ε ≤ 1/10) {α : ℝ} (ha : 0 < α) (h1 : α < 1)
  (l : ℝ) (hl : 0 ≤ l) {m r i : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (h : r ≤ m)

theorem lower_matrix (hi : 2 ≤ i) (t : Fin i → ℤ) (a : Fin i → Space F m) :
    lower F h (matrix F he ha h1 l hl m hm i t a) =
    matrix F he ha h1 l hl r hr i t (fun j => lower F h (a j)) := by
  apply VerticalJet.coord_zero_injective _ _ (GraphFront.both_local F) (GraphFront.unique_diff F)
  apply ContinuousMap.ext
  intro y
  rw [lower_zero,matrix_apply F he ha h1 l hl m hm hi,matrix_apply F he ha h1 l hl r hr hi]
  rfl

/-- Absolute summability before changing the jet space. -/
theorem tuples (hi : 2 ≤ i) (g : Fin i → ℤ → Space F m)
    (hf : ∀ j, (Function.support (g j)).Finite) (k : ℤ) :
    Summable fun t : Fin i → ℤ => if ∑ j, t j = k then
      matrix F he ha h1 l hl m hm i t (fun j => g j (t j)) else 0 := by
  apply summable_of_ne_finset_zero (s := Fintype.piFinset (fun j => (hf j).toFinset))
  intro t ht
  have hz : ∃ j, g j (t j) = 0 := by
    by_contra! hne
    exact ht (Fintype.mem_piFinset.mpr fun j => (hf j).mem_toFinset.mpr (hne j))
  simp [zero F he ha h1 l hl m hm i hi t (fun j => g j (t j)) hz]

theorem lower_forms (hi : 2 ≤ i) (g : Fin i → ℤ → Space F m)
    (hf : ∀ j, (Function.support (g j)).Finite) (k : ℤ) :
    lower F h (forms F he ha h1 l hl m hm i g k) =
    forms F he ha h1 l hl r hr i (fun j t => lower F h (g j t)) k := by
  unfold forms WaveCoefficients.atomic
  rw [(lower F h).map_tsum (tuples F he ha h1 l hl hm hi g hf k)]
  apply tsum_congr
  intro t
  split
  · exact lower_matrix F he ha h1 l hl hm hr h hi t (fun j => g j (t j))
  · exact map_zero _

theorem lower_source {Z : Coeff (Space F m)} {V : Coeff (Space F r)}
    (hf : ∀ n, (Function.support (Z n)).Finite)
    (hv : ∀ n k, lower F h (Z n k) = V n k) (n : ℕ) (k : ℤ) :
    lower F h (Q (forms F he ha h1 l hl m hm) Z n k) =
      Q (forms F he ha h1 l hl r hr) V n k := by
  rw [WaveCoefficients.Q_eq,WaveCoefficients.Q_eq,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro ν _
  rw [lower_forms F he ha h1 l hl hm hr h (Finset.mem_Icc.mp hi).1
    (fun j => Z (ν j).val) (fun j => hf _) k]
  simp only [hv]

theorem lower_family (μ : ℝ) (n : ℕ) (k : ℤ) (u : Space F m) :
    lower F h (WaveSpectrum.family F ha h1 m l μ n k u) =
      WaveSpectrum.family F ha h1 r l μ n k (lower F h u) := by
  rw [WaveSpectrum.family,WaveSpectrum.family,WaveResolvent.pencil_apply,
    WaveResolvent.pencil_apply,map_sub,map_smul]
  unfold WaveResolvent.linear
  congr 1
  split
  · exact GraphFront.lower_operator F ha h1 h _ _ u
  · change lower F h (-GraphFront.graphOperator F ha h1 m (-(l*k)) 0 u) =
      -GraphFront.graphOperator F ha h1 r (-(l*k)) 0 (lower F h u)
    rw [map_neg,GraphFront.lower_operator]

variable {μ C : ℝ} {M : ℕ → ℝ} (b : Bounds F ha h1 l μ C M)
  {u : Space F m} {v : Space F r} {e : Space F 0}
  {Z : Coeff (Space F m)} {V : Coeff (Space F r)}
  (hu : coord (both F) m 0 u = coord (both F) 0 0 e)
  (hv : coord (both F) r 0 v = coord (both F) 0 0 e)
  (hz : Formal l (WaveSpectrum.family F ha h1 m l μ) (forms F he ha h1 l hl m hm)
    (seed u (GraphNegative.jet (both F) m u)) Z)
  (hw : Formal l (WaveSpectrum.family F ha h1 r l μ) (forms F he ha h1 l hl r hr)
    (seed v (GraphNegative.jet (both F) r v)) V)

include b hu hv hz hw in
/-- This is a single formal series, regardless of the vertical order. -/
theorem lower_solution : ∀ n k, lower F h (Z n k) = V n k := by
  have huv : lower F h u = v := by
    apply VerticalJet.coord_zero_injective _ _ (GraphFront.both_local F) (GraphFront.unique_diff F)
    rw [lower_zero, hu, hv]
  have hf := hz.support (WaveSpectrum.invertible_tail F ha h1 b m) (adds F he ha h1 l hl m hm)
  let Y : Coeff (Space F r) := fun n k => lower F h (Z n k)
  have hy : Formal l (WaveSpectrum.family F ha h1 r l μ) (forms F he ha h1 l hl r hr)
      (seed v (GraphNegative.jet (both F) r v)) Y := by
    constructor
    · funext k
      simp [Y,hz.start]
    · funext k
      change lower F h (Z 1 k) = _
      rw [hz.first,seed,seed]
      split
      · rw [map_neg,huv]
      split
      · rw [map_neg,GraphNegative.lower_jet,huv]
      · rw [map_zero]
    · intro n
      simp [Y,hz.mean]
    intro n hn k hk
    rw [show Y n k = lower F h (Z n k) from rfl,← lower_family F ha h1 l h μ,
      hz.equation n hn k hk,map_smul,
      lower_source F he ha h1 l hl hm hr h hf (V := Y) (fun _ _ => rfl)]
  have hY := hy.unique hw (WaveSpectrum.invertible_tail F ha h1 b r)
  exact fun n k => congrFun (congrFun hY n) k

include b hu hv hz hw in
/-- Source compatibility also holds at zero frequency, where division by
the horizontal derivative multiplier would be invalid. -/
theorem lower_Q (n : ℕ) (k : ℤ) :
    lower F h (Q (forms F he ha h1 l hl m hm) Z n k) =
      Q (forms F he ha h1 l hl r hr) V n k :=
  lower_source F he ha h1 l hl hm hr h
    (hz.support (WaveSpectrum.invertible_tail F ha h1 b m) (adds F he ha h1 l hl m hm))
    (lower_solution F he ha h1 l hl hm hr h b hu hv hz hw) n k

include b in
theorem physical (hp : 0 < l) (hE : WaveSpectrum.Leading F ha h1 l μ e)
    (hs : WavePhase.Symmetric F e) :
    ∃ v : Space F m, coord (both F) m 0 v = coord (both F) 0 0 e ∧
      WavePhase.Symmetric F v ∧ ‖v‖ ≤ WaveResolvent.costAll F ha h1 m ∧
      ∃! Z, Formal l (WaveSpectrum.family F ha h1 m l μ) (forms F he ha h1 l hl m hm)
        (seed v (GraphNegative.jet (both F) m v)) Z := by
  obtain ⟨v,hv,hb,hv'⟩ := WavePhase.physical_recurrence F ha h1 b hp hE m
  exact ⟨v,hv,WavePhase.lift_symmetry F hv hs,hb,hv' _⟩


open scoped ContDiff

include b hu hz in
/-- The modal coefficient and the unprojected source are smooth up to
the endpoints of each face. Both statements hold for the very rows
that solve the recurrence at the prescribed order. -/
theorem smooth (hp : 0 < l) (hE : WaveSpectrum.Leading F ha h1 l μ e)
    (hs : WavePhase.Symmetric F e) (n : ℕ) (k : ℤ) :
    ContDiffOn ℝ ∞ (value F m (Z n k)) (both F) ∧
    ContDiffOn ℝ ∞ (value F m (Q (forms F he ha h1 l hl m hm) Z n k)) (both F) := by
  have hreg : ∀ d : ℕ, ContDiffOn ℝ d (value F m (Z n k)) (both F) ∧
      ContDiffOn ℝ d (value F m (Q (forms F he ha h1 l hl m hm) Z n k)) (both F) := by
    intro d
    have hd : m ≤ m+d := Nat.le_add_right m d
    obtain ⟨u',hu',_,_,W,hw',_⟩ := physical F he ha h1 l hl (hm.trans hd) b hp hE hs
    have hZ := lower_solution F he ha h1 l hl (hm.trans hd) hm hd b hu' hu hw' hz n k
    have hQ := lower_Q F he ha h1 l hl (hm.trans hd) hm hd b hu' hu hw' hz n k
    rw [← hZ,← hQ]
    have reg (w : Space F (m+d)) :
        ContDiffOn ℝ d (value F m (lower F hd w)) (both F) :=
      (VerticalJet.contDiffOn_rep _ _ (GraphFront.both_local F) (GraphFront.unique_diff F)
        w).of_le (by exact_mod_cast Nat.le_add_left d m)
    exact ⟨reg _,reg _⟩
  exact ⟨contDiffOn_infty.mpr (fun d => (hreg d).1),
    contDiffOn_infty.mpr (fun d => (hreg d).2)⟩

include b hz in
theorem row (n : ℕ) (k : ℤ) :
    (Z n k ≠ 0 → 1 ≤ |k| ∧ |k| ≤ (n:ℤ) ∧ k % 2 = (n:ℤ) % 2) ∧
    (2 ≤ n → ‖Z n k‖ ≤ M m * WaveResolvent.theta μ k *
      ‖Q (forms F he ha h1 l hl m hm) Z n k‖) :=
  WavePhase.row_control F ha h1 b hz (adds F he ha h1 l hl m hm) n k

end Gsqg.WaveKernel

module

public import Gsqg.LateSelectorBound
public import Gsqg.Plane.RealStrip.SelectionBasic

@[expose] public section

/-!
# Uniform local bounds for real selected paths

A single envelope works for all moving slabs at the fixed scales. The
low-frequency scalar enters with the factor min(1, |k|). Resolving the
signed equation uses the conjugation law on the combined source.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Gsqg.GraphFront
namespace Gsqg.Plane.RealStrip.LateSelectorBound

open Weighted (Front)
open LateSpace (Params bot)
open LateSelection (Problem Scale Source)
open Correction (Regular)
open LateContraction (readPath)
open Mixed (mixed)
open Gsqg.LateSelectorBound (size size_nonneg gain gain_nonneg input input_nonneg
  input_mono slot_bound path_data)
export Gsqg.LateSelectorBound (K K_nonneg K_congr clamp_cont)

set_option maxRecDepth 4500
set_option maxHeartbeats 600000

variable {F : Front} {p : Params} {S : Problem F p} {Z C A b c₀ : ℝ}
variable (d : Scale S Z C A b c₀)
include d

variable {f : Source F} {V : ℝ → LateSpace.Path F p} {z : ℝ → C(p.I,ℂ)}

/-- No integrability of the exponentially inflated frequency envelope
is needed here. It is only used at the frequency being estimated. -/
theorem bound (hl : Regular p f)
    (h : ∀ᵐ k ∂mixed, k ≠ 0 → ∀ r : p.I,
      f k (max p.a r) = V k r + GraphDuhamel.constant F (z k r)) (j : ℕ) :
    ∀ᵐ k ∂mixed.restrict (Icc (-(j:ℝ)) j),
      ‖S.result f k‖ ≤ K S Z C A b j * (‖V k‖ + min 1 |k| * ‖z k‖) := by
  let G := fun k => if k = 0 then 0 else input S |k| * size k (V k) (z k)
  have hG : G 0 = 0 := ite_eq_left rfl
  have hB := d.resolved (v := G) (v₀ := G) (v₁ := G) (w := G) (S.zero f)
    ⟨hG,hG,hG,hG⟩ (V := fun k => V k ∘ p.clamp) (z := fun k => z k ∘ p.clamp)
    (N := f) (by
      filter_upwards with k
      intro hk
      simp only [G,ite_eq_right hk]
      exact path_data S d.mu k (V k) (z k)) (by
      filter_upwards [h] with k hk
      intro hn
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have he : max p.a (p.clamp t : ℝ) = t := by
        change max p.a (max p.a (min t 0)) = t
        rw [min_eq_left ht.2,max_eq_right ht.1,max_eq_right ht.1]
      simpa only [he,Function.comp_apply] using hk hn (p.clamp t))
    hl.integrable hl.real (Eventually.of_forall fun _ _ => fun _ _ => rfl)
  filter_upwards [ae_restrict_of_ae (slot_bound d hB),ae_restrict_mem measurableSet_Icc] with k hu hk
  have hk' := abs_le.mpr hk
  have hs := size_nonneg k (V k) (z k)
  change _ ≤ _ * size k (V k) (z k)
  by_cases hn : k = 0
  · rw [hn,S.zero,norm_zero]
    exact mul_nonneg (K_nonneg d j) (size_nonneg _ _ _)
  have hx : ∀ t : p.I, S.result f k t = readPath (S.result f) k (max p.a t) := by
    intro t
    rw [readPath,p.clamp_max,S.extend]
  have hm : ‖S.result f k‖ ≤ ‖LateSpace.encode k (S.result f k)‖ := by
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t => ?_
    refine le_trans ?_ ((LateSpace.encode k (S.result f k)).norm_coe_le_norm t)
    change _ ≤ ‖p.factor k t • S.result f k t‖
    rw [norm_smul,Real.norm_of_nonneg (p.factor_pos _ _).le]
    exact le_mul_of_one_le_left (norm_nonneg _) (p.factor_one _ _)
  refine (hm.trans (LateSpace.density.lower k _)).trans ?_
  rw [LateSpace.density_encode _ _ _ hx,← mul_assoc]
  refine (mul_le_mul_of_nonneg_left (hu hn) (mul_nonneg (LateSpace.bot_pos p).le
    (by positivity))).trans ?_
  simp only [G,ite_eq_right hn]
  rw [K,← mul_assoc (bot p * (1 + |k|)) (gain S Z C A b),← mul_assoc (_ * gain S Z C A b) (input S |k|)]
  have hb := (LateSpace.bot_pos p).le
  have hg := gain_nonneg d
  have hi := input_nonneg S (abs_nonneg k)
  refine mul_le_mul_of_nonneg_right ?_ hs
  refine mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hk') hb) hg)
    (input_mono S (abs_nonneg k) hk') hi ?_
  positivity

end Gsqg.Plane.RealStrip.LateSelectorBound

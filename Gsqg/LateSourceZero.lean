module

public import Gsqg.LateSourceLimit

@[expose] public section

/-!
# The output atom and the primed source error in §5.11, Step 3(b)

The three projected terms remove the integer atom only after forming
the nonlinear output. The linear symbols already vanish there. Evaluation
of sums of L¹ classes at this atom uses its positive measure. The
comparison below uses the actual supremum of the sum of both errors.
-/

noncomputable section
namespace Gsqg.LateSourceZero

open scoped Gsqg.GraphFront
open MeasureTheory Set Filter Topology
open Mixed (mixed)
open Weighted (Front)
open LateSourceLimit (Row Background InputQ Wave linear quadratic shear exterior residue term)
open LateSpace (Params Space)
open LateSpectralLimit (Regular Scalar Ambient tag err Frame Local cut embed)
open LateSpectralInput (reg scalar)
open LateSymbolLimit (cost cost_le le_cost)
open LateParameters (Prepared)
open StripTimes (q)

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

variable {F : Front} {Q T Λ l d α : ℝ}

theorem add_at_zero {u v : Row Q F} (hu : u 0 = 0) (hv : v 0 = 0) :
    (u+v : Row Q F) 0 = 0 := by
  simpa only [Int.cast_zero,Pi.add_apply,hu,hv,add_zero] using
    (Mixed.ae_mixed_iff.mp (Lp.coeFn_add u v)).2 0

theorem sub_at_zero {u v : Row Q F} (hu : u 0 = 0) (hv : v 0 = 0) :
    (u-v : Row Q F) 0 = 0 := by
  simpa only [Int.cast_zero,Pi.sub_apply,hu,hv,sub_zero] using
    (Mixed.ae_mixed_iff.mp (Lp.coeFn_sub u v)).2 0

section Residue
variable (he : F.ε ≤ 1/10) (ha : 0 < α) (h₁ : α < 1) (hd : 8 ≤ d)
    (w : Wave T Q Λ l) (h : Background Q F) (z : InputQ Q F)

theorem linear_zero : linear ha h₁ hd w h 0 = 0 := by
  unfold linear
  apply sub_at_zero
  · apply add_at_zero
    · exact LateSymbolLimit.Symbol.zero _ _ _
    · exact LateSymbolLimit.Symbol.zero _ _ _
  exact LateSymbolLimit.Symbol.zero _ _ _

theorem residue_zero : residue he ha h₁ hd w h z 0 = 0 := by
  unfold residue
  apply add_at_zero
  · apply add_at_zero
    · apply add_at_zero
      · exact linear_zero ha h₁ hd w h
      exact LateExteriorLimit.project_zero _
    exact LateExteriorLimit.project_zero _
  exact LateExteriorLimit.source_zero _ _ _ _ _

end Residue

section Regular

variable {R x Z C A b c₀ B : ℝ} {n₆ n₇ : ℕ}
    {ha : 0 < α} {h₁ : α < 1} {hf : CriticalBand.Thin α F}
    (P : Prepared ha h₁ hf R x l Z C A b c₀ Λ B n₆ n₇)
    (he : F.ε ≤ 1/10) (hd : 8 ≤ d) (W : Frame x l c₀ Λ)
    (H : Background (q x) F) (z : Space F (P.params W))

theorem term_zero : term (P := P) he hd W H z 0 = 0 :=
  residue_zero he ha h₁ hd W H _

theorem reg_zero : reg P W hd (term (P := P) he hd W H z) z 0 = 0 := by
  have hv := (LateSymbolLimit.regular ha h₁ hd F W.data.frequency).zero
    (LateSymbolLimit.clock W) (embed z)
  have hg := congrArg (fun U : LateSpace.Path F (P.params W) => U.comp (LateSpectralInput.join (P.params W)))
    (term_zero P he hd W H z)
  exact (congrArg₂ (fun a b : LateSpace.Path F (P.params W) => a+b) hv hg).trans (zero_add _)

end Regular

section Cost

variable {p : Params} (u : Regular F p) (v : ℕ → Regular F p)
    (a : Scalar p) (b : ℕ → Scalar p)

/-- R_n(k), with both components measured at the same time. -/
def R (n : ℕ) (k : ℝ) := cost (u k - v n k) (tag a k - tag (b n) k)

theorem tag_zero : tag a 0 = 0 := by
  unfold tag
  rw [abs_zero,min_eq_right zero_le_one]
  exact zero_smul ℝ (a 0)

theorem err_zero (hu : u 0 = 0) (hv : ∀ n, v n 0 = 0) (n : ℕ) :
    err u v (tag a) (fun i => tag (b i)) n 0 = 0 := by
  rw [err,hu,hv,tag_zero,tag_zero,sub_zero,sub_zero,norm_zero,norm_zero,add_zero]

theorem R_nonneg (n : ℕ) (k : ℝ) : 0 ≤ R u v a b n k := norm_nonneg _

theorem R_le (n : ℕ) (k : ℝ) :
    R u v a b n k ≤ err u v (tag a) (fun i => tag (b i)) n k :=
  cost_le _ _

theorem R_zero (hu : u 0 = 0) (hv : ∀ n, v n 0 = 0) (n : ℕ) :
    R u v a b n 0 = 0 :=
  le_antisymm ((R_le _ _ _ _ _ _).trans_eq (err_zero u v a b hu hv n)) (R_nonneg _ _ _ _ _ _)

theorem err_le (n : ℕ) (k : ℝ) :
    err u v (tag a) (fun i => tag (b i)) n k ≤ 2 * R u v a b n k := by
  rw [two_mul]
  apply add_le_add
  · refine (ContinuousMap.norm_le _ (R_nonneg _ _ _ _ _ _)).mpr fun t => ?_
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans (le_cost (u k - v n k) (tag a k - tag (b n) k) t)
  refine (ContinuousMap.norm_le _ (R_nonneg _ _ _ _ _ _)).mpr fun t => ?_
  exact (le_add_of_nonneg_left (norm_nonneg _)).trans (le_cost (u k - v n k) (tag a k - tag (b n) k) t)

theorem R_eq (n : ℕ) (k : ℝ) :
    R u v a b n k = ⨆ t : p.I, ‖u k t - v n k t‖ +
      min 1 |k| * ‖a k t - b n k t‖ := by
  rw [R,cost,ContinuousMap.norm_eq_iSup_norm]
  refine iSup_congr fun t => ?_
  change ‖‖u k t - v n k t‖ + ‖tag a k t - tag (b n) k t‖‖ = _
  rw [Real.norm_of_nonneg (by positivity)]
  change ‖u k t - v n k t‖ + ‖(min 1 |k|) • a k t - (min 1 |k|) • b n k t‖ = _
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (le_min zero_le_one (abs_nonneg _))]

theorem R_integrable (h : Local u v) (g : Local (tag a) (fun i => tag (b i)))
    (j n : ℕ) : IntegrableOn (R u v a b n) (cut j) mixed := by
  have h₁ := (h.member j).sub (h.members n j)
  have h₂ := (g.member j).sub (g.members n j)
  have hm := (LateSymbolLimit.cost_cont (I := p.I)
    (X := LateSpace.J F) (Y := ℂ)).comp_aestronglyMeasurable
    (h₁.1.prodMk h₂.1)
  refine (h₁.norm.add h₂.norm).mono' hm (ae_of_all _ fun k => ?_)
  rw [Real.norm_of_nonneg (R_nonneg _ _ _ _ _ _)]
  exact R_le _ _ _ _ _ _

theorem R_limit (h : Local u v) (g : Local (tag a) (fun i => tag (b i))) (K : ℝ) :
    Tendsto (fun n => ∫ k in {k : ℝ | |k| ≤ K}, R u v a b n k ∂mixed) atTop (𝓝 0) := by
  obtain ⟨j,hj⟩ := exists_nat_ge K
  have ht := (h.tendsto j).add (g.tendsto j)
  rw [add_zero] at ht
  refine squeeze_zero (fun n => integral_nonneg fun k => R_nonneg _ _ _ _ n k) ?_ ht
  intro n
  have h₁ := (h.member j).sub (h.members n j)
  have h₂ := (g.member j).sub (g.members n j)
  have hi := R_integrable u v a b h g j n
  have hs : {k : ℝ | |k| ≤ K} ⊆ cut j := fun k hk =>
    abs_le.mp ((show |k| ≤ K from hk).trans hj)
  refine (setIntegral_mono_set hi (ae_of_all _ (R_nonneg u v a b n))
    (Eventually.of_forall hs)).trans ?_
  refine le_trans ?_ (integral_add h₁.norm h₂.norm).le
  exact integral_mono hi (h₁.norm.add h₂.norm) (R_le u v a b n)

end Cost

section Actual

variable {L x Z C A b c₀ B : ℝ} {n₆ n₇ : ℕ}
    {ha : 0 < α} {h₁ : α < 1} {hf : CriticalBand.Thin α F}
    (P : Prepared ha h₁ hf L x l Z C A b c₀ Λ B n₆ n₇)
    (he : F.ε ≤ 1/10) (hd : 8 ≤ d)
    {X : Type*} (W : X → Frame x l c₀ Λ) (H : X → Background (q x) F)
    (i : X) (r : ℕ → X)
    (z : Space F (P.params (W i))) (zn : ∀ n, Space F (P.params (W (r n))))

/-- Both error conventions for the actual family with moving joins. -/
theorem actual_zero (n : ℕ) :
    let u := reg P (W i) hd (term (P := P) he hd (W i) (H i) z) z
    let v := fun j => reg P (W (r j)) hd
      (term (P := P) he hd (W (r j)) (H (r j)) (zn j)) (zn j)
    let a := scalar P (W i) hd z
    let c := fun j => scalar P (W (r j)) hd (zn j)
    err u v (tag a) (fun j => tag (c j)) n 0 = 0 ∧
      R u v a c n 0 = 0 := by
  have h := reg_zero P he hd (W i) (H i) z
  have h' := fun j => reg_zero P he hd (W (r j)) (H (r j)) (zn j)
  exact ⟨err_zero _ _ _ _ h h' n,R_zero _ _ _ _ h h' n⟩

end Actual

end Gsqg.LateSourceZero

module

public import Gsqg.GraphEnergy
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

@[expose] public section

/-!
# Compactness of the terminal graph functions in Lemma 4.8(ii)

A uniform bound through order m+1 gives compactness through order m.
On a single face this follows from the mean value inequality. Across
the gap the two supremum bounds suffice, since the gap has length at
least one. The graph-to-energy map is injective on the whole lower jet
space, including the endpoint traces. Thus the energy limit determines
every cluster point in the lower norm.
-/

noncomputable section
open Set Filter Metric
open scoped Topology
open Gsqg.VerticalJet Gsqg.GraphFront Gsqg.GraphEnergy
open Gsqg.Weighted (Front both)
open Gsqg.Compactness (rep rep_of_mem compact_lipschitz)

namespace Gsqg.JetCompact

variable (F : Front) (m : ℕ)

/-- Points at distance below one must lie on a common closed face. -/
theorem common_face (x y : both F) (hd : dist x y < 1) :
    ∃ S : Set ℝ, S ⊆ both F ∧ IsCompact S ∧ Convex ℝ S ∧ (x : ℝ) ∈ S ∧ (y : ℝ) ∈ S := by
  rcases x with ⟨x,hx⟩
  rcases y with ⟨y,hy⟩
  change dist x y < 1 at hd
  change ∃ S : Set ℝ, S ⊆ both F ∧ IsCompact S ∧ Convex ℝ S ∧ x ∈ S ∧ y ∈ S
  rw [Real.dist_eq, abs_lt] at hd
  rw [both_eq F] at hx hy ⊢
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · exact ⟨_,subset_union_left,isCompact_Icc,convex_Icc _ _,hx,hy⟩
  · linarith [hx.2, hy.1, F.small.2]
  · linarith [hx.1, hy.2, F.small.2]
  · exact ⟨_,subset_union_right,isCompact_Icc,convex_Icc _ _,hx,hy⟩

/-- Each derivative through order m is uniformly Lipschitz on both faces. -/
theorem coordinate_lipschitz {R : ℝ} (u : Jet (both F) (m+1)) (hu : ‖u‖ ≤ R)
    (i : Fin (m+1)) :
    LipschitzWith (2*R).toNNReal (coord (both F) (m+1) i.castSucc u) := by
  have hR := (norm_nonneg _).trans hu
  have hval (j : Fin (m+1+1)) (x : both F) :
      ‖coord (both F) (m+1) j u x‖ ≤ R := (norm_coordCLM_le _ _ j x u).trans hu
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal (2*R)) dist_nonneg)
  rcases lt_or_ge (dist x y) 1 with h|h
  · obtain ⟨S,hs,hc,hv,hx,hy⟩ := common_face F x y h
    have hb (t : ℝ) (ht : t ∈ S) : ‖rep (coord (both F) (m+1) i.succ u) t‖ ≤ 2*R := by
      rw [rep_of_mem _ (hs ht)]
      exact (hval _ _).trans (by linarith)
    have hmv := hv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (deriv_piece (both F) (m+1) u i S hs hc hv) hb hy hx
    rw [rep_of_mem _ (hs hx), rep_of_mem _ (hs hy), ← dist_eq_norm, ← dist_eq_norm] at hmv
    exact hmv
  · refine (dist_le_norm_add_norm _ _).trans ((add_le_add (hval _ _) (hval _ _)).trans ?_)
    rw [← two_mul]
    exact le_mul_of_one_le_right (by positivity) h

/-- Compact subsets of Cᵐ(E) parameterized by a common size and
Lipschitz bound on the first m+1 derivative coordinates. -/
def control (R : ℝ) : Set (Jet (both F) m) :=
  {u | ∀ i, (∀ x, ‖coord (both F) m i u x‖ ≤ R) ∧
    LipschitzWith (2*R).toNNReal (coord (both F) m i u)}

theorem compact_control (R : ℝ) : IsCompact (control F m R) := by
  let T : Set C(both F,ℂ) :=
    {f | (∀ x, ‖f x‖ ≤ R) ∧ LipschitzWith (2*R).toNNReal f}
  let e := PiLp.homeomorph 1 (fun _ : Fin (m+1) => C(both F,ℂ))
  have ht : IsCompact (univ.pi fun _ : Fin (m+1) => T) :=
    isCompact_univ_pi fun _ => compact_lipschitz _ _
  have hk := (closed_space (both F) m).isClosedEmbedding_subtypeVal.isCompact_preimage
    (e.isClosedEmbedding.isCompact_preimage ht)
  have eq : control F m R =
      Subtype.val ⁻¹' (e ⁻¹' (univ.pi fun _ : Fin (m+1) => T)) := by
    ext u
    exact ⟨fun h i _ => h i, fun h i => h i (mem_univ _)⟩
  rw [eq]
  exact hk

theorem lower_control {R : ℝ} (u : Jet (both F) (m+1)) (hu : ‖u‖ ≤ R) :
    lower F (Nat.le_succ m) u ∈ control F m R := by
  intro i
  have h : coord (both F) m i (lower F (Nat.le_succ m) u) =
      coord (both F) (m+1) i.castSucc u := by
    have he := lower_component F (Nat.le_succ m) u i.val (Nat.le_of_lt_succ i.isLt)
    rw [component_val, component_eq _ _ i.isLt.le] at he
    exact he
  rw [h]
  exact ⟨fun x => (norm_coordCLM_le _ _ _ x u).trans hu, coordinate_lipschitz F m u hu i⟩

/-- The inclusion from order m+1 to m is a compact linear operator. -/
theorem compact_lower : IsCompactOperator (lower F (Nat.le_succ m)) := by
  refine (isCompactOperator_iff_image_closedBall_subset_compact
    (lower F (Nat.le_succ m)).toLinearMap one_pos).mpr ?_
  refine ⟨control F m 1, compact_control F m 1, ?_⟩
  rintro _ ⟨u,hu,rfl⟩
  rw [mem_closedBall, dist_zero_right] at hu
  exact lower_control F m u hu

/-- The terminal convergence step in the selection. It suffices to bound
the higher derivatives of the approximants. The limit is specified only
in Cᵐ(E). -/
theorem tendsto_of_energy (x : Jet (both F) m) (xn : ℕ → Jet (both F) m)
    (hb : ∃ C : ℝ, ∀ n, ∃ y : Jet (both F) (m+1),
      ‖y‖ ≤ C ∧ lower F (Nat.le_succ m) y = xn n)
    (he : Tendsto (fun n => iota F m (xn n)) atTop (𝓝 (iota F m x))) :
    Tendsto xn atTop (𝓝 x) := by
  obtain ⟨C,hC⟩ := hb
  have hc (n : ℕ) : xn n ∈ control F m C := by
    obtain ⟨y,hy,h⟩ := hC n
    rw [← h]
    exact lower_control F m y hy
  apply tendsto_of_subseq_tendsto
  intro σ hσ
  obtain ⟨u,_,τ,hτ,ht⟩ := (compact_control F m C).tendsto_subseq
    (x := xn ∘ σ) (fun n => hc _)
  have hux : u = x := iota_injective F m
    (tendsto_nhds_unique (((iota F m).continuous.tendsto _).comp ht)
      (he.comp (hσ.comp hτ.tendsto_atTop)))
  subst u
  exact ⟨τ,ht⟩

/-- Forgetting the last coordinates preserves the associated energy vector. -/
theorem iota_lower {n : ℕ} (h : m ≤ n) (x : Jet (both F) n) :
    iota F m (lower F h x) = iota F n x := by
  apply (WeightedConjugacy.change F).injective
  rw [WeightedConjugacy.change_apply, WeightedConjugacy.change_apply, iota_apply, iota_apply]
  apply MeasureTheory.Lp.ext
  apply (Weighted.ae_weighted F).mpr
  exact (embed_ae F m _).trans (embed_ae F n _).symm

/-- Existence of the limiting terminal graph follows from the same bounds,
even when only the limiting energy vector is given. -/
theorem exists_terminal_limit (yn : ℕ → Jet (both F) (m+1))
    (Y : Weighted.Pair F) {R : ℝ} (hb : ∀ n, ‖yn n‖ ≤ R)
    (he : Tendsto (fun n => iota F (m+1) (yn n)) atTop (𝓝 Y)) :
    ∃! x : Jet (both F) m, iota F m x = Y ∧
      Tendsto (fun n => lower F (Nat.le_succ m) (yn n)) atTop (𝓝 x) := by
  let xn := fun n => lower F (Nat.le_succ m) (yn n)
  have ht : Tendsto (fun n => iota F m (xn n)) atTop (𝓝 Y) := by
    simpa only [xn, iota_lower] using he
  obtain ⟨u,_,τ,hτ,hu⟩ := (compact_control F m R).tendsto_subseq
    (x := xn) (fun n => lower_control F m _ (hb n))
  have heq : iota F m u = Y := tendsto_nhds_unique (((iota F m).continuous.tendsto _).comp hu)
    (ht.comp hτ.tendsto_atTop)
  refine ⟨u, ⟨heq, tendsto_of_energy F m u xn ⟨R,fun n => ⟨yn n, hb n, rfl⟩⟩ ?_⟩,
    fun v hv => iota_injective F m (hv.1.trans heq.symm)⟩
  rw [heq]
  exact ht

end Gsqg.JetCompact

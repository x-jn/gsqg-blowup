module

public import Gsqg.Plane.Local.Words

/-!
# Recovering a continuous Schwartz path from transported jets

The bounds are uniform on the closed slab. For a fixed derivative order
there are finitely many coordinate words, so weighted continuity for
each of them gives continuity in every Schwartz seminorm. We then
conjugate the scalar path and the velocity by the same coordinate map.
-/

@[expose] public section
noncomputable section

open Set Filter Gsqg.MixedDeriv
open scoped ContDiff Topology

namespace Gsqg.Plane.Local

variable {S : ℝ} {a : Path} {k m : ℕ} {A : ℝ}

theorem norm_pow_le_W (k : ℕ) (x : Point) : ‖x‖ ^ k ≤ W k x := by
  apply pow_le_pow_left₀ (norm_nonneg _) _ k
  nlinarith only [(Q_bounds x).1, sq_nonneg (‖x‖ - 1)]

/-- The operator norm estimate with the same powers as the defining
Schwartz seminorms. -/
theorem AtMost.tensor {g : Field} (h : AtMost k m g A) (hA : 0 ≤ A)
    (hg : ContDiff ℝ ∞ g) (x : Point) :
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ m g x‖ ≤ 2^m * A := by
  have hw := W_pos k x
  have hb := tensor_bound hg m x (div_nonneg hA hw.le) (by
    intro p hp
    rw [Real.norm_eq_abs]
    exact (le_div_iff₀' hw).mpr (h p hp.le x))
  rw [← mul_div_assoc] at hb
  exact (mul_le_mul_of_nonneg_right (norm_pow_le_W k x) (norm_nonneg _)).trans
    ((le_div_iff₀' hw).mp hb)

theorem seminorm_of_atMost {g : SchwartzMap Point ℝ} (hA : 0 ≤ A) (h : AtMost k m g A) :
    SchwartzMap.seminorm ℝ k m g ≤ 2^m * A :=
  SchwartzMap.seminorm_le_bound ℝ k m g (by positivity) (h.tensor hA (g.smooth ⊤))

/-- Uniform convergence of all weighted coordinate words implies Schwartz
convergence, with an arbitrary parameter filter. -/
theorem tendsto_schwartz_of_words {X : Type*} {l : Filter X}
    {g : X → SchwartzMap Point ℝ} {f : SchwartzMap Point ℝ}
    (h : ∀ k : ℕ, ∀ p : Word, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ x,
      W k x * |jet p (g i) x - jet p f x| ≤ ε) : Tendsto g l (𝓝 f) := by
  rw [(schwartz_withSeminorms ℝ Point ℝ).tendsto_nhds]
  rintro ⟨k,m⟩ ε hε
  let δ := ε / 2 / 2^m
  have hδ : 0 < δ := by unfold δ; positivity
  have he : ∀ᶠ i in l, ∀ p ∈ {p : Word | p.length ≤ m}, ∀ x,
      W k x * |jet p (g i) x - jet p f x| ≤ δ :=
    (eventually_all_finite (List.finite_length_le (Fin 2) m)).mpr fun p _ => h k p δ hδ
  filter_upwards [he] with i hi
  have hb : AtMost k m (g i - f : SchwartzMap Point ℝ) δ := by
    intro p hp x
    change W k x * |jet p ((g i : Field) - (f : Field)) x| ≤ δ
    have hn : ContDiff ℝ ∞ (-(f : Field)) := (f.smooth ⊤).neg
    rw [sub_eq_add_neg, PicardJets.jet_add ((g i).smooth ⊤) hn,
      PicardJets.jet_neg, Pi.add_apply, Pi.neg_apply, ← sub_eq_add_neg]
    exact hi p hp x
  refine (seminorm_of_atMost hδ.le hb).trans_lt ?_
  unfold δ
  rw [mul_div_cancel₀ _ (by positivity : (2:ℝ)^m ≠ 0)]
  exact half_lt_self hε

/-- The whole finite set of derivative words through order `m` is bounded
uniformly in space and time for any prescribed polynomial weight. -/
theorem atMost_of_rapid (hr : ∀ p : Word, R0 S true (J p a).uncurry) (k m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 S, AtMost k m (a t) M := by
  choose M hM hm using fun p : Word => (hr p).2 k (.inl rfl)
  obtain ⟨p, _, hp⟩ := Set.exists_max_image {p : Word | p.length ≤ m} M
    (List.finite_length_le (Fin 2) m) ⟨[], Nat.zero_le m⟩
  refine ⟨M p, hM p, fun t ht q hq x => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (hm q (t,x) ⟨ht,trivial⟩).trans (hp q hq)

private def schwartzSlice (hs : ContDiffOn ℝ ∞ a.uncurry (Slab S))
    (hr : ∀ p : Word, R0 S true (J p a).uncurry) (t : ℝ) (ht : t ∈ Icc 0 S) :
    SchwartzMap Point ℝ :=
  let hsm : ContDiff ℝ ∞ (a t) := hs.comp_contDiff
    ((contDiff_const (c := t)).prodMk contDiff_id) (fun _ => ⟨ht,trivial⟩)
  { toFun := a t
    smooth' := hsm
    decay' := by
      intro k m
      obtain ⟨M,hM,hm⟩ := atMost_of_rapid hr k m
      exact ⟨_, (hm t ht).tensor hM hsm⟩ }

/-- The extension is set to zero outside the interval. Only its restriction
to the closed interval is required to be continuous. -/
theorem schwartz_path (hs : ContDiffOn ℝ ∞ a.uncurry (Slab S))
    (hr : ∀ p : Word, R0 S true (J p a).uncurry) :
    ∃ θ : ScalarPath, ContinuousOn θ (Icc 0 S) ∧ EqOn (fun t => pull (θ t)) a (Icc 0 S) := by
  classical
  let g (t : ℝ) : SchwartzMap Point ℝ :=
    if ht : t ∈ Icc 0 S then schwartzSlice hs hr t ht else 0
  have he (t) (ht : t ∈ Icc 0 S) : (g t : Field) = a t := by
    dsimp only [g]
    rw [dite_eq_left ht]
    rfl
  have hc : ContinuousOn g (Icc 0 S) := by
    intro t ht
    apply tendsto_schwartz_of_words
    intro k p ε hε
    obtain ⟨δ, hδ, hu⟩ := (hr p).uniform k hε
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hδ)] with s hs' hst
    intro x
    rw [he s hs', he t ht, ← Real.norm_eq_abs]
    apply hu (t,x) ⟨ht,trivial⟩ (s,x) ⟨hs',trivial⟩
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact hst
  let T : SchwartzMap Point ℝ →L[ℝ] Data :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ L.symm
  refine ⟨fun t => T (g t), T.continuous.comp_continuousOn hc, ?_⟩
  intro t ht
  funext x
  change g t (L.symm (L x)) = a t x
  rw [L.symm_apply_apply, he t ht]

theorem Passive.congr_scalar {f : Field} {b : Path} {u : Velocity}
    (h : Passive S f a u) (he : EqOn b a (Icc 0 S)) :
    Passive S f b u := by
  refine ⟨h.positive, (he (left_mem_Icc.mpr h.positive.le)).trans h.initial,
    h.smooth.congr (fun p hp => congrFun (he hp.1) p.2), h.velocitySmooth, ?_⟩
  intro t ht x
  rw [he ht]
  exact (h.transport t ht x).congr_of_mem (fun _ hr => congrFun (he hr) x) ht

/-- A self-consistent smooth passive field with rapid coordinate words
defines a genuine planar solution with a continuous Schwartz scalar path. -/
theorem package {α S : ℝ} {f : Data} {a : Path} (ha : 0 < α) (hb : α < 1)
    (h : Passive S (pull f) a (fun t => K α (a t)))
    (hr : ∀ p : Word, R0 S true (J p a).uncurry) :
    ExistsThrough α f S := by
  obtain ⟨θ, hθ, he⟩ := schwartz_path h.smooth hr
  have h' := h.congr_scalar he
  exact ⟨θ, _, toSolves θ _ h' (initial_of_passive h') hθ
    (fun _ ht => congrArg (K α) (he ht).symm) ha hb⟩

end Gsqg.Plane.Local
